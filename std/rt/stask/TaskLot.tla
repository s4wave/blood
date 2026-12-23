------------------------------ MODULE TaskLot ------------------------------
(***************************************************************************)
(* The parking lot stackful tasks wait in (lot.blood). One bucket, one     *)
(* futex word, a set of tasks that wait for the word to change, wakers     *)
(* that change it and wake, and one timer thread.                          *)
(*                                                                         *)
(* Checked: a task never runs on two workers at once, a parked task is     *)
(* made runnable once per park, and no task stays parked after the word it *)
(* waited on changed and its waker finished.                               *)
(***************************************************************************)
EXTENDS Naturals, FiniteSets, TLC

CONSTANTS Tasks,        \* tasks that each wait for word > 0
          Timed         \* the ones that wait with a deadline

VARIABLES word,         \* the futex word
          lock,         \* the bucket lock's holder, or "free"
          count,        \* the bucket's unlocked count
          linked,       \* tasks linked in the bucket
          heap,         \* tasks in the timer heap
          firing,       \* the task the timer took off the heap, or "none"
          onStack,      \* tasks whose stack is still in use
          runs,         \* how many times a task is queued to run
          expect,       \* the value each task last read
          pcT,          \* each task (its own steps, then its worker's)
          pcW,          \* the waker
          pcC           \* the timer thread

vars == <<word, lock, count, linked, heap, firing, onStack, runs, expect, pcT, pcW, pcC>>

Init ==
  /\ word = 0 /\ lock = "free" /\ count = 0 /\ linked = {} /\ heap = {}
  /\ firing = "none" /\ onStack = Tasks /\ runs = [t \in Tasks |-> 0]
  /\ expect = [t \in Tasks |-> 0]
  /\ pcT = [t \in Tasks |-> "read"] /\ pcW = "idle" /\ pcC = "idle"

(* ---- A task: read the word, leave the stack, let the worker park it. ---- *)
Read(t) ==
  /\ pcT[t] = "read"
  /\ expect' = [expect EXCEPT ![t] = word]
  /\ pcT' = [pcT EXCEPT ![t] = IF word > 0 THEN "done" ELSE "leave"]
  /\ UNCHANGED <<word, lock, count, linked, heap, firing, onStack, runs, pcW, pcC>>

Leave(t) ==
  /\ pcT[t] = "leave"
  /\ onStack' = onStack \ {t}
  /\ pcT' = [pcT EXCEPT ![t] = "lock"]
  /\ UNCHANGED <<word, lock, count, linked, heap, firing, runs, expect, pcW, pcC>>

LockB(t) ==
  /\ pcT[t] = "lock" /\ lock = "free"
  /\ lock' = t
  /\ count' = count + 1
  /\ pcT' = [pcT EXCEPT ![t] = "check"]
  /\ UNCHANGED <<word, linked, heap, firing, onStack, runs, expect, pcW, pcC>>

Check(t) ==
  /\ pcT[t] = "check"
  /\ pcT' = [pcT EXCEPT ![t] = IF word # expect[t] THEN "back" ELSE "link"]
  /\ UNCHANGED <<word, lock, count, linked, heap, firing, onStack, runs, expect, pcW, pcC>>

Back(t) ==
  /\ pcT[t] = "back"
  /\ count' = count - 1
  /\ lock' = "free" /\ onStack' = onStack \cup {t}
  /\ pcT' = [pcT EXCEPT ![t] = "read"]
  /\ UNCHANGED <<word, linked, heap, firing, runs, expect, pcW, pcC>>

Link(t) ==
  /\ pcT[t] = "link"
  /\ linked' = linked \cup {t}
  /\ UNCHANGED count
  /\ heap' = IF t \in Timed THEN heap \cup {t} ELSE heap
  /\ lock' = "free"
  /\ pcT' = [pcT EXCEPT ![t] = "parked"]
  /\ UNCHANGED <<word, firing, onStack, runs, expect, pcW, pcC>>

(* A worker takes a runnable task and enters its stack. *)
Run(t) ==
  /\ pcT[t] \in {"parked", "leave", "lock", "check", "link"} /\ runs[t] > 0
  /\ Assert(t \notin onStack, "a task runs on two workers")
  /\ runs' = [runs EXCEPT ![t] = @ - 1]
  /\ onStack' = onStack \cup {t}
  /\ pcT' = [pcT EXCEPT ![t] = "read"]
  /\ UNCHANGED <<word, lock, count, linked, heap, firing, expect, pcW, pcC>>

(* ---- The waker: change the word, read the count, unlink, make runnable. ---- *)
Store ==
  /\ pcW = "idle" /\ word' = 1 /\ pcW' = "count"
  /\ UNCHANGED <<lock, count, linked, heap, firing, onStack, runs, expect, pcT, pcC>>

ReadCount ==
  /\ pcW = "count" /\ pcW' = IF count = 0 THEN "done" ELSE "lock"
  /\ UNCHANGED <<word, lock, count, linked, heap, firing, onStack, runs, expect, pcT, pcC>>

WakeLock ==
  /\ pcW = "lock" /\ lock = "free" /\ lock' = "waker" /\ pcW' = "take"
  /\ UNCHANGED <<word, count, linked, heap, firing, onStack, runs, expect, pcT, pcC>>

(* Under the lock. A task the timer already took is left to the timer. *)
Take ==
  /\ pcW = "take"
  /\ IF linked = {}
       THEN /\ lock' = "free" /\ pcW' = "done"
            /\ UNCHANGED <<count, linked, heap, runs>>
       ELSE \E t \in linked :
            /\ linked' = linked \ {t} /\ count' = count - 1 /\ heap' = heap \ {t}
            /\ runs' = IF firing = t THEN runs
                       ELSE [runs EXCEPT ![t] = @ + 1]
            /\ UNCHANGED <<lock, pcW>>
  /\ UNCHANGED <<word, firing, onStack, expect, pcT, pcC>>

(* ---- The timer: take a due task off the heap, then settle its bucket. ---- *)
Fire ==
  /\ pcC = "idle" /\ \E t \in heap : /\ firing' = t /\ heap' = heap \ {t}
  /\ pcC' = "lock"
  /\ UNCHANGED <<word, lock, count, linked, onStack, runs, expect, pcT, pcW>>

FireLock ==
  /\ pcC = "lock" /\ lock = "free" /\ lock' = "timer" /\ pcC' = "settle"
  /\ UNCHANGED <<word, count, linked, heap, firing, onStack, runs, expect, pcT, pcW>>

Settle ==
  /\ pcC = "settle"
  /\ IF firing \in linked
       THEN linked' = linked \ {firing} /\ count' = count - 1
       ELSE UNCHANGED <<linked, count>>
  /\ runs' = [runs EXCEPT ![firing] = @ + 1]
  /\ firing' = "none" /\ lock' = "free" /\ pcC' = "idle"
  /\ UNCHANGED <<word, heap, onStack, expect, pcT, pcW>>

TaskStep(t) == Read(t) \/ Leave(t) \/ LockB(t) \/ Check(t) \/ Back(t) \/ Link(t) \/ Run(t)
WakerStep == Store \/ ReadCount \/ WakeLock \/ Take
TimerSettles == FireLock \/ Settle
Finished == /\ \A t \in Tasks : pcT[t] = "done"
            /\ UNCHANGED vars

Next == (\E t \in Tasks : TaskStep(t)) \/ WakerStep \/ Fire \/ TimerSettles \/ Finished

(* A deadline may never come, so `Fire` alone carries no fairness. *)
Spec == Init /\ [][Next]_vars /\ WF_vars(WakerStep) /\ WF_vars(TimerSettles)
             /\ \A t \in Tasks : WF_vars(TaskStep(t))

(* ---- What must hold. ---- *)
OneStack == \A t \in Tasks : runs[t] > 0 => t \notin onStack
WokenOnce == \A t \in Tasks : runs[t] <= 1
CountCovers == lock = "free" => count = Cardinality(linked)
AllFinish == <>(\A t \in Tasks : pcT[t] = "done")
=============================================================================
