---------------------------- MODULE TaskWorkers ----------------------------
(***************************************************************************)
(* How workers search, watch and sleep, and how a thread that queues work  *)
(* gets one of them moving (sched.blood).                                  *)
(*                                                                         *)
(* Producers queue tasks, either on the shared queue or as the task a busy *)
(* worker runs next. Each then kicks: it wakes the watcher or a sleeper    *)
(* unless a search is on. Workers take work, search, keep watch while      *)
(* others are busy, and sleep. A producer that finds nobody asleep starts  *)
(* one more worker, which begins with the search in its hands.             *)
(*                                                                         *)
(* Checked: one worker at most holds the search, a wake-up word reaches    *)
(* the worker it was meant for, and no task waits forever.                 *)
(***************************************************************************)
EXTENDS Naturals, FiniteSets, TLC

CONSTANTS Workers, Producers

VARIABLES queue,     \* tasks on the shared queue
          search,    \* "none", "on" or "watch"
          watcher,   \* the last worker to go on watch
          idle,      \* workers on the idle list
          wake,      \* workers whose wake-up word says there is work
          pcW,       \* each worker
          mine,      \* workers that hold the search
          pcP,       \* each producer
          got        \* the worker a producer took off the idle list

vars == <<queue, search, watcher, idle, wake, pcW, mine, pcP, got>>
None == "nobody"
Unborn == {w \in Workers : pcW[w] = "unborn"}

Init ==
  /\ queue = 0 /\ search = "none" /\ watcher = None /\ idle = {} /\ wake = {}
  /\ \E first \in (SUBSET Workers) \ {{}} : pcW = [w \in Workers |-> IF w \in first THEN "claim" ELSE "unborn"]
  /\ mine = {}
  /\ pcP = [p \in Producers |-> "push"] /\ got = [p \in Producers |-> None]

(* ---- A producer, or a worker passing a found search on. ---- *)
Push(p) ==
  /\ pcP[p] = "push" /\ queue' = queue + 1
  /\ pcP' = [pcP EXCEPT ![p] = "kick"]
  /\ UNCHANGED <<search, watcher, idle, wake, pcW, mine, got>>

Kick(p) ==
  /\ pcP[p] = "kick"
  /\ pcP' = [pcP EXCEPT ![p] = IF search = "on" THEN "done"
                               ELSE IF search = "watch" THEN "endwatch"
                               ELSE IF idle = {} /\ Unborn = {} THEN "done" ELSE "claim"]
  /\ UNCHANGED <<queue, search, watcher, idle, wake, pcW, mine, got>>

EndWatch(p) ==
  /\ pcP[p] = "endwatch"
  /\ IF search = "watch" THEN search' = "on" /\ pcP' = [pcP EXCEPT ![p] = "word"]
                         ELSE UNCHANGED search /\ pcP' = [pcP EXCEPT ![p] = "done"]
  /\ UNCHANGED <<queue, watcher, idle, wake, pcW, mine, got>>

WatcherWord(p) ==
  /\ pcP[p] = "word" /\ wake' = wake \cup {watcher}
  /\ pcP' = [pcP EXCEPT ![p] = "done"]
  /\ UNCHANGED <<queue, search, watcher, idle, pcW, mine, got>>

ClaimP(p) ==
  /\ pcP[p] = "claim"
  /\ IF search = "none" THEN search' = "on" /\ pcP' = [pcP EXCEPT ![p] = "pop"]
                        ELSE UNCHANGED search /\ pcP' = [pcP EXCEPT ![p] = "done"]
  /\ UNCHANGED <<queue, watcher, idle, wake, pcW, mine, got>>

Pop(p) ==
  /\ pcP[p] = "pop"
  /\ IF idle = {} THEN UNCHANGED <<idle, got>> /\ pcP' = [pcP EXCEPT ![p] = IF Unborn = {} THEN "giveup" ELSE "start"]
     ELSE \E w \in idle : /\ idle' = idle \ {w} /\ got' = [got EXCEPT ![p] = w]
                          /\ pcP' = [pcP EXCEPT ![p] = "wakeidle"]
  /\ UNCHANGED <<queue, search, watcher, wake, pcW, mine>>

WakeIdle(p) ==
  /\ pcP[p] = "wakeidle" /\ wake' = wake \cup {got[p]}
  /\ pcP' = [pcP EXCEPT ![p] = "done"]
  /\ UNCHANGED <<queue, search, watcher, idle, pcW, mine, got>>

(* Nobody was asleep: start one more, which owns the search from its first step. *)
Start(p) ==
  /\ pcP[p] = "start"
  /\ \E w \in Unborn : pcW' = [pcW EXCEPT ![w] = "look"] /\ mine' = mine \cup {w}
  /\ pcP' = [pcP EXCEPT ![p] = "done"]
  /\ UNCHANGED <<queue, search, watcher, idle, wake, got>>

(* No more may start: give the search back, then look once more. *)
GiveUp(p) ==
  /\ pcP[p] = "giveup" /\ search' = "none"
  /\ pcP' = [pcP EXCEPT ![p] = "again"]
  /\ UNCHANGED <<queue, watcher, idle, wake, pcW, mine, got>>

Again(p) ==
  /\ pcP[p] = "again"
  /\ pcP' = [pcP EXCEPT ![p] = IF queue > 0 THEN "kick" ELSE "done"]
  /\ UNCHANGED <<queue, search, watcher, idle, wake, pcW, mine, got>>

(* ---- A worker without a task. Only the search looks into the queue of another worker, so *)
(* without it a worker may miss a task. ---- *)
Claim(w) ==
  /\ pcW[w] = "claim"
  /\ IF search = "none" THEN search' = "on" /\ mine' = mine \cup {w} ELSE UNCHANGED <<search, mine>>
  /\ pcW' = [pcW EXCEPT ![w] = "look"]
  /\ UNCHANGED <<queue, watcher, idle, wake, pcP, got>>

Look(w) ==
  /\ pcW[w] = "look"
  /\ \E sees \in IF w \in mine THEN {TRUE} ELSE BOOLEAN :
     IF queue > 0 /\ sees
       THEN /\ queue' = queue - 1
            /\ pcW' = [pcW EXCEPT ![w] = IF w \in mine THEN "release" ELSE "run"]
       ELSE /\ UNCHANGED queue
            /\ pcW' = [pcW EXCEPT ![w] = IF w \in mine /\ \E v \in Workers : pcW[v] = "run" THEN "watch" ELSE "lie"]
  /\ UNCHANGED <<search, watcher, idle, wake, mine, pcP, got>>

(* A found search is passed on when there is more: the worker kicks, folded into one step. *)
Release(w) ==
  /\ pcW[w] = "release"
  /\ IF queue > 0 /\ idle # {}
       THEN /\ \E v \in idle : idle' = idle \ {v} /\ wake' = wake \cup {v}
            /\ search' = "on" /\ mine' = mine \ {w} /\ pcW' = [pcW EXCEPT ![w] = "run"]
     ELSE IF queue > 0 /\ Unborn # {}
       THEN /\ \E v \in Unborn : /\ pcW' = [pcW EXCEPT ![w] = "run", ![v] = "look"]
                                /\ mine' = (mine \ {w}) \cup {v}
            /\ search' = "on" /\ UNCHANGED <<idle, wake>>
       ELSE /\ search' = "none" /\ mine' = mine \ {w} /\ pcW' = [pcW EXCEPT ![w] = "run"]
            /\ UNCHANGED <<idle, wake>>
  /\ UNCHANGED <<queue, watcher, pcP, got>>

Run(w) ==
  /\ pcW[w] = "run" /\ pcW' = [pcW EXCEPT ![w] = "claim"]
  /\ UNCHANGED <<queue, search, watcher, idle, wake, mine, pcP, got>>

(* On watch: clear the word, name itself, publish, then nap for a bounded time. *)
Watch(w) ==
  /\ pcW[w] = "watch" /\ wake' = wake \ {w} /\ watcher' = w
  /\ search' = "watch" /\ mine' = mine \ {w}
  /\ pcW' = [pcW EXCEPT ![w] = "nap"]
  /\ UNCHANGED <<queue, idle, pcP, got>>

NapEnds(w) ==
  /\ pcW[w] = "nap"
  /\ IF search = "watch"
       THEN search' = "on" /\ mine' = mine \cup {w} /\ pcW' = [pcW EXCEPT ![w] = "look"]
       ELSE UNCHANGED <<search, mine>> /\ pcW' = [pcW EXCEPT ![w] = "word"]
  /\ UNCHANGED <<queue, watcher, idle, wake, pcP, got>>

Word(w) ==
  /\ pcW[w] = "word" /\ w \in wake /\ wake' = wake \ {w} /\ mine' = mine \cup {w}
  /\ pcW' = [pcW EXCEPT ![w] = "look"]
  /\ UNCHANGED <<queue, search, watcher, idle, pcP, got>>

LieDown(w) ==
  /\ pcW[w] = "lie" /\ wake' = wake \ {w} /\ idle' = idle \cup {w}
  /\ pcW' = [pcW EXCEPT ![w] = "letgo"]
  /\ UNCHANGED <<queue, search, watcher, mine, pcP, got>>

LetGo(w) ==
  /\ pcW[w] = "letgo"
  /\ search' = IF w \in mine THEN "none" ELSE search
  /\ mine' = mine \ {w}
  /\ pcW' = [pcW EXCEPT ![w] = "recheck"]
  /\ UNCHANGED <<queue, watcher, idle, wake, pcP, got>>

Recheck(w) ==
  /\ pcW[w] = "recheck"
  /\ IF queue > 0 /\ search = "none"
       THEN /\ search' = "on" /\ mine' = mine \cup {w} /\ idle' = idle \ {w}
            /\ pcW' = [pcW EXCEPT ![w] = IF w \in idle THEN "look" ELSE "asleep"]
       ELSE UNCHANGED <<search, mine, idle>> /\ pcW' = [pcW EXCEPT ![w] = "asleep"]
  /\ UNCHANGED <<queue, watcher, wake, pcP, got>>

WakeUp(w) ==
  /\ pcW[w] = "asleep" /\ w \in wake /\ wake' = wake \ {w}
  /\ mine' = mine \cup {w} /\ pcW' = [pcW EXCEPT ![w] = "look"]
  /\ UNCHANGED <<queue, search, watcher, idle, pcP, got>>

ProducerStep(p) == Push(p) \/ Kick(p) \/ EndWatch(p) \/ WatcherWord(p) \/ ClaimP(p)
                   \/ Pop(p) \/ WakeIdle(p) \/ Start(p) \/ GiveUp(p) \/ Again(p)
WorkerStep(w) == Claim(w) \/ Look(w) \/ Release(w) \/ Watch(w) \/ NapEnds(w)
                 \/ Word(w) \/ LieDown(w) \/ LetGo(w) \/ Recheck(w) \/ WakeUp(w)
(* Nothing is left to do. AllRun then says whether that was too early. *)
Settled == /\ \A p \in Producers : pcP[p] = "done"
           /\ \A w \in Workers : pcW[w] \in {"asleep", "unborn"} /\ w \notin wake
           /\ UNCHANGED vars

Next == (\E p \in Producers : ProducerStep(p)) \/ (\E w \in Workers : WorkerStep(w) \/ Run(w)) \/ Settled
(* A task may run forever, so `Run` carries no fairness. There are more workers than tasks. *)
Spec == Init /\ [][Next]_vars /\ (\A p \in Producers : WF_vars(ProducerStep(p)))
             /\ (\A w \in Workers : WF_vars(WorkerStep(w)))

(* ---- What must hold. ---- *)
OneSearch == Cardinality(mine) <= 1
SearchHeld == mine # {} => search = "on"
WordExpected == \A w \in wake : pcW[w] \in {"nap", "word", "asleep", "letgo", "recheck"}
AllRun == <>[](queue = 0)
=============================================================================
