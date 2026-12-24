------------------------------ MODULE TaskPage ------------------------------
(* Stackful tasks on a page's one thread (host.blood, host.mjs, task_switch.blood).

   JavaScript enters a task, which exchanges the words a task owns with those in its record. A task that
   waits links itself in the lot first and then leaves, where a worker thread of other targets does it
   the other way around (TaskLot.tla). So what the lot compares must not be a word that the exchange
   moves. A sleep compares `link`, which is 0 in every task that runs.

   A task runs an export that `call` opened, or a job that Blood forked. JavaScript may call exports
   directly at any time, also while a task is on the stack, and also in the moment between the return of
   an opened export and `leave`. Each export counts itself into `pin` on entry and out on return. An
   opened one starts at -1, and leaves "over" behind when it returns. Only a wait at 0 may park.

   Checked: a task that sleeps leaves its stack; only the export or job at the bottom of a task's stack
   parks it; the thread's words are the running task's, and the page's when none runs; and a ready task
   always has a turn on its way. *)
EXTENDS Integers, Sequences, TLC

CONSTANTS Opened, Forked, Depth   \* tasks of `call`, tasks of `fork`, and how deep direct calls nest

Tasks == Opened \cup Forked
Page == "page"
Over == 100

VARIABLES
  cur,     \* the task on the stack, or Page
  tls,     \* the thread's word that names the running task
  saved,   \* each record's copy of that word
  pin,     \* the thread's count of exports
  frames,  \* what is on the stack above the page: "top" for the opened export or the job, "js" for an
           \* export JavaScript called directly
  state,   \* "new", "ready", "asleep", "running", "returned" or "gone", for each task
  link,    \* whether the record is linked in the lot
  spun,    \* a sleep that came back at once
  nested,  \* a task that parked with a direct export on its stack
  turn     \* a turn is on its way

vars == <<cur, tls, saved, pin, frames, state, link, spun, nested, turn>>

Init ==
  /\ cur = Page
  /\ tls = Page
  /\ saved = [t \in Tasks |-> t]
  /\ pin = 0
  /\ frames = <<>>
  /\ state = [t \in Tasks |-> "new"]
  /\ link = [t \in Tasks |-> 0]
  /\ spun = FALSE
  /\ nested = FALSE
  /\ turn = FALSE

Ready(t) ==
  /\ state[t] = "new"
  /\ state' = [state EXCEPT ![t] = "ready"]
  /\ turn' = TRUE
  /\ UNCHANGED <<cur, tls, saved, pin, frames, link, spun, nested>>

\* A turn enters a ready task: the exchange, then the count the task starts at.
Enter(t) ==
  /\ turn /\ cur = Page /\ frames = <<>>
  /\ state[t] = "ready"
  /\ cur' = t
  /\ tls' = saved[t]
  /\ saved' = [saved EXCEPT ![t] = tls]
  \* A parked task comes back inside its export. A new one enters it here, from -1 to 0.
  /\ pin' = 0
  /\ frames' = <<"top">>
  /\ state' = [state EXCEPT ![t] = "running"]
  /\ UNCHANGED <<link, spun, nested, turn>>

IdleTurn ==
  /\ turn /\ cur = Page /\ frames = <<>>
  /\ \A t \in Tasks : state[t] # "ready"
  /\ turn' = FALSE
  /\ UNCHANGED <<cur, tls, saved, pin, frames, state, link, spun, nested>>

\* JavaScript calls an export directly.
Direct ==
  /\ Len(frames) < Depth
  /\ frames' = Append(frames, "js")
  /\ pin' = pin + 1
  /\ UNCHANGED <<cur, tls, saved, state, link, spun, nested, turn>>

\* What Return does to the count of an opened export, the only one that comes down to -1.
AfterReturn(n) == IF n = -1 THEN Over ELSE n

ReturnDirect ==
  /\ frames # <<>> /\ frames[Len(frames)] = "js"
  /\ frames' = SubSeq(frames, 1, Len(frames) - 1)
  /\ pin' = AfterReturn(pin - 1)
  /\ UNCHANGED <<cur, tls, saved, state, link, spun, nested, turn>>

ReturnTop ==
  /\ cur \in Tasks /\ frames = <<"top">>
  /\ frames' = <<>>
  /\ pin' = IF cur \in Opened THEN AfterReturn(pin - 1) ELSE pin
  /\ state' = [state EXCEPT ![cur] = "returned"]
  /\ UNCHANGED <<cur, tls, saved, link, spun, nested, turn>>

\* JavaScript learns of the return and takes the task off the stack.
Leave ==
  /\ cur \in Tasks /\ frames = <<>> /\ state[cur] = "returned"
  /\ state' = [state EXCEPT ![cur] = "gone"]
  /\ saved' = [saved EXCEPT ![cur] = tls]
  /\ tls' = saved[cur]
  /\ cur' = Page
  /\ UNCHANGED <<pin, frames, link, spun, nested, turn>>

\* What a sleep compares, and the value it expects there.
SleepWord(t) == link[t]
SleepValue(t) == 0

\* An export or a job waits. Outside a task or at another count than 0 it traps, which ends the module.
Sleep ==
  /\ frames # <<>>
  /\ tls \in Tasks /\ pin = 0
  /\ LET t == tls IN
     IF SleepWord(t) = SleepValue(t)
     THEN /\ link' = [link EXCEPT ![t] = 1]
          /\ state' = [state EXCEPT ![t] = "asleep"]
          /\ saved' = [saved EXCEPT ![t] = tls]
          /\ tls' = saved[t]
          /\ cur' = Page
          /\ nested' = (nested \/ frames # <<"top">>)
          /\ frames' = <<>>
          /\ UNCHANGED spun
     ELSE /\ spun' = TRUE
          /\ UNCHANGED <<cur, tls, saved, frames, state, link, nested>>
  /\ UNCHANGED <<pin, turn>>

\* The timer, or a direct export that wakes the task. A task on the stack asks for the next turn later.
Wake(t) ==
  /\ state[t] = "asleep"
  /\ state' = [state EXCEPT ![t] = "ready"]
  /\ link' = [link EXCEPT ![t] = 0]
  /\ turn' = TRUE
  /\ UNCHANGED <<cur, tls, saved, pin, frames, spun, nested>>

Next ==
  \/ \E t \in Tasks : Ready(t) \/ Enter(t) \/ Wake(t)
  \/ IdleTurn \/ Direct \/ ReturnDirect \/ ReturnTop \/ Leave \/ Sleep
  \/ UNCHANGED vars

Spec == Init /\ [][Next]_vars

SleepersLeave == ~spun

OnlyTopWaits == ~nested

StateMatches == tls = cur

NoLostTurn == (\E t \in Tasks : state[t] = "ready") => turn
=============================================================================
