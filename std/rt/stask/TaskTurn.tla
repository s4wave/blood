------------------------------ MODULE TaskTurn ------------------------------
(* Tasks that accept connections from one listener (task_turn_take in mem.blood).

   The listener blocks, so `accept` returns only once a connection is there. A task first looks whether
   one is, and parks until an event if not. An event wakes every task parked for it. Between a look and
   the `accept` another task may take the connection, so a task holds the listener's turn from the look
   to the end of the call. The turn is a word with two bits: a task has it, and others may be parked.

   Checked: no task ever blocks its worker in `accept`, and no task stays parked while the turn is free
   or, with the turn, while a connection is there. *)
EXTENDS Integers, TLC

CONSTANTS Tasks, Conns   \* the accepting tasks, and how many connections come

VARIABLES
  coming,        \* connections still to come
  waiting,       \* connections nobody accepted yet
  taken, wanted, \* the bits of the turn word
  pc             \* each task's step

vars == <<coming, waiting, taken, wanted, pc>>

Init ==
  /\ coming = Conns
  /\ waiting = 0
  /\ taken = FALSE
  /\ wanted = FALSE
  /\ pc = [t \in Tasks |-> "take"]

\* An event wakes every task that waits for one. A task about to park sees its counter move, which
\* `look` and `sleep` as one step stand for: TaskPoll.tla checks that part.
Arrive ==
  /\ coming > 0
  /\ coming' = coming - 1
  /\ waiting' = waiting + 1
  /\ pc' = [t \in Tasks |-> IF pc[t] = "asleep" THEN "look" ELSE pc[t]]
  /\ UNCHANGED <<taken, wanted>>

Take(t) ==
  /\ pc[t] = "take"
  /\ taken' = TRUE
  /\ pc' = [pc EXCEPT ![t] = IF taken THEN "want" ELSE "look"]
  /\ UNCHANGED <<coming, waiting, wanted>>

\* Sets both bits, and has the turn when nobody had it.
Want(t) ==
  /\ pc[t] = "want"
  /\ taken' = TRUE
  /\ wanted' = TRUE
  /\ pc' = [pc EXCEPT ![t] = IF taken THEN "park" ELSE "look"]
  /\ UNCHANGED <<coming, waiting>>

\* The lot compares the word and links the task under one lock.
Park(t) ==
  /\ pc[t] = "park"
  /\ pc' = [pc EXCEPT ![t] = IF taken /\ wanted THEN "parked" ELSE "want"]
  /\ UNCHANGED <<coming, waiting, taken, wanted>>

Look(t) ==
  /\ pc[t] = "look"
  /\ pc' = [pc EXCEPT ![t] = IF waiting > 0 THEN "accept" ELSE "asleep"]
  /\ UNCHANGED <<coming, waiting, taken, wanted>>

Accept(t) ==
  /\ pc[t] = "accept"
  /\ waiting' = IF waiting > 0 THEN waiting - 1 ELSE 0
  /\ pc' = [pc EXCEPT ![t] = IF waiting > 0 THEN "give" ELSE "blocked"]
  /\ UNCHANGED <<coming, taken, wanted>>

\* Clears the word and wakes one parked task if the word said that there may be one.
Give(t) ==
  /\ pc[t] = "give"
  /\ taken' = FALSE
  /\ wanted' = FALSE
  /\ LET parked == {o \in Tasks : pc[o] = "parked"} IN
     IF wanted /\ parked # {}
     THEN \E o \in parked : pc' = [pc EXCEPT ![t] = "take", ![o] = "want"]
     ELSE pc' = [pc EXCEPT ![t] = "take"]
  /\ UNCHANGED <<coming, waiting>>

Next ==
  \/ Arrive
  \/ \E t \in Tasks : Take(t) \/ Want(t) \/ Park(t) \/ Look(t) \/ Accept(t) \/ Give(t)
  \/ UNCHANGED vars

Spec == Init /\ [][Next]_vars

NoneBlocked == \A t \in Tasks : pc[t] # "blocked"

NoneForgotten ==
  /\ \A t \in Tasks : pc[t] = "asleep" => waiting = 0
  \* Some task is on its way to the turn, or has it and will wake one of those parked.
  /\ (\E t \in Tasks : pc[t] = "parked") =>
       \/ \E t \in Tasks : pc[t] = "want"
       \/ taken /\ (wanted \/ \E t \in Tasks : pc[t] = "park")
=============================================================================
