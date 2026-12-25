------------------------------ MODULE TaskTurn ------------------------------
(* Tasks and threads that accept connections from one listener (net_turn_take in std/sys/net.blood).

   The listener blocks, so `accept` returns only once a connection is there. A caller first looks whether
   one is, and waits for an event if not. An event wakes everyone who waits for it. Between a look and the
   `accept` another caller may take the connection, so a caller holds the listener's turn from the look to
   the end of the call.

   The turn is a word that is free, held, or held while others may be parked. They park on a counter beside
   it: whoever gives the turn back adds one and wakes one of them, and a cancel adds one and wakes all.

   Checked: nobody ever blocks in `accept`, nobody stays parked while the turn is free or, with the turn,
   while a connection is there, and no cancelled caller stays parked. *)
EXTENDS Integers, TLC

CONSTANTS Tasks, Conns, Cancels   \* the callers, how many connections come, and who may be cancelled

VARIABLES
  coming,      \* connections still to come
  waiting,     \* connections nobody accepted yet
  word,        \* the turn: "free", "held" or "wanted" (held, and others may be parked)
  moved,       \* whether the counter moved since each caller read it
  cancelled,   \* the cancelled callers
  pc           \* each caller's step

vars == <<coming, waiting, word, moved, cancelled, pc>>

Init ==
  /\ coming = Conns
  /\ waiting = 0
  /\ word = "free"
  /\ moved = [t \in Tasks |-> FALSE]
  /\ cancelled = {}
  /\ pc = [t \in Tasks |-> "take"]

\* An event wakes everyone who waits for one. A caller about to wait sees its counter move, which `look`
\* and `asleep` as one step stand for: TaskPoll.tla checks that part.
Arrive ==
  /\ coming > 0
  /\ coming' = coming - 1
  /\ waiting' = waiting + 1
  /\ pc' = [t \in Tasks |-> IF pc[t] = "asleep" THEN "look" ELSE pc[t]]
  /\ UNCHANGED <<word, moved, cancelled>>

\* A caller parked for the turn links itself to its scope before it parks, or finds the scope cancelled.
\* The cancel moves the counter, so one linked but not yet parked does not park.
Cancel(t) ==
  /\ t \in Cancels
  /\ t \notin cancelled
  /\ pc[t] # "gone"
  /\ cancelled' = cancelled \cup {t}
  /\ LET linked == pc[t] \in {"park", "parked"} IN
     /\ moved' = IF linked THEN [o \in Tasks |-> TRUE] ELSE moved
     /\ pc' = [o \in Tasks |->
          IF linked /\ pc[o] = "parked" THEN "read"
          ELSE IF o = t /\ pc[o] = "asleep" THEN "look" ELSE pc[o]]
  /\ UNCHANGED <<coming, waiting, word>>

Take(t) ==
  /\ pc[t] = "take"
  /\ word' = IF word = "free" THEN "held" ELSE word
  /\ pc' = [pc EXCEPT ![t] = IF word = "free" THEN "look" ELSE "read"]
  /\ UNCHANGED <<coming, waiting, moved, cancelled>>

Read(t) ==
  /\ pc[t] = "read"
  /\ moved' = [moved EXCEPT ![t] = FALSE]
  /\ pc' = [pc EXCEPT ![t] = "want"]
  /\ UNCHANGED <<coming, waiting, word, cancelled>>

\* Says that others may be parked, and has the turn when nobody had it. A cancelled caller tries as well
\* before it leaves, since the wake it had may have been the only one.
Want(t) ==
  /\ pc[t] = "want"
  /\ word' = "wanted"
  /\ pc' = [pc EXCEPT ![t] = IF word = "free" THEN "look" ELSE IF t \in cancelled THEN "gone" ELSE "park"]
  /\ UNCHANGED <<coming, waiting, moved, cancelled>>

\* The lot, or the kernel, compares the counter and links the caller under one lock.
Park(t) ==
  /\ pc[t] = "park"
  /\ pc' = [pc EXCEPT ![t] = IF moved[t] THEN "read" ELSE "parked"]
  /\ UNCHANGED <<coming, waiting, word, moved, cancelled>>

Look(t) ==
  /\ pc[t] = "look"
  /\ pc' = [pc EXCEPT ![t] = IF waiting > 0 THEN "accept" ELSE IF t \in cancelled THEN "leave" ELSE "asleep"]
  /\ UNCHANGED <<coming, waiting, word, moved, cancelled>>

Accept(t) ==
  /\ pc[t] = "accept"
  /\ waiting' = IF waiting > 0 THEN waiting - 1 ELSE 0
  /\ pc' = [pc EXCEPT ![t] = IF waiting > 0 THEN "give" ELSE "blocked"]
  /\ UNCHANGED <<coming, word, moved, cancelled>>

\* Frees the word. If it said that others may be parked, the counter moves and one of them wakes.
Give(t) ==
  /\ pc[t] \in {"give", "leave"}
  /\ word' = "free"
  /\ pc' = [pc EXCEPT ![t] = IF word = "wanted" THEN IF pc[t] = "give" THEN "bump" ELSE "bumpgone"
                             ELSE IF pc[t] = "give" THEN "take" ELSE "gone"]
  /\ UNCHANGED <<coming, waiting, moved, cancelled>>

Bump(t) ==
  /\ pc[t] \in {"bump", "bumpgone"}
  /\ moved' = [o \in Tasks |-> TRUE]
  /\ pc' = [pc EXCEPT ![t] = IF pc[t] = "bump" THEN "wake" ELSE "wakegone"]
  /\ UNCHANGED <<coming, waiting, word, cancelled>>

Wake(t) ==
  /\ pc[t] \in {"wake", "wakegone"}
  /\ LET parked == {o \in Tasks : pc[o] = "parked"}
         next == IF pc[t] = "wake" THEN "take" ELSE "gone" IN
     IF parked # {}
     THEN \E o \in parked : pc' = [pc EXCEPT ![t] = next, ![o] = "read"]
     ELSE pc' = [pc EXCEPT ![t] = next]
  /\ UNCHANGED <<coming, waiting, word, moved, cancelled>>

Next ==
  \/ Arrive
  \/ \E t \in Tasks :
       \/ Cancel(t) \/ Take(t) \/ Read(t) \/ Want(t) \/ Park(t)
       \/ Look(t) \/ Accept(t) \/ Give(t) \/ Bump(t) \/ Wake(t)
  \/ UNCHANGED vars

Spec == Init /\ [][Next]_vars

NoneBlocked == \A t \in Tasks : pc[t] # "blocked"

\* Two callers never have the turn at once.
OneTurn == \A t, o \in Tasks :
  pc[t] \in {"look", "asleep", "accept", "give", "leave"} /\ pc[o] \in {"look", "asleep", "accept", "give", "leave"} => t = o

NoneForgotten ==
  /\ \A t \in Tasks : pc[t] = "asleep" => waiting = 0 /\ t \notin cancelled
  /\ \A t \in Tasks : pc[t] = "parked" => t \notin cancelled
  \* Whoever has the turn will wake one of those parked, or somebody is about to try for it or to wake one.
  /\ (\E t \in Tasks : pc[t] = "parked") =>
       \/ word = "wanted"
       \/ \E t \in Tasks : pc[t] \in {"read", "want", "bump", "wake", "bumpgone", "wakegone"}
=============================================================================
