------------------------------ MODULE TaskPoll ------------------------------
(* Tasks that wait for one descriptor, and the thread that waits for all of them (poll.blood).

   A descriptor has one registration in the kernel for both directions, and an event disables all of
   it. The word `armed` holds the directions somebody waits for. A waiter sets its bit, registers what
   the word holds and does so again until the word still says the same afterwards. The poll thread
   clears the bits of the directions that are ready, bumps their counters, wakes the tasks parked on
   them and registers what is left in the same way.

   A cancel moves the counter of the waiter's direction and wakes everyone parked on it. The waiter links
   itself to its scope between registering and parking, or finds the scope cancelled then.

   Checked: no task stays parked while its direction is ready and nothing is on its way to wake it, and no
   cancelled task stays parked. *)
EXTENDS Integers, FiniteSets, TLC

CONSTANTS Waiters, Rounds, Cancels   \* the tasks, how often each waits again, and who may be cancelled

Dirs == {"in", "out"}
DirOf(w) == IF w = "w1" THEN "in" ELSE IF w = "w2" THEN "out" ELSE "in"

VARIABLES
  ready,   \* directions the descriptor is ready in; once ready, it stays so
  kernel,  \* directions the registration watches; empty when disabled
  armed,   \* the word of wanted directions
  pc, moved, mask,   \* each waiter's step, whether its direction's counter moved since it read it, and
                     \* what it registers
  again,   \* how often each waiter still waits again
  poll, got, left,  \* the poll thread's step, the directions of its event, and what it registers
  linked, cancelled \* the waiters linked to their scope, and the cancelled ones

stops == <<linked, cancelled>>
vars == <<ready, kernel, armed, pc, moved, mask, again, poll, got, left, linked, cancelled>>

Init ==
  /\ ready = {}
  /\ kernel = {}
  /\ armed = {}
  /\ pc = [w \in Waiters |-> "count"]
  /\ moved = [w \in Waiters |-> FALSE]
  /\ mask = [w \in Waiters |-> {}]
  /\ again = [w \in Waiters |-> Rounds]
  /\ poll = "wait"
  /\ got = {}
  /\ left = {}
  /\ linked = {}
  /\ cancelled = {}

BecomeReady(d) ==
  /\ d \notin ready
  /\ ready' = ready \cup {d}
  /\ UNCHANGED <<stops, again, kernel, armed, pc, moved, mask, poll, got, left>>

\* A waiter reads its counter before it arms, so an event in between shows.
ReadCount(w) ==
  /\ pc[w] = "count"
  /\ moved' = [moved EXCEPT ![w] = FALSE]
  /\ pc' = [pc EXCEPT ![w] = "arm"]
  /\ UNCHANGED <<stops, again, ready, kernel, armed, mask, poll, got, left>>

Arm(w) ==
  /\ pc[w] = "arm"
  /\ armed' = armed \cup {DirOf(w)}
  /\ mask' = [mask EXCEPT ![w] = armed \cup {DirOf(w)}]
  /\ pc' = [pc EXCEPT ![w] = "register"]
  /\ UNCHANGED <<stops, again, ready, kernel, moved, poll, got, left>>

Register(w) ==
  /\ pc[w] = "register"
  /\ kernel' = mask[w]
  /\ pc' = [pc EXCEPT ![w] = "check"]
  /\ UNCHANGED <<stops, again, ready, armed, moved, mask, poll, got, left>>

Check(w) ==
  /\ pc[w] = "check"
  /\ LET over == armed = mask[w] \/ armed = {} IN
     /\ mask' = [mask EXCEPT ![w] = IF over THEN {} ELSE armed]
     /\ pc' = [pc EXCEPT ![w] = IF over THEN "link" ELSE "register"]
  /\ UNCHANGED <<stops, again, ready, kernel, armed, moved, poll, got, left>>

Link(w) ==
  /\ pc[w] = "link"
  /\ linked' = IF w \in cancelled THEN linked ELSE linked \cup {w}
  /\ pc' = [pc EXCEPT ![w] = IF w \in cancelled THEN "done" ELSE "park"]
  /\ UNCHANGED <<cancelled, again, ready, kernel, armed, moved, mask, poll, got, left>>

\* The lot compares and links under one lock.
Park(w) ==
  /\ pc[w] = "park"
  /\ pc' = [pc EXCEPT ![w] = IF ~moved[w] THEN "parked" ELSE "done"]
  /\ UNCHANGED <<stops, again, ready, kernel, armed, moved, mask, poll, got, left>>

\* The first step of a cancel, under the scope's lock: from here nobody links any more.
Cancel(w) ==
  /\ w \in Cancels \ cancelled
  /\ cancelled' = cancelled \cup {w}
  /\ UNCHANGED <<linked, again, ready, kernel, armed, pc, moved, mask, poll, got, left>>

\* It goes on to move the counter and wake for each waiter it found.
Fire(w) ==
  /\ w \in cancelled \cap linked
  /\ linked' = linked \ {w}
  /\ moved' = [o \in Waiters |-> moved[o] \/ DirOf(o) = DirOf(w)]
  /\ pc' = [o \in Waiters |-> IF pc[o] = "parked" /\ DirOf(o) = DirOf(w) THEN "done" ELSE pc[o]]
  /\ UNCHANGED <<cancelled, again, ready, kernel, armed, mask, poll, got, left>>

Event ==
  /\ poll = "wait"
  /\ kernel \cap ready # {}
  /\ got' = kernel \cap ready
  /\ kernel' = {}
  /\ poll' = "clear"
  /\ UNCHANGED <<stops, again, ready, armed, pc, moved, mask, left>>

Clear ==
  /\ poll = "clear"
  /\ armed' = armed \ got
  /\ left' = armed \ got
  /\ poll' = "bump"
  /\ UNCHANGED <<stops, again, ready, kernel, pc, moved, mask, got>>

Bump ==
  /\ poll = "bump"
  /\ moved' = [w \in Waiters |-> moved[w] \/ DirOf(w) \in got]
  /\ poll' = "wake"
  /\ UNCHANGED <<stops, again, ready, kernel, armed, pc, mask, got, left>>

Wake ==
  /\ poll = "wake"
  /\ pc' = [w \in Waiters |-> IF pc[w] = "parked" /\ DirOf(w) \in got THEN "done" ELSE pc[w]]
  /\ poll' = IF left # {} THEN "register" ELSE "wait"
  /\ got' = {}
  /\ UNCHANGED <<stops, again, ready, kernel, armed, moved, mask, left>>

PollRegister ==
  /\ poll = "register"
  /\ kernel' = left
  /\ poll' = "check"
  /\ UNCHANGED <<stops, again, ready, armed, pc, moved, mask, got, left>>

PollCheck ==
  /\ poll = "check"
  /\ LET over == armed = left \/ armed = {} IN
     /\ left' = IF over THEN {} ELSE armed
     /\ poll' = IF over THEN "wait" ELSE "register"
  /\ UNCHANGED <<stops, again, ready, kernel, armed, pc, moved, mask, got>>

\* A task that came back waits again, as a reader does between messages.
Again(w) ==
  /\ pc[w] = "done"
  /\ w \notin cancelled
  /\ again[w] > 0
  /\ again' = [again EXCEPT ![w] = again[w] - 1]
  /\ pc' = [pc EXCEPT ![w] = "count"]
  /\ linked' = linked \ {w}
  /\ UNCHANGED <<cancelled, ready, kernel, armed, moved, mask, poll, got, left>>

Rest == UNCHANGED vars

Next ==
  \/ \E d \in Dirs : BecomeReady(d)
  \/ \E w \in Waiters : ReadCount(w) \/ Arm(w) \/ Register(w) \/ Check(w) \/ Park(w) \/ Again(w)
                        \/ Link(w) \/ Cancel(w) \/ Fire(w)
  \/ Event \/ Clear \/ Bump \/ Wake \/ PollRegister \/ PollCheck
  \/ Rest

Spec == Init /\ [][Next]_vars

Busy(w) == pc[w] \in {"arm", "register", "check"}

NoneCancelledParked == \A w \in Waiters : pc[w] = "parked" /\ w \in cancelled => w \in linked

NoneForgotten ==
  \A w \in Waiters :
    pc[w] = "parked" =>
      \/ DirOf(w) \in kernel
      \/ poll # "wait"
      \/ \E o \in Waiters : Busy(o)
=============================================================================
