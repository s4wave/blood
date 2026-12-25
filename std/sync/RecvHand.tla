------------------------------ MODULE RecvHand ------------------------------
(***************************************************************************)
(* How a stackful task waits in recv (chan_recv_task in channel.blood).    *)
(* It links a node on the channel's waiter list in the critical section    *)
(* that shows the queue empty, and parks on the node's word. A send gives  *)
(* its item to the oldest node, in the critical section that would queue   *)
(* it, and sets the word once the lock is free. The park itself is         *)
(* TaskLot.tla: it sleeps only while the word has the value it compared.   *)
(*                                                                         *)
(* Two receivers each wait twice, with the node at one address both times, *)
(* beside three senders of one item each, a close after the last send and  *)
(* a cancel of one receiver. "waited" counts waits, so that a write to a   *)
(* node whose wait is over shows.                                          *)
(*                                                                         *)
(* Checked: every item is in exactly one place, no receiver sleeps for     *)
(* good beside an item, a close or its cancel, and nobody writes to a node *)
(* after its wait.                                                         *)
(*                                                                         *)
(* Left out: receivers that park on not_empty, such as recv_timeout. A     *)
(* node links only while none is parked. One that parks later loses        *)
(* nothing to a node, because a send that serves a node leaves the queue   *)
(* empty. Also left out: a trap, the room of a bounded channel and the     *)
(* ring, which is demoted before a node links.                             *)
(***************************************************************************)
EXTENDS Naturals, Sequences, FiniteSets

Recvs == {"a", "b"}
Sends == {"s", "t", "u"}
Wakers == Sends \cup {"close"}
None == "none"

VARIABLES q,         \* the queued items, oldest first
          list,      \* the linked receivers, oldest first
          closed, cancelled,
          state,     \* each node: "idle", "linked", "item" or "closed"
          slot,      \* the item in each node
          done,      \* the word of each node: set when its hand-off is over,
          bumped,    \* and whether a cancel changed it
          pc,        \* receivers: "look", "park", "asleep", "woken", "unlink", "settle", "rest", "over"
          waited, taken,
          spc,       \* wakers: "lock", "set", "wake", "over"
          fire,      \* the nodes that each waker claimed, with the wait it claimed
          stale      \* whether someone wrote to a node after its wait

vars == <<q, list, closed, cancelled, state, slot, done, bumped, pc, waited, taken, spc, fire, stale>>

Init ==
  /\ q = <<>> /\ list = <<>> /\ closed = FALSE /\ cancelled = FALSE /\ stale = FALSE
  /\ state = [r \in Recvs |-> "idle"] /\ slot = [r \in Recvs |-> None]
  /\ done = [r \in Recvs |-> FALSE] /\ bumped = [r \in Recvs |-> FALSE]
  /\ pc = [r \in Recvs |-> "look"] /\ waited = [r \in Recvs |-> 1] /\ taken = {}
  /\ spc = [s \in Wakers |-> "lock"] /\ fire = [s \in Wakers |-> {}]

To(r, l) == pc' = [pc EXCEPT ![r] = l]
Word(r) == done[r] \/ bumped[r]

\* The end of a wait. The next one starts with a fresh node at the same address.
End(r) ==
  /\ waited' = [waited EXCEPT ![r] = @ + 1]
  /\ To(r, IF waited[r] = 2 THEN "over" ELSE "look")
  /\ state' = [state EXCEPT ![r] = "idle"] /\ slot' = [slot EXCEPT ![r] = None]
  /\ done' = [done EXCEPT ![r] = FALSE] /\ bumped' = [bumped EXCEPT ![r] = FALSE]

\* One critical section: take an item, see the close, or link the node.
Look(r) ==
  /\ pc[r] = "look"
  /\ \/ /\ q # <<>> /\ q' = Tail(q) /\ taken' = taken \cup {Head(q)} /\ End(r) /\ UNCHANGED list
     \/ /\ q = <<>> /\ closed /\ End(r) /\ UNCHANGED <<q, list, taken>>
     \/ /\ q = <<>> /\ ~closed /\ list' = Append(list, r) /\ To(r, "park")
        /\ state' = [state EXCEPT ![r] = "linked"] /\ UNCHANGED <<q, slot, done, bumped, waited, taken>>
  /\ UNCHANGED <<closed, cancelled, spc, fire, stale>>

Park(r) ==
  /\ pc[r] = "park"
  /\ To(r, IF r = "a" /\ cancelled THEN "unlink" ELSE IF Word(r) THEN "woken" ELSE "asleep")
  /\ UNCHANGED <<q, list, closed, cancelled, state, slot, done, bumped, waited, taken, spc, fire, stale>>

Woken(r) ==
  /\ pc[r] = "woken"
  /\ To(r, IF done[r] THEN "settle" ELSE IF bumped[r] THEN "unlink" ELSE "park")
  /\ UNCHANGED <<q, list, closed, cancelled, state, slot, done, bumped, waited, taken, spc, fire, stale>>

\* A cancelled receiver takes its node back under the lock, unless a waker has claimed it.
Unlink(r) ==
  /\ pc[r] = "unlink"
  /\ IF state[r] = "linked"
       THEN list' = SelectSeq(list, LAMBDA x : x # r) /\ End(r)
       ELSE To(r, "settle") /\ UNCHANGED <<list, state, slot, done, bumped, waited>>
  /\ UNCHANGED <<q, closed, cancelled, taken, spc, fire, stale>>

\* The word says that the hand-off is over. Only then may the node go.
Settle(r) ==
  /\ pc[r] = "settle" /\ done[r]
  /\ taken' = taken \cup (IF state[r] = "item" THEN {slot[r]} ELSE {}) /\ End(r)
  /\ UNCHANGED <<q, list, closed, cancelled, spc, fire, stale>>

Send(s) ==
  /\ spc[s] = "lock"
  /\ IF list = <<>>
       THEN /\ q' = Append(q, s) /\ spc' = [spc EXCEPT ![s] = "over"] /\ UNCHANGED <<list, state, slot, fire>>
       ELSE LET r == Head(list) IN
            /\ list' = Tail(list) /\ state' = [state EXCEPT ![r] = "item"] /\ slot' = [slot EXCEPT ![r] = s]
            /\ fire' = [fire EXCEPT ![s] = {<<r, waited[r]>>}] /\ spc' = [spc EXCEPT ![s] = "set"]
            /\ UNCHANGED q
  /\ UNCHANGED <<closed, cancelled, done, bumped, pc, waited, taken, stale>>

Close ==
  /\ spc["close"] = "lock" /\ \A s \in Sends : spc[s] = "over"
  /\ closed' = TRUE /\ list' = <<>>
  /\ state' = [r \in Recvs |-> IF state[r] = "linked" THEN "closed" ELSE state[r]]
  /\ fire' = [fire EXCEPT !["close"] = {<<r, waited[r]>> : r \in {x \in Recvs : state[x] = "linked"}}]
  /\ spc' = [spc EXCEPT !["close"] = "set"]
  /\ UNCHANGED <<q, cancelled, slot, done, bumped, pc, waited, taken, stale>>

\* Set the word of a claimed node. From here its receiver may be gone.
Set(s) ==
  /\ spc[s] = "set"
  /\ done' = [r \in Recvs |-> done[r] \/ \E f \in fire[s] : f[1] = r]
  /\ stale' = (stale \/ \E f \in fire[s] : f[2] # waited[f[1]])
  /\ spc' = [spc EXCEPT ![s] = "wake"]
  /\ UNCHANGED <<q, list, closed, cancelled, state, slot, bumped, pc, waited, taken, fire>>

\* The wake names an address only. It may reach a later wait there, which looks at its word and parks again.
Wake(s) ==
  /\ spc[s] = "wake" /\ spc' = [spc EXCEPT ![s] = "over"]
  /\ pc' = [r \in Recvs |-> IF pc[r] = "asleep" /\ \E f \in fire[s] : f[1] = r THEN "woken" ELSE pc[r]]
  /\ UNCHANGED <<q, list, closed, cancelled, state, slot, done, bumped, waited, taken, fire, stale>>

\* A cancel changes the word of a wait that is registered with the scope, and wakes it.
Cancel ==
  /\ ~cancelled /\ cancelled' = TRUE
  /\ IF pc["a"] = "asleep" THEN bumped' = [bumped EXCEPT !["a"] = TRUE] /\ To("a", "woken") ELSE UNCHANGED <<bumped, pc>>
  /\ UNCHANGED <<q, list, closed, state, slot, done, waited, taken, spc, fire, stale>>

Over == (\A r \in Recvs : pc[r] = "over") /\ (\A s \in Wakers : spc[s] = "over")

Next ==
  \/ \E r \in Recvs : Look(r) \/ Park(r) \/ Woken(r) \/ Unlink(r) \/ Settle(r)
  \/ \E s \in Sends : Send(s)
  \/ \E s \in Wakers : Set(s) \/ Wake(s)
  \/ Close \/ Cancel
  \/ Over /\ UNCHANGED vars

Spec == Init /\ [][Next]_vars

----------------------------------------------------------------------------

Places(i) == Cardinality({k \in 1..Len(q) : q[k] = i}) + Cardinality({r \in Recvs : slot[r] = i})
             + (IF i \in taken THEN 1 ELSE 0)
OnePlace == \A i \in Sends : Places(i) = (IF spc[i] = "lock" THEN 0 ELSE 1)

\* A sleeper is linked beside an empty, open queue, or someone who claimed its node is still to wake it.
NoLostWake ==
  \A r \in Recvs : pc[r] = "asleep" =>
    \/ state[r] = "linked" /\ q = <<>> /\ ~closed /\ ~(r = "a" /\ cancelled)
    \/ \E s \in Wakers : spc[s] \in {"set", "wake"} /\ <<r, waited[r]>> \in fire[s]

NoStaleWrite == ~stale
=============================================================================
