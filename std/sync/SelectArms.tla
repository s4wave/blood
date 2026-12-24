----------------------------- MODULE SelectArms -----------------------------
(***************************************************************************)
(* The channel arms of wait_any (channel.blood, io_slot.blood). Two tasks  *)
(* each wait to send on one channel and receive on the other, beside a     *)
(* plain sender, a plain receiver, timeouts and a close. Every step below  *)
(* that touches a channel is one critical section of its lock. Channels    *)
(* hold one item.                                                          *)
(*                                                                         *)
(* A task in Mixed also waits for a signal, first in its list. A list with *)
(* a descriptor waits like that: a source only says that something is      *)
(* ready, and the task then takes the first ready source of its list. A    *)
(* send arm names itself, because a receiver may have taken its item.      *)
(*                                                                         *)
(* Checked: an item is always in exactly one place, a wait completes at    *)
(* most one arm, no wait sleeps while one of its arms could finish, and a  *)
(* wait that reports the signal has sent nothing.                          *)
(***************************************************************************)
EXTENDS Naturals, Sequences, FiniteSets

Chans == {"a", "b"}
Sels == {"s", "t"}
Arms == {1, 2}
Mixed == {"s"}
Extra == {"p", "r"}   \* the plain sender's items

\* Arm 1 sends the task's own item, arm 2 receives.
ArmChan(x, i) == IF (x = "s") = (i = 1) THEN "a" ELSE "b"

VARIABLES q,        \* each channel's queue
          list,     \* each channel's waiter list: <<task, arm>>, oldest first
          closed,   \* channels that are closed
          claim,    \* each wait's claim word: 0, an arm, 3 for a timeout, or 4 for a look at the list
          sig,      \* whether the task's signal came
          out,      \* what a finished wait reports: an arm, 3 for a timeout or 4 for the signal
          offer,    \* whether the task's item is still in its send arm
          got,      \* the item in the task's receive arm, or "none"
          pc,       \* each task: "reg1", "reg2", "sleep", "un1", "un2", "end", "done"
          taken,    \* items the plain receiver has
          plain     \* items the plain sender still has

vars == <<q, list, closed, claim, sig, out, offer, got, pc, taken, plain>>

Init ==
  /\ q = [c \in Chans |-> <<>>] /\ list = [c \in Chans |-> <<>>] /\ closed = {}
  /\ sig = [x \in Sels |-> FALSE] /\ out = [x \in Sels |-> 0]
  /\ claim = [x \in Sels |-> 0] /\ offer = [x \in Sels |-> TRUE]
  /\ got = [x \in Sels |-> "none"] /\ pc = [x \in Sels |-> "reg1"]
  /\ taken = {} /\ plain = Extra

CanFinish(x, i) ==
  LET c == ArmChan(x, i) IN
  \/ c \in closed
  \/ i = 1 /\ q[c] = <<>>
  \/ i = 2 /\ q[c] # <<>>

\* What a source writes into the claim word for arm i of task x.
Tag(x, i) == IF x \in Mixed /\ i = 2 THEN 4 ELSE i

\* The oldest waiter on c that no other source has claimed, or 0. The ones before it are dropped.
Live(c) == {k \in 1..Len(list[c]) : claim[list[c][k][1]] = 0}
First(c) == IF Live(c) = {} THEN 0 ELSE CHOOSE k \in Live(c) : \A j \in Live(c) : k <= j
After(c, k) == IF k = 0 THEN <<>> ELSE SubSeq(list[c], k + 1, Len(list[c]))

(* ---- A wait: register both arms, sleep on the claim, unlink both, finish. ---- *)
Register(x, i) ==
  /\ pc[x] = IF i = 1 THEN "reg1" ELSE "reg2"
  /\ LET c == ArmChan(x, i) IN
     IF claim[x] # 0 THEN
       /\ pc' = [pc EXCEPT ![x] = "sleep"]
       /\ UNCHANGED <<list, claim>>
     ELSE IF CanFinish(x, i) THEN
       /\ claim' = [claim EXCEPT ![x] = Tag(x, i)]
       /\ pc' = [pc EXCEPT ![x] = "sleep"]
       /\ UNCHANGED list
     ELSE
       /\ list' = [list EXCEPT ![c] = Append(@, <<x, i>>)]
       /\ pc' = [pc EXCEPT ![x] = IF i = 1 THEN "reg2" ELSE "sleep"]
       /\ UNCHANGED claim
  /\ UNCHANGED <<q, closed, sig, out, offer, got, taken, plain>>

Signal(x) ==
  /\ x \in Mixed /\ ~sig[x] /\ sig' = [sig EXCEPT ![x] = TRUE]
  /\ claim' = [claim EXCEPT ![x] = IF @ = 0 THEN 4 ELSE @]
  /\ UNCHANGED <<q, list, closed, out, offer, got, pc, taken, plain>>

Timeout(x) ==
  /\ pc[x] = "sleep" /\ claim[x] = 0
  /\ claim' = [claim EXCEPT ![x] = 3]
  /\ UNCHANGED <<q, list, closed, sig, out, offer, got, pc, taken, plain>>

Wake(x) ==
  /\ pc[x] = "sleep" /\ claim[x] # 0
  /\ pc' = [pc EXCEPT ![x] = "un1"]
  /\ UNCHANGED <<q, list, closed, claim, sig, out, offer, got, taken, plain>>

Unlink(x, i) ==
  /\ pc[x] = IF i = 1 THEN "un1" ELSE "un2"
  /\ LET c == ArmChan(x, i) IN
     list' = [list EXCEPT ![c] = SelectSeq(@, LAMBDA n : n # <<x, i>>)]
  /\ pc' = [pc EXCEPT ![x] = IF i = 1 THEN "un2" ELSE "end"]
  /\ UNCHANGED <<q, closed, claim, sig, out, offer, got, taken, plain>>

\* An arm that claimed itself finishes with an ordinary send or receive, which can find that another
\* task was faster. Then the wait starts again.
\* A mixed wait looks at its list instead, unless its item went out. 5: nothing is ready any more.
Pick(x) ==
  IF x \notin Mixed \/ claim[x] = 3 \/ (claim[x] = 1 /\ ~offer[x]) THEN claim[x]
  ELSE IF sig[x] THEN 4
  ELSE IF ~offer[x] \/ CanFinish(x, 1) THEN 1
  ELSE IF got[x] # "none" \/ CanFinish(x, 2) THEN 2
  ELSE 5
Again(x) == claim' = [claim EXCEPT ![x] = 0] /\ pc' = [pc EXCEPT ![x] = "reg1"]
Done(x) == claim' = claim /\ pc' = [pc EXCEPT ![x] = "done"]

(* A send under the lock: to the oldest receive waiter while the queue is empty, else into it. *)
SendTo(c, item) ==
  LET k == IF q[c] = <<>> THEN First(c) ELSE 0 IN
  IF k # 0 THEN
    LET y == list[c][k][1] IN
    /\ got' = [got EXCEPT ![y] = item]
    /\ list' = [list EXCEPT ![c] = After(c, k)]
    /\ q' = q
  ELSE
    /\ q' = [q EXCEPT ![c] = Append(@, item)]
    /\ list' = [list EXCEPT ![c] = IF q[c] = <<>> THEN <<>> ELSE @]
    /\ got' = got
SendClaim(c, base) ==
  LET k == IF q[c] = <<>> THEN First(c) ELSE 0 IN
  IF k # 0 THEN [base EXCEPT ![list[c][k][1]] = Tag(list[c][k][1], list[c][k][2])] ELSE base

(* A receive under the lock: take the item, then admit the oldest send waiter's. *)
RecvFrom(c) ==
  LET k == First(c) IN
  IF k # 0 THEN
    LET y == list[c][k][1] IN
    /\ q' = [q EXCEPT ![c] = <<y>>]
    /\ offer' = [offer EXCEPT ![y] = FALSE]
    /\ list' = [list EXCEPT ![c] = After(c, k)]
  ELSE
    /\ q' = [q EXCEPT ![c] = <<>>]
    /\ offer' = offer
    /\ list' = [list EXCEPT ![c] = <<>>]
RecvClaim(c, base) ==
  LET k == First(c) IN
  IF k # 0 THEN [base EXCEPT ![list[c][k][1]] = Tag(list[c][k][1], list[c][k][2])] ELSE base

End(x) ==
  /\ pc[x] = "end"
  /\ LET i == Pick(x)
         c == IF i \in Arms THEN ArmChan(x, i) ELSE "a" IN
     \/ /\ i = 5 /\ Again(x) /\ UNCHANGED <<q, list, offer, got>>
     \/ /\ i \in {3, 4} \/ (i = 1 /\ ~offer[x]) \/ (i = 2 /\ got[x] # "none")
        /\ Done(x) /\ UNCHANGED <<q, list, offer, got>>
     \/ /\ i = 1 /\ offer[x] /\ c \in closed
        /\ Done(x) /\ UNCHANGED <<q, list, offer, got>>
     \/ /\ i = 1 /\ offer[x] /\ c \notin closed /\ q[c] = <<>>
        /\ SendTo(c, x) /\ claim' = SendClaim(c, claim)
        /\ offer' = [offer EXCEPT ![x] = FALSE] /\ pc' = [pc EXCEPT ![x] = "done"]
     \/ /\ i = 1 /\ offer[x] /\ c \notin closed /\ q[c] # <<>>
        /\ Again(x) /\ UNCHANGED <<q, list, offer, got>>
     \/ /\ i = 2 /\ got[x] = "none" /\ q[c] # <<>>
        /\ RecvFrom(c) /\ claim' = RecvClaim(c, claim)
        /\ got' = [got EXCEPT ![x] = Head(q[c])] /\ pc' = [pc EXCEPT ![x] = "done"]
     \/ /\ i = 2 /\ got[x] = "none" /\ q[c] = <<>> /\ c \in closed
        /\ Done(x) /\ UNCHANGED <<q, list, offer, got>>
     \/ /\ i = 2 /\ got[x] = "none" /\ q[c] = <<>> /\ c \notin closed
        /\ Again(x) /\ UNCHANGED <<q, list, offer, got>>
  /\ out' = [out EXCEPT ![x] = IF pc'[x] = "done" THEN Pick(x) ELSE 0]
  /\ UNCHANGED <<closed, sig, taken, plain>>

(* ---- The others. ---- *)
PlainSend ==
  /\ "a" \notin closed /\ q["a"] = <<>>
  /\ \E m \in plain : SendTo("a", m) /\ plain' = plain \ {m}
  /\ claim' = SendClaim("a", claim)
  /\ UNCHANGED <<closed, sig, out, offer, pc, taken>>

PlainRecv ==
  /\ q["a"] # <<>>
  /\ taken' = taken \cup {Head(q["a"])}
  /\ RecvFrom("a") /\ claim' = RecvClaim("a", claim)
  /\ UNCHANGED <<closed, sig, out, got, pc, plain>>

Close(c) ==
  /\ c \notin closed
  /\ closed' = closed \cup {c}
  /\ claim' = [x \in Sels |-> IF claim[x] = 0 /\ \E k \in 1..Len(list[c]) : list[c][k][1] = x
                              THEN Tag(x, CHOOSE i \in Arms : \E k \in 1..Len(list[c]) : list[c][k] = <<x, i>>)
                              ELSE claim[x]]
  /\ list' = [list EXCEPT ![c] = <<>>]
  /\ UNCHANGED <<q, sig, out, offer, got, pc, taken, plain>>

Finished == \A x \in Sels : pc[x] = "done"

Next ==
  \/ \E x \in Sels : \/ \E i \in Arms : Register(x, i) \/ Unlink(x, i)
                     \/ Signal(x) \/ Timeout(x) \/ Wake(x) \/ End(x)
  \/ PlainSend \/ PlainRecv \/ \E c \in Chans : Close(c)
  \/ Finished /\ UNCHANGED vars

Spec == Init /\ [][Next]_vars

(* ---- What holds. ---- *)
InQueue(m) == {c \in Chans : \E k \in 1..Len(q[c]) : q[c][k] = m}
Held(m) == {x \in Sels : got[x] = m}
Places(m) ==
  Cardinality(InQueue(m)) + Cardinality(Held(m)) + (IF m \in taken THEN 1 ELSE 0)
    + (IF m \in Extra THEN (IF m \in plain THEN 1 ELSE 0) ELSE (IF offer[m] THEN 1 ELSE 0))
OnePlace == \A m \in Sels \cup Extra : Places(m) = 1

Fits == \A c \in Chans : Len(q[c]) <= 1

OneArm == \A x \in Sels : /\ ~offer[x] => claim[x] = Tag(x, 1) \/ out[x] = 1
                          /\ got[x] # "none" => claim[x] = Tag(x, 2) \/ out[x] = 2

\* A wait that reports its signal left the item where it was.
Truth == \A x \in Sels : out[x] = 4 => offer[x]

\* A task whose wait is unclaimed and fully registered has no arm that could finish.
NoLostWake == \A x \in Sels : (pc[x] = "sleep" /\ claim[x] = 0) => \A i \in Arms : ~CanFinish(x, i)
=============================================================================
