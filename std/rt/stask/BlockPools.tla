---------------------------- MODULE BlockPools ----------------------------
\* Classified blocking helper pools for std/rt/stask: four independent class
\* queues (Files, Names, User, Log), lingering server lifecycle, queued
\* cancellation, and detachable heap-record ownership.
EXTENDS Naturals, FiniteSets

CONSTANTS
    Classes,    \* {"Files", "Names", "User", "Log"}
    Calls       \* 1..2

ServerStates == {"Exited", "Starting", "Running", "Idle"}
CallKinds    == {"Stack", "Heap"}
CallStates   == {"Free", "Queued", "Running", "Ended", "Left", "Freed"}

VARIABLES
    srvState,       \* [Classes -> ServerStates]
    srvCall,        \* [Classes -> Calls \cup {0}]
    callClass,      \* [Calls -> Classes \cup {"none"}]
    callKind,       \* [Calls -> CallKinds]
    callState,      \* [Calls -> CallStates]
    callerWaiting,  \* [Calls -> BOOLEAN]: TRUE while caller stack frame is parked
    freedCount      \* [Calls -> 0..2]: frees performed in current call lifecycle

vars == <<srvState, srvCall, callClass, callKind, callState, callerWaiting, freedCount>>

QueuedIn(c) == {k \in Calls : callClass[k] = c /\ callState[k] = "Queued"}

Init ==
    /\ srvState = [c \in Classes |-> "Exited"]
    /\ srvCall = [c \in Classes |-> 0]
    /\ callClass = [k \in Calls |-> "none"]
    /\ callKind = [k \in Calls |-> "Stack"]
    /\ callState = [k \in Calls |-> "Free"]
    /\ callerWaiting = [k \in Calls |-> FALSE]
    /\ freedCount = [k \in Calls |-> 0]

\* Caller submits call k to class c as a Stack (blocking/blocking_cancel) or
\* Heap (detachable blocking_leave) record. Spawns a server if class c is Exited.
Enqueue(k, c, kind) ==
    /\ k \in Calls
    /\ c \in Classes
    /\ kind \in CallKinds
    /\ callState[k] = "Free"
    /\ callClass' = [callClass EXCEPT ![k] = c]
    /\ callKind' = [callKind EXCEPT ![k] = kind]
    /\ callState' = [callState EXCEPT ![k] = "Queued"]
    /\ callerWaiting' = [callerWaiting EXCEPT ![k] = TRUE]
    /\ freedCount' = [freedCount EXCEPT ![k] = 0]
    /\ srvState' = [srvState EXCEPT ![c] = IF @ = "Exited" THEN "Starting" ELSE @]
    /\ UNCHANGED srvCall

\* Caller cancels a call that is still Queued (before any server dequeues it),
\* taking the record back immediately and freeing it once.
CallerCancelQueued(k) ==
    /\ k \in Calls
    /\ callState[k] = "Queued"
    /\ callerWaiting[k] = TRUE
    /\ callState' = [callState EXCEPT ![k] = "Freed"]
    /\ callClass' = [callClass EXCEPT ![k] = "none"]
    /\ callKind' = [callKind EXCEPT ![k] = "Stack"]
    /\ callerWaiting' = [callerWaiting EXCEPT ![k] = FALSE]
    /\ freedCount' = [freedCount EXCEPT ![k] = @ + 1]
    /\ UNCHANGED <<srvState, srvCall>>

\* Server for class c dequeues a queued call k from its own class queue.
ServerClaim(c, k) ==
    /\ c \in Classes
    /\ k \in QueuedIn(c)
    /\ srvState[c] \in {"Starting", "Idle"}
    /\ srvCall[c] = 0
    /\ srvState' = [srvState EXCEPT ![c] = "Running"]
    /\ srvCall' = [srvCall EXCEPT ![c] = k]
    /\ callState' = [callState EXCEPT ![k] = "Running"]
    /\ UNCHANGED <<callClass, callKind, callerWaiting, freedCount>>

\* A Starting server whose queued call was cancelled before claim enters Idle linger.
ServerStartEmpty(c) ==
    /\ c \in Classes
    /\ srvState[c] = "Starting"
    /\ QueuedIn(c) = {}
    /\ srvCall[c] = 0
    /\ srvState' = [srvState EXCEPT ![c] = "Idle"]
    /\ UNCHANGED <<srvCall, callClass, callKind, callState, callerWaiting, freedCount>>

\* Caller detaches from a running Heap (blocking_leave) call without freeing it;
\* free ownership transfers to the server running call k.
CallerLeave(k) ==
    /\ k \in Calls
    /\ callKind[k] = "Heap"
    /\ callState[k] = "Running"
    /\ callerWaiting[k] = TRUE
    /\ callState' = [callState EXCEPT ![k] = "Left"]
    /\ callerWaiting' = [callerWaiting EXCEPT ![k] = FALSE]
    /\ UNCHANGED <<srvState, srvCall, callClass, callKind, freedCount>>

\* Server finishes call k. If the caller is still waiting (Running), marks Ended
\* so caller frees it; if the caller already left (Left), server frees the Heap record.
ServerFinish(c) ==
    /\ c \in Classes
    /\ srvState[c] = "Running"
    /\ srvCall[c] /= 0
    /\ LET k == srvCall[c]
       IN /\ srvState' = [srvState EXCEPT ![c] = "Idle"]
          /\ srvCall' = [srvCall EXCEPT ![c] = 0]
          /\ IF callState[k] = "Left"
             THEN /\ callState' = [callState EXCEPT ![k] = "Freed"]
                  /\ callClass' = [callClass EXCEPT ![k] = "none"]
                  /\ callKind' = [callKind EXCEPT ![k] = "Stack"]
                  /\ freedCount' = [freedCount EXCEPT ![k] = @ + 1]
             ELSE /\ callState' = [callState EXCEPT ![k] = "Ended"]
                  /\ UNCHANGED <<callClass, callKind, freedCount>>
    /\ UNCHANGED callerWaiting

\* Waiting caller observes Ended, returns from the blocking call, and frees record once.
CallerCollectEnded(k) ==
    /\ k \in Calls
    /\ callState[k] = "Ended"
    /\ callerWaiting[k] = TRUE
    /\ callState' = [callState EXCEPT ![k] = "Freed"]
    /\ callClass' = [callClass EXCEPT ![k] = "none"]
    /\ callKind' = [callKind EXCEPT ![k] = "Stack"]
    /\ callerWaiting' = [callerWaiting EXCEPT ![k] = FALSE]
    /\ freedCount' = [freedCount EXCEPT ![k] = @ + 1]
    /\ UNCHANGED <<srvState, srvCall>>

\* Linger timer expires for an Idle server only when its class queue is empty.
ServerLingerExpire(c) ==
    /\ c \in Classes
    /\ srvState[c] = "Idle"
    /\ QueuedIn(c) = {}
    /\ srvCall[c] = 0
    /\ srvState' = [srvState EXCEPT ![c] = "Exited"]
    /\ UNCHANGED <<srvCall, callClass, callKind, callState, callerWaiting, freedCount>>

\* Terminal idle state once every call is freed and every server has exited.
AllIdle ==
    /\ \A k \in Calls : callState[k] = "Freed"
    /\ \A c \in Classes : srvState[c] = "Exited"
    /\ UNCHANGED vars

Next ==
    \/ (\E k \in Calls, c \in Classes, kind \in CallKinds : Enqueue(k, c, kind))
    \/ (\E k \in Calls : CallerCancelQueued(k))
    \/ (\E c \in Classes, k \in Calls : ServerClaim(c, k))
    \/ (\E c \in Classes : ServerStartEmpty(c))
    \/ (\E k \in Calls : CallerLeave(k))
    \/ (\E c \in Classes : ServerFinish(c))
    \/ (\E k \in Calls : CallerCollectEnded(k))
    \/ (\E c \in Classes : ServerLingerExpire(c))
    \/ AllIdle

Fairness ==
    /\ \A c \in Classes, k \in Calls : WF_vars(ServerClaim(c, k))
    /\ \A c \in Classes : WF_vars(ServerStartEmpty(c))
    /\ \A c \in Classes : WF_vars(ServerFinish(c))
    /\ \A k \in Calls : WF_vars(CallerCollectEnded(k))
    /\ \A c \in Classes : WF_vars(ServerLingerExpire(c))

Spec == Init /\ [][Next]_vars /\ Fairness

TypeOK ==
    /\ srvState \in [Classes -> ServerStates]
    /\ srvCall \in [Classes -> Calls \cup {0}]
    /\ callClass \in [Calls -> Classes \cup {"none"}]
    /\ callKind \in [Calls -> CallKinds]
    /\ callState \in [Calls -> CallStates]
    /\ callerWaiting \in [Calls -> BOOLEAN]
    /\ freedCount \in [Calls -> 0..2]

\* A server never accesses a Stack call record after its caller returned.
NoStackUAF ==
    \A k \in Calls :
        (callKind[k] = "Stack" /\ callState[k] \in {"Running", "Left"}) =>
            callerWaiting[k] = TRUE

\* Every call record (Stack or detachable Heap) is freed at most once per lifecycle.
NoDoubleFree ==
    \A k \in Calls : freedCount[k] <= 1

\* Each class server executes only calls belonging to its own class.
ClassIsolation ==
    \A c \in Classes : srvCall[c] /= 0 => callClass[srvCall[c]] = c

\* No queued call is ever stranded with an Exited server in its class.
NoStrandedCall ==
    \A c \in Classes : QueuedIn(c) /= {} => srvState[c] /= "Exited"

\* Every Running or Left call is actively owned by its class server.
RunningHasServer ==
    \A k \in Calls :
        callState[k] \in {"Running", "Left"} =>
            (callClass[k] \in Classes /\ srvCall[callClass[k]] = k /\ srvState[callClass[k]] = "Running")

Safety ==
    /\ TypeOK
    /\ NoStackUAF
    /\ NoDoubleFree
    /\ ClassIsolation
    /\ NoStrandedCall
    /\ RunningHasServer

\* Every active call eventually completes and frees its record cleanly.
EveryCallCompletes ==
    \A k \in Calls :
        (callState[k] \in {"Queued", "Running", "Ended", "Left"}) ~>
            (callState[k] = "Freed")
==========================================================================
