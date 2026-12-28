--------------------------- MODULE BlockDeadline ---------------------------
(***************************************************************************)
(* Stack-allocated BlockScope, DeadlineRecord, and cancel_carrier protocol *)
(* for std/tasks:                                                          *)
(*   - DeadlineRecord timer-heap lock & firing-pin wait race (lot.blood /  *)
(*     fiber_deadline_end) with stale-write detection after stack pop;     *)
(*   - cancel_carrier parent CancelHub lock & firing-pin drain race        *)
(*     (std/tasks.blood CancelWaitCore.firing / cancel_wait_detach);       *)
(*   - shielded scopes orthogonal to NonCut/Cut, isolating parent cancel   *)
(*     while still allowing the inner scope's own DeadlineRecord to fire;  *)
(*   - non-dropping channel hand-off vs. deadline/cancel cut race.         *)
(***************************************************************************)
EXTENDS Naturals

Modes       == {"NonCut", "Cut"}
Locks       == {"free", "timer", "caller"}
HubLocks    == {"free", "parent", "caller"}
CallerPcs   == {
    "waiting",
    "td_timer_lock", "td_timer_check", "td_timer_wait", "td_timer_parked",
    "td_carrier_lock", "td_carrier_check", "td_carrier_wait",
    "exit", "exited"
}
FirePcs     == {"idle", "locked", "firing", "clearing", "done"}
ItemStates  == {"None", "InChannel", "HandedToWaiter", "Delivered"}
Outcomes    == {"Pending", "Item", "Empty", "Timeout", "Cut", "Cancelled"}

VARIABLES
    scopeMode,      \* "NonCut" (with_deadline) or "Cut" (with_deadline_cut)
    shielded,       \* TRUE inside shielded() { with_deadline*(...) }
    stackLive,      \* TRUE while caller frame holding BlockScope/records is live
    callerPc,       \* Caller task state machine
    timerLock,      \* Timer heap spinlock (S_TIMER_LOCK)
    timerLinked,    \* TRUE while DeadlineRecord is linked in timer heap
    timerFiring,    \* TRUE while timer holds firing pin on stack DeadlineRecord
    timerPc,        \* Timer keeper state machine
    timerUaf,       \* TRUE if timer touches stack DeadlineRecord after ~stackLive
    hubLock,        \* Parent/external CancelHub lock
    carrierLinked,  \* TRUE while cancel_carrier node is linked on parent hub
    carrierFiring,  \* TRUE while parent fire holds CancelWaitCore.firing pin
    carrierDetached,\* TRUE if parent fire detached cancel_carrier under hubLock
    parentPc,       \* Parent/external canceller state machine
    carrierUaf,     \* TRUE if parent fire touches stack carrier after ~stackLive
    scopeCancelled, \* TRUE when BlockScope's own cancel cell is set
    chanItem,       \* Channel/waiter item hand-off state
    outcome         \* BlockScope return outcome

vars == <<
    scopeMode, shielded, stackLive, callerPc,
    timerLock, timerLinked, timerFiring, timerPc, timerUaf,
    hubLock, carrierLinked, carrierFiring, carrierDetached, parentPc, carrierUaf,
    scopeCancelled, chanItem, outcome
>>

DeadlineFired == timerPc \in {"clearing", "done"}

Init ==
    /\ scopeMode \in Modes
    /\ shielded \in BOOLEAN
    /\ stackLive = TRUE
    /\ callerPc = "waiting"
    /\ timerLock = "free"
    /\ timerLinked = TRUE
    /\ timerFiring = FALSE
    /\ timerPc = "idle"
    /\ timerUaf = FALSE
    /\ hubLock = "free"
    /\ carrierLinked = ~shielded
    /\ carrierFiring = FALSE
    /\ carrierDetached = FALSE
    /\ parentPc = "idle"
    /\ carrierUaf = FALSE
    /\ scopeCancelled = FALSE
    /\ chanItem = "None"
    /\ outcome = "Pending"

(* ---- Channel & Waiter Body Inside BlockScope ---- *)

\* Sender enqueues an item while the waiter is active.
ChannelSend ==
    /\ callerPc = "waiting"
    /\ chanItem = "None"
    /\ chanItem' = "InChannel"
    /\ UNCHANGED <<scopeMode, shielded, stackLive, callerPc,
                   timerLock, timerLinked, timerFiring, timerPc, timerUaf,
                   hubLock, carrierLinked, carrierFiring, carrierDetached, parentPc, carrierUaf,
                   scopeCancelled, outcome>>

\* Waiter takes the item from the channel; may race with deadline/cancel.
WaiterRecvItem ==
    /\ callerPc = "waiting"
    /\ chanItem = "InChannel"
    /\ chanItem' = "HandedToWaiter"
    /\ UNCHANGED <<scopeMode, shielded, stackLive, callerPc,
                   timerLock, timerLinked, timerFiring, timerPc, timerUaf,
                   hubLock, carrierLinked, carrierFiring, carrierDetached, parentPc, carrierUaf,
                   scopeCancelled, outcome>>

\* Once handed an item, BlockScope cannot push it back into the channel and
\* must deliver it even if a deadline or cancel fired concurrently.
WaiterFinishWithItem ==
    /\ callerPc = "waiting"
    /\ chanItem = "HandedToWaiter"
    /\ chanItem' = "Delivered"
    /\ outcome' = "Item"
    /\ callerPc' = "td_timer_lock"
    /\ UNCHANGED <<scopeMode, shielded, stackLive,
                   timerLock, timerLinked, timerFiring, timerPc, timerUaf,
                   hubLock, carrierLinked, carrierFiring, carrierDetached, parentPc, carrierUaf,
                   scopeCancelled>>

\* Waiter's parked wait is cut by deadline or parent/carrier cancel with no
\* item received. Any unreceived item stays in the channel.
WaiterCutByCancel ==
    /\ callerPc = "waiting"
    /\ scopeCancelled = TRUE
    /\ chanItem \in {"None", "InChannel"}
    /\ outcome' = IF DeadlineFired
                  THEN IF scopeMode = "NonCut" THEN "Timeout" ELSE "Cut"
                  ELSE "Cancelled"
    /\ callerPc' = "td_timer_lock"
    /\ UNCHANGED <<scopeMode, shielded, stackLive,
                   timerLock, timerLinked, timerFiring, timerPc, timerUaf,
                   hubLock, carrierLinked, carrierFiring, carrierDetached, parentPc, carrierUaf,
                   scopeCancelled, chanItem>>

\* Body finishes normally without blocking on a channel item.
WaiterCompleteEmpty ==
    /\ callerPc = "waiting"
    /\ chanItem \in {"None", "InChannel"}
    /\ outcome' = "Empty"
    /\ callerPc' = "td_timer_lock"
    /\ UNCHANGED <<scopeMode, shielded, stackLive,
                   timerLock, timerLinked, timerFiring, timerPc, timerUaf,
                   hubLock, carrierLinked, carrierFiring, carrierDetached, parentPc, carrierUaf,
                   scopeCancelled, chanItem>>

(* ---- Timer Keeper (lot.blood / DeadlineRecord) ---- *)

\* Acquire timer heap lock when the DeadlineRecord is due and still linked.
TimerLock ==
    /\ timerPc = "idle"
    /\ timerLinked = TRUE
    /\ timerLock = "free"
    /\ timerLock' = "timer"
    /\ timerPc' = "locked"
    /\ UNCHANGED <<scopeMode, shielded, stackLive, callerPc,
                   timerLinked, timerFiring, timerUaf,
                   hubLock, carrierLinked, carrierFiring, carrierDetached, parentPc, carrierUaf,
                   scopeCancelled, chanItem, outcome>>

\* Under heap lock: pop DeadlineRecord, mark TIMER_FIRING on the stack record,
\* then release the heap lock.
TimerPopAndRelease ==
    /\ timerPc = "locked"
    /\ timerLinked' = FALSE
    /\ timerFiring' = TRUE
    /\ timerUaf' = (timerUaf \/ ~stackLive)
    /\ timerLock' = "free"
    /\ timerPc' = "firing"
    /\ UNCHANGED <<scopeMode, shielded, stackLive, callerPc,
                   hubLock, carrierLinked, carrierFiring, carrierDetached, parentPc, carrierUaf,
                   scopeCancelled, chanItem, outcome>>

\* Outside heap lock: execute deadline callback to cancel BlockScope (even when
\* shielded, since a shielded scope still respects its own DeadlineRecord).
TimerFireCallback ==
    /\ timerPc = "firing"
    /\ scopeCancelled' = TRUE
    /\ timerUaf' = (timerUaf \/ ~stackLive)
    /\ timerPc' = "clearing"
    /\ UNCHANGED <<scopeMode, shielded, stackLive, callerPc,
                   timerLock, timerLinked, timerFiring,
                   hubLock, carrierLinked, carrierFiring, carrierDetached, parentPc, carrierUaf,
                   chanItem, outcome>>

\* Final touch of stack DeadlineRecord: clear firing pin and wake a caller
\* parked in teardown waiting for firing == FALSE.
TimerClearFiring ==
    /\ timerPc = "clearing"
    /\ timerFiring' = FALSE
    /\ timerUaf' = (timerUaf \/ ~stackLive)
    /\ timerPc' = "done"
    /\ callerPc' = IF callerPc = "td_timer_parked" THEN "td_timer_wait" ELSE callerPc
    /\ UNCHANGED <<scopeMode, shielded, stackLive,
                   timerLock, timerLinked,
                   hubLock, carrierLinked, carrierFiring, carrierDetached, parentPc, carrierUaf,
                   scopeCancelled, chanItem, outcome>>

(* ---- Caller Timer Teardown (timer_cancel_slow / fiber_deadline_end) ---- *)

CallerTimerLock ==
    /\ callerPc = "td_timer_lock"
    /\ timerLock = "free"
    /\ timerLock' = "caller"
    /\ callerPc' = "td_timer_check"
    /\ UNCHANGED <<scopeMode, shielded, stackLive,
                   timerLinked, timerFiring, timerPc, timerUaf,
                   hubLock, carrierLinked, carrierFiring, carrierDetached, parentPc, carrierUaf,
                   scopeCancelled, chanItem, outcome>>

\* Under heap lock: if still linked, unlink and proceed; otherwise release lock
\* and wait until timerFiring clears.
CallerTimerCheckAndUnlock ==
    /\ callerPc = "td_timer_check"
    /\ IF timerLinked
       THEN /\ timerLinked' = FALSE
            /\ callerPc' = "td_carrier_lock"
       ELSE /\ UNCHANGED timerLinked
            /\ callerPc' = "td_timer_wait"
    /\ timerLock' = "free"
    /\ UNCHANGED <<scopeMode, shielded, stackLive,
                   timerFiring, timerPc, timerUaf,
                   hubLock, carrierLinked, carrierFiring, carrierDetached, parentPc, carrierUaf,
                   scopeCancelled, chanItem, outcome>>

\* Wait loop on timerFiring: park if still firing, proceed once FALSE.
CallerTimerWaitCheck ==
    /\ callerPc = "td_timer_wait"
    /\ callerPc' = IF timerFiring THEN "td_timer_parked" ELSE "td_carrier_lock"
    /\ UNCHANGED <<scopeMode, shielded, stackLive,
                   timerLock, timerLinked, timerFiring, timerPc, timerUaf,
                   hubLock, carrierLinked, carrierFiring, carrierDetached, parentPc, carrierUaf,
                   scopeCancelled, chanItem, outcome>>

(* ---- Parent/External CancelHub Fire (cancel_hub_detach_tree / wake) ---- *)

\* Parent/external scope may cancel at any time, even after BlockScope exits.
ParentLock ==
    /\ parentPc = "idle"
    /\ hubLock = "free"
    /\ hubLock' = "parent"
    /\ parentPc' = "locked"
    /\ UNCHANGED <<scopeMode, shielded, stackLive, callerPc,
                   timerLock, timerLinked, timerFiring, timerPc, timerUaf,
                   carrierLinked, carrierFiring, carrierDetached, carrierUaf,
                   scopeCancelled, chanItem, outcome>>

\* Under hub lock: if cancel_carrier is linked, detach it and set firing pin
\* before releasing hub lock; otherwise nothing on the stack to touch.
ParentDetachAndRelease ==
    /\ parentPc = "locked"
    /\ IF carrierLinked
       THEN /\ carrierLinked' = FALSE
            /\ carrierFiring' = TRUE
            /\ carrierDetached' = TRUE
            /\ carrierUaf' = (carrierUaf \/ ~stackLive)
            /\ parentPc' = "firing"
       ELSE /\ UNCHANGED <<carrierLinked, carrierFiring, carrierDetached, carrierUaf>>
            /\ parentPc' = "done"
    /\ hubLock' = "free"
    /\ UNCHANGED <<scopeMode, shielded, stackLive, callerPc,
                   timerLock, timerLinked, timerFiring, timerPc, timerUaf,
                   scopeCancelled, chanItem, outcome>>

\* Outside hub lock: carry cancellation into the inner BlockScope.
ParentFireCarrierCallback ==
    /\ parentPc = "firing"
    /\ scopeCancelled' = TRUE
    /\ carrierUaf' = (carrierUaf \/ ~stackLive)
    /\ parentPc' = "clearing"
    /\ UNCHANGED <<scopeMode, shielded, stackLive, callerPc,
                   timerLock, timerLinked, timerFiring, timerPc, timerUaf,
                   hubLock, carrierLinked, carrierFiring, carrierDetached,
                   chanItem, outcome>>

\* Final touch of stack cancel_carrier: drop CancelWaitCore.firing pin.
ParentClearCarrierFiring ==
    /\ parentPc = "clearing"
    /\ carrierFiring' = FALSE
    /\ carrierUaf' = (carrierUaf \/ ~stackLive)
    /\ parentPc' = "done"
    /\ UNCHANGED <<scopeMode, shielded, stackLive, callerPc,
                   timerLock, timerLinked, timerFiring, timerPc, timerUaf,
                   hubLock, carrierLinked, carrierDetached,
                   scopeCancelled, chanItem, outcome>>

(* ---- Caller Carrier Teardown (cancel_wait_detach / cancel_wait_drain) ---- *)

\* Shielded scopes never linked a cancel_carrier onto the parent hub.
CallerCarrierSkip ==
    /\ callerPc = "td_carrier_lock"
    /\ shielded = TRUE
    /\ callerPc' = "exit"
    /\ UNCHANGED <<scopeMode, shielded, stackLive,
                   timerLock, timerLinked, timerFiring, timerPc, timerUaf,
                   hubLock, carrierLinked, carrierFiring, carrierDetached, parentPc, carrierUaf,
                   scopeCancelled, chanItem, outcome>>

CallerCarrierLock ==
    /\ callerPc = "td_carrier_lock"
    /\ shielded = FALSE
    /\ hubLock = "free"
    /\ hubLock' = "caller"
    /\ callerPc' = "td_carrier_check"
    /\ UNCHANGED <<scopeMode, shielded, stackLive,
                   timerLock, timerLinked, timerFiring, timerPc, timerUaf,
                   carrierLinked, carrierFiring, carrierDetached, parentPc, carrierUaf,
                   scopeCancelled, chanItem, outcome>>

\* Under hub lock: if still linked, unlink and proceed; otherwise release lock
\* and drain CancelWaitCore.firing before popping the stack frame.
CallerCarrierCheckAndUnlock ==
    /\ callerPc = "td_carrier_check"
    /\ IF carrierLinked
       THEN /\ carrierLinked' = FALSE
            /\ callerPc' = "exit"
       ELSE /\ UNCHANGED carrierLinked
            /\ callerPc' = "td_carrier_wait"
    /\ hubLock' = "free"
    /\ UNCHANGED <<scopeMode, shielded, stackLive,
                   timerLock, timerLinked, timerFiring, timerPc, timerUaf,
                   carrierFiring, carrierDetached, parentPc, carrierUaf,
                   scopeCancelled, chanItem, outcome>>

\* Drain loop (cancel_wait_drain): proceed only once carrierFiring == FALSE.
CallerCarrierWaitDone ==
    /\ callerPc = "td_carrier_wait"
    /\ carrierFiring = FALSE
    /\ callerPc' = "exit"
    /\ UNCHANGED <<scopeMode, shielded, stackLive,
                   timerLock, timerLinked, timerFiring, timerPc, timerUaf,
                   hubLock, carrierLinked, carrierFiring, carrierDetached, parentPc, carrierUaf,
                   scopeCancelled, chanItem, outcome>>

(* ---- Scope Stack Frame Pop ---- *)

\* Pop the caller's stack frame holding BlockScope, DeadlineRecord, and
\* cancel_carrier. Safety follows strictly from the lock and firing protocols.
CallerPopStack ==
    /\ callerPc = "exit"
    /\ callerPc' = "exited"
    /\ stackLive' = FALSE
    /\ UNCHANGED <<scopeMode, shielded,
                   timerLock, timerLinked, timerFiring, timerPc, timerUaf,
                   hubLock, carrierLinked, carrierFiring, carrierDetached, parentPc, carrierUaf,
                   scopeCancelled, chanItem, outcome>>

\* Quiescent idle step when parked on a firing pin or after exit; EventuallyExits
\* verifies the caller never stalls permanently before exiting.
Idle ==
    /\ callerPc \in {"td_timer_parked", "td_carrier_wait", "exited"}
    /\ UNCHANGED vars

Next ==
    \/ ChannelSend
    \/ WaiterRecvItem
    \/ WaiterFinishWithItem
    \/ WaiterCutByCancel
    \/ WaiterCompleteEmpty
    \/ TimerLock
    \/ TimerPopAndRelease
    \/ TimerFireCallback
    \/ TimerClearFiring
    \/ CallerTimerLock
    \/ CallerTimerCheckAndUnlock
    \/ CallerTimerWaitCheck
    \/ ParentLock
    \/ ParentDetachAndRelease
    \/ ParentFireCarrierCallback
    \/ ParentClearCarrierFiring
    \/ CallerCarrierSkip
    \/ CallerCarrierLock
    \/ CallerCarrierCheckAndUnlock
    \/ CallerCarrierWaitDone
    \/ CallerPopStack
    \/ Idle

Fairness ==
    /\ WF_vars(TimerLock)
    /\ WF_vars(TimerPopAndRelease)
    /\ WF_vars(TimerFireCallback)
    /\ WF_vars(TimerClearFiring)
    /\ WF_vars(ParentDetachAndRelease)
    /\ WF_vars(ParentFireCarrierCallback)
    /\ WF_vars(ParentClearCarrierFiring)
    /\ WF_vars(WaiterFinishWithItem)
    /\ WF_vars(WaiterCutByCancel)
    /\ WF_vars(CallerTimerLock)
    /\ WF_vars(CallerTimerCheckAndUnlock)
    /\ WF_vars(CallerTimerWaitCheck)
    /\ WF_vars(CallerCarrierSkip)
    /\ WF_vars(CallerCarrierLock)
    /\ WF_vars(CallerCarrierCheckAndUnlock)
    /\ WF_vars(CallerCarrierWaitDone)
    /\ WF_vars(CallerPopStack)

Spec == Init /\ [][Next]_vars /\ Fairness

(* ---- Safety & Liveness Properties ---- *)

TypeOK ==
    /\ scopeMode \in Modes
    /\ shielded \in BOOLEAN
    /\ stackLive \in BOOLEAN
    /\ callerPc \in CallerPcs
    /\ timerLock \in Locks
    /\ timerLinked \in BOOLEAN
    /\ timerFiring \in BOOLEAN
    /\ timerPc \in FirePcs
    /\ timerUaf \in BOOLEAN
    /\ hubLock \in HubLocks
    /\ carrierLinked \in BOOLEAN
    /\ carrierFiring \in BOOLEAN
    /\ carrierDetached \in BOOLEAN
    /\ parentPc \in FirePcs
    /\ carrierUaf \in BOOLEAN
    /\ scopeCancelled \in BOOLEAN
    /\ chanItem \in ItemStates
    /\ outcome \in Outcomes

\* Timer never touches stack DeadlineRecord / BlockScope after stack pop.
NoTimerStackUAF == ~timerUaf

\* Parent cancel never touches stack cancel_carrier / BlockScope after stack pop.
NoCarrierStackUAF == ~carrierUaf

\* A received channel item is never stranded or discarded once the body finishes.
NoDroppedItem ==
    /\ callerPc /= "waiting" => chanItem /= "HandedToWaiter"
    /\ (chanItem = "Delivered") <=> (outcome = "Item")

\* Timeout / Cut is only returned when the own deadline fired and no item was taken.
TimeoutOnlyWhenCut ==
    outcome \in {"Timeout", "Cut"} => (DeadlineFired /\ chanItem \in {"None", "InChannel"})

\* Shielded isolates BlockScope from parent cancel (only its own deadline cancels it).
ShieldIsolatesParentCancel ==
    (shielded /\ ~DeadlineFired) => ~scopeCancelled

\* A scope's own DeadlineRecord firing always cancels the inner BlockScope, even if shielded.
OwnDeadlineCancelsScope ==
    DeadlineFired => scopeCancelled

\* If parent cancel detached cancel_carrier and finished firing it, the cancel reached BlockScope.
NoLostCarrierCancel ==
    (parentPc = "done" /\ carrierDetached) => scopeCancelled

\* Every BlockScope eventually drains timer and carrier teardown and pops its stack frame.
EventuallyExits ==
    <>(callerPc = "exited" /\ ~stackLive)
=============================================================================
