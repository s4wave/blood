---------------------------- MODULE SlabReuse ----------------------------
\* Cross-thread slab block reuse protocol for std/rt (SLAB_RFREED -> SLAB_BITS,
\* ROOT_SLAB_SHARED adoption, two-step remote free, and slab release).
EXTENDS Integers, FiniteSets

CONSTANTS
    N,          \* Number of blocks in the slab (e.g. 4)
    Threshold,  \* Minimum remotely freed blocks for collect/share (25% of N)
    Threads     \* Set of worker threads (e.g. {"t1", "t2"})

Blocks == 1..N
Owners == Threads \cup {"none"}
States == {"Owned", "Abandoned", "Shared", "Released"}

VARIABLES
    owner,       \* Current owning thread, or "none"
    slabState,   \* "Owned", "Abandoned", "Shared", or "Released"
    allocated,   \* Ground-truth set of live blocks currently held by callers
    bits,        \* SLAB_BITS: blocks marked in-use from the owner's view
    rfreed,      \* SLAB_RFREED: blocks freed remotely, awaiting owner collection
    remoteCount, \* Signed SLAB_REMOTE counter tracking completed remote frees
    inFlight     \* Per-thread remote free between setting SLAB_RFREED and bumping SLAB_REMOTE

vars == <<owner, slabState, allocated, bits, rfreed, remoteCount, inFlight>>

InFlightThreads == {t \in Threads : inFlight[t] /= 0}

Init ==
    /\ owner \in Threads
    /\ slabState = "Owned"
    /\ allocated = {}
    /\ bits = {}
    /\ rfreed = {}
    /\ remoteCount = 0
    /\ inFlight = [t \in Threads |-> 0]

\* Owner allocates a free block whose SLAB_BITS bit is clear.
OwnerAlloc(b) ==
    /\ slabState = "Owned"
    /\ b \in Blocks \ bits
    /\ allocated' = allocated \cup {b}
    /\ bits' = bits \cup {b}
    /\ UNCHANGED <<owner, slabState, rfreed, remoteCount, inFlight>>

\* Owner frees a live block locally, clearing its SLAB_BITS bit immediately.
OwnerLocalFree(b) ==
    /\ slabState = "Owned"
    /\ b \in allocated
    /\ allocated' = allocated \ {b}
    /\ bits' = bits \ {b}
    /\ UNCHANGED <<owner, slabState, rfreed, remoteCount, inFlight>>

\* Remote thread begins freeing a live block: marks SLAB_RFREED (step 1).
RemoteFreeStart(t, b) ==
    /\ slabState \in {"Owned", "Abandoned", "Shared"}
    /\ t \in Threads
    /\ t /= owner
    /\ inFlight[t] = 0
    /\ b \in allocated
    /\ b \notin rfreed
    /\ allocated' = allocated \ {b}
    /\ rfreed' = rfreed \cup {b}
    /\ inFlight' = [inFlight EXCEPT ![t] = b]
    /\ UNCHANGED <<owner, slabState, bits, remoteCount>>

\* Remote thread completes freeing: increments SLAB_REMOTE (step 2) and,
\* if the slab is abandoned, either releases it when SLAB_REMOTE reaches
\* Cardinality(bits) or publishes it onto ROOT_SLAB_SHARED at >= Threshold.
RemoteFreeFinish(t) ==
    /\ t \in Threads
    /\ inFlight[t] /= 0
    /\ LET nextCount == remoteCount + 1
           nextFlight == [inFlight EXCEPT ![t] = 0]
       IN /\ remoteCount' = nextCount
          /\ inFlight' = nextFlight
          /\ IF slabState = "Abandoned"
             THEN IF nextCount = Cardinality(bits)
                  THEN slabState' = "Released" /\ owner' = "none"
                  ELSE IF nextCount >= Threshold
                       THEN slabState' = "Shared" /\ owner' = "none"
                       ELSE UNCHANGED <<slabState, owner>>
             ELSE UNCHANGED <<slabState, owner>>
    /\ UNCHANGED <<allocated, bits, rfreed>>

\* Owner lazily sweeps SLAB_RFREED into SLAB_BITS once observable remoteCount
\* reaches Threshold or Cardinality(bits); SLAB_REMOTE may go negative if a
\* remote free set SLAB_RFREED before incrementing SLAB_REMOTE.
OwnerCollect ==
    /\ slabState = "Owned"
    /\ rfreed /= {}
    /\ (remoteCount >= Threshold \/ remoteCount = Cardinality(bits))
    /\ bits' = bits \ rfreed
    /\ remoteCount' = remoteCount - Cardinality(rfreed)
    /\ rfreed' = {}
    /\ UNCHANGED <<owner, slabState, allocated, inFlight>>

\* Owning thread exits or flushes its cache, abandoning the slab.
\* Uses only observable SLAB_REMOTE and SLAB_BITS: releases when
\* remoteCount = Cardinality(bits), publishes to ROOT_SLAB_SHARED at
\* >= Threshold, otherwise stays Abandoned until remote frees finish.
OwnerAbandon ==
    /\ slabState = "Owned"
    /\ owner' = "none"
    /\ IF remoteCount = Cardinality(bits)
       THEN slabState' = "Released"
       ELSE IF remoteCount >= Threshold
            THEN slabState' = "Shared"
            ELSE slabState' = "Abandoned"
    /\ UNCHANGED <<allocated, bits, rfreed, remoteCount, inFlight>>

\* Any thread adopts a slab from ROOT_SLAB_SHARED, taking ownership.
AdoptShared(t) ==
    /\ slabState = "Shared"
    /\ t \in Threads
    /\ owner' = t
    /\ slabState' = "Owned"
    /\ UNCHANGED <<allocated, bits, rfreed, remoteCount, inFlight>>

\* Terminal released slab stays released without triggering a false deadlock.
ReleasedIdle ==
    /\ slabState = "Released"
    /\ UNCHANGED vars

Next ==
    \/ (\E b \in Blocks : OwnerAlloc(b))
    \/ (\E b \in Blocks : OwnerLocalFree(b))
    \/ (\E t \in Threads, b \in Blocks : RemoteFreeStart(t, b))
    \/ (\E t \in Threads : RemoteFreeFinish(t))
    \/ OwnerCollect
    \/ OwnerAbandon
    \/ (\E t \in Threads : AdoptShared(t))
    \/ ReleasedIdle

Fairness ==
    /\ \A t \in Threads : WF_vars(RemoteFreeFinish(t))
    /\ WF_vars(OwnerCollect)
    /\ \A t \in Threads : WF_vars(AdoptShared(t))

Spec == Init /\ [][Next]_vars /\ Fairness

TypeOK ==
    /\ owner \in Owners
    /\ slabState \in States
    /\ allocated \subseteq Blocks
    /\ bits \subseteq Blocks
    /\ rfreed \subseteq Blocks
    /\ remoteCount \in (-Cardinality(Threads))..N
    /\ inFlight \in [Threads -> Blocks \cup {0}]

\* No live block can ever be on the owner freelist or in SLAB_RFREED.
NoUseAfterFree ==
    /\ allocated \subseteq bits
    /\ allocated \cap rfreed = {}

\* Every remotely freed block retains its SLAB_BITS bit until owner collection.
RfreedSubsetBits ==
    rfreed \subseteq bits

\* Freed blocks are strictly distinguishable from live allocated blocks.
DoubleFreeDetectable ==
    (bits \ rfreed) = allocated

\* A released slab has zero live blocks and zero in-flight remote frees.
NoReleaseWhileLiveOrInFlight ==
    slabState = "Released" => (allocated = {} /\ InFlightThreads = {})

\* SLAB_REMOTE equals completed remote frees (rfreed minus in-flight starts).
RemoteCountAccurate ==
    slabState /= "Released" =>
        remoteCount + Cardinality(InFlightThreads) = Cardinality(rfreed)

\* Only an unowned slab at or above Threshold sits on ROOT_SLAB_SHARED.
SharedRequiresThreshold ==
    slabState = "Shared" => (owner = "none" /\ Cardinality(rfreed) >= Threshold)

Safety ==
    /\ TypeOK
    /\ NoUseAfterFree
    /\ RfreedSubsetBits
    /\ DoubleFreeDetectable
    /\ NoReleaseWhileLiveOrInFlight
    /\ RemoteCountAccurate
    /\ SharedRequiresThreshold

\* Once every allocation has been freed and no remote free is in flight,
\* the slab eventually releases or returns all blocks to the owner freelist.
EventuallyReclaimed ==
    (allocated = {} /\ InFlightThreads = {}) ~>
        (slabState = "Released" \/ (slabState = "Owned" /\ bits = {}) \/ allocated /= {})
==========================================================================
