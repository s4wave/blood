----------------------------- MODULE TaskGuard -----------------------------
(***************************************************************************)
(* The guard thread of stackful tasks (sched.blood). A task that computes  *)
(* or blocks in a system call holds its worker, and tasks may hold every   *)
(* worker the CPUs have room for. The guard then makes room for more       *)
(* workers, one a look, and takes the room back once workers move again.   *)
(* It sleeps while no task waits for a worker.                             *)
(*                                                                         *)
(* A worker counts as running unless it is in the idle list. Whoever makes *)
(* work wakes or starts a worker while fewer run than there is room for,   *)
(* and wakes the guard otherwise. A worker over the room lies down.        *)
(*                                                                         *)
(* TaskWorkers.tla checks the search that one worker holds at a time. Here *)
(* a wake finds a worker in one step, or does nothing at all because it    *)
(* saw a worker search or because a task only yielded. A free worker must  *)
(* be there then, and looks at the queue before it sleeps. A deadline that *)
(* no sleeping worker keeps is a queued task here.                         *)
(*                                                                         *)
(* Checked: a queued task runs in the end although some tasks never leave  *)
(* their workers, whenever it is queued.                                   *)
(***************************************************************************)
EXTENDS Naturals

CONSTANTS Width,        \* workers the CPUs have room for
          Extra,        \* workers the guard may add
          Hogs          \* tasks that may never leave their worker

VARIABLES queued,       \* short tasks in a queue: 0 or 1
          hogs,         \* hogs in a queue
          free,         \* running workers without a hog
          held,         \* workers a hog holds
          idle,         \* workers in the idle list
          lying,        \* those of them that have yet to look for work once more
          room,         \* how many workers may run
          asleep,       \* the guard's word: TRUE while it sleeps
          pcG,          \* the guard: "sleep", "nap", "look", "kick", "settle", "down", "check"
          pcQ,          \* the thread that queues the short task: "queue", "kick", "done"
          ran           \* whether the short task ran

vars == <<queued, hogs, free, held, idle, lying, room, asleep, pcG, pcQ, ran>>

Max == Width + Extra
Running == free + held
Work == queued + hogs > 0
Min(a, b) == IF a < b THEN a ELSE b

Init ==
  /\ queued = 0 /\ hogs = Hogs /\ free = 1 /\ held = 0 /\ idle = 0 /\ lying = 0
  /\ room = Width /\ asleep = TRUE /\ pcG = "sleep" /\ pcQ = "queue" /\ ran = FALSE

\* sched_kick, given how many workers are free and held as it looks.
Kick(f, h) ==
  IF f + h >= room THEN free' = f /\ asleep' = FALSE /\ UNCHANGED <<idle, lying>>
  ELSE /\ free' = f + 1 /\ UNCHANGED asleep
       /\ IF idle > 0 THEN idle' = idle - 1 /\ lying' = Min(lying, idle - 1)
                      ELSE UNCHANGED <<idle, lying>>

(* ---- Workers ---- *)
\* Taking a task passes the search on when more work waits.
TakeHog ==
  /\ free > 0 /\ hogs > 0
  /\ hogs' = hogs - 1 /\ held' = held + 1
  /\ IF queued + hogs - 1 > 0 THEN Kick(free - 1, held + 1)
     ELSE free' = free - 1 /\ UNCHANGED <<idle, lying, asleep>>
  /\ UNCHANGED <<queued, room, pcG, pcQ, ran>>

TakeShort ==
  /\ free > 0 /\ queued > 0
  /\ queued' = 0 /\ ran' = TRUE
  /\ UNCHANGED <<hogs, free, held, idle, lying, room, asleep, pcG, pcQ>>

\* A hog may end, but nothing says it does.
HogEnds ==
  /\ held > 0 /\ held' = held - 1 /\ free' = free + 1
  /\ UNCHANGED <<queued, hogs, idle, lying, room, asleep, pcG, pcQ, ran>>

\* A worker without work, or over the room, joins the idle list, and looks again after.
LieDown ==
  /\ free > 0 /\ (~Work \/ Running > room)
  /\ free' = free - 1 /\ idle' = idle + 1 /\ lying' = lying + 1
  /\ UNCHANGED <<queued, hogs, held, room, asleep, pcG, pcQ, ran>>

LookAgain ==
  /\ lying > 0
  /\ IF ~Work THEN lying' = lying - 1 /\ UNCHANGED <<free, idle, asleep>>
     ELSE IF Running < room
          THEN lying' = lying - 1 /\ idle' = idle - 1 /\ free' = free + 1 /\ UNCHANGED asleep
          ELSE lying' = lying - 1 /\ asleep' = FALSE /\ UNCHANGED <<free, idle>>
  /\ UNCHANGED <<queued, hogs, held, room, pcG, pcQ, ran>>

(* ---- A thread that queues a task ---- *)
Queue ==
  /\ pcQ = "queue" /\ queued' = 1 /\ pcQ' = "kick"
  /\ UNCHANGED <<hogs, free, held, idle, lying, room, asleep, pcG, ran>>

KickQueued ==
  /\ pcQ = "kick" /\ pcQ' = "done"
  /\ \/ Kick(free, held)
     \/ free + lying > 0 /\ UNCHANGED <<free, idle, lying, asleep>>
  /\ UNCHANGED <<queued, hogs, held, room, pcG, ran>>

(* ---- The guard ---- *)
Rise == pcG = "sleep" /\ ~asleep /\ pcG' = "nap"
        /\ UNCHANGED <<queued, hogs, free, held, idle, lying, room, asleep, pcQ, ran>>

Nap == pcG = "nap" /\ pcG' = "look"
       /\ UNCHANGED <<queued, hogs, free, held, idle, lying, room, asleep, pcQ, ran>>

\* It counts the workers that took no task in a nap. Room grows by one a look and shrinks at once.
Look ==
  /\ pcG = "look"
  /\ room' = Min(Min(room + 1, Width + held), Max)
  /\ pcG' = "kick"
  /\ UNCHANGED <<queued, hogs, free, held, idle, lying, asleep, pcQ, ran>>

KickLooked ==
  /\ pcG = "kick"
  /\ IF Work /\ Running < room THEN Kick(free, held) ELSE UNCHANGED <<free, idle, lying, asleep>>
  /\ pcG' = "settle"
  /\ UNCHANGED <<queued, hogs, held, room, pcQ, ran>>

\* It says that it sleeps and then looks again: whoever kicked before saw it awake.
Settle ==
  /\ pcG = "settle" /\ pcG' = (IF Work /\ Running >= room THEN "nap" ELSE "down")
  /\ UNCHANGED <<queued, hogs, free, held, idle, lying, room, asleep, pcQ, ran>>

Down ==
  /\ pcG = "down" /\ asleep' = TRUE /\ pcG' = "check"
  /\ UNCHANGED <<queued, hogs, free, held, idle, lying, room, pcQ, ran>>

Check ==
  /\ pcG = "check"
  /\ IF Work /\ Running >= room THEN asleep' = FALSE /\ pcG' = "nap" ELSE asleep' = asleep /\ pcG' = "sleep"
  /\ UNCHANGED <<queued, hogs, free, held, idle, lying, room, pcQ, ran>>

\* Nothing may be left to do. Runs then says whether that was too early.
Rest == UNCHANGED vars

Guard == Rise \/ Nap \/ Look \/ KickLooked \/ Settle \/ Down \/ Check
Next == TakeHog \/ TakeShort \/ HogEnds \/ LieDown \/ LookAgain \/ Queue \/ KickQueued \/ Guard \/ Rest

Spec == Init /\ [][Next]_vars /\ WF_vars(TakeHog) /\ WF_vars(TakeShort) /\ WF_vars(LieDown)
             /\ WF_vars(LookAgain) /\ WF_vars(Queue) /\ WF_vars(KickQueued) /\ WF_vars(Guard)

Runs == <>ran
Bounded == Running + idle <= Max /\ room <= Max /\ lying <= idle
=============================================================================
