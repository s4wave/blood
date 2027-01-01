// host.mjs runs the stackful tasks of a wasm32-unknown-unknown module built by Blood.
//
//   const tasks = bloodTasks()
//   const { instance } = await WebAssembly.instantiate(bytes, { ...tasks.imports, ...yours })
//   tasks.attach(instance)
//   await tasks.call('my_export', 4n)
//
// `call` runs an export as a task, so it may wait. Call an export that never waits directly. One that
// wakes tasks, for example by sending on a channel, may be called at any time. A task keeps arrays and
// other values whose address it takes in 64 KiB of memory.
//
// It needs WebAssembly's JavaScript Promise Integration.

// macrotask runs f after the page has had a turn.
const macrotask = globalThis.setImmediate ?? (() => {
  const { port1, port2 } = new MessageChannel()
  const queue = []
  port1.onmessage = () => queue.shift()()
  return (f) => { queue.push(f); port2.postMessage(0) }
})()

const DEADLOCK = 21
const STACK_OVERFLOW = 14
// What blood_task_turn answers in a module that trapped.
const RETIRED = -1

export function bloodTasks({ sliceMs = 8 } = {}) {
  if (!WebAssembly.Suspending || !WebAssembly.promising) {
    throw new Error('this host cannot run Blood tasks: it lacks WebAssembly JavaScript Promise Integration')
  }
  let ex, run
  // Whether a task runs or a turn is already on its way.
  let busy = false
  let sliceEnd = 0
  let timer
  let failure
  // The parked tasks' resolvers, and the calls opened here, by task record.
  const parked = new Map()
  const calls = new Map()

  // explain adds the module's own reason to the engine's error.
  const explain = (error) => {
    if (!(error instanceof WebAssembly.RuntimeError)) return error
    const at = ex.__blood_last_trap_ptr?.()
    const kind = at ? new DataView(ex.memory.buffer).getInt32(at, true) & 0x7f : 0
    if (kind === DEADLOCK) return new Error('Blood code waited below JavaScript or outside a task: run the export with call()', { cause: error })
    if (kind === STACK_OVERFLOW) return new Error('a Blood task used more stack than it has', { cause: error })
    return error
  }

  // stop ends every task, because a trapped module no longer keeps its own promises, and answers how many
  // calls it rejected.
  const stop = (error) => {
    failure = error
    clearTimeout(timer)
    parked.clear()
    const open = [...calls.values()]
    calls.clear()
    for (const { reject } of open) reject(failure)
    return open.length
  }

  const fail = (error) => { if (stop(explain(error)) === 0) throw failure }

  // retire follows a trap in an export that the page called directly. Its caller has that error already.
  const retire = () => { stop(new Error('this module trapped in an export outside a task, so it can run no more')) }

  // turn retires the task that ended, if any, and lets the next one run.
  const turn = (done) => {
    if (failure) return
    let next
    try { next = ex.blood_task_turn(done) } catch (error) { return fail(error) }
    if (next === RETIRED) return retire()
    if (next === 0) {
      busy = false
      clearTimeout(timer)
      const ms = ex.blood_task_due(0)
      if (ms >= 0) timer = setTimeout(wake, Math.min(ms, 0x7fffffff))
      return
    }
    if (performance.now() < sliceEnd) return resume(next)
    macrotask(() => { sliceEnd = performance.now() + sliceMs; resume(next) })
  }

  // resume continues a parked task, or starts a new one on an empty stack.
  const resume = (task) => {
    const wakeUp = parked.get(task)
    if (wakeUp) { parked.delete(task); wakeUp() } else queueMicrotask(() => start(task))
  }

  const start = (task) => {
    if (failure) return
    const call = calls.get(task)
    if (!call) { run(task).then(() => turn(task), fail); return }
    const threw = (error) => {
      // Arguments that do not fit fail before the export begins, which harms nobody else.
      if (error instanceof WebAssembly.RuntimeError || !ex.blood_task_leave(task)) return fail(error)
      end(() => call.reject(error))
    }
    const end = (settle) => { calls.delete(task); settle(); turn(task) }
    // The export runs on the task's stack until it first parks; after that the task re-enters itself.
    ex.blood_task_enter(task)
    let ran
    try { ran = call.invoke() } catch (error) { return threw(error) }
    ran.then((value) => { ex.blood_task_leave(task); end(() => call.resolve(value)) }, threw)
  }

  // wake begins a turn unless one is under way.
  const wake = () => {
    if (busy || failure) return
    busy = true
    queueMicrotask(() => { sliceEnd = performance.now() + sliceMs; turn(0) })
  }

  return {
    imports: {
      blood: {
        suspend: new WebAssembly.Suspending((task) => {
          const wait = new Promise((resolve) => parked.set(task, resolve))
          turn(0)
          return wait
        }),
        ready: wake,
        now: (wall) => (wall ? performance.timeOrigin : 0) + performance.now(),
      },
    },
    attach(instance) {
      ex = instance.exports
      ex.__wasm_call_ctors?.()
      if (ex.blood_task_run) run = WebAssembly.promising(ex.blood_task_run)
    },
    call(name, ...args) {
      return new Promise((resolve, reject) => {
        if (failure) return reject(failure)
        const fn = ex[name]
        if (typeof fn !== 'function') return reject(new TypeError(`the module exports no function '${name}'`))
        if (!run) return resolve(fn(...args))
        const promising = WebAssembly.promising(fn)
        const task = ex.blood_task_open(0)
        if (task === 0) return reject(new Error('no memory for a Blood task'))
        calls.set(task, { invoke: () => promising(...args), resolve, reject })
      })
    },
  }
}
