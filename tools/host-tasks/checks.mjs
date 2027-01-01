// checks.mjs holds what stackful tasks must do in a page. It runs in Node and in browsers alike.
export async function check(bloodTasks, load, log) {
  const open = async () => {
    const tasks = bloodTasks()
    let poke = () => {}
    const { instance } = await load({ ...tasks.imports, env: { page_poke: () => poke() } })
    tasks.attach(instance)
    return { tasks, ex: instance.exports, onPoke: (f) => { poke = f } }
  }
  const want = (what, got, ok) => {
    if (!ok) throw new Error(`${what}: got ${got}`)
    log(`ok ${what}: ${got}`)
  }
  const { tasks, ex } = await open()
  let v = await tasks.call('w_consumer_first', 4n)
  want('an actor that waits first sums its inbox', v, v === 10n)
  v = await tasks.call('w_stack', 300n)
  want('300 tasks keep their own stacks', v, v === 300n)
  v = (await Promise.all([1n, 2n, 3n, 4n].map((n) => tasks.call('w_consumer_first', n)))).join()
  want('calls wait side by side', v, v === '1,3,6,10')
  v = await tasks.call('w_sleep', 60n)
  want('two sleeps of 60 ms overlap', v, v >= 59n && v < 115n)

  v = await tasks.call('w_timed', 40n)
  want('waits with a deadline last until something ends them', v, v === 7n)
  v = await tasks.call('w_select', 500n)
  want('one wait serves two channels', v, v === 124750n)

  // A call that cannot start fails alone, while another waits.
  const waiting = tasks.call('w_sleep', 60n)
  const refused = await Promise.all([
    tasks.call('w_typo').catch((error) => error),
    tasks.call('w_consumer_first', 4).catch((error) => error),
  ])
  want('a call that cannot start is refused', refused, refused.every((e) => e instanceof TypeError))
  v = await waiting
  want('the others go on', v, v >= 59n)

  // The page must keep its turns while 10,000 tasks start, wait and wake.
  let ticks = 0
  let last = performance.now()
  let worst = 0
  const beat = setInterval(() => {
    const now = performance.now()
    worst = Math.max(worst, now - last)
    last = now
    ticks++
  }, 1)
  const start = performance.now()
  v = await tasks.call('w_crowd', 10000n, 500n)
  const took = performance.now() - start
  clearInterval(beat)
  want('10,000 tasks wait and wake', v, v === 10000n)
  want('the page stays responsive: ticks', ticks, ticks > 50)
  log(`crowd took ${took.toFixed(0)} ms, longest gap between turns ${worst.toFixed(0)} ms, memory ${(ex.memory.buffer.byteLength / 1048576).toFixed(0)} MiB`)
  await tasks.call('w_hops', 2000n)
  log(`hop ${await tasks.call('w_hops', 50000n)} ns`)

  // Outside a task nothing could end the wait.
  const other = await open()
  let message = ''
  const asleep = other.tasks.call('w_sleep', 50n).catch((error) => error)
  await new Promise((resolve) => setTimeout(resolve, 10))
  try { other.ex.w_consumer_first(4n) } catch (error) { message = String(error) }
  want('a wait outside a task traps', message, message.includes('RuntimeError'))
  message = String(await asleep)
  want('that trap ends the calls still waiting', message, message.includes('trapped in an export outside a task'))
  message = String(await other.tasks.call('w_sleep', 1n).catch((error) => error))
  want('and refuses later ones', message, message.includes('trapped in an export outside a task'))

  // JavaScript that a task calls holds the page until it returns, so nothing could end this wait either.
  const nested = await open()
  let inner
  nested.onPoke(() => { try { nested.ex.w_consumer_first(4n) } catch (error) { inner = error; throw error } })
  message = String(await nested.tasks.call('w_poke').catch((error) => error))
  want('a wait below JavaScript traps', message, inner instanceof WebAssembly.RuntimeError && message.includes('call()'))
}
