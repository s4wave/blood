// node.mjs MODULE runs the checks in Node, which needs WebAssembly.promising (Node 25 or later).
import { readFileSync } from 'node:fs'
import { bloodTasks } from '../../std/rt/stask/host.mjs'
import { check } from './checks.mjs'
await check(bloodTasks, (imports) => WebAssembly.instantiate(readFileSync(process.argv[2]), imports), console.log)
