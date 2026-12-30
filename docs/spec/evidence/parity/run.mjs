// Usage: node run.mjs path/to/module.wasm
import { readFileSync } from "node:fs";
const module = await WebAssembly.compile(readFileSync(process.argv[2]));
console.log("imports:", WebAssembly.Module.imports(module).length);
const { exports } = await WebAssembly.instantiate(module, {});
exports.__wasm_call_ctors?.();
const run = (seed, steps) => BigInt.asUintN(64, exports.bl_run(seed, steps));
for (let s = 0n; s < 6n; s++) console.log(`${s} ${run(s, 1000n)}`);
const t = performance.now();
const r = run(1n, 1000000n);
console.log(`1000000 calls: ${r} in ${Math.round(performance.now() - t)} ms`);
