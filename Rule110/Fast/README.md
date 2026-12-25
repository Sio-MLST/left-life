# Fast, proved computation

`step` on an infinite row is the definition and is hopeless to compute with. Here a stretch of row is packed into one
number, which Lean's kernel can step and compare in a few operations. Theorems carry the result back to `step`.

| You want to | Use |
|---|---|
| run a stretch of row | `PackedRow` (`bitRun`; `bitTrace` if you need every step) |
| compare two runs | `CompareRows` (`bitsAgree`, `evolve_of_check`) |
| handle a row that repeats | `PeriodicRow`; `PeriodicEnds` if only the two ends repeat |
| run a collision | `CollisionRun` (`runOf`, `collideOk`, `collide_sound`) |
| check a stored collision | `CollisionCheck`, `CollisionCheckSlips` |
| compute a value once | `memo x : T := e` (also proves `x_eq`) |
| move a fact elsewhere | `../Rule/Translation`, `../Rule/LightCone` |

- `found x : T := e` searches while compiling and proves nothing: check what it returns.
- Only small, fixed computations. The encoding is unary, so never compute anything whose size depends on the machine
  or its input.
- To profile one file: `timeout 30s lake env lean -DElab.async=false -Dtrace.profiler=true path/to/File.lean`

## Where the build is slow
A clean build takes under three minutes on 4 cores. `Run/Cluster/Rejects`, `RejectsJ` and `ReadsN` take 35 to 45 s
each, mostly the `hands_*` kernel checks of a second collision. `Run/Cluster/Accepts` takes about 60 s, mostly its three
`pair_ok` checks. `right_runs` in `Run/Tile` takes about 10 s.
A check that walks every step of a run once per phase can often walk it once: see `marginB_of_lows` and `pair_ok`.
`precompileModules` in the lake file does not work here (build cycle).
