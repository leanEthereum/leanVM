import LeanVMTests.Programs.Support

/-!
# The verifiers' fixture program

`crates/stable_prover/lean_vm_core/tests/verifiers/fixture.rs` and the chain cases of
`scripts/export-rust.sh`: a two-block Keccak and a loop of field arithmetic, long enough that every
table and the Keccak reduction are exercised, at each step count its users take (`chain<steps>`).
Its public input is computed by `fixture.rs`.
-/

namespace LeanVMTests.Programs.Chain

open LeanVM.Parameters LeanVM.Core LeanVM.Dsl LeanVMTests.Programs

/-- `mix(value, tag)`: `value` at `tag = 0`, else `value·g + value`. A jump's condition is in `K`, here a `g`-power. -/
guest_fn mix (value tag : Word) : Ex := do
  vm_if tag == 0 then
    vm_return value
  let vg ← val (value * GEN)
  return vg + value

/-- The program at `n` loop steps: the digest of 160 bytes (two blocks, the second read in the odd layout), then `chain[g^{j+1}] = mix(chain[g^j] + g^j, g^j) + g^j`; published: the chain's end and `mix(digest[1], 1)`. -/
def chain (n : Nat) : TestProgram where
  name := s!"chain{n}"
  program := [("main", [mainOf do
    let digest ← B.stackBuf 2
    keccak_cells (.words ((List.replicate 5 [lit 5, lit 7]).flatten.map .const)) digest
    let ch ← B.heap (n + 1)
    ch[GEN ^ 0] := digest[0]
    for index in mul_range 1 (GEN ^ n) carrying ch do
      let q ← val (ch * index)
      let s ← val (q[GEN ^ 0] + index)
      let m ← mix.call s index
      q[GEN] := m + index
    let last ← val ch[GEN ^ n]
    let one ← val 1
    let m ← mix.call digest[1] one
    publish last m]),
    ("mix", [mix])]

/-- The step counts: the fixture's own and `export-rust.sh`'s chain cases. -/
def steps : List Nat := [4, 16, 300, 1000, 5000, 16384]

/-- The fixture program at each step count. -/
def all : List TestProgram := steps.map chain

end LeanVMTests.Programs.Chain
