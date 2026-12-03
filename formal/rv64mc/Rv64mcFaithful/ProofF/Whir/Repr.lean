/-
  Rv64mcFaithful.ProofF.Whir.Repr

  **Track W's representations and argument predicates** (`waves.md` 2.2, `Whir.lean`'s W half), over the shared
  `VecAtH` (`Shared/Repr/Vec.lean`). They live in track W's area until the lead moves them to
  `Shared/Repr/Whir.lean` (where track T owns `RingWeightAtH`), so that no shared module is edited by a wave.

  * `abuf n`: what one allocation of `n` bytes charges, `alignSize n`, and nothing for `n = 0` (`RawVec` does not
    allocate an empty buffer).
  * `SlotH env sp a n`: a result's slot of `n` bytes at `a`, 8-aligned, in the caller's frame (at or above the
    callee's `sp`, below the stack window's end).
  * `ProtH env live sp a n`: the `n` bytes from `a` are safe from a callee whose stack pointer is `sp`: outside its
    stack and the allocator's static, and inside a block in use wherever they are in the heap, so that no allocation
    or free in the callee touches them.
  * `WordsH env live sp m a ws`: the words `ws` from `a`, 8-aligned, readable (`ReadOk`) and safe (`ProtH`).
  * `SubspaceAtH m a s bs`: the `Subspace` `s` at `a` (`roots`, then `inverses`, two `Vec<K>`), owning `bs`.
  * `WhirConfigAtH env m a c bs`: the `WhirConfig` `c` at `a`: `log_inv_rates` and `folds` as `Vec<usize>` owning
    `bs`, `queries` a slice whose words are in `env.data`.
  * `FreshH live live' bufs`: the live set on return is `bufs` added to the entry's, every block of `bufs` new.

  ## Main definitions

  * `abuf`, `SlotH`, `ProtH`, `WordsH`, `SubspaceAtH`, `WhirConfigAtH`, `OffBlocksH`, `FreshH`
-/

import Rv64mcFaithful.ProofF.Shared.Repr.Vec
import Rv64mcFaithful.ProofF.Shared.Contracts.Mem
import Rv64mc.Model.Whir

namespace Rv64mc.ProofF.Whir

open RiscvZkvm.Rv64 Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Shared

/-- **One allocation's charge**: `alignSize n`, nothing for an empty buffer. -/
def abuf (n : Nat) : Nat := if n = 0 then 0 else alignSize n

/-- **A result's slot** of `n` bytes at `a`: 8-aligned, in the caller's frame. -/
def SlotH (sp a : Word) (n : Nat) : Prop :=
  a.toNat % 8 = 0 ∧ sp.toNat ≤ a.toNat ∧ a.toNat + n ≤ 0xc0000000

/-- **`n` bytes from `a` safe from a callee** at `sp`: outside its stack and the allocator's static, and inside a
block in use wherever they are in the heap. -/
def ProtH (env : EnvH) (live : List Hole) (sp a : Word) (n : Nat) : Prop :=
  a.toNat + n < 2 ^ 64 ∧ ∀ x : Word, a.toNat ≤ x.toNat → x.toNat < a.toNat + n →
    ¬ (env.stackLimit.toNat ≤ x.toNat ∧ x.toNat < sp.toNat) ∧
    ¬ (env.alloc.heap ≤ x.toNat ∧ x.toNat < env.alloc.heap + env.alloc.statSize) ∧
    (env.alloc.bottom ≤ x.toNat → x.toNat < env.alloc.top → ∃ b ∈ live, b.Mem x.toNat)

/-- **The words `ws` from `a`**, 8-aligned, readable by a callee at `sp` and safe from it. -/
def WordsH (env : EnvH) (live : List Hole) (sp : Word) (m : MachineState) (a : Word) (ws : List Word) : Prop :=
  a.toNat % 8 = 0 ∧ ReadOk env sp a (8 * ws.length) ∧ ProtH env live sp a (8 * ws.length) ∧
    ∀ k (h : k < ws.length), m.getMem (a + BitVec.ofNat 64 (8 * k)) = ws[k]

/-- **The `Subspace` `s` at `a`**: its `roots` and `inverses` as `Vec<K>`s, owning `bs`, the roots' blocks first. -/
def SubspaceAtH (m : MachineState) (a : Word) (s : Model.SubspaceRust) (bs : List Hole) : Prop :=
  ∃ bs₁ bs₂, KVecAtH m (a + BitVec.ofNat 64 GenF.Layouts.Subspace.roots) (s.roots.map BF64.toBitVec) bs₁ ∧
    KVecAtH m (a + BitVec.ofNat 64 GenF.Layouts.Subspace.inverses) (s.inverses.map BF64.toBitVec) bs₂ ∧
    bs = bs₁ ++ bs₂

/-- **The `WhirConfig` `c` at `a`**: `log_inv_rates` and `folds` as `Vec<usize>`s owning `bs` (the rates' blocks
first), `queries` a `&'static [usize]` (pointer, then length) whose words are static data (`env.data`), so each is
8-aligned, in a window and kept by every later state with `env.Static`. -/
def WhirConfigAtH (env : EnvH) (m : MachineState) (a : Word) (c : Model.WhirConfigRust) (bs : List Hole) : Prop :=
  (∃ bs₁ bs₂, UsizeVecAtH m (a + BitVec.ofNat 64 GenF.Layouts.WhirConfig.log_inv_rates) c.logInvRates bs₁ ∧
    UsizeVecAtH m (a + BitVec.ofNat 64 GenF.Layouts.WhirConfig.folds) c.folds bs₂ ∧ bs = bs₁ ++ bs₂) ∧
  m.getMem (a + BitVec.ofNat 64 (GenF.Layouts.WhirConfig.queries + GenF.Layouts.SliceE.len)) =
    BitVec.ofNat 64 c.queries.length ∧
  ∀ k (h : k < c.queries.length),
    (m.getMem (a + BitVec.ofNat 64 (GenF.Layouts.WhirConfig.queries + GenF.Layouts.SliceE.ptr)) +
      BitVec.ofNat 64 (8 * k), BitVec.ofNat 64 c.queries[k]) ∈ env.data

/-- **`n` bytes from `a` in none of the blocks `bs`** (a callee's owned blocks, which it may write or free). -/
def OffBlocksH (bs : List Hole) (a : Word) (n : Nat) : Prop :=
  ∀ b ∈ bs, b.stop ≤ a.toNat ∨ a.toNat + n ≤ b.addr

/-- **The blocks a call returns**: the live set on return is `bufs` added to the entry's, each of them new. -/
def FreshH (live live' bufs : List Hole) : Prop :=
  live'.Perm (bufs ++ live) ∧ ∀ b ∈ bufs, b ∉ live

/-- **`OffFree` gives `ProtH`** for a callee at `sp`, where the range does not wrap, the live blocks lie in the heap
and the range is outside the callee's stack. -/
theorem ProtH.of_offFree {env : EnvH} {live : List Hole} {sp a : Word} {n : Nat} (h : OffFree env live a n)
    (hw : a.toNat + n < 2 ^ 64)
    (hlive : ∀ b ∈ live, env.alloc.bottom ≤ b.addr ∧ b.addr + b.size ≤ env.alloc.top)
    (hsp : a.toNat + n ≤ env.stackLimit.toNat ∨ sp.toNat ≤ a.toNat) : ProtH env live sp a n := by
  have hok := env.alloc_ok
  unfold AllocEnv.Ok at hok
  refine ⟨hw, fun x h1 h2 => ?_⟩
  rcases h with h0 | ⟨hh, hs⟩ | ⟨b, hb, hba, hbs⟩
  · omega
  · exact ⟨by omega, by omega, fun _ _ => by omega⟩
  · have := hlive b hb
    exact ⟨by omega, by omega, fun _ _ => ⟨b, hb, by simp only [Hole.Mem, Hole.stop]; omega⟩⟩

end Rv64mc.ProofF.Whir
