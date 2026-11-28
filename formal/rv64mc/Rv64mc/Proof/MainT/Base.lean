/-
  Rv64mc.Proof.MainT.Base

  The objects `main`'s total proof (`MainSpecT`, `Final/MainSpecT.lean`) carries between its cuts, and how each is
  kept. `main` (`guest/src/main.rs`) decodes the input into a `Bytecode`, the public input and a `Proof`, then calls
  `verify_execution` (214), whose precondition is `walk`'s (`WalkT.Ctx`): the bytecode `BcT`, the proof `ProofT` and
  its openings `OpeningsT`. The openings are built in two nested loops into buffers `main` allocates, each written
  after the buffers it points to: `Grow M X` (`NEXT` not lower, the words below `NEXT` in `M` kept) carries what was
  built across every step that writes only above `NEXT` or in the frame, and the `store` lemmas across the stores of
  a path's header (`PathT`) and a phase's (`PathsT`), which lie apart from what earlier paths and phases read.

  ## Main definitions

  * `Grow`, `MBuf` (a buffer `main` allocated), `Done`, `DoneP`

  ## Main results

  * `Grow.trans`, `Grow.setMem`, `Grow.frame`, `BcT.keepG`, `pathT_grow`, `pathT_store`, `pathsT_grow`,
    `pathsT_store`, `Done.grow`, `Done.store`, `DoneP.grow`, `DoneP.store`
-/

import Rv64mc.Proof.WalkT.KeepPre
import Rv64mc.Proof.Runtime.InputDigestBT

namespace Rv64mc.Proof.MainT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT BufT)
open Rv64mc.Proof.Layout.FormReprT (vecT_keep vecT_buf)
open Rv64mc.Proof.Transcript.MerkleT (PathT PathsT OpeningsT SliceKT)
open Rv64mc.Proof.WalkT (BcT)

variable {env : Env}

/-- **`X` grew from `M`**: `NEXT` not lower, every word below `M`'s `NEXT` kept. -/
def Grow (env : Env) (M X : MachineState) : Prop :=
  (env.next M).toNat ≤ (env.next X).toNat ∧ ∀ b : Word, b.toNat < (env.next M).toNat → X.getMem b = M.getMem b

theorem Grow.refl (M : MachineState) : Grow env M M := ⟨Nat.le_refl _, fun _ _ => rfl⟩

theorem Grow.trans {M X Y : MachineState} (h1 : Grow env M X) (h2 : Grow env X Y) : Grow env M Y :=
  ⟨h1.1.trans h2.1, fun b hb => (h2.2 b (by have := h1.1; omega)).trans (h1.2 b hb)⟩

/-- A store at or above `NEXT` (not `NEXT` itself) keeps `Grow`. -/
theorem Grow.setMem {M X : MachineState} {a v : Word} (h : Grow env M X) (ha : (env.next M).toNat ≤ a.toNat)
    (hn : a ≠ env.nextAddr) : Grow env M (X.setMem a v) := by
  refine ⟨by rw [Tactic.next_setMem hn]; exact h.1, fun b hb => ?_⟩
  rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]
  exact h.2 b hb

/-- A store into the stack window keeps `Grow`. -/
theorem Grow.setMem_stack {M X : MachineState} {a v : Word} (h : Grow env M X) (hnx : (env.next M).toNat ≤
    env.heapEnd.toNat) (ha : env.stackLimit.toNat ≤ a.toNat) : Grow env M (X.setMem a v) := by
  have := env.layout
  exact h.setMem (by omega) (Tactic.ne_of_toNat (by omega))

/-- **A call keeps `Grow`**, writing of what lies below `M`'s `NEXT` nothing. -/
theorem Grow.frame {M X Y : MachineState} {sp : Word} {out : Word → Prop} (h : Grow env M X)
    (hf : env.Frame sp out X Y) (hnx : (env.next M).toNat ≤ env.heapEnd.toNat)
    (hout : ∀ a, out a → (env.next M).toNat ≤ a.toNat) : Grow env M Y := by
  have hlay := env.layout
  refine ⟨h.1.trans hf.1, fun b hb => ?_⟩
  rw [hf.2.2 b fun hw => ?_]
  · exact h.2 b hb
  rcases hw with hw | hw | hw | hw
  · omega
  · have := h.1; omega
  · subst hw; omega
  · have := hout b hw; omega

/-- **The bytecode kept** by a memory that grew and keeps its `64` bytes. -/
theorem BcT.keepG {top a : Word} {M X : MachineState} (h : BcT env M top a) (hg : Grow env M X)
    (hk : ∀ b : Word, a.toNat ≤ b.toNat → b.toNat < a.toNat + 64 → X.getMem b = M.getMem b) :
    BcT env X top a := by
  obtain ⟨hw, hal, ho, hv, hb⟩ := h
  have ha := ho.2
  simp only [Layouts.Bytecode.byteSize] at ha
  have ep : vecPtr X a = vecPtr M a := by
    simp only [vecPtr, Layouts.Vec.ptr]
    have e : (a + BitVec.ofNat 64 8).toNat = a.toNat + 8 := toNat_add_ofNat (by omega)
    exact hk _ (by omega) (by omega)
  have el : vecLen X a = vecLen M a := by
    simp only [vecLen, Layouts.Vec.len]
    have e : (a + BitVec.ofNat 64 16).toNat = a.toNat + 16 := toNat_add_ofNat (by omega)
    exact hk _ (by omega) (by omega)
  refine ⟨hw, hal, ⟨by have := hg.1; rcases ho.1 with h3 | h3 <;> omega, ho.2⟩,
    vecT_keep hv hg.1 fun b h1 h2 => hk b h1 (by omega), ?_⟩
  rw [ep, el]
  refine hb.keep (fun j hj => ⟨fun b hb' => ?_, fun b hb' => ?_⟩) hg.1
  · obtain ⟨e1, e2⟩ := WalkT.elem_lt (s := 24) hv hj
    unfold InRange at hb'; rw [e1] at hb'
    exact hg.2 b (by omega)
  · obtain ⟨hbuf, -, -⟩ := vecT_buf (hb j hj).1
    unfold InRange at hb'
    rcases hbuf with h0 | ⟨-, hL, -⟩
    · omega
    · unfold Env.Live at hL; rw [Nat.mul_comm _ 32] at hL; exact hg.2 b (by omega)

/-! ## The buffers -/

/-- **A buffer `main` allocated** after `M0`: no bytes, or from `M0`'s `NEXT` to at most `M`'s, 8-byte aligned. -/
def MBuf (env : Env) (M0 M : MachineState) (p : Word) (n : Nat) : Prop :=
  n = 0 ∨ ((env.next M0).toNat ≤ p.toNat ∧ p.toNat + n ≤ (env.next M).toNat ∧ p.toNat % 8 = 0)

theorem MBuf.grow {M0 M X : MachineState} {p : Word} {n : Nat} (h : MBuf env M0 M p n)
    (hn : (env.next M).toNat ≤ (env.next X).toNat) : MBuf env M0 X p n :=
  h.imp id fun ⟨h1, h2, h3⟩ => ⟨h1, by omega, h3⟩

/-- A buffer `main` allocated lies in the heap window, given `NEXT` at or above its start in `M0`. -/
theorem MBuf.inWin {M0 M : MachineState} {p : Word} {n : Nat} (h : MBuf env M0 M p n) (hn : n ≠ 0)
    (h0 : 0x10000000 ≤ (env.next M0).toNat) (he : (env.next M).toNat ≤ env.heapEnd.toNat) : InWin env p n := by
  rcases h with h | ⟨h1, h2, -⟩
  · exact absurd h hn
  · exact .inl ⟨by omega, by omega⟩

/-! ## Paths and phases -/

/-- The words of the path at `a` that `PathT` reads lie in `[a + 8, a + 48)`. -/
theorem pathT_store {M : MachineState} {a b v : Word} (h : PathT env M a) (ha : a.toNat + 56 < 2 ^ 64)
    (hb : b.toNat + 8 ≤ a.toNat + 8 ∨ a.toNat + 48 ≤ b.toNat) (hn : b ≠ env.nextAddr) :
    PathT env (M.setMem b v) a := by
  refine h.keep (fun c hc => MachineState.getMem_setMem_ne (Tactic.ne_of_toNat ?_)) ?_
  · rw [toNat_add_ofNat (by omega)]; omega
  · rw [Tactic.next_setMem hn]

theorem pathT_grow {M X : MachineState} {a : Word} (h : PathT env M a) (hl : a.toNat + 56 ≤ (env.next M).toNat)
    (hg : Grow env M X) : PathT env X a :=
  h.keep (fun c hc => hg.2 _ (by rw [toNat_add_ofNat (by have := (env.next M).isLt; omega)]; omega)) hg.1

/-- The `j`-th of `n` elements of `s` bytes from `P`, `P + s n` below `B`. -/
theorem elem_at {P : Word} {s n j B : Nat} (hl : P.toNat + s * n ≤ B) (hB : B < 2 ^ 64) (hj : j < n) :
    (P + BitVec.ofNat 64 (s * j)).toNat = P.toNat + s * j ∧ P.toNat + s * j + s ≤ B := by
  have hjs : s * j + s ≤ s * n := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hj
  exact ⟨toNat_add_ofNat (by omega), by omega⟩

/-- A vector of paths kept by a memory that grew, its header allocated. -/
theorem pathsT_grow {M X : MachineState} {o : Word} (h : PathsT env M o) (hl : o.toNat + 24 ≤ (env.next M).toNat)
    (hg : Grow env M X) : PathsT env X o := by
  have hB := (env.next M).isLt
  unfold PathsT at *
  rw [hg.2 (o + 8#64) (by rw [toNat_add_ofNat (by omega)]; omega),
    hg.2 (o + 16#64) (by rw [toNat_add_ofNat (by omega)]; omega)]
  rcases h with h0 | ⟨hal, hL, hw, hj⟩
  · exact .inl h0
  · refine .inr ⟨hal, by unfold Env.Live at *; have := hg.1; omega, hw, fun j hj' => ?_⟩
    unfold Env.Live at hL
    obtain ⟨e1, e2⟩ := elem_at (s := 56) hL hB hj'
    exact pathT_grow (hj j hj') (by rw [e1]; omega) hg

/-- **A vector of paths kept by a store** apart from its header and its paths. -/
theorem pathsT_store {M : MachineState} {o b v : Word} (h : PathsT env M o) (ho : o.toNat + 24 < 2 ^ 64)
    (hb : b.toNat + 8 ≤ o.toNat ∨ o.toNat + 24 ≤ b.toNat) (hn : b ≠ env.nextAddr)
    (hq : (M.getMem (o + 16#64)).toNat = 0 ∨ b.toNat + 8 ≤ (M.getMem (o + 8#64)).toNat ∨
      (M.getMem (o + 8#64)).toNat + 56 * (M.getMem (o + 16#64)).toNat ≤ b.toNat) :
    PathsT env (M.setMem b v) o := by
  have e8 : (o + 8#64).toNat = o.toNat + 8 := toNat_add_ofNat (by omega)
  have e16 : (o + 16#64).toNat = o.toNat + 16 := toNat_add_ofNat (by omega)
  unfold PathsT at *
  rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
    MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]
  rcases h with h0 | ⟨hal, hL, hw, hj⟩
  · exact .inl h0
  · refine .inr ⟨hal, by unfold Env.Live at *; rw [Tactic.next_setMem hn]; exact hL, hw, fun j hj' => ?_⟩
    have hB := (env.next M).isLt
    unfold Env.Live at hL
    obtain ⟨e1, e2⟩ := elem_at (s := 56) hL hB hj'
    exact pathT_store (hj j hj') (by omega) (by rw [e1]; omega) hn

/-- **The first `k` phases' paths built** from `P`: each `PathsT`, its paths after the `ph` headers. -/
def Done (env : Env) (M : MachineState) (P : Word) (ph k : Nat) : Prop :=
  ∀ j < k, PathsT env M (P + BitVec.ofNat 64 (24 * j)) ∧
    ((M.getMem (P + BitVec.ofNat 64 (24 * j) + 16#64)).toNat = 0 ∨
      P.toNat + 24 * ph ≤ (M.getMem (P + BitVec.ofNat 64 (24 * j) + 8#64)).toNat)

theorem Done.grow {M X : MachineState} {P : Word} {ph k : Nat} (h : Done env M P ph k) (hk : k ≤ ph)
    (hl : P.toNat + 24 * ph ≤ (env.next M).toNat) (hg : Grow env M X) : Done env X P ph k := fun j hj => by
  have hB := (env.next M).isLt
  obtain ⟨e1, e2⟩ := elem_at (s := 24) (j := j) hl hB (by omega)
  obtain ⟨h1, h2⟩ := h j hj
  rw [hg.2 _ (by rw [toNat_add_ofNat (by omega)]; omega), hg.2 (_ + 8#64) (by rw [toNat_add_ofNat (by omega)]; omega)]
  exact ⟨pathsT_grow h1 (by omega) hg, h2⟩

/-- **The phases built kept by a store** into the header of phase `k` or after. -/
theorem Done.store {M : MachineState} {P b v : Word} {ph k : Nat} (h : Done env M P ph k) (hk : k ≤ ph)
    (hP : P.toNat + 24 * ph < 2 ^ 64) (hb : P.toNat + 24 * k ≤ b.toNat) (hb' : b.toNat + 8 ≤ P.toNat + 24 * ph)
    (hn : b ≠ env.nextAddr) : Done env (M.setMem b v) P ph k := fun j hj => by
  obtain ⟨e1, e2⟩ := elem_at (s := 24) (j := j) (Nat.le_refl _) hP (by omega)
  obtain ⟨h1, h2⟩ := h j hj
  rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [toNat_add_ofNat (by omega)]; omega)),
    MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [toNat_add_ofNat (by omega)]; omega))]
  refine ⟨pathsT_store h1 (by omega) (by omega) hn ?_, h2⟩
  rcases h2 with h2 | h2
  · exact .inl h2
  · exact .inr (.inl (by omega))

/-- **The first `i` paths of a phase built** from `Q`. -/
def DoneP (env : Env) (M : MachineState) (Q : Word) (i : Nat) : Prop :=
  ∀ j < i, PathT env M (Q + BitVec.ofNat 64 (56 * j))

theorem DoneP.grow {M X : MachineState} {Q : Word} {i n : Nat} (h : DoneP env M Q i) (hi : i ≤ n)
    (hl : Q.toNat + 56 * n ≤ (env.next M).toNat) (hg : Grow env M X) : DoneP env X Q i := fun j hj => by
  obtain ⟨e1, e2⟩ := elem_at (s := 56) (j := j) hl (env.next M).isLt (by omega)
  exact pathT_grow (h j hj) (by omega) hg

/-- **The paths built kept by a store** into the header of path `i` or after. -/
theorem DoneP.store {M : MachineState} {Q b v : Word} {i n : Nat} (h : DoneP env M Q i) (hi : i ≤ n)
    (hQ : Q.toNat + 56 * n < 2 ^ 64) (hb : Q.toNat + 56 * i ≤ b.toNat) (hn : b ≠ env.nextAddr) :
    DoneP env (M.setMem b v) Q i := fun j hj => by
  obtain ⟨e1, e2⟩ := elem_at (s := 56) (j := j) (Nat.le_refl _) hQ (by omega)
  exact pathT_store (h j hj) (by omega) (by omega) hn

end Rv64mc.Proof.MainT
