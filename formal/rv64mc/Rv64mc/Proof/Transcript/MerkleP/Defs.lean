/-
  Rv64mc.Proof.Transcript.MerkleP.Defs

  What the parts of `Transcript::merkle`'s partial proof (`Proof.Transcript.MerkleP`) share: the Model's run of
  `merkle` unfolded by its cases (`run_none_log`, `run_none_off`, `run_eq`), the memory every part keeps from the
  entry (`BaseP`: a frame writing only the opening offset, the static data, the saved registers' slots), and the
  error's path (`err_ok`, instruction 132), which writes `Err`'s niche into the slot where the Model fails.

  ## Main definitions

  * `paths`, `BaseP`, `EInv`

  ## Main results

  * `run_none_log`, `run_none_off`, `run_eq`, `err_ok`
-/

import Rv64mc.Proof.Transcript.MerkleT
import Rv64mc.Spec.Transcript.MerkleAl
import Rv64mc.Tactic.Sym

namespace Rv64mc.Proof.Transcript.MerkleP

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Protocol.Compile Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Transcript.MerkleT (BaseR OffOut frame_widen offOut_out)
open Rv64mc.Gen.Verifier.Transcript.Transcript.Merkle (Link tmpl)

variable {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link}

/-! ## The Model's run -/

/-- The opening's paths as the Model reads them. -/
abbrev paths (ph : List Opening) : List Model.MerklePathRust := ph.map Model.MerklePathRust.ofOpening

theorem run_none_log {root : List (BitVec 8)} {bl : Word} {qs : List Word} {lw : Nat} {t : Model.TState}
    (h : Model.log2StrictRust bl = none) : (Model.TM.merkle root bl qs lw).run t = none := by
  simp [StateT.run, Model.TM.merkle, h]

theorem run_none_off {root : List (BitVec 8)} {bl : Word} {qs : List Word} {lw : Nat} {t : Model.TState}
    (h : t.proof.openings.length ≤ t.openingOffset) : (Model.TM.merkle root bl qs lw).run t = none := by
  simp only [StateT.run, Model.TM.merkle, List.getElem?_eq_none h]
  split <;> rfl

/-- **The run past the block length and the phase**: the shape's, positions' and roots' checks. -/
theorem run_eq {root : List (BitVec 8)} {bl : Word} {qs : List Word} {lw h : Nat} {t : Model.TState}
    {ph : List Opening} (hl : Model.log2StrictRust bl = some h)
    (hph : t.proof.openings[t.openingOffset]? = some ph) :
    (Model.TM.merkle root bl qs lw).run t =
      if (paths ph).all (fun p => p.leaf.length == lw && p.siblings.length == h) then
        if (paths ph).map (·.leafIndex) = qs then
          if !t.checked || (paths ph).all (fun p => p.root == root) then
            some ((paths ph).map (·.leaf), { t with openingOffset := t.openingOffset + 1 })
          else none
        else none
      else none := by
  simp only [StateT.run, Model.TM.merkle, hl, hph]

/-! ## What every part keeps -/

/-- What every part keeps of the memory: the frame (writing at most the opening offset), the static data, the
    saved registers' slots. -/
def BaseP (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (M : MachineState) : Prop :=
  env.Frame top (OffOut regs m) m M ∧ env.Static M ∧
    M.getMem (top + 18446744073709551608#64) = ret ∧ M.getMem (top + 18446744073709551600#64) = regs .x8 ∧
    M.getMem (top + 18446744073709551592#64) = regs .x9 ∧ M.getMem (top + 18446744073709551584#64) = regs .x18 ∧
    M.getMem (top + 18446744073709551576#64) = regs .x19 ∧ M.getMem (top + 18446744073709551568#64) = regs .x20

/-- The error's path (instruction 132): `BaseR`, `BaseP`, the slot's address in `x10`. -/
def EInv (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word)
    (M : MachineState) : Prop :=
  BaseR top regs R ∧ BaseP env ret top regs m M ∧ R .x10 = regs .x10

set_option rv_sym.heap true in
/-- **The error**: `Err`'s niche and the error's code into the slot, the return; the Model fails. -/
theorem err_ok (hp : p[i]? = some (tmpl L)) {need : Nat} {G : State rvIsa → Prop} {n : Nat}
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {t : Model.TState} {root : List (BitVec 8)} {qs : List Word}
    (hk : ∀ r' m', Holds.post env (Merkle.Post env t root qs) Merkle.Out ret top regs m r' m' →
      rvIsa.SafeN p sp1Ctx G n Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 80 ≤ need)
    (hS : top.toNat ≤ (regs .x10).toNat) (hSn : (regs .x10).toNat + 24 < 2 ^ 64)
    (hM : (Model.TM.merkle root (regs .x13) qs (regs .x16).toNat).run t = none) :
    ∀ R M, EInv env ret top regs m R M → rvIsa.SafeN p sp1Ctx G n Q ⟨⟨i, 132, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hinv
  have hF := frame_widen hinv.2.1.1 offOut_out
  rv_intro hinv
  rv_sym hp with [(by omega : env.stackLimit.toNat + 80 ≤ top.toNat)]
  rv_sym hp with [(by omega : env.stackLimit.toNat + 80 ≤ top.toNat)]
  all_goals
    have hlay := env.layout
    have hne0 : regs .x10 ≠ env.nextAddr := Tactic.ne_of_toNat (by omega)
    have e8 : (regs .x10 + 8#64).toNat = (regs .x10).toNat + 8 := toNat_add_ofNat (by omega)
    have hne8 : regs .x10 + 8#64 ≠ env.nextAddr := Tactic.ne_of_toNat (by rw [e8]; omega)
  · exact Tactic.frame_out (Tactic.frame_out hF
      (Or.inl ⟨Nat.le_refl _, by simp only [Layouts.ResultVecE.byteSize]; omega⟩) hne0)
      (Or.inl (by simp only [InRange, Layouts.ResultVecE.byteSize]; rw [e8]; omega)) hne8
  · rw [hM]

/-- A word allocated at entry is kept by a frame writing only the opening offset, the transcript in a caller's
    frame. -/
theorem keepLow {ret top : Word} {regs : Reg → Word} {m M : MachineState} (hB : BaseP env ret top regs m M)
    (hnx : (env.next m).toNat ≤ env.heapEnd.toNat) (hT : top.toNat ≤ (regs .x11).toNat)
    (hTl : (regs .x11).toNat + 360 < 2 ^ 64) (hlim : env.stackLimit.toNat ≤ top.toNat) {a : Word}
    (ha : a.toNat < (env.next m).toNat) : M.getMem a = m.getMem a := by
  have := env.layout
  refine hB.1.getMem_below_next hnx ha fun h => ?_
  have e : (regs .x11 + 344#64).toNat = (regs .x11).toNat + 344 := toNat_add_ofNat (by omega)
  unfold OffOut at h
  rw [h, e] at ha
  omega

/-- A list whose element `j` fails `f` fails `all f`. -/
theorem all_false {α : Type} {l : List α} {f : α → Bool} {j : Nat} (hj : j < l.length) (h : f l[j] = false) :
    l.all f = false :=
  List.all_eq_false.2 ⟨l[j], List.getElem_mem hj, by rw [h]; decide⟩

/-- A list whose every element passes `f` passes `all f`. -/
theorem all_true {α : Type} {l : List α} {f : α → Bool} (h : ∀ j (hj : j < l.length), f l[j] = true) :
    l.all f = true :=
  List.all_eq_true.2 fun x hx => by
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hx
    exact h j hj

theorem ofNat_inj {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : BitVec.ofNat 64 a = BitVec.ofNat 64 b) :
    a = b := by
  have := congrArg BitVec.toNat h
  rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this

/-! ## The phase -/

/-- **The opening `ph` at `o`**: its header allocated, its `n` paths at `m.getMem (o + 8)`, allocated, each the
    opening's (`PathAt`) with its leaf aligned (`LeafAl`). -/
structure PCtx (env : Env) (m : MachineState) (o : Word) (ph : List Opening) : Prop where
  hdr : env.Live m o 24
  len : m.getMem (o + 16#64) = BitVec.ofNat 64 ph.length
  live : env.Live m (m.getMem (o + 8#64)) (56 * ph.length)
  path : ∀ j (hj : j < ph.length), PathAt env m (m.getMem (o + 8#64) + BitVec.ofNat 64 (56 * j)) ph[j]
  al : ∀ j (hj : j < ph.length), LeafAl m (m.getMem (o + 8#64) + BitVec.ofNat 64 (56 * j)) ph[j]

/-- The words of a path the code reads: its leaf's length, its siblings' count, its position. -/
theorem PathAt.words {m : MachineState} {P : Word} {o : Opening} (h : PathAt env m P o) :
    m.getMem (P + 16#64) = BitVec.ofNat 64 (Model.MerklePathRust.ofOpening o).leaf.length ∧
      m.getMem (P + 40#64) = BitVec.ofNat 64 (Model.MerklePathRust.ofOpening o).siblings.length ∧
      m.getMem (P + 48#64) = (Model.MerklePathRust.ofOpening o).leafIndex := by
  obtain ⟨⟨lp, lc, hv, -⟩, ⟨sp, sc, hs, -⟩, hi⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · simpa [vecLen, Layouts.Vec.len, Layouts.MerklePath.leaf] using hv.len_eq
  · simpa [vecLen, Layouts.Vec.len, Layouts.MerklePath.siblings, BitVec.add_assoc] using hs.len_eq
  · simpa [Layouts.MerklePath.leaf_index] using hi

/-- The lengths of a path's leaf and siblings do not wrap. -/
theorem PathAt.lt {m : MachineState} {P : Word} {o : Opening} (h : PathAt env m P o) :
    (Model.MerklePathRust.ofOpening o).leaf.length < 2 ^ 64 ∧
      (Model.MerklePathRust.ofOpening o).siblings.length < 2 ^ 64 := by
  obtain ⟨⟨lp, lc, hv, -⟩, ⟨sp, sc, hs, -⟩, -⟩ := h
  exact ⟨by have := hv.len_le; have := hv.cap_lt; omega, by have := hs.len_le; have := hs.cap_lt; omega⟩

end Rv64mc.Proof.Transcript.MerkleP
