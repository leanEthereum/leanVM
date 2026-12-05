/-
  Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.ClTailBase

  **The claims' two pushes of `verify_bus_balance`, their facts** (wave B2, part B25 from label 2242): the claims'
  `Vec` grown to a new buffer by `grow_one` (its elements copied byte for byte), an element pushed at its end, and the
  heap across the grow.

  ## Main definitions

  * `G6`: the state at label 2246, after the first push's growth

  ## Main results

  * `HeapAt.grow`: the cut's heap across a grow of one of its blocks
  * `claims_grow`: the claims' `Vec` at its header across a grow
  * `claims_push`: the claims' `Vec` with one more element
  * `spentTo_nine`: `spentTo`'s parts 7 and 8, the claims' growth and the memory claim's point
-/

import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.ClClaim
import Rv64mcFaithful.ProofF.Auto.SiteGrow
import Rv64mcFaithful.ProofF.Shared.Lemmas.Bytes

namespace Rv64mc.ProofF.Bus.VerifyBusBalance

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.ProofF.Alloc.Hyps
open Rv64mc.ProofF.Auto (GrowNew)
open Rv64mc.ProofF.Layout (ArrH inBlocks_flatten)

variable {env : EnvH} {l : Model.LayoutRust} {bc : Model.BytecodeRust} {t : Model.TState} {bs live0 : List Hole}
  {τ0 : Nat} {R0 : Reg → Word} {m0 : MachineState} {live : List Hole} {regs : Reg → Word} {m : MachineState}

/-- `spentTo`'s parts 7 and 8: the claims grown to four, the memory claim's point. -/
theorem spentTo_nine (l : Model.LayoutRust) (bc : Model.BytecodeRust) :
    spentTo l bc 9 = spentTo l bc 7 + allocP (GenF.Layouts.E.byteSize * l.logMemory) +
      alignSize (4 * GenF.Layouts.ColumnClaim.byteSize) := by
  simp only [spentTo, vbbParts, List.take, List.sum_cons, List.sum_nil]
  omega

/-- **The cut's heap across a grow** of its block `old` (`oldBlocks cap ptr sz`), entered at top `τ` within the
budget: the new buffer in its place, `alignSize (sz * nc)` more spent. -/
theorem HeapAt.grow {A B : List Hole} {spent τ cap ptr nc al sz q : Nat} {g g' : Rv64mc.Heap.Llff.LHeap}
    {M M' : MachineState}
    (h : HeapAt env live0 τ0 live M (A ++ ⟨ptr, alignSize (sz * cap)⟩ :: B) spent) (hτ : τ ≤ τ0 + spent)
    (hc : cap ≠ 0) (hN : GrowNew env g live τ cap ptr nc al sz q g' M') :
    HeapAt env live0 τ0 (growLive live cap ptr sz q nc) M' (A ++ ⟨q, alignSize (sz * nc)⟩ :: B)
      (spent + alignSize (sz * nc)) := by
  have hold : (⟨ptr, alignSize (sz * cap)⟩ : Hole) ∈ live := h.perm.symm.subset (by simp)
  have hne : (⟨q, alignSize (sz * nc)⟩ : Hole) ≠ ⟨ptr, alignSize (sz * cap)⟩ := fun e => hN.fresh (e ▸ hold)
  have h1 : live.Perm (⟨ptr, alignSize (sz * cap)⟩ :: (A ++ (B ++ live0))) :=
    h.perm.trans (by rw [List.append_assoc, List.cons_append]; exact List.perm_middle)
  have hp : (growLive live cap ptr sz q nc).Perm ((A ++ ⟨q, alignSize (sz * nc)⟩ :: B) ++ live0) := by
    simp only [growLive, hc, ↓reduceIte]
    rw [List.erase_cons_tail (by rw [beq_false_of_ne hne]; exact Bool.false_ne_true)]
    have h2 := h1.erase ⟨ptr, alignSize (sz * cap)⟩
    rw [List.erase_cons_head] at h2
    rw [List.append_assoc, List.cons_append]
    exact (h2.cons _).trans List.perm_middle.symm
  exact ⟨hp, ⟨τ + alignSize (sz * nc), g', hN.mem, by simp, hN.top⟩,
    ⟨τ + alignSize (sz * nc), ⟨g', hN.mem, by simp, hN.top⟩, by omega⟩⟩

/-- **The claims' `Vec` across a grow**: the header at `a` naming `q` of capacity `nc` (its length kept), the
`48 cap` bytes of the old buffer `bf` copied to `q`, the elements' blocks kept. -/
theorem claims_grow {M M' : MachineState} {a q : Word} {cs : List ColumnClaim} {bf : Hole} {rest : List Hole}
    {cap nc : Nat} (h : ColumnClaimsAtH M a cs (bf :: rest))
    (hc : M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.cap) = BitVec.ofNat 64 cap) (hcap : 0 < cap)
    (hcl : cap < 2 ^ 64) (hbf : bf.addr % 8 = 0) (hq : q.toNat % 8 = 0) (hle : cap ≤ nc) (hnc : nc < 2 ^ 64)
    (hqn : q.toNat + 48 * nc < 2 ^ 64)
    (h0 : M'.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.cap) = BitVec.ofNat 64 nc)
    (h8 : M'.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.ptr) = q)
    (h16 : M'.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.len) = M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.len))
    (hcp : Copied M M' bf.addr q.toNat (48 * cap)) (hk : ∀ y, Layout.InBlocks rest y → M'.getMem y = M.getMem y) :
    ColumnClaimsAtH M' a cs (⟨q.toNat, alignSize (48 * nc)⟩ :: rest) ∧
      bf = ⟨(M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.ptr)).toNat, alignSize (48 * cap)⟩ := by
  unfold ColumnClaimsAtH at h ⊢
  simp only [GenF.Layouts.ColumnClaim.byteSize] at h ⊢
  obtain ⟨cap', buf, ebs, hc', hl, hle', hlt, hov, hbuf, harr, hbs⟩ := Layout.VecAtH.arr h
  have ecap : cap' = cap := by
    have := congrArg BitVec.toNat (hc.symm.trans hc')
    rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcl, Nat.mod_eq_of_lt hlt, eq_comm] at this
  subst ecap
  set ptr := M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.ptr)
  rcases hbuf with ⟨h0', -⟩ | ⟨-, b, rfl, hba, hbs'⟩
  · omega
  obtain ⟨rfl, rfl⟩ : bf = b ∧ rest = ebs.flatten := by simpa using hbs
  have hbb : bf = ⟨ptr.toNat, alignSize (48 * cap')⟩ := by
    obtain ⟨x, y⟩ := bf; simp only at hba hbs'; rw [hba, hbs']
  refine ⟨?_, hbb⟩
  have hp8 : ptr.toNat % 8 = 0 := by rw [← hba]; exact hbf
  have hb : ∀ k, k < 48 * cap' → M'.getByte (q + BitVec.ofNat 64 k) = M.getByte (ptr + BitVec.ofNat 64 k) :=
    fun k hk => by
      have e : ∀ w : Word, w.toNat + k < 2 ^ 64 → w + BitVec.ofNat 64 k = BitVec.ofNat 64 (w.toNat + k) :=
        fun w _ => by apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      rw [e q (by omega), e ptr (by omega), ← hba]
      exact hcp k hk
  refine Layout.VecAtH.of_arr h0 h8 (h16.trans hl) (by omega) hnc hqn (.inr ⟨by omega, _, rfl, rfl, rfl⟩)
    ⟨harr.1, fun k h1 h2 => ColumnClaimAtH.move (harr.2 k h1 h2) (by rw [toNat_add_ofNat (by omega)]; omega)
      (by rw [toNat_add_ofNat (by omega)]; omega) (fun j hj => ?_)
      fun b hb y k1 k2 => hk y (inBlocks_flatten h2 ⟨b, hb, k1, k2⟩)⟩
  rw [addK_addK, addK_addK]
  exact word_of_bytes hq hp8 (by omega) (by omega) (by omega) (by omega) hb

/-- **The claims' `Vec` with one more element**: the header's capacity and pointer kept, its length one more,
the old elements' slots and blocks kept, the new element at the end of the old ones. -/
theorem claims_push {M M' : MachineState} {a : Word} {cs : List ColumnClaim} {c : ColumnClaim} {bf : Hole}
    {rest eb : List Hole} {cap : Nat} (h : ColumnClaimsAtH M a cs (bf :: rest))
    (hc : M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.cap) = BitVec.ofNat 64 cap) (hcl : cap < 2 ^ 64)
    (hlt : cs.length < cap)
    (h0 : M'.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.cap) = M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.cap))
    (h8 : M'.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.ptr) = M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.ptr))
    (h16 : M'.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.len) = BitVec.ofNat 64 (cs.length + 1))
    (hs : ∀ y : Word, (M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.ptr)).toNat ≤ y.toNat →
      y.toNat < (M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.ptr)).toNat + 48 * cs.length → M'.getMem y = M.getMem y)
    (hk : ∀ y, Layout.InBlocks rest y → M'.getMem y = M.getMem y)
    (he : ColumnClaimAtH M' (M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.ptr) +
      BitVec.ofNat 64 (48 * cs.length)) c eb) :
    ColumnClaimsAtH M' a (cs ++ [c]) (bf :: (rest ++ eb)) := by
  unfold ColumnClaimsAtH at h ⊢
  simp only [GenF.Layouts.ColumnClaim.byteSize] at h ⊢
  obtain ⟨cap', buf, ebs, hc', hl, hle', hlt', hov, hbuf, harr, hbs⟩ := Layout.VecAtH.arr h
  have ecap : cap' = cap := by
    have := congrArg BitVec.toNat (hc.symm.trans hc')
    rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcl, Nat.mod_eq_of_lt hlt', eq_comm] at this
  subst ecap
  rcases hbuf with ⟨h0', -⟩ | ⟨hpos, b, rfl, hba, hbs'⟩
  · omega
  obtain ⟨rfl, rfl⟩ : bf = b ∧ rest = ebs.flatten := by simpa using hbs
  have hk' : ArrH 48 ColumnClaimAtH M' (M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.ptr)) cs ebs :=
    Layout.ArrH.keep (sz := 48) (El := ColumnClaimAtH) (fun _ _ p _ _ he hp hk1 hb' =>
      ColumnClaimAtH.move he (by omega) (by omega) (fun j hj => by
        have e : (p + BitVec.ofNat 64 (8 * j)).toNat = p.toNat + 8 * j := toNat_add_ofNat (by omega)
        exact hk1 _ (by omega) (by omega)) fun b hb y k1 k2 => hb' y ⟨b, hb, k1, k2⟩) harr
      (by have := Nat.mul_le_mul_left 48 hle'; omega) fun y hy => by
        rcases hy with ⟨k1, k2⟩ | hy
        · exact hs y k1 k2
        · exact hk y hy
  have hbs2 : bf :: (ebs.flatten ++ eb) = [bf] ++ (ebs ++ [eb]).flatten := by simp
  rw [hbs2]
  refine Layout.VecAtH.of_arr (h0.trans hc') h8 (by rw [h16]; simp) (by simp; omega) hlt' hov
    (.inr ⟨hpos, bf, rfl, hba, hbs'⟩)
    (Layout.ArrH.snoc hk' he)

/-- **`G6`, label 2246**: `Tm3` after the first push's growth: the claims' `Vec` at `sp + 0x308` of capacity four
(its new buffer `bf`), its length two in `x9`, its capacity in `x19`, the memory point's pointer in `x8`. -/
structure G6 (env : EnvH) (l : Model.LayoutRust) (t : Model.TState) (bs live0 : List Hole) (R0 : Reg → Word)
    (m0 : MachineState) (τ0 : Nat) (live : List Hole) (regs : Reg → Word) (m : MachineState)
    (bc : Model.BytecodeRust) (bL wb bp bm : List Hole) (M : Mid) (tf : Model.TState) (liveV : List Hole)
    (regsV : Reg → Word) (mV : MachineState) (b0 b1 : List Hole) (bf : Hole) (b2 : List Hole) : Prop where
  gf : Gf env l t bs live0 R0 m0 τ0 bc bL wb bp bm M tf liveV regsV mV (ms33 R0 regsV mV) m
  fr : Fr env live0 R0 m0 regs m
  x8 : regs .x8 = mV.getMem (spOf R0 + 0x2e0#64)
  x9 : regs .x9 = 2#64
  x19 : regs .x19 = 4#64
  rk : regs .x21 = regsV .x21 ∧ regs .x22 = regsV .x22 ∧ regs .x23 = regsV .x23 ∧ regs .x25 = regsV .x25 ∧
    regs .x26 = regsV .x26 ∧ regs .x27 = regsV .x27
  cap : m.getMem (spOf R0 + 0x308#64 + BitVec.ofNat 64 GenF.Layouts.Vec.cap) = 4#64
  claims : ColumnClaimsAtH m (spOf R0 + 0x308#64)
    [⟨0, M.pt.take l.logMemory, M.mem.getD 0 0⟩, ⟨1, M.pt.take l.logMemory, M.mem.getD 1 0⟩] (bf :: (b0 ++ b1))
  c2 : ColumnClaimAtH m (spOf R0 + 0x3c0#64) ⟨2, M.pt.take l.logMemory, M.mf⟩ b2
  heap : HeapAt env live0 τ0 live m (finOwn bL wb bp bm R0 regsV mV ++ (b1 ++ b0) ++ [bf] ++ b2) (spentTo l bc 9)
  transcript : TranscriptAtH env m (R0 .x12) tf bs
  mem_len : 1 < M.mem.length

end Rv64mc.ProofF.Bus.VerifyBusBalance

/-- info: 'Rv64mc.ProofF.Bus.VerifyBusBalance.claims_push' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Bus.VerifyBusBalance.claims_push

/-- info: 'Rv64mc.ProofF.Bus.VerifyBusBalance.claims_grow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Bus.VerifyBusBalance.claims_grow

/-- info: 'Rv64mc.ProofF.Bus.VerifyBusBalance.HeapAt.grow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Bus.VerifyBusBalance.HeapAt.grow
