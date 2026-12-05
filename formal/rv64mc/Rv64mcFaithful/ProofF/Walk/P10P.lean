/-
  Rv64mcFaithful.ProofF.Walk.P10P

  **The OOD claim's push** (labels 972 to 992): from `S972`, the claim stored at the stack claims' slot `nStack`
  (the `Eq` tag, the OOD point's `Vec` header from `sp + 0xa0`, `0x98`, `0x70`, the OOD value from `0x80`, `0x78`),
  the OOD point's blocks moved into the stack claims, the count stored; `a2` the stack's log, `a4`, `a5` the claims'
  slice, `s1 = -1`: to `S993` at label 993.

  ## Main definitions

  * `mp10`, `S993`

  ## Main results

  * `mp10_keep`, `mp10_get`, `e80_10`, `S972.hdr10`, `S972.slot10`, `s993_of10`, `seg10P`
-/

import Rv64mcFaithful.ProofF.Walk.P10G

namespace Rv64mc.ProofF.Walk

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Alloc.Hyps
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.GenF.Verifier.Walk (Link tmpl)
open Rv64mc.ProofF.Multilinear.ExtendClaims (WK BK eAt_move)

variable {V : Ent} {L : Link} {need : Nat}

/-- **The OOD claim's six stores** at `a` (labels 979 to 989): the `Eq` tag, the point's header words `w1` to `w3`,
the value's limbs `w4`, `w5`. -/
def mp10 (M : MachineState) (a w1 w2 w3 w4 w5 : Word) : MachineState :=
  (((((M.setMem a 9223372036854775808#64).setMem (a + 8#64) w1).setMem (a + 16#64) w2).setMem (a + 24#64) w3).setMem
    (a + 64#64) w4).setMem (a + 72#64) w5

/-- The stores write the 80 bytes from `a` only. -/
theorem mp10_keep {M : MachineState} {a w1 w2 w3 w4 w5 y : Word} (ha : a.toNat + 80 ≤ 2 ^ 64)
    (hy : ¬ (a.toNat ≤ y.toNat ∧ y.toNat < a.toNat + 80)) : (mp10 M a w1 w2 w3 w4 w5).getMem y = M.getMem y := by
  have e : ∀ k : Nat, k < 80 → (a + BitVec.ofNat 64 k).toNat = a.toNat + k := fun k hk => toNat_add_lt (by omega)
  have ne : ∀ k : Nat, k < 80 → y ≠ a + BitVec.ofNat 64 k := fun k hk h => by
    have := congrArg BitVec.toNat h; rw [e k hk] at this; omega
  unfold mp10
  rw [MachineState.getMem_setMem_ne (ne 72 (by omega)), MachineState.getMem_setMem_ne (ne 64 (by omega)),
    MachineState.getMem_setMem_ne (ne 24 (by omega)), MachineState.getMem_setMem_ne (ne 16 (by omega)),
    MachineState.getMem_setMem_ne (ne 8 (by omega)),
    MachineState.getMem_setMem_ne (by simpa using ne 0 (by omega))]

/-- The stores' six words. -/
theorem mp10_get {M : MachineState} {a w1 w2 w3 w4 w5 : Word} (ha : a.toNat + 80 ≤ 2 ^ 64) :
    (mp10 M a w1 w2 w3 w4 w5).getMem a = 9223372036854775808#64 ∧ (mp10 M a w1 w2 w3 w4 w5).getMem (a + 8#64) = w1 ∧
    (mp10 M a w1 w2 w3 w4 w5).getMem (a + 16#64) = w2 ∧ (mp10 M a w1 w2 w3 w4 w5).getMem (a + 24#64) = w3 ∧
    (mp10 M a w1 w2 w3 w4 w5).getMem (a + 64#64) = w4 ∧ (mp10 M a w1 w2 w3 w4 w5).getMem (a + 72#64) = w5 := by
  have e : ∀ k : Nat, k < 80 → (a + BitVec.ofNat 64 k).toNat = a.toNat + k := fun k hk => toNat_add_lt (by omega)
  have ne : ∀ j k : Nat, j < 80 → k < 80 → j ≠ k → a + BitVec.ofNat 64 j ≠ a + BitVec.ofNat 64 k :=
    fun j k hj hk hjk h => by have := congrArg BitVec.toNat h; rw [e j hj, e k hk] at this; omega
  have ne0 : ∀ k : Nat, 0 < k → k < 80 → a ≠ a + BitVec.ofNat 64 k := fun k h0 hk h => by
    have := congrArg BitVec.toNat h; rw [e k hk] at this; omega
  unfold mp10
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [MachineState.getMem_setMem_ne, ne, ne0]

/-- The slot's offset, `80 n` as the code computes it (`(n << 6) + (n << 4)`, labels 973 to 976). -/
theorem e80_10 (x : Nat) : BitVec.ofNat 64 x <<< 6 + BitVec.ofNat 64 x <<< 4 = BitVec.ofNat 64 (80 * x) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

/-- **Label 993**: the stack claims `stackClaimsOf` (the OOD point's blocks `k.bO` the last claim's), their capacity
after the push; `s1 = -1`, `a2` the stack's log, `a4`, `a5` the claims' slice. -/
structure S993 (V : Ent) (v : Cut.V) (k : Cut.Bk) (lv : List Hole) (r : Reg → Word) (M : MachineState) : Prop where
  fix : Fix8 V v k r M
  model : Cut.RunR V.bc V.pi V.pf v
  extF : ¬ ExtendClaimsFail v.claims v.l
  point : Cut.PubPt V.R0 M v k.bP
  claims : ColumnClaimsAtH M (Cut.sl V.R0 0x328) v.claims k.bC
  slices : ∃ c, r .x19 = BitVec.ofNat 64 c ∧ v.ko.inputs.2.length ≤ c ∧ c < 2 ^ 60 ∧ BufH (r .x22) (16 * c) k.bK
  regs : r .x2 = V.sp ∧ r .x23 = BitVec.ofNat 64 v.kS ∧ r .x24 = BitVec.ofNat 64 v.kE ∧
    r .x9 = 0xffffffffffffffff#64 ∧ r .x12 = BitVec.ofNat 64 v.l.stackLog ∧ r .x14 = M.getMem (V.sp + 864#64) ∧
    r .x15 = BitVec.ofNat 64 (Cut.nStack v + 1)
  stk : ∃ bufs, StackClaimsAtH M (V.sp + 856#64) v.scs (bufs ++ k.bO) ∧
    M.getMem (V.sp + 856#64) = BitVec.ofNat 64 (capTo (capTo 1 (Cut.nStack v)) (Cut.nStack v + 1)) ∧
    Cut.HeapAt V.env V.bc V.pi V.pf V.live V.τ lv M (k.toM ++ k.bC ++ k.bP ++ k.bK ++ bufs) 11 (Cut.ocOpen v)
  tr : Cut.Tr V.env V.pbs V.R0 M v.t8

/-- **The stack claims at `S972`**: the header's words, the buffer's block `bb`, the count below the capacity. -/
theorem S972.hdr10 {v : Cut.V} {k : Cut.Bk} {lv : List Hole} {r : Reg → Word} {M : MachineState}
    (hS : S972 V v k lv r M) : ∃ (bufs : List Hole) (cap : Nat) (ptr : Word) (bb : Hole) (ebs : List (List Hole)),
      StackClaimsAtH M (V.sp + 856#64)
        ((.placedRing v.q v.rs.2, v.rs.1) :: v.claims.filterMap (Model.onStackRust v.l)) bufs ∧
      M.getMem (V.sp + 856#64) = BitVec.ofNat 64 cap ∧ M.getMem (V.sp + 864#64) = ptr ∧
      M.getMem (V.sp + 872#64) = BitVec.ofNat 64 (Cut.nStack v) ∧ Cut.nStack v < cap ∧ cap < 2 ^ 64 ∧
      bb.addr = ptr.toNat ∧ bb.size = alignSize (80 * cap) ∧ bufs = [bb] ++ ebs.flatten ∧
      Cut.HeapAt V.env V.bc V.pi V.pf V.live V.τ lv M (k.toM ++ k.bC ++ k.bP ++ k.bK ++ bufs) 11 (Cut.ocOpen v) := by
  obtain ⟨bufs, hSC, hcw, hH⟩ := hS.stk
  have hSC' := hSC
  obtain ⟨cap, ptr, buf, ebs, h0, h8, h16, hle, hlt, hov, hbuf, -, -, hbs⟩ := hSC'
  simp only [GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr, GenF.Layouts.Vec.len, BitVec.add_zero,
    BitVec.add_assoc, BitVec.ofNat_add_ofNat, Nat.reduceAdd, List.length_cons] at h0 h8 h16 hle
  have hn : (v.claims.filterMap (Model.onStackRust v.l)).length + 1 = Cut.nStack v := by
    unfold Cut.nStack; omega
  rw [hn] at h16 hle
  simp only [GenF.Layouts.StackClaim.byteSize] at hov hbuf
  have hc1 := capTo_le8c 1 (Cut.nStack v)
  have hc2 := capTo_le8c (capTo 1 (Cut.nStack v)) (Cut.nStack v + 1)
  have hcap : cap = capTo (capTo 1 (Cut.nStack v)) (Cut.nStack v + 1) := by
    have h := congrArg BitVec.toNat (h0.symm.trans hcw)
    rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega)] at h
  have hroom : Cut.nStack v < cap := by
    have := le_capTo (capTo 1 (Cut.nStack v)) (Cut.nStack v + 1); omega
  rcases hbuf with ⟨hz, -⟩ | ⟨-, bb, rfl, hba, hbsz⟩
  · omega
  exact ⟨bufs, cap, ptr, bb, ebs, hSC, h0, h8, h16, hroom, hlt, hba, hbsz, hbs, hH⟩

/-- **The OOD claim's slot** at `S972`: `ptr + 80 nStack` in the buffer's block, in the heap and 8-aligned. -/
theorem S972.slot10 {v : Cut.V} {k : Cut.Bk} {lv : List Hole} {r : Reg → Word}
    {M : MachineState} (hS : S972 V v k lv r M) :
    V.env.alloc.bottom ≤ (M.getMem (V.sp + 864#64) + (r .x8 <<< 6 + r .x8 <<< 4)).toNat ∧
      (M.getMem (V.sp + 864#64) + (r .x8 <<< 6 + r .x8 <<< 4)).toNat + 80 ≤ V.env.alloc.top ∧
      (M.getMem (V.sp + 864#64) + (r .x8 <<< 6 + r .x8 <<< 4)).toNat % 8 = 0 := by
  have hly := V.env.layout
  have hao := V.env.alloc_ok
  unfold AllocEnv.Ok at hao
  obtain ⟨bufs, cap, ptr, bb, ebs, -, -, h8, -, hroom, -, hba, hbsz, hbs, hH⟩ := hS.hdr10
  obtain ⟨-, hbI⟩ := hH.fresh bb (List.mem_append_right _ (by rw [hbs]; simp))
  unfold InHeapB at hbI
  have hal := le_alignSize (80 * cap)
  rw [h8, hS.regs.2.2.2, e80_10, toNat_add_ofNat (by omega)]
  omega

-- The assembly of `S993`: the claim's words read back, the OOD point's header and blocks, the frame, the point,
-- the claims, the transcript and the heap each kept across the stores.
/-- **`S993` from `S972`** past the OOD claim's six stores and the count's. -/
theorem s993_of10 (hO : Ok V L need) {v : Cut.V} {k : Cut.Bk} {lv : List Hole} {r : Reg → Word}
    {M : MachineState} (hS : S972 V v k lv r M) {r' : Reg → Word} (h2 : r' .x2 = V.sp)
    (h9 : r' .x9 = 0xffffffffffffffff#64) (h12 : r' .x12 = M.getMem (V.sp + 1432#64))
    (h14 : r' .x14 = M.getMem (V.sp + 864#64)) (h15 : r' .x15 = r .x8 + 1#64) (h19 : r' .x19 = r .x19)
    (h22 : r' .x22 = r .x22) (h23 : r' .x23 = r .x23) (h24 : r' .x24 = r .x24) :
    S993 V v k lv r' ((mp10 M (M.getMem (V.sp + 864#64) + (r .x8 <<< 6 + r .x8 <<< 4)) (M.getMem (V.sp + 160#64))
      (M.getMem (V.sp + 152#64)) (M.getMem (V.sp + 112#64)) (M.getMem (V.sp + 128#64))
      (M.getMem (V.sp + 120#64))).setMem (V.sp + 872#64) (r .x8 + 1#64)) := by
  have hfrn := hO.frn
  have hly := V.env.layout
  have hao := V.env.alloc_ok
  unfold AllocEnv.Ok at hao
  have esl : ∀ o, o < 0x620 → (V.sp + BitVec.ofNat 64 o).toNat = V.sp.toNat + o := fun o ho => hO.sl_toNat ho
  have e872 := esl 872 (by decide)
  obtain ⟨bufs, cap, ptr, bb, ebs, hSC, h0, h8, h16, hroom, hlt, hba, hbsz, hbs, hH⟩ := hS.hdr10
  have hx8 : r .x8 = BitVec.ofNat 64 (Cut.nStack v) := hS.regs.2.2.2
  obtain ⟨hAlo, hAhi, hA8⟩ := hS.slot10
  generalize hAdef : M.getMem (V.sp + 864#64) + (r .x8 <<< 6 + r .x8 <<< 4) = A at hAlo hAhi hA8 ⊢
  have hA : A = ptr + BitVec.ofNat 64 (80 * Cut.nStack v) := by rw [← hAdef, h8, hx8, e80_10]
  have hbbo : bb ∈ k.toM ++ k.bC ++ k.bP ++ k.bK ++ bufs := List.mem_append_right _ (by rw [hbs]; simp)
  obtain ⟨hbl, hbI⟩ := hH.fresh bb hbbo
  unfold InHeapB at hbI
  have hal := le_alignSize (80 * cap)
  have hat : A.toNat = ptr.toNat + 80 * Cut.nStack v := by rw [hA]; exact toNat_add_ofNat (by omega)
  have ha80 : A.toNat + 80 ≤ 2 ^ 64 := by omega
  generalize hM1 : mp10 M A (M.getMem (V.sp + 160#64)) (M.getMem (V.sp + 152#64)) (M.getMem (V.sp + 112#64))
    (M.getMem (V.sp + 128#64)) (M.getMem (V.sp + 120#64)) = M1
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := mp10_get (M := M) (w1 := M.getMem (V.sp + 160#64))
    (w2 := M.getMem (V.sp + 152#64)) (w3 := M.getMem (V.sp + 112#64)) (w4 := M.getMem (V.sp + 128#64))
    (w5 := M.getMem (V.sp + 120#64)) ha80
  have hfr0 : FrameW (fun y => A.toNat ≤ y.toNat ∧ y.toNat < A.toNat + 80) M M1 := fun y hy => by
    rw [← hM1]; exact mp10_keep ha80 hy
  have hcd1 : M1.code = M.code := by rw [← hM1]; simp only [mp10, MachineState.code_setMem]
  rw [hM1] at g0 g1 g2 g3 g4 g5
  generalize hM2 : M1.setMem (V.sp + 872#64) (r .x8 + 1#64) = M2
  have hfr1 : FrameW (fun y => y = V.sp + 872#64) M1 M2 := fun y hy => by
    rw [← hM2]; exact MachineState.getMem_setMem_ne hy
  have hfr2 : FrameW (fun y => (A.toNat ≤ y.toNat ∧ y.toNat < A.toNat + 80) ∨ y = V.sp + 872#64) M M2 :=
    fun y hy => (hfr1 y fun h => hy (.inr h)).trans (hfr0 y fun h => hy (.inl h))
  have hD := heapAt_disj8 hH
  have hnd := hH.nodup
  have hlvown : ∀ x ∈ k.toM ++ k.bC ++ k.bP ++ k.bK ++ bufs, x ∈ lv := fun x hx => heapAt_mem8 hH hx
  have hbbl := hlvown bb hbbo
  have hslot : ∀ y : Word, A.toNat ≤ y.toNat ∧ y.toNat < A.toNat + 80 → bb.Mem y.toNat := fun y hy => by
    simp only [Hole.Mem, Hole.stop]; omega
  -- a word of another block held is kept
  have hnb : ∀ x ∈ k.toM ++ k.bC ++ k.bP ++ k.bK ++ bufs, x ≠ bb → ∀ y : Word, x.Mem y.toNat →
      M2.getMem y = M.getMem y := fun x hx hne y hm => hfr2 y (by
    have hi := (hH.fresh x hx).2
    unfold InHeapB at hi
    rintro (hs | rfl)
    · exact hne (hD x (hlvown x hx) bb hbbl y.toNat hm (hslot y hs))
    · simp only [Hole.Mem, Hole.stop] at hm; rw [e872] at hm; omega)
  have hbbB : bb ∈ bufs := by rw [hbs]; simp
  have hneT : ∀ x ∈ k.toM ++ k.bC ++ k.bP ++ k.bK, x ≠ bb := fun x hx => (List.nodup_append.1 hnd).2.2 x hx bb hbbB
  have hndB : (bb :: ebs.flatten).Nodup := by have := (List.nodup_append.1 hnd).2.1; rwa [hbs] at this
  have hneE : ∀ x ∈ ebs.flatten, x ≠ bb := fun x hx h => (List.nodup_cons.1 hndB).1 (h ▸ hx)
  -- the frame's words but the count
  have kst : ∀ o, o < 0x620 → o ≠ 872 → M2.getMem (V.sp + BitVec.ofNat 64 o) = M.getMem (V.sp + BitVec.ofNat 64 o) :=
    fun o ho hne => hfr2 _ (by
      rintro (h | h)
      · rw [esl o ho] at h; omega
      · exact hO.sl_ne ho (by decide) hne h)
  -- the claim's words
  have hk1 : ∀ o, o < 80 → M2.getMem (A + BitVec.ofNat 64 o) = M1.getMem (A + BitVec.ofNat 64 o) := fun o ho => by
    rw [← hM2]
    refine MachineState.getMem_setMem_ne fun h => ?_
    have := congrArg BitVec.toNat h
    rw [toNat_add_ofNat (by omega), e872] at this
    omega
  have hk0 : M2.getMem A = M1.getMem A := by simpa using hk1 0 (by decide)
  obtain ⟨o1, o2, o3, o4, o5, o6, o7⟩ := hS.fix.ood
  rw [hO.sl_eq] at o1 o2 o4 o5 o6 o7
  -- the stack claims one longer
  have hlen : ((.placedRing v.q v.rs.2, v.rs.1) :: v.claims.filterMap (Model.onStackRust v.l)).length =
      Cut.nStack v := by
    simp only [List.length_cons]; unfold Cut.nStack; omega
  have ec : V.sp + 856#64 + BitVec.ofNat 64 GenF.Layouts.Vec.cap = V.sp + 856#64 := BitVec.add_zero _
  have ep : V.sp + 856#64 + BitVec.ofNat 64 GenF.Layouts.Vec.ptr = V.sp + 864#64 := by
    rw [BitVec.add_assoc]; rfl
  have el : V.sp + 856#64 + BitVec.ofNat 64 GenF.Layouts.Vec.len = V.sp + 872#64 := by
    rw [BitVec.add_assoc]; rfl
  have hx : Rv64mc.ProofF.Multilinear.ExtendClaims.ScEl M2 A (.eq v.ood.1, v.ood.2) k.bO := by
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · simp only [GenF.Layouts.StackClaim.f0, GenF.Layouts.StackWeight.tagOffset, BitVec.add_zero]
      rw [hk0, g0]
    · simp only [GenF.Layouts.StackClaim.f0, GenF.Layouts.StackWeight.Eq.f0, BitVec.add_zero]
      unfold EVecAtH PVecAtH VecAtH
      refine ⟨v.ood.1.length, M.getMem (V.sp + 152#64), k.bO, List.replicate v.ood.1.length [], ?_, ?_, ?_,
        by simp, by omega, ?_, ?_, by simp, fun j hj _ => ⟨?_, by simp⟩, by simp⟩
      · simp only [GenF.Layouts.Vec.cap, BitVec.add_zero]
        rw [hk1 8 (by decide), g1, o1]
      · simp only [GenF.Layouts.Vec.ptr, BitVec.add_assoc, BitVec.ofNat_add_ofNat, Nat.reduceAdd]
        rw [hk1 16 (by decide), g2]
      · simp only [GenF.Layouts.Vec.len, BitVec.add_assoc, BitVec.ofNat_add_ofNat, Nat.reduceAdd, List.length_map]
        rw [hk1 24 (by decide), g3, o2]
      · have := o4.1; simp only [GenF.Layouts.E.byteSize, List.length_map] at this ⊢; omega
      · simpa only [GenF.Layouts.E.byteSize] using o5
      · simp only [List.length_map] at hj
        have he := o4.2 j (by simpa using hj)
        simp only [GenF.Layouts.E.byteSize] at he ⊢
        rcases o5 with ⟨hz, -⟩ | ⟨-, ob, hob, hoa, hos⟩
        · omega
        have hobT : ob ∈ k.toM ++ k.bC ++ k.bP ++ k.bK := by
          have : ob ∈ k.bO := by rw [hob]; simp
          simp [Cut.Bk.toM, Cut.Bk.toB, this]
        have hob' : ob ∈ k.toM ++ k.bC ++ k.bP ++ k.bK ++ bufs := List.mem_append_left _ hobT
        have hi := (hH.fresh ob hob').2
        unfold InHeapB at hi
        have hal16 := le_alignSize (16 * v.ood.1.length)
        have hl4 := o4.1
        simp only [GenF.Layouts.E.byteSize, List.length_map] at hl4
        refine eAt_move he fun o ho _ => hnb ob hob' (hneT ob hobT) _ ?_
        simp only [Hole.Mem, Hole.stop]
        rw [addK_addK, toNat_add_ofNat (by omega)]
        omega
    · simp only [GenF.Layouts.StackClaim.f1, GenF.Layouts.E.c0, BitVec.add_zero]
      rw [hk1 64 (by decide), g4, o6]
    · simp only [GenF.Layouts.StackClaim.f1, GenF.Layouts.E.c1, BitVec.add_assoc, BitVec.ofNat_add_ofNat,
        Nat.reduceAdd]
      rw [hk1 72 (by decide), g5, o7]
  have hpush := Rv64mc.ProofF.Multilinear.ExtendClaims.StackClaimsAtH.push (M' := M2) (x := (.eq v.ood.1, v.ood.2))
    (eb := k.bO) hSC
    (fun o ho _ => by rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]; exact kst _ (by omega) (by omega))
    (by rw [el, ← hM2, MachineState.getMem_setMem_eq, hlen, hx8]; exact (BitVec.ofNat_add _ 1).symm)
    (by rw [ec, h0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, hlen]; exact hroom)
    (fun j hj o ho _ => by
      rw [hlen] at hj
      rw [ep, h8, addK_addK]
      refine hfr2 _ ?_
      rintro (h | h)
      · rw [toNat_add_ofNat (by omega)] at h; omega
      · have := congrArg BitVec.toNat h
        rw [toNat_add_ofNat (by omega), e872] at this
        omega)
    (by rw [ep, h8, hlen, ← hA]; exact hx)
    (by
      rw [hbs]
      exact fun y ⟨x, hx, hm⟩ => hnb x (List.mem_append_right _ (by rw [hbs]; exact List.mem_append_right _ hx))
        (hneE x hx) y hm)
  -- the heap
  have hH2 := heapAt_stk (heapAt_blk8 hH hfr0 fun y hy => ⟨bb, hbbo, hslot y hy⟩) hfr1
    fun y hy => by rw [hy, e872]; omega
  -- `Fix8`, the point, the claims and the transcript
  have hfw : FrameW (WS V (k.toM ++ k.bC ++ k.bP ++ k.bK ++ V.live)
      (fun y => V.sp.toNat + 872 ≤ y.toNat ∧ y.toNat < V.sp.toNat + 880)) M M2 := fun y hy => hfr2 y fun hs => by
    rcases hs with hs | rfl
    · refine hy (.inr (.inr (.inr ⟨by omega, by omega, ?_⟩)))
      rintro ⟨x, hx, -, hmx⟩
      rcases List.mem_append.1 hx with hx | hx
      · exact hneT x hx (hD x (hlvown x (List.mem_append_left _ hx)) bb hbbl _ hmx (hslot y hs))
      · exact hbl ((hD x (heapAt_sub hH x hx) bb hbbl _ hmx (hslot y hs)) ▸ hx)
    · exact hy (.inr (.inl ⟨by rw [e872], by rw [e872]; omega⟩))
  have hst : V.env.Static M2 := by
    rw [← hM2]
    exact V.env.static_setMem_stack (V.env.static_frameW hS.fix.md.fr.static hfr0 fun y hy => .inl (by omega))
      (by rw [e872]; omega)
  have hcd : M2.code = M.code := by rw [← hM2, MachineState.code_setMem, hcd1]
  obtain ⟨hfix, hpt, hcl, htr, -, -⟩ := keep10b hO hS.fix hS.point hS.claims hS.tr hH
    (fun x hx => List.mem_append_left _ hx) (fun x hx => hx) hfw (fun a ha => ⟨by unfold O10; omega, by omega⟩)
    h2 hst hcd
  -- the stack's log
  have hLA := hS.fix.md.layout
  unfold Cut.LayAt LayoutAtH at hLA
  have hsl : M.getMem (V.sp + 1432#64) = BitVec.ofNat 64 v.l.stackLog := by
    have := hLA.2.2.2.2.2.2.2.2.1
    rwa [hO.sl_eq, BitVec.add_assoc] at this
  obtain ⟨c, e19, hlen', hc60, hKb⟩ := hS.slices
  refine ⟨hfix, hS.model, hS.extF, hpt, hcl, ⟨c, h19.trans e19, hlen', hc60, h22 ▸ hKb⟩,
    ⟨h2, h23.trans hS.regs.2.1, h24.trans hS.regs.2.2.1, h9, h12.trans hsl, h14.trans (kst 864 (by decide)
      (by decide)).symm, by rw [h15, hx8]; exact (BitVec.ofNat_add _ 1).symm⟩,
    ⟨bufs, hpush, by rw [kst 856 (by decide) (by decide)]; exact (hS.stk.choose_spec.2.1), hH2⟩, htr⟩

set_option rv_sym.heap true in
/-- **Labels 972 to 992**: from `S972`, the OOD claim's six stores and the count's, to `S993` at label 993. -/
theorem seg10P (hO : Ok V L need) {v : Cut.V} {k : Cut.Bk} {lv : List Hole} {r : Reg → Word}
    {M : MachineState} (hS : S972 V v k lv r M) (hK : ∀ r M, S993 V v k lv r M → At V 1986 r M) :
    At V 1944 r M := by
  have hfr := hS.fix.md.fr
  have hp := hO.fx.ctx.hp
  have hfrn := hO.frn
  have hly := V.env.layout
  have hao := V.env.alloc_ok
  unfold AllocEnv.Ok at hao
  have h2 : r .x2 = V.sp := hS.regs.1
  have hWs : WindowsH V.env V.top M := hO.fx.ctx.win.after hfr.code
  have hWsp : WindowsH V.env V.sp M := hWs.callee (by omega)
  obtain ⟨hAlo, hAhi, hA8⟩ := hS.slot10
  have hkey : ∀ x : Word, (x = M.getMem (V.sp + 864#64) + (r .x8 <<< 6 + r .x8 <<< 4) ∨ ∃ o, o + 8 ≤ 80 ∧
      o % 8 = 0 ∧ x = M.getMem (V.sp + 864#64) + (r .x8 <<< 6 + r .x8 <<< 4) + BitVec.ofNat 64 o) →
      inWindow x 8 = true ∧ x.toNat % 8 = 0 ∧ ∀ m' : MachineState, m'.code = M.code → noCodeAt m' x 8 = true := by
    intro x hx
    have e : x.toNat + 8 ≤ (M.getMem (V.sp + 864#64) + (r .x8 <<< 6 + r .x8 <<< 4)).toNat + 80 ∧
        (M.getMem (V.sp + 864#64) + (r .x8 <<< 6 + r .x8 <<< 4)).toNat ≤ x.toNat ∧ x.toNat % 8 = 0 := by
      rcases hx with rfl | ⟨o, h1, h3, rfl⟩
      · omega
      · rw [toNat_add_ofNat (by omega)]; omega
    have hw : inWindow x 8 = true := hWs.heap (by omega) (by omega)
    exact ⟨hw, e.2.2, fun m' hc => (hWs.after hc).noCodeAt hw (by decide)⟩
  have hne : ∀ o, o < 0x620 → ∀ j, j < 80 →
      V.sp + BitVec.ofNat 64 o ≠ M.getMem (V.sp + 864#64) + (r .x8 <<< 6 + r .x8 <<< 4) + BitVec.ofNat 64 j :=
    fun o ho j hj h => by
      have := congrArg BitVec.toNat h
      rw [hO.sl_toNat ho, toNat_add_ofNat (by omega)] at this
      omega
  have hne0 : ∀ o, o < 0x620 → V.sp + BitVec.ofNat 64 o ≠ M.getMem (V.sp + 864#64) + (r .x8 <<< 6 + r .x8 <<< 4) :=
    fun o ho h => by simpa using hne o ho 0 (by decide) (by simpa using h)
  unfold At Layout.Frame.At
  have hR := h2
  rv_introT hR
  rv_symTH hp stop [1986]
  exact hK _ _ (s993_of10 hO hS (Tactic.rf_get_x2 ..) (Tactic.rf_get_x9 ..) (Tactic.rf_get_x12 ..)
    (Tactic.rf_get_x14 ..) (Tactic.rf_get_x15 ..) (Tactic.rf_get_x19 ..) (Tactic.rf_get_x22 ..)
    (Tactic.rf_get_x23 ..) (Tactic.rf_get_x24 ..))

/-! ## Axioms -/

/-- info: 'Rv64mc.ProofF.Walk.mp10_keep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.mp10_keep

/-- info: 'Rv64mc.ProofF.Walk.mp10_get' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.mp10_get

/-- info: 'Rv64mc.ProofF.Walk.e80_10' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.e80_10

/-- info: 'Rv64mc.ProofF.Walk.S972.hdr10' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.S972.hdr10

/-- info: 'Rv64mc.ProofF.Walk.S972.slot10' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.S972.slot10

/-- info: 'Rv64mc.ProofF.Walk.s993_of10' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.s993_of10

/-- info: 'Rv64mc.ProofF.Walk.seg10P' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.seg10P

end Rv64mc.ProofF.Walk
