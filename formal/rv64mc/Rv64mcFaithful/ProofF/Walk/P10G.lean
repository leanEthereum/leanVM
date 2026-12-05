/-
  Rv64mcFaithful.ProofF.Walk.P10G

  **The stack claims' room for the OOD claim** (labels 969 to 971, 1292 to 1295): from `S969`, the stack claims'
  capacity and length read; with room, to label 972 (`S972`); full, `grow_one` (1294) on the header at `sp + 0x358`
  to `max (2 len) 4`, the buffer moved by the byte copy, back to label 972. The grow's stop halts only without
  `Room`, bounded by `Cut.budget_own` within `ocOpen`.

  ## Main definitions

  * `S972`

  ## Main results

  * `Fix8.x2_10`, `S969.regs10`, `S969.hdr10`, `s972_room10`, `heapAt_grow10`, `S969.grow10`, `seg10G`, `seg10C`
-/

import Rv64mcFaithful.ProofF.Walk.P10B2
import Rv64mcFaithful.ProofF.Multilinear.ExtendClaims.Push

namespace Rv64mc.ProofF.Walk

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Alloc.Hyps
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.GenF.Verifier.Walk (Link tmpl)
open Rv64mc.ProofF.Multilinear.ExtendClaims (WK BK)
open Rv64mc.ProofF.Auto (AllocAtS GrowNew GrowHdrW)

variable {V : Ent} {L : Link} {need : Nat}

/-- **Label 972**: the stack claims with room for the OOD claim (capacity `capTo` of the count after the push), the
OOD claim's push charged (`ocOpen`); `s0` the count. -/
structure S972 (V : Ent) (v : Cut.V) (k : Cut.Bk) (lv : List Hole) (r : Reg → Word) (M : MachineState) : Prop where
  fix : Fix8 V v k r M
  model : Cut.RunR V.bc V.pi V.pf v
  extF : ¬ ExtendClaimsFail v.claims v.l
  point : Cut.PubPt V.R0 M v k.bP
  claims : ColumnClaimsAtH M (Cut.sl V.R0 0x328) v.claims k.bC
  slices : ∃ c, r .x19 = BitVec.ofNat 64 c ∧ v.ko.inputs.2.length ≤ c ∧ c < 2 ^ 60 ∧ BufH (r .x22) (16 * c) k.bK
  regs : r .x2 = V.sp ∧ r .x23 = BitVec.ofNat 64 v.kS ∧ r .x24 = BitVec.ofNat 64 v.kE ∧
    r .x8 = BitVec.ofNat 64 (Cut.nStack v)
  stk : ∃ bufs, StackClaimsAtH M (V.sp + 856#64)
      ((.placedRing v.q v.rs.2, v.rs.1) :: v.claims.filterMap (Model.onStackRust v.l)) bufs ∧
    M.getMem (V.sp + 856#64) = BitVec.ofNat 64 (capTo (capTo 1 (Cut.nStack v)) (Cut.nStack v + 1)) ∧
    Cut.HeapAt V.env V.bc V.pi V.pf V.live V.τ lv M (k.toM ++ k.bC ++ k.bP ++ k.bK ++ bufs) 11 (Cut.ocOpen v)
  tr : Cut.Tr V.env V.pbs V.R0 M v.t8

/-- `Fix8` reads of the registers only the stack pointer. -/
theorem Fix8.x2_10 {v : Cut.V} {k : Cut.Bk} {r r' : Reg → Word} {M : MachineState} (h : Fix8 V v k r M)
    (h2 : r' .x2 = r .x2) : Fix8 V v k r' M :=
  let ⟨⟨⟨f1, f2, f3, f4, f5, f6, f7⟩, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13⟩, b, c⟩ := h
  ⟨⟨⟨f1, h2.trans f2, f3, f4, f5, f6, f7⟩, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13⟩, b, c⟩

/-- `S969` reads of the registers only `sp`, the slices' and the stream's positions. -/
theorem S969.regs10 {v : Cut.V} {k : Cut.Bk} {lv : List Hole} {r r' : Reg → Word} {M : MachineState}
    (hS : S969 V v k lv r M) (h2 : r' .x2 = r .x2) (h19 : r' .x19 = r .x19) (h22 : r' .x22 = r .x22)
    (h23 : r' .x23 = r .x23) (h24 : r' .x24 = r .x24) : S969 V v k lv r' M := by
  obtain ⟨c, e19, hlen, hc60, hKb⟩ := hS.slices
  exact ⟨hS.fix.x2_10 h2, hS.model, hS.extF, hS.point, hS.claims, ⟨c, h19.trans e19, hlen, hc60, h22 ▸ hKb⟩,
    ⟨h2.trans hS.regs.1, h23.trans hS.regs.2.1, h24.trans hS.regs.2.2⟩, hS.stk, hS.tr⟩

/-- **The stack claims at `S969`**: the header's words, the count `nStack`, the capacity `capTo 1 nStack`. -/
theorem S969.hdr10 {v : Cut.V} {k : Cut.Bk} {lv : List Hole} {r : Reg → Word} {M : MachineState}
    (hS : S969 V v k lv r M) : ∃ (bufs : List Hole) (cap : Nat) (ptr : Word) (buf : List Hole)
      (ebs : List (List Hole)),
      StackClaimsAtH M (V.sp + 856#64)
        ((.placedRing v.q v.rs.2, v.rs.1) :: v.claims.filterMap (Model.onStackRust v.l)) bufs ∧
      Cut.HeapAt V.env V.bc V.pi V.pf V.live V.τ lv M (k.toM ++ k.bC ++ k.bP ++ k.bK ++ bufs) 11
        (Cut.ocPub v.bus v.evs v.m0p.variableCount 2 (2 + (Cut.kClaims v.ko).length) +
          alignSize GenF.Layouts.StackClaim.byteSize) ∧
      M.getMem (V.sp + 856#64) = BitVec.ofNat 64 cap ∧ M.getMem (V.sp + 864#64) = ptr ∧
      M.getMem (V.sp + 872#64) = BitVec.ofNat 64 (Cut.nStack v) ∧ cap = capTo 1 (Cut.nStack v) ∧
      Cut.nStack v ≤ cap ∧ cap < 2 ^ 64 ∧ ptr.toNat + 80 * cap < 2 ^ 64 ∧ BufH ptr (80 * cap) buf ∧
      bufs = buf ++ ebs.flatten := by
  obtain ⟨bufs, hSC, hcap, hH⟩ := hS.stk
  have hSC' := hSC
  obtain ⟨cap, ptr, buf, ebs, h0, h8, h16, hle, hlt, hov, hbuf, -, -, hbs⟩ := hSC'
  simp only [GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr, GenF.Layouts.Vec.len, BitVec.add_zero,
    BitVec.add_assoc, BitVec.ofNat_add_ofNat, Nat.reduceAdd, List.length_cons] at h0 h8 h16 hle
  have hn : (v.claims.filterMap (Model.onStackRust v.l)).length + 1 = Cut.nStack v := by
    unfold Cut.nStack; omega
  rw [hn] at h16 hle
  have hc : cap = capTo 1 (Cut.nStack v) := by
    rw [← hcap, memNat, BitVec.ofNat_toNat, BitVec.setWidth_eq, h0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  exact ⟨bufs, cap, ptr, buf, ebs, hSC, hH, h0, h8, h16, hc, hle, hlt, hov, hbuf, hbs⟩

/-- **`S972` with room** (labels 969 to 971, the branch not taken): the count below the capacity, no grow; the
OOD claim's push charged nothing (`Cut.ocOpen_eq`). -/
theorem s972_room10 {v : Cut.V} {k : Cut.Bk} {lv : List Hole} {r : Reg → Word} {M : MachineState}
    (hS : S969 V v k lv r M) (h8 : r .x8 = M.getMem (V.sp + 872#64))
    (hne : ¬ M.getMem (V.sp + 872#64) = M.getMem (V.sp + 856#64)) : S972 V v k lv r M := by
  obtain ⟨bufs, cap, ptr, buf, ebs, hSC, hH, h0, -, h16, hc, hle, hlt, -, -, -⟩ := hS.hdr10
  have hlt' : Cut.nStack v < capTo 1 (Cut.nStack v) := by
    rcases Nat.lt_or_ge (Cut.nStack v) cap with h | h
    · rwa [← hc]
    · exact absurd (by rw [h16, h0, show Cut.nStack v = cap by omega]) hne
  have hoc : Cut.ocOpen v = Cut.ocPub v.bus v.evs v.m0p.variableCount 2 (2 + (Cut.kClaims v.ko).length) +
      alignSize GenF.Layouts.StackClaim.byteSize := by
    rw [Cut.ocOpen_eq]; simp only [hlt', ↓reduceIte, Nat.add_zero]
  obtain ⟨c, e19, hlen, hc60, hKb⟩ := hS.slices
  refine ⟨hS.fix, hS.model, hS.extF, hS.point, hS.claims, ⟨c, e19, hlen, hc60, hKb⟩,
    ⟨hS.regs.1, hS.regs.2.1, hS.regs.2.2, h8.trans h16⟩, ⟨bufs, hSC, ?_, by rw [hoc]; exact hH⟩, hS.tr⟩
  rw [capTo_le_eq (show Cut.nStack v + 1 ≤ capTo 1 (Cut.nStack v) by omega), h0, hc]

/-- **The heap past a grow** at budget entry `j`: the old buffer freed, the new block held, its charge within `oc'`. -/
theorem heapAt_grow10 {M m1 : MachineState} {lv O E : List Hole} {cap ptr nc q s j : Nat} {g g' : LHeap}
    {τc oc oc' : Nat}
    (hH : Cut.HeapAt V.env V.bc V.pi V.pf V.live V.τ lv M (O ++ (oldBlocks cap ptr s ++ E)) j oc)
    (hbud : τc + walkOwnP V.bc V.pi V.pf ≤ V.τ + Cut.spentTo V.bc V.pi V.pf j + oc)
    (hN : GrowNew V.env g lv τc cap ptr nc 8 s q g' m1) (hoc : oc + alignSize (s * nc) ≤ oc')
    (hw : oc' ≤ walkOwnP V.bc V.pi V.pf) :
    Cut.HeapAt V.env V.bc V.pi V.pf V.live V.τ (growLive lv cap ptr s q nc) m1
      (O ++ (⟨q, alignSize (s * nc)⟩ :: E)) j oc' := by
  obtain ⟨hp, hf, hn, -, -⟩ := hH
  have hlv : ∀ b ∈ O ++ E, b ∈ lv := fun b hb => hp.symm.subset (by
    rcases List.mem_append.1 hb with hb | hb
    · exact List.mem_append_left _ (List.mem_append_left _ hb)
    · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ hb)))
  have hnb := hN.fresh
  have hlL : ∀ b ∈ V.live, b ∈ lv := fun b hb => hp.symm.subset (List.mem_append_right _ hb)
  refine ⟨?_, fun b hb => ?_, ?_, ⟨τc + alignSize (s * nc), ⟨g', hN.mem, by simp, hN.top⟩, by omega⟩, hw⟩
  · have hm : (O ++ (⟨q, alignSize (s * nc)⟩ :: E)) ++ V.live = O ++ ⟨q, alignSize (s * nc)⟩ :: (E ++ V.live) := by
      simp
    rw [hm]
    refine List.Perm.trans ?_ List.perm_middle.symm
    unfold growLive
    by_cases hc : cap = 0
    · simp only [hc, ↓reduceIte, oldBlocks, List.nil_append] at hp ⊢
      exact hp.cons _ |>.trans (by simp)
    · simp only [hc, ↓reduceIte, oldBlocks] at hp ⊢
      have hob : (⟨ptr, alignSize (s * cap)⟩ : Hole) ∈ lv := hp.symm.subset (by simp)
      have hne : (⟨q, alignSize (s * nc)⟩ : Hole) ≠ ⟨ptr, alignSize (s * cap)⟩ := fun e => hnb (e ▸ hob)
      rw [List.erase_cons_tail (by simpa using hne)]
      refine List.Perm.cons _ ?_
      have h1 := hp.erase ⟨ptr, alignSize (s * cap)⟩
      have e : (O ++ ([⟨ptr, alignSize (s * cap)⟩] ++ E) ++ V.live) =
          O ++ ⟨ptr, alignSize (s * cap)⟩ :: (E ++ V.live) := by simp
      rw [e] at h1
      refine h1.trans ?_
      refine (List.perm_middle.erase _).trans ?_
      simp
  · rcases List.mem_append.1 hb with hb | hb
    · exact hf b (List.mem_append_left _ hb)
    · rcases List.mem_cons.1 hb with rfl | hb
      · exact ⟨fun h => hnb (hlL _ h), hN.lo, hN.hi, hN.al8⟩
      · exact hf b (List.mem_append_right _ (List.mem_append_right _ hb))
  · refine List.nodup_middle.2 (List.Nodup.cons (fun h => hnb (hlv _ h)) ?_)
    exact hn.sublist (List.Sublist.append_left (List.sublist_append_right _ _) _)

-- The assembly of `S972` after the grow: the claims moved, the frame, the point, the claims and the heap each kept
-- across the grow's write set.
/-- **`S972` after the grow** (labels 1294, 1295): the grow's new block for the old stack claims' buffer, the claims
moved to it at `max (2 len) 4`, the push charged (`Cut.ocOpen_eq`); the registers kept by the callee. -/
theorem S969.grow10 (hO : Ok V L need) {v : Cut.V} {k : Cut.Bk} {lv : List Hole} {r : Reg → Word}
    {M : MachineState} (hS : S969 V v k lv r M) {bufs : List Hole} {cap : Nat} {ptr : Word} {buf : List Hole}
    {ebs : List (List Hole)}
    (hSC : StackClaimsAtH M (V.sp + 856#64)
      ((.placedRing v.q v.rs.2, v.rs.1) :: v.claims.filterMap (Model.onStackRust v.l)) bufs)
    (hH : Cut.HeapAt V.env V.bc V.pi V.pf V.live V.τ lv M (k.toM ++ k.bC ++ k.bP ++ k.bK ++ bufs) 11
      (Cut.ocPub v.bus v.evs v.m0p.variableCount 2 (2 + (Cut.kClaims v.ko).length) +
        alignSize GenF.Layouts.StackClaim.byteSize))
    (h0 : M.getMem (V.sp + 856#64) = BitVec.ofNat 64 cap) (h8 : M.getMem (V.sp + 864#64) = ptr)
    (h16 : M.getMem (V.sp + 872#64) = BitVec.ofNat 64 (Cut.nStack v)) (hc : cap = capTo 1 (Cut.nStack v))
    (hfull : Cut.nStack v = cap) (hlt : cap < 2 ^ 64) (hov : ptr.toNat + 80 * cap < 2 ^ 64)
    (hbuf : BufH ptr (80 * cap) buf) (hbs : bufs = buf ++ ebs.flatten) {g g0 : LHeap} {τc : Nat}
    (hA : AllocAt V.env.alloc M g0 lv)
    (hbud : τc + walkOwnP V.bc V.pi V.pf ≤ V.τ + Cut.spentTo V.bc V.pi V.pf 11 +
      (Cut.ocPub v.bus v.evs v.m0p.variableCount 2 (2 + (Cut.kClaims v.ko).length) +
        alignSize GenF.Layouts.StackClaim.byteSize))
    {Rg : Reg → Word} (hRg : Rg .x2 = V.sp) {m1 : MachineState}
    (hk : ∀ a, ¬ GrowHdrW V.env lv buf (V.sp + 856#64) Rg M a → m1.getMem a = M.getMem a)
    (hst : V.env.Static m1) (hcd : m1.code = M.code) {q : Nat} {g' : LHeap}
    (hN : GrowNew V.env g lv τc cap ptr.toNat (max (2 * cap) 4) 8 80 q g' m1)
    (hc1 : memNat m1 (V.sp + 856#64).toNat = max (2 * cap) 4)
    (hq1 : memNat m1 ((V.sp + 856#64).toNat + 8) = q)
    (hcp : Copied M m1 ptr.toNat q (80 * cap))
    {r' : Reg → Word} (h2 : r' .x2 = V.sp) (h8r : r' .x8 = BitVec.ofNat 64 (Cut.nStack v))
    (h19 : r' .x19 = r .x19) (h22 : r' .x22 = r .x22) (h23 : r' .x23 = r .x23) (h24 : r' .x24 = r .x24) :
    S972 V v k (growLive lv cap ptr.toNat 80 q (max (2 * cap) 4)) r' m1 := by
  have hfrn := hO.frn
  have hly := V.env.layout
  have hao := V.env.alloc_ok
  unfold AllocEnv.Ok at hao
  have esl : ∀ o, o < 0x620 → (V.sp + BitVec.ofNat 64 o).toNat = V.sp.toNat + o := fun o ho => hO.sl_toNat ho
  have e856 := esl 856 (by decide)
  have e8w : (V.sp + 856#64 + 8).toNat = V.sp.toNat + 864 := by bv_omega
  subst hbs
  have hold : oldBlocks cap ptr.toNat 80 = buf := Rv64mc.ProofF.Multilinear.ExtendClaims.oldBlocks_eq hbuf
  have hn' := hH.nodup
  have hnb := (List.nodup_append.1 hn').2.1
  -- the blocks the grow keeps
  have hX : ∀ x ∈ k.toM ++ k.bC ++ k.bP ++ k.bK ++ V.live ++ ebs.flatten, x ∈ lv ∧ x ∉ buf := fun x hx => by
    rcases List.mem_append.1 hx with hx | hx
    · rcases List.mem_append.1 hx with hx | hx
      · exact ⟨heapAt_mem8 hH (List.mem_append_left _ hx), fun hb =>
          (List.nodup_append.1 hn').2.2 x hx x (List.mem_append_left _ hb) rfl⟩
      · exact ⟨heapAt_sub hH x hx, fun hb => (hH.fresh x (List.mem_append_right _ (List.mem_append_left _ hb))).1 hx⟩
    · exact ⟨heapAt_mem8 hH (List.mem_append_right _ (List.mem_append_right _ hx)), fun hb =>
        (List.nodup_append.1 hnb).2.2 x hb x hx rfl⟩
  have hf := ws_of9r (out := fun _ _ x => x = V.sp + 856#64 ∨ x = V.sp + 856#64 + 8) hRg hX hk
  have hout : ∀ a, (a = V.sp + 856#64 ∨ a = V.sp + 856#64 + 8) → O10 V.sp a ∧ V.sp.toNat + 0x358 ≤ a.toNat := by
    rintro a (rfl | rfl)
    · unfold O10; rw [e856]; omega
    · unfold O10; rw [e8w]; omega
  obtain ⟨hfix, hpt, hcl, htr, -, -⟩ := keep10b hO hS.fix hS.point hS.claims hS.tr hH
    (fun x hx => List.mem_append_left _ hx) (fun x hx => List.mem_append_left _ hx) hf hout h2 hst hcd
  have hBE : BK M m1 ebs.flatten := fun y hy => hf y (hO.mw_blk9r (fun b hb =>
    ⟨List.mem_append_right _ hb, (hH.fresh b (List.mem_append_right _ (List.mem_append_right _ hb))).2⟩)
    (fun a ha => by have := hout a ha; omega) hy)
  have hn872 : ¬ (V.sp + 872#64 = V.sp + 856#64 ∨ V.sp + 872#64 = V.sp + 856#64 + 8) := by
    rintro (h | h) <;> have := congrArg BitVec.toNat h
    · rw [esl 872 (by decide), e856] at this; omega
    · rw [esl 872 (by decide), e8w] at this; omega
  have h872 : V.sp.toNat ≤ (V.sp + 872#64).toNat := by rw [esl 872 (by decide)]; omega
  have hl1 : m1.getMem (V.sp + 872#64) = M.getMem (V.sp + 872#64) := hf _ (hO.mw_frame h872 hn872)
  -- the header's new words
  have hhi := hN.hi
  have hlo := hN.lo
  have hq8 := hN.al8
  have hasz := le_alignSize (80 * max (2 * cap) 4)
  have hnc : max (2 * cap) 4 < 2 ^ 64 := by omega
  have hc1' : m1.getMem (V.sp + 856#64) = BitVec.ofNat 64 (max (2 * cap) 4) := by
    unfold memNat at hc1
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at hc1
    exact BitVec.eq_of_toNat_eq (by rw [hc1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnc])
  have hp1 : m1.getMem (V.sp + 864#64) = BitVec.ofNat 64 q := by
    unfold memNat at hq1
    have e : BitVec.ofNat 64 ((V.sp + 856#64).toNat + 8) = V.sp + 864#64 :=
      BitVec.eq_of_toNat_eq (by rw [esl 864 (by decide), BitVec.toNat_ofNat, e856, Nat.mod_eq_of_lt (by omega)])
    rw [e] at hq1
    exact BitVec.eq_of_toNat_eq (by rw [hq1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
  have hpa : 0 < cap → ptr.toNat % 8 = 0 := fun h0 => by
    rcases hbuf with ⟨h, -⟩ | ⟨-, b, rfl, hb1, -⟩
    · omega
    · rw [← hb1]
      exact (allocAt_block hA (heapAt_mem8 hH (List.mem_append_right _ (List.mem_append_left _
        (List.mem_singleton_self b))))).2.2
  have ec : V.sp + 856#64 + BitVec.ofNat 64 GenF.Layouts.Vec.cap = V.sp + 856#64 := BitVec.add_zero _
  have ep : V.sp + 856#64 + BitVec.ofNat 64 GenF.Layouts.Vec.ptr = V.sp + 864#64 := by
    rw [BitVec.add_assoc]; rfl
  have el : V.sp + 856#64 + BitVec.ofNat 64 GenF.Layouts.Vec.len = V.sp + 872#64 := by
    rw [BitVec.add_assoc]; rfl
  have hlen : ((.placedRing v.q v.rs.2, v.rs.1) :: v.claims.filterMap (Model.onStackRust v.l)).length = cap := by
    rw [← hfull]; unfold Cut.nStack; simp only [List.length_cons]; omega
  have ea : ∀ (w : Word) (x : Nat), w + BitVec.ofNat 64 x = BitVec.ofNat 64 (w.toNat + x) := fun w x => by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, Nat.add_mod]
  have hSCn := Rv64mc.ProofF.Multilinear.ExtendClaims.StackClaimsAtH.grow (nb := ⟨q, alignSize (80 * max (2 * cap) 4)⟩)
    (nc := max (2 * cap) 4)
    (q := BitVec.ofNat 64 q) hSC (by rw [ec]; exact h0) hlt (by rw [ep]; exact h8) hbuf (by rw [ec]; exact hc1')
    (by rw [ep]; exact hp1) (by rw [el, hl1, h16, hlen, hfull]) (by omega) hnc
    (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)
    (.inr ⟨by omega, _, rfl, by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)], rfl⟩)
    (fun j hj o ho h8' => by
      rw [hlen] at hj
      have a1 : BitVec.ofNat 64 q + BitVec.ofNat 64 (80 * j) + BitVec.ofNat 64 o =
          BitVec.ofNat 64 (q + (80 * j + o)) := by
        rw [addK_addK]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
      have a2 : ptr + BitVec.ofNat 64 (80 * j) + BitVec.ofNat 64 o =
          BitVec.ofNat 64 (ptr.toNat + (80 * j + o)) := by
        rw [addK_addK, ea]
      rw [a1, a2]
      exact word_of_bytes_nat hq8 (hpa (by omega)) (by omega) hov (by omega) (by omega) hcp) hBE
  -- the heap
  have hnl : ¬ Cut.nStack v < capTo 1 (Cut.nStack v) := by omega
  have hH' := heapAt_grow10 (O := k.toM ++ k.bC ++ k.bP ++ k.bK) (E := ebs.flatten) (by rw [hold]; exact hH) hbud
    hN (oc' := Cut.ocOpen v)
    (by rw [Cut.ocOpen_eq]; simp only [hnl, ↓reduceIte]; rw [← hc])
    (Cut.ocOpen_le hS.model)
  obtain ⟨c, e19, hlen', hc60, hKb⟩ := hS.slices
  refine ⟨hfix, hS.model, hS.extF, hpt, hcl, ⟨c, h19.trans e19, hlen', hc60, h22 ▸ hKb⟩,
    ⟨h2, h23.trans hS.regs.2.1, h24.trans hS.regs.2.2, h8r⟩, ⟨_, hSCn, ?_, hH'⟩, htr⟩
  rw [hc1', ← hc, ← hfull, capTo_gt_eq (by omega), capTo_le_eq (by omega)]

set_option rv_sym.heap true in
/-- **Labels 1292 to 1295**: from `S969` with the stack claims full, the grow to label 972 with room (`S972`). -/
theorem seg10G (hO : Ok V L need) {v : Cut.V} {k : Cut.Bk} {lv : List Hole} {r : Reg → Word}
    {M : MachineState} (hS : S969 V v k lv r M) (h8 : r .x8 = M.getMem (V.sp + 872#64))
    (hc : M.getMem (V.sp + 872#64) = M.getMem (V.sp + 856#64))
    (hK : ∀ lv r M, S972 V v k lv r M → At V 1944 r M) : At V 2584 r M := by
  have hCx := hO.fx.ctx
  have hp := hCx.hp
  have hL := hO.fx.hL
  have hfrn := hO.frn
  have hfr := hS.fix.md.fr
  have h2 : r .x2 = V.sp := hS.regs.1
  have hae := hCx.hae
  have hWsp : WindowsH V.env V.sp M := (hCx.win.after hfr.code).callee (by omega)
  obtain ⟨bufs, cap, ptr, buf, ebs, hSC, hH, h0, h8m, h16, hcc, hle, hlt, hov, hbuf, hbs⟩ := hS.hdr10
  have hfull : Cut.nStack v = cap := by
    have h := congrArg BitVec.toNat (h16.symm.trans (hc.trans h0))
    rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hlt] at h
  obtain ⟨τc, ⟨g, hA, -, hτ⟩, hbud⟩ := hH.budget
  obtain ⟨nG, hgr, hnG⟩ := hO.callees.growGC
  have hold : oldBlocks cap ptr.toNat 80 = buf := Rv64mc.ProofF.Multilinear.ExtendClaims.oldBlocks_eq hbuf
  have hg := hgr.siteHdr hae (g := g) (lv := lv) hτ (a := V.sp + 856#64) (cap := cap) (ptr := ptr.toNat) (s := 80)
    (n := max (2 * cap) 4) hold
  have e856 : (V.sp + 856#64).toNat = V.sp.toNat + 856 := hO.sl_toNat (by decide)
  have e864 : (V.sp + 864#64).toNat = (V.sp + 856#64).toNat + 8 := by
    rw [hO.sl_toNat (by decide), e856]
  have hbl : ∀ x ∈ buf, x ∈ lv := fun x hx => heapAt_mem8 hH (by rw [hbs]; simp [hx])
  unfold At Layout.Frame.At
  have hR' := h2
  rv_introT hR'
  rv_symTH hp stop [1944] with [hL, hnG] using [hg]
  all_goals try exact hfr.static
  all_goals try exact AllocAtS.intro hA
  · refine ⟨rfl, ?_, ?_, rfl, ?_⟩
    · show memNat M (V.sp + 856#64).toNat = _
      rw [memNat_word rfl, h0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
    · show memNat M ((V.sp + 856#64).toNat + 8) = _
      rw [memNat_word e864, h8m]
    · show max (2 * memNat M (V.sp + 856#64).toNat) 4 = _
      rw [memNat_word rfl, h0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  · exact .inl ⟨by rw [e856]; omega, by rw [e856]; omega⟩
  · -- the grow's stop: `halt`, only without room
    rintro fr st r' m' ⟨h10, hnr⟩ hacc
    refine hO.hstop fr st r' m' ⟨h10, .inl fun hRm => ?_⟩ hacc
    -- Budget note: `grow_one` stops only without `Room` for the new buffer's `alignSize (80 max (2 len) 4)`
    -- above `τc`, which `Cut.budget_own` at `j = 11` (own `ocPub` and the ring claim's box) bounds by `walkP` above
    -- the entry's `τ`: the grow is the OOD claim's push charged in `ocOpen` (`Cut.ocOpen_eq` at a full capacity),
    -- within `walkOwnP` (`Cut.ocOpen_le`).
    have hnl : ¬ Cut.nStack v < capTo 1 (Cut.nStack v) := by omega
    have ho := Cut.ocOpen_le hS.model
    rw [Cut.ocOpen_eq] at ho
    simp only [hnl, ↓reduceIte, GenF.Layouts.StackClaim.byteSize] at ho
    rw [← hcc] at ho
    have hb := Cut.budget_own hbud ho
    exact hnr (by unfold Room at hRm ⊢; omega)
  · -- the grow done: room for the push
    obtain ⟨q, g', hN, hc1, hq1, hcp⟩ := hret1_16
    exact hK _ _ _ (hS.grow10 hO hSC hH h0 h8m h16 hcc hfull hlt hov hbuf hbs hA hbud (Rg := _) rfl hret1_14
      hret1_15 hret1_17 hN hc1 hq1 hcp (Tactic.rf_get_x2 ..) ((Tactic.rf_get_x8 ..).trans (h8.trans h16))
      (Tactic.rf_get_x19 ..) (Tactic.rf_get_x22 ..) (Tactic.rf_get_x23 ..) (Tactic.rf_get_x24 ..))

set_option rv_sym.heap true in
/-- **Labels 969 to 971**: from `S969`, the stack claims' capacity and count read; with room to label 972, full
through the grow (`seg10G`). -/
theorem seg10C (hO : Ok V L need) {v : Cut.V} {k : Cut.Bk} {lv : List Hole} {r : Reg → Word}
    {M : MachineState} (hS : S969 V v k lv r M) (hK : ∀ lv r M, S972 V v k lv r M → At V 1944 r M) :
    At V 1938 r M := by
  have hp := hO.fx.ctx.hp
  have hL := hO.fx.hL
  have hfrn := hO.frn
  have hfr := hS.fix.md.fr
  have h2 : r .x2 = V.sp := hS.regs.1
  have hWs : WindowsH V.env V.top M := hO.fx.ctx.win.after hfr.code
  have hWsp : WindowsH V.env V.sp M := hWs.callee (by omega)
  unfold At Layout.Frame.At
  have hR := h2
  rv_introT hR
  rv_symTH hp stop [1944, 2584]
  · exact seg10G hO (hS.regs10 ((Tactic.rf_get_x2 ..).trans h2.symm) (Tactic.rf_get_x19 ..) (Tactic.rf_get_x22 ..)
      (Tactic.rf_get_x23 ..) (Tactic.rf_get_x24 ..)) (Tactic.rf_get_x8 ..) (by assumption) hK
  · exact hK _ _ _ (s972_room10 (hS.regs10 ((Tactic.rf_get_x2 ..).trans h2.symm) (Tactic.rf_get_x19 ..)
      (Tactic.rf_get_x22 ..)
      (Tactic.rf_get_x23 ..) (Tactic.rf_get_x24 ..)) (Tactic.rf_get_x8 ..) (by assumption))

/-! ## Axioms -/

/-- info: 'Rv64mc.ProofF.Walk.Fix8.x2_10' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.Fix8.x2_10

/-- info: 'Rv64mc.ProofF.Walk.S969.regs10' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.S969.regs10

/-- info: 'Rv64mc.ProofF.Walk.S969.hdr10' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.S969.hdr10

/-- info: 'Rv64mc.ProofF.Walk.s972_room10' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.s972_room10

/-- info: 'Rv64mc.ProofF.Walk.heapAt_grow10' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.heapAt_grow10

/-- info: 'Rv64mc.ProofF.Walk.S969.grow10' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.S969.grow10

/-- info: 'Rv64mc.ProofF.Walk.seg10G' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.seg10G

/-- info: 'Rv64mc.ProofF.Walk.seg10C' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.seg10C

end Rv64mc.ProofF.Walk
