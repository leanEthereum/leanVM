module

public import X86.Pilot.StackOpenBasis373

/-!
# `stack_open::open`'s basis: an element of the search (`h385`)

Walk `StackOpenWalksK.w385`: element `e` of pattern `j` (region 2, in the patterns' block) against frame `1264 + 16 e`
(region 1). Equal: the next element (`At385 (e + 1)`), or after the 64th the match (`At400`); different: the next
pattern
(`At380 (j + 1)`). The flag `sete %dl` tested after the loop agrees with the comparison (`dl_eq`), so the two crossed
leaves are refuted.
-/

namespace X86.Pilot.StackOpenBasis

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Cfg
  X86.Pilot.StackOpenModel X86.Pilot.StackOpenDefs X86.Pilot.StackOpenCuts X86.Pilot.StackOpenPs
  X86.Pilot.StackOpenSpec X86.Pilot.StackOpenWalksK X86.Code.F.Stack_open_open X86.Pilot.StackOpenHead

@[expose] public section

theorem pair_lo (a b : BitVec 64) : FieldPowers.lo (pair a b) = b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [FieldPowers.lo, pair, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  simp [hi]

theorem pair_hi (a b : BitVec 64) : FieldPowers.hi (pair a b) = a := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [FieldPowers.hi, pair, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  simp [hi]

/-- The search's comparison: zero exactly when the two elements are equal. -/
theorem zf_iff (a0 a1 b0 b1 : BitVec 64) :
    (BinOp.apply .or .W64 (BinOp.apply .xor .W64 b1 a1) (BinOp.apply .xor .W64 a0 b0)).toNat = 0 ↔
      pair a1 a0 = pair b1 b0 := by
  simp only [BinOp.apply, low_W64, ext_W64]
  constructor
  · intro h
    have h0 : (b1 ^^^ a1) ||| (a0 ^^^ b0) = 0#64 := BitVec.eq_of_toNat_eq (by rw [h]; rfl)
    obtain ⟨e1, e0⟩ := BitVec.or_eq_zero_iff.mp h0
    rw [BitVec.xor_eq_zero_iff.mp e1, BitVec.xor_eq_zero_iff.mp e0]
  · intro h
    have e1 := congrArg FieldPowers.hi h
    have e0 := congrArg FieldPowers.lo h
    rw [pair_hi, pair_hi] at e1
    rw [pair_lo, pair_lo] at e0
    rw [e1, e0, BitVec.xor_self, BitVec.xor_self, BitVec.or_self]
    rfl

/-- `sete %dl` then `testb %dl, %dl`. -/
theorem dl_eq (x : BitVec 64) (p : Prop) [Decidable p] :
    CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (BinOp.apply .merge .W8 x (if p then 1#64 else 0#64))
      (BinOp.apply .merge .W8 x (if p then 1#64 else 0#64))) 0#64 = !decide p := by
  by_cases h : p
  · simp only [h, ite_true, decide_true, Bool.not_true, BinOp.apply, CmpOp.apply, Gf2.low8_replaceLow,
      BitVec.and_self]
    decide
  · simp only [h, ite_false, decide_false, Bool.not_false, BinOp.apply, CmpOp.apply, Gf2.low8_replaceLow,
      BitVec.and_self]
    decide

theorem esAt_getD {d : DataMem} {p : BitVec 64} {n i : Nat} (hi : i < n) : (esAt d p n).getD i 0 = eAt d p i := by
  simp [esAt, List.getD_eq_getElem?_getD, hi]

theorem list_eq_of_getD {l1 l2 : List V} {n : Nat} (h1 : l1.length = n) (h2 : l2.length = n)
    (h : ∀ i < n, l1.getD i 0 = l2.getD i 0) : l1 = l2 := by
  apply List.ext_getElem (by omega) fun i hi1 hi2 => ?_
  have := h i (by omega)
  simpa [List.getD_eq_getElem?_getD, hi1, hi2] using this

theorem bv_lit (x : BitVec 64) {a b : Nat} (h : a % 2 ^ 64 = b % 2 ^ 64) :
    x + BitVec.ofNat 64 a = x + BitVec.ofNat 64 b := by
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat]
  exact h

theorem at_eq (x : BitVec 64) {a b : Nat} (h : a = b) : at' x a = at' x b := by rw [h]

section
variable [XHost] [AllocModel]

/-- A stack byte is data memory in the erased entry. -/
theorem stack_mE {C : Callees} {K : Nat} {m : MachineData} (hpre : Pre C K m) {q : BitVec 64}
    (hs : InRange (Stack K m).1 (Stack K m).2 q) : ((mE m).dmem.get? q).isSome := by
  have hx : ¬OutX m q := fun hx => by
    have := hpre.stkX q hs
    exact hx.elim this.1 this.2
  rw [mE_out hx]
  exact stack_some hpre hs

omit [XHost] [AllocModel] in
/-- The patterns' pointer. -/
theorem patP (d : DataMem) (m : MachineData) : ptrAt d (at' (at' (B m) 304) 24) = word d (at' (B m) 336) := by
  unfold ptrAt; rw [at2, atAdd]

omit [AllocModel] in
/-- The search's registers through a step keeping them and the memory. -/
theorem Reg380.keep {m : MachineData} {c : Nat} {d d' : MachineData} (h : Reg380 m c d) (hd : d'.dmem = d.dmem)
    (hr : ∀ r ∈ [Reg64.rax, .rbx, .rdi, .rbp, .r12, .r13, .r14], d'.regs.get64 r = d.regs.get64 r) :
    Reg380 m c d' := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (simp only [reg]; try rw [hd])
  · exact (hr .rbx (by simp)).trans h.rbx
  · exact (hr .rbp (by simp)).trans h.rbp
  · exact (hr .r12 (by simp)).trans h.r12
  · exact (hr .rdi (by simp)).trans h.rdi
  · exact (hr .r14 (by simp)).trans h.r14
  · exact (hr .r13 (by simp)).trans h.r13
  · exact (hr .rax (by simp)).trans h.rax

/-- **An element of the search.** -/
theorem h385 {C : Callees} {K k : Nat} (hp : Placed code k) : H385 C K k := by
  intro m hpre lam phi c j e st a
  have fx := a.f.fx
  obtain ⟨hB, hG, hS1, hS2, h0, h8⟩ := geo hpre
  have hk := fx.bd.cf.kept
  have hal := hpre.al
  have hGa : (G m).toNat % 16 = 0 := by omega
  have hcl := nt_le hpre
  have hc := a.f.lt
  have hLc := patsTo_len_le (claimsOf m) c
  have hjL := a.jl
  have hel := a.el
  have hL' : patL m c ≤ c := hLc
  -- the patterns' block
  have po := a.f.own.pats
  have np := a.terms.np
  have hcap : patL m c ≤ capAt st.data.dmem (at' (at' (B m) 304) 24) := Nat.le_trans (Nat.le_of_eq np.symm) po.vec.le
  have hc0 : capAt st.data.dmem (at' (at' (B m) 304) 24) ≠ 0 := by omega
  obtain ⟨-, -, pM, pN, -, -⟩ := po.vec.own hc0
  rw [patP] at pM pN
  obtain ⟨P, hP⟩ : ∃ P, word st.data.dmem (at' (B m) 336) = P := ⟨_, rfl⟩
  rw [hP] at pM pN
  have pN' := pN
  unfold NoWrap at pN'
  have eR2 : (at' P (1048 * j + 24 + 16 * e)).toNat = P.toNat + (1048 * j + 24 + 16 * e) :=
    toNat_add_ofNat _ _ (by
      have : 1048 * j + 24 + 16 * e + 16 ≤ capAt st.data.dmem (at' (at' (B m) 304) 24) * 1048 := by
        have := Nat.mul_le_mul_right 1048 (show j + 1 ≤ capAt st.data.dmem (at' (at' (B m) 304) 24) by omega)
        omega
      omega)
  have hin2 : ∀ q, InRange (at' P (1048 * j + 24 + 16 * e)) 16 q →
      InRange P (capAt st.data.dmem (at' (at' (B m) 304) 24) * 1048) q := fun q h =>
    inR_shift (o := 1048 * j + 24 + 16 * e) h (by
        have := Nat.mul_le_mul_right 1048 (show j + 1 ≤ capAt st.data.dmem (at' (at' (B m) 304) 24) by omega)
        omega)
  obtain ⟨g2M, g2N⟩ := part_ok pM pN (Kept.refl _) (b := at' P (1048 * j + 24 + 16 * e)) (n := 16) (by omega)
    (by
      have := Nat.mul_le_mul_right 1048 (show j + 1 ≤ capAt st.data.dmem (at' (at' (B m) 304) 24) by omega)
      omega)
  have aG2 := apart_G hpre (a := at' P (1048 * j + 24 + 16 * e)) (n := 16) (by decide) fun q h hs => by
    have h1 := stack_mE hpre hs
    have h2 := po.fr hc0 q (by rw [patP, hP]; exact hin2 q h)
    rw [h2] at h1
    exact absurd h1 (by decide)
  unfold Apart at aG2
  -- the frame's element
  have eC : (at' (B m) (1264 + 16 * e)).toNat = (rspOf m).toNat - 5416 + (1264 + 16 * e) := by
    simp only [at']; rw [toNat_add_ofNat _ _ (by omega), hB]
  obtain ⟨g0M, g0N, -⟩ := stackPartE hpre (b := G m) (n := 64) (by omega) (by omega)
  obtain ⟨g1M, g1N, -⟩ := stackPartE hpre (b := at' (B m) (1264 + 16 * e)) (n := 16) (by rw [eC]; omega)
    (by rw [eC]; omega)
  let E := Env.ofMachine st.data [(G m, 64), (at' (B m) (1264 + 16 * e), 16), (at' P (1048 * j + 24 + 16 * e), 16)]
    (fun _ => 0) 0
  have hwf : E.WF := by
    env_with [⟨g0M.of_kept hk, g0N⟩, ⟨g1M.of_kept hk, g1N⟩, ⟨g2M, g2N⟩] [hG, h0, h8, eC, hel, eR2, aG2]
  have hrsp : st.data.regs.get64 .rsp = G m + BitVec.ofNat 64 32 := fx.bd.rsp.trans (bG hpre)
  have e0 : E.base 0 = G m := Env.base_eq rfl
  have e1 : E.base 1 = at' (B m) (1264 + 16 * e) := Env.base_eq rfl
  have e2 : E.base 2 = at' P (1048 * j + 24 + 16 * e) := Env.base_eq rfl
  have ercx : E.regs .rcx = BitVec.ofNat 64 (32 + 16 * e) := a.rcx
  have er15 : E.regs .r15 = at' P (1048 * j) := by rw [← hP]; exact a.r15
  have hm : Match E S385 st.data := by
    match_with using [S385] [hrsp] [hG, hal, h0, h8, hGa, eC, hel, eR2]
    · simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
      rw [e0, e1, ercx, show BitVec.ofInt 64 32 = BitVec.ofNat 64 32 from rfl,
        show BitVec.ofInt 64 (-1232) = BitVec.ofNat 64 (2 ^ 64 - 1232) from rfl, aG hpre, BitVec.add_assoc,
        BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
      refine bv_lit _ ?_
      rw [show 32 + (1264 + 16 * e) + (2 ^ 64 - 1232) = 32 + (32 + 16 * e) + 2 ^ 64 by omega, Nat.add_mod_right]
    · simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
      rw [e2, ercx, er15, show BitVec.ofInt 64 8 = BitVec.ofNat 64 8 from rfl]
      simp only [at']
      rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
      exact bv_lit _ (by omega)
  -- the two elements
  have L10 : E.load 1 0 8 = word st.data.dmem (at' (B m) (1264 + 16 * e)) := by
    rw [load_eq (r := 1) rfl (g1M.of_kept hk) (by decide), show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
  have L18 : E.load 1 8 8 = word st.data.dmem (at' (B m) (1264 + (16 * e + 8))) := by
    rw [load_eq (r := 1) rfl (g1M.of_kept hk) (by decide), atAdd, ← Nat.add_assoc]
  have L20 : E.load 2 0 8 = word st.data.dmem (at' P (1048 * j + 24 + 16 * e)) := by
    rw [load_eq (r := 2) rfl g2M (by decide), show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
  have L28 : E.load 2 8 8 = word st.data.dmem (at' P (1048 * j + 24 + (16 * e + 8))) := by
    rw [load_eq (r := 2) rfl g2M (by decide), atAdd, ← Nat.add_assoc]
  have hpi : (piOf m c).getD e 0 = pair (E.load 1 8 8) (E.load 1 0 8) := by
    rw [L18, L10, ← a.pi, esAt_getD hel]
    unfold eAt
    rw [atAdd, atAdd]
  have hpt0 := (a.terms.pat j (by exact hjL)).2
  rw [patP, hP, at2] at hpt0
  have hpat : (patPi m c j).getD e 0 = pair (E.load 2 8 8) (E.load 2 0 8) := by
    rw [L28, L20, show patPi m c j = _ from hpt0.symm, esAt_getD hel]
    unfold eAt
    rw [atAdd, atAdd]
  have hcmp : (BinOp.apply .or .W64 (BinOp.apply .xor .W64 (E.load 1 8 8) (E.load 2 8 8))
      (BinOp.apply .xor .W64 (E.load 2 0 8) (E.load 1 0 8))).toNat = 0 ↔
      (patPi m c j).getD e 0 = (piOf m c).getD e 0 := by
    rw [hpat, hpi]; exact zf_iff _ _ _ _
  have hlen1 : (patPi m c j).length = 64 := by rw [show patPi m c j = _ from hpt0.symm, esAt_len]
  have hlen2 : (piOf m c).length = 64 := by rw [← a.pi, esAt_len]
  have hrcx : (E.regs .rcx).toNat = 32 + 16 * e := by
    rw [ercx, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  walk_keep hp w385 hwf a.pc hm as st1 hm1 hc1 hpc1
  all_goals cnd hc1
  all_goals ok_split w385_ok with kp0 cx0 sp0 mm0 kp1 cx1 sp1 mm1
  -- the memory and RSP are kept in every leaf
  all_goals
    have hd : st1.data.dmem = st.data.dmem := dmem_ext fun q => (hm1.sameOutside_within hwf
      (by simp only [writesWithin, mm0, mm1, List.all_nil] : writesWithin _ [] = true)) q fun ⟨p, hp, _⟩ => by
        simp at hp
  · -- different: the next pattern
    obtain ⟨-, hz⟩ := hc1
    have hne : (patPi m c j).getD e 0 ≠ (piOf m c).getD e 0 := fun h => hz (hcmp.mpr h)
    have hsp : rspOf st1.data = rspOf st.data := by
      show st1.data.regs.get64 .rsp = _
      rw [reg_of hm1 sp0]
      exact (eval_ptr rfl 32).trans hrsp.symm
    refine .done _ (.inr (.inr ⟨hpc1, a.f.of_mem hd hsp hm1.df, by rw [hd]; exact a.terms,
      a.rg.keep hd fun r hr => reg_all hm1 kp0 (by simp at hr ⊢; rcases hr with h | h | h | h | h | h | h <;>
        simp [h]), by rw [hd]; exact a.pi, by omega, ?_, fun j' hj' => ?_⟩))
    · show st1.data.regs.get64 .rcx = _
      rw [reg_of hm1 cx0, hd, hP]
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
      rw [er15, atAdd, Nat.mul_succ]
    · rcases Nat.lt_or_ge j' j with h | h
      · exact a.ne j' h
      · obtain rfl : j' = j := by omega
        exact fun h => hne (by rw [h])
  · -- different but the flag set: refuted
    obtain ⟨hd1, hz⟩ := hc1
    rw [dl_eq] at hd1
    simp [hz] at hd1
  · -- equal: the next element
    obtain ⟨h1, hz⟩ := hc1
    have heq := hcmp.mp hz
    have he : e + 1 < 64 := by rw [hrcx] at h1; omega
    have hsp : rspOf st1.data = rspOf st.data := by
      show st1.data.regs.get64 .rsp = _
      rw [reg_of hm1 sp1]
      exact (eval_ptr rfl 32).trans hrsp.symm
    refine .done _ (.inl ⟨hpc1, a.f.of_mem hd hsp hm1.df, by rw [hd]; exact a.terms,
      a.rg.keep hd fun r hr => reg_all hm1 kp1 (by simp at hr ⊢; rcases hr with h | h | h | h | h | h | h <;>
        simp [h]), by rw [hd]; exact a.pi, hjL, he, ?_, ?_, a.ne, fun e' he' => ?_⟩)
    · show st1.data.regs.get64 .r15 = _
      rw [reg_all hm1 kp1 (q := .r15) (by simp), hd]
      exact a.r15
    · show st1.data.regs.get64 .rcx = _
      rw [reg_of hm1 cx1]
      simp only [Sym.eval]
      rw [ercx, show (16 : Nat) = 16 from rfl]
      rw [show (BitVec.ofNat 64 16 : BitVec 64) = 16#64 from rfl] at *
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [← BitVec.ofNat_add]
      exact congrArg _ (by omega)
    · rcases Nat.lt_or_ge e' e with h | h
      · exact a.eq e' h
      · obtain rfl : e' = e := by omega
        exact heq
  · -- equal at the last element but the flag clear: refuted
    obtain ⟨hd1, -, hz⟩ := hc1
    rw [dl_eq] at hd1
    simp [hz] at hd1
  · -- the match
    obtain ⟨-, h1, hz⟩ := hc1
    have heq := hcmp.mp hz
    have he : e = 63 := by rw [hrcx] at h1; omega
    have hsp : rspOf st1.data = rspOf st.data := by
      show st1.data.regs.get64 .rsp = _
      rw [reg_of hm1 sp0]
      exact (eval_ptr rfl 32).trans hrsp.symm
    refine .done _ (.inr (.inl ⟨hpc1, a.f.of_mem hd hsp hm1.df, by rw [hd]; exact a.terms,
      a.rg.keep hd fun r hr => reg_all hm1 kp0 (by simp at hr ⊢; rcases hr with h | h | h | h | h | h | h <;>
        simp [h]), hjL, ?_, a.ne, ?_⟩))
    · show st1.data.regs.get64 .r15 = _
      rw [reg_all hm1 kp0 (q := .r15) (by simp), hd]
      exact a.r15
    · refine list_eq_of_getD hlen1 hlen2 fun i hi => ?_
      rcases Nat.lt_or_ge i e with h | h
      · exact a.eq i h
      · obtain rfl : i = e := by omega
        exact heq

end

end

end X86.Pilot.StackOpenBasis
