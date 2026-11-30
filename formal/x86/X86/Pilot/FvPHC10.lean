module

public import X86.Pilot.FvPHC9

/-!
# `leanvm_fv_prove`'s guest: `w274`'s leaves

`len_pre`: `j` records make at most `j` groups. `a296_room`: the leaf to 296 (room for a group more) gives `A296`.
`C296`: at the groups' `grow_one` call (`c296_of`).
-/

namespace X86.Pilot.FvPH

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.PushKit
open X86.Pilot.DropCoord (bufB szOf capOf ptrOf lenOf mem_buf SameB)
open X86.Pilot.NodeAggModel X86.Pilot.FvPModel X86.Pilot.FvPDefs X86.Pilot.FvPCuts X86.Pilot.FvPOwn
open X86.Pilot.FvPG (FW)
open X86.Pilot.FvPHCWalks
open X86.Code.F.Leanvm_fv_prove (code jumps)

@[expose] public section

theorem len_push (hs : List (Nat × List HintV)) (pc : Nat) (h : HintV) :
    (pushHint hs pc h).length ≤ hs.length + 1 := by
  unfold pushHint
  cases hs.getLast? with
  | none => simp
  | some x =>
    obtain ⟨p, l⟩ := x
    simp only
    split <;> simp <;> omega

theorem len_hStep {n l : Nat} {hs hs' : List (Nat × List HintV)} {g r : List UInt8} {pc : Nat}
    (h : (hStep n l hs).run g = some ((pc, hs'), r)) : hs'.length ≤ hs.length + 1 := by
  unfold hStep at h
  obtain ⟨w, g1, -, h2⟩ := FvPHd.run_bind.mp h
  by_cases hc : w.getD 0 0 < l ∨ n ≤ w.getD 0 0
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hc)] at h2
    cases h2
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hc)] at h2
    obtain ⟨hv, g2, -, h4⟩ := FvPHd.run_bind.mp h2
    obtain ⟨e, -⟩ := FvPHd.run_pure.mp h4
    cases e
    exact len_push _ _ _

theorem len_hintsA {n : Nat} : ∀ (j l : Nat) (hs : List (Nat × List HintV)) {l' : Nat}
    {hs' : List (Nat × List HintV)} {g r : List UInt8}, (hintsA n j l hs).run g = some ((l', hs'), r) →
    hs'.length ≤ hs.length + j
  | 0, l, hs, l', hs', g, r, h => by
    obtain ⟨e, -⟩ := FvPHd.run_pure.mp h
    cases e
    exact Nat.le_refl _
  | j + 1, l, hs, l', hs', g, r, h => by
    rw [hintsA_succ] at h
    obtain ⟨p, g1, h1, h2⟩ := FvPHd.run_bind.mp h
    have := len_hStep h2
    have := len_hintsA j l hs h1
    omega

/-- **`j` records make at most `j` groups.** -/
theorem len_pre {j : Nat} {g : List UInt8} {hd : List Nat} {ops : List (List Nat)} {l : Nat}
    {hs : List (Nat × List HintV)} {rest : List UInt8} (h : (hintsPre j).run g = some ((hd, ops, l, hs), rest)) :
    hs.length ≤ j := by
  unfold hintsPre at h
  obtain ⟨hd', g1, -, h2⟩ := FvPHd.run_bind.mp h
  obtain ⟨ops', g2, -, h4⟩ := FvPHd.run_bind.mp h2
  obtain ⟨lh, g3, h5, h6⟩ := FvPHd.run_bind.mp h4
  obtain ⟨e, -⟩ := FvPHd.run_pure.mp h6
  cases e
  have := len_hintsA j 0 [] h5
  simp only [List.length_nil] at this
  omega

section
variable [XHost] [AllocModel] {k K Kn : Nat} {M : Ms} {m : MachineData}

omit [XHost] in
/-- The groups' count below `2 ^ 32`. -/
theorem len32 {j : Nat} {hd : List Nat} {ops : List (List Nat)} {l : Nat} {hs : List (Nat × List HintV)}
    {rest : List UInt8} {d : DataMem} (h : HL m j hd ops l hs rest d) : hs.length < 2 ^ 32 := by
  have := len_pre h.run
  have hlt := h.lt
  obtain ⟨g1, hg1⟩ := FvPHd.hd_run h.run
  have h32 := FvPHd.getD_lt (FvPHd.wordsR_lt hg1) 2
  dsimp only at h32
  omega

/-- **`w274`'s leaf to 296**: room for a group more. -/
theorem a296_room (hpre : Pre K Kn M m) {j : Nat} {hd : List Nat} {ops : List (List Nat)} {l : Nat}
    {hs : List (Nat × List HintV)} {rest : List UInt8} {pc : Nat} {h : HintV} {rest2 : List UInt8}
    {d0 : MachineData} {st : MachineState} (hA : A274 k K m j hd ops l hs rest pc h rest2 d0 st) {ret : BitVec 64}
    (hwf : (E274 m st.data ret).WF) {st1 : MachineState} (hm1 : Match (E274 m st.data ret) w274.S1 st1.data)
    (hpc1 : st1.pc = Host.addrOf (k + 296)) (hc : cF.eval (E274 m st.data ret) = true) :
    A296 k K m j hd ops l hs rest pc h rest2 st1 := by
  have hk := hA.bd.kept
  ok_split f274 with sp rg kp ww rc r14
  have K1 := k274 hpre hA hwf rc f274b rg (lim := []) ww (by simp) (by simp) hm1
  obtain ⟨cap, ptr, -, hS⟩ := hA.vec
  have hR := (hS.own (reg st.data .rax, 40)
    (List.mem_append_right _ (List.mem_append_right _ (List.mem_singleton_self _)))).2.2.2.2.2.2
  have hsp1 : rspOf st1.data = G m := (hm1.regs .rsp _ sp).trans ((eval_ptr rfl 16).trans (by bv_omega))
  have hB1 := FvPG.bodyX hA.bd st1.pc hsp1 hm1.df K1.so (fun q hq => by
    rcases hq with hq | ⟨p, hp, -⟩
    · obtain ⟨i, hi, rfl⟩ := ByteVecKit.of_inRange hq
      exact FvPG.none_wr hpre (hR i hi)
    · cases hp) K1.kp
  have kr : ∀ r ∈ [Reg64.rbp, .r15], reg st1.data r = reg st.data r := fun r hr => FvPG.keepR_reg hm1 kp hr
  have hle := hA.hl.hints.vec.le
  rw [hA.hl.hints.len] at hle
  have hcap := hA.hl.hints.vec.capOk
  have hne : hs.length ≠ capAt st.data.dmem (fa m 6384) := fun e => by
    rw [cF_eval, show (E274 m st.data ret).regs .rbp = reg st.data .rbp from rfl, hA.rbp,
      show (E274 m st.data ret).load 0 6400 8 = word st.data.dmem (fa m 6384) from
        ldW hpre hk _ ret (o := 6384) (by decide)] at hc
    have : BitVec.ofNat 64 hs.length = word st.data.dmem (fa m 6384) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat]
      unfold capAt at e hcap
      omega
    rw [this, beq_self_eq_true] at hc
    exact absurd hc (by decide)
  obtain ⟨cap1, ptr1, hS1, htg, hrb⟩ := K1.vec
  have e14 : reg st1.data .r14 = reg st.data .rax := hm1.regs .r14 _ r14
  refine ⟨hpc1, hB1, K1.hl, ?_, hA.step, K1.rd, (K1.wk 56 4 (by decide)).trans hA.s56,
    (K1.wk 80 4 (by decide)).trans hA.s80, hA.pc32, hA.t16, hA.nw, ⟨cap1, ptr1, by rw [e14]; exact hS1,
    by rw [e14]; exact htg, by rw [e14]; exact hrb⟩, (kr .rbp (.head _)).trans hA.rbp,
    (kr .r15 (.tail _ (.head _))).trans hA.r15, by rw [e14]; exact K1.dec⟩
  unfold capAt
  rw [K1.wk8 6384 (by decide)]
  unfold capAt at hne hle
  omega

/-- **At the groups' `grow_one` call** (`w274`'s call leaf). -/
structure C296 (m : MachineData) (j : Nat) (hd : List Nat) (ops : List (List Nat)) (l : Nat)
    (hs : List (Nat × List HintV)) (rest : List UInt8) (h : HintV) (rest2 : List UInt8) (d d1 : MachineData) :
    Prop where
  K : K274 m j hd ops l hs rest h rest2 [(0, 8, 16)] d d1
  sp : rspOf d1 = G m - 8#64
  di : reg d1 .rdi = fa m 6384
  df : d1.df = d.df
  full : hs.length = capAt d1.dmem (fa m 6384)
  r14 : reg d1 .r14 = reg d .rax
  rbp : reg d1 .rbp = BitVec.ofNat 64 hs.length
  r15 : reg d1 .r15 = BitVec.ofNat 64 (32 * hs.length)

theorem c296_of (hpre : Pre K Kn M m) {j : Nat} {hd : List Nat} {ops : List (List Nat)} {l : Nat}
    {hs : List (Nat × List HintV)} {rest : List UInt8} {pc : Nat} {h : HintV} {rest2 : List UInt8}
    {d0 : MachineData} {st : MachineState} (hA : A274 k K m j hd ops l hs rest pc h rest2 d0 st) {ret : BitVec 64}
    (hwf : (E274 m st.data ret).WF) {d1 : MachineData} (hm1 : Match (E274 m st.data ret) w274.S2 d1)
    (hc : cF.eval (E274 m st.data ret) = false) : C296 m j hd ops l hs rest h rest2 st.data d1 := by
  have hk := hA.bd.kept
  ok_split f274c with sp rg di kp ww rc r14
  have K1 := k274 hpre hA hwf rc f274cb rg (lim := [(0, 8, 16)]) ww (by simp) (by simp) hm1
  have kr : ∀ r ∈ [Reg64.rbp, .r15], reg d1 r = reg st.data r := fun r hr => FvPG.keepR_reg hm1 kp hr
  have hcap := hA.hl.hints.vec.capOk
  have hle := hA.hl.hints.vec.le
  rw [hA.hl.hints.len] at hle
  have hfull : hs.length = capAt st.data.dmem (fa m 6384) := by
    rw [cF_eval, show (E274 m st.data ret).regs .rbp = reg st.data .rbp from rfl, hA.rbp,
      show (E274 m st.data ret).load 0 6400 8 = word st.data.dmem (fa m 6384) from
        ldW hpre hk _ ret (o := 6384) (by decide), Bool.not_eq_false', beq_iff_eq] at hc
    have := congrArg BitVec.toNat hc
    rw [BitVec.toNat_ofNat] at this
    unfold capAt at hcap hle ⊢
    omega
  refine ⟨K1, (hm1.regs .rsp _ sp).trans ((eval_ptr rfl 8).trans (by bv_omega)),
    (hm1.regs .rdi _ di).trans ((eval_ptr rfl 6400).trans (FvPOut.fa_ptr m 6384)), hm1.df, ?_,
    hm1.regs .r14 _ r14, (kr .rbp (.head _)).trans hA.rbp, (kr .r15 (.tail _ (.head _))).trans hA.r15⟩
  unfold capAt
  rw [K1.wk8 6384 (by decide)]
  exact hfull

end

end

end X86.Pilot.FvPH
