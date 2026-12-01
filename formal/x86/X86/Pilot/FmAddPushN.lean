module

public import X86.Pilot.FmAddPushZ

/-!
# `leaf::Formula::add`: the push into a nonempty vector, and `PushOk`

From 105 with terms, `wP` tests the merge: four ways to the capacity test (the flag clear: not a `Prod`; the last
term's kind, `i` or `j` different), each appending (`pushT_app`), and the merge (`pushT_merge`, `mergeOk`).
`pushStep`: `PushOk`, by the vector's length (`pushZ`, `pushN`).
-/

namespace X86.Pilot.FmAdd

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.CoordModel X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Cfg
open X86.Pilot.LeafBalanceModel (Tm pushT)
open X86.Code.F.Add_cbd8d89a (code)

@[expose] public section

variable [XHostV] [AllocModel]

omit [XHostV] [AllocModel] in
theorem tm_inj {k i j k' i' j' : BitVec 64} {a b : Nat} (h : tmOf k i j = .prod a b) (h' : tmOf k' i' j' = .prod a b) :
    k = 1 ∧ k' = 1 ∧ i = i' ∧ j = j' := by
  have hk := tmOf_prod h
  have hk' := tmOf_prod h'
  subst hk hk'
  rw [tmOf_one] at h h'
  rw [← h'] at h
  injection h with h1 h2
  exact ⟨rfl, rfl, BitVec.eq_of_toNat_eq h1, BitVec.eq_of_toNat_eq h2⟩

/-- **A push into a nonempty vector**. -/
theorem pushN {k : Nat} (hp : Placed code k) (hc : Calls) {m : MachineData} (hpre : Pre m) {t : Tm} {u : V}
    {st : MachineState} (hA : At105 k m t u st) (hn : lenAt st.data.dmem (vOf m) ≠ 0) :
    Eventually stepX (RetR m (pushT t u (ts0 m), kv0 m)) st := by
  have hM := hA.mid
  obtain ⟨g1, g2, g3, g4⟩ := geo hpre
  have hle := hM.vec.le
  have hfit := hM.fit
  have hcz : capAt st.data.dmem (vOf m) ≠ 0 := by omega
  obtain ⟨o1, o2, o3, o4, o5, o6⟩ := hM.vec.own hcz
  have hbm := frame_mapped hpre hM
  have hvm := hdr_mapped hpre hM
  have hsm : Mapped st.data.dmem (eA (ptrAt st.data.dmem (vOf m)) (lenAt st.data.dmem (vOf m) - 1)) 40 :=
    o3.shift (by omega)
  have hbn := bNw hpre
  have hvN := hpre.vN
  have hvW := hpre.vW
  have hbW := hM.bW hcz
  have o4' := o4
  have o6' := o6
  unfold NoWrap at hbn hvN o4'
  unfold Apart at hvW hbW o6'
  have hsl : (eA (ptrAt st.data.dmem (vOf m)) (lenAt st.data.dmem (vOf m) - 1)).toNat =
      (ptrAt st.data.dmem (vOf m)).toNat + 40 * (lenAt st.data.dmem (vOf m) - 1) := by
    unfold eA; exact toNat_add_ofNat _ _ (by omega)
  let E := Env.ofMachine st.data [(B m, 224), (vOf m, 24),
    (eA (ptrAt st.data.dmem (vOf m)) (lenAt st.data.dmem (vOf m) - 1), 40)] (fun _ => 0) 0
  have hwf : E.WF := by env_auto
  have hLw : E.load 1 16 8 = BitVec.ofNat 64 (lenAt st.data.dmem (vOf m)) := by
    rw [load_eq (r := 1) rfl hvm (by decide)]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show lenAt st.data.dmem (vOf m) < 2 ^ 64 from (word _ _).isLt)]
    rfl
  have hPw : E.load 1 8 8 = ptrAt st.data.dmem (vOf m) := load_eq (r := 1) rfl hvm (by decide)
  have hlast : lastS.eval E = eA (ptrAt st.data.dmem (vOf m)) (lenAt st.data.dmem (vOf m) - 1) := by
    rw [lastS_eval, hPw, hLw, len5_eq, last_eq _ (by omega) (by omega)]
  have hslot : slotS.eval E = eA (ptrAt st.data.dmem (vOf m)) (lenAt st.data.dmem (vOf m) - 1) +
      BitVec.ofNat 64 40 := by
    rw [slotS_eval, hPw, hLw, len5_eq, slot2_eq _ (by omega) (by omega)]
  have hm : Match E SP st.data := by
    have h0 : Match E (init [224, 24, 40] [(.rsp, .ptr 0 16)]) st.data :=
      match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨hA.rsp.trans (eval_ptr rfl 16).symm, trivial⟩ trivial trivial trivial
    refine (((h0.withAlias ?_).withAlias ?_).withAlias ?_).withAlias ?_
    · rw [Env.base_eq (b := B m) (n := 224) rfl, ofInt_natLit]
      exact hA.r15
    · rw [Env.base_eq (b := vOf m) (n := 24) rfl, ofInt_natLit, add_ofNat_zero]
      exact hA.rbx
    · rw [Env.base_eq (b := eA (ptrAt st.data.dmem (vOf m)) (lenAt st.data.dmem (vOf m) - 1)) (n := 40) rfl,
        ofInt_natLit, add_ofNat_zero]
      exact hlast
    · rw [Env.base_eq (b := eA (ptrAt st.data.dmem (vOf m)) (lenAt st.data.dmem (vOf m) - 1)) (n := 40) rfl,
        ofInt_natLit]
      exact hslot
  have hL : ∀ o, o + 8 ≤ 224 → E.load 0 o 8 = word st.data.dmem (B m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq (r := 0) rfl hbm ho
  have hL2 : ∀ o, o + 8 ≤ 40 → E.load 2 o 8 =
      word st.data.dmem (eA (ptrAt st.data.dmem (vOf m)) (lenAt st.data.dmem (vOf m) - 1) + BitVec.ofNat 64 o) :=
    fun o ho => load_eq (r := 2) rfl hsm ho
  have hkl := hM.kinds (lenAt st.data.dmem (vOf m) - 1) (by omega)
  have hk4 : (Sym.load 2 0 4).eval E = BitVec.ofNat 64
      (word st.data.dmem (eA (ptrAt st.data.dmem (vOf m)) (lenAt st.data.dmem (vOf m) - 1))).toNat := by
    show E.load 2 0 4 = _
    rw [load_eqN (r := 2) rfl hsm (by decide), add_ofNat_zero]
    refine wordN4s (hsm.mono (by decide)) hkl ?_
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (word _ _).isLt]
  have hfw : word st.data.dmem (B m + BitVec.ofNat 64 24) = BitVec.ofNat 64
      (if word st.data.dmem (B m + BitVec.ofNat 64 32) = 1 then 1 else 0) := by
    rw [hA.flag]; split <;> rfl
  have hfv : (if word st.data.dmem (B m + BitVec.ofNat 64 32) = 1 then 1 else 0) < 2 := by split <;> decide
  have hf1 : (Sym.load 0 24 1).eval E = BitVec.ofNat 64
      (if word st.data.dmem (B m + BitVec.ofNat 64 32) = 1 then 1 else 0) := by
    show E.load 0 24 1 = _
    rw [load_eqN (r := 0) rfl hbm (by decide)]
    exact wordN1s (hbm.shift (by decide)) (by omega) hfw
  have hL0 : E.load 1 16 8 ≠ 0 := by
    rw [hLw]; intro h
    have := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
    exact hn this
  have hrne : rcxS.eval E ≠ 0 := by
    rw [rcx_eval E hL0, hlast]
    intro h
    have h' := congrArg BitVec.toNat h
    rw [hsl] at h'
    have : (ptrAt st.data.dmem (vOf m)).toNat ≠ 0 := fun h0 => o1 (BitVec.eq_of_toNat_eq h0)
    have z : (0 : BitVec 64).toNat = 0 := rfl
    omega
  have hcc := rcx_ne E hrne
  have hts : ts0 m = ents st.data.dmem (ptrAt st.data.dmem (vOf m)) (lenAt st.data.dmem (vOf m) - 1) ++
      [entAt st.data.dmem (eA (ptrAt st.data.dmem (vOf m)) (lenAt st.data.dmem (vOf m) - 1))] := by
    have := ents_succ st.data.dmem (ptrAt st.data.dmem (vOf m)) (lenAt st.data.dmem (vOf m) - 1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ lenAt st.data.dmem (vOf m))] at this
    rw [← this]
    exact hM.ents.symm
  have mk : ∀ (S : SState) (st1 : MachineState), Match E S st1.data → pOk S (.load 1 16 8) len5S = true →
      st1.pc = Host.addrOf (k + 129) → pushT t u (ts0 m) = ts0 m ++ [(t, u)] → AtP k m t u 129 st1 := by
    intro S st1 hm1 hS hpc1 happ
    obtain ⟨pbp, p13, p12, p15, pax, pbx, p14, psp, pmem⟩ := pOk_spec hS
    have hd : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf pmem
    refine ⟨hpc1, (reg_of hm1 psp).trans (eval_ptr rfl 16), ?_, ?_, ?_, ?_, ?_, ?_,
      by rw [hd]; exact hA.words, hm1.df.trans hA.df, by rw [hd]; exact hA.kind, ?_, happ, by rw [hd]; exact hM⟩
    · rw [show reg st1.data .rbx = _ from reg_of hm1 pbx]; exact hA.rbx
    · rw [show reg st1.data .rbp = _ from reg_of hm1 pbp, hd]; exact hLw
    · rw [show reg st1.data .r13 = _ from reg_of hm1 p13, hd, len5S_eval, hLw, len5_eq]
    · rw [show reg st1.data .r12 = _ from reg_of hm1 p12]
      show E.load 0 64 8 = _
      rw [hL 64 (by decide)]; exact hA.lo
    · rw [show reg st1.data .r15 = _ from reg_of hm1 p15]
      show E.load 0 72 8 = _
      rw [hL 72 (by decide)]; exact hA.hi
    · rw [show reg st1.data .rax = _ from reg_of hm1 pax, hd]; exact hPw
    · rw [show reg st1.data .r14 = _ from reg_of hm1 p14, hd]; exact hA.tm
  have hP := wP_ok
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq] at hP
  obtain ⟨⟨⟨q0, -⟩, ⟨q1, -⟩, ⟨q2, -⟩, ⟨q3, -⟩⟩, hrcx⟩ := hP
  have htm := hA.tm
  walk_leaves hp wP hwf hA.pc hm [] as st1 hm1 hc1 hpc1
  · refine capOk hp hc hpre (mk _ st1 hm1 q0 hpc1 ?_)
    have h0 := hc1.1
    simp only at h0
    have h := (flagT E _ _ hcc hfv hf1).symm.trans h0
    rw [hts]
    refine pushT_app fun a b _ ht => ?_
    have := tmOf_prod (htm.trans ht)
    simp only [this, ↓reduceIte, decide_eq_true_eq] at h
    exact absurd h (by decide)
  · refine capOk hp hc hpre (mk _ st1 hm1 q1 hpc1 ?_)
    have h := hc1.1
    simp only at h
    rw [kindT E _ hkl hk4] at h
    rw [hts]
    refine pushT_app fun a b hx _ => ?_
    have := tmOf_prod hx
    rw [this] at h
    exact absurd h (by decide)
  · refine capOk hp hc hpre (mk _ st1 hm1 q2 hpc1 ?_)
    have h := hc1.1
    simp only at h
    rw [neT] at h
    simp only [Sym.eval, hL2 8 (by decide), Bool.not_eq_true', decide_eq_false_iff_not] at h
    rw [hts]
    refine pushT_app fun a b hx ht => ?_
    obtain ⟨-, -, hi, -⟩ := tm_inj hx (htm.trans ht)
    exact h hi
  · refine capOk hp hc hpre (mk _ st1 hm1 q3 hpc1 ?_)
    have h := hc1.1
    simp only at h
    rw [neT] at h
    simp only [Sym.eval, hL2 16 (by decide), hL 40 (by decide), Bool.not_eq_true', decide_eq_false_iff_not] at h
    rw [hts]
    refine pushT_app fun a b hx ht => ?_
    obtain ⟨-, -, -, hj⟩ := tm_inj hx (htm.trans ht)
    exact h hj
  · have c1 := hc1.1
    have c2 := hc1.2.1
    have c3 := hc1.2.2.1
    have c4 := hc1.2.2.2.1
    simp only at c1 c2 c3 c4
    rw [neT] at c1 c2
    simp only [Sym.eval, hL2 16 (by decide), hL 40 (by decide), Bool.not_eq_false', decide_eq_true_eq] at c1
    simp only [Sym.eval, hL2 8 (by decide), Bool.not_eq_false', decide_eq_true_eq] at c2
    rw [kindT E _ hkl hk4] at c3
    simp only [Bool.not_eq_false', decide_eq_true_eq] at c3
    have c4' := (flagT E _ _ hcc hfv hf1).symm.trans c4
    have hk1 : word st.data.dmem (B m + BitVec.ofNat 64 32) = 1 := by
      refine Classical.byContradiction fun hk => ?_
      simp only [hk, ↓reduceIte, decide_true] at c4'
      exact absurd c4' (by decide)
    have hkw : word st.data.dmem (eA (ptrAt st.data.dmem (vOf m)) (lenAt st.data.dmem (vOf m) - 1)) = 1 := by
      apply BitVec.eq_of_toNat_eq; rw [c3]; rfl
    obtain ⟨-, -, p12, p15, -, -, -, psp, pmem⟩ := pOk_spec q3
    have hd : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf pmem
    have hr14 : E.regs .r14 = reg st.data .r14 := rfl
    rw [hr14] at c2
    have hpu : pushT t u (ts0 m) = ents st.data.dmem (ptrAt st.data.dmem (vOf m)) (lenAt st.data.dmem (vOf m) - 1) ++
        [((entAt st.data.dmem (eA (ptrAt st.data.dmem (vOf m)) (lenAt st.data.dmem (vOf m) - 1))).1,
          (entAt st.data.dmem (eA (ptrAt st.data.dmem (vOf m)) (lenAt st.data.dmem (vOf m) - 1))).2 ^^^ u)] := by
      have ht : t = .prod (reg st.data .r14).toNat (word st.data.dmem (B m + BitVec.ofNat 64 40)).toNat := by
        rw [← htm, hk1]; rfl
      have hx : (entAt st.data.dmem (eA (ptrAt st.data.dmem (vOf m)) (lenAt st.data.dmem (vOf m) - 1))).1 =
          .prod (reg st.data .r14).toNat (word st.data.dmem (B m + BitVec.ofNat 64 40)).toNat := by
        show tmOf _ (word st.data.dmem (eA (ptrAt st.data.dmem (vOf m)) (lenAt st.data.dmem (vOf m) - 1) +
          BitVec.ofNat 64 8)) (word st.data.dmem (eA (ptrAt st.data.dmem (vOf m)) (lenAt st.data.dmem (vOf m) - 1) +
          BitVec.ofNat 64 16)) = _
        rw [hkw, tmOf_one, c2, c1]
      rw [hts, ht]
      exact pushT_merge hx
    refine mergeOk hp hpre hpc1 ((reg_of hm1 psp).trans (eval_ptr rfl 16)) (by rw [hd]; exact hn) ?_ ?_ ?_
      (by rw [hd]; exact hA.words) (hm1.df.trans hA.df) (by rw [hd]; exact hM) (by rw [hd]; exact hpu)
    · rw [show reg st1.data .rcx = _ from reg_of hm1 hrcx, hd, rcx_eval E hL0, hlast]
    · rw [show reg st1.data .r12 = _ from reg_of hm1 p12]
      show E.load 0 64 8 = _
      rw [hL 64 (by decide)]; exact hA.lo
    · rw [show reg st1.data .r15 = _ from reg_of hm1 p15]
      show E.load 0 72 8 = _
      rw [hL 72 (by decide)]; exact hA.hi

/-- **`PushOk`**: the push from 105, by the vector's length. -/
theorem pushStep {k : Nat} : PushOk k := by
  intro hp hc m hpre t u st hA
  by_cases hz : lenAt st.data.dmem (vOf m) = 0
  · exact pushZ hp hc hpre hA hz
  · exact pushN hp hc hpre hA hz

end

end X86.Pilot.FmAdd
