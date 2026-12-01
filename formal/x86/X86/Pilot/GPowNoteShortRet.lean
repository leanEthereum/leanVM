module

public import X86.Pilot.GPowNoteShort
public meta import X86.Code.F.Note_4e443e88
public meta import X86.Sym

/-!
# `GPow::note`: the short path's return

`short`: from the tail block with `k < len`, the pushes only written, `wT` to the jump, `tail`, then the postcondition
(the powers and the coarse map as they were, `len` kept).
-/

namespace X86.Pilot.GPowN

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.ExtKit X86.Pilot.RustAllocKit X86.Pilot.GPowX X86.Cfg
  X86.Code.F.Note_4e443e88 X86.Pilot.GPowNoteWalks

@[expose] public section

section
variable [AllocModel]

/-- The return's postcondition. -/
def Ret (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post m st.data

variable [XHostV]

/-- **The short path**: `k < len`, the index map's step at the old powers. -/
theorem short {k : Nat} (hp : Placed code k) (hgoi : Spec (Labels.label goiL) GetOrInsert.Pre GetOrInsert.PostNz)
    {m : MachineData} (hpre : Pre m) {st1 : MachineState} (hm1 : Match (EA k m) wA.S0 st1.data)
    (hpc1 : st1.pc = Host.addrOf (k + 13)) (hlt : upOf m < lenW m.dmem (selfOf m)) :
    Eventually (stepX) (Ret m) st1 := by
  have hwf := EA_wf (k := k) hpre
  have g := hpre.geo
  have gb := g.b
  have gw := g.w
  have glo := g.lo
  have gtop := g.top
  have gp := hpre.gp
  have hup := hpre.up
  ok_split wA_ok with a1 a2 a3 a4 a5 a6 a7 a8 a9 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10
  have wN' : NoWrap (WN m) (stack + 312) := hpre.wNw.mono (Nat.add_le_add_left (by decide) stack)
  have wG' : Apart (WN m) (stack + 312) base size :=
    hpre.wG.mono (Nat.add_le_add_left (by decide) stack) (Nat.le_refl _)
  have hf1 : SameOutside m.dmem st1.data.dmem (InRange (WN m) (stack + 312)) :=
    (frR hm1 hwf a8 (r := 0) rfl rfl).mono fun q ⟨pr, hpr, h1, h2⟩ => by
      simp only [List.mem_singleton] at hpr
      subst hpr
      dsimp only at h1 h2
      rw [inRange_iff wN']
      omega_only [h1, h2, gb, gw, glo]
  have hk1 : Kept m.dmem st1.data.dmem := hm1.kept hwf
  have aw312 : Away m.dmem (selfOf m) (WN m) (stack + 312) :=
    awaySub hpre.aw (Nat.le_refl _) (Nat.add_le_add_left (Nat.add_le_add_left (by decide) stack) _)
  obtain ⟨gp1, e8, ec, e16, hpw1, hiIs1, hiP1, hcIs1, hcP1⟩ := GPowOk.frame gp aw312 wN' wG' hf1 hk1
  have hiN1 : mN st1.data.dmem (selfOf m + BitVec.ofNat 64 24) = mN m.dmem (selfOf m + BitVec.ofNat 64 24) :=
    hiIs1.1
  have hcN1 : mN st1.data.dmem (selfOf m + BitVec.ofNat 64 56) = mN m.dmem (selfOf m + BitVec.ofNat 64 56) :=
    hcIs1.1
  have aw1 := awayCongr hpre.aw e8 ec hiP1 hiN1 hcP1 hcN1
  have wM1 : Mapped st1.data.dmem (WN m) (stack + 320) := hpre.wMap.of_kept hk1
  have hlt1 : upOf m < lenW st1.data.dmem (selfOf m) := by rw [e16]; exact hlt
  have hwf2 := ET_wf hpre gp1 aw1 wM1 hlt1
  have hsp1 : rspOf st1.data = B m + BitVec.ofNat 64 8 :=
    (hm1.regs .rsp _ a3).trans (eval_ptr (env := EA k m) (sz := 40) rfl 8)
  have hr14 : st1.data.regs.get64 .r14 = selfOf m := hm1.regs .r14 _ a4
  have hbx : st1.data.regs.get64 .rbx = BitVec.ofNat 64 (upOf m) := (hm1.regs .rbx _ a2).trans (hsi_of m)
  have hm2 := ET_match gp1 hsp1 hr14 hbx
  ok_split wT_ok with c1 c2 c3 c4 c5 c6 c7 c8 c9 c10
  walk_open hp wT hwf2 hpc1 hm2 [] [] as st2 hm2' hc2 hpc2
  have hd2 : st2.data.dmem = st1.data.dmem := Match.dmem_eq hm2' hwf2 c9
  obtain ⟨fM1, -⟩ := win_part hpre wM1 (x := B m) (n := 40) (by omega_only [gb, gw, glo])
    (by omega_only [gb, gw, glo, gtop])
  have hw : ∀ o, o + 8 ≤ 40 → word st1.data.dmem (B m + BitVec.ofNat 64 o) =
      (loadSym wA.S0.mem 0 o 8).eval (EA k m) := fun o ho => hm1.word hwf (r := 0) (sz := 40) (by rw [a9]; rfl) rfl ho
  have hrbx : reg st2.data .rbx = reg m .rbx := by
    rw [show reg st2.data .rbx = _ from hm2'.regs .rbx _ c3]
    show (ET m st1.data).load 0 16 8 = _
    rw [load_eq (r := 0) rfl fM1 (by decide), hw 16 (by decide), a6]
    rfl
  have hr14' : reg st2.data .r14 = reg m .r14 := by
    rw [show reg st2.data .r14 = _ from hm2'.regs .r14 _ c8]
    show (ET m st1.data).load 0 24 8 = _
    rw [load_eq (r := 0) rfl fM1 (by decide), hw 24 (by decide), a7]
    rfl
  have hcap := gp1.lenle
  have m2 : Mapped st1.data.dmem (ptrW st1.data.dmem (selfOf m) + BitVec.ofNat 64 (8 * upOf m)) 8 :=
    gp1.pMap.shift (by omega)
  have hsi2 : reg st2.data .rsi = pw st1.data.dmem (selfOf m) (upOf m) := by
    rw [show reg st2.data .rsi = _ from hm2'.regs .rsi _ c5]
    show (ET m st1.data).load 2 0 8 = _
    rw [load_eq (r := 2) rfl m2 (by decide), BitVec.add_zero]
    rfl
  have hdi2 : reg st2.data .rdi = selfOf m + BitVec.ofNat 64 24 := by
    rw [show reg st2.data .rdi = _ from hm2'.regs .rdi _ c6]
    show BinOp.apply .add .W64 (BitVec.ofNat 64 24) (st1.data.regs.get64 .r14) = _
    rw [hr14]
    exact BitVec.add_comm _ _
  have hdx2 : UnOp.apply .trunc .W32 (reg st2.data .rdx) = BitVec.ofNat 64 (upOf m) := by
    rw [show reg st2.data .rdx = _ from hm2'.regs .rdx _ c4]
    show UnOp.apply .trunc .W32 (UnOp.apply .trunc .W32 (st1.data.regs.get64 .rbx)) = _
    rw [GetOrInsert.trunc_trunc, hbx, trunc_ofNat (by omega)]
  have hcs2 : ∀ r, calleeSaved r = true → reg st2.data r = reg m r := by
    intro r hr
    have hmem : r ∈ ([.rbx, .rbp, .r12, .r13, .r14, .r15] : List Reg64) := by
      cases r <;> simp [X86.calleeSaved] at hr ⊢
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hrbx
    · exact (reg_all hm2' c1 (q := .rbp) (by simp)).trans (reg_all hm1 a1 (q := .rbp) (by simp))
    · exact (reg_all hm2' c1 (q := .r12) (by simp)).trans (reg_all hm1 a1 (q := .r12) (by simp))
    · exact (reg_all hm2' c1 (q := .r13) (by simp)).trans (reg_all hm1 a1 (q := .r13) (by simp))
    · exact hr14'
    · exact (reg_all hm2' c1 (q := .r15) (by simp)).trans (reg_all hm1 a1 (q := .r15) (by simp))
  have hdf2 : st2.data.df = false := hm2'.df.trans (hm1.df.trans hpre.df)
  have hret : word st1.data.dmem (rspOf m) = word m.dmem (rspOf m) := hf1.word fun i hi hx => by
    rw [inRange_iff wN', toNat_add_ofNat _ _ (by omega)] at hx
    omega_only [hx, gw, glo, hi]
  have hsp2 : rspOf st2.data = rspOf m := (hm2'.regs .rsp _ c7).trans
    ((eval_ptr (env := ET m st1.data) (sz := 40) rfl 32).trans (by unfold B; exact below_add _ _))
  refine X86.Eventually.mono (tail hgoi hpre gp1 aw1 wM1 (by rw [hiIs1.2.1]; exact hpre.il) hpc2 hd2 hsp2 hdi2 hsi2
    hdx2 hcs2 hdf2 hret) fun st3 ⟨h1, h2, hT⟩ => ⟨h1, h2, ?_⟩
  obtain ⟨gp', hIs, hgl, hnew, e8', ec', e16', hpw', hcIs', hcP', hcs', hdf'⟩ := hT
  have hgl1 : GlN m.dmem (selfOf m) (WN m) (stack + 312) st1.data.dmem := GlN.of_frame hf1 hk1 wN' wG'
  have hF : ∀ q, FrN st1.data.dmem (selfOf m) q → FrN m.dmem (selfOf m) q ∨ m.dmem.get? q = none :=
    fun q h => .inl (frN_congr e8 ec hiP1 hiN1 hcP1 hcN1 h)
  have hcap0 := gp.lenle
  have hmax : max (lenW m.dmem (selfOf m)) (upOf m + 1) = lenW m.dmem (selfOf m) := Nat.max_eq_left (by omega)
  have hcN' : mN st3.data.dmem (selfOf m + BitVec.ofNat 64 56) = mN st1.data.dmem (selfOf m + BitVec.ofNat 64 56) :=
    hcIs'.1
  refine ⟨gp', by rw [hmax, e16', e16], fun j hj => ?_, ?_, ?_, ?_, ?_, NewInN.trans hnew hgl1 hF,
    hgl1.trans hgl hF fun _ h => h, hcs', hdf'⟩
  · rw [hmax] at hj
    rw [hpw' j (by rw [ec]; omega), hpw1 j (by omega), powM_lt hj]
  · rw [show upOf m + 1 - lenW m.dmem (selfOf m) = 0 by omega]
    exact MapIs.of_st hcIs' hcIs1
  · have hst := MapIs.step hiIs1 (fun hn => gp.idx.pow hn)
      (by have := gp.idx.big; show mN m.dmem _ < 2 ^ 64; omega) hIs
    rwa [hpw1 _ (by omega), ← powM_lt (p := pw m.dmem (selfOf m)) hlt] at hst
  · rw [e8', ec', e8, ec]
    intro i hi
    exact .inl (.inl (.inl (inRange_add gp.pNw hi)))
  · rw [hcP', hcN', hcP1, hcN1]
    intro i hi
    have hn : mN m.dmem (selfOf m + BitVec.ofNat 64 56) ≠ 0 := by
      intro h0
      rw [h0] at hi
      omega
    exact .inl (.inl (.inr (inRange_add (gp.crs.tbl hn).2.1 hi)))

end

end

end X86.Pilot.GPowN
