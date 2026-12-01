module

public import X86.Pilot.XmulXAtF128
public import X86.Cfg.SpecWLeaf

/-!
# `[u128; 2]::try_map` (`reduce`) and `xmul::x_at::<F128>`, every step's writes confined

`try_map` writes its output and its red zone; `x_at` writes only the tail's frame below its return address
(`allWithin` on each walk), `try_map`'s window inside it.
-/

namespace X86.Pilot.ReduceMap

open X86.Sym X86.Code.F.Try_map_d5110cf3

@[expose] public section

theorem rW_w : allWithin (run code jumps [] 0 S0) [(0, 0, 16), (2, 0, 16)] = true := by decide +kernel

section
variable [XHostV]

/-- What every step may write: the output, the red zone. -/
abbrev Wt (m : MachineData) : BitVec 64 → Prop := fun p => InRange (outOf m) 16 p ∨ InRange (zOf m) 16 p

/-- **The contract**, every step writing only the output and the red zone. -/
theorem specW {k : Nat} (hp : Placed code k) : SpecW (Host.addrOf k) Pre Wt Post := by
  intro m hpre
  have z0 := hpre.zNw
  have o0 := hpre.oNw
  have hsp := hpre.sp
  unfold NoWrap at z0 o0
  have hZ : zOf m + BitVec.ofNat 64 16 = rspOf m := BitVec.sub_add_cancel _ _
  let E := Env.ofMachine m [(outOf m, 16), (inOf m, 32), (zOf m, 24)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨hpre.oMap, hpre.oNw⟩, ⟨hpre.iMap, hpre.iNw⟩, ⟨hpre.zMap, hpre.zNw⟩, trivial⟩
    (by simp [E, hpre.oi, hpre.oz, hpre.iz])
  have hm : Match E S0 m :=
    match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm,
      ((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm, hZ.symm.trans (eval_ptr rfl 16).symm, trivial⟩
      trivial trivial trivial
  have hok := rW_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨hsp0, hcs⟩, hw0⟩, hw1⟩, hww⟩, hreg⟩ := hok
  have hcov : ∀ p ∈ [(0, 0, 16), (2, 0, 16)], ∀ b sz, E.regions[p.1]? = some (b, sz) → ∀ a : BitVec 64,
      b.toNat + p.2.1 ≤ a.toNat → a.toNat < b.toNat + p.2.2 → Wt m a := fun p hp b sz hbq a h1 h2 => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · simp only [E, Env.ofMachine_regions, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hbq
      obtain ⟨rfl, rfl⟩ := hbq
      dsimp only at h1 h2
      exact .inl ((inRange_iff (by omega)).mpr ⟨by omega, by omega⟩)
    · simp only [E, Env.ofMachine_regions, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
        Prod.mk.injEq] at hbq
      obtain ⟨rfl, rfl⟩ := hbq
      dsimp only at h1 h2
      exact .inr ((inRange_iff (by omega)).mpr ⟨by omega, by omega⟩)
  refine walk_thenW hp rW hwf (by walk_ret) (allWithin_cov rW rW_w hcov) rfl hm
    ⟨fun st' ⟨hm', _, hpc'⟩ => .done _ ?_,
    fun st' ⟨_, hc, _⟩ => ?_, trivial⟩
  · have hpc0 : st'.pc = Int64.ofBitVec ((Sym.load 2 16 8).eval E) := hpc'
    have hl : (Sym.load 2 16 8).eval E = word m.dmem (rspOf m) := by
      rw [← hZ]
      exact load_eq (r := 2) rfl hpre.zMap (by decide)
    have hf : SameOutside m.dmem st'.data.dmem (fun q => InRange (outOf m) 16 q ∨ InRange (zOf m) 16 q) :=
      (hm'.sameOutside_within hwf hww).mono fun q ⟨p, hp, b, sz, hbq, h1, h2⟩ => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl
        · simp only [E, Env.ofMachine_regions, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hbq
          obtain ⟨rfl, rfl⟩ := hbq
          dsimp only at h1 h2
          exact .inl ((inRange_iff (by omega)).mpr ⟨by omega, by omega⟩)
        · simp only [E, Env.ofMachine_regions, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
            Prod.mk.injEq] at hbq
          obtain ⟨rfl, rfl⟩ := hbq
          dsimp only at h1 h2
          exact .inr ((inRange_iff (by omega)).mpr ⟨by omega, by omega⟩)
    have hL : ∀ o, o + 8 ≤ 32 → (Sym.load 1 o 8).eval E = word m.dmem (inOf m + BitVec.ofNat 64 o) :=
      fun o ho => load_eq (r := 1) rfl hpre.iMap ho
    refine ⟨by rw [hpc0, hl]; rfl, (hm'.regs .rsp _ hsp0).trans ((eval_ptr rfl 24).trans
      (by rw [← hZ, ← add_ofNat_add])), fun j hj => ?_, hf, hm'.calleeSaved hcs, hm'.kept hwf, hm'.df⟩
    rw [hm'.word hwf (r := 0) (by rw [hreg]; rfl) rfl (by omega)]
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
    · rw [hw0, redS_eval, hL 0 (by decide), hL 8 (by decide)]
    · rw [hw1, redS_eval, hL 16 (by decide), hL 24 (by decide)]
  · have h : flagC.eval E = false := hc.1
    rw [flag_set] at h
    exact absurd h (by decide)

end

end

end X86.Pilot.ReduceMap

namespace X86.Pilot.XmulXAtF128

open X86.Sym X86.Code.F.Xmul_x_at_5fe99578 X86.Pilot.ReduceMap
open X86.Pilot.XmulXAt (cL tzS tabS pS mulF64 tz ctz_lt tz_eval idx_eq m1_eq m1_toNat odd_test zero_test ult_test
  Fix fix_of)

@[expose] public section

theorem wA_nil : allWithin (run code jumps [8, 20, 34, 37, 76] 0 SA) [] = true := by decide +kernel
theorem w8_nil : allWithin (run code jumps [34, 37] 8 SE) [] = true := by decide +kernel
theorem w34_nil : allWithin (run code jumps [37] 34 SE) [] = true := by decide +kernel
theorem w20_nil : allWithin (run code jumps [76] 20 SE) [] = true := by decide +kernel
theorem w76_nil : allWithin (run code jumps [] 76 S76) [] = true := by decide +kernel
theorem wT_w : allWithin (run code jumps [] 37 STl) [(0, 0, 120)] = true := by decide +kernel
theorem wR_nil : allWithin (run code jumps [] 65 SR) [] = true := by decide +kernel

section
variable [XHostV]

open X86.Pilot.XmulXAt (T mapped_env)

/-- What every step may write: the tail's frame below the return address. -/
abbrev Wt (m : MachineData) : BitVec 64 → Prop := InRange (B m) 120

/-- **At the read of `h[c]`**, `c` odd: RAX:RCX the sum so far. -/
theorem at76W {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) (st : MachineState)
    (hpc : st.pc = Host.addrOf (k + 76)) (hF : Fix m st.data) (hdx : st.data.regs.get64 .rdx = cOf m)
    (hlt : (cOf m).toNat < lenOf m)
    (hv : xAt2 m.dmem (slOf m) (lenOf m) T (cOf m) = xor2 (st.data.regs.get64 .rax, st.data.regs.get64 .rcx)
      (hAt2 m.dmem (slOf m) (lenOf m) (cOf m).toNat)) :
    Eventually (wstep (Wt m)) (Ret m) st := by
  have hwf := wf2 hpre hF.dmem hlt
  have hm : Match (E2 m st.data (cOf m).toNat) S76 st.data := matchE hpre .rdx hF.rsp hF.rdi (hdx.trans (ofn _))
  obtain ⟨he0, he1⟩ := elem2 hpre hF.dmem hlt (d := st.data)
  have hok := w76_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨hax, hdx0⟩, hsp⟩, hcs⟩, hmem⟩ := hok
  refine walk_thenW hp w76 hwf (by walk_ret)
    (allWithin_cov w76 w76_nil nofun) hpc hm ⟨fun st' ⟨hm', _, hpc'⟩ => .done _ ?_, trivial⟩
  refine retE hpre hwf hm' (r := 1) rfl hF hsp hcs hmem hpc' ?_ ?_
  · rw [hm'.regs .rax _ hax, hv]
    show st.data.regs.get64 .rax ^^^ (Sym.load 0 0 8).eval _ = _
    rw [he0]
    rfl
  · rw [hm'.regs .rdx _ hdx0, hv]
    show st.data.regs.get64 .rcx ^^^ (Sym.load 0 8 8).eval _ = _
    rw [he1]
    rfl

/-- **At the read of `h[c - 1]`, `c` odd.** -/
theorem odd20W {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) (st : MachineState)
    (hpc : st.pc = Host.addrOf (k + 20)) (hF : Fix m st.data) (hcx : st.data.regs.get64 .rcx = cOf m - 1)
    (hdx : st.data.regs.get64 .rdx = cOf m) (hc : cOf m ≠ 0) (ho : (cOf m).toNat % 2 = 1)
    (hlt : (cOf m).toNat - 1 < lenOf m) :
    Eventually (wstep (Wt m)) (Ret m) st := by
  have hwf := wf2 hpre hF.dmem hlt
  have hm : Match (E2 m st.data ((cOf m).toNat - 1)) SE st.data :=
    matchE hpre .rcx hF.rsp hF.rdi (hcx.trans ((ofn _).trans (by rw [m1_toNat hc])))
  obtain ⟨he0, he1⟩ := elem2 hpre hF.dmem hlt (d := st.data)
  have hok := w20_ok
  simp only [Bool.and_eq_true, beq_iff_eq, keeps] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hax0, hdx0⟩, hsp0⟩, hcs0⟩, hm0⟩, ⟨⟨⟨hdi1, hsi1⟩, hcs1⟩, hm1⟩⟩, hsp1⟩, hax1⟩, hcx1⟩, hdx1⟩ := hok
  have hcd : ∀ b : Bool, (SBool.not (SBool.cmp .ult .W64 (.reg .rdx) (.reg .rsi))).eval
      (E2 m st.data ((cOf m).toNat - 1)) = b → (!decide ((cOf m).toNat < lenOf m)) = b := by
    intro b hb
    have h : (!(CmpOp.apply .ult .W64 (st.data.regs.get64 .rdx) (st.data.regs.get64 .rsi))) = b := hb
    rw [ult_test, hdx, hF.rsi] at h
    exact h
  refine walk_thenW hp w20 hwf (by walk_ret)
    (allWithin_cov w20 w20_nil nofun) hpc hm ⟨fun st' ⟨hm', hc', hpc'⟩ => .done _ ?_,
    fun ⟨d1, pc1⟩ ⟨hm', hc', hpc'⟩ => ?_, trivial⟩
  · have hge : ¬(cOf m).toNat < lenOf m := by simpa using hcd _ hc'.1
    refine retE hpre hwf hm' (r := 1) rfl hF hsp0 hcs0 hm0 hpc' ?_ ?_
    · rw [hm'.regs .rax _ hax0, he0, xAt2_odd hc ho, hAt2_out hge]
      exact (xz _).symm
    · rw [hm'.regs .rdx _ hdx0, he1, xAt2_odd hc ho, hAt2_out hge]
      exact (xz _).symm
  · have hlt' : (cOf m).toNat < lenOf m := by simpa using hcd _ hc'.1
    simp only [Stop.Ok] at hpc'
    subst hpc'
    refine at76W hp hpre ⟨d1, _⟩ rfl (fix_of hF hm' hwf hdi1 hsi1 hsp1 rfl hcs1 hm1)
      ((hm'.regs .rdx _ hdx1).trans hdx) hlt' ?_
    rw [xAt2_odd hc ho]
    show _ = xor2 (d1.regs.get64 .rax, d1.regs.get64 .rcx) _
    rw [hm'.regs .rax _ hax1, hm'.regs .rcx _ hcx1, he0, he1]

/-- **The return** after `try_map`. -/
theorem afterRW {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) (st : MachineState) (hA : AtR k m st) :
    Eventually (wstep (Wt m)) (Ret m) st := by
  have f0 := hpre.fNw
  unfold NoWrap at f0
  have hB := b_nat hpre
  let ER := Env.ofMachine st.data [(B m, 128)] (fun _ => 0) 0
  have hmB : Mapped st.data.dmem (B m) 128 := hpre.fMap.of_kept hA.kept
  have hwf : ER.WF := Env.wf_of ⟨⟨hmB, hpre.fNw⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match ER SR st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hA.rsp.trans (eval_ptr rfl 32).symm, hA.rbx.trans (eval_ptr rfl 48).symm, trivial⟩
      trivial trivial trivial
  have hok := wR_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨hax, hdx⟩, hsp⟩, hbx⟩, hk5⟩, hmem⟩ := hok
  have hl : ∀ o, o + 8 ≤ 128 → (Sym.load 0 o 8).eval ER = word st.data.dmem (B m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq (r := 0) rfl hmB ho
  refine walk_thenW hp wR hwf (by walk_ret)
    (allWithin_cov wR wR_nil nofun) hA.pc hm ⟨fun st' ⟨hm', _, hpc'⟩ => .done _ ?_, trivial⟩
  have hd : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf hmem
  have hpc0 : st'.pc = Int64.ofBitVec ((Sym.load 0 120 8).eval ER) := hpc'
  refine ⟨by rw [hpc0, hl 120 (by decide), hA.w120]; rfl, ?_, ?_, ?_, by rw [hd]; exact hA.frame, fun r hr => ?_,
    hd ▸ hA.kept, hm'.df.trans hA.df⟩
  · rw [show rspOf st'.data = _ from hm'.regs .rsp _ hsp]
    refine (eval_ptr (env := ER) (r := 0) (sz := 128) rfl 128).trans ?_
    rw [← b120 m, BitVec.add_assoc, ← BitVec.ofNat_add]
  · rw [hm'.regs .rax _ hax, hl 48 (by decide), hA.w48]
  · rw [hm'.regs .rdx _ hdx, hl 56 (by decide), hA.w56]
  · have hcases : r = .rbx ∨ r ∈ kept5 := by cases r <;> simp_all [calleeSaved, kept5]
    rcases hcases with rfl | hmem'
    · rw [hm'.regs .rbx _ hbx, hl 112 (by decide), hA.w112]
    · exact (hm'.regs r _ (beq_iff_eq.mp (List.all_eq_true.mp hk5 r hmem'))).trans (hA.cs r hmem')

/-- **The tail**: the limbs' products by `A_t` staged, `try_map` called. -/
theorem tail37W {k : Nat} (hp : Placed code k) (htm : SpecW (Labels.label tmL) ReduceMap.Pre ReduceMap.Wt
  ReduceMap.Post)
    {m : MachineData} (hpre : Pre m) (st : MachineState) (hpc : st.pc = Host.addrOf (k + 37)) (hF : Fix m st.data)
    {t : Nat} (ht : t < 64) (hdx : st.data.regs.get64 .rdx = BitVec.ofNat 64 t)
    (hv : xAt2 m.dmem (slOf m) (lenOf m) T (cOf m) =
      (mulF64 (st.data.regs.get64 .rax) (K m t), mulF64 (st.data.regs.get64 .r8) (K m t))) :
    Eventually (wstep (Wt m)) (Ret m) st := by
  have f0 := hpre.fNw
  unfold NoWrap at f0
  have hB := b_nat hpre
  have hal := hpre.al
  let ET := Env.ofMachine st.data [(B m, 128), (T, 1536)] (fun _ => 0) (Host.addrOf (k + 65)).toBitVec
  have hmB : Mapped st.data.dmem (B m) 128 := hF.dmem ▸ hpre.fMap
  have hmT : Mapped st.data.dmem T 1536 := hF.dmem ▸ hpre.tMap
  have hwf : ET.WF := Env.wf_of ⟨⟨hmB, hpre.fNw⟩, ⟨hmT, hpre.tNw⟩, trivial⟩ (by simp [ET, hpre.tF.symm])
  have hm : Match ET STl st.data := by
    have h0 : Match ET (init [128, 1536] [(.rsp, .ptr 0 120)] [(cL, 1)] [(.reg .rdx, 64)]) st.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hF.rsp.trans ((b120 m).symm.trans
        (eval_ptr (env := ET) (r := 0) (sz := 128) rfl 120).symm), trivial⟩
        ⟨rfl, trivial⟩ ⟨show (st.data.regs.get64 .rdx).toNat < 64 by
          rw [hdx, BitVec.toNat_ofNat]; exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) ht, trivial⟩ trivial
    refine h0.withAlign (r := 0) (k := 4) ?_
    rw [Env.base_eq (b := B m) (n := 128) rfl]
    show (B m).toNat % 16 = 0
    omega
  have hok := wT_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hdi, hsi⟩, hsp⟩, hbx⟩, hk5⟩, w80⟩, w88⟩, w96⟩, w104⟩, w112⟩, hww⟩, hrg⟩ := hok
  have htab : (tabS 1 (.reg .rdx)).eval ET = K m t := tab_eq' hpre hF.dmem rfl ht hdx
  refine walk_thenW hp wT hwf ⟨rfl, rfl, trivial⟩
    (allWithin_box (r := 0) (lo := 0) (hi := 120) wT wT_w rfl (by decide) (box_in (hpre.fNw.mono (by
      decide)))) hpc hm ⟨fun ⟨d1, pc1⟩ ⟨hm1, _, hpc1⟩ => ?_, fun _ ⟨_, hc, _⟩ => ?_,
    trivial⟩
  · have hk1 : Kept m.dmem d1.dmem := hF.dmem ▸ hm1.kept hwf
    have hf1 : SameOutside st.data.dmem d1.dmem (InRange (B m + BitVec.ofNat 64 24) (120 - 24)) :=
      hm1.sameOutside_range hwf hww (r := 0) (sz := 128) (lo := 24) (hi := 120) rfl (hpre.fNw.mono (by decide))
        (by decide)
    have hw1 : ∀ o, o + 8 ≤ 128 → word d1.dmem (B m + BitVec.ofNat 64 o) = (loadSym wT.S0.mem 0 o 8).eval ET :=
      fun o ho => hm1.word hwf (r := 0) (sz := 128) (by rw [hrg]; rfl) rfl ho
    have hsp1 : rspOf d1 = B m + BitVec.ofNat 64 24 := (hm1.regs .rsp _ hsp).trans (eval_ptr rfl 24)
    have hdi1 : d1.regs.get64 .rdi = B m + BitVec.ofNat 64 48 := (hm1.regs .rdi _ hdi).trans (eval_ptr rfl 48)
    have hsi1 : d1.regs.get64 .rsi = B m + BitVec.ofNat 64 80 := (hm1.regs .rsi _ hsi).trans (eval_ptr rfl 80)
    have hbx1 : d1.regs.get64 .rbx = B m + BitVec.ofNat 64 48 := (hm1.regs .rbx _ hbx).trans (eval_ptr rfl 48)
    have hfr : ∀ o n, o + n ≤ 128 → 0 < n → Mapped d1.dmem (B m + BitVec.ofNat 64 o) n ∧
        NoWrap (B m + BitVec.ofNat 64 o) n :=
      fun o n h1 h2 => ⟨(hpre.fMap.shift h1).of_kept hk1, hpre.fNw.shift h1 h2⟩
    have hz : ReduceMap.zOf d1 = B m + BitVec.ofNat 64 8 := by
      unfold ReduceMap.zOf
      rw [hsp1]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    have hpreR : ReduceMap.Pre d1 := by
      have ap : ∀ o n o' n', o + n ≤ 128 → o' + n' ≤ 128 → 0 < n → 0 < n' → (o + n ≤ o' ∨ o' + n' ≤ o) →
          Apart (B m + BitVec.ofNat 64 o) n (B m + BitVec.ofNat 64 o') n' := fun o n o' n' h1 h2 h4 h5 h3 => by
        unfold Apart
        rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]
        omega
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · unfold ReduceMap.outOf; rw [hdi1]; exact (hfr 48 16 (by decide) (by decide)).1
      · unfold ReduceMap.outOf; rw [hdi1]; exact (hfr 48 16 (by decide) (by decide)).2
      · unfold ReduceMap.inOf; rw [hsi1]; exact (hfr 80 32 (by decide) (by decide)).1
      · unfold ReduceMap.inOf; rw [hsi1]; exact (hfr 80 32 (by decide) (by decide)).2
      · rw [hsp1, toNat_add_ofNat _ _ (by omega)]; omega
      · rw [hz]; exact (hfr 8 24 (by decide) (by decide)).1
      · rw [hz]; exact (hfr 8 24 (by decide) (by decide)).2
      · unfold ReduceMap.outOf ReduceMap.inOf; rw [hdi1,
        hsi1]; exact ap 48 16 80 32 (by decide) (by decide) (by decide) (by decide) (by decide)
      · unfold ReduceMap.outOf; rw [hdi1,
        hz]; exact ap 48 16 8 24 (by decide) (by decide) (by decide) (by decide) (by decide)
      · unfold ReduceMap.inOf; rw [hsi1,
        hz]; exact ap 80 32 8 24 (by decide) (by decide) (by decide) (by decide) (by decide)
    refine call_leafW hpc1 htm hpreR (fun p h => by
      simp only [ReduceMap.Wt, ReduceMap.outOf, hdi1, hz] at h
      exact h.elim (fun h => h.widen0 (by decide) (hpre.fNw.mono (by decide)))
        fun h => h.widen0 (by decide) (hpre.fNw.mono (by decide))) fun st2 hpc2 hsp2 hQ => ?_
    obtain ⟨hout, hf2, hsv2⟩ := hQ
    unfold ReduceMap.outOf ReduceMap.inOf at hout
    rw [hdi1, hsi1] at hout
    rw [hz] at hf2
    unfold ReduceMap.outOf at hf2
    rw [hdi1] at hf2
    have hv0 : word st2.data.dmem (B m + BitVec.ofNat 64 48) = mulF64 (st.data.regs.get64 .rax) (K m t) := by
      have h := hout 0 (by decide)
      simp only [Nat.reduceMul, Nat.reduceAdd, BitVec.add_assoc, ← BitVec.ofNat_add] at h
      rw [hw1 80 (by decide), hw1 88 (by decide), w80, w88, pL_lane0, pL_lane1, htab] at h
      exact h
    have hv1 : word st2.data.dmem (B m + BitVec.ofNat 64 56) = mulF64 (st.data.regs.get64 .r8) (K m t) := by
      have h := hout 1 (by decide)
      simp only [Nat.reduceMul, Nat.reduceAdd, BitVec.add_assoc, ← BitVec.ofNat_add] at h
      rw [hw1 96 (by decide), hw1 104 (by decide), w96, w104, pL_lane0, pL_lane1, htab] at h
      exact h
    have hst : ∀ o, 112 ≤ o → o + 8 ≤ 128 → word st2.data.dmem (B m + BitVec.ofNat 64 o) =
        word d1.dmem (B m + BitVec.ofNat 64 o) := fun o h1 h2 => hf2.word fun i hi => by
      rintro (h | h) <;> revert h <;> range_omega
    refine afterRW hp hpre st2 ⟨hpc2, hsp2.trans (by rw [hsp1, BitVec.add_assoc, ← BitVec.ofNat_add]),
      (hsv2.1 .rbx rfl).trans hbx1, by rw [hv0, hv], by rw [hv1, hv], ?_, ?_, fun r hr => ?_, ?_,
      hk1.trans hsv2.2.1, hsv2.2.2.trans (hm1.df.trans hF.df)⟩
    · rw [hst 112 (by decide) (by decide), hw1 112 (by decide), w112]
      exact hF.cs .rbx rfl
    · rw [hst 120 (by decide) (by decide), hf1.word fun i hi => by range_omega, hF.dmem, b120]
    · exact (hsv2.1 r (kept5_cs r hr)).trans ((hm1.regs r _ (beq_iff_eq.mp (List.all_eq_true.mp hk5 r hr))).trans
        (hF.cs r (kept5_cs r hr)))
    · refine ((hF.dmem ▸ hf1 : SameOutside m.dmem d1.dmem _).trans hf2).mono fun p h => ?_
      rcases h with h | h | h
      · exact h.widen (by decide) (hpre.fNw.mono (by decide)) (by decide)
      · exact h.widen (by decide) (hpre.fNw.mono (by decide)) (by decide)
      · exact h.widen (by decide) (hpre.fNw.mono (by decide)) (by decide)
  · exfalso
    have h : flagS.eval ET = false := hc.1
    rw [flagS_set] at h
    exact absurd h (by decide)

/-- **At the second read**, `c` even: RAX, R8 the sum so far, RCX the index, RDX `t`. -/
theorem at34W {k : Nat} (hp : Placed code k) (htm : SpecW (Labels.label tmL) ReduceMap.Pre ReduceMap.Wt ReduceMap.Post)
    {m : MachineData} (hpre : Pre m) (st : MachineState) (hpc : st.pc = Host.addrOf (k + 34)) (hF : Fix m st.data)
    {i t : Nat} (hcx : st.data.regs.get64 .rcx = BitVec.ofNat 64 i) (hlt : i < lenOf m) (ht : t < 64)
    (hdx : st.data.regs.get64 .rdx = BitVec.ofNat 64 t)
    (hv : xAt2 m.dmem (slOf m) (lenOf m) T (cOf m) =
      (mulF64 (st.data.regs.get64 .rax ^^^ (hAt2 m.dmem (slOf m) (lenOf m) i).1) (K m t),
        mulF64 (st.data.regs.get64 .r8 ^^^ (hAt2 m.dmem (slOf m) (lenOf m) i).2) (K m t))) :
    Eventually (wstep (Wt m)) (Ret m) st := by
  have hwf := wf2 hpre hF.dmem hlt
  have hm : Match (E2 m st.data i) SE st.data := matchE hpre .rcx hF.rsp hF.rdi hcx
  obtain ⟨he0, he1⟩ := elem2 hpre hF.dmem hlt (d := st.data)
  have hok := w34_ok
  simp only [Bool.and_eq_true, beq_iff_eq, keeps] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨hdi, hsi⟩, hcs⟩, hmem⟩, hsp⟩, hax⟩, h8⟩, hdx1⟩ := hok
  refine walk_thenW hp w34 hwf (by walk_ret)
    (allWithin_cov w34 w34_nil nofun) hpc hm ⟨fun ⟨d1, pc1⟩ ⟨hm', _, hpc'⟩ => ?_, trivial⟩
  simp only [Stop.Ok] at hpc'
  subst hpc'
  refine tail37W hp htm hpre ⟨d1, _⟩ rfl (fix_of hF hm' hwf hdi hsi hsp rfl hcs hmem) ht
    ((hm'.regs .rdx _ hdx1).trans hdx) ?_
  rw [hv]
  show _ = (mulF64 (d1.regs.get64 .rax) _, mulF64 (d1.regs.get64 .r8) _)
  rw [hm'.regs .rax _ hax, hm'.regs .r8 _ h8]
  show _ = (mulF64 (st.data.regs.get64 .rax ^^^ (Sym.load 0 0 8).eval _) _,
    mulF64 (st.data.regs.get64 .r8 ^^^ (Sym.load 0 8 8).eval _) _)
  rw [he0, he1]

/-- **At the read of `h[c - 1]`, `c` even.** -/
theorem even8W {k : Nat} (hp : Placed code k) (htm : SpecW (Labels.label tmL) ReduceMap.Pre ReduceMap.Wt ReduceMap.Post)
    {m : MachineData} (hpre : Pre m) (st : MachineState)
    (hpc : st.pc = Host.addrOf (k + 8)) (hF : Fix m st.data) (hcx : st.data.regs.get64 .rcx = cOf m - 1)
    (hdx : st.data.regs.get64 .rdx = cOf m) (hc : cOf m ≠ 0) (ho : ¬(cOf m).toNat % 2 = 1)
    (hlt : (cOf m).toNat - 1 < lenOf m) :
    Eventually (wstep (Wt m)) (Ret m) st := by
  have htl := ctz_lt hc
  have hwf := wf2 hpre hF.dmem hlt
  have hm : Match (E2 m st.data ((cOf m).toNat - 1)) SE st.data :=
    matchE hpre .rcx hF.rsp hF.rdi (hcx.trans ((ofn _).trans (by rw [m1_toNat hc])))
  obtain ⟨he0, he1⟩ := elem2 hpre hF.dmem hlt (d := st.data)
  obtain ⟨htz, hidx⟩ := idx_val (E := E2 m st.data ((cOf m).toNat - 1)) hc hdx (a := .reg .rcx) hcx
  have hok := w8_ok
  simp only [Bool.and_eq_true, beq_iff_eq, keeps] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hdi, hsi⟩, hcs⟩, hmem⟩, hsp⟩, hax⟩, h8⟩, hdx1⟩, hcx1⟩ := hok
  have hcd : ∀ b : Bool, (SBool.not (SBool.cmp .ult .W64 idx2S (.reg .rsi))).eval (E2 m st.data ((cOf m).toNat - 1)) =
      b → (!decide ((cOf m + (1#64 <<< tz (cOf m)) - 1).toNat < lenOf m)) = b := by
    intro b hb
    have h : (!(CmpOp.apply .ult .W64 (idx2S.eval (E2 m st.data ((cOf m).toNat - 1))) (st.data.regs.get64 .rsi))) =
      b := hb
    rw [ult_test, show idx2S.eval (E2 m st.data ((cOf m).toNat - 1)) = _ from hidx, hF.rsi] at h
    exact h
  have hx := xAt2_even (d := m.dmem) (P := slOf m) (len := lenOf m) (T := T) hc ho
  refine walk_thenW hp w8 hwf (by walk_ret)
    (allWithin_cov w8 w8_nil nofun) hpc hm ⟨fun ⟨d1, pc1⟩ ⟨hm', hc', hpc'⟩ => ?_,
    fun ⟨d1, pc1⟩ ⟨hm', hc', hpc'⟩ => ?_, trivial⟩
  · have hge : ¬(cOf m + (1#64 <<< tz (cOf m)) - 1).toNat < lenOf m := by simpa using hcd _ hc'.1
    simp only [Stop.Ok] at hpc'
    subst hpc'
    refine tail37W hp htm hpre ⟨d1, _⟩ rfl (fix_of hF hm' hwf hdi hsi hsp rfl hcs hmem) htl
      ((hm'.regs .rdx _ hdx1).trans htz) ?_
    rw [hx, hAt2_out hge]
    show _ = (mulF64 (d1.regs.get64 .rax) _, mulF64 (d1.regs.get64 .r8) _)
    rw [hm'.regs .rax _ hax, hm'.regs .r8 _ h8, he0, he1]
    simp only [xor2, xz, K]
  · have hlt' : (cOf m + (1#64 <<< tz (cOf m)) - 1).toNat < lenOf m := by simpa using hcd _ hc'.1
    simp only [Stop.Ok] at hpc'
    subst hpc'
    refine at34W hp htm hpre ⟨d1, _⟩ rfl (fix_of hF hm' hwf hdi hsi hsp rfl hcs hmem)
      ((hm'.regs .rcx _ hcx1).trans (hidx.trans (ofn _))) hlt' htl ((hm'.regs .rdx _ hdx1).trans htz) ?_
    rw [hx]
    show _ = (mulF64 (d1.regs.get64 .rax ^^^ _) _, mulF64 (d1.regs.get64 .r8 ^^^ _) _)
    rw [hm'.regs .rax _ hax, hm'.regs .r8 _ h8, he0, he1]
    rfl

/-- **The contract**: placed anywhere, `x_at` returns `x_at(h, c)`, `try_map`'s contract a hypothesis. -/
theorem specW {k : Nat} (hp : Placed code k) (htm : SpecW (Labels.label tmL) ReduceMap.Pre ReduceMap.Wt
  ReduceMap.Post) :
    SpecW (Host.addrOf k) Pre Wt Post := by
  intro m hpre
  let EA := Env.ofMachine m [(rspOf m, 8)] (fun _ => 0) 0
  have hwf : EA.WF := Env.wf_of ⟨⟨kMap hpre, kNw hpre⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match EA SA m :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm, trivial⟩ trivial trivial trivial
  have hF0 : Fix m m := ⟨rfl, rfl, rfl, fun _ _ => rfl, rfl, rfl⟩
  have k0 := wA0; have k1 := wA1; have k2 := wA2; have k3 := wA3; have k4 := wA4
  simp only [Bool.and_eq_true, beq_iff_eq, keeps] at k0 k1 k2 k3 k4
  obtain ⟨⟨⟨⟨hax0, hdx0⟩, hsp0⟩, hcs0⟩, hm0⟩ := k0
  obtain ⟨⟨⟨⟨hax1, hdx1⟩, hsp1⟩, hcs1⟩, hm1⟩ := k1
  obtain ⟨⟨⟨⟨⟨⟨⟨hdi2, hsi2⟩, hcs2⟩, hm2⟩, hsp2⟩, hax2⟩, hcx2⟩, hdx2⟩ := k2
  obtain ⟨⟨⟨⟨⟨⟨hdi3, hsi3⟩, hcs3⟩, hm3⟩, hsp3⟩, hcx3⟩, hdx3⟩ := k3
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hdi4, hsi4⟩, hcs4⟩, hm4⟩, hsp4⟩, hax4⟩, h84⟩, hcx4⟩, hdx4⟩ := k4
  have hz : ∀ b : Bool, (SBool.cmp .eq .W64 (.bin .and .W64 (.reg .rdx) (.reg .rdx)) (.lit 0)).eval EA = b →
      decide (cOf m = 0) = b := fun b hb => (zero_test (cOf m)).symm.trans hb
  have hodd : ∀ b : Bool, (SBool.not (SBool.cmp .eq .W8 (.bin .and .W8 (.reg .rdx) (.lit 1)) (.lit 0))).eval EA = b →
      decide ((cOf m).toNat % 2 = 1) = b := fun b hb => (odd_test (cOf m)).symm.trans hb
  have hm1v : m1S.eval EA = cOf m - 1 := m1_eq (cOf m)
  have hmo : ∀ b : Bool, (SBool.not (SBool.cmp .ult .W64 m1S (.reg .rsi))).eval EA = b →
      (cOf m ≠ 0 → (!decide ((cOf m).toNat - 1 < lenOf m)) = b) := by
    intro b hb hc
    have h : (!(CmpOp.apply .ult .W64 (m1S.eval EA) (m.regs.get64 .rsi))) = b := hb
    rw [ult_test, hm1v, m1_toNat hc] at h
    exact h
  have hcc : ∀ b : Bool, (SBool.not (SBool.cmp .ult .W64 (.reg .rdx) (.reg .rsi))).eval EA = b →
      (!decide ((cOf m).toNat < lenOf m)) = b := fun b hb => (ult_test _ _).symm.trans hb
  have hix : ∀ b : Bool, (SBool.not (SBool.cmp .ult .W64 idxS (.reg .rsi))).eval EA = b → cOf m ≠ 0 →
      (!decide ((cOf m + (1#64 <<< tz (cOf m)) - 1).toNat < lenOf m)) = b := by
    intro b hb hc
    have h : (!(CmpOp.apply .ult .W64 (idxS.eval EA) (m.regs.get64 .rsi))) = b := hb
    rw [ult_test, show idxS.eval EA = _ from (idx_val (E := EA) hc rfl hm1v).2] at h
    exact h
  refine walk_thenW hp wA hwf (by walk_ret)
    (allWithin_cov wA wA_nil nofun) rfl hm ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ ?_,
    fun st' ⟨hm', hc, hpc'⟩ => .done _ ?_, fun ⟨d, pc⟩ ⟨hm', hc, hpc'⟩ => ?_, fun ⟨d, pc⟩ ⟨hm', hc, hpc'⟩ => ?_,
    fun ⟨d, pc⟩ ⟨hm', hc, hpc'⟩ => ?_, fun ⟨d, pc⟩ ⟨hm', hc, hpc'⟩ => ?_, fun ⟨d, pc⟩ ⟨hm', hc, hpc'⟩ => ?_, trivial⟩
  · -- `c = 0`.
    have h0 : cOf m = 0 := by simpa using hz _ hc.1
    refine retE hpre hwf hm' (r := 0) rfl hF0 hsp0 hcs0 hm0 hpc' ?_ ?_
    · rw [hm'.regs .rax _ hax0]; simp only [xAt2, h0, ↓reduceIte]; rfl
    · rw [hm'.regs .rdx _ hdx0]; simp only [xAt2, h0, ↓reduceIte]; rfl
  · -- `c` odd, both reads past the end.
    have hc0 : cOf m ≠ 0 := by simpa using hz _ hc.2.2.2.1
    have ho : (cOf m).toNat % 2 = 1 := by simpa using hodd _ hc.2.2.1
    have hge1 : ¬(cOf m).toNat - 1 < lenOf m := by simpa using hmo _ hc.2.1 hc0
    have hge : ¬(cOf m).toNat < lenOf m := by simpa using hcc _ hc.1
    refine retE hpre hwf hm' (r := 0) rfl hF0 hsp1 hcs1 hm1 hpc' ?_ ?_
    · rw [hm'.regs .rax _ hax1, xAt2_odd hc0 ho, hAt2_out hge1, hAt2_out hge]; simp only [xor2, xz]; rfl
    · rw [hm'.regs .rdx _ hdx1, xAt2_odd hc0 ho, hAt2_out hge1, hAt2_out hge]; simp only [xor2, xz]; rfl
  · -- `c` odd, `h[c - 1]` past the end, `h[c]` read.
    have hc0 : cOf m ≠ 0 := by simpa using hz _ hc.2.2.2.1
    have ho : (cOf m).toNat % 2 = 1 := by simpa using hodd _ hc.2.2.1
    have hge1 : ¬(cOf m).toNat - 1 < lenOf m := by simpa using hmo _ hc.2.1 hc0
    have hlt : (cOf m).toNat < lenOf m := by simpa using hcc _ hc.1
    simp only [Stop.Ok] at hpc'
    subst hpc'
    refine at76W hp hpre ⟨d, _⟩ rfl (fix_of hF0 hm' hwf hdi2 hsi2 hsp2 rfl hcs2 hm2) (hm'.regs .rdx _ hdx2) hlt ?_
    rw [xAt2_odd hc0 ho, hAt2_out hge1]
    show _ = xor2 (d.regs.get64 .rax, d.regs.get64 .rcx) _
    rw [hm'.regs .rax _ hax2, hm'.regs .rcx _ hcx2]
    rfl
  · -- `c` odd, `h[c - 1]` read.
    have hc0 : cOf m ≠ 0 := by simpa using hz _ hc.2.2.1
    have ho : (cOf m).toNat % 2 = 1 := by simpa using hodd _ hc.2.1
    have hlt : (cOf m).toNat - 1 < lenOf m := by simpa using hmo _ hc.1 hc0
    simp only [Stop.Ok] at hpc'
    subst hpc'
    exact odd20W hp hpre ⟨d, _⟩ rfl (fix_of hF0 hm' hwf hdi3 hsi3 hsp3 rfl hcs3 hm3)
      ((hm'.regs .rcx _ hcx3).trans hm1v) (hm'.regs .rdx _ hdx3) hc0 ho hlt
  · -- `c` even, both reads past the end.
    have hc0 : cOf m ≠ 0 := by simpa using hz _ hc.2.2.2.1
    have ho : ¬(cOf m).toNat % 2 = 1 := by simpa using hodd _ hc.2.2.1
    have hge1 : ¬(cOf m).toNat - 1 < lenOf m := by simpa using hmo _ hc.2.1 hc0
    have hge : ¬(cOf m + (1#64 <<< tz (cOf m)) - 1).toNat < lenOf m := by simpa using hix _ hc.1 hc0
    obtain ⟨htz, -⟩ := idx_val (E := EA) hc0 rfl hm1v
    simp only [Stop.Ok] at hpc'
    subst hpc'
    refine tail37W hp htm hpre ⟨d, _⟩ rfl (fix_of hF0 hm' hwf hdi4 hsi4 hsp4 rfl hcs4 hm4) (ctz_lt hc0)
      ((hm'.regs .rdx _ hdx4).trans htz) ?_
    rw [xAt2_even hc0 ho, hAt2_out hge1, hAt2_out hge]
    show _ = (mulF64 (d.regs.get64 .rax) _, mulF64 (d.regs.get64 .r8) _)
    rw [hm'.regs .rax _ hax4, hm'.regs .r8 _ h84]
    simp only [xor2, xz]
    rfl
  · -- `c` even, `h[c - 1]` past the end, the second read.
    have hc0 : cOf m ≠ 0 := by simpa using hz _ hc.2.2.2.1
    have ho : ¬(cOf m).toNat % 2 = 1 := by simpa using hodd _ hc.2.2.1
    have hge1 : ¬(cOf m).toNat - 1 < lenOf m := by simpa using hmo _ hc.2.1 hc0
    have hlt : (cOf m + (1#64 <<< tz (cOf m)) - 1).toNat < lenOf m := by simpa using hix _ hc.1 hc0
    obtain ⟨htz, hidx⟩ := idx_val (E := EA) hc0 rfl hm1v
    simp only [Stop.Ok] at hpc'
    subst hpc'
    refine at34W hp htm hpre ⟨d, _⟩ rfl (fix_of hF0 hm' hwf hdi4 hsi4 hsp4 rfl hcs4 hm4)
      ((hm'.regs .rcx _ hcx4).trans (hidx.trans (ofn _))) hlt (ctz_lt hc0) ((hm'.regs .rdx _ hdx4).trans htz) ?_
    rw [xAt2_even hc0 ho, hAt2_out hge1]
    show _ = (mulF64 (d.regs.get64 .rax ^^^ _) _, mulF64 (d.regs.get64 .r8 ^^^ _) _)
    rw [hm'.regs .rax _ hax4, hm'.regs .r8 _ h84]
    rfl
  · -- `c` even, `h[c - 1]` read.
    have hc0 : cOf m ≠ 0 := by simpa using hz _ hc.2.2.1
    have ho : ¬(cOf m).toNat % 2 = 1 := by simpa using hodd _ hc.2.1
    have hlt : (cOf m).toNat - 1 < lenOf m := by simpa using hmo _ hc.1 hc0
    simp only [Stop.Ok] at hpc'
    subst hpc'
    exact even8W hp htm hpre ⟨d, _⟩ rfl (fix_of hF0 hm' hwf hdi3 hsi3 hsp3 rfl hcs3 hm3)
      ((hm'.regs .rcx _ hcx3).trans hm1v) (hm'.regs .rdx _ hdx3) hc0 ho hlt

end

end

end X86.Pilot.XmulXAtF128
