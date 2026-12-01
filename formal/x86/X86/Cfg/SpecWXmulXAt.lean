module

public import X86.Pilot.XmulXAt
public import X86.Cfg.SpecWKit

/-!
# `xmul::x_at::<F64>`, every step's writes confined: it writes nothing

The pilot's steps over `wstep (Wt m)`, `Wt m` empty: no walk writes (`allWithin` with no range).
-/

namespace X86.Pilot.XmulXAt

open X86.Sym X86.Code.F.Xmul_x_at_940e32ff X86.Pilot.ReduceMap

@[expose] public section

/-- What every step may write: nothing. -/
abbrev Wt (_ : MachineData) : BitVec 64 → Prop := fun _ => False

theorem wA_nil : allWithin (run code jumps [8, 17, 21, 57] 0 SA) [] = true := by decide +kernel
theorem w8_nil : allWithin (run code jumps [28] 8 S8) [] = true := by decide +kernel
theorem w21_nil : allWithin (run code jumps [28] 21 S21) [] = true := by decide +kernel
theorem w28_nil : allWithin (run code jumps [] 28 S28) [] = true := by decide +kernel
theorem w17_nil : allWithin (run code jumps [57] 17 S17) [] = true := by decide +kernel
theorem w57_nil : allWithin (run code jumps [] 57 S57) [] = true := by decide +kernel

section
variable [XHostV]

/-- **At the read of `h[c]`**: RAX the value so far. -/
theorem at57W {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) (st : MachineState)
    (hpc : st.pc = Host.addrOf (k + 57)) (hF : Fix m st.data) (hdx : st.data.regs.get64 .rdx = cOf m)
    (hlt : (cOf m).toNat < lenOf m)
    (hv : xAt m.dmem (slOf m) (lenOf m) T (cOf m) = st.data.regs.get64 .rax ^^^ hAt m.dmem (slOf m) (lenOf m)
      (cOf m).toNat) :
    Eventually (wstep (Wt m)) (Ret m) st := by
  have a0 := hpre.sNw
  unfold NoWrap at a0
  have hwf := wf2 hpre hF.dmem hlt
  have h0 : Match (E2 m st.data (cOf m).toNat) (init [8, 8] [(.rsp, .ptr 1 0)]) st.data :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hF.rsp.trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm, trivial⟩
      trivial trivial trivial
  have hm : Match (E2 m st.data (cOf m).toNat) S57 st.data := by
    refine h0.withAlias ?_
    show BinOp.apply .add .W64 (st.data.regs.get64 .rdi) (BinOp.apply .mul .W64 (st.data.regs.get64 .rdx)
      (BitVec.ofNat 64 8)) = _
    rw [Env.base_eq (b := slOf m + BitVec.ofNat 64 (8 * (cOf m).toNat)) (n := 8) rfl, hF.rdi, hdx]
    exact alias_ok (o := 0) rfl rfl
  have hok := w57_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨hax, hsp⟩, hcs⟩, hmem⟩ := hok
  refine walk_thenW hp w57 hwf (by walk_ret)
    (allWithin_cov w57 w57_nil nofun) hpc hm ⟨fun st' ⟨hm', _, hpc'⟩ => .done _ ?_, trivial⟩
  refine ret_of hpre hwf hm' (r := 1) rfl hF hsp hcs hmem hpc' ?_
  rw [hm'.regs .rax _ hax, hv]
  show st.data.regs.get64 .rax ^^^ (Sym.load 0 0 8).eval _ = _
  rw [elem2 hpre hF.dmem hlt]

/-- **At the read of `h[c - 1]`, `c` odd.** -/
theorem odd17W {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) (st : MachineState)
    (hpc : st.pc = Host.addrOf (k + 17)) (hF : Fix m st.data) (hdx : st.data.regs.get64 .rdx = cOf m)
    (hc : cOf m ≠ 0) (ho : (cOf m).toNat % 2 = 1) (hlt : (cOf m).toNat - 1 < lenOf m) :
    Eventually (wstep (Wt m)) (Ret m) st := by
  have a0 := hpre.sNw
  unfold NoWrap at a0
  have h0 : (cOf m).toNat ≠ 0 := fun h => hc (BitVec.eq_of_toNat_eq h)
  have hwf := wf2 hpre hF.dmem hlt
  have hi0 : Match (E2 m st.data ((cOf m).toNat - 1)) (init [8, 8] [(.rsp, .ptr 1 0)]) st.data :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hF.rsp.trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm, trivial⟩
      trivial trivial trivial
  have hm : Match (E2 m st.data ((cOf m).toNat - 1)) S17 st.data := by
    refine hi0.withAlias ?_
    show BinOp.apply .add .W64 (st.data.regs.get64 .rdi) (BinOp.apply .mul .W64 (st.data.regs.get64 .rdx)
      (BitVec.ofNat 64 8)) = _
    rw [Env.base_eq (b := slOf m + BitVec.ofNat 64 (8 * ((cOf m).toNat - 1))) (n := 8) rfl, hF.rdi, hdx]
    exact alias_ok (o := 8) (by omega) rfl
  have he := elem2 hpre hF.dmem hlt (d := st.data)
  have hok := w17_ok
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_cons, List.all_nil, Bool.and_true] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hax0, hcs0⟩, hm0⟩, ⟨⟨hax1, hcs1⟩, hm1⟩⟩, hsp0⟩, hdx1⟩, hdi1⟩, hsi1⟩, hsp1⟩ := hok
  have hcd : ∀ b : Bool, (SBool.not (SBool.cmp .ult .W64 (.reg .rdx) (.reg .rsi))).eval
      (E2 m st.data ((cOf m).toNat - 1)) = b → (!decide ((cOf m).toNat < lenOf m)) = b := by
    intro b hb
    have h : (!(CmpOp.apply .ult .W64 (st.data.regs.get64 .rdx) (st.data.regs.get64 .rsi))) = b := hb
    rw [ult_test, hdx, hF.rsi] at h
    exact h
  refine walk_thenW hp w17 hwf (by walk_ret)
    (allWithin_cov w17 w17_nil nofun) hpc hm ⟨fun st' ⟨hm', hc', hpc'⟩ => .done _ ?_,
    fun ⟨d1, pc1⟩ ⟨hm', hc', hpc'⟩ => ?_, trivial⟩
  · refine ret_of hpre hwf hm' (r := 1) rfl hF hsp0 hcs0 hm0 hpc' ?_
    have hge : ¬(cOf m).toNat < lenOf m := by simpa using hcd _ hc'.1
    rw [hm'.regs .rax _ hax0, he, xAt_odd hc ho, hAt_out hge, xor_z]
  · have hlt' : (cOf m).toNat < lenOf m := by simpa using hcd _ hc'.1
    simp only [Stop.Ok] at hpc'
    subst hpc'
    refine at57W hp hpre ⟨d1, _⟩ rfl (fix_of hF hm' hwf hdi1 hsi1 hsp1 rfl hcs1 hm1)
      ((hm'.regs .rdx _ hdx1).trans hdx) hlt' ?_
    rw [xAt_odd hc ho]
    show _ = d1.regs.get64 .rax ^^^ _
    rw [hm'.regs .rax _ hax1, he]

/-- **At the read of `h[c + 2^t - 1]`**: RCX the sum so far, RDX `t`. -/
theorem at28W {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) (st : MachineState)
    (hpc : st.pc = Host.addrOf (k + 28)) (hF : Fix m st.data) {t : Nat} (ht : t < 64)
    (hdx : st.data.regs.get64 .rdx = BitVec.ofNat 64 t) (hlt : (st.data.regs.get64 .rax).toNat < lenOf m)
    (hv : xAt m.dmem (slOf m) (lenOf m) T (cOf m) = mulF64 (st.data.regs.get64 .rcx ^^^
      hAt m.dmem (slOf m) (lenOf m) (st.data.regs.get64 .rax).toNat) (word m.dmem (T + BitVec.ofNat 64 (1024 + 8 *
        t)))) :
    Eventually (wstep (Wt m)) (Ret m) st := by
  have a0 := hpre.sNw
  unfold NoWrap at a0
  have hwf := wf3 hpre hF.dmem hlt
  have hdx64 : (st.data.regs.get64 .rdx).toNat < 64 := by
    rw [hdx, BitVec.toNat_ofNat]; exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) ht
  have hi0 : Match (E3 m st.data (st.data.regs.get64 .rax).toNat)
      (init [8, 1536, 8] [(.rsp, .ptr 2 0)] [(cL, 1)] [(.reg .rdx, 64)]) st.data :=
    match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨hF.rsp.trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm, trivial⟩
      ⟨rfl, trivial⟩ ⟨hdx64, trivial⟩ trivial
  have hm : Match (E3 m st.data (st.data.regs.get64 .rax).toNat) S28 st.data := by
    refine hi0.withAlias ?_
    show BinOp.apply .add .W64 (st.data.regs.get64 .rdi) (BinOp.apply .mul .W64 (st.data.regs.get64 .rax)
      (BitVec.ofNat 64 8)) = _
    rw [Env.base_eq (b := slOf m + BitVec.ofNat 64 (8 * (st.data.regs.get64 .rax).toNat)) (n := 8) rfl, hF.rdi]
    exact alias_ok (o := 0) rfl rfl
  have hok := w28_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨hax, hsp⟩, hcs⟩, hmem⟩ := hok
  refine walk_thenW hp w28 hwf (by walk_ret)
    (allWithin_cov w28 w28_nil nofun) hpc hm ⟨fun st' ⟨hm', _, hpc'⟩ => .done _ ?_, trivial⟩
  refine ret_of hpre hwf hm' (r := 2) rfl hF hsp hcs hmem hpc' ?_
  rw [hm'.regs .rax _ hax, redT_eval, tab3 hpre hF.dmem (x := .reg .rdx) ht hdx, hv]
  show mulF64 (st.data.regs.get64 .rcx ^^^ (Sym.load 0 0 8).eval _) _ = _
  rw [elem3 hpre hF.dmem hlt]

/-- **At the read of `h[c - 1]`, `c` even.** -/
theorem even8W {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) (st : MachineState)
    (hpc : st.pc = Host.addrOf (k + 8)) (hF : Fix m st.data) (hdx : st.data.regs.get64 .rdx = cOf m)
    (hax : st.data.regs.get64 .rax = cOf m - 1) (hc : cOf m ≠ 0) (ho : ¬(cOf m).toNat % 2 = 1)
    (hlt : (cOf m).toNat - 1 < lenOf m) :
    Eventually (wstep (Wt m)) (Ret m) st := by
  have a0 := hpre.sNw
  unfold NoWrap at a0
  have h0 : (cOf m).toNat ≠ 0 := fun h => hc (BitVec.eq_of_toNat_eq h)
  have htl := ctz_lt hc
  have hwf := wf3 hpre hF.dmem hlt
  obtain ⟨htz, hidx⟩ := idx_facts (E := E3 m st.data ((cOf m).toNat - 1)) (fun _ => rfl) hc hdx hax
  have hi0 : Match (E3 m st.data ((cOf m).toNat - 1)) (init [8, 1536, 8] [(.rsp, .ptr 2 0)] [(cL, 1)] [(tzS, 64)])
      st.data :=
    match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨hF.rsp.trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm, trivial⟩
      ⟨rfl, trivial⟩ ⟨show (tzS.eval (E3 m st.data ((cOf m).toNat - 1))).toNat < 64 by
        rw [htz, BitVec.toNat_ofNat]; exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) htl, trivial⟩ trivial
  have hm : Match (E3 m st.data ((cOf m).toNat - 1)) S8 st.data := by
    refine hi0.withAlias ?_
    show BinOp.apply .add .W64 (st.data.regs.get64 .rdi) (BinOp.apply .mul .W64 (st.data.regs.get64 .rdx)
      (BitVec.ofNat 64 8)) = _
    rw [Env.base_eq (b := slOf m + BitVec.ofNat 64 (8 * ((cOf m).toNat - 1))) (n := 8) rfl, hF.rdi, hdx]
    exact alias_ok (o := 8) (by omega) rfl
  have he := elem3 hpre hF.dmem hlt (d := st.data)
  have hok := w8_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hax0, hsp0⟩, hcs0⟩, hm0⟩, hax1⟩, hcx1⟩, hdx1⟩, hdi1⟩, hsi1⟩, hsp1⟩, hcs1⟩, hm1⟩ := hok
  have hcd : ∀ b : Bool, (SBool.not (SBool.cmp .ult .W64 idxS (.reg .rsi))).eval (E3 m st.data ((cOf m).toNat - 1)) =
      b → (!decide ((cOf m + (1#64 <<< tz (cOf m)) - 1).toNat < lenOf m)) = b := by
    intro b hb
    have h : (!(CmpOp.apply .ult .W64 (idxS.eval (E3 m st.data ((cOf m).toNat - 1))) (st.data.regs.get64 .rsi))) =
      b := hb
    rw [ult_test, hidx, hF.rsi] at h
    exact h
  refine walk_thenW hp w8 hwf (by walk_ret)
    (allWithin_cov w8 w8_nil nofun) hpc hm ⟨fun st' ⟨hm', hc', hpc'⟩ => .done _ ?_,
    fun ⟨d1, pc1⟩ ⟨hm', hc', hpc'⟩ => ?_, trivial⟩
  · refine ret_of hpre hwf hm' (r := 2) rfl hF hsp0 hcs0 hm0 hpc' ?_
    have hge : ¬(cOf m + (1#64 <<< tz (cOf m)) - 1).toNat < lenOf m := by simpa using hcd _ hc'.1
    rw [hm'.regs .rax _ hax0, redT_eval, he, tab3 hpre hF.dmem htl htz, xAt_even hc ho, hAt_out hge, xor_z]
  · have hlt' : (cOf m + (1#64 <<< tz (cOf m)) - 1).toNat < lenOf m := by simpa using hcd _ hc'.1
    simp only [Stop.Ok] at hpc'
    subst hpc'
    have hax1' : d1.regs.get64 .rax = cOf m + (1#64 <<< tz (cOf m)) - 1 := (hm'.regs .rax _ hax1).trans hidx
    refine at28W hp hpre ⟨d1, _⟩ rfl (fix_of hF hm' hwf hdi1 hsi1 hsp1 rfl hcs1 hm1) htl
      ((hm'.regs .rdx _ hdx1).trans htz) (by rw [hax1']; exact hlt') ?_
    show _ = mulF64 (d1.regs.get64 .rcx ^^^ hAt _ _ _ (d1.regs.get64 .rax).toNat) _
    rw [xAt_even hc ho, hax1', hm'.regs .rcx _ hcx1, he]

/-- **Past the read of `h[c - 1]`, `c` even and `c - 1` past the end.** -/
theorem even21W {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) (st : MachineState)
    (hpc : st.pc = Host.addrOf (k + 21)) (hF : Fix m st.data) (hdx : st.data.regs.get64 .rdx = cOf m)
    (hax : st.data.regs.get64 .rax = cOf m - 1) (hcx : st.data.regs.get64 .rcx = 0) (hc : cOf m ≠ 0)
    (ho : ¬(cOf m).toNat % 2 = 1) (hge : ¬(cOf m).toNat - 1 < lenOf m) :
    Eventually (wstep (Wt m)) (Ret m) st := by
  have htl := ctz_lt hc
  have hwf := wfT hpre hF.dmem (d := st.data)
  obtain ⟨htz, hidx⟩ := idx_facts (E := ET m st.data) (fun _ => rfl) hc hdx hax
  have hm : Match (ET m st.data) S21 st.data :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hF.rsp.trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm, trivial⟩
      ⟨rfl, trivial⟩ ⟨show (tzS.eval (ET m st.data)).toNat < 64 by
        rw [htz, BitVec.toNat_ofNat]; exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) htl, trivial⟩ trivial
  have hok := w21_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hax0, hsp0⟩, hcs0⟩, hm0⟩, hax1⟩, hcx1⟩, hdx1⟩, hdi1⟩, hsi1⟩, hsp1⟩, hcs1⟩, hm1⟩ := hok
  have hcd : ∀ b : Bool, (SBool.not (SBool.cmp .ult .W64 idxS (.reg .rsi))).eval (ET m st.data) = b →
      (!decide ((cOf m + (1#64 <<< tz (cOf m)) - 1).toNat < lenOf m)) = b := by
    intro b hb
    have h : (!(CmpOp.apply .ult .W64 (idxS.eval (ET m st.data)) (st.data.regs.get64 .rsi))) = b := hb
    rw [ult_test, hidx, hF.rsi] at h
    exact h
  have hx : xAt m.dmem (slOf m) (lenOf m) T (cOf m) = mulF64 (0 ^^^ hAt m.dmem (slOf m) (lenOf m)
      (cOf m + (1#64 <<< tz (cOf m)) - 1).toNat) (word m.dmem (T + BitVec.ofNat 64 (1024 + 8 * tz (cOf m)))) := by
    rw [xAt_even hc ho, hAt_out hge]
  refine walk_thenW hp w21 hwf (by walk_ret)
    (allWithin_cov w21 w21_nil nofun) hpc hm ⟨fun st' ⟨hm', hc', hpc'⟩ => .done _ ?_,
    fun ⟨d1, pc1⟩ ⟨hm', hc', hpc'⟩ => ?_, trivial⟩
  · refine ret_of hpre hwf hm' (r := 1) rfl hF hsp0 hcs0 hm0 hpc' ?_
    have hge' : ¬(cOf m + (1#64 <<< tz (cOf m)) - 1).toNat < lenOf m := by simpa using hcd _ hc'.1
    rw [hm'.regs .rax _ hax0, redT_eval, tabT hpre hF.dmem htl htz, hx, hAt_out hge', xor_z]
    show mulF64 (st.data.regs.get64 .rcx) _ = _
    rw [hcx]
  · have hlt' : (cOf m + (1#64 <<< tz (cOf m)) - 1).toNat < lenOf m := by simpa using hcd _ hc'.1
    simp only [Stop.Ok] at hpc'
    subst hpc'
    have hax1' : d1.regs.get64 .rax = cOf m + (1#64 <<< tz (cOf m)) - 1 := (hm'.regs .rax _ hax1).trans hidx
    refine at28W hp hpre ⟨d1, _⟩ rfl (fix_of hF hm' hwf hdi1 hsi1 hsp1 rfl hcs1 hm1) htl
      ((hm'.regs .rdx _ hdx1).trans htz) (by rw [hax1']; exact hlt') ?_
    show _ = mulF64 (d1.regs.get64 .rcx ^^^ hAt _ _ _ (d1.regs.get64 .rax).toNat) _
    rw [hx, hax1', hm'.regs .rcx _ hcx1]
    show _ = mulF64 (st.data.regs.get64 .rcx ^^^ _) _
    rw [hcx]

/-- **The contract**: placed anywhere, `x_at` returns `x_at(h, c)`. -/
theorem specW {k : Nat} (hp : Placed code k) : SpecW (Host.addrOf k) Pre Wt Post := by
  intro m hpre
  have hwf : (Env.ofMachine m [(rspOf m, 8)] (fun _ => 0) 0).WF :=
    Env.wf_of ⟨⟨hpre.kMap, hpre.kNw⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match (Env.ofMachine m [(rspOf m, 8)] (fun _ => 0) 0) SA m :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm, trivial⟩ trivial trivial trivial
  have hF0 : Fix m m := ⟨rfl, rfl, rfl, fun _ _ => rfl, rfl, rfl⟩
  have hok := wA_ok
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_cons, List.all_nil, Bool.and_true] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hax0, hsp0⟩, hcs0⟩, hm0⟩, ⟨⟨⟨hax1, hsp1⟩, hcs1⟩, hm1⟩⟩, hR⟩, hax2⟩, hax3⟩, hax4⟩, hcx4⟩ := hok
  obtain ⟨⟨⟨⟨⟨⟨hdx2, hdi2⟩, hsi2⟩, hsp2⟩, hcs2⟩, hm2⟩, ⟨⟨⟨⟨⟨⟨hdx3, hdi3⟩, hsi3⟩, hsp3⟩, hcs3⟩, hm3⟩,
    ⟨⟨⟨⟨⟨hdx4, hdi4⟩, hsi4⟩, hsp4⟩, hcs4⟩, hm4⟩⟩⟩ := hR
  have hz : ∀ b : Bool, (SBool.cmp .eq .W64 (.bin .and .W64 (.reg .rdx) (.reg .rdx)) (.lit 0)).eval
      (Env.ofMachine m [(rspOf m, 8)] (fun _ => 0) 0) = b → decide (cOf m = 0) = b :=
    fun b hb => (zero_test (cOf m)).symm.trans hb
  have hodd : ∀ b : Bool, (SBool.not (SBool.cmp .eq .W8 (.bin .and .W8 (.reg .rdx) (.lit 1)) (.lit 0))).eval
      (Env.ofMachine m [(rspOf m, 8)] (fun _ => 0) 0) = b → decide ((cOf m).toNat % 2 = 1) = b :=
    fun b hb => (odd_test (cOf m)).symm.trans hb
  have hmo : ∀ b : Bool, (SBool.not (SBool.cmp .ult .W64 m1S (.reg .rsi))).eval
      (Env.ofMachine m [(rspOf m,
        8)] (fun _ => 0) 0) = b → (cOf m ≠ 0 → (!decide ((cOf m).toNat - 1 < lenOf m)) = b) := by
    intro b hb hc
    have h : (!(CmpOp.apply .ult .W64 (BinOp.apply .add .W64 (cOf m) (BitVec.ofNat 64 18446744073709551615))
      (m.regs.get64 .rsi))) = b := hb
    rw [ult_test, m1_eq, m1_toNat hc] at h
    exact h
  have hcc : ∀ b : Bool, (SBool.not (SBool.cmp .ult .W64 (.reg .rdx) (.reg .rsi))).eval
      (Env.ofMachine m [(rspOf m, 8)] (fun _ => 0) 0) = b → (!decide ((cOf m).toNat < lenOf m)) = b :=
    fun b hb => (ult_test _ _).symm.trans hb
  have hm1v : m1S.eval (Env.ofMachine m [(rspOf m, 8)] (fun _ => 0) 0) = cOf m - 1 := m1_eq (cOf m)
  refine walk_thenW hp wA hwf (by walk_ret)
    (allWithin_cov wA wA_nil nofun) rfl hm ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ ?_,
    fun st' ⟨hm', hc, hpc'⟩ => .done _ ?_, fun ⟨d, pc⟩ ⟨hm', hc, hpc'⟩ => ?_, fun ⟨d, pc⟩ ⟨hm', hc, hpc'⟩ => ?_,
    fun ⟨d, pc⟩ ⟨hm', hc, hpc'⟩ => ?_, fun ⟨d, pc⟩ ⟨hm', hc, hpc'⟩ => ?_, trivial⟩
  · -- `c = 0`.
    have h0 : cOf m = 0 := by simpa using hz _ hc.1
    refine ret_of hpre hwf hm' (r := 0) rfl hF0 hsp0 hcs0 hm0 hpc' ?_
    rw [hm'.regs .rax _ hax0]
    simp only [xAt, h0, ↓reduceIte]
    rfl
  · -- `c` odd, both reads past the end.
    have hc0 : cOf m ≠ 0 := by simpa using hz _ hc.2.2.2.1
    have ho : (cOf m).toNat % 2 = 1 := by simpa using hodd _ hc.2.2.1
    have hge1 : ¬(cOf m).toNat - 1 < lenOf m := by simpa using hmo _ hc.2.1 hc0
    have hge : ¬(cOf m).toNat < lenOf m := by simpa using hcc _ hc.1
    refine ret_of hpre hwf hm' (r := 0) rfl hF0 hsp1 hcs1 hm1 hpc' ?_
    rw [hm'.regs .rax _ hax1, xAt_odd hc0 ho, hAt_out hge1, hAt_out hge]
    rfl
  · -- `c` odd, `h[c - 1]` past the end, `h[c]` read.
    have hc0 : cOf m ≠ 0 := by simpa using hz _ hc.2.2.2.1
    have ho : (cOf m).toNat % 2 = 1 := by simpa using hodd _ hc.2.2.1
    have hge1 : ¬(cOf m).toNat - 1 < lenOf m := by simpa using hmo _ hc.2.1 hc0
    have hlt : (cOf m).toNat < lenOf m := by simpa using hcc _ hc.1
    simp only [Stop.Ok] at hpc'
    subst hpc'
    refine at57W hp hpre ⟨d, _⟩ rfl (fix_of hF0 hm' hwf hdi2 hsi2 hsp2 rfl hcs2 hm2) (hm'.regs .rdx _ hdx2) hlt ?_
    show _ = d.regs.get64 .rax ^^^ _
    rw [hm'.regs .rax _ hax2, xAt_odd hc0 ho, hAt_out hge1]
    rfl
  · -- `c` odd, `h[c - 1]` read.
    have hc0 : cOf m ≠ 0 := by simpa using hz _ hc.2.2.1
    have ho : (cOf m).toNat % 2 = 1 := by simpa using hodd _ hc.2.1
    have hlt : (cOf m).toNat - 1 < lenOf m := by simpa using hmo _ hc.1 hc0
    simp only [Stop.Ok] at hpc'
    subst hpc'
    exact odd17W hp hpre ⟨d, _⟩ rfl (fix_of hF0 hm' hwf hdi3 hsi3 hsp3 rfl hcs3 hm3) (hm'.regs .rdx _ hdx3) hc0 ho hlt
  · -- `c` even, `h[c - 1]` past the end.
    have hc0 : cOf m ≠ 0 := by simpa using hz _ hc.2.2.1
    have ho : ¬(cOf m).toNat % 2 = 1 := by simpa using hodd _ hc.2.1
    have hge : ¬(cOf m).toNat - 1 < lenOf m := by simpa using hmo _ hc.1 hc0
    simp only [Stop.Ok] at hpc'
    subst hpc'
    exact even21W hp hpre ⟨d, _⟩ rfl (fix_of hF0 hm' hwf hdi4 hsi4 hsp4 rfl hcs4 hm4) (hm'.regs .rdx _ hdx4)
      ((hm'.regs .rax _ hax4).trans hm1v) (hm'.regs .rcx _ hcx4) hc0 ho hge
  · -- `c` even, `h[c - 1]` read.
    have hc0 : cOf m ≠ 0 := by simpa using hz _ hc.2.2.1
    have ho : ¬(cOf m).toNat % 2 = 1 := by simpa using hodd _ hc.2.1
    have hlt : (cOf m).toNat - 1 < lenOf m := by simpa using hmo _ hc.1 hc0
    simp only [Stop.Ok] at hpc'
    subst hpc'
    exact even8W hp hpre ⟨d, _⟩ rfl (fix_of hF0 hm' hwf hdi3 hsi3 hsp3 rfl hcs3 hm3) (hm'.regs .rdx _ hdx3)
      ((hm'.regs .rax _ hax3).trans hm1v) hc0 ho hlt

end

end

end X86.Pilot.XmulXAt
