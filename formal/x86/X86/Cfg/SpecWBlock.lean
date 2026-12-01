module

public import X86.Pilot.Block
public import X86.Cfg.SpecWKit

/-!
# `stable_parallel::block`, every step's writes confined: it writes nothing

The pilot's `tail` and `spec` over `wstep (Wt m)`, `Wt m` empty: no walk writes (`allWithin` on each walk with no
range), nor does a `DIV`.
-/

namespace X86.Pilot.Block

open X86.Sym X86.Code.F.Stable_parallel_block_433b8b13

@[expose] public section

/-- What every step may write: nothing. -/
abbrev Wt (_ : MachineData) : BitVec 64 → Prop := fun _ => False

theorem wA_nil : allWithin (run code jumps [11, 16] 0 SB) [] = true := by decide +kernel
theorem wB_nil : allWithin (run code jumps [18] 12
    ((divState .W64 .rcx (leafState (run code jumps [11, 16] 0 SB) 2 SB)).getD SB)) [] = true := by decide +kernel
theorem wC_nil : allWithin (run code jumps [18] 17
    ((divState .W32 .rcx (leafState (run code jumps [11, 16] 0 SB) 1 SB)).getD SB)) [] = true := by decide +kernel
theorem wM_nil : allWithin (run code jumps [27, 34] 18 SB) [] = true := by decide +kernel
theorem wD_nil : allWithin (run code jumps [] 28
    ((divState .W64 .rcx (leafState (run code jumps [27, 34] 18 SB) 1 SB)).getD SB)) [] = true := by decide +kernel
theorem wE_nil : allWithin (run code jumps [] 35
    ((divState .W32 .rcx (leafState (run code jumps [27, 34] 18 SB) 0 SB)).getD SB)) [] = true := by decide +kernel

section
variable [XHostV]

/-- **The second bound**: from directive 18, its `DIV`, the return. -/
theorem tailW {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) (st : MachineState) (hA : At18 k m st) :
    Eventually (wstep (Wt m)) (fun st' => st'.pc = retOf m ∧ rspOf st'.data = rspOf m + 8#64 ∧ Post m st'.data)
      st := by
  obtain ⟨hk0, hmap, hnw⟩ := hpre
  have hmap' : Mapped st.data.dmem (rspOf m) 8 := by rw [hA.dmem]; exact hmap
  let E := Env.ofMachine st.data [(rspOf m, 8)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨hmap', hnw⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E SB st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hA.rsp.trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm, trivial⟩ trivial
      trivial trivial
  have hok := wM_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨hax1, hdx1⟩, hax0⟩, hdx0⟩, hcx0⟩, hcx1⟩ := hok
  have hfin : ∀ (S : SState) (st' : MachineState), Match E S st'.data → S.reg .rax = some (.reg .r8) →
      S.reg .rsp = some (.ptr 0 8) → csOk S = true → S.mem = [] → st'.pc = Int64.ofBitVec ((Sym.load 0 0 8).eval E) →
      st'.data.regs.get64 .rdx = m.regs.get64 .rsi * (m.regs.get64 .rdi + 1) / m.regs.get64 .rdx →
      st'.pc = retOf m ∧ rspOf st'.data = rspOf m + 8#64 ∧ Post m st'.data := by
    intro S st' hm' hax hsp hcs hmem hpc' hdx
    have hd : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf hmem
    refine ⟨?_, ?_, (hm'.regs .rax _ hax).trans hA.r8, hdx, hd.trans hA.dmem,
      fun r hr => (hm'.calleeSaved hcs r hr).trans (hA.cs r hr), hd ▸ hA.dmem ▸ Kept.refl _, hm'.df.trans hA.df⟩
    · rw [hpc', show (Sym.load 0 0 8).eval E = E.load 0 0 8 from rfl,
        load_eq (m := st.data) (R := [(rspOf m, 8)]) (r := 0) rfl hmap' (by decide), BitVec.add_zero,
        hA.dmem, ← hA.rsp]
      rw [hA.rsp]
      rfl
    · rw [show rspOf st'.data = _ from hm'.regs .rsp _ hsp,
        show (Sym.ptr 0 8).eval E = rspOf m + BitVec.ofNat 64 8 from eval_ptr rfl 8]
  have hy0 : (m.regs.get64 .rdx).toNat ≠ 0 := fun h => hk0 (BitVec.eq_of_toNat_eq (by rw [h]; rfl))
  have hreg : ∀ x : BitVec 64, x = p2S.eval E → x = m.regs.get64 .rsi * (m.regs.get64 .rdi + 1) := by
    intro x hx
    rw [hx]
    show st.data.regs.get64 .rsi * (st.data.regs.get64 .rdi + BitVec.ofNat 64 1) = _
    rw [hA.rsi, hA.rdi]
    rfl
  have hcov := allWithin_cov (env := E) (W := Wt m) wM wM_nil nofun
  refine walk_thenW hp wM hwf (by walk_ret) hcov hA.pc hm ⟨fun ⟨d1, pc1⟩ ⟨hm1, hc1, hpc1⟩ => ?_,
    fun ⟨d1, pc1⟩ ⟨hm1, hc1, hpc1⟩ => ?_, trivial⟩
  · -- Both below `2 ^ 32`: `DIV` at 32 bits.
    have h1 : (fitS p2S (.reg .rcx)).eval E = true := hc1.1
    simp only [fitS, SBool.eval, CmpOp.apply, low_W64, beq_iff_eq, Sym.eval] at h1
    obtain ⟨hx, hy⟩ := lt32 h1
    have hy' : (m.regs.get64 .rdx).toNat < 2 ^ 32 := by rw [← hA.rcx]; exact hy
    obtain ⟨S', hS'⟩ := Option.isSome_iff_exists.mp wM_d32
    simp only [Stop.Ok] at hpc1
    subst hpc1
    have hdp : (divD .W32 .rcx :: code.drop 35).IsInfixAt Host.prog (k + 34) :=
      List.IsInfixAt.trans (show (divD .W32 .rcx :: code.drop 35).IsInfixAt code 34 from ⟨[], by rfl⟩) hp.1
        (List.cons_ne_nil _ _)
    have hcx : d1.regs.get64 .rcx = m.regs.get64 .rdx := (hm1.regs .rcx _ hcx0).trans hA.rcx
    refine Eventually.bindW (div_okW rfl hdp hwf hm1 hS' ?_ ?_ hcov.1) fun st2 ⟨hm2, hpc2⟩ => ?_
    · rw [hm1.getR (show wM.S0.getR (.low .rdx .W32) = some (.lit 0) from hdx0)]
      rfl
    · rw [get_low, hcx]
      simp only [low, BitVec.toNat_setWidth, Width.bits]
      omega
    have hst : (divState .W32 .rcx (leafState (run code jumps [27, 34] 18 SB) 0 SB)).getD SB = S' := by
      rw [lM0, hS']
      rfl
    have hok := wE_ok
    simp only [Bool.and_eq_true, beq_iff_eq] at hok
    obtain ⟨⟨⟨⟨hax, hdx⟩, hsp⟩, hcs⟩, hmem⟩ := hok
    refine walk_thenW hp wE hwf (by walk_ret)
        (allWithin_cov wE wE_nil nofun) hpc2 (hst ▸ hm2) ⟨fun st3 ⟨hm3, _, hpc3⟩ => .done _
      (hfin _ st3 hm3 hax hsp hcs hmem hpc3 ?_), trivial⟩
    rw [hm3.regs .rdx _ hdx]
    show BinOp.apply .udiv .W32 (UnOp.apply .trunc .W32 (p2S.eval E)) (E.regs .rcx) = _
    simp only [BinOp.apply, UnOp.apply, low_ext]
    rw [div32 hx hy, hreg _ rfl]
    show _ / st.data.regs.get64 .rcx = _
    rw [hA.rcx]
  · -- `DIV` at 64 bits.
    obtain ⟨S', hS'⟩ := Option.isSome_iff_exists.mp wM_d64
    simp only [Stop.Ok] at hpc1
    subst hpc1
    have hdp : (divD .W64 .rcx :: code.drop 28).IsInfixAt Host.prog (k + 27) :=
      List.IsInfixAt.trans (show (divD .W64 .rcx :: code.drop 28).IsInfixAt code 27 from ⟨[], by rfl⟩) hp.1
        (List.cons_ne_nil _ _)
    have hcx : d1.regs.get64 .rcx = m.regs.get64 .rdx := (hm1.regs .rcx _ hcx1).trans hA.rcx
    refine Eventually.bindW (div_okW rfl hdp hwf hm1 hS' ?_ ?_ hcov.2.1) fun st2 ⟨hm2, hpc2⟩ => ?_
    · rw [hm1.getR (show wM.S1.getR (.low .rdx .W64) = some (.lit 0) from hdx1)]
      rfl
    · rw [get_low, hcx, low_W64]
      exact hy0
    have hst : (divState .W64 .rcx (leafState (run code jumps [27, 34] 18 SB) 1 SB)).getD SB = S' := by
      rw [lM1, hS']
      rfl
    have hok := wD_ok
    simp only [Bool.and_eq_true, beq_iff_eq] at hok
    obtain ⟨⟨⟨⟨hax, hdx⟩, hsp⟩, hcs⟩, hmem⟩ := hok
    refine walk_thenW hp wD hwf (by walk_ret)
        (allWithin_cov wD wD_nil nofun) hpc2 (hst ▸ hm2) ⟨fun st3 ⟨hm3, _, hpc3⟩ => .done _
      (hfin _ st3 hm3 hax hsp hcs hmem hpc3 ?_), trivial⟩
    rw [hm3.regs .rdx _ hdx]
    show BinOp.apply .udiv .W64 (p2S.eval E) (E.regs .rcx) = _
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [hreg _ rfl]
    show _ / st.data.regs.get64 .rcx = _
    rw [hA.rcx]

/-- **The contract**: placed anywhere, `block` returns `b * n / blocks` and `(b + 1) * n / blocks`. -/
theorem specW {k : Nat} (hp : Placed code k) : SpecW (Host.addrOf k) Pre Wt Post := by
  intro m hpre
  obtain ⟨hk0, hmap, hnw⟩ := hpre
  let E := Env.ofMachine m [(rspOf m, 8)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨hmap, hnw⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E SB m :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm, trivial⟩ trivial trivial trivial
  have hy0 : (m.regs.get64 .rdx).toNat ≠ 0 := fun h => hk0 (BitVec.eq_of_toNat_eq (by rw [h]; rfl))
  have hok := wA_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨hax, hcx⟩, hdx⟩, hsp⟩, hcs⟩, hmem⟩ := hok
  have h18 : ∀ (S : SState) (st2 : MachineState), Match E S st2.data → S.reg .rcx = some (.reg .rdx) →
      S.reg .rdi = some (.reg .rdi) → S.reg .rsi = some (.reg .rsi) → S.reg .rsp = some (.ptr 0 0) → csOk S = true →
      S.mem = [] → st2.pc = Host.addrOf (k + 18) →
      st2.data.regs.get64 .r8 = m.regs.get64 .rsi * m.regs.get64 .rdi / m.regs.get64 .rdx →
      Eventually (wstep (Wt m))
        (fun st' => st'.pc = retOf m ∧ rspOf st'.data = rspOf m + 8#64 ∧ Post m st'.data) st2 :=
    fun S st2 hm2 h2cx h2di h2si h2sp h2cs h2mem hpc2 hr8 => tailW hp ⟨hk0, hmap, hnw⟩ st2
      ⟨hpc2, (hm2.regs .rsp _ h2sp).trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)), hm2.regs .rcx _ h2cx,
        hm2.regs .rdi _ h2di, hm2.regs .rsi _ h2si, hr8, hm2.calleeSaved h2cs, Match.dmem_eq hm2 hwf h2mem, hm2.df⟩
  have hp1 : p1S.eval E = m.regs.get64 .rsi * m.regs.get64 .rdi := rfl
  refine walk_thenW hp wA hwf (by walk_ret)
    (allWithin_cov wA wA_nil nofun) rfl hm ⟨fun st1 ⟨_, hc1, _⟩ => ?_, fun ⟨d1, pc1⟩ ⟨hm1, hc1, hpc1⟩ => ?_,
    fun ⟨d1, pc1⟩ ⟨hm1, hc1, hpc1⟩ => ?_, trivial⟩
  · -- A zero `blocks`: the trap, which the precondition excludes.
    have h1 : (SBool.cmp .eq .W64 (.bin .and .W64 (.reg .rdx) (.reg .rdx)) (.lit 0)).eval E = true := hc1.1
    simp only [SBool.eval, CmpOp.apply, low_W64, beq_iff_eq, Sym.eval, BinOp.apply, ext_W64, BitVec.and_self] at h1
    exact absurd h1 hk0
  · -- Both below `2 ^ 32`: `DIV` at 32 bits.
    have h1 : (fitS p1S (.reg .rdx)).eval E = true := hc1.1
    simp only [fitS, SBool.eval, CmpOp.apply, low_W64, beq_iff_eq, Sym.eval] at h1
    obtain ⟨hx, hy⟩ := lt32 h1
    obtain ⟨S', hS'⟩ := Option.isSome_iff_exists.mp wA_d32
    simp only [Stop.Ok] at hpc1
    subst hpc1
    have hdp : (divD .W32 .rcx :: code.drop 17).IsInfixAt Host.prog (k + 16) :=
      List.IsInfixAt.trans (show (divD .W32 .rcx :: code.drop 17).IsInfixAt code 16 from ⟨[], by rfl⟩) hp.1
        (List.cons_ne_nil _ _)
    have hcx1 : d1.regs.get64 .rcx = m.regs.get64 .rdx := hm1.regs .rcx _ hcx
    refine Eventually.bindW (div_okW rfl hdp hwf hm1 hS' ?_ ?_ (written_none hmem)) fun st2 ⟨hm2, hpc2⟩ => ?_
    · rw [hm1.getR (show wA.S1.getR (.low .rdx .W32) = some (.lit 0) from hdx)]
      rfl
    · rw [get_low, hcx1]
      simp only [low, BitVec.toNat_setWidth, Width.bits]
      have hy' : (m.regs.get64 .rdx).toNat < 2 ^ 32 := hy
      omega
    have hst : (divState .W32 .rcx (leafState (run code jumps [11, 16] 0 SB) 1 SB)).getD SB = S' := by
      rw [lA1, hS']
      rfl
    have hok := wC_ok
    simp only [Bool.and_eq_true, beq_iff_eq] at hok
    obtain ⟨⟨⟨⟨⟨⟨h8, h2cx⟩, h2di⟩, h2si⟩, h2sp⟩, h2cs⟩, h2mem⟩ := hok
    refine walk_thenW hp wC hwf (by walk_ret)
        (allWithin_cov wC wC_nil nofun) hpc2 (hst ▸ hm2) ⟨fun st3 ⟨hm3, _, hpc3⟩ =>
      h18 _ st3 hm3 h2cx h2di h2si h2sp h2cs h2mem hpc3 ?_, trivial⟩
    rw [hm3.regs .r8 _ h8]
    show BinOp.apply .udiv .W32 (p1S.eval E) (E.regs .rdx) = _
    simp only [BinOp.apply]
    rw [div32 hx hy, hp1]
    rfl
  · -- `DIV` at 64 bits.
    obtain ⟨S', hS'⟩ := Option.isSome_iff_exists.mp wA_d64
    simp only [Stop.Ok] at hpc1
    subst hpc1
    have hdp : (divD .W64 .rcx :: code.drop 12).IsInfixAt Host.prog (k + 11) :=
      List.IsInfixAt.trans (show (divD .W64 .rcx :: code.drop 12).IsInfixAt code 11 from ⟨[], by rfl⟩) hp.1
        (List.cons_ne_nil _ _)
    have hcx1 : d1.regs.get64 .rcx = m.regs.get64 .rdx := hm1.regs .rcx _ hcx
    refine Eventually.bindW (div_okW rfl hdp hwf hm1 hS' ?_ ?_ (written_none hmem)) fun st2 ⟨hm2, hpc2⟩ => ?_
    · rw [hm1.getR (show wA.S1.getR (.low .rdx .W64) = some (.lit 0) from hdx)]
      rfl
    · rw [get_low, hcx1, low_W64]
      exact hy0
    have hst : (divState .W64 .rcx (leafState (run code jumps [11, 16] 0 SB) 2 SB)).getD SB = S' := by
      rw [lA2, hS']
      rfl
    have hok := wB_ok
    simp only [Bool.and_eq_true, beq_iff_eq] at hok
    obtain ⟨⟨⟨⟨⟨⟨h8, h2cx⟩, h2di⟩, h2si⟩, h2sp⟩, h2cs⟩, h2mem⟩ := hok
    refine walk_thenW hp wB hwf (by walk_ret)
        (allWithin_cov wB wB_nil nofun) hpc2 (hst ▸ hm2) ⟨fun st3 ⟨hm3, _, hpc3⟩ =>
      h18 _ st3 hm3 h2cx h2di h2si h2sp h2cs h2mem hpc3 ?_, trivial⟩
    rw [hm3.regs .r8 _ h8]
    show BinOp.apply .udiv .W64 (p1S.eval E) (E.regs .rdx) = _
    simp only [BinOp.apply, low_W64, ext_W64]
    rfl

end

end

end X86.Pilot.Block
