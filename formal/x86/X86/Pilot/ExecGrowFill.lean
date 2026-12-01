module

public import X86.Pilot.ExecGrowMalloc
public meta import X86.Code.F.Grow_f4b3744c
public meta import X86.Sym

/-!
# `cpu::execute::Mem::grow`: the fill

One turn writes cell `t` of the fresh page (24 zero bytes, `wF`); the loop runs the 65536 cells (`fill`).
-/

namespace X86.Pilot.ExecGrow

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.ExecPages
  X86.Pilot.ExecGrowWalks X86.Code.F.Grow_f4b3744c

@[expose] public section

variable [AllocModel] [XHostV]

omit [AllocModel] [XHostV] in
theorem rcx24 (t : Nat) :
    BinOp.apply .add .W64 (BitVec.ofNat 64 24) (BitVec.ofNat 64 (24 * t)) = BitVec.ofNat 64 (24 * (t + 1)) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [show 24 * (t + 1) = 24 + 24 * t by omega, BitVec.ofNat_add]

omit [AllocModel] [XHostV] in
theorem eq_cond {t : Nat} (ht : t < 65536) :
    CmpOp.apply .eq .W64 (BitVec.ofNat 64 (24 * (t + 1))) (BitVec.ofNat 64 1572864) = true ↔ t + 1 = 65536 := by
  simp only [CmpOp.apply, low_W64, beq_iff_eq]
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat] at this
    omega
  · intro h
    rw [h]

/-- **One fill turn**: cell `t` written, the next head or the fill done. -/
theorem fillTurn {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {h : DataMem} {p : BitVec 64}
    {t : Nat} {st : MachineState} (hpc : st.pc = Host.addrOf (k + 23)) (hF : Fl m h p t st.data) (ht : t < 65536) :
    Eventually (stepX) (fun st' => (st'.pc = Host.addrOf (k + 23) ∧ Fl m h p (t + 1) st'.data ∧
      t + 1 < 65536) ∨ (st'.pc = Host.addrOf (k + 29) ∧ Fl m h p 65536 st'.data)) st := by
  obtain ⟨hF0, hW, h0, w0, mN, mW, wG, mG, b0, al, fw⟩ := geo hpre
  obtain ⟨hFm0, hFn⟩ := frameH hpre hF.hh
  have hFm : Mapped st.data.dmem (F m) 96 := hFm0.of_kept hF.kept
  have hal : (F m).toNat % 16 = 0 := by omega
  have pF : Apart p 1572864 (F m) 96 := apart_fresh hF.nw (by decide) (by decide) hF.fresh hFm0
  have pnw := hF.nw
  have pG := hF.pG
  unfold Apart at pF pG
  unfold NoWrap at pnw
  have hcM : Mapped st.data.dmem (p + BitVec.ofNat 64 (24 * t)) 24 :=
    mapped_sub hF.mp hF.nw (by rw [toNat_add_ofNat _ _ (by omega)]; omega)
      (by rw [toNat_add_ofNat _ _ (by omega)]; omega)
  have hcN : NoWrap (p + BitVec.ofNat 64 (24 * t)) 24 := by
    unfold NoWrap; rw [toNat_add_ofNat _ _ (by omega)]; omega
  have hcF : Apart (F m) 96 (p + BitVec.ofNat 64 (24 * t)) 24 := by
    unfold Apart; rw [toNat_add_ofNat _ _ (by omega)]; omega
  have hcv : (p + BitVec.ofNat 64 (24 * t)).toNat = p.toNat + 24 * t := toNat_add_ofNat _ _ (by omega)
  have hrsp := hF.fx.rsp
  have hrax := hF.rax
  have hrcx := hF.rcx
  let E := Env.ofMachine st.data [(F m, 96), (p + BitVec.ofNat 64 (24 * t), 24)] (fun _ => 0) 0
  have hwf : E.WF := by env_auto
  have hm : Match E SF st.data := by
    unfold SF
    refine Match.withVReg ?_ .mm0 ?_
    · match_auto [hrsp, hrax, hrcx]
    · rw [hF.mm0]; exact eval_zeroLanes.symm
  ok_split wF_ok with hcs hk hv hcx hsp hw16 hw8 hw0 hww hr
  have hfill := wF_fill
  have key : ∀ st' : MachineState, Match E wF.S0 st'.data → Fl m h p (t + 1) st'.data := fun st' hm' => by
    have hk' : Kept st.data.dmem st'.data.dmem := hm'.kept hwf
    have hf : SameOutside st.data.dmem st'.data.dmem (InRange (p + BitVec.ofNat 64 (24 * t) + BitVec.ofNat 64 0)
        (24 - 0)) := hm'.sameOutside_range hwf hww (r := 1) (sz := 24) rfl (hcN.mono (by decide)) (by decide)
    simp only [BitVec.add_zero, Nat.sub_zero] at hf
    have hcs' : ∀ q, calleeSaved q = true → reg st'.data q = reg st.data q := fun q hq => reg_cs hm' hcs hq
    have hFo : ∀ o, o + 8 ≤ 96 → ∀ i < 8, ¬InRange (p + BitVec.ofNat 64 (24 * t)) 24
        (F m + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := fun o ho i hi h => by
      rw [inRange_iff hcN, BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega),
        toNat_add_ofNat _ _ (by omega)] at h
      omega
    have hl : ∀ q, live st'.data.dmem q = live st.data.dmem q := live_eq hf fun i hi h => by
      rw [inRange_iff hcN, toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)] at h
      omega
    refine ⟨⟨by rw [hcs' _ rfl]; exact hF.fx.rbx, by rw [hcs' _ rfl]; exact hF.fx.r14,
      by rw [hcs' _ rfl]; exact hF.fx.rbp, by rw [hcs' _ rfl]; exact hF.fx.r12, by rw [hcs' _ rfl]; exact hF.fx.r13,
      (reg_of hm' hsp).trans ((eval_ptr rfl 16).trans rfl), ?_, hm'.df.trans hF.fx.df⟩,
      by rw [hcs' _ rfl]; exact hF.r15, hF.lt, hF.hh, (reg_all hm' hk (by simp)).trans hrax, ?_, by omega,
      by rw [hm'.vregs .mm0 _ hv]; exact eval_zeroLanes, ?_, hF.p0, hF.nw, hF.fresh, hF.mp.of_kept hk', hF.pG,
      by rw [hl]; exact hF.lp, fun q hq => by rw [hl]; exact hF.lq q hq, fun i hi => ?_, ?_, hF.kept.trans hk'⟩
    · exact hF.fx.words.keep hf fun q hq i hi => hFo q.1 (by
        simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl <;> simp) i hi
    · refine (reg_of hm' hcx).trans ?_
      show BinOp.apply .add .W64 (BitVec.ofNat 64 24) (reg st.data .rcx) = _
      rw [hrcx]
      exact rcx24 t
    · exact hF.loc.keep hf fun q hq i hi => hFo q.1 (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl <;> simp) i hi
    · rcases Nat.lt_or_ge i (24 * t) with hi' | hi'
      · rw [hf _ fun h => by
          rw [inRange_iff hcN, toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)] at h
          omega]
        exact hF.zero i hi'
      · have hj : i - 24 * t < 24 := by omega
        have e := hm'.mem 1 _ 24 rfl (i - 24 * t) hj
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 24 * t + (i - 24 * t) = i by omega] at e
        rw [e]
        have hw := List.all_eq_true.mp hfill (i - 24 * t) (List.mem_range.mpr hj)
        unfold memByte
        rcases hfw : findWrite 1 (i - 24 * t) wF.S0.mem with _ | ⟨v, t'⟩
        · rw [hfw] at hw; exact absurd hw (by decide)
        · rw [hfw] at hw
          simp only [Option.map_some, beq_iff_eq, Option.some.injEq] at hw
          subst hw
          simp [byteOf, Sym.eval]
    · refine (hF.ext.trans (Ext.of_same hf)).mono fun q hq hs => ?_
      rcases hq with hq | hq
      · exact hq
      · exfalso
        obtain ⟨hi', hq'⟩ := inRange_eq hq
        rw [← hq', BitVec.add_assoc, ← BitVec.ofNat_add, hF.fresh _ (by omega)] at hs
        exact absurd hs (by decide)
  have hrcx' : st.data.regs.get64 .rcx = BitVec.ofNat 64 (24 * t) := hrcx
  walk_leaves hp wF hwf hpc hm [hrcx', BitVec.toNat_add]
  · have h1 := hc
    simp only [CondsOk, AllOf, SBool.eval, Sym.eval, and_true] at h1
    simp +zetaDelta only [Env.ofMachine_regs, hrcx', rcx24] at h1
    have hne : t + 1 ≠ 65536 := fun e => by
      have := (eq_cond ht).mpr e
      rw [this] at h1
      exact absurd h1 (by decide)
    exact .done _ (.inl ⟨hpc', key st' hm', by omega⟩)
  · have ht1 : t + 1 = 65536 := by
      have h1 := hc
      simp only [CondsOk, AllOf, SBool.eval, Sym.eval, and_true] at h1
      simp +zetaDelta only [Env.ofMachine_regs, hrcx', rcx24] at h1
      exact (eq_cond ht).mp (by simpa using h1)
    rw [← ht1]
    exact .done _ (.inr ⟨hpc', key st' hm'⟩)

/-- **The fill**: from the head with no cell written to the fill done. -/
theorem fill {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {h : DataMem} {p : BitVec 64}
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + 23)) (hF : Fl m h p 0 st.data) :
    Eventually (stepX) (fun st' => st'.pc = Host.addrOf (k + 29) ∧ Fl m h p 65536 st'.data) st :=
  Sym.loop (fun n st => ∃ t, n = 65536 - t ∧ t < 65536 ∧ st.pc = Host.addrOf (k + 23) ∧ Fl m h p t st.data)
    (fun _ st ⟨t, hn, ht, hpc, hF⟩ => Eventually.mono (fillTurn hp hpre hpc hF ht) fun st' h' =>
      h'.elim (fun ⟨hpc', hF', ht'⟩ => .inr ⟨65536 - (t + 1), by omega, t + 1, rfl, ht', hpc', hF'⟩) .inl)
    ⟨0, rfl, by decide, hpc, hF⟩

end

end X86.Pilot.ExecGrow
