module

public import X86.Cfg.PoolRelWkEnd
public import X86.Cfg.PoolRelWkTask

/-!
# A worker's task end, the site lemma

`site_wTaskEnd`: the busy worker's task over `s..e` ends (`TileEndR`): the range done, the worker back at the drain's
load of `counter` (55, its site at once) with the callee-saved registers, DF and the FS base the task kept
(`CtxOk.fam`, `TileEndR`), its return address the one its stack holds (the task's entry agrees with memory on its
private bytes).
-/

namespace X86.Conc.Rel

open Std X86.End X86.Conc.Pool X86.Conc.SitesW

@[expose] public section

theorem slot_eq {r : BitVec 64} {S j : Nat} :
    r - BitVec.ofNat 64 S + BitVec.ofNat 64 (S + j) = r + BitVec.ofNat 64 j := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

theorem slot_in {r : BitVec 64} {S j : Nat} (hj : j < 8) :
    InRange (r - BitVec.ofNat 64 S) (S + 8) (r + BitVec.ofNat 64 j) := by
  rw [← slot_eq (S := S)]
  unfold InRange
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
  have := Nat.mod_le (S + j) (2 ^ 64)
  omega

variable [Host]

/-- **A worker's task end.** -/
theorem site_wTaskEnd {O : Oracle} {c : Ctx} (he : EnvOk c.toEnv O) (hc : CtxOk c) {U : BitVec 64 → Prop}
    {x : DState} {ps : PS} {a : Aux} {f : Nat → Option Run} (hinv : Inv c.F.n c.T ps) (h : RelP c x ps a f)
    {k : Nat} {d : WkD} {w : Wk} {s e : Nat} (hd : a.ws[k]? = some d) (hw : ps.ws[k]? = some w)
    (hph : w.ph = .task s e) (hbj : x.2 d.tid = true) {m2 : Nat} :
    athreadStepR O c.errno c.F c.m0 U x d.tid fun y ↦ ∃ m' f', I c y m' f' ∧ ltM m' (μ c.F.n c.T ps, m2) := by
  intro t ht _
  refine ⟨fun _ ↦ ?_, fun hb ↦ absurd (hbj.symm.trans hb) (by decide),
    fun hb ↦ absurd (hbj.symm.trans hb) (by decide)⟩
  obtain ⟨t0, ht0, hs0, -, hr2⟩ := h.wk k d w hd hw
  rw [ht] at ht0
  cases ht0
  obtain ⟨-, hg⟩ := hr2 hbj
  rw [hph] at hg hs0
  obtain ⟨hpc, hret, hB, hdr, hrdi, hrsi, hrdx⟩ := hg
  have hdm : d ∈ a.ws := List.mem_of_getElem? hd
  have hwok := hinv.wok w (List.mem_of_getElem? hw)
  obtain ⟨hpo, -⟩ := WOk.of_work hwok (by rw [hph]; rfl)
  have hpend : (s, e) ∈ Pool.pend ps := by
    unfold Pool.pend
    exact List.mem_append_right _ (List.mem_filterMap.mpr ⟨w, List.mem_of_getElem? hw, by rw [hph]; rfl⟩)
  have hse := (hinv.cover hpo).1 (s, e) (List.mem_append_right _ hpend)
  have hen : e ≤ c.F.n := Nat.le_trans hse.2 (Nat.min_le_right _ _)
  have hnT := hc.nT
  obtain ⟨hal, hstk, hsp8, hapart⟩ := h.wStk d hdm
  have hS := hc.stk
  have hs : sOf t.cpu = s := by
    show (t.cpu.regs.get64 .rsi).toNat = s
    have : t.cpu.regs.get64 .rsi = BitVec.ofNat 64 s := hrsi
    have h64 : s < 2 ^ 64 := by omega
    rw [this, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt h64
  have hes : eOf t.cpu = e := by
    show (t.cpu.regs.get64 .rdx).toNat = e
    have : t.cpu.regs.get64 .rdx = BitVec.ofNat 64 e := hrdx
    have h64 : e < 2 ^ 64 := by omega
    rw [this, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt h64
  have hrsp : rspOf t.cpu = d.sp - BitVec.ofNat 64 80 := hB.rsp
  have hwin : ∀ p, InRange (stackWin c.F.stack t.cpu) (c.F.stack + 8) p → wRegion c.toEnv d p := fun p hp ↦
    .inl (win_in (o := 80) (S := c.F.stack) (stk := c.stk) (by omega) (by omega) hstk (by rw [← hrsp]; exact hp))
  have hpr : ∀ p, privOf c.F c.m0 t.cpu p ↔
      c.F.out s e c.m0 p ∨ InRange (stackWin c.F.stack t.cpu) (c.F.stack + 8) p := fun p ↦ by
    unfold privOf; rw [hs, hes]
  intro m1 m1' c' hm1 hview hvm hpost hrsp' hdomm hdom2 hkeep hc' hfs σ' g' hthr hlive hmem1 hmem2 hmemE hdirty
    hown hnew
  rw [hs, hes] at hview hpost
  have hm1r : m1.regs = t.cpu.regs := by have := congrArg MachineData.regs hm1; exact this.symm
  have hm1d : m1.df = t.cpu.df := by have := congrArg MachineData.df hm1; exact this.symm
  have hc'r : c'.regs = m1'.regs := by have e := congrArg MachineData.regs hc'; exact e
  have hc'd : c'.df = m1'.df := by have e := congrArg MachineData.df hc'; exact e
  obtain ⟨hsave, hdf⟩ := hc.fam s e m1 m1' hpost
  have hcs : ∀ r, calleeSaved r = true → c'.regs.get64 r = t.cpu.regs.get64 r := fun r hr ↦ by
    rw [hc'r, hsave r hr, hm1r]
  -- the return address
  have hretEq : retOf m1 = retOf (locOf x.1.1 x.1.2 d.tid t).data := by
    unfold retOf
    have hr1 : rspOf m1 = rspOf t.cpu := by unfold rspOf; rw [hm1r]
    have : Mem.loadInt m1.dmem (rspOf m1) 8 = Mem.loadInt (locOf x.1.1 x.1.2 d.tid t).data.dmem (rspOf t.cpu) 8 := by
      rw [hr1]
      refine loadInt_congr' fun j hj ↦ ?_
      have hin : InRange (stackWin c.F.stack t.cpu) (c.F.stack + 8) (rspOf t.cpu + BitVec.ofNat 64 j) := slot_in hj
      have hm : (m1.dmem.get? (rspOf t.cpu + BitVec.ofNat 64 j)).isSome := by
        have := hview.stack.2.2 (c.F.stack + j) (by omega)
        rw [hr1, slot_eq] at this
        exact this
      rw [hvm _ ((hpr _).mpr (.inr hin)) hm]
      show _ = (restrictTo x.1.1.mem (ownOf x.1.2 d.tid)).get? _
      rw [rget_of (h.ghost.wk d hdm _ (hwin _ hin))]
    rw [this]
    rfl
  have hret55 : retOf m1 = wA c.toEnv 55 := hretEq.trans hret
  have hsp : c'.regs.get64 .rsp = d.sp - BitVec.ofNat 64 72 := by
    have e1 : c'.regs.get64 .rsp = rspOf m1' := by rw [hc'r]; rfl
    have e2 : rspOf m1 = rspOf t.cpu := by unfold rspOf; rw [hm1r]
    rw [e1, hrsp', e2, hrsp]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  have hfs' : c'.regs.fsBase.toBitVec = d.fs := by rw [hfs]; exact hB.fs
  -- `IN_TASK` kept
  have hfs0 : t.cpu.regs.fsBase.toBitVec = d.fs := hB.fs
  have hIT : wRegion c.toEnv d (inTaskOf d.fs) := .inr (he.itIn d.fs)
  have hITo : x.1.2.own (inTaskOf d.fs) = .thread d.tid := h.ghost.wk d hdm _ hIT
  have hITm : (x.1.1.mem.get? (inTaskOf d.fs)).isSome := by
    cases hm : x.1.1.mem.get? (inTaskOf d.fs) with
    | some _ => rfl
    | none => have := h.ghost.free _ hm; rw [hITo] at this; cases this
  have hITp : ¬ privOf c.F c.m0 t.cpu (inTaskOf d.fs) := fun hp ↦ by
    rcases (hpr _).mp hp with ho | hwn
    · exact (h.wOut _ (.inr ⟨d, hdm, hIT⟩)).2 (hc.sub _ _ _ hse.1 hen ho)
    · exact hapart _ (win_in (o := 80) (S := c.F.stack) (stk := c.stk) (by omega) (by omega) hstk
        (by rw [← hrsp]; exact hwn)) (he.itIn d.fs)
  have hITσ : σ'.mem.get? (inTaskOf d.fs) = x.1.1.mem.get? (inTaskOf d.fs) := by
    refine hmem2 _ (fun hc0 ↦ ?_) fun hE ↦ he.errIT _ _ hE (by rw [show t.fs = d.fs from hfs0])
    rcases hc0 with ⟨h1, -⟩ | ⟨h1, h2⟩
    · exact hITp h1
    · rcases hdom2 _ h2 with h3 | h3
      · rw [h1] at h3; cases h3
      · rw [h3] at hITm; cases hITm
  have hITg : g'.own (inTaskOf d.fs) = .thread d.tid := by
    by_cases he' : g'.own (inTaskOf d.fs) = x.1.2.own (inTaskOf d.fs)
    · rw [he', hITo]
    · have := (hown _ he').2.2.1; rw [this] at hITm; cases hITm
  have hdepth : wDepth c.toEnv (retOf m1) 72 := .inr (.inr (.inr (.inr (.inl ⟨55, by decide, hret55, rfl⟩))))
  refine I_act hinv (act_wk hw (w' := ⟨.observe, w.cur⟩) (s' := { ps with done := ps.done ++ [(s, e)] })
    (by unfold wNext; rw [hph]; exact ⟨rfl, rfl⟩))
    (h.wEnd hc hinv hd hw hph ht hpr hwin he.errIn he.errIT hfs0 hview hpost hdomm hdom2
      (t' := { t with cpu := c', pc := retOf m1 }) hthr rfl hlive hmem1 hmem2 hmemE hdirty hown
      hvm hnew
      (by rw [hs0]; simp [wStatus]) ⟨hfs', 72, hdepth, hsp⟩ ?_)
  refine ⟨⟨hsp, hfs', by show c'.df = false; rw [hc'd, hdf, hm1d]; exact hB.df, ?_,
    (hcs .r15 rfl).trans hB.r15, (hcs .rbx rfl).trans hB.rbx⟩, .inl ⟨rfl, hret55, ?_⟩⟩
  · refine inTaskIs_keep hB.inTask hfs (fun _ ↦ ?_) (fun _ ↦ ?_)
    · rw [hfs0]; exact hITg
    · rw [hfs0]; exact hITσ
  · exact ⟨(hcs .r12 rfl).trans hdr.1, (hcs .r14 rfl).trans hdr.2.1, (hcs .r13 rfl).trans hdr.2.2.1,
      (hcs .rbp rfl).trans hdr.2.2.2⟩

end

end X86.Conc.Rel
