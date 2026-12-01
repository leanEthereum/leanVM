module

public import X86.Pilot.ExecAtDefs
public import X86.Pilot.ExecGrowDefs
public meta import X86.Code.F.At_69501356
public meta import X86.Sym

/-!
# Pilot: `cpu::execute::Mem::at`, a cell of the VM's memory, covered

`at(&mut self, c)`: the entry walk to `.LAt_69501356_2` when `c < used`, else `grow(c)` (its contract a hypothesis, discharged
in `ExecProgram`), then `index`.
-/

namespace X86.Pilot.ExecAt

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.ExecPages
  X86.Pilot.ExecAtWalks X86.Code.F.At_69501356

@[expose] public section

/-- `Mem::grow`. -/
def growL : Label := "_RNvMs6_NtNtCs6aX68PUoJQI_19stable_lean_vm_core3cpu7executeNtB5_3Mem4grow"

variable [AllocModel]

/-- A grown array is apart from data memory outside the old one. -/
theorem Grown.apart_new {d d' : DataMem} {M b : BitVec 64} {n : Nat} (hG : Grown d d' M) (hc : capAt d' M ≠ 0)
    (hn : 0 < n) (hb : Mapped d b n) (hout : ∀ i < n, ¬InArr d M (b + BitVec.ofNat 64 i)) :
    Apart (ptrAt d' M) (capAt d' M * 24) b n := by
  obtain ⟨-, -, -, o4, -, -⟩ := hG.pages.vec.own hc
  refine apart_of_out o4 (by omega) hn fun i hi hx => ?_
  obtain ⟨hi', hq⟩ := inRange_eq hx
  have e := hG.arr _ (by rw [blk_eq hc]; exact hi') (by rw [hq]; exact hout i hi)
  rw [hq] at e
  have := hb i hi
  rw [e] at this
  exact absurd this (by decide)

/-- The frame's numbers. -/
structure GeoA (m : MachineData) : Prop where
  hF : (F m).toNat = (rspOf m).toNat - 32
  hW : (W 328 m).toNat = (rspOf m).toNat - (stack + 328)
  h0 : stack + 328 ≤ (rspOf m).toNat
  w0 : (W 328 m).toNat + stack + 336 ≤ 2 ^ 64
  mW : (MOf m).toNat + 144 ≤ (W 328 m).toNat ∨ (W 328 m).toNat + stack + 336 ≤ (MOf m).toNat
  fw : (F m).toNat = (W 328 m).toNat + stack + 296
  mN : (MOf m).toNat + 144 ≤ 2 ^ 64
  mG : (MOf m).toNat + 144 ≤ base.toNat ∨ base.toNat + size ≤ (MOf m).toNat
  wG : (W 328 m).toNat + stack + 336 ≤ base.toNat ∨ base.toNat + size ≤ (W 328 m).toNat
  b0 : base.toNat + size ≤ 2 ^ 64

theorem geoA {m : MachineData} (hpre : Pre m) : GeoA m := by
  obtain ⟨hF, hW, h0, w0, mW⟩ := geoAt hpre
  have wG := hpre.stk.wG
  unfold Apart at wG
  simp only [← Nat.add_assoc] at wG
  exact ⟨hF, hW, h0, w0, mW, by omega, hpre.mN, hpre.mG, wG, base_nw⟩

/-- The memory after the entry's writes in the frame: the pages, the header and the registry kept. -/
theorem keepA {m : MachineData} (hpre : Pre m) {d : DataMem}
    (hs : SameOutside m.dmem d (InRange (F m + BitVec.ofNat 64 0) 32)) (hk : Kept m.dmem d) :
    Grown m.dmem d (MOf m) ∧ usedAt d (MOf m) = usedAt m.dmem (MOf m) ∧ Ext m.dmem d (Fr m) ∧
      PagesAt d (MOf m) ∧ lenAt d (MOf m) = lenAt m.dmem (MOf m) ∧ ptrAt d (MOf m) = ptrAt m.dmem (MOf m) ∧
      capAt d (MOf m) = capAt m.dmem (MOf m) ∧ (∀ j < lenAt m.dmem (MOf m), pptr d (MOf m) j = pptr m.dmem (MOf m) j) ∧
      ∀ q, live d q = live m.dmem q := by
  obtain ⟨hF, hW, h0, w0, mW, fw, mN, mG, wG, b0⟩ := geoA hpre
  have hpg := hpre.pg
  have hO : Outside m.dmem (MOf m) (InRange (F m + BitVec.ofNat 64 0) 32) := by
    refine ⟨fun i hi hx => ?_, fun i hi hx => ?_, fun j hj i hi hx => ?_⟩
    · revert hx; exec_range
    · have hc : capAt m.dmem (MOf m) ≠ 0 := by intro hc; unfold blkAt at hi; simp [hc] at hi
      rw [blk_eq hc] at hi
      obtain ⟨-, -, -, o4, -, -⟩ := hpg.vec.own hc
      have a2 := hpre.aW hc
      unfold NoWrap at o4
      unfold Apart at a2
      revert hx; exec_range
    · obtain ⟨-, -, -, o4, -, -, -⟩ := hpg.own j hj
      have a2 := hpre.pW j hj
      unfold NoWrap at o4
      unfold Apart at a2
      revert hx; exec_range
  have hl : ∀ q, live d q = live m.dmem q := live_eq hs fun i hi hx => by revert hx; exec_range
  obtain ⟨hpg', h0', hp', hlen', hpp'⟩ := hpg.keep hs hO hl hk
  refine ⟨Grown.of_keep hpg hs hO hl hk, ?_, (Ext.of_same hs).mono fun q hx _ => ?_, hpg', hlen', hp',
    by unfold capAt; rw [h0'], hpp', hl⟩
  · unfold usedAt
    rw [hs.word fun i hi hx => by revert hx; exec_range]
  · refine .inr (.inr (.inr (.inr ?_)))
    revert hx; exec_range

/-- At the call to `grow`. -/
structure AtG (m d : MachineData) : Prop where
  rbx : reg d .rbx = BitVec.ofNat 64 (cOf m)
  rsi : reg d .rsi = BitVec.ofNat 64 (cOf m)
  r14 : reg d .r14 = MOf m
  rdi : reg d .rdi = MOf m
  cs : ∀ q ∈ [Reg64.rbp, .r12, .r13, .r15], reg d q = reg m q
  rsp : rspOf d = F m
  words : WordsAt d.dmem (F m) (ws m)
  df : d.df = m.df
  kept : Kept m.dmem d.dmem
  gr : Grown m.dmem d.dmem (MOf m)
  us : usedAt d.dmem (MOf m) = usedAt m.dmem (MOf m)
  ext : Ext m.dmem d.dmem (Fr m)
  len : lenAt d.dmem (MOf m) = lenAt m.dmem (MOf m)
  ptr : ptrAt d.dmem (MOf m) = ptrAt m.dmem (MOf m)
  cap : capAt d.dmem (MOf m) = capAt m.dmem (MOf m)
  pp : ∀ j < lenAt m.dmem (MOf m), pptr d.dmem (MOf m) j = pptr m.dmem (MOf m) j
  le : usedAt m.dmem (MOf m) ≤ cOf m

theorem wEq {m d : MachineData} (hpre : Pre m) (hsp : rspOf d = F m) : W 296 d = W 328 m := by
  obtain ⟨hF, hW, h0, w0, mW, fw, mN, mG, wG, b0⟩ := geoA hpre
  apply BitVec.eq_of_toNat_eq
  have e : W 296 d = rspOf d - BitVec.ofNat 64 (stack + 296) := rfl
  rw [e, hsp, toNat_below (by omega), hW, hF]
  omega

/-- **`grow`'s precondition** at the call. -/
theorem growPre {m d : MachineData} (hpre : Pre m) (hA : AtG m d) : ExecGrow.Pre d := by
  obtain ⟨hF, hW, h0, w0, mW, fw, mN, mG, wG, b0⟩ := geoA hpre
  have hWW := wEq hpre hA.rsp
  have hM : ExecGrow.MOf d = MOf m := hA.rdi
  have hc32 : cOf m < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have hal := hpre.al
  have hpg := hA.gr.pages
  refine ⟨⟨by rw [hA.rsp]; omega, by rw [hWW]; exact (hpre.stk.wMap.mono (by omega)).of_kept hA.kept,
    by rw [hWW]; exact hpre.stk.wNw.mono (by omega), by rw [hWW]; exact hpre.stk.wG.mono (by omega) (Nat.le_refl _),
    hA.df.trans hpre.stk.df⟩, by rw [hA.rsp]; omega, ?_, by rw [hM]; exact hpre.mM.of_kept hA.kept,
    by rw [hM]; exact hpre.mN, by rw [hM]; exact hpre.mG,
    by rw [hM, hWW]; exact hpre.mW.mono (Nat.le_refl _) (by omega), by rw [hM]; exact hpg, fun hc => ?_,
    fun j hj => ?_⟩
  · unfold ExecGrow.idxOf; rw [hA.rsi, BitVec.toNat_ofNat]; exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hc32
  · rw [hM, hWW, hA.cap, hA.ptr] at *
    exact (hpre.aW hc).mono (Nat.le_refl _) (by omega)
  · rw [hM, hWW] at *
    rw [hA.len] at hj
    rw [hA.pp j hj]
    exact (hpre.pW j hj).mono (Nat.le_refl _) (by omega)

/-- **Back from `grow`**: `.LAt_69501356_2`, the pages grown to page `c >> 16`. -/
theorem afterGrowAt {m d d2 : MachineData} (hpre : Pre m) (hA : AtG m d) (hsp2 : rspOf d2 = rspOf d + 8#64)
    (hq : ExecGrow.Post d d2) : L2 m d2 := by
  obtain ⟨hF, hW, h0, w0, mW, fw, mN, mG, wG, b0⟩ := geoA hpre
  have hWW := wEq hpre hA.rsp
  have hM : ExecGrow.MOf d = MOf m := hA.rdi
  have hc32 : cOf m < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have hidx : ExecGrow.idxOf d = cOf m := by
    unfold ExecGrow.idxOf; rw [hA.rsi, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hc32 (by decide))
  obtain ⟨hG, hu, hlen, hX, hS⟩ := hq
  rw [hM] at hG hu hlen hS
  rw [hidx] at hu
  unfold ExecGrow.tgt at hlen
  rw [hM, hidx, hA.len] at hlen
  have hwN : NoWrap (W 328 m) (stack + 336) := hpre.stk.wNw
  have hFn : NoWrap (F m) 40 := by unfold NoWrap; exec_omega
  have hFm : Mapped d.dmem (F m) 40 :=
    (mapped_sub hpre.stk.wMap hwN (by omega) (by exec_omega)).of_kept hA.kept
  have hpg := hpre.pg
  have hFarr : ∀ i < 40, ¬InArr d.dmem (MOf m) (F m + BitVec.ofNat 64 i) := fun i hi hx => by
    unfold InArr at hx
    rw [hA.ptr, show blkAt d.dmem (MOf m) 24 = blkAt m.dmem (MOf m) 24 by unfold blkAt; rw [hA.cap]] at hx
    by_cases hc : capAt m.dmem (MOf m) = 0
    · unfold blkAt at hx; simp only [hc, ↓reduceIte] at hx; unfold InRange at hx; omega
    · rw [blk_eq hc] at hx
      obtain ⟨-, -, -, o4, -, -⟩ := hpg.vec.own hc
      have a2 := hpre.aW hc
      unfold NoWrap at o4
      unfold Apart at a2
      revert hx; exec_range
  have hMarr : ∀ i < 144, ¬InArr d.dmem (MOf m) (MOf m + BitVec.ofNat 64 i) := fun i hi hx => by
    unfold InArr at hx
    rw [hA.ptr, show blkAt d.dmem (MOf m) 24 = blkAt m.dmem (MOf m) 24 by unfold blkAt; rw [hA.cap]] at hx
    by_cases hc : capAt m.dmem (MOf m) = 0
    · unfold blkAt at hx; simp only [hc, ↓reduceIte] at hx; unfold InRange at hx; omega
    · rw [blk_eq hc] at hx
      obtain ⟨-, -, -, o4, -, -⟩ := hpg.vec.own hc
      have a2 := hpg.am hc
      unfold NoWrap at o4
      unfold Apart at a2
      revert hx; exec_range
  have hFr : ∀ i < 40, 16 ≤ i → ¬ExecGrow.Fr d (F m + BitVec.ofNat 64 i) := fun i hi h16 hx => by
    unfold ExecGrow.Fr at hx
    rw [hM, hWW] at hx
    rcases hx with hx | hx | hx | hx | hx
    · revert hx; exec_range
    · revert hx; exec_range
    · exact hFarr i hi hx
    · revert hx; exec_range
    · revert hx; exec_range
  have hcs : ∀ q, calleeSaved q = true → reg d2 q = reg d q := hS.1
  have hle := hA.le
  have hw2 : ∀ o, 16 ≤ o → o + 8 ≤ 40 →
      word d2.dmem (F m + BitVec.ofNat 64 o) = word d.dmem (F m + BitVec.ofNat 64 o) :=
    fun o h1 h2 => word_shift fun i hi => by
      rw [← add_ofNat_add]
      exact hX _ (hFr (o + i) (by omega) (by omega)) (hFm (o + i) (by omega))
  have hcap2 : capAt d2.dmem (MOf m) ≠ 0 := by
    have := hG.pages.vec.le
    omega
  refine ⟨by rw [hcs _ rfl]; exact hA.rbx, by rw [hcs _ rfl]; exact hA.r14, fun q hq => ?_, ?_, fun q hq => ?_,
    hS.2.2.trans hA.df, by rw [hlen]; omega, hA.gr.trans hG, by rw [hu]; omega,
    by unfold UsedOk; rw [hu, hlen]; omega, (hA.ext.trans hX).mono fun q hx hs => ?_,
    fun i hi => hS.2.1 _ (hFarr i hi) (hFm i hi),
    fun i hi => hS.2.1 _ (hMarr i hi) ((hpre.mM.of_kept hA.kept) i hi),
    Grown.apart_new hG hcap2 (by decide) hFm hFarr⟩
  · have hq' := hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
    rcases hq' with rfl | rfl | rfl | rfl <;> exact (hcs _ rfl).trans (hA.cs _ hq)
  · rw [hsp2, hA.rsp]
  · have hq' := hq
    simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hq'
    rcases hq' with rfl | rfl | rfl
    · rw [hw2 16 (by decide) (by decide)]; exact hA.words _ hq
    · rw [hw2 24 (by decide) (by decide)]; exact hA.words _ hq
    · rw [hw2 32 (by decide) (by decide)]; exact hA.words _ hq
  · rcases hx with hx | hx
    · exact hx
    · unfold ExecGrow.Fr at hx
      rw [hM, hWW] at hx
      rcases hx with hx | hx | hx | hx | hx
      · exact .inl hx
      · exact .inr (.inl hx)
      · refine .inr (.inr (.inl ?_))
        unfold InArr at hx ⊢
        rwa [hA.ptr, show blkAt d.dmem (MOf m) 24 = blkAt m.dmem (MOf m) 24 by unfold blkAt; rw [hA.cap]] at hx
      · exact .inr (.inr (.inr (.inl hx)))
      · exact .inr (.inr (.inr (.inr (hx.mono (by omega)))))

variable [XHostV]

/-- **The contract**: placed anywhere, `at` covers cell `c` (through `grow` when `c ≥ used`) and returns its
address. -/
theorem spec {k : Nat} (hp : Placed code k) (hgrow : Spec (Labels.label growL) ExecGrow.Pre ExecGrow.Post) :
    Spec (Host.addrOf k) Pre Post := by
  intro m hpre
  have g := geoA hpre
  obtain ⟨hF, hW, h0, gw0, mW, fw, mN, mG, wG, b0⟩ := geoA hpre
  have hwN : NoWrap (W 328 m) (stack + 336) := hpre.stk.wNw
  have hFn : NoWrap (F m) 40 := by unfold NoWrap; exec_omega
  have hFm : Mapped m.dmem (F m) 40 := mapped_sub hpre.stk.wMap hwN (by omega) (by exec_omega)
  have hMm : Mapped m.dmem (MOf m) 136 := hpre.mM.mono (by decide)
  have hMn : NoWrap (MOf m) 136 := by unfold NoWrap; omega
  have hFM : Apart (F m) 40 (MOf m) 136 := by unfold Apart; exec_omega
  have hrsp : rspOf m = F m + BitVec.ofNat 64 32 := (r_add 32 m).symm
  have hdi : reg m .rdi = MOf m := rfl
  have hc32 : cOf m < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have hpg := hpre.pg
  have hle := hpg.vec.le
  have hlenB := hpg.len
  have huok := hpre.used
  unfold UsedOk at huok
  let E := Env.ofMachine m [(F m, 40), (MOf m, 136)] (fun _ => 0) (Host.addrOf (k + 11)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨hFm, hFn⟩, ⟨hMm, hMn⟩, trivial⟩ (by simp [E, hFM])
  have hm : Match E S0 m := by match_auto using [S0] [hrsp, hdi]
  ok_split w0_ok with hk0 hbx0 hsp0 h140 hw8 hw16 hw24 hww0 hr0 hk1 hbx1 hsi1 hsp1 h141 hret1 hw8' hw16' hw24'
    hww1 hr1
  have hret := w0_ret
  simp only [Bool.and_eq_true, beq_iff_eq] at hret
  have hT : (Sym.un .trunc .W32 (.reg .rsi)).eval E = BitVec.ofNat 64 (cOf m) := by
    show UnOp.apply .trunc .W32 (m.regs.get64 .rsi) = _
    simp only [UnOp.apply]
    apply BitVec.eq_of_toNat_eq
    simp only [ext, low, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Width.bits, cOf]
  have hU : (Sym.load 1 128 8).eval E = BitVec.ofNat 64 (usedAt m.dmem (MOf m)) := by
    show E.load 1 128 8 = _
    rw [load_eq (r := 1) rfl hMm (by decide)]
    unfold usedAt
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hframe : ∀ {S : SState} {d : MachineData} {lim : List (Nat × Nat × Nat)}, Match E S d →
      writesWithin S lim = true → lim.all (fun p => p.1 == 0 && decide (0 ≤ p.2.1) && decide (p.2.2 ≤ 32)) = true →
      SameOutside m.dmem d.dmem (InRange (F m + BitVec.ofNat 64 0) 32) := fun hm' hww hl =>
    hm'.sameOutside_range hwf hww (r := 0) (sz := 40) (lo := 0) (hi := 32) rfl (hFn.mono (by decide)) hl
  have hcond : ∀ b, (SBool.and (SBool.not (SBool.cmp .ult .W64 (.load 1 128 8) (.un .trunc .W32 (.reg .rsi))))
      (SBool.not (SBool.cmp .eq .W64 (.load 1 128 8) (.un .trunc .W32 (.reg .rsi))))).eval E = b →
      (b = true ↔ cOf m < usedAt m.dmem (MOf m)) := fun b hb => by
    have hu64 : usedAt m.dmem (MOf m) < 2 ^ 64 := (word m.dmem (MOf m + BitVec.ofNat 64 128)).isLt
    subst hb
    simp only [SBool.eval, hT, hU, CmpOp.apply, low_W64, BitVec.ult, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, beq_eq_false_iff_ne, ne_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat, Width.bits]
    omega
  -- the frame outside the array
  have hFout : ∀ i < 40, ¬InRange (ptrAt m.dmem (MOf m)) (blkAt m.dmem (MOf m) 24) (F m + BitVec.ofNat 64 i) :=
    fun i hi hx => by
      by_cases hc : capAt m.dmem (MOf m) = 0
      · unfold blkAt at hx; simp only [hc, ↓reduceIte] at hx; unfold InRange at hx; omega
      · rw [blk_eq hc] at hx
        obtain ⟨-, -, -, o4, -, -⟩ := hpg.vec.own hc
        have a2 := hpre.aW hc
        unfold NoWrap at o4
        unfold Apart at a2
        revert hx; exec_range
  have haF : capAt m.dmem (MOf m) ≠ 0 →
      Apart (ptrAt m.dmem (MOf m)) (capAt m.dmem (MOf m) * 24) (F m) 40 := fun hc => by
    have a2 := hpre.aW hc
    unfold Apart at a2 ⊢
    exec_omega
  walk_leaves hp w0 hwf rfl hm []
  · -- covered: `.LAt_69501356_2`
    have hgt : cOf m < usedAt m.dmem (MOf m) := (hcond _ hc.1).mp rfl
    obtain ⟨hG, hus, hX, hpg', hlen', hp', hcap', hpp', hl⟩ := keepA hpre (hframe hm' hww0 (by decide)) (hm'.kept hwf)
    have hW8 : ∀ o, o + 8 ≤ 40 → word st'.data.dmem (F m + BitVec.ofNat 64 o) = (loadSym w0.S0.mem 0 o 8).eval E :=
      fun o ho => hm'.word hwf (r := 0) (sz := 40) (by rw [hr0]; rfl) rfl ho
    have hlt : cOf m / 65536 < lenAt m.dmem (MOf m) := by omega
    refine index hp hpre hpc' ⟨(reg_of hm' hbx0).trans hT, reg_of hm' h140, fun q hq => ?_,
      (reg_of hm' hsp0).trans (eval_ptr rfl 8), fun q hq => ?_, hm'.df, by rw [hlen']; exact hlt, hG,
      by rw [hus]; omega, by unfold UsedOk; rw [hus, hlen']; exact huok, hX, hFm.of_kept (hm'.kept hwf),
      hpre.mM.of_kept (hm'.kept hwf), by rw [hp', hcap']; exact haF (by omega)⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      · exact reg_all hm' hk0 (q := .rbp) (by simp)
      · exact reg_all hm' hk0 (q := .r12) (by simp)
      · exact reg_all hm' hk0 (q := .r13) (by simp)
      · exact reg_all hm' hk0 (q := .r15) (by simp)
    · simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · exact (hW8 16 (by decide)).trans (by rw [hw16]; rfl)
      · exact (hW8 24 (by decide)).trans (by rw [hw24]; rfl)
      · refine (hW8 32 (by decide)).trans ?_
        rw [hret.1]
        show E.load 0 32 8 = _
        rw [load_eq (r := 0) rfl hFm (by decide), ← hrsp]
  · -- `grow`
    have hle : usedAt m.dmem (MOf m) ≤ cOf m := by
      have := hcond _ hc.1
      simp only [Bool.false_eq_true, false_iff] at this
      omega
    obtain ⟨hG, hus, hX, hpg', hlen', hp', hcap', hpp', hl⟩ := keepA hpre (hframe hm' hww1 (by decide)) (hm'.kept hwf)
    have hW8 : ∀ o, o + 8 ≤ 40 → word st'.data.dmem (F m + BitVec.ofNat 64 o) = (loadSym w0.S1.mem 0 o 8).eval E :=
      fun o ho => hm'.word hwf (r := 0) (sz := 40) (by rw [hr1]; rfl) rfl ho
    have hA : AtG m st'.data := ⟨(reg_of hm' hbx1).trans hT, (reg_of hm' hsi1).trans hT, reg_of hm' h141,
      reg_all hm' hk1 (q := .rdi) (by simp), fun q hq => ?_, (reg_of hm' hsp1).trans (ptr0 rfl), fun q hq => ?_,
      hm'.df, hm'.kept hwf, hG, hus, hX, hlen', hp', hcap', hpp', hle⟩
    · exact call_leaf (env := E) hpc' hgrow (growPre hpre hA) fun st2 hpc2 hsp2 hq =>
        index hp hpre hpc2 (afterGrowAt hpre hA hsp2 hq)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      · exact reg_all hm' hk1 (q := .rbp) (by simp)
      · exact reg_all hm' hk1 (q := .r12) (by simp)
      · exact reg_all hm' hk1 (q := .r13) (by simp)
      · exact reg_all hm' hk1 (q := .r15) (by simp)
    · simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · exact (hW8 16 (by decide)).trans (by rw [hw16']; rfl)
      · exact (hW8 24 (by decide)).trans (by rw [hw24']; rfl)
      · refine (hW8 32 (by decide)).trans ?_
        rw [hret.2]
        show E.load 0 32 8 = _
        rw [load_eq (r := 0) rfl hFm (by decide), ← hrsp]

end

end X86.Pilot.ExecAt
