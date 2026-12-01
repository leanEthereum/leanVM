module

public import X86.Pilot.AHxLcLoopDefs

/-!
# `apply_hint`, arm 8: the loop over the cells

`stepJ`: from the head at `j`, `w624`, `Mem::cell(out = R 208 + 72, pages, len, base + j)` (`cellAt`), `w633`: the
head at `j + 1` or, after the last cell, 651. `loop`: from the head at `j`, 651.
-/

namespace X86.Pilot.AHxLc

open X86 X86.Sym X86.Code.F.Execute_apply_hint_73260f48 X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.ApplyHint
  X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsMemCall X86.Pilot.ExecScalarsMemSpec X86.Pilot.ExecScalarsDec
  X86.Pilot.ExecScalarsCuts X86.Pilot.PutModel X86.Cfg X86.Pilot.ExecPages X86.Pilot.AHxInv
open X86.Pilot.PBits (MemAt WinN)
open X86.Pilot.AHxLimb (N fr_win fr_map)
open X86.Pilot.AHxBd (withMem)
open X86.Pilot.ExecScalarsCellCall (cellL)

@[expose] public section

theorem trunc_n {n : Nat} (h : n < 2 ^ 32) : UnOp.apply .trunc .W32 (BitVec.ofNat 64 n) = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  simp only [UnOp.apply, low, ext, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Width.bits]
  omega

theorem add32_n (a b : Nat) :
    BinOp.apply .add .W32 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = BitVec.ofNat 64 ((b + a) % 2 ^ 32) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, low, ext, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem eqW32 {x y : BitVec 64} {a b : Nat} (hx : x.toNat % 2 ^ 32 = a) (hy : y.toNat % 2 ^ 32 = b) :
    CmpOp.apply .eq .W32 x y = decide (a = b) := by
  unfold CmpOp.apply
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj]
  simp only [low, BitVec.toNat_setWidth, Width.bits]
  omega

variable [AllocModel] [XHostV]

omit [XHostV] in
/-- `LK` through a change outside the frame's words: the return slot and the cell's output. -/
theorem LK.keep {m : MachineData} {e : DataMem} {K : Nat} {d d' : MachineData} (hK : LK m e K d)
    {Y : BitVec 64 → Prop} (hf : SameOutside d.dmem d'.dmem Y) (hYw : ∀ q, Y q → WinN N m q)
    (hY : ∀ t, 8 ≤ t → t < 216 → ¬(72 ≤ t ∧ t < 96) → ¬Y (R 208 m + BitVec.ofNat 64 t))
    (hk : Kept d.dmem d'.dmem)
    (hdf : d'.df = d.df) : LK m e K d' := by
  have hkb : ∀ t, 8 ≤ t → t < 216 → ¬(72 ≤ t ∧ t < 96) → d'.dmem.get? (R 208 m + BitVec.ofNat 64 t) =
      d.dmem.get? (R 208 m + BitVec.ofNat 64 t) := fun t h1 h2 h3 => hf _ (hY t h1 h2 h3)
  have hwk : ∀ t, 8 ≤ t → t + 8 ≤ 216 → (t + 8 ≤ 72 ∨ 96 ≤ t) →
      word d'.dmem (R 208 m + BitVec.ofNat 64 t) = word d.dmem (R 208 m + BitVec.ofNat 64 t) :=
    fun t h1 h2 h3 => word_congr fun j hj => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hkb _ (by omega) (by omega) (by omega)
  have hw4 : ∀ t, 8 ≤ t → t + 4 ≤ 72 → wordN d'.dmem (R 208 m + BitVec.ofNat 64 t) 4 =
      wordN d.dmem (R 208 m + BitVec.ofNat 64 t) 4 := fun t h1 h2 => wordN_congr fun j hj => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hkb _ (by omega) (by omega) (by omega)
  refine ⟨(hwk 16 (by decide) (by decide) (by decide)).trans hK.w16,
    (hwk 24 (by decide) (by decide) (by decide)).trans hK.w24, (hw4 32 (by decide) (by decide)).trans hK.w32,
    (hw4 52 (by decide) (by decide)).trans hK.w52, (hwk 56 (by decide) (by decide) (by decide)).trans hK.w56,
    (hwk 128 (by decide) (by decide) (by decide)).trans hK.w128, fun p hp => ?_, hdf.trans hK.df,
    (hK.so.trans hf).mono fun q h => h.elim id (hYw q), hK.kp.trans hk⟩
  have hp1 : 160 ≤ p.1 ∧ p.1 ≤ 208 := by
    simp only [ApplyHint.ws, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  exact (hwk _ (by omega) (by omega) (by omega)).trans (hK.ws p hp)

/-- **A cell of the word**: see the module doc. -/
theorem stepJ {k : Nat} (hp : Placed code k) (hcl : Spec (Labels.label cellL) MemCell.Pre MemCell.Post)
    {m : MachineData} (hb : BP m) {e : DataMem} {K j : Nat} (hL : LC m e K) {st : MachineState}
    (hI : I624 k m e K st j) :
    Eventually (stepX) (fun s => I624 k m e K s (j + 1) ∨ H651 k m e K s) st := by
  have hK := hI.lk
  have hA := hL.mem
  obtain ⟨g1, g2, g3, g4⟩ := AHxLimb.geo hb.mem
  have hNc : N = 4296 := rfl
  have mF : Mapped st.data.dmem (R 208 m) 216 ∧ NoWrap (R 208 m) 216 :=
    fr_map (m := withMem m e) hA (fun q _ h => hK.kp q h)
  have hFn := mF.2
  unfold NoWrap at hFn
  have hnb32 : nbOf m < 2 ^ 32 := Print.wordN4_lt (hb.hMap.shift (o := 8) (n' := 4) (by decide))
  have hj := hI.jlt
  have hK32 := hL.k32
  let E := Env.ofMachine st.data [(R 208 m, 216)] (fun _ => 0) (Host.addrOf (k + 633)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨mF, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E SL st.data := match_ofMachine ⟨rfl, trivial⟩
    ⟨hI.rsp.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
  ok_split w624_ok with cx1 dx1 si1 di1 sp1 r121 r131 bx1 bp1 r141 r151 ra1 ww1 rg1
  walk_open hp w624 hwf hI.pc hm [] [] as st1 hm1 hc1 hpc1
  have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (R 208 m) 8) :=
    (hm1.sameOutside_within hwf ww1).mono fun q ⟨p, hp, b, sz, hb', h1, h2⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp
      cases hb'
      dsimp only at h1 h2
      rw [X86.Sym.inRange_iff (by omega)]
      omega
  have hw8 : ∀ q, InRange (R 208 m) 8 q → WinN N m q := fun q h => by
    obtain ⟨hk', he'⟩ := inRange_eq h
    rw [← he']
    exact fr_win hb.mem (by omega)
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hsp1 : rspOf st1.data = R 208 m := (hm1.regs .rsp _ sp1).trans (ptr0 rfl)
  have hdi1 : reg st1.data .rdi = R 208 m + BitVec.ofNat 64 72 := (hm1.regs .rdi _ di1).trans (eval_ptr rfl 72)
  have hsi1 : reg st1.data .rsi = word e (MOf m + BitVec.ofNat 64 8) :=
    (hm1.regs .rsi _ si1).trans ((load_eq (r := 0) rfl mF.1 (by decide)).trans (hK.w56.trans hL.hp.symm))
  have hdx1 : reg st1.data .rdx = word e (MOf m + BitVec.ofNat 64 16) :=
    (hm1.regs .rdx _ dx1).trans (hI.rbx.trans hL.hl.symm)
  have hcx1 : reg st1.data .rcx = BitVec.ofNat 64 ((K + j) % 2 ^ 32) := (hm1.regs .rcx _ cx1).trans (by
    show BinOp.apply .add .W32 (reg st.data .r15) (E.load 0 16 8) = _
    rw [hI.r15, load_eq (r := 0) rfl mF.1 (by decide), hK.w16, add32_n])
  have hfw1 : SameOutside e st1.data.dmem (WinN N m) := (hK.so.trans hf1).mono fun q h => h.elim id (hw8 q)
  obtain ⟨hPre, hPost⟩ := cellAt hA hL.lab hb.lab.l32 hb.lab.lW hfw1 (hK.kp.trans hk1) hsp1 hdi1 hsi1 hdx1
    (Nat.mod_lt _ (by decide)) hcx1
  refine call_leaf hpc1 hcl hPre fun st2 hpc2 hsp2 hq => ?_
  have hcell := hPost st2.data hq
  obtain ⟨-, hf2, hcs2, hk2, hdf2⟩ := hq
  rw [show st1.data.regs.get64 .rdi = _ from hdi1] at hf2
  have hsp2' : rspOf st2.data = R 208 m + BitVec.ofNat 64 8 := hsp2.trans (by rw [hsp1])
  -- the frame from `st` to `st2`: the return slot and the output written
  have h96 : ∀ q, InRange (R 208 m + BitVec.ofNat 64 72) 24 q → WinN N m q := fun q h => by
    obtain ⟨hk', he'⟩ := inRange_eq h
    rw [← he', BitVec.add_assoc, ← BitVec.ofNat_add]
    exact fr_win hb.mem (by omega)
  have hK2 : LK m e K st2.data := hK.keep (hf1.trans hf2) (fun q h => h.elim (hw8 q) (h96 q))
    (fun t h1 h2 h3 hx => by
      have et : (R 208 m + BitVec.ofNat 64 t).toNat = (R 208 m).toNat + t :=
        X86.Sym.toNat_add_ofNat _ _ (by omega_only [hFn, h2])
      have e72 : (R 208 m + BitVec.ofNat 64 72).toNat = (R 208 m).toNat + 72 :=
        X86.Sym.toNat_add_ofNat _ _ (by omega_only [hFn])
      rcases hx with hx | hx
      · rw [X86.Sym.inRange_iff (by omega_only [hFn]), et] at hx
        omega_only [hx, h1]
      · rw [X86.Sym.inRange_iff (by rw [e72]; omega_only [hFn]), et, e72] at hx
        omega_only [hx, h3]) (hk1.trans hk2) (hdf2.trans hm1.df)
  -- the cell's word
  have mF2 : Mapped st2.data.dmem (R 208 m) 216 ∧ NoWrap (R 208 m) 216 :=
    fr_map (m := withMem m e) hA (fun q _ h => hK2.kp q h)
  have hv : (memOf m.dmem (MOf m)).get ((K + j) % 2 ^ 32) = (cellOf st2.data.dmem (R 208 m + BitVec.ofNat 64 72)).w :=
    by rw [hcell, hL.mo]; rfl
  let E2 := Env.ofMachine st2.data [(R 208 m, 216)] (fun _ => 0) (Host.addrOf (k + 633)).toBitVec
  have hwf2 : E2.WF := Env.wf_of ⟨mF2, trivial⟩ (List.pairwise_singleton _ _)
  have hm2 : Match E2 SL st2.data := match_ofMachine ⟨rfl, trivial⟩
    ⟨hsp2'.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
  have h72 : E2.load 0 72 8 = ((memOf m.dmem (MOf m)).get ((K + j) % 2 ^ 32)).1 := by
    rw [hv, load_eq (r := 0) rfl mF2.1 (by decide)]; rfl
  have h80 : E2.load 0 80 8 = ((memOf m.dmem (MOf m)).get ((K + j) % 2 ^ 32)).2 := by
    rw [hv, load_eq (r := 0) rfl mF2.1 (by decide)]
    show _ = word _ (at' _ 8)
    unfold at'
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hcs : ∀ q, calleeSaved q = true → w624.S0.reg q = some (.reg q) →
      reg st2.data q = reg st.data q := fun q hq h => (hcs2 q hq).trans (hm1.regs q _ h)
  have h15 : E2.regs .r15 = BitVec.ofNat 64 j := (hcs .r15 rfl r151).trans hI.r15
  have h14 : E2.regs .r14 = (wordF (memOf m.dmem (MOf m)) K j).1 := (hcs .r14 rfl r141).trans hI.r14
  have hbp : E2.regs .rbp = (wordF (memOf m.dmem (MOf m)) K j).2 := (hcs .rbp rfl bp1).trans hI.rbp
  have h12 : reg st2.data .r12 = nbW m := (hcs2 .r12 rfl).trans ((hm1.regs .r12 _ r121).trans hI.rax)
  have h13 : reg st2.data .r13 = BitVec.ofNat 64 (j + 1) := (hcs2 .r13 rfl).trans ((hm1.regs .r13 _ r131).trans (by
    show UnOp.apply .trunc .W32 (BinOp.apply .add .W64 (reg st.data .r15) (BitVec.ofNat 64 1)) = _
    rw [hI.r15, show BinOp.apply .add .W64 (BitVec.ofNat 64 j) (BitVec.ofNat 64 1) = BitVec.ofNat 64 (j + 1) from by
      apply BitVec.eq_of_toNat_eq
      simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_add, BitVec.toNat_ofNat]
      omega, trunc_n (by omega)]))
  have hcond : CmpOp.apply .eq .W32 (E2.regs .r12) (E2.regs .r13) = decide (nbOf m = j + 1) :=
    eqW32 (by rw [show E2.regs .r12 = _ from h12]; exact Nat.mod_eq_of_lt hnb32)
      (by rw [show E2.regs .r13 = _ from h13, BitVec.toNat_ofNat]; omega)
  ok_split w633_ok with ax3 bp3 sp3 r143 r153 bx3 r123 r133 ww3 rg3
  have hlo : loS.eval E2 = (wordF (memOf m.dmem (MOf m)) K (j + 1)).1 := lo_eval h15 h14 h72 h80
  have hhi : hiS.eval E2 = (wordF (memOf m.dmem (MOf m)) K (j + 1)).2 := hi_eval h15 hbp h72 h80
  walk_open hp w633 hwf2 hpc2 hm2 [] [] as st3 hm3 hc3 hpc3
  · -- the head at `j + 1`
    have hne : nbOf m ≠ j + 1 := by
      have h : (!CmpOp.apply .eq .W32 (E2.regs .r12) (E2.regs .r13)) = true := hc3.1
      rw [hcond] at h
      simpa using h
    have hf3 : SameOutside st2.data.dmem st3.data.dmem (fun _ => False) :=
      (hm3.sameOutside_within hwf2 ww3).mono fun q ⟨p, hp, _⟩ => by simp at hp
    refine .done _ (.inl ⟨hpc3, (hm3.regs .rsp _ sp3).trans (eval_ptr rfl 8), (hm3.regs .rax _ ax3).trans h12,
      (hm3.regs .rbx _ bx3).trans ((hcs .rbx rfl bx1).trans hI.rbx), (hm3.regs .r15 _ r153).trans ?_,
      (hm3.regs .r14 _ r143).trans hlo, (hm3.regs .rbp _ bp3).trans hhi, by omega,
      hK2.keep hf3 (fun _ h => h.elim) (fun _ _ _ _ h => h) (hm3.kept hwf2) hm3.df⟩)
    show UnOp.apply .trunc .W32 (reg st2.data .r13) = _
    rw [h13, trunc_n (by omega)]
  · -- after the last cell
    have heq : nbOf m = j + 1 := by
      have h : (!CmpOp.apply .eq .W32 (E2.regs .r12) (E2.regs .r13)) = false := hc3.1
      rw [hcond] at h
      simpa using h
    have hf3 : SameOutside st2.data.dmem st3.data.dmem (fun _ => False) :=
      (hm3.sameOutside_within hwf2 ww3).mono fun q ⟨p, hp, _⟩ => by simp at hp
    refine .done _ (.inr ⟨hpc3, (hm3.regs .rsp _ sp3).trans (eval_ptr rfl 8), (hm3.regs .r14 _ r143).trans ?_,
      (hm3.regs .rbp _ bp3).trans ?_, hK2.keep hf3 (fun _ h => h.elim) (fun _ _ _ _ h => h) (hm3.kept hwf2)
        hm3.df⟩)
    · rw [hlo]; unfold wdM; rw [heq]
    · rw [hhi]; unfold wdM; rw [heq]

/-- **The loop over the cells**: from the head at `j`, 651. -/
theorem loop {k : Nat} (hp : Placed code k) (hcl : Spec (Labels.label cellL) MemCell.Pre MemCell.Post)
    {m : MachineData} (hb : BP m) {e : DataMem} {K : Nat} (hL : LC m e K) :
    ∀ {μ : Nat} {st : MachineState}, (∃ j, μ = nbOf m - j ∧ I624 k m e K st j) →
      Eventually (stepX) (H651 k m e K) st :=
  Sym.loop (fun μ st => ∃ j, μ = nbOf m - j ∧ I624 k m e K st j) fun μ st ⟨j, hμ, hI⟩ =>
    (stepJ hp hcl hb hL hI).mono fun s h => h.elim
      (fun h' => .inr ⟨nbOf m - (j + 1), by have := hI.jlt; omega, j + 1, rfl, h'⟩) .inl

end

end X86.Pilot.AHxLc
