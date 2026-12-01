module

public import X86.Pilot.NC4Model
public import X86.Cfg.Tac

/-!
# `skip::sums`' pool task (`New_call_4`): shared step lemmas and the prologue

What a step writing below the aligned area keeps (`fx_keep`, `dn_keep`, `acc_keep`), then from the entry through the
pushes and the frame's alignment (`wE`), the page probes and the closure's words (`wP`) to the first item's head, or
the exit for an empty range.
-/

namespace X86.Pilot.NC4Steps1

open X86.Sym X86.Cfg X86.Code.F.New_call_abe710e4 X86.Pilot.NC4Walks X86.Pilot.NC4Model
open X86.Pilot.EndRun (mapped_sub)

@[expose] public section

/-- Below the aligned area: the frame and the callees' frames. -/
def Lo (m : MachineData) (p : BitVec 64) : Prop := (T0 m).toNat ≤ p.toNat ∧ p.toNat < (F m).toNat + 92032

/-- Apart from the frame's constants `[32, 40)` and `[80, 104)`. -/
def Cs (m : MachineData) (p : BitVec 64) : Prop :=
  p.toNat < (F m).toNat + 32 ∨ ((F m).toNat + 40 ≤ p.toNat ∧ p.toNat < (F m).toNat + 80) ∨
    (F m).toNat + 104 ≤ p.toNat

/-- A walk's ranges of `lim` in region 0. -/
def limF (m : MachineData) (lim : List (Nat × Nat × Nat)) (p : BitVec 64) : Prop :=
  ∃ q ∈ lim, (F m).toNat + q.2.1 ≤ p.toNat ∧ p.toNat < (F m).toNat + q.2.2

/-- The ranges of `lim` are in region 0, within `[lo, hi)`. -/
def limIn (lim : List (Nat × Nat × Nat)) (lo hi : Nat) : Bool :=
  lim.all fun q => q.1 == 0 && decide (lo ≤ q.2.1) && decide (q.2.2 ≤ hi)

/-- The ranges of `lim` miss `[lo, hi)`. -/
def limAv (lim : List (Nat × Nat × Nat)) (lo hi : Nat) : Bool :=
  lim.all fun q => decide (q.2.2 ≤ lo) || decide (hi ≤ q.2.1)

/-- A frame walk's writes. -/
theorem frW [Labels] {m d : MachineData} {R : List (BitVec 64 × Nat)} {ret : BitVec 64} {S : SState}
    {st' : MachineState} (hm : Match (Env.ofMachine d R (fun _ => 0) ret) S st'.data)
    (hwf : (Env.ofMachine d R (fun _ => 0) ret).WF) {lim : List (Nat × Nat × Nat)} (hw : writesWithin S lim = true)
    {sz : Nat} (hr : R[0]? = some (F m, sz)) (hl : limIn lim 0 92032 = true) :
    SameOutside d.dmem st'.data.dmem (limF m lim) :=
  frR hm hwf hw hr (List.all_eq_true.mpr fun q hq => by
    have := List.all_eq_true.mp hl q hq
    simp only [Bool.and_eq_true] at this
    exact this.1.1)

theorem limF_lo {m : MachineData} (g : (T0 m).toNat + 1776 ≤ (F m).toNat) {lim : List (Nat × Nat × Nat)}
    (hl : limIn lim 0 92032 = true) : ∀ p, limF m lim p → Lo m p := by
  rintro p ⟨q, hq, h1, h2⟩
  have := List.all_eq_true.mp hl q hq
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at this
  exact ⟨by omega, by omega⟩

theorem limF_cs {m : MachineData} {lim : List (Nat × Nat × Nat)} (h1 : limAv lim 32 40 = true)
    (h2 : limAv lim 80 104 = true) : ∀ p, limF m lim p → Cs m p := by
  rintro p ⟨q, hq, a, b⟩
  have c1 := List.all_eq_true.mp h1 q hq
  have c2 := List.all_eq_true.mp h2 q hq
  simp only [Bool.or_eq_true, decide_eq_true_eq] at c1 c2
  unfold Cs
  omega

/-- A frame word kept through writes missing it. -/
theorem fw_keep {m : MachineData} (hpre : Pre m) {d d' : DataMem} {X : BitVec 64 → Prop} (hf : SameOutside d d' X)
    {o : Nat} (ho : o + 8 ≤ 92032)
    (hX : ∀ p, X p → p.toNat < (F m).toNat + o ∨ (F m).toNat + o + 8 ≤ p.toNat) : fw m d' o = fw m d o := by
  have hg := f_add hpre (o := o) (by omega)
  obtain ⟨-, -, h2, h3, -, h5⟩ := gp hpre
  refine hf.word fun j hj h => ?_
  have := hX _ h
  rw [toNat_add_ofNat _ _ (by omega), hg] at this
  omega

/-- **What every point keeps**, through writes below the aligned area missing the constants. -/
theorem fx_keep {m : MachineData} (hpre : Pre m) {st st' : MachineState} (hF : Fx m st) {X : BitVec 64 → Prop}
    (hf : SameOutside st.data.dmem st'.data.dmem X) (hX : ∀ p, X p → Lo m p ∧ Cs m p)
    (hrbp : st'.data.regs.get64 .rbp = st.data.regs.get64 .rbp) (hdf : st'.data.df = st.data.df)
    (hk : Kept st.data.dmem st'.data.dmem) : Fx m st' := by
  obtain ⟨-, h1, h2, h3, h4, h5⟩ := gp hpre
  have hc : ∀ o, (o = 32 ∨ (80 ≤ o ∧ o + 8 ≤ 104)) → fw m st'.data.dmem o = fw m st.data.dmem o := fun o ho =>
    fw_keep hpre hf (by omega) fun p hp => by
      have := (hX p hp).2
      unfold Cs at this
      omega
  refine ⟨hrbp.trans hF.rbp, hF.cf.keep hf (fun p hp i hi h => ?_) hdf hk, (hc 32 (by omega)).trans hF.c32,
    (hc 80 (by omega)).trans hF.c80, (hc 88 (by omega)).trans hF.c88, (hc 96 (by omega)).trans hF.c96⟩
  have hx := (hX _ h).1
  unfold Lo at hx
  have hp8 : p.1 + 8 ≤ 56 := by
    simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact Nat.le_of_ble_eq_true rfl
  rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at hx
  omega

theorem slot_eq {m : MachineData} {i : Nat} (h : sOf m ≤ i) :
    slotA m i = outS m + BitVec.ofNat 64 (5184 * (i - sOf m)) := by
  unfold outS slotA
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 5184 * sOf m + 5184 * (i - sOf m) = 5184 * i by omega]

/-- Slot `i`'s byte `o` as a number. -/
theorem slot_nat {m : MachineData} (hpre : Pre m) {i o : Nat} (h1 : sOf m ≤ i) (h2 : i < eOf m) (ho : o < 5184) :
    (slotA m i + BitVec.ofNat 64 o).toNat = (outS m).toNat + 5184 * (i - sOf m) + o := by
  have o0 := hpre.oNw
  unfold NoWrap oN at o0
  have : 5184 * (i - sOf m) + 5184 ≤ 5184 * (eOf m - sOf m) := by
    rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)
  rw [slot_eq h1, BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega)]
  omega

/-- **The items done**, through writes below the aligned area. -/
theorem dn_keep {c : Cf} {m : MachineData} (hpre : Pre m) {i : Nat} (hi : i ≤ eOf m) {d d' : DataMem}
    (hD : Dn c m i d) {X : BitVec 64 → Prop} (hf : SameOutside d d' X) (hX : ∀ p, X p → Lo m p) : Dn c m i d' := by
  obtain ⟨-, h1, h2, h3, h4, h5⟩ := gp hpre
  have o0 := hpre.oNw
  have oK := hpre.oK
  unfold NoWrap at o0
  unfold Apart at oK
  unfold oN at o0 oK
  refine ⟨fun i' h1' h2' w hw => ?_, hD.frame.trans hf |>.mono fun p h => h.elim id fun h => .inr ?_⟩
  · rw [← hD.done i' h1' h2' w hw]
    refine hf.word fun j hj h => ?_
    have hx := hX _ h
    unfold Lo at hx
    have hs := slot_nat hpre (o := 8 * w) h1' (by omega) (by omega)
    rw [toNat_add_ofNat _ _ (by omega), hs] at hx
    have : 5184 * (i' - sOf m) + 5184 ≤ 5184 * (eOf m - sOf m) := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)
    omega
  · have hx := hX p h
    unfold Lo at hx
    rw [inRange_iff (by omega)]
    omega

/-- **The accumulator**, through writes missing it. -/
theorem acc_keep {c : Cf} {m : MachineData} (hpre : Pre m) {i n : Nat} {d d' : DataMem} (hA : Acc c m i n d)
    {X : BitVec 64 → Prop} (hf : SameOutside d d' X)
    (hX : ∀ p, X p → p.toNat < (F m).toNat + 1568 ∨ (F m).toNat + 6752 ≤ p.toNat) : Acc c m i n d' := fun w hw =>
  (fw_keep hpre hf (by omega) fun p hp => by have := hX p hp; omega).trans (hA w hw)

section
variable [XHostV]

/-! ## The prologue -/

/-- The pushes and the return address, from the entry walk. -/
theorem cf_entry {m : MachineData} {st : MachineState}
    (hw : ∀ o, o + 8 ≤ 56 → word st.data.dmem (SA m + BitVec.ofNat 64 o) =
      (loadSym wE.S0.mem 0 o 8).eval (Env.ofMachine m [(SA m, 56)] (fun _ => 0) 0))
    (hmS : Mapped m.dmem (SA m) 56) (hdf : st.data.df = m.df) (hk : Kept m.dmem st.data.dmem) :
    CallFrame m (SA m) (ws m) st.data := by
  ok_split wE_ok with a1 a2 a3 hsv a5 a6
  refine ⟨fun p hp => ?_, hdf, hk⟩
  simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (hw 0 (by decide)).trans (by rw [beq_iff_eq.mp (List.all_eq_true.mp hsv 0 (by simp))]; rfl)
  · exact (hw 8 (by decide)).trans (by rw [beq_iff_eq.mp (List.all_eq_true.mp hsv 1 (by simp))]; rfl)
  · exact (hw 16 (by decide)).trans (by rw [beq_iff_eq.mp (List.all_eq_true.mp hsv 2 (by simp))]; rfl)
  · exact (hw 24 (by decide)).trans (by rw [beq_iff_eq.mp (List.all_eq_true.mp hsv 3 (by simp))]; rfl)
  · exact (hw 32 (by decide)).trans (by rw [beq_iff_eq.mp (List.all_eq_true.mp hsv 4 (by simp))]; rfl)
  · exact (hw 40 (by decide)).trans (by rw [beq_iff_eq.mp (List.all_eq_true.mp hsv 5 (by simp))]; rfl)
  · refine (hw 48 (by decide)).trans ?_
    rw [beq_iff_eq.mp wE_ret]
    show (Env.ofMachine m [(SA m, 56)] (fun _ => 0) 0).load 0 48 8 = _
    rw [load_eq (r := 0) rfl hmS (by decide), sa48]

omit [XHostV] in
theorem rsp_prologue (m : MachineData) :
    BinOp.apply .sub .W64 (BinOp.apply .and .W64 (SA m) (BitVec.ofNat 64 18446744073709551584))
      (BitVec.ofNat 64 32) = F m + BitVec.ofNat 64 92000 := by
  simp only [BinOp.apply, low_W64, ext_W64]
  unfold F
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, Width.bits]
  generalize (SA m &&& BitVec.ofNat 64 18446744073709551584).toNat = a
  omega

/-- **The prologue**: the first item's head, or the exit. -/
theorem entry {k : Nat} (hp : Placed code k) {c : Cf} {m : MachineData} (hpre : Pre m) :
    Eventually (stepX) (fun st => H32 k c m (sOf m) st ∨ X516 k c m st) ⟨m, Host.addrOf k⟩ := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := gp hpre
  obtain ⟨hmS, hnS⟩ := mapSA hpre (Kept.refl m.dmem)
  pre_facts hpre
  let E0 := Env.ofMachine m [(SA m, 56)] (fun _ => 0) 0
  have hwf0 : E0.WF := by env_auto
  have hm0 : Match E0 SE m := by match_auto using [SE] [sa48]
  ok_split wE_ok with hsp1 hbp1 hkp1 hsv1 hww1 hrg1
  walk_leaves hp wE hwf0 rfl hm0 [] as st1 hm1 hc1 hpc1
  have hf1 := frR hm1 hwf0 hww1 (r := 0) (b := SA m) (sz := 56) rfl (by decide)
  have hk1 : Kept m.dmem st1.data.dmem := hm1.kept hwf0
  have hcf1 := cf_entry (fun o ho => hm1.word hwf0 (r := 0) (sz := 56) (by rw [hrg1]; rfl) rfl ho) hmS hm1.df hk1
  have hrsp1 : rspOf st1.data = F m + BitVec.ofNat 64 92000 := by
    rw [show rspOf st1.data = _ from reg_of hm1 hsp1]
    show BinOp.apply .sub .W64 (BinOp.apply .and .W64 ((Sym.ptr 0 0).eval E0) (BitVec.ofNat 64 18446744073709551584))
      (BitVec.ofNat 64 32) = _
    rw [ptr0 rfl]
    exact rsp_prologue m
  have hrbp1 : st1.data.regs.get64 .rbp = SA m + BitVec.ofNat 64 40 := by reg_auto []
  have hst1 : SameOutside m.dmem st1.data.dmem (InRange (T0 m) 93888) := by frame_auto [hf1]
  have kC := hpre.cK
  rw [Apart] at kC
  have hcl1 : ∀ o, o + 8 ≤ 40 → word st1.data.dmem (clo m + BitVec.ofNat 64 o) = cw m o := fun o ho => by
    keep_auto [hst1]
  obtain ⟨hmF, hnF⟩ := mapF hpre hk1
  rw [NoWrap] at hnF
  have hmC := hpre.cMap.of_kept hk1
  have hmS1 := hmS.of_kept hk1
  let EP := Env.ofMachine st1.data [(F m, 92032), (SA m, 56), (clo m, 40)] (fun _ => 0) 0
  have hwfP : EP.WF := by env_auto
  have hl1 : ∀ o, o + 8 ≤ 40 → (Sym.load 2 o 8).eval EP = cw m o :=
    fun o ho => (load_eq (r := 2) rfl hmC ho).trans (hcl1 o ho)
  have hrdi : st1.data.regs.get64 .rdi = clo m := reg_all hm1 hkp1 (by simp)
  have hrsi : st1.data.regs.get64 .rsi = m.regs.get64 .rsi := reg_all hm1 hkp1 (by simp)
  have hrdx : st1.data.regs.get64 .rdx = m.regs.get64 .rdx := reg_all hm1 hkp1 (by simp)
  have hmP : Match EP SP st1.data := by match_auto using [SP] [hrsp1, hrbp1, hrdi]
  ok_split wP_ok with f0 ww0 rg0 f1 rbx1 r121 r131 r141 r151 s32 s80 s88 s96 ww1 rg1
  have hcf : ∀ (st' : MachineState) {S : SState}, Match EP S st'.data → ∀ {lim : List (Nat × Nat × Nat)},
      writesWithin S lim = true → limIn lim 0 92032 = true →
      SameOutside st1.data.dmem st'.data.dmem (limF m lim) ∧ CallFrame m (SA m) (ws m) st'.data := by
    intro st' S hm' lim hw hin
    have hf := frW hm' hwfP hw rfl hin
    exact ⟨hf, hcf1.keep hf (fun p hp i hi h => by
      have := limF_lo g1 hin _ h
      unfold Lo at this
      have hp8 : p.1 + 8 ≤ 56 := by
        simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact Nat.le_of_ble_eq_true rfl
      rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)]
        at this
      omega) hm'.df (hm'.kept hwfP)⟩
  have hdn : ∀ {d : DataMem} {lim : List (Nat × Nat × Nat)}, limIn lim 0 92032 = true →
      SameOutside st1.data.dmem d (limF m lim) → SameOutside m.dmem d (Wr m (sOf m)) := fun hin hf =>
    (hst1.trans hf).mono fun p h => .inr (h.elim id fun h => by
      have := limF_lo g1 hin _ h
      unfold Lo at this
      rw [inRange_iff (by omega)]
      omega)
  walk_leaves hp wP hwfP hpc1 hmP []
  · -- An empty range.
    have hes : eOf m ≤ sOf m := by unfold sOf eOf; leaf_nat hc [hrsi, hrdx]
    obtain ⟨hf2, hcf2⟩ := hcf st' hm' ww0 (by decide)
    unfold frOk at f0
    ok_split f0 with hsp0 hbp0
    refine .done _ (.inr ⟨hpc', by reg_auto [], by reg_auto [], hcf2,
      ⟨fun i h1 h2 => absurd h2 (by omega), ?_⟩⟩)
    rw [show Wr m (eOf m) = Wr m (sOf m) by unfold Wr; rw [Nat.sub_eq_zero_of_le hes, Nat.sub_self]]
    exact hdn (by decide) hf2
  · -- The first item's head.
    have hlt : sOf m < eOf m := by unfold sOf eOf; leaf_nat hc [hrsi, hrdx]
    obtain ⟨hf2, hcf2⟩ := hcf st' hm' ww1 (by decide)
    unfold frOk at f1
    ok_split f1 with hsp2 hbp2
    have hW : ∀ o, o + 8 ≤ 92032 → fw m st'.data.dmem o = (loadSym wP.S1.mem 0 o 8).eval EP :=
      fun o ho => hm'.word hwfP (r := 0) (sz := 92032) (by rw [rg1]; rfl) rfl ho
    refine .done _ (.inl ⟨hpc', ⟨Nat.le_refl _, hlt, by reg_auto [], (reg_of hm' r121).trans rfl,
      ⟨by reg_auto [], hcf2, ?_, ?_, ?_, ?_⟩, ⟨fun i h1 h2 => absurd h2 (by omega), hdn (by decide) hf2⟩⟩,
      ?_, by reg_auto [], ?_, ?_⟩)
    · rw [hW 32 (by decide), s32]; exact hl1 24 (by decide)
    · rw [hW 80 (by decide), s80]; exact hl1 8 (by decide)
    · rw [hW 88 (by decide), s88]; exact hl1 32 (by decide)
    · rw [hW 96 (by decide), s96]; exact hrdx
    · rw [reg_of hm' rbx1, show (Sym.reg .rsi).eval EP = _ from hrsi]
      exact BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat]; exact (Nat.mod_eq_of_lt (m.regs.get64 .rsi).isLt).symm)
    · rw [reg_of hm' r141]; exact hl1 8 (by decide)
    · rw [reg_of hm' r151]; exact hl1 16 (by decide)

end

end

end X86.Pilot.NC4Steps1
