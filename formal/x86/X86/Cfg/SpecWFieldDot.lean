module

public import X86.Cfg.SpecWFieldMul
public import X86.Cfg.SpecWLeaf
public import X86.Cfg.Tac2
public import X86.Pilot.FieldDot

/-!
# `field::dot`, every step's writes confined

The pilot's steps and contract over `wstep (Wt m)`, `Wt m` the stack below the return address (its postcondition's
frame); `mul_unreduced`'s accumulator in the frame (`inG`), `field::mul` writing nothing.
-/

@[expose] public section

namespace X86.Pilot.FieldDot

open X86.Sym X86.Code.F.Field_dot_132b9ce2

theorem wE_w : allWithin (run code jumps [10] 0 SE) [(0, 0, 48)] = true := by decide +kernel
theorem wP_w : allWithin (run code jumps [45, 155, 167] 10 SG) [(0, 0, 864)] = true := by decide +kernel
theorem wL_w : allWithin (run code jumps [] 45 SL) [(0, 0, 864)] = true := by decide +kernel
theorem wR_w : allWithin (run code jumps [45, 155, 167] 66 SG) [(0, 0, 864)] = true := by decide +kernel
theorem wT_w : allWithin (run code jumps [] 155 ST) [(0, 0, 864)] = true := by decide +kernel
theorem wU_w : allWithin (run code jumps [155, 167] 162 SG) [(0, 0, 864)] = true := by decide +kernel
theorem wX_w : allWithin (run code jumps [] 167 SX) [(0, 0, 48)] = true := by decide +kernel

section
variable [XHostV]

/-- What every step may write: the stack below the return address. -/
def Wt (m : MachineData) : BitVec 64 → Prop := InRange (T m) 944

theorem covG {m : MachineData} (hpre : Pre m) (a : BitVec 64) (h1 : (G m).toNat + 0 ≤ a.toNat)
    (h2 : a.toNat < (G m).toNat + 864) : Wt m a := by
  obtain ⟨hsa, hg, ht⟩ := geo hpre
  have k0 := hpre.kNw
  have hl := hpre.kLo
  unfold NoWrap at k0
  exact inRange_of_nat (x := T m) (n := 944) (by omega_only [k0]) (by omega_only [hg, ht, hl, h1])
      (by omega_only [hg, ht, hl, h2])

theorem covSA {m : MachineData} (hpre : Pre m) (a : BitVec 64) (h1 : (SA m).toNat + 0 ≤ a.toNat)
    (h2 : a.toNat < (SA m).toNat + 48) : Wt m a := by
  obtain ⟨hsa, hg, ht⟩ := geo hpre
  have k0 := hpre.kNw
  have hl := hpre.kLo
  unfold NoWrap at k0
  exact inRange_of_nat (x := T m) (n := 944) (by omega_only [k0]) (by omega_only [hsa, ht, hl, h1])
      (by omega_only [hsa, ht, hl, h2])

/-- A range of the frame. -/
theorem inG {m : MachineData} (hpre : Pre m) {o n : Nat} (hon : o + n ≤ 864) {q : BitVec 64}
    (h : InRange (G m + BitVec.ofNat 64 o) n q) : Wt m q := by
  have hgn := nG hpre
  have h' := h.widen0 hon hgn
  rw [inRange_iff hgn] at h'
  exact covG hpre q (by omega_only [h']) (by omega_only [h'])

end

end X86.Pilot.FieldDot

namespace X86.Pilot.FieldDot

open X86.Sym X86.Model X86.Code.F.Field_dot_132b9ce2
open X86.Pilot.MulUnreduced (kar)
open X86.Pilot.XmulXAt (redX redX_eval)
open X86.Pilot.ReduceMap (red64)
open X86.Pilot.EndRun (and_m32 mapped_sub)
open X86.Pilot.VecLanes (lanes4_lane)
open X86.Pilot.LayerMulAdd (xor128)

section
variable [XHostV]

/-- **The prologue**: the saves pushed, the frame aligned. -/
theorem proW {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) :
    Eventually (wstep (Wt m)) (P10 k m) ⟨m, Host.addrOf k⟩ := by
  obtain ⟨hsa, hg, ht⟩ := geo hpre
  have k0 := hpre.kNw
  have hl := hpre.kLo
  unfold NoWrap at k0
  have hmS : Mapped m.dmem (SA m) 56 := mapped_sub hpre.kMap hpre.kNw (by omega) (by omega)
  have hnS : NoWrap (SA m) 56 := by unfold NoWrap; omega
  let E := Env.ofMachine m [(SA m, 56)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨hmS, hnS⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E SE m :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨((eval_ptr rfl 48).trans (sa48 m)).symm, trivial⟩ trivial trivial trivial
  have hok := wE_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨hsp1, hbp1⟩, hr4⟩, hsv1⟩, hww1⟩, hrg1⟩ := hok
  refine walk_thenW hp wE hwf (by walk_ret)
    (allWithin_box wE wE_w (r := 0) (lo := 0) (hi := 48) rfl (by decide) (covSA hpre)) rfl hm ⟨fun st1 ⟨hm1, _, hpc1⟩
        => .done _ ?_, trivial⟩
  have hf1 := hm1.sameOutside_range hwf hww1 (r := 0) (sz := 56) (lo := 0) (hi := 48) rfl (hnS.mono (by decide))
    (by decide)
  simp only [BitVec.add_zero, Nat.sub_zero] at hf1
  have hreg : ∀ q ∈ [Reg64.rdi, .rsi, .rdx, .rcx], st1.data.regs.get64 q = m.regs.get64 q := fun q hq =>
    hm1.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp hr4 q hq))
  refine ⟨hpc1, ?_, hreg .rdi (by simp), hreg .rsi (by simp), hreg .rdx (by simp), hreg .rcx (by simp),
    ⟨(hm1.regs .rbp _ hbp1).trans (eval_ptr rfl 40), fun i hi => ?_, ?_, hm1.df, hm1.kept hwf,
      hf1.mono fun p h => ?_⟩⟩
  · rw [show rspOf st1.data = _ from hm1.regs .rsp _ hsp1]
    show BinOp.apply .sub .W64 (BinOp.apply .and .W64 ((Sym.ptr 0 0).eval E) (BitVec.ofNat 64 18446744073709551584))
      (BitVec.ofNat 64 832) = _
    rw [show (Sym.ptr 0 0).eval E = SA m from (eval_ptr rfl 0).trans (BitVec.add_zero _)]
    simp only [BinOp.apply, low_W64, ext_W64]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, and_m32, g_add hpre (by decide), hg, hsa, BitVec.toNat_ofNat]
    simp only [Width.bits]
    omega
  · rw [hm1.word hwf (r := 0) (o := 8 * i) (sz := 56) (by rw [hrg1]; rfl) rfl (by omega),
      beq_iff_eq.mp (List.all_eq_true.mp hsv1 i (by simp; omega))]
    rfl
  · rw [hf1.word fun j hj h => by
      rw [inRange_iff (show NoWrap (SA m) 48 by unfold NoWrap; omega),
        toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at h
      omega, sa48]
    rfl
  · rw [inRange_iff (show NoWrap (SA m) 48 by unfold NoWrap; omega)] at h
    exact (inRange_iff (show NoWrap (T m) 944 by unfold NoWrap; omega)).mpr ⟨by omega, by omega⟩

/-- **To the loops**: an empty slice's zero, the first chunk's head, or (no chunk) the tail's. -/
theorem toLoopW {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) (st : MachineState) (hP : P10 k m st) :
    Eventually (wstep (Wt m)) (fun s => EX k m s ∨ VH k m 0 s ∨ TH k m 0 s) st := by
  have hn60 := n60 hpre
  have hwf := wf_EG hpre hP.fix.kept 0
  have hm := match_EG hpre 0 hP.rsp
  let E := EG m st.data 0
  have hsi : E.regs .rsi = m.regs.get64 .rsi := hP.rsi
  have hcx : E.regs .rcx = m.regs.get64 .rcx := hP.rcx
  have hz : ∀ (q : Reg64) (b : Bool), E.regs q = m.regs.get64 q →
      (SBool.cmp .eq .W64 (.bin .and .W64 (.reg q) (.reg q)) (.lit 0)).eval E = b →
      (b = true ↔ (m.regs.get64 q).toNat = 0) := by
    intro q b hq hb
    simp only [SBool.eval, CmpOp.apply, low_W64, Sym.eval, BinOp.apply, ext_W64, BitVec.and_self, hq] at hb
    rw [← hb, beq_iff_eq]
    constructor
    · intro h; rw [h]; rfl
    · intro h; exact BitVec.eq_of_toNat_eq (by rw [h]; rfl)
  have h7 : ∀ b : Bool, (tC (.reg .rsi)).eval E = b → (b = true ↔ nOf m % 8 = 0) := by
    intro b hb
    simp only [tC, SBool.eval, CmpOp.apply, low_W64, Sym.eval, BinOp.apply, ext_W64, hsi] at hb
    rw [← hb, beq_iff_eq]
    constructor
    · intro h; have := congrArg BitVec.toNat h
      rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, show (7 : Nat) % 2 ^ 64 = 2 ^ 3 - 1 from rfl,
        Nat.and_two_pow_sub_one_eq_mod] at this
      unfold nOf; simpa using this
    · intro h; apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, show (7 : Nat) % 2 ^ 64 = 2 ^ 3 - 1 from rfl,
        Nat.and_two_pow_sub_one_eq_mod]
      unfold nOf at h; simpa using h
  have h3 : ∀ b : Bool, (SBool.cmp .eq .W64 (.bin .shr .W64 (.reg .rsi) (.lit 3)) (.lit 0)).eval E = b →
      (b = true ↔ nb m = 0) := by
    intro b hb
    simp only [SBool.eval, CmpOp.apply, low_W64, Sym.eval, BinOp.apply, ext_W64, hsi,
      show shiftCount .W64 (BitVec.ofNat 64 3) = 3 from rfl] at hb
    rw [← hb, beq_iff_eq]
    have e : ((m.regs.get64 .rsi).ushiftRight 3).toNat = nb m := by
      rw [show ∀ y : BitVec 64, y.ushiftRight 3 = y >>> 3 from fun _ => rfl, BitVec.toNat_ushiftRight,
        Nat.shiftRight_eq_div_pow]; rfl
    constructor
    · intro h; rw [← e, h]; rfl
    · intro h; exact BitVec.eq_of_toNat_eq (by rw [e, h]; rfl)
  have hne : ∀ b : Bool, (SBool.not (SBool.cmp .eq .W64 (.reg .rsi) (.reg .rcx))).eval E = b →
      (b = true ↔ nOf m ≠ mOf m) := by
    intro b hb
    simp only [SBool.eval, CmpOp.apply, low_W64, Sym.eval, hsi, hcx] at hb
    rw [← hb, Bool.not_eq_true', beq_eq_false_iff_ne]
    unfold nOf mOf
    exact ⟨fun h h' => h (BitVec.eq_of_toNat_eq h'), fun h h' => h (congrArg BitVec.toNat h')⟩
  have hok := wP_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨h15a, h12a⟩, hkA⟩, hmA⟩, ⟨⟨⟨h15b, h12b⟩, hkB⟩, hmB⟩⟩, ⟨⟨⟨⟨⟨⟨⟨h15c, h12c⟩, h13c⟩, hbxc⟩, h14c⟩, hkC⟩,
    hcntc⟩, hwwc⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨h12d, h13d⟩, h14d⟩, hbxd⟩, h15d⟩, hkD⟩, hnd⟩, hzd⟩, hwwd⟩⟩ := hok
  have hrbp : ∀ (S : SState) (st' : MachineState), Match E S st'.data → keepG S = true →
      st'.data.regs.get64 .rbp = st.data.regs.get64 .rbp := fun S st' hm' hk =>
    hm'.regs .rbp _ (keepG_eq hk).2.1
  have hrsp : ∀ (S : SState) (st' : MachineState), Match E S st'.data → keepG S = true →
      rspOf st'.data = G m + BitVec.ofNat 64 32 := fun S st' hm' hk =>
    (hm'.regs .rsp _ (keepG_eq hk).1).trans (eval_ptr rfl 32)
  have zero : ∀ (S : SState) (st' : MachineState), Match E S st'.data → keepG S = true → S.mem = [] →
      S.reg .r15 = some (.lit 0) → S.reg .r12 = some (.lit 0) → (nOf m = 0 ∨ mOf m = 0) →
      st'.pc = Host.addrOf (k + 167) →
      EX k m st' := by
    intro S st' hm' hk hmem h15 h12 h0 hpc
    have hd : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf hmem
    have hrv : ∀ c, rv m c = 0 := fun c => by unfold rv; simp [h0]
    exact ⟨hpc, (hm'.regs .r15 _ h15).trans (hrv 0).symm, (hm'.regs .r12 _ h12).trans (hrv 1).symm,
      fix_keep hpre hP.fix (X := fun _ => False) (fun p _ => by rw [hd]) (fun _ h => h.elim) (hrbp S st' hm' hk)
        hm'.df (hm'.kept hwf)⟩
  refine walk_thenW hp wP hwf (by walk_ret)
    (allWithin_box wP wP_w (r := 0) (lo := 0) (hi := 864) rfl (by decide) (covG hpre)) hP.pc hm ⟨fun st' ⟨hm', hc,
        hpc'⟩ => .done _ (.inl ?_),
    fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl ?_), fun _ ⟨_, hc, _⟩ => ?_, fun _ ⟨_, hc, _⟩ => ?_,
    fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr (.inr ?_)), fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr (.inl ?_)), trivial⟩
  · exact zero _ st' hm' hkA hmA h15a h12a (.inl ((hz .rsi _ hsi hc.1).mp rfl)) hpc'
  · exact zero _ st' hm' hkB hmB h15b h12b (.inr ((hz .rcx _ hcx hc.1).mp rfl)) hpc'
  · exfalso
    have h1 := (hne _ hc.1).mp rfl
    have h2 : mOf m ≠ 0 := fun h => absurd ((hz .rcx _ hcx hc.2.1).mpr h) (by decide)
    have h3 : nOf m ≠ 0 := fun h => absurd ((hz .rsi _ hsi hc.2.2.1).mpr h) (by decide)
    exact h1 (hpre.eq h3 h2)
  · exfalso
    have h1 := (h7 _ hc.1).mp rfl
    have h2 := (h3 _ hc.2.1).mp rfl
    have h4 : nOf m ≠ 0 := fun h => absurd ((hz .rsi _ hsi hc.2.2.2.2.1).mpr h) (by decide)
    unfold nb at h2
    omega
  · -- No chunk: the tail.
    have h1 : nOf m % 8 ≠ 0 := fun h => absurd ((h7 _ hc.1).mpr h) (by decide)
    have h2 := (h3 _ hc.2.1).mp rfl
    have h4 : nOf m ≠ 0 := fun h => absurd ((hz .rsi _ hsi hc.2.2.2.2.1).mpr h) (by decide)
    have h5 : mOf m ≠ 0 := fun h => absurd ((hz .rcx _ hcx hc.2.2.2.1).mpr h) (by decide)
    have heq : mOf m = nOf m := (hpre.eq h4 h5).symm
    have hsiN : ((Sym.reg .rsi).eval E).toNat = nOf m := congrArg BitVec.toNat hsi
    have hf := frG hpre hm' hwf hwwc (by decide) (by decide)
    refine ⟨hpc', by omega, heq, (hm'.regs .r13 _ h13c).trans rfl, ?_, ?_, ?_, ?_, ?_,
      hrsp _ st' hm' hkC, fix_keep hpre hP.fix hf (fun _ h => h) (hrbp _ st' hm' hkC) hm'.df (hm'.kept hwf)⟩
    · rw [hm'.regs .r14 _ h14c, bT_eval E _ _ (by rw [hsiN]; exact hn60), hsiN]
      exact congrArg (· + _) hP.rdi
    · rw [hm'.regs .rbx _ hbxc, bT_eval E _ _ (by rw [hsiN]; exact hn60), hsiN]
      exact congrArg (· + _) hP.rdx
    · rw [hm'.word hwf (r := 0) (o := 64) (sz := 864) (by rw [(keepG_eq hkC).2.2]; rfl) rfl (by decide), hcntc,
        cnt_eval, hsiN]
    · rw [hm'.regs .r15 _ h15c]
      simp only [part, h2, vsum, xs, BitVec.xor_zero]
      rfl
    · rw [hm'.regs .r12 _ h12c]
      simp only [part, h2, vsum, xs, BitVec.xor_zero]
      rfl
  · -- The first chunk's head.
    have h2 : nb m ≠ 0 := fun h => absurd ((h3 _ hc.1).mpr h) (by decide)
    have h4 : nOf m ≠ 0 := fun h => absurd ((hz .rsi _ hsi hc.2.2.2.1).mpr h) (by decide)
    have h5 : mOf m ≠ 0 := fun h => absurd ((hz .rcx _ hcx hc.2.2.1).mpr h) (by decide)
    have hsiN : ((Sym.reg .rsi).eval E).toNat = nOf m := congrArg BitVec.toNat hsi
    have hf := frG hpre hm' hwf hwwd (by decide) (by decide)
    have hrg := (keepG_eq hkD).2.2
    refine ⟨hpc', by omega, (hpre.eq h4 h5).symm, (hm'.regs .r12 _ h12d).trans rfl, ?_,
      (hm'.regs .r14 _ h14d).trans hP.rdi, (hm'.regs .rbx _ hbxd).trans hP.rdx,
      (hm'.regs .r13 _ h13d).trans (eval_ptr rfl 448), hrsp _ st' hm' hkD, ?_, fun p hp w hw => ?_,
      fix_keep hpre hP.fix hf (fun _ h => h) (hrbp _ st' hm' hkD) hm'.df (hm'.kept hwf)⟩
    · rw [hm'.regs .r15 _ h15d, nb_eval, hsiN]
      rfl
    · rw [hm'.word hwf (r := 0) (o := 56) (sz := 864) (by rw [hrg]; rfl) rfl (by decide), hnd]
      exact hsi
    · have hz' := List.all_eq_true.mp (List.all_eq_true.mp hzd p (List.mem_range.mpr hp)) w (List.mem_range.mpr hw)
      have hsl : sl p + 8 * w + 8 ≤ 864 := by
        obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨
          p = 7 := by omega
        all_goals simp only [sl, List.getD_cons_zero, List.getD_cons_succ]; omega
      rw [hm'.word hwf (r := 0) (o := sl p + 8 * w) (sz := 864) (by rw [hrg]; rfl) rfl hsl, isZW_eval E hz']
      rfl

/-- **A chunk**: copied into the frame, `mul_unreduced` called. -/
theorem vcallW {k : Nat} (hp : Placed code k) (hmul : SpecW (Labels.label mulL) MulUnreduced.Pre MulUnreduced.Wt
    MulUnreduced.Post)
    {m : MachineData} (hpre : Pre m) {t : Nat} (st : MachineState) (hH : VH k m t st) :
    Eventually (wstep (Wt m)) (AtR k m t) st := by
  obtain ⟨hsa, hg, ht⟩ := geo hpre
  have hl := hpre.kLo
  have k0 := hpre.kNw
  have a0 := hpre.aNw
  have b0 := hpre.bNw
  have aK := hpre.aK
  have bK := hpre.bK
  have ab := hpre.ab
  unfold NoWrap at k0 a0 b0
  unfold Apart at aK bK ab
  have hlt := hH.lt
  have heq := hH.eqn
  rw [heq] at b0 bK ab
  have hnb : 128 * t + 128 ≤ 16 * nOf m := by unfold nb at hlt; omega
  have hA : (aP m + BitVec.ofNat 64 (128 * t)).toNat = (aP m).toNat + 128 * t := toNat_add_ofNat _ _ (by omega)
  have hB : (bP m + BitVec.ofNat 64 (128 * t)).toNat = (bP m).toNat + 128 * t := toNat_add_ofNat _ _ (by omega)
  have hkd := hH.fix.kept
  have hbM : Mapped m.dmem (bP m) (16 * nOf m) := heq ▸ hpre.bMap
  have hbN : NoWrap (bP m) (16 * nOf m) := by unfold NoWrap; omega
  have hmA : Mapped st.data.dmem (aP m + BitVec.ofNat 64 (128 * t)) 128 := (hpre.aMap.shift hnb).of_kept hkd
  have hmB : Mapped st.data.dmem (bP m + BitVec.ofNat 64 (128 * t)) 128 := (hbM.shift hnb).of_kept hkd
  have hnA : NoWrap (aP m + BitVec.ofNat 64 (128 * t)) 128 := hpre.aNw.shift hnb (by decide)
  have hnB : NoWrap (bP m + BitVec.ofNat 64 (128 * t)) 128 := hbN.shift hnb (by decide)
  let E := EL m st.data t (Host.addrOf (k + 66)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨mG hpre hkd, nG hpre⟩, ⟨hmA, hnA⟩, ⟨hmB, hnB⟩, trivial⟩ (by
      have h1 : Apart (G m) 864 (aP m + BitVec.ofNat 64 (128 * t)) 128 := by unfold Apart; rw [hA]; omega
      have h2 : Apart (G m) 864 (bP m + BitVec.ofNat 64 (128 * t)) 128 := by unfold Apart; rw [hB]; omega
      have h3 : Apart (aP m + BitVec.ofNat 64 (128 * t)) 128 (bP m + BitVec.ofNat 64 (128 * t)) 128 := by
        unfold Apart; rw [hA, hB]; omega
      simp [E, h1, h2, h3])
  have h0 : Match E (init [864, 128, 128] [(.rsp, .ptr 0 32)]) st.data :=
    match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨hH.rsp.trans (eval_ptr rfl 32).symm, trivial⟩ trivial trivial trivial
  have hm : Match E SL st.data := by
    refine ((h0.withAlign (r := 0) (k := 5) ?_).withAlias ?_).withAlias ?_
    · rw [Env.base_eq (b := G m) (n := 864) rfl, hg]; omega
    · show BinOp.apply .add .W64 (st.data.regs.get64 .r14) (st.data.regs.get64 .r12) = E.base 1 + BitVec.ofInt 64 0
      rw [Env.base_eq (b := aP m + BitVec.ofNat 64 (128 * t)) (n := 128) rfl, hH.r14, hH.r12]
      simp only [BinOp.apply, low_W64, ext_W64]
      exact (BitVec.add_zero _).symm
    · show BinOp.apply .add .W64 (st.data.regs.get64 .rbx) (st.data.regs.get64 .r12) = E.base 2 + BitVec.ofInt 64 0
      rw [Env.base_eq (b := bP m + BitVec.ofNat 64 (128 * t)) (n := 128) rfl, hH.rbx, hH.r12]
      simp only [BinOp.apply, low_W64, ext_W64]
      exact (BitVec.add_zero _).symm
  have hok := wL_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hdi, hsi⟩, hdx⟩, hsp⟩, hk6⟩, hcp⟩, hsk⟩, hww⟩, hrg⟩ := hok
  refine walk_thenW hp wL hwf (by walk_ret)
    (allWithin_box wL wL_w (r := 0) (lo := 0) (hi := 864) rfl (by decide) (covG hpre)) hH.pc hm ⟨fun st1 ⟨hm1, _,
        hpc1⟩ => ?_, trivial⟩
  have hnG := nG hpre
  have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (G m) 864) := by
    have h := hm1.sameOutside_range hwf hww (r := 0) (sz := 864) (lo := 24) (hi := 576) rfl (hnG.mono (by decide))
      (by decide)
    exact h.mono fun p hp => hp.widen (by decide) hnG (by decide)
  have hk1 : Kept m.dmem st1.data.dmem := hkd.trans (hm1.kept hwf)
  have hreg : ∀ q ∈ kept6, st1.data.regs.get64 q = st.data.regs.get64 q := fun q hq =>
    hm1.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp hk6 q hq))
  have hs1 : MulUnreduced.selfOf st1.data = G m + BitVec.ofNat 64 320 := (hm1.regs .rsi _ hsi).trans (eval_ptr rfl 320)
  have hr1 : MulUnreduced.rhsOf st1.data = G m + BitVec.ofNat 64 448 := (hm1.regs .rdx _ hdx).trans hH.r13
  have ho1 : MulUnreduced.outOf st1.data = G m + BitVec.ofNat 64 576 := (hm1.regs .rdi _ hdi).trans (eval_ptr rfl 576)
  have hk1' : rspOf st1.data = G m + BitVec.ofNat 64 24 := (hm1.regs .rsp _ hsp).trans (eval_ptr rfl 24)
  have gs := g_add hpre (o := 320) (by decide)
  have gr := g_add hpre (o := 448) (by decide)
  have go := g_add hpre (o := 576) (by decide)
  have gk := g_add hpre (o := 24) (by decide)
  have hmT : ∀ o n', o + n' ≤ 864 → Mapped st1.data.dmem (G m + BitVec.ofNat 64 o) n' := fun o n' h =>
    (mG hpre hk1).shift h
  have hpreM : MulUnreduced.Pre st1.data := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hs1]; exact hmT 320 128 (by decide)
    · rw [hs1]; unfold NoWrap; omega
    · rw [hr1]; exact hmT 448 128 (by decide)
    · rw [hr1]; unfold NoWrap; omega
    · rw [ho1]; exact hmT 576 256 (by decide)
    · rw [ho1]; unfold NoWrap; omega
    · rw [hk1']; exact hmT 24 8 (by decide)
    · rw [hk1']; unfold NoWrap; omega
    · rw [hs1, gs, hg]; omega
    · rw [hr1, gr, hg]; omega
    · rw [ho1, go, hg]; omega
    · rw [hs1, hr1]; unfold Apart; omega
    · rw [hs1, ho1]; unfold Apart; omega
    · rw [hs1, hk1']; unfold Apart; omega
    · rw [hr1, ho1]; unfold Apart; omega
    · rw [hr1, hk1']; unfold Apart; omega
    · rw [ho1, hk1']; unfold Apart; omega
  -- A chunk's words in the frame, as `a`'s and `b`'s.
  have hcpA : ∀ e < 8, ∀ h < 2, word st1.data.dmem (G m + BitVec.ofNat 64 (320 + (16 * e + 8 * h))) =
      eW m.dmem (aP m) (8 * t + e) h := fun e he h hh => by
    have hc := List.all_eq_true.mp hcp (2 * e + h) (List.mem_range.mpr (by omega))
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    rw [show 320 + (16 * e + 8 * h) = 320 + 8 * (2 * e + h) by omega,
      hm1.word hwf (r := 0) (o := 320 + 8 * (2 * e + h)) (sz := 864) (by rw [hrg]; rfl) rfl (by omega), hc.1]
    show E.load 1 (8 * (2 * e + h)) 8 = _
    rw [load_eq (r := 1) rfl hmA (by omega)]
    unfold eW
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 128 * t + 8 * (2 * e + h) = 16 * (8 * t + e) + 8 * h by omega]
    exact hH.fix.frame.word fun i hi hin => by
      rw [inRange_iff (show NoWrap (T m) 944 by unfold NoWrap; omega),
        toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at hin
      omega
  have hcpB : ∀ e < 8, ∀ h < 2, word st1.data.dmem (G m + BitVec.ofNat 64 (448 + (16 * e + 8 * h))) =
      eW m.dmem (bP m) (8 * t + e) h := fun e he h hh => by
    have hc := List.all_eq_true.mp hcp (2 * e + h) (List.mem_range.mpr (by omega))
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    rw [show 448 + (16 * e + 8 * h) = 448 + 8 * (2 * e + h) by omega,
      hm1.word hwf (r := 0) (o := 448 + 8 * (2 * e + h)) (sz := 864) (by rw [hrg]; rfl) rfl (by omega), hc.2]
    show E.load 2 (8 * (2 * e + h)) 8 = _
    rw [load_eq (r := 2) rfl hmB (by omega)]
    unfold eW
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 128 * t + 8 * (2 * e + h) = 16 * (8 * t + e) + 8 * h by omega]
    exact hH.fix.frame.word fun i hi hin => by
      rw [inRange_iff (show NoWrap (T m) 944 by unfold NoWrap; omega),
        toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at hin
      omega
  -- The slots and the count, kept by the walk.
  have hkw : ∀ o, o + 8 ≤ 864 → loadSym wL.S0.mem 0 o 8 = .load 0 o 8 →
      word st1.data.dmem (G m + BitVec.ofNat 64 o) = word st.data.dmem (G m + BitVec.ofNat 64 o) := fun o ho h => by
    rw [hm1.word hwf (r := 0) (o := o) (sz := 864) (by rw [hrg]; rfl) rfl ho, h]
    exact load_eq (r := 0) rfl (mG hpre hkd) ho
  have hsk' := hsk
  simp only [slotsKept, Bool.and_eq_true, beq_iff_eq] at hsk'
  obtain ⟨hsl, hn56⟩ := hsk'
  refine call_leafW hpc1 hmul hpreM (fun q hq => inG hpre (o := 576) (n := 256) (by decide)
      (by unfold MulUnreduced.Wt at hq; rwa [ho1] at hq)) fun st2 hpc2 hsp2 hQ => .done _ ?_
  obtain ⟨hout, hfQ, hsvQ⟩ := hQ
  rw [ho1] at hfQ
  have hk2 : ∀ o, o + 8 ≤ 576 → word st2.data.dmem (G m + BitVec.ofNat 64 o) =
      word st1.data.dmem (G m + BitVec.ofNat 64 o) := fun o ho => hfQ.word fun i hi hin => by
    rw [inRange_iff (show NoWrap (G m + BitVec.ofNat 64 576) 256 by unfold NoWrap; omega), go,
      toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at hin
    omega
  have hsl8 : ∀ p < 8, ∀ w < 4, sl p + 8 * w + 8 ≤ 320 := fun p hp w hw => by
    obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨
      p = 7 := by omega
    all_goals simp only [sl, List.getD_cons_zero, List.getD_cons_succ]; omega
  have hcs : ∀ q, calleeSaved q = true → st2.data.regs.get64 q = st1.data.regs.get64 q := hsvQ.1
  refine ⟨hpc2, hlt, heq, (hcs .r12 rfl).trans ((hreg .r12 (by simp [kept6])).trans hH.r12),
    (hcs .r15 rfl).trans ((hreg .r15 (by simp [kept6])).trans hH.r15),
    (hcs .r14 rfl).trans ((hreg .r14 (by simp [kept6])).trans hH.r14),
    (hcs .rbx rfl).trans ((hreg .rbx (by simp [kept6])).trans hH.rbx),
    (hcs .r13 rfl).trans ((hreg .r13 (by simp [kept6])).trans hH.r13),
    hsp2.trans (by rw [hk1', BitVec.add_assoc]; rfl),
    (hk2 56 (by decide)).trans ((hkw 56 (by decide) hn56).trans hH.nW), fun p hp w hw => ?_, fun p hp w hw => ?_,
    fix_keep hpre hH.fix (hf1.trans hfQ) (fun q hq => hq.elim id fun h => ?_)
      ((hcs .rbp rfl).trans (hreg .rbp (by simp [kept6]))) (hsvQ.2.2.trans hm1.df) ((hm1.kept hwf).trans hsvQ.2.1)⟩
  · have hs := beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp hsl p (List.mem_range.mpr hp)) w
      (List.mem_range.mpr hw))
    rw [hk2 _ (by have := hsl8 p hp w hw; omega), hkw _ (by have := hsl8 p hp w hw; omega) hs]
    exact hH.slots p hp w hw
  · have hq := hout (eOf p w) (by unfold eOf; omega) (p % 2) (by omega) (w % 2) (by omega)
    rw [ho1, BitVec.add_assoc, ← BitVec.ofNat_add, show 576 + (64 * (eOf p w / 2) + 32 * (p % 2) + 16 * (eOf p w % 2) +
      8 * (w % 2)) = 576 + 32 * p + 8 * w by unfold eOf; omega] at hq
    rw [hq]
    unfold pw MulUnreduced.aW MulUnreduced.bW
    simp only [hs1, hr1, BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [hcpA _ (by unfold eOf; omega) 0 (by decide), hcpA _ (by unfold eOf; omega) 1 (by decide),
      hcpB _ (by unfold eOf; omega) 0 (by decide), hcpB _ (by unfold eOf; omega) 1 (by decide)]
  · rw [inRange_iff (show NoWrap (G m + BitVec.ofNat 64 576) 256 by unfold NoWrap; omega), go] at h
    exact (inRange_iff hnG).mpr ⟨by omega, by omega⟩

/-- **Back from a chunk**: the products XORed into the accumulators; the next chunk, or the sums reduced and the
tail's head or the exit. -/
theorem vbackW {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {t : Nat} (st : MachineState)
    (hA : AtR k m t st) : Eventually (wstep (Wt m)) (fun s => VH k m (t + 1) s ∨ TH k m 0 s ∨ EX k m s) st := by
  have hlt := hA.lt
  have heq := hA.eqn
  have hn60 := n60 hpre
  have hwf := wf_EG hpre hA.fix.kept 0
  have hm := match_EG hpre 0 hA.rsp
  let E := EG m st.data 0
  have hld : ∀ o, o + 8 ≤ 864 → (Sym.load 0 o 8).eval E = word st.data.dmem (G m + BitVec.ofNat 64 o) :=
    fun o ho => ld_EG hpre hA.fix.kept 0 ho
  have hxp : ∀ p, p < 8 → ∀ w, w < 4 → (xpT p w).eval E = accW m (t + 1) p w := fun p hp w hw => by
    show BinOp.apply .xor .W64 ((Sym.load 0 (sl p + 8 * w) 8).eval E) ((Sym.load 0 (576 + 32 * p + 8 * w) 8).eval E) = _
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [hld _ (by have := sl_le p hp w hw; omega), hld _ (by omega), hA.slots p hp w hw, hA.out p hp w hw]
    rfl
  have hred : ∀ c < 2, (redX (.vlane (vT c) 0) (.vlane (vT c) 1)).eval E =
      red64 (vsum m.dmem (aP m) (bP m) (t + 1) c 0) (vsum m.dmem (aP m) (bP m) (t + 1) c 1) := by
    intro c hc
    rw [redX_eval, vT_lane E c (by decide), vT_lane E c (by decide), ← comb m (t + 1) c 0 hc (by decide),
      ← comb m (t + 1) c 1 hc (by decide)]
    obtain rfl | rfl : c = 0 ∨ c = 1 := by omega
    · simp (disch := decide) only [yT0_eval, hxp]
    · simp (disch := decide) only [yT1_eval, hxp]
  have hn : (Sym.load 0 56 8).eval E = m.regs.get64 .rsi := (hld 56 (by decide)).trans hA.nW
  have hnN : ((Sym.load 0 56 8).eval E).toNat = nOf m := by rw [hn]; rfl
  have hnb : nb m < 2 ^ 57 := by unfold nb; omega
  have hvC : ∀ b : Bool, vC.eval E = b → (b = true ↔ t + 1 < nb m) := by
    intro b hb
    simp only [vC, subS, SBool.eval, CmpOp.apply, low_W64, Sym.eval, BinOp.apply, ext_W64] at hb
    rw [show E.regs .r15 = _ from hA.r15, show E.regs .r12 = _ from hA.r12] at hb
    rw [← hb, Bool.not_eq_true', beq_eq_false_iff_ne]
    have e : BitVec.ofNat 64 (128 * t) - BitVec.ofNat 64 18446744073709551488 = BitVec.ofNat 64 (128 * (t + 1)) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      omega
    rw [e]
    constructor
    · intro h
      rcases Nat.lt_or_ge (t + 1) (nb m) with h' | h'
      · exact h'
      · exact absurd (by rw [show nb m = t + 1 by omega]) h
    · intro h h'
      have := congrArg BitVec.toNat h'
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
      omega
  have htC : ∀ b : Bool, (tC (.load 0 56 8)).eval E = b → (b = true ↔ nOf m % 8 = 0) := by
    intro b hb
    simp only [tC, SBool.eval, CmpOp.apply, low_W64, Sym.eval, BinOp.apply, ext_W64] at hb
    rw [show E.load 0 56 8 = _ from hn] at hb
    rw [← hb, beq_iff_eq]
    constructor
    · intro h; have := congrArg BitVec.toNat h
      rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, show (7 : Nat) % 2 ^ 64 = 2 ^ 3 - 1 from rfl,
        Nat.and_two_pow_sub_one_eq_mod] at this
      unfold nOf; simpa using this
    · intro h; apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, show (7 : Nat) % 2 ^ 64 = 2 ^ 3 - 1 from rfl,
        Nat.and_two_pow_sub_one_eq_mod]
      unfold nOf at h; simpa using h
  have hok := wR_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨h12a, hlA⟩, hkA⟩, hsA⟩, hnA⟩, hwA⟩, ⟨⟨hrB, hkB⟩, hwB⟩⟩, ⟨⟨⟨⟨⟨⟨hrC, h13C⟩, hbxC⟩, h14C⟩, hkC⟩, hcC⟩,
    hwC⟩⟩ := hok
  have hrbp : ∀ (S : SState) (st' : MachineState), Match E S st'.data → keepG S = true →
      st'.data.regs.get64 .rbp = st.data.regs.get64 .rbp := fun S st' hm' hk =>
    hm'.regs .rbp _ (keepG_eq hk).2.1
  have hrsp : ∀ (S : SState) (st' : MachineState), Match E S st'.data → keepG S = true →
      rspOf st'.data = G m + BitVec.ofNat 64 32 := fun S st' hm' hk =>
    (hm'.regs .rsp _ (keepG_eq hk).1).trans (eval_ptr rfl 32)
  have hpart : ∀ c < 2, nb m = t + 1 → part m c 0 = red64 (vsum m.dmem (aP m) (bP m) (t + 1) c 0)
      (vsum m.dmem (aP m) (bP m) (t + 1) c 1) := fun c _ h => by
    simp only [part, h, xs, BitVec.xor_zero]
  have hn0 : nOf m ≠ 0 := by unfold nb at hlt; omega
  refine walk_thenW hp wR hwf (by walk_ret)
    (allWithin_box wR wR_w (r := 0) (lo := 0) (hi := 864) rfl (by decide) (covG hpre)) hA.pc hm ⟨fun st' ⟨hm', hc,
        hpc'⟩ => .done _ (.inl ?_),
    fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr (.inr ?_)), fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr (.inl ?_)), trivial⟩
  · -- The next chunk.
    have h1 := (hvC _ hc.1).mp rfl
    have hreg : ∀ q ∈ [Reg64.r13, .r14, .r15, .rbx], st'.data.regs.get64 q = st.data.regs.get64 q := fun q hq =>
      hm'.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp hlA q hq))
    have hrg := (keepG_eq hkA).2.2
    refine ⟨hpc', h1, heq, ?_, (hreg .r15 (by simp)).trans hA.r15, (hreg .r14 (by simp)).trans hA.r14,
      (hreg .rbx (by simp)).trans hA.rbx, (hreg .r13 (by simp)).trans hA.r13, hrsp _ st' hm' hkA, ?_,
      fun p hp w hw => ?_, fix_keep hpre hA.fix (frG hpre hm' hwf hwA (by decide) (by decide)) (fun _ h => h)
        (hrbp _ st' hm' hkA) hm'.df (hm'.kept hwf)⟩
    · rw [hm'.regs .r12 _ h12a]
      show BinOp.apply .sub .W64 (st.data.regs.get64 .r12) (BitVec.ofNat 64 18446744073709551488) = _
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [hA.r12]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      simp only [Width.bits]
      omega
    · rw [hm'.word hwf (r := 0) (o := 56) (sz := 864) (by rw [hrg]; rfl) rfl (by decide), hnA, hld 56 (by decide)]
      exact hA.nW
    · have hs := beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp hsA p (List.mem_range.mpr hp)) w
        (List.mem_range.mpr hw))
      rw [hm'.word hwf (r := 0) (o := sl p + 8 * w) (sz := 864) (by rw [hrg]; rfl) rfl
        (by have := sl_le p hp w hw; omega), hs, hxp p hp w hw]
  · -- No tail: the exit.
    have h1 := (htC _ hc.1).mp rfl
    have h2 : t + 1 = nb m := by
      have := hvC _ hc.2.1
      simp only [Bool.false_eq_true, false_iff] at this
      omega
    obtain ⟨hr15, hr12⟩ := redOk_eq hrB
    have hrv : ∀ c < 2, rv m c = red64 (vsum m.dmem (aP m) (bP m) (t + 1) c 0)
        (vsum m.dmem (aP m) (bP m) (t + 1) c 1) := fun c hc => by
      unfold rv
      simp only [hn0, heq, false_or, ↓reduceIte, h1]
      exact hpart c hc h2.symm
    exact ⟨hpc', (hm'.regs .r15 _ hr15).trans ((hred 0 (by decide)).trans (hrv 0 (by decide)).symm),
      (hm'.regs .r12 _ hr12).trans ((hred 1 (by decide)).trans (hrv 1 (by decide)).symm),
      fix_keep hpre hA.fix (frG hpre hm' hwf hwB (by decide) (by decide)) (fun _ h => h) (hrbp _ st' hm' hkB)
        hm'.df (hm'.kept hwf)⟩
  · -- The tail's head.
    have h1 : nOf m % 8 ≠ 0 := fun h => absurd ((htC _ hc.1).mpr h) (by decide)
    have h2 : t + 1 = nb m := by
      have := hvC _ hc.2.1
      simp only [Bool.false_eq_true, false_iff] at this
      omega
    obtain ⟨hr15, hr12⟩ := redOk_eq hrC
    have hrg := (keepG_eq hkC).2.2
    refine ⟨hpc', by omega, heq, (hm'.regs .r13 _ h13C).trans rfl, ?_, ?_, ?_,
      (hm'.regs .r15 _ hr15).trans ((hred 0 (by decide)).trans (hpart 0 (by decide) h2.symm).symm),
      (hm'.regs .r12 _ hr12).trans ((hred 1 (by decide)).trans (hpart 1 (by decide) h2.symm).symm),
      hrsp _ st' hm' hkC, fix_keep hpre hA.fix (frG hpre hm' hwf hwC (by decide) (by decide)) (fun _ h => h)
        (hrbp _ st' hm' hkC) hm'.df (hm'.kept hwf)⟩
    · rw [hm'.regs .r14 _ h14C, bT_eval E _ _ (by rw [hnN]; exact hn60), hnN]
      exact congrArg (· + _) hA.r14
    · rw [hm'.regs .rbx _ hbxC, bT_eval E _ _ (by rw [hnN]; exact hn60), hnN]
      exact congrArg (· + _) hA.rbx
    · rw [hm'.word hwf (r := 0) (o := 64) (sz := 864) (by rw [hrg]; rfl) rfl (by decide), hcC, cnt_eval, hnN]

/-- **A tail element**: `mul(a[i], b[i])` called. -/
theorem tcallW {k : Nat} (hp : Placed code k) (hfm : SpecW (Labels.label fmL) FieldMul.Pre FieldMul.Wt FieldMul.Post)
    {m : MachineData} (hpre : Pre m) {j : Nat} (st : MachineState) (hH : TH k m j st) :
    Eventually (wstep (Wt m)) (AtU k m j) st := by
  obtain ⟨hsa, hg, ht⟩ := geo hpre
  have hl := hpre.kLo
  have k0 := hpre.kNw
  have a0 := hpre.aNw
  have b0 := hpre.bNw
  have aK := hpre.aK
  have bK := hpre.bK
  have ab := hpre.ab
  have tK := hpre.tK
  have t0 := hpre.tNw
  unfold NoWrap at k0 a0 b0 t0
  unfold Apart at aK bK ab tK
  have hlt := hH.lt
  have heq := hH.eqn
  rw [heq] at b0 bK ab
  have hi : 16 * (8 * nb m + j) + 16 ≤ 16 * nOf m := by unfold nb; omega
  have hA : (aP m + BitVec.ofNat 64 (16 * (8 * nb m + j))).toNat = (aP m).toNat + 16 * (8 * nb m + j) :=
    toNat_add_ofNat _ _ (by omega)
  have hB : (bP m + BitVec.ofNat 64 (16 * (8 * nb m + j))).toNat = (bP m).toNat + 16 * (8 * nb m + j) :=
    toNat_add_ofNat _ _ (by omega)
  have hkd := hH.fix.kept
  have hbM : Mapped m.dmem (bP m) (16 * nOf m) := heq ▸ hpre.bMap
  have hbN : NoWrap (bP m) (16 * nOf m) := by unfold NoWrap; omega
  have hmA : Mapped st.data.dmem (aP m + BitVec.ofNat 64 (16 * (8 * nb m + j))) 16 := (hpre.aMap.shift hi).of_kept hkd
  have hmB : Mapped st.data.dmem (bP m + BitVec.ofNat 64 (16 * (8 * nb m + j))) 16 := (hbM.shift hi).of_kept hkd
  have hnA : NoWrap (aP m + BitVec.ofNat 64 (16 * (8 * nb m + j))) 16 := hpre.aNw.shift hi (by decide)
  have hnB : NoWrap (bP m + BitVec.ofNat 64 (16 * (8 * nb m + j))) 16 := hbN.shift hi (by decide)
  let E := ET m st.data (8 * nb m + j) (Host.addrOf (k + 162)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨mG hpre hkd, nG hpre⟩, ⟨hmA, hnA⟩, ⟨hmB, hnB⟩, trivial⟩ (by
      have h1 : Apart (G m) 864 (aP m + BitVec.ofNat 64 (16 * (8 * nb m + j))) 16 := by unfold Apart; rw [hA]; omega
      have h2 : Apart (G m) 864 (bP m + BitVec.ofNat 64 (16 * (8 * nb m + j))) 16 := by unfold Apart; rw [hB]; omega
      have h3 : Apart (aP m + BitVec.ofNat 64 (16 * (8 * nb m + j))) 16 (bP m + BitVec.ofNat 64 (16 * (8 * nb m + j)))
          16 := by unfold Apart; rw [hA, hB]; omega
      simp [E, h1, h2, h3])
  have h0 : Match E (init [864, 16, 16] [(.rsp, .ptr 0 32)]) st.data :=
    match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨hH.rsp.trans (eval_ptr rfl 32).symm, trivial⟩ trivial trivial trivial
  have hadd : ∀ P : BitVec 64, P + BitVec.ofNat 64 (128 * nb m + 8) + BitVec.ofNat 64 (16 * j) =
      P + BitVec.ofNat 64 (16 * (8 * nb m + j)) + BitVec.ofInt 64 8 := fun P => by
    rw [show BitVec.ofInt 64 8 = BitVec.ofNat 64 8 from rfl, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add,
      ← BitVec.ofNat_add, show 128 * nb m + 8 + 16 * j = 16 * (8 * nb m + j) + 8 by omega]
  have hm : Match E ST st.data := by
    refine ((h0.withAlign (r := 0) (k := 5) ?_).withAlias ?_).withAlias ?_
    · rw [Env.base_eq (b := G m) (n := 864) rfl, hg]; omega
    · show BinOp.apply .add .W64 (st.data.regs.get64 .r14) (st.data.regs.get64 .r13) = E.base 1 + BitVec.ofInt 64 8
      rw [Env.base_eq (b := aP m + BitVec.ofNat 64 (16 * (8 * nb m + j))) (n := 16) rfl, hH.r14, hH.r13]
      simp only [BinOp.apply, low_W64, ext_W64]
      exact hadd _
    · show BinOp.apply .add .W64 (st.data.regs.get64 .rbx) (st.data.regs.get64 .r13) = E.base 2 + BitVec.ofInt 64 8
      rw [Env.base_eq (b := bP m + BitVec.ofNat 64 (16 * (8 * nb m + j))) (n := 16) rfl, hH.rbx, hH.r13]
      simp only [BinOp.apply, low_W64, ext_W64]
      exact hadd _
  have hok := wT_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hdi, hsi⟩, hdx⟩, hcx⟩, hsp⟩, hk6⟩, hc64⟩, hww⟩, hrg⟩ := hok
  refine walk_thenW hp wT hwf (by walk_ret)
    (allWithin_box wT wT_w (r := 0) (lo := 0) (hi := 864) rfl (by decide) (covG hpre)) hH.pc hm ⟨fun st1 ⟨hm1, _,
        hpc1⟩ => ?_, trivial⟩
  have hnG := nG hpre
  have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (G m) 864) := by
    have h := hm1.sameOutside_range hwf hww (r := 0) (sz := 864) (lo := 24) (hi := 32) rfl (hnG.mono (by decide))
      (by decide)
    exact h.mono fun p hp => hp.widen (by decide) hnG (by decide)
  have hk1 : Kept m.dmem st1.data.dmem := hkd.trans (hm1.kept hwf)
  have hreg : ∀ q ∈ kept6, st1.data.regs.get64 q = st.data.regs.get64 q := fun q hq =>
    hm1.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp hk6 q hq))
  have hk1' : rspOf st1.data = G m + BitVec.ofNat 64 24 := (hm1.regs .rsp _ hsp).trans (eval_ptr rfl 24)
  have gk := g_add hpre (o := 24) (by decide)
  -- The element's words, as `a`'s and `b`'s.
  have hel : ∀ (P : BitVec 64) (r o h : Nat), (o = 8 * h) → h < 2 → (16 * nOf m ≤ 16 * nOf m) →
      ([(G m, 864), (aP m + BitVec.ofNat 64 (16 * (8 * nb m + j)), 16), (bP m + BitVec.ofNat 64 (16 * (8 * nb m + j)),
        16)] : List (BitVec 64 × Nat))[r]? = some (P + BitVec.ofNat 64 (16 * (8 * nb m + j)), 16) →
      Mapped st.data.dmem (P + BitVec.ofNat 64 (16 * (8 * nb m + j))) 16 →
      (∀ i < 8, ¬InRange (T m) 944 (P + BitVec.ofNat 64 (16 * (8 * nb m + j) + 8 * h) + BitVec.ofNat 64 i)) →
      (Sym.load r o 8).eval E = eW m.dmem P (8 * nb m + j) h := fun P r o h ho hh _ hr hmP hT => by
    subst ho
    show (ET m st.data (8 * nb m + j) (Host.addrOf (k + 162)).toBitVec).load r (8 * h) 8 = _
    rw [load_eq (r := r) hr hmP (by omega)]
    unfold eW
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hH.fix.frame.word fun i hi => hT i (by omega)
  have hTa : ∀ h < 2, ∀ i < 8, ¬InRange (T m) 944 (aP m + BitVec.ofNat 64 (16 * (8 * nb m + j) + 8 * h) +
      BitVec.ofNat 64 i) := fun h hh i hi hin => by
    rw [inRange_iff (show NoWrap (T m) 944 by unfold NoWrap; omega),
      toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at hin
    omega
  have hTb : ∀ h < 2, ∀ i < 8, ¬InRange (T m) 944 (bP m + BitVec.ofNat 64 (16 * (8 * nb m + j) + 8 * h) +
      BitVec.ofNat 64 i) := fun h hh i hi hin => by
    rw [inRange_iff (show NoWrap (T m) 944 by unfold NoWrap; omega),
      toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at hin
    omega
  have hdi1 : st1.data.regs.get64 .rdi = eW m.dmem (aP m) (8 * nb m + j) 0 :=
    (hm1.regs .rdi _ hdi).trans (hel (aP m) 1 0 0 rfl (by decide) (Nat.le_refl _) rfl hmA (hTa 0 (by decide)))
  have hsi1 : st1.data.regs.get64 .rsi = eW m.dmem (aP m) (8 * nb m + j) 1 :=
    (hm1.regs .rsi _ hsi).trans (hel (aP m) 1 8 1 rfl (by decide) (Nat.le_refl _) rfl hmA (hTa 1 (by decide)))
  have hdx1 : st1.data.regs.get64 .rdx = eW m.dmem (bP m) (8 * nb m + j) 0 :=
    (hm1.regs .rdx _ hdx).trans (hel (bP m) 2 0 0 rfl (by decide) (Nat.le_refl _) rfl hmB (hTb 0 (by decide)))
  have hcx1 : st1.data.regs.get64 .rcx = eW m.dmem (bP m) (8 * nb m + j) 1 :=
    (hm1.regs .rcx _ hcx).trans (hel (bP m) 2 8 1 rfl (by decide) (Nat.le_refl _) rfl hmB (hTb 1 (by decide)))
  have hg1 : word128 st1.data.dmem FieldMul.tableAddr = gOf m :=
    (hH.fix.frame.trans hf1).word128 fun i hi hin => by
      rcases hin with hin | hin
      · rw [inRange_iff (show NoWrap (T m) 944 by unfold NoWrap; omega), toNat_add_ofNat _ _ (by omega)] at hin
        omega
      · rw [inRange_iff hnG, toNat_add_ofNat _ _ (by omega)] at hin
        omega
  have hpreF : FieldMul.Pre st1.data := by
    refine ⟨hpre.tMap.of_kept hk1, hpre.tNw, hpre.tAl, ?_, ?_, ?_⟩
    · rw [hk1']; exact (mG hpre hk1).shift (by decide)
    · rw [hk1']; unfold NoWrap; omega
    · rw [hk1']; unfold Apart; rw [gk]; omega
  refine call_leafW hpc1 hfm hpreF (fun _ h => h.elim) fun st2 hpc2 hsp2 hQ => .done _ ?_
  obtain ⟨hax2, hdx2, hd2, hsv2⟩ := hQ
  have hprod : FieldMul.prod st1.data = tprod (gOf m) m.dmem (aP m) (bP m) (8 * nb m + j) := by
    unfold FieldMul.prod FieldMul.a FieldMul.b tprod
    rw [hg1]
    simp only [reg, hdi1, hsi1, hdx1, hcx1]
  have hcs : ∀ q, calleeSaved q = true → st2.data.regs.get64 q = st1.data.regs.get64 q := hsv2.1
  refine ⟨hpc2, hlt, heq, (hcs .r13 rfl).trans ((hreg .r13 (by simp [kept6])).trans hH.r13),
    (hcs .r14 rfl).trans ((hreg .r14 (by simp [kept6])).trans hH.r14),
    (hcs .rbx rfl).trans ((hreg .rbx (by simp [kept6])).trans hH.rbx), ?_,
    (hcs .r15 rfl).trans ((hreg .r15 (by simp [kept6])).trans hH.r15),
    (hcs .r12 rfl).trans ((hreg .r12 (by simp [kept6])).trans hH.r12),
    hax2.trans (by rw [hprod]), hdx2.trans (by rw [hprod]), hsp2.trans (by rw [hk1', BitVec.add_assoc]; rfl),
    fix_keep hpre hH.fix (X := fun p => InRange (G m) 864 p) (by
        intro p hp'; rw [hd2]; exact hf1 p hp') (fun _ h => h)
      ((hcs .rbp rfl).trans (hreg .rbp (by simp [kept6]))) (hsv2.2.2.trans hm1.df) ((hm1.kept hwf).trans hsv2.2.1)⟩
  rw [hd2, hm1.word hwf (r := 0) (o := 64) (sz := 864) (by rw [hrg]; rfl) rfl (by decide), hc64]
  exact (load_eq (r := 0) rfl (mG hpre hkd) (by decide)).trans hH.cnt

/-- **Back from a tail element**: its product added; the next element or the exit. -/
theorem tbackW {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {j : Nat} (st : MachineState)
    (hU : AtU k m j st) : Eventually (wstep (Wt m)) (fun s => TH k m (j + 1) s ∨ EX k m s) st := by
  have hlt := hU.lt
  have heq := hU.eqn
  have hwf := wf_EG hpre hU.fix.kept 0
  have hm := match_EG hpre 0 hU.rsp
  let E := EG m st.data 0
  have hcnd : ∀ b : Bool, (SBool.not (SBool.cmp .eq .W64 (.load 0 64 8) (.bin .add .W64 (.lit 16) (.reg .r13)))).eval E
      = b → (b = true ↔ j + 1 < nOf m % 8) := by
    intro b hb
    simp only [SBool.eval, CmpOp.apply, low_W64, Sym.eval, BinOp.apply, ext_W64] at hb
    rw [show E.load 0 64 8 = _ from (ld_EG hpre hU.fix.kept 0 (o := 64) (by decide)).trans hU.cnt,
      show E.regs .r13 = _ from hU.r13] at hb
    rw [← hb, Bool.not_eq_true', beq_eq_false_iff_ne]
    have e : BitVec.ofNat 64 16 + BitVec.ofNat 64 (16 * j) = BitVec.ofNat 64 (16 * (j + 1)) := by
      rw [← BitVec.ofNat_add, show 16 + 16 * j = 16 * (j + 1) by omega]
    rw [e]
    constructor
    · intro h
      rcases Nat.lt_or_ge (j + 1) (nOf m % 8) with h' | h'
      · exact h'
      · exact absurd (by rw [show nOf m % 8 = j + 1 by omega]) h
    · intro h h'
      have := congrArg BitVec.toNat h'
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
      omega
  have hok := wU_ok
  simp only [uOk, Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨h13, h15⟩, h12⟩, h14⟩, hbx⟩, hk⟩, hmem⟩ := hok
  have hsum : ∀ c < 2, ∀ (st' : MachineState), Match E wU.S0 st'.data →
      BinOp.apply .xor .W64 (part m c j) ((tprod (gOf m) m.dmem (aP m) (bP m) (8 * nb m + j)).extractLsb' (64 * c) 64) =
        part m c (j + 1) := fun c _ _ _ => by
    simp only [BinOp.apply, low_W64, ext_W64, part, xs, BitVec.xor_assoc]
  have hfix : ∀ st' : MachineState, Match E wU.S0 st'.data → Fix m st' := fun st' hm' =>
    fix_keep hpre hU.fix (X := fun _ => False) (fun p _ => by rw [Match.dmem_eq hm' hwf hmem]; rfl)
      (fun _ h => h.elim)
      (hm'.regs .rbp _ (keepG_eq hk).2.1) hm'.df (hm'.kept hwf)
  have h15v : ∀ st' : MachineState, Match E wU.S0 st'.data → st'.data.regs.get64 .r15 = part m 0 (j + 1) :=
    fun st' hm' => by
      rw [hm'.regs .r15 _ h15]
      show BinOp.apply .xor .W64 (st.data.regs.get64 .r15) (st.data.regs.get64 .rax) = _
      rw [hU.r15, hU.rax]
      exact hsum 0 (by decide) st' hm'
  have h12v : ∀ st' : MachineState, Match E wU.S0 st'.data → st'.data.regs.get64 .r12 = part m 1 (j + 1) :=
    fun st' hm' => by
      rw [hm'.regs .r12 _ h12]
      show BinOp.apply .xor .W64 (st.data.regs.get64 .r12) (st.data.regs.get64 .rdx) = _
      rw [hU.r12, hU.rdx]
      exact hsum 1 (by decide) st' hm'
  refine walk_thenW hp wU hwf (by walk_ret)
    (allWithin_box wU wU_w (r := 0) (lo := 0) (hi := 864) rfl (by decide) (covG hpre)) hU.pc hm ⟨fun st' ⟨hm', hc,
        hpc'⟩ => .done _ (.inl ?_),
    fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr ?_), trivial⟩
  · have h1 := (hcnd _ hc.1).mp rfl
    refine ⟨hpc', h1, heq, ?_, (hm'.regs .r14 _ h14).trans hU.r14, (hm'.regs .rbx _ hbx).trans hU.rbx, ?_,
      h15v st' hm', h12v st' hm', (hm'.regs .rsp _ (keepG_eq hk).1).trans (eval_ptr rfl 32), hfix st' hm'⟩
    · rw [hm'.regs .r13 _ h13]
      show BinOp.apply .add .W64 (BitVec.ofNat 64 16) (st.data.regs.get64 .r13) = _
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [hU.r13, ← BitVec.ofNat_add, show 16 + 16 * j = 16 * (j + 1) by omega]
    · rw [Match.dmem_eq hm' hwf hmem]
      exact hU.cnt
  · have h1 : j + 1 = nOf m % 8 := by
      have := hcnd _ hc.1
      simp only [Bool.false_eq_true, false_iff] at this
      omega
    have hn0 : nOf m ≠ 0 := fun h => by rw [h] at hlt; exact absurd hlt (Nat.not_lt_zero _)
    have hrv : ∀ c, rv m c = part m c (j + 1) := fun c => by
      unfold rv
      simp only [hn0, heq, false_or, ↓reduceIte, h1]
    exact ⟨hpc', (h15v st' hm').trans (hrv 0).symm, (h12v st' hm').trans (hrv 1).symm, hfix st' hm'⟩

/-- **The exit**: the saves popped, the return. -/
theorem exitW {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) (st : MachineState) (hX : EX k m st) :
    Eventually (wstep (Wt m)) (Ret m) st := by
  obtain ⟨hsa, hg, ht⟩ := geo hpre
  have k0 := hpre.kNw
  have hl := hpre.kLo
  unfold NoWrap at k0
  have hmS : Mapped st.data.dmem (SA m) 56 :=
    (mapped_sub hpre.kMap hpre.kNw (by omega) (by omega)).of_kept hX.fix.kept
  let E := Env.ofMachine st.data [(SA m, 56)] (fun _ => 0) 0
  have hnS : NoWrap (SA m) 56 := by unfold NoWrap; omega
  have hwf : E.WF := Env.wf_of ⟨⟨hmS, hnS⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E SX st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hX.fix.rbp.trans (eval_ptr rfl 40).symm, trivial⟩ trivial trivial trivial
  have hok := wX_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨hsp, hax⟩, hdx⟩, hsv⟩, hmem⟩ := hok
  have hld : ∀ o, o + 8 ≤ 56 → (Sym.load 0 o 8).eval E = word st.data.dmem (SA m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq (r := 0) rfl hmS ho
  refine walk_thenW hp wX hwf (by walk_ret)
    (allWithin_box wX wX_w (r := 0) (lo := 0) (hi := 48) rfl (by decide) (covSA hpre)) hX.pc hm ⟨fun st' ⟨hm', _, hpc'⟩
        => .done _ ?_, trivial⟩
  have hd : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf hmem
  have hreg : ∀ i < 6, st'.data.regs.get64 (kept6.getD i .rax) = m.regs.get64 (kept6.getD i .rax) := fun i hi =>
    (hm'.regs _ _ (beq_iff_eq.mp (List.all_eq_true.mp hsv i (by simp; omega)))).trans
      ((hld _ (by omega)).trans (hX.fix.sv i hi))
  refine ⟨?_, ?_, (hm'.regs .rax _ hax).trans hX.r15, (hm'.regs .rdx _ hdx).trans hX.r12, hd ▸ hX.fix.frame,
    fun q hq => ?_, hd ▸ hX.fix.kept, hm'.df.trans hX.fix.df⟩
  · have hpc0 : st'.pc = Int64.ofBitVec ((Sym.load 0 48 8).eval E) := hpc'
    rw [hpc0, hld 48 (by decide), hX.fix.ret]
    rfl
  · rw [show rspOf st'.data = _ from hm'.regs .rsp _ hsp]
    refine (eval_ptr (env := E) (r := 0) (sz := 56) rfl 56).trans ?_
    rw [← sa48 m, BitVec.add_assoc]
    rfl
  · have hc : q = .rbx ∨ q = .r12 ∨ q = .r13 ∨ q = .r14 ∨ q = .r15 ∨ q = .rbp := by
      cases q <;> simp_all [calleeSaved]
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hreg 0 (by decide)
    · exact hreg 1 (by decide)
    · exact hreg 2 (by decide)
    · exact hreg 3 (by decide)
    · exact hreg 4 (by decide)
    · exact hreg 5 (by decide)

/-- **The contract**: placed anywhere, `dot` returns the dot product of its two slices. -/
theorem specW {k : Nat} (hp : Placed code k) (hmul : SpecW (Labels.label mulL) MulUnreduced.Pre MulUnreduced.Wt
    MulUnreduced.Post)
    (hfm : SpecW (Labels.label fmL) FieldMul.Pre FieldMul.Wt FieldMul.Post) : SpecW (Host.addrOf k) Pre Wt Post := by
  intro m hpre
  refine Eventually.bindW (proW hp hpre) fun st hP => Eventually.bindW (toLoopW hp hpre st hP) fun st h => ?_
  have step : ∀ n st, Inv k m n st →
      Eventually (wstep (Wt m)) (fun s' => EX k m s' ∨ ∃ n' < n, Inv k m n' s') st := fun n st h => by
    rcases h with ⟨t, hH, rfl⟩ | ⟨t, hA, rfl⟩ | ⟨j, hT, rfl⟩ | ⟨j, hU, rfl⟩
    · exact Eventually.monoW (vcallW hp hmul hpre st hH) fun st' h' =>
        .inr ⟨_, by omega, .inr (.inl ⟨t, h', rfl⟩)⟩
    · refine Eventually.monoW (vbackW hp hpre st hA) fun st' h' => ?_
      have hlt := hA.lt
      rcases h' with h' | h' | h'
      · exact .inr ⟨_, by omega, .inl ⟨t + 1, h', rfl⟩⟩
      · exact .inr ⟨_, by omega, .inr (.inr (.inl ⟨0, h', rfl⟩))⟩
      · exact .inl h'
    · have hlt := hT.lt
      exact Eventually.monoW (tcallW hp hfm hpre st hT) fun st' h' =>
        .inr ⟨_, by omega, .inr (.inr (.inr ⟨j, h', rfl⟩))⟩
    · have hlt := hU.lt
      refine Eventually.monoW (tbackW hp hpre st hU) fun st' h' => ?_
      rcases h' with h' | h'
      · exact .inr ⟨_, by have := h'.lt; omega, .inr (.inr (.inl ⟨j + 1, h', rfl⟩))⟩
      · exact .inl h'
  have hfin : ∀ s, EX k m s → Eventually (wstep (Wt m)) (fun s' => s'.pc = retOf m ∧
      rspOf s'.data = rspOf m + 8#64 ∧ Post m s'.data) s := fun s hX =>
    Eventually.monoW (exitW hp hpre s hX) fun _ h => h
  rcases h with hX | hH | hT
  · exact hfin st hX
  · exact Eventually.bindW (Sym.loop (tr := wstep (Wt m)) (Q := EX k m) (Inv k m) step (.inl ⟨0, hH, rfl⟩ :
      Inv k m _ st)) hfin
  · exact Eventually.bindW (Sym.loop (tr := wstep (Wt m)) (Q := EX k m) (Inv k m) step (.inr (.inr (.inl ⟨0, hT, rfl⟩))
      : Inv k m _ st))
      hfin

end

end X86.Pilot.FieldDot

end
