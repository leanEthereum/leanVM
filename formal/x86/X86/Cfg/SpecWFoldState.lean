module

public import X86.Pilot.FoldStateTask
public import X86.Cfg.SpecWLeaf

/-!
# `fold_state`'s pool task (`New_call_12`), every step's writes confined: the exit, a task's ends, the first call

`Wt m`, what `Post` frames: the chunks' `lo` elements and the stack below the return address. The prologue writes the
saves' area (`covSA`), the other walks the frame (`covG`), an element's end its `lo` element (`covL`); the callees'
windows are frame parts (`inG`).
-/

namespace X86.Pilot.FoldStateTask

open X86.Sym X86.Code.F.New_call_f5c4ae36
open X86.Pilot.LayerMulAdd (mulE)
open X86.Pilot.EndRun (and_m32 mapped_sub)

@[expose] public section

theorem wE_w : allWithin (run code jumps [10] 0 SE) [(0, 0, 48)] = true := by decide +kernel
theorem wP_w : allWithin (run code jumps [46, 128] 10 SP) [(0, 0, 800)] = true := by decide +kernel
theorem wH_w : allWithin (run code jumps [71, 115] 46 SH) [(0, 0, 800)] = true := by decide +kernel
theorem wI_w : allWithin (run code jumps [] 71 SI) [(0, 0, 800)] = true := by decide +kernel
theorem wM_w : allWithin (run code jumps [] 93 SM) [(0, 0, 800)] = true := by decide +kernel
theorem wB_w : allWithin (run code jumps [71, 115] 96 SB) [(1, 0, 128)] = true := by decide +kernel
theorem wT_w : allWithin (run code jumps [46, 128] 115 SH) [(0, 0, 800)] = true := by decide +kernel
theorem wX_nil : allWithin (run code jumps [] 128 SX) [] = true := by decide +kernel

section
variable [XHostV]

/-- What every step may write: the chunks' `lo` elements, the stack below the return address. -/
abbrev Wt (m : MachineData) : BitVec 64 → Prop := fun p => InRange (loP m) (128 * Ln m) p ∨ InRange (T m) 880 p

/-- What every step writes: the task's own `lo` elements, the stack below the return address (`PostR`'s frame). -/
abbrev WtR (m : MachineData) : BitVec 64 → Prop := fun p =>
  InRange (loE m (lo0 m)) (128 * (lo1 m - lo0 m)) p ∨ InRange (T m) 880 p

/-- The task's own elements lie in `lows`. -/
theorem wtR_wt {m : MachineData} (hpre : Pre m) {p : BitVec 64} (hp : WtR m p) : Wt m p := by
  rcases hp with hp | hp
  · refine .inl ?_
    have l0 := hpre.lNw
    unfold NoWrap at l0
    have hL : lo1 m ≤ Ln m := Nat.min_le_right _ _
    by_cases h0 : lo0 m < Ln m
    · have hn := lo_nw hpre.toR
      unfold NoWrap at hn
      rw [inRange_iff hn, lo0_nat hpre.toR h0] at hp
      rw [inRange_iff l0]
      omega
    · unfold InRange at hp
      omega
  · exact .inr hp

theorem covG {m : MachineData} (hpre : PreR m) :
    ∀ q : BitVec 64, (G m).toNat + 0 ≤ q.toNat → q.toNat < (G m).toNat + 800 → WtR m q := by
  obtain ⟨-, g1, g2, g3, g4, g5⟩ := gp hpre
  exact fun q h1 h2 => .inr (inRange_of_nat (by omega) (by omega) (by omega))

theorem covSA {m : MachineData} (hpre : PreR m) :
    ∀ q : BitVec 64, (SA m).toNat + 0 ≤ q.toNat → q.toNat < (SA m).toNat + 48 → WtR m q := by
  obtain ⟨-, g1, g2, g3, g4, g5⟩ := gp hpre
  exact fun q h1 h2 => .inr (inRange_of_nat (by omega) (by omega) (by omega))

theorem covL {m : MachineData} (hpre : PreR m) {q : BitVec 64} (h1 : (loP m).toNat + 128 * lo0 m ≤ q.toNat)
    (h2 : q.toNat < (loP m).toNat + 128 * lo1 m) : WtR m q := by
  have hL : lo1 m ≤ Ln m := Nat.min_le_right _ _
  have hn := lo_nw hpre
  unfold NoWrap at hn
  have e := lo0_nat hpre (by omega)
  exact .inl (inRange_of_nat (by omega) (by omega) (by omega))

/-- Frame bytes `[o, o + n)` are in the window. -/
theorem inG {m : MachineData} (hpre : PreR m) {o n : Nat} (h : o + n ≤ 800) :
    ∀ p, InRange (G m + BitVec.ofNat 64 o) n p → WtR m p := by
  obtain ⟨-, g1, g2, g3, g4, g5⟩ := gp hpre
  intro p hp
  rw [inRange_iff (by rw [g_add hpre.kLo (by omega)]; omega), g_add hpre.kLo (by omega)] at hp
  exact covG hpre p (by omega) (by omega)

/-- **Past the last task**: the pops and the return. -/
theorem exitW {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : PreR m) (st : MachineState) (hX : EX k m st) :
    Eventually (wstep (WtR m)) (Ret m) st := by
  obtain ⟨_, h1, h2, h3, h4, h5⟩ := gp hpre
  have hmS : Mapped st.data.dmem (SA m) 56 :=
    (mapped_sub hpre.kMap hpre.kNw (by omega) (by omega)).of_kept hX.fix.kept
  let E := Env.ofMachine st.data [(SA m, 56)] (fun _ => 0) 0
  have hnS : NoWrap (SA m) 56 := by unfold NoWrap; omega
  have hwf : E.WF := Env.wf_of ⟨⟨hmS, hnS⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E SX st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hX.fix.rbp.trans (eval_ptr rfl 40).symm, trivial⟩ trivial trivial trivial
  have hok := wX_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨hsp, hsv⟩, hmem⟩ := hok
  have hld : ∀ o, o + 8 ≤ 56 → (Sym.load 0 o 8).eval E = word st.data.dmem (SA m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq (r := 0) rfl hmS ho
  refine walk_thenW hp wX hwf (by walk_ret)
    (allWithin_cov wX wX_nil nofun) hX.pc hm ⟨fun st' ⟨hm', _, hpc'⟩ => .done _ ?_, trivial⟩
  have hd : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf hmem
  have hreg : ∀ i < 6, st'.data.regs.get64 ([Reg64.rbx, .r12, .r13, .r14, .r15, .rbp].getD i .rax) =
      m.regs.get64 ([Reg64.rbx, .r12, .r13, .r14, .r15, .rbp].getD i .rax) := fun i hi =>
    (hm'.regs _ _ (beq_iff_eq.mp (List.all_eq_true.mp hsv i (by simp; omega)))).trans
      ((hld _ (by omega)).trans (hX.fix.sv i hi))
  refine ⟨?_, ?_, ⟨fun i h1' h2' j hj w hw => hd ▸ hX.done i h1' h2' j hj w hw, hd ▸ hX.frame, fun q hq => ?_,
    hd ▸ hX.fix.kept, hm'.df.trans hX.fix.df⟩⟩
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

/-- **A task's end**: the next task's head, or past the last. -/
theorem tailW {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : PreR m) {i : Nat} (st : MachineState)
    (hT : TE k m i st) : Eventually (wstep (WtR m)) (fun st' => OH k m (i + 1) st' ∨ EX k m st') st := by
  obtain ⟨hga, h1, h2, h3, h4, h5⟩ := gp hpre
  have hi1 := hT.ge
  have hi2 := hT.lt
  obtain ⟨hwf, hm, hld⟩ := envG hpre hT.fix.kept hT.rsp 0
  have hok := wT_ok
  unfold tailOk at hok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hsi, hbx⟩, h8⟩, h10⟩, h12⟩, h13⟩, h14⟩, hkl⟩, hsp⟩, hmem⟩ := hok
  have he : eOf m < 2 ^ 64 := (m.regs.get64 .rdx).isLt
  have hcl := cnt_le hpre hi1 hi2
  have hcond : ∀ b : Bool, tC.eval (Env.ofMachine st.data [(G m, 800)] (fun _ => 0) 0) = b → (b = true ↔ i + 1 ≠ eOf m)
    := by
    intro b hb
    have e1 : (!(CmpOp.apply .eq .W64 (BinOp.apply .add .W64 ((Sym.load 0 88 8).eval (Env.ofMachine st.data [(G m, 800)]
        (fun _ => 0) 0)) (BitVec.ofNat 64 1))
        ((Sym.load 0 80 8).eval (Env.ofMachine st.data [(G m, 800)] (fun _ => 0) 0)))) = b := hb
    rw [hld 88 (by decide), hld 80 (by decide), hT.tf.w88, hT.cst.c80] at e1
    simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, ← BitVec.ofNat_add] at e1
    rw [← e1, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq, ofN_eq (by omega)]
    rfl
  refine walk_thenW hp wT hwf (by walk_ret)
    (allWithin_box (r := 0) (lo := 0) (hi := 800) wT wT_w rfl (by decide) (covG hpre)) hT.pc hm
      ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl ?_),
    fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr ?_), trivial⟩
  all_goals have hd : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf hmem
  all_goals have hk : ∀ q ∈ [Reg64.rdi, .rdx, .rbp, .r11], st'.data.regs.get64 q = st.data.regs.get64 q :=
    fun q hq => hm'.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp hkl q hq))
  all_goals have hfx := fix_of_eq hd (hk .rbp (by simp)) hm'.df hT.fix
  · have hn : i + 1 < eOf m := by have := (hcond _ hc.1).mp rfl; omega
    have hv := hpre.vB (i + 1) (by omega) hn
    have hh := hpre.hB (i + 1) (by omega) hn
    rw [Nat.mul_succ] at hv hh
    refine ⟨hpc', by omega, hn, ?_, (hk .rdi (by simp)).trans hT.rdi, (hk .rdx (by simp)).trans hT.rdx,
      (hm'.regs .r8 _ h8).trans ((hld 64 (by decide)).trans hT.cst.c64), ?_, ?_,
      (hk .r11 (by simp)).trans hT.r11, ?_, ?_, (hm'.regs .r14 _ h14).trans ((hld 48 (by decide)).trans hT.cst.c48),
      (hm'.regs .rsp _ hsp).trans (eval_ptr rfl 32), hfx, cst_of_eq hd hT.cst, ?_, ?_⟩
    · rw [hm'.regs .rsi _ hsi]
      show BinOp.apply .add .W64 ((Sym.load 0 88 8).eval _) (BitVec.ofNat 64 1) = _
      rw [hld 88 (by decide), hT.tf.w88]
      simp only [BinOp.apply, low_W64, ext_W64, ← BitVec.ofNat_add]
    · rw [hm'.regs .r10 _ h10]
      show BinOp.apply .sub .W64 ((Sym.load 0 104 8).eval _) ((Sym.load 0 48 8).eval _) = _
      rw [hld 104 (by decide), hld 48 (by decide), hT.tf.w104, hT.cst.c48]
      simp only [BinOp.apply, low_W64, ext_W64]
      have hH : Hn m < 2 ^ 64 := (Hw m).isLt
      rw [toN (Cw m), show (Cw m).toNat = Cn m from rfl, subN (by omega) (by omega), Nat.mul_succ]
      congr 1
      omega
    · rw [hm'.regs .rbx _ hbx]
      show BinOp.apply .sub .W64 ((Sym.load 0 96 8).eval _) ((Sym.load 0 64 8).eval _) = _
      rw [hld 96 (by decide), hld 64 (by decide), hT.tf.w96, hT.cst.c64]
      simp only [BinOp.apply, low_W64, ext_W64]
      have hL : Ln m < 2 ^ 64 := (Lw m).isLt
      rw [toN (Ww m), show (Ww m).toNat = Wn m from rfl, subN (by omega) (by omega), Nat.mul_succ]
      congr 1
      omega
    · rw [hm'.regs .r12 _ h12]
      show BinOp.apply .add .W64 ((Sym.load 0 40 8).eval _) (st.data.regs.get64 .r12) = _
      rw [hld 40 (by decide), hT.cst.c40, hT.r12]
      simp only [BinOp.apply, low_W64, ext_W64]
      unfold hiB
      rw [BitVec.add_comm, BitVec.add_assoc, ← BitVec.ofNat_add,
        show 128 * (Cn m * i) + 96 + 128 * Cn m = 128 * (Cn m * (i + 1)) + 96 by rw [Nat.mul_succ]; omega]
    · rw [hm'.regs .r13 _ h13]
      show BinOp.apply .add .W64 ((Sym.load 0 32 8).eval _) (st.data.regs.get64 .r13) = _
      rw [hld 32 (by decide), hT.cst.c32, hT.r13]
      simp only [BinOp.apply, low_W64, ext_W64]
      unfold loB
      rw [BitVec.add_comm, BitVec.add_assoc, ← BitVec.ofNat_add,
        show 128 * (Wn m * i) + 96 + 128 * Wn m = 128 * (Wn m * (i + 1)) + 96 by rw [Nat.mul_succ]; omega]
    · rw [hd]
      exact hT.frame.mono fun p hp => fr_mono (by rw [Nat.mul_succ]; omega) hp
    · rw [hd]
      exact prog_next hT.done
  · have hn : i + 1 = eOf m := by
      have := hcond _ hc.1
      simp only [Bool.false_eq_true, false_iff, ne_eq, Decidable.not_not] at this
      exact this
    have l0 := hpre.lNw
    unfold NoWrap at l0
    refine ⟨hpc', hfx, ?_, fun i' g1 g2 j' hj w hw => ?_⟩
    · rw [hd]
      refine hT.frame.mono fun p hp => ?_
      rcases hp with h | h
      · obtain ⟨c0, c1⟩ := cnt_range hpre hT.ge hT.lt
        have hL : lo1 m ≤ Ln m := Nat.min_le_right _ _
        exact .inl ((inRange_iff (lo_nw hpre)).mpr (by rw [lo0_nat hpre (by omega)]; omega))
      · exact .inr ((inRange_iff (show NoWrap (T m) 880 by unfold NoWrap; omega)).mpr ⟨h.1, h.2⟩)
    · rw [hd]
      refine hT.done i' g1 (by omega) j' ?_ w hw
      split
      · exact hj
      · rename_i h; obtain rfl : i' = i := by omega
        exact hj

/-- **A task's head**: its first element, or its end when it has none. -/
theorem oheadW {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : PreR m) {i : Nat} (st : MachineState)
    (hH : OH k m i st) : Eventually (wstep (WtR m)) (fun st' => IH k m i 0 st' ∨ TE k m i st') st := by
  obtain ⟨hga, h1, h2, h3, h4, h5⟩ := gp hpre
  have hi1 := hH.ge
  have hi2 := hH.lt
  obtain ⟨cr0, cr1⟩ := cnt_range hpre hi1 hi2
  obtain ⟨hwf, hm, hld⟩ := envG hpre hH.fix.kept hH.rsp 0
  obtain ⟨hF, hR, hhc⟩ := head_vals hpre hH
  have hcl := cnt_le hpre hi1 hi2
  have hc : cnt m i < 2 ^ 64 := by have : Ln m < 2 ^ 64 := (Lw m).isLt; omega
  have hz : ∀ b : Bool, zC.eval (Env.ofMachine st.data [(G m, 800)] (fun _ => 0) 0) = b → (b = true ↔ cnt m i = 0) := by
    intro b hb
    have e1 : CmpOp.apply .eq .W64
      (BinOp.apply .and .W64 (cntF.eval (Env.ofMachine st.data [(G m, 800)] (fun _ => 0) 0))
      (cntF.eval (Env.ofMachine st.data [(G m, 800)] (fun _ => 0) 0))) (BitVec.ofNat 64 0) = b := hb
    rw [hF] at e1
    simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self] at e1
    rw [← e1, beq_iff_eq, ofN_eq hc]
    rfl
  obtain ⟨hk1, hs1, hr1⟩ := keepH_of wH_k1
  obtain ⟨hk2, hs2, hr2⟩ := keepH_of wH_k2
  have hok1 := wH_1
  simp only [Bool.and_eq_true, beq_iff_eq] at hok1
  obtain ⟨⟨⟨a88, a96⟩, a104⟩, ww1⟩ := hok1
  have hok2 := wH_2
  simp only [Bool.and_eq_true, beq_iff_eq] at hok2
  obtain ⟨⟨⟨⟨⟨⟨bbx, b15⟩, b88⟩, b96⟩, b104⟩, b120⟩, ww2⟩ := hok2
  refine walk_thenW hp wH hwf (by walk_ret)
    (allWithin_box (r := 0) (lo := 0) (hi := 800) wH wH_w rfl (by decide) (covG hpre)) hH.pc hm
      ⟨fun _ ⟨_, hc0, _⟩ => ?_, fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr ?_),
    fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl ?_), trivial⟩
  · exfalso
    have h : hiC.eval (Env.ofMachine st.data [(G m, 800)] (fun _ => 0) 0) = true := hc0.1
    rw [hhc] at h
    exact Bool.false_ne_true h
  · -- No elements.
    have h0 := (hz _ hc.1).mp rfl
    have hf := frR hm' hwf ww1 (r := 0) (b := G m) (sz := 800) rfl (by decide)
    have hX : ∀ p : BitVec 64, (∃ q ∈ [(0, 88, 112)], (G m).toNat + q.2.1 ≤ p.toNat ∧ p.toNat < (G m).toNat + q.2.2) →
        (G m).toNat + 88 ≤ p.toNat ∧ p.toNat < (G m).toNat + 112 := fun p hp => inLim (by decide) hp
    have hk : ∀ q ∈ [Reg64.rdi, .rdx, .rbp, .r8, .r10, .r11, .r12, .r13, .r14], st'.data.regs.get64 q =
      st.data.regs.get64 q :=
      fun q hq => hm'.regs q _ (hk1 q hq)
    have hw : ∀ o, o + 8 ≤ 800 → word st'.data.dmem (G m + BitVec.ofNat 64 o) = (loadSym wH.S1.mem 0 o 8).eval
        (Env.ofMachine st.data [(G m, 800)] (fun _ => 0) 0) := fun o ho => hm'.word hwf (r := 0) (sz := 800)
          (by rw [hr1]; rfl) rfl ho
    refine ⟨hpc', hi1, hi2, (hk .rdi (by simp)).trans hH.rdi, (hk .rdx (by simp)).trans hH.rdx,
      (hk .r11 (by simp)).trans hH.r11, (hk .r12 (by simp)).trans hH.r12, (hk .r13 (by simp)).trans hH.r13,
      (hm'.regs .rsp _ hs1).trans (eval_ptr rfl 32),
      fix_keep hpre hH.fix hf (fun p hp => .inl (frG hpre (by decide) (hX p hp)).1) (hk .rbp (by simp)) hm'.df
        (hm'.kept hwf),
      cst_keep hpre hH.cst hf (fun p hp => .inr (.inl (hX p hp))), ⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · rw [hw 88 (by decide), a88]; exact hH.rsi
    · rw [hw 96 (by decide), a96]; exact hH.rbx
    · rw [hw 104 (by decide), a104]; exact hH.r10
    · rw [h0, Nat.add_zero]
      exact (hH.frame.trans hf).mono fun p hp => hp.elim id fun h => .inr (frG hpre (by decide) (hX p h)).2.2
    · rw [h0]
      exact prog_keep hpre (by omega) hH.done hf fun p hp h => (frG hpre (by decide) (hX p hp)).2.1 ⟨h.1, by omega⟩
  · -- The first element.
    have h0 : cnt m i ≠ 0 := fun h => absurd ((hz _ hc.1).mpr h) (by decide)
    have hf := frR hm' hwf ww2 (r := 0) (b := G m) (sz := 800) rfl (by decide)
    have hX : ∀ p : BitVec 64,
      (∃ q ∈ [(0, 88, 112), (0, 120, 128)], (G m).toNat + q.2.1 ≤ p.toNat ∧ p.toNat < (G m).toNat + q.2.2) →
        ((G m).toNat + 88 ≤ p.toNat ∧ p.toNat < (G m).toNat + 112) ∨
          ((G m).toNat + 120 ≤ p.toNat ∧ p.toNat < (G m).toNat + 128) := by
      rintro p ⟨q, hq, hq1, hq2⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · exact .inl ⟨hq1, hq2⟩
      · exact .inr ⟨hq1, hq2⟩
    have hX' : ∀ p : BitVec 64,
      (∃ q ∈ [(0, 88, 112), (0, 120, 128)], (G m).toNat + q.2.1 ≤ p.toNat ∧ p.toNat < (G m).toNat + q.2.2) →
        (G m).toNat + 88 ≤ p.toNat ∧ p.toNat < (G m).toNat + 128 := fun p hp => inLim (by decide) hp
    have hk : ∀ q ∈ [Reg64.rdi, .rdx, .rbp, .r8, .r10, .r11, .r12, .r13, .r14], st'.data.regs.get64 q =
      st.data.regs.get64 q :=
      fun q hq => hm'.regs q _ (hk2 q hq)
    have hw : ∀ o, o + 8 ≤ 800 → word st'.data.dmem (G m + BitVec.ofNat 64 o) = (loadSym wH.S2.mem 0 o 8).eval
        (Env.ofMachine st.data [(G m, 800)] (fun _ => 0) 0) := fun o ho => hm'.word hwf (r := 0) (sz := 800)
          (by rw [hr2]; rfl) rfl ho
    refine ⟨hpc', hi1, hi2, by omega, (hk .rdi (by simp)).trans hH.rdi, (hk .rdx (by simp)).trans hH.rdx,
      (hk .r11 (by simp)).trans hH.r11, (hk .r12 (by simp)).trans hH.r12, (hk .r13 (by simp)).trans hH.r13,
      (hm'.regs .r15 _ b15).trans rfl, (hm'.regs .rbx _ bbx).trans hR, (hm'.regs .rsp _ hs2).trans (eval_ptr rfl 32),
      fix_keep hpre hH.fix hf (fun p hp => .inl (frG hpre (by decide) (hX' p hp)).1) (hk .rbp (by simp)) hm'.df
        (hm'.kept hwf),
      cst_keep hpre hH.cst hf
        (fun p hp => (hX p hp).elim (fun h => .inr (.inl h)) fun h => .inr (.inr (.inl ⟨h.1, by omega⟩))),
      ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · rw [hw 88 (by decide), b88]; exact hH.rsi
    · rw [hw 96 (by decide), b96]; exact hH.rbx
    · rw [hw 104 (by decide), b104]; exact hH.r10
    · rw [hw 120 (by decide), b120]; exact hH.r12
    · rw [Nat.add_zero]
      exact (hH.frame.trans hf).mono fun p hp => hp.elim id fun h => .inr (frG hpre (by decide) (hX' p h)).2.2
    · exact prog_keep hpre (by omega) hH.done hf fun p hp h => (frG hpre (by decide) (hX' p hp)).2.1 ⟨h.1, by omega⟩

/-- **An element's first call**: `lo` saved, `lo + hi` stored, `mul_unreduced` of `r` and it. -/
theorem icallW {k : Nat} (hp : Placed code k)
  (hmul : SpecW (Labels.label mulL) MulUnreduced.Pre MulUnreduced.Wt MulUnreduced.Post)
    {m : MachineData} (hpre : PreR m) {i j : Nat} (st : MachineState) (hH : IH k m i j st) :
    Eventually (wstep (WtR m)) (AtM k m i j) st := by
  obtain ⟨hga, g1, g2, g3, g4, g5⟩ := gp hpre
  obtain ⟨cr0, cr1⟩ := cnt_range hpre hH.ge hH.lt
  have hi1 := hH.ge
  have hi2 := hH.lt
  have hj := hH.jl
  obtain ⟨hx, hy⟩ := el_bounds hpre hi1 hi2 hj
  have hcl := cnt_le hpre hi1 hi2
  have hwf := wf_EI hpre hi1 hi2 hj hH.fix.kept (Host.addrOf (k + 93)).toBitVec
  have hm := match_EI hpre hi1 hi2 hj (Host.addrOf (k + 93)).toBitVec hH.rsp hH.rdi hH.rdx hH.r12 hH.r13 hH.r15
  obtain ⟨mlo, mhi⟩ := mapEI hpre hi1 hi2 hj hH.fix.kept
  have rK := hpre.rK
  unfold Apart at rK
  have hok := wI_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hdx, hsi⟩, hdi⟩, hsp⟩, h12⟩, h14⟩, hk4⟩, hsum⟩, hsvl⟩, hww⟩, hrg⟩ := hok
  refine walk_thenW hp wI hwf (by walk_ret)
    (allWithin_box (r := 0) (lo := 0) (hi := 800) wI wI_w rfl (by decide) (covG hpre)) hH.pc hm
      ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  have hf1 := frR hm1 hwf hww (r := 0) (b := G m) (sz := 800) rfl (by decide)
  have hk1m : Kept m.dmem st1.data.dmem := hH.fix.kept.trans (hm1.kept hwf)
  have hw1 : ∀ o, o + 8 ≤ 800 → word st1.data.dmem (G m + BitVec.ofNat 64 o) =
      (loadSym wI.S0.mem 0 o 8).eval (EI m st.data i j (Host.addrOf (k + 93)).toBitVec) :=
    fun o ho => hm1.word hwf (r := 0) (sz := 800) (by rw [hrg]; rfl) rfl ho
  have hl1 : ∀ w < 16, (Sym.load 1 (8 * w) 8).eval (EI m st.data i j (Host.addrOf (k + 93)).toBitVec) =
      loW m (Wn m * i + j) w := fun w hw => (load_eq (r := 1) rfl mlo (by omega)).trans
        (el_keep hpre hi1 hi2 hj hH.frame hw).1
  have hl2 : ∀ w < 16, (Sym.load 2 (8 * w) 8).eval (EI m st.data i j (Host.addrOf (k + 93)).toBitVec) =
      hiW m (Cn m * i + j) w := fun w hw => (load_eq (r := 2) rfl mhi (by omega)).trans
        (el_keep hpre hi1 hi2 hj hH.frame hw).2.1
  have hsum1 : ∀ w < 16, word st1.data.dmem (G m + BitVec.ofNat 64 (384 + 8 * w)) = sW m i j w := fun w hw => by
    rw [hw1 _ (by omega), beq_iff_eq.mp (List.all_eq_true.mp hsum w (List.mem_range.mpr hw))]
    show BinOp.apply .xor .W64 _ _ = _
    rw [hl1 w hw, hl2 w hw]
    simp only [BinOp.apply, low_W64, ext_W64]
    rfl
  have hsv1 : ∀ w < 16, word st1.data.dmem (G m + BitVec.ofNat 64 (svO w)) = loW m (Wn m * i + j) w := fun w hw => by
    rw [hw1 _ (by unfold svO; omega), beq_iff_eq.mp (List.all_eq_true.mp hsvl w (List.mem_range.mpr hw))]
    exact hl1 w hw
  have hs1 : MulUnreduced.selfOf st1.data = rP m := (hm1.regs .rsi _ hsi).trans hH.r11
  have hr1 : MulUnreduced.rhsOf st1.data = G m + BitVec.ofNat 64 384 := (hm1.regs .rdx _ hdx).trans (eval_ptr rfl 384)
  have ho1 : MulUnreduced.outOf st1.data = G m + BitVec.ofNat 64 512 := (hm1.regs .rdi _ hdi).trans (eval_ptr rfl 512)
  have hk1 : rspOf st1.data = G m + BitVec.ofNat 64 24 := (hm1.regs .rsp _ hsp).trans (eval_ptr rfl 24)
  have e384 := g_add hpre.kLo (o := 384) (by decide)
  have e512 := g_add hpre.kLo (o := 512) (by decide)
  have e24 := g_add hpre.kLo (o := 24) (by decide)
  have hpreM : MulUnreduced.Pre st1.data := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hs1]; exact hpre.rMap.of_kept hk1m
    · rw [hs1]; exact hpre.rNw
    · rw [hr1]; exact (mapT hpre hk1m (by decide)).1
    · rw [hr1]; exact (mapT hpre hk1m (by decide)).2
    · rw [ho1]; exact (mapT hpre hk1m (by decide)).1
    · rw [ho1]; exact (mapT hpre hk1m (by decide)).2
    · rw [hk1]; exact (mapT hpre hk1m (by decide)).1
    · rw [hk1]; exact (mapT hpre hk1m (by decide)).2
    · rw [hs1]; exact hpre.rAl
    · rw [hr1, e384]; omega
    · rw [ho1, e512]; omega
    · rw [hs1, hr1]; unfold Apart; rw [e384]; omega
    · rw [hs1, ho1]; unfold Apart; rw [e512]; omega
    · rw [hs1, hk1]; unfold Apart; rw [e24]; omega
    · rw [hr1, ho1]; unfold Apart; rw [e384, e512]; omega
    · rw [hr1, hk1]; unfold Apart; rw [e384, e24]; omega
    · rw [ho1, hk1]; unfold Apart; rw [e512, e24]; omega
  refine call_leafW hpc1 hmul hpreM (fun p h => inG hpre (o := 512) (n := 256) (by decide) p (by rw [← ho1]; exact h))
    fun st2 hpc2 hsp2 hQ => .done _ ?_
  obtain ⟨hout, hfQ, hsvQ⟩ := hQ
  rw [ho1] at hfQ
  have hfQ' : SameOutside st1.data.dmem st2.data.dmem
    (fun p => (G m).toNat + 512 ≤ p.toNat ∧ p.toNat < (G m).toNat + 768) :=
    hfQ.mono fun p h => by
      rw [inRange_iff (mapT hpre hk1m (o := 512) (n := 256) (by decide)).2, e512] at h
      exact ⟨h.1, by omega⟩
  have hf := hf1.trans hfQ'
  have hX : ∀ p : BitVec 64, ((∃ q ∈ [(0, 24, 32), (0, 128, 256), (0, 384, 512)], (G m).toNat + q.2.1 ≤ p.toNat ∧
      p.toNat < (G m).toNat + q.2.2) ∨ ((G m).toNat + 512 ≤ p.toNat ∧ p.toNat < (G m).toNat + 768)) →
      ((G m).toNat + 24 ≤ p.toNat ∧ p.toNat < (G m).toNat + 32) ∨
        ((G m).toNat + 128 ≤ p.toNat ∧ p.toNat < (G m).toNat + 768) := by
    rintro p (⟨q, hq, hq1, hq2⟩ | h)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · exact .inl ⟨hq1, hq2⟩
      · exact .inr ⟨hq1, by simp only at hq2; omega⟩
      · exact .inr ⟨by simp only at hq1; omega, by simp only at hq2; omega⟩
    · exact .inr ⟨by omega, h.2⟩
  have hXG : ∀ p : BitVec 64, (((G m).toNat + 24 ≤ p.toNat ∧ p.toNat < (G m).toNat + 32) ∨
      ((G m).toNat + 128 ≤ p.toNat ∧ p.toNat < (G m).toNat + 768)) →
      ((G m).toNat ≤ p.toNat ∧ p.toNat < (G m).toNat + 800) ∧ ¬LA m p ∧
        ((T m).toNat ≤ p.toNat ∧ p.toNat < (T m).toNat + 880) :=
    fun p hp => frG hpre (lo := 24) (hi := 768) (by decide) (by omega)
  have hk : ∀ q ∈ [Reg64.rbx, .rbp, .r13, .r15], st1.data.regs.get64 q = st.data.regs.get64 q :=
    fun q hq => hm1.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp hk4 q hq))
  have hcs : ∀ q, calleeSaved q = true → st2.data.regs.get64 q = st1.data.regs.get64 q := hsvQ.1
  refine ⟨hpc2, hi1, hi2, hj, (hcs .r12 rfl).trans ((hm1.regs .r12 _ h12).trans (eval_ptr rfl 384)),
    (hcs .r13 rfl).trans ((hk .r13 (by simp)).trans hH.r13),
    (hcs .r14 rfl).trans ((hm1.regs .r14 _ h14).trans (eval_ptr rfl 512)),
    (hcs .r15 rfl).trans ((hk .r15 (by simp)).trans hH.r15), (hcs .rbx rfl).trans ((hk .rbx (by simp)).trans hH.rbx),
    hsp2.trans (by rw [hk1, BitVec.add_assoc]; rfl),
    fix_keep hpre hH.fix hf (fun p hp => .inl (hXG p (hX p hp)).1) ((hcs .rbp rfl).trans (hk .rbp (by simp)))
      (hsvQ.2.2.trans hm1.df) ((hm1.kept hwf).trans hsvQ.2.1),
    cst_keep hpre hH.cst hf
      (fun p hp => (hX p hp).elim (fun h => .inl h) fun h => .inr (.inr (.inl ⟨by omega, by omega⟩))),
    tf_keep hpre hH.tf hf (fun p hp => (hX p hp).elim (fun h => .inl h) fun h => .inr (.inl ⟨h.1, by omega⟩)),
    (w120_keep hpre hf fun p hp => (hX p hp).elim (fun h => .inl h) fun h => .inr (.inl ⟨h.1, by omega⟩)).trans hH.w120,
    (hH.frame.trans hf).mono fun p hp => hp.elim id fun h => .inr (hXG p (hX p h)).2.2,
    prog_keep hpre (by omega) hH.done hf fun p hp h => (hXG p (hX p hp)).2.1 ⟨h.1, by omega⟩, fun w hw => ?_,
    fun e he c hc q hq => ?_⟩
  · rw [keepG hpre hfQ' (o := svO w) (by unfold svO; omega) fun p hp => by unfold svO; omega]
    exact hsv1 w hw
  · have h0 := hout e he c hc q hq
    rw [ho1, BitVec.add_assoc, ← BitVec.ofNat_add] at h0
    rw [show 512 + X86.Pilot.EndRun.offE e c q = 512 + (64 * (e / 2) + 32 * c + 16 * (e % 2) + 8 * q) from rfl, h0]
    have hA : ∀ h < 2, MulUnreduced.aW st1.data e h = rW m (2 * e + h) := fun h hh => by
      unfold MulUnreduced.aW
      rw [hs1, show 16 * e + 8 * h = 8 * (2 * e + h) by omega]
      have hr0 := hpre.rNw
      unfold NoWrap at hr0
      have ea : (rP m + BitVec.ofNat 64 (8 * (2 * e + h))).toNat = (rP m).toNat + 8 * (2 * e + h) :=
        toNat_add_ofNat _ _ (by omega)
      rw [keepW hf1 (by rw [ea]; omega) fun p hp => by have := hX p (.inl hp); rw [ea]; omega]
      exact (el_keep hpre hi1 hi2 hj hH.frame (w := 2 * e + h) (by omega)).2.2
    have hB : ∀ h < 2, MulUnreduced.bW st1.data e h = sW m i j (2 * e + h) := fun h hh => by
      unfold MulUnreduced.bW
      rw [hr1, BitVec.add_assoc, ← BitVec.ofNat_add, show 384 + (16 * e + 8 * h) = 384 + 8 * (2 * e + h) by omega]
      exact hsum1 _ (by omega)
    rw [hA 0 (by decide), hA 1 (by decide), hB 0 (by decide), hB 1 (by decide), Nat.add_zero]

end

end

end X86.Pilot.FoldStateTask
