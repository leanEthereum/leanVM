module

public import X86.Pilot.ConstraintsProveTail1
public import X86.Pilot.ConstraintsProveBind1
public import X86.Pilot.ConstraintsProveEntry2
public import X86.Pilot.ConstraintsProveSetupEval
import all X86.Pilot.ConstraintsProveWalksW
public meta import X86.Code.F.Constraints_prove
public meta import X86.Sym

/-!
# `constraints::prove`: after a table's bind (737 to 656, 102 or 766), `TailOk`

Walk `w737`: the next table (`C656` at `t + 1`), else the next round (`C102`, the claim and the tables from the
frame), else the evaluations (`C766` at table 0, `evals = Vec::new()`, `chi` from the frame); the `nA = 0` exit (796)
refuted.
-/

namespace X86.Pilot.ConstraintsProveTail2

open X86 X86.Model X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ADCallees X86.Pilot.StackOpenModel X86.Pilot.ConstraintsProveModel X86.Pilot.ConstraintsProveDefs
open X86.Pilot.ConstraintsProveCuts X86.Pilot.ConstraintsProveSteps X86.Pilot.ConstraintsProveKit
open X86.Pilot.ConstraintsProvePolyKit X86.Pilot.ConstraintsProveBindDefs
open X86.Code.F.Constraints_prove
open X86.Pilot.ConstraintsProveWalksW (w737 w737_ok S737)
open X86.Pilot.ConstraintsProveTail1 (T737 to737)
open X86.Pilot.ConstraintsProveAccum3 (env0)
open X86.Pilot.ConstraintsProveBind1 (h8_ite)
open X86.Pilot.ConstraintsProveMax (toN)
open X86.Pilot.ConstraintsProveInit (addB)
open X86.Pilot.ConstraintsProveEntry (test_eq)
open X86.Pilot.ConstraintsProveSetupEval (len_of)
open X86.Pilot.ConstraintsProveSetupPre (n40)
open X86.Pilot.StackOpenDefs (at')

@[expose] public section

/-- `72 (n - 1)` by adding `-72`. -/
theorem dec72 {n : Nat} (h1 : 1 ≤ n) :
    BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551544) (BitVec.ofNat 64 (72 * n)) =
      BitVec.ofNat 64 (72 * (n - 1)) := by
  rw [addB]
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel, Nat.mul_add, Nat.mul_one, BitVec.ofNat_add,
    BitVec.add_comm (BitVec.ofNat 64 18446744073709551544), BitVec.add_assoc,
    show (BitVec.ofNat 64 72 + BitVec.ofNat 64 18446744073709551544 : BitVec 64) = 0 by decide]
  exact BitVec.add_zero _

/-- No round left: the rest is the evaluations. -/
theorem restR_zero (zeta : List V) (s : RS) : restR zeta 0 s = restE s.chi (s.tabs.drop 0) [] := rfl

/-- All tables bound: the next round's tables. -/
theorem all_bound (m : MachineData) (j : Nat) (s : RS) (r : V) (hs : s.tabs.length = nA m) :
    (nextOf m j s r).tabs.take (nA m) ++ (tabsAt m j s (nA m)).drop (nA m) = (nextOf m j s r).tabs := by
  have hN : (nextOf m j s r).tabs.length = nA m := by
    rw [next_tabs m j s r hs, List.length_map, tabsAt_len m j s hs]
  rw [List.take_of_length_le (by omega),
    List.drop_of_length_le (by rw [tabsAt_len m j s hs]; exact Nat.le_refl _), List.append_nil]

section
variable [XHost] [AllocModel] {K Kc D : Nat} {m : MachineData}

/-- **737 to 656, 102 or 766.** -/
theorem from737 {k : Nat} (hp : Placed code k) (hpre : Pre K Kc D m) {tp : BitVec 64} {j : Nat} {s : RS} {r : V}
    {t : Nat} {st : MachineState} (h : T737 k K m tp j s r t st) :
    Eventually stepX (fun st' => C656 k K m tp j s r (t + 1) st' ∨ C102 k K m tp (j + 1) (nextOf m j s r) st' ∨
      (j + 1 = nOf m ∧ C766 k K m tp (nextOf m j s r) 0 [] st')) st := by
  have hB := h.bd
  have hR := h.rd
  have htl := h.tl
  have hlt := h.lt
  have hn32 := hpre.n32
  have h40 := n40 hpre
  obtain ⟨hwf, hm, ld⟩ := env0 hpre hB 0
  have hw : ∀ o v, (o, v) ∈ wsB m tp j s r → word st.data.dmem (fa m o) = v := fun o v hv => h.ws _ hv
  have w72 : word st.data.dmem (fa m 72) = BitVec.ofNat 64 (nA m) :=
    hR.ws (72, BitVec.ofNat 64 (nA m)) (by simp [wsS])
  have w184 : word st.data.dmem (fa m 184) = tp := hR.ws (184, tp) (by simp [wsS])
  have hrbx : BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551544) (reg st.data .rbx) =
      BitVec.ofNat 64 (72 * (nA m - (t + 1))) := by
    rw [h.rbx, dec72 (by omega), Nat.sub_sub]
  have hz : ∀ b, (!(CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551544)
      (reg st.data .rbx)) (BitVec.ofNat 64 0))) = b → (b = true ↔ t + 1 < nA m) := fun b hb => by
    rw [hrbx, ConstraintsProveMax.eqN (by omega) (by decide)] at hb
    subst hb
    simp only [Bool.not_eq_true', decide_eq_false_iff_not]
    constructor <;> intro hh <;> omega
  have hr15 : ∀ b, (!(CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (reg st.data .r15) (reg st.data .r15))
      (BitVec.ofNat 64 0))) = b → (b = true ↔ mOf m j ≠ 0) := fun b hb => by
    rw [h.r15, test_eq (by unfold mOf; omega)] at hb
    subst hb
    simp
  have hc0 : ∀ q, Xof m [] q → False := fun q ⟨p, hp, _⟩ => absurd hp List.not_mem_nil
  have e3 : nOf m - j - 1 = mOf m j := by unfold mOf; omega
  ok_split w737_ok with kp0 bx0 cx0 dx0 r130 sp0 ww0 rg0 kp1 ax1 bx1 r111 r131 sp1 ww1 rg1 kp3 bx3 r133 r143 r153
    sp3 l232 l240 l248 ww3 rg3
  refine walk_then hp w737 hwf (by walk_ret) h.pc hm ⟨fun ⟨d1, pc1⟩ ⟨hm1, hc1, hpc1⟩ => ?_,
    fun ⟨d1, pc1⟩ ⟨hm1, hc1, hpc1⟩ => ?_, fun ⟨d1, pc1⟩ ⟨_, hc1, _⟩ => ?_,
    fun ⟨d1, pc1⟩ ⟨hm1, hc1, hpc1⟩ => ?_, trivial⟩
  · -- The next table.
    simp only [Stop.Ok] at hpc1
    have ht1 : t + 1 < nA m := (hz _ hc1.1).mp rfl
    have kp : ∀ q ∈ [Reg64.rax, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r14, .r15],
        reg d1 q = reg st.data q :=
      fun q hq => hm1.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp kp0 q hq))
    have hf : SameOutside st.data.dmem d1.dmem (Xof m []) := frR hm1 hwf ww0 (r := 0) rfl (by decide)
    have hX : ∀ q, Xof m [] q → Lo K m q := fun q hq => (hc0 q hq).elim
    have hk : Kept st.data.dmem d1.dmem := hm1.kept hwf
    have hsp : rspOf d1 = G m := (hm1.regs .rsp _ sp0).trans ((eval_ptr rfl 32).trans (r0_32 m))
    refine .done _ (.inl ⟨hpc1, body_lo hpre hB hf hX hk hm1.df hsp ((kp .rbp (by simp)).trans hB.rbp), hlt, ht1,
      h.sl, (hm1.regs .r13 _ r130).trans h.r14, (hm1.regs .rbx _ bx0).trans hrbx, (kp .r15 (by simp)).trans h.r15,
      (hm1.regs .rcx _ cx0).trans h.r12,
      (hm1.regs .rdx _ dx0).trans ((ld 16 (by decide)).trans (hw 16 _ (by simp [wsB, wsN, eW]))),
      h.ws.keep hf fun _ _ q _ hx => hc0 _ hx,
      inRounds_walk hpre hR (h8_ite (t + 1) (mOf m j) (nOf m - j)) (by decide) hf hk hB.psSt, ?_⟩)
    show Cont _ _ _ (psAt m d1.dmem)
    rw [ps_lo hB hf hX]
    exact h.cont
  · -- The next round.
    simp only [Stop.Ok] at hpc1
    have ht1 : ¬ t + 1 < nA m := fun hh => by have := (hz _ hc1.2.1).mpr hh; simp at this
    have hm0 : mOf m j ≠ 0 := (hr15 _ hc1.1).mp rfl
    have kp : ∀ q ∈ [Reg64.rsi, .rdi, .rbp, .r8, .r9, .r10, .r12, .r14, .r15], reg d1 q = reg st.data q :=
      fun q hq => hm1.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp kp1 q hq))
    have hf : SameOutside st.data.dmem d1.dmem (Xof m []) := frR hm1 hwf ww1 (r := 0) rfl (by decide)
    have hX : ∀ q, Xof m [] q → Lo K m q := fun q hq => (hc0 q hq).elim
    have hk : Kept st.data.dmem d1.dmem := hm1.kept hwf
    have hsp : rspOf d1 = G m := (hm1.regs .rsp _ sp1).trans ((eval_ptr rfl 32).trans (r0_32 m))
    have hws := h.ws.keep hf fun _ _ q _ hx => hc0 _ hx
    have e4 : nOf m - (j + 1) = mOf m j := by unfold mOf; omega
    have hR1 := inRounds_walk hpre hR (h8_ite (t + 1) (mOf m j) (nOf m - j)) (by decide) hf hk hB.psSt
    rw [show t + 1 = nA m by omega, all_bound m j s r h.sl] at hR1
    refine .done _ (.inr (.inl ⟨hpc1, body_lo hpre hB hf hX hk hm1.df hsp ((kp .rbp (by simp)).trans hB.rbp),
      by unfold mOf at hm0; omega, (kp .r15 (by simp)).trans (by rw [e4]; exact h.r15),
      (hm1.regs .rax _ ax1).trans ((ld 96 (by decide)).trans (hw 96 _ (by simp [wsB, wsN, eW]))),
      (hm1.regs .r11 _ r111).trans ((ld 128 (by decide)).trans (hw 128 _ (by simp [wsB, wsN, eW]))),
      (hm1.regs .r13 _ r131).trans ((ld 184 (by decide)).trans w184),
      (hm1.regs .rbx _ bx1).trans ((ld 160 (by decide)).trans (hw 160 _ (by simp [wsB, wsN, eW]))),
      fun p hp => hws p (by simp only [wsB, List.mem_append] at hp ⊢; rcases hp with hp | hp <;> simp [hp]), ?_,
      ?_⟩))
    · rw [e4]
      exact inRounds_rows hR1 fun i hi hne => absurd (by simp [hi]) hne
    · show Cont _ _ _ (psAt m d1.dmem)
      rw [ps_lo hB hf hX, e4, ← e3]
      exact h.cont
  · -- No airs: refuted.
    have hc : CmpOp.apply .eq .W64 (BinOp.apply .and .W64
        ((Sym.load 0 (72 + 32) 8).eval (Env.ofMachine st.data [(R0 m, 832)] (fun _ => 0) 0))
        ((Sym.load 0 (72 + 32) 8).eval (Env.ofMachine st.data [(R0 m, 832)] (fun _ => 0) 0)))
        (BitVec.ofNat 64 0) = true := hc1.1
    rw [ld 72 (by decide), w72, test_eq (by omega)] at hc
    simp only [decide_eq_true_eq] at hc
    omega
  · -- The evaluations.
    simp only [Stop.Ok] at hpc1
    have ht1 : ¬ t + 1 < nA m := fun hh => by have := (hz _ hc1.2.2.1).mpr hh; simp at this
    have hm0 : mOf m j = 0 := Classical.byContradiction fun hh => by
      have := (hr15 _ hc1.2.1).mpr hh; simp at this
    have hj : j + 1 = nOf m := by unfold mOf at hm0; omega
    have kp : ∀ q ∈ [Reg64.rsi, .rdi, .rbp, .r8, .r9, .r10, .r12], reg d1 q = reg st.data q :=
      fun q hq => hm1.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp kp3 q hq))
    have hlim : [(0, 232, 256)].all (fun p => decide (p.2.2 ≤ 832)) = true := by decide
    have hf : SameOutside st.data.dmem d1.dmem (Xof m [(0, 232, 256)]) := frR hm1 hwf ww3 (r := 0) rfl (by decide)
    have hX : ∀ q, Xof m [(0, 232, 256)] q → Lo K m q := fun q hq => xof_lo hpre hlim hq
    have hk : Kept st.data.dmem d1.dmem := hm1.kept hwf
    have hsp : rspOf d1 = G m := (hm1.regs .rsp _ sp3).trans ((eval_ptr rfl 32).trans (r0_32 m))
    have hw1 : ∀ o, o + 8 ≤ 800 → word d1.dmem (fa m o) = (loadSym w737.S3.mem 0 (o + 32) 8).eval
        (Env.ofMachine st.data [(R0 m, 832)] (fun _ => 0) 0) := fun o ho => by
      rw [← r0_add]; exact hm1.word hwf (r := 0) (sz := 832) (by rw [rg3]; rfl) rfl (by omega)
    have hkw : ∀ o, o + 8 ≤ 800 → missW [(0, 232, 256)] o = true →
        word d1.dmem (fa m o) = word st.data.dmem (fa m o) := fun o ho hmw => kw hpre hf ho hmw
    have hR1 := inRounds_walk hpre hR (h8_ite (t + 1) (mOf m j) (nOf m - j)) (by decide) hf hk hB.psSt
    rw [show t + 1 = nA m by omega, all_bound m j s r h.sl, hm0] at hR1
    have hR2 : InRounds K m tp d1.dmem (nextOf m j s r).tabs (fun _ => 0) (fun _ => 1) (nextOf m j s r).eqr
        (nextOf m j s r).chi := inRounds_rows hR1 fun i hi hne => absurd (by simp [hi]) hne
    have hlen : lenAt st.data.dmem (fa m 584) = nOf m := (len_of hR.chiV.2).trans hR.chiL
    have e200 : word d1.dmem (fa m 200) = 0 := by rw [hw1 200 (by decide), l232]; rfl
    have e216 : word d1.dmem (fa m 216) = 0 := by rw [hw1 216 (by decide), l248]; rfl
    have hcz : capAt d1.dmem (fa m 200) = 0 := by unfold capAt; rw [e200]; rfl
    have hl0 : lenAt d1.dmem (fa m 200) = 0 := by unfold lenAt; rw [fa_add, e216]; rfl
    have hbz : blkR d1.dmem (fa m 200) 16 = (ptrAt d1.dmem (fa m 200), 0) := by
      unfold blkR blkAt; simp only [hcz, ↓reduceIte]
    refine .done _ (.inr (.inr ⟨hj, hpc1, body_lo hpre hB hf hX hk hm1.df hsp ((kp .rbp (by simp)).trans hB.rbp),
      by omega, (hm1.regs .r15 _ r153).trans rfl, (hm1.regs .r13 _ r133).trans ((ld 184 (by decide)).trans w184),
      ?_, ?_, hR2, ⟨⟨by show lenAt d1.dmem (fa m 200) ≤ capAt d1.dmem (fa m 200); omega,
      by show capAt d1.dmem (fa m 200) * 16 < 2 ^ 63; rw [hcz]; decide, fun h => absurd hcz h⟩, ?_⟩, ?_, ?_⟩))
    · rw [show reg d1 .rbx = _ from hm1.regs .rbx _ bx3, ld 592 (by decide)]
      unfold ptrAt
      rw [fa_add, hkw 592 (by decide) (by decide)]
    · rw [show reg d1 .r14 = _ from hm1.regs .r14 _ r143, ld 600 (by decide), ← hlen]
      unfold lenAt
      rw [fa_add]
      exact toN _
    · unfold vecV elV; rw [hl0]; rfl
    · rw [hbz]
      exact heap_cons0 hR2.hp _
    · show Cont _ _ _ (psAt m d1.dmem)
      have hc := h.cont
      rw [show nOf m - j - 1 = 0 by omega, restR_zero] at hc
      rw [ps_lo hB hf hX]
      exact hc

/-- **From the weight's product** (735 to 656, 102 or 766). -/
theorem tailOk {k : Nat} : TailOk k K Kc D := by
  intro hp _ m hpre tp j s r t st h
  exact Eventually.bind (to737 hp hpre h) fun _ h1 => from737 hp hpre h1

end

end

end X86.Pilot.ConstraintsProveTail2
