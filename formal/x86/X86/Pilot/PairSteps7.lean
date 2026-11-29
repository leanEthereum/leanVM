module

public import X86.Pilot.PairSteps6

/-!
# `keccak_gkr::table::Summand::pair`: the second product

From the reduction's return: `B = w x[k] + constant[k]` into 864 and `mul_unreduced(B, y[k])` at 1760 (`call3`, to
`ATb`), the walk's state fixed by `k` (`SN k`, one walk each).
-/

namespace X86.Pilot.PairSteps7

open X86.Sym X86.Code.F.Pair X86.Pilot.PairWalks X86.Pilot.PairModel X86.Pilot.PairInv
open X86.Pilot.PairSteps X86.Pilot.PairSteps2 X86.Pilot.PairSteps6
open X86.Pilot.LayerMulAdd (mulE)
open X86.Pilot.MulUnreduced (kar)

@[expose] public section

section
variable [Host]

theorem call3_of {kk : Nat} (hp : Placed code kk) (hmul : Spec (Labels.label mulL) MulUnreduced.Pre MulUnreduced.Post)
    {m : MachineData} (hpre : Pre m) {t k : Nat} (st : MachineState) (hN : AN kk m t k st) {S : SState}
    (hw : run code jumps [] 174 (SN k) = some [⟨[], S, .call mulL 191⟩]) (hok : nOk S k = true)
    (hm : Match (Env.ofMachine st.data [(G m, 2304)] (fun _ => 0) (Host.addrOf (kk + 191)).toBitVec) (SN k) st.data) :
    Eventually (step1 Host.exe) (ATb kk m t k) st := by
  have hM := hN.mid
  have hk2 := hM.k2
  obtain ⟨hwf, hld⟩ := envO hpre hM.fix.kept (Host.addrOf (kk + 191)).toBitVec
  unfold nOk at hok
  ok_split hok with di si dx sp kr lb ww rg
  refine walk_then hp hw hwf (by walk_ret) hN.pc hm ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  have hf1 := frR hm1 hwf ww (r := 0) (b := G m) (sz := 2304) rfl (by decide)
  have hk1 : Kept m.dmem st1.data.dmem := hM.fix.kept.trans (hm1.kept hwf)
  have hkq : ∀ q ∈ keepR, (q == .r14) = false → st1.data.regs.get64 q = st.data.regs.get64 q := fun q hq hb =>
    hm1.regs q (.reg q) (by
      have := List.all_eq_true.mp kr q hq
      simp only [Bool.or_eq_true, beq_iff_eq] at this
      exact this.resolve_left (by rw [hb]; decide))
  have hs : MulUnreduced.selfOf st1.data = G m + BitVec.ofNat 64 864 := (hm1.regs .rsi _ si).trans (eval_ptr rfl 864)
  have hr : MulUnreduced.rhsOf st1.data = G m + BitVec.ofNat 64 (608 + 128 * k) := (hm1.regs .rdx _ dx).trans hM.r12
  have ho : MulUnreduced.outOf st1.data = G m + BitVec.ofNat 64 1760 := (hm1.regs .rdi _ di).trans hM.rbx
  have hsp1 : rspOf st1.data = G m + BitVec.ofNat 64 56 := (hm1.regs .rsp _ sp).trans (eval_ptr rfl 56)
  have hX1 : ∀ p : BitVec 64, (∃ q ∈ [(0, 56, 64), (0, 864, 992)], (G m).toNat + q.2.1 ≤ p.toNat ∧
      p.toNat < (G m).toNat + q.2.2) → (G m).toNat + 56 ≤ p.toNat ∧ p.toNat < (G m).toNat + 64 ∨
        (G m).toNat + 864 ≤ p.toNat ∧ p.toNat < (G m).toNat + 992 := fun p hp => in2 (by decide) hp
  have ha : ∀ e < 8, ∀ h < 2, word st1.data.dmem (G m + BitVec.ofNat 64 (864 + 16 * e + 8 * h)) = bW m k t e h :=
    fun e he h hh => by
      rw [show 864 + 16 * e + 8 * h = 864 + 8 * (2 * e + h) by omega,
        hm1.word hwf (r := 0) (sz := 2304) (by rw [rg]; rfl) rfl (by omega),
        beq_iff_eq.mp (List.all_eq_true.mp lb _ (List.mem_range.mpr (by omega)))]
      show BinOp.apply .xor .W64 ((Sym.load 0 _ 8).eval _) ((Sym.load 0 _ 8).eval _) = _
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [hld _ (by omega), hld _ (by omega), show 224 + 8 * (2 * e + h) = 224 + 16 * e + 8 * h by omega,
        hN.red e he h hh, bW_eq]
      congr 1
      obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
      · rw [show 1504 + 128 * 0 + 8 * (2 * e + h) = 1504 + 16 * e + 8 * h by omega, hM.blocks.c e he h hh]
        rfl
      · rw [show 1504 + 128 * 1 + 8 * (2 * e + h) = 1632 + 16 * e + 8 * h by omega, hM.blocks.z e he h hh]
        rfl
  have hb : ∀ e < 8, ∀ h < 2, word st1.data.dmem (G m + BitVec.ofNat 64 (608 + 128 * k + 16 * e + 8 * h)) =
      yW m k t e h := fun e he h hh => by
    rw [keepG hpre hf1 (o := 608 + 128 * k + 16 * e + 8 * h) (by omega) fun p hp => by have := hX1 p hp; omega]
    exact hM.blocks.y k hk2 e he h hh
  refine call_leaf hpc1 hmul (mulPre hpre hk1 hs hr ho hsp1 (by decide) (by omega) (by decide) (by omega) (by decide)
    (by omega) (by omega)) fun st2 hpc2 hsp2 hQ => .done _ ?_
  obtain ⟨hout, hfQ, hsv⟩ := mulOut hpre hs hr ho ha hb hQ
  have hX : ∀ p, ((∃ q ∈ [(0, 56, 64), (0, 864, 992)], (G m).toNat + q.2.1 ≤ p.toNat ∧
      p.toNat < (G m).toNat + q.2.2) ∨ ((G m).toNat + 1760 ≤ p.toNat ∧ p.toNat < (G m).toNat + 2016)) →
      KW m p ∧ p.toNat ≠ (G m).toNat + 79 := fun p hp => by
    unfold KW
    rcases hp with hp | hp
    · have := hX1 p hp; omega
    · omega
  refine ⟨hpc2, kmid_next hpre hM (hf1.trans hfQ) (fun p hp => (hX p hp).1) (fun p hp => (hX p hp).2)
    ((hsv.1 .rbp rfl).trans (hkq .rbp (by simp [keepR]) (by decide))) (hsv.2.2.trans hm1.df)
    ((hm1.kept hwf).trans hsv.2.1) (by rw [hsp2, hsp1, BitVec.add_assoc]; rfl)
    ((hsv.1 .r12 rfl).trans (hkq .r12 (by simp [keepR]) (by decide)))
    ((hsv.1 .r13 rfl).trans (hkq .r13 (by simp [keepR]) (by decide)))
    ((hsv.1 .rbx rfl).trans (hkq .rbx (by simp [keepR]) (by decide))), fun e he c hc q hq => ?_⟩
  rw [hout e he c hc q hq]
  rfl

/-- **The second product**: `B` by `y[k]`, turn `t`'s contribution to accumulator `k` at 1760. -/
theorem call3 {kk : Nat} (hp : Placed code kk) (hmul : Spec (Labels.label mulL) MulUnreduced.Pre MulUnreduced.Post)
    {m : MachineData} (hpre : Pre m) {t k : Nat} (st : MachineState) (hN : AN kk m t k st) :
    Eventually (step1 Host.exe) (ATb kk m t k) st := by
  have hM := hN.mid
  obtain ⟨hga, -, -, -, -⟩ := gp hpre
  have hk2 := hM.k2
  obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
  · refine call3_of hp hmul hpre st hN wN0 wN0_ok ?_
    have h0 : Match (Env.ofMachine st.data [(G m, 2304)] (fun _ => 0) (Host.addrOf (kk + 191)).toBitVec)
        (init [2304] [(.rsp, .ptr 0 64), (.r14, .ptr 0 (1504 + 128 * 0))]) st.data :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨hM.rsp.trans (eval_ptr rfl 64).symm, hN.r14.trans (eval_ptr rfl 1504).symm,
        trivial⟩ trivial trivial trivial
    exact h0.withAlign (r := 0) (k := 5) (by rw [Env.base_eq (b := G m) (n := 2304) rfl]; omega)
  · refine call3_of hp hmul hpre st hN wN1 wN1_ok ?_
    have h0 : Match (Env.ofMachine st.data [(G m, 2304)] (fun _ => 0) (Host.addrOf (kk + 191)).toBitVec)
        (init [2304] [(.rsp, .ptr 0 64), (.r14, .ptr 0 (1504 + 128 * 1))]) st.data :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨hM.rsp.trans (eval_ptr rfl 64).symm, hN.r14.trans (eval_ptr rfl 1632).symm,
        trivial⟩ trivial trivial trivial
    exact h0.withAlign (r := 0) (k := 5) (by rw [Env.base_eq (b := G m) (n := 2304) rfl]; omega)

end

end

end X86.Pilot.PairSteps7
