module

public import X86.Pilot.PairSums
public import X86.Pilot.PairSteps3

/-!
# `keccak_gkr::table::Summand::pair`: the contract

The second value and the output (`sum1`), then the contract (`spec`): the entry, the lane, turn and `k` loops as one
`Sym.loop` over their heads (measure `(200 - t) * 10 + phase`, `t` the turn), the copy, the sums and the exit. The
callees' contracts (`along`, `mul_unreduced`, `reduce`, `memcpy`) are hypotheses. The precondition is `PairModel.Pre`
and `PairSteps.Apt` (`low`, `high` and `constant` apart, as `pair`'s callers pass them).
-/

namespace X86.Pilot.PairSpec

open X86.Sym X86.Code.F.Pair X86.Pilot.PairWalks X86.Pilot.PairModel X86.Pilot.PairInv
open X86.Pilot.PairSteps X86.Pilot.PairSteps2 X86.Pilot.PairSteps8 X86.Pilot.PairSums

@[expose] public section

section
variable [Host]

/-- **The second value and the output.** -/
theorem sum1 {kk : Nat} (hp : Placed code kk) {m : MachineData} (hpre : Pre m) (st : MachineState)
    (hA : AS kk m 1 st) : Eventually (step1 Host.exe) (EXb kk m) st := by
  obtain ⟨hga, g1, g2, g3, g4⟩ := gp hpre
  obtain ⟨hmG, -⟩ := mapG hpre hA.fix.kept
  have hwf := wfS hpre hA.fix.kept 0
  let E := Env.ofMachine st.data [(G m, 2304), (outP m, 32)] (fun _ => 0) 0
  have hm : Match E (SS 1) st.data := by
    have h0 : Match E (init [2304, 32] [(.rsp, .ptr 0 64), (.rbx, .ptr 0 (1760 + 256 * 1)), (.rcx,
        .ptr 0 (192 + 16 * 1)),
        (.rax, .ptr 0 208)]) st.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hA.rsp.trans (eval_ptr rfl 64).symm, hA.rbx.trans (eval_ptr rfl 2016).symm,
        hA.rcx.trans (eval_ptr rfl 208).symm, hA.rax.trans (eval_ptr rfl 208).symm, trivial⟩ trivial trivial trivial
    refine (h0.withAlign (r := 0) (k := 5) ?_).withAlias ?_
    · rw [Env.base_eq (b := G m) (n := 2304) rfl]; omega
    · show E.load 0 80 8 = E.base 1 + BitVec.ofInt 64 0
      rw [load_eq (r := 0) rfl hmG (by decide), hA.fix.aOut, Env.base_eq (b := outP m) (n := 32) rfl,
        show BitVec.ofInt 64 0 = BitVec.ofNat 64 0 from rfl, BitVec.add_zero]
  have hfl := hA.flag
  have hfe := sflag_eval E
  refine walk_then hp wS1 hwf (by walk_ret) hA.pc hm ⟨fun _ ⟨_, hc, _⟩ => ?_,
    fun st' ⟨hm', _, hpc'⟩ => .done _ ?_, trivial⟩
  · have h : SBool.eval E (.not (.cmp .eq .W8 (.bin .and .W8 (.un .trunc .W32 (.reg .rsi)) (.lit 1)) (.lit 0))) =
        true := hc.1
    rw [hfe] at h
    simp only [Bool.not_eq_true', decide_eq_false_iff_not] at h
    simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte] at hfl
    exact absurd hfl h
  ok_split wS1_ok with hs o0 o8 o16 o24 ww rg
  unfold sOk at hs
  ok_split hs with s192 s200 si cx bx sp kr
  have hf := fr2 hm' hwf ww
  have oK := hpre.oK
  have o0' := hpre.oNw
  unfold Apart at oK
  unfold NoWrap at o0'
  have hsa : ∀ o, o + 8 ≤ 56 → word st'.data.dmem (SA m + BitVec.ofNat 64 o) =
      word st.data.dmem (SA m + BitVec.ofNat 64 o) := fun o ho =>
    keepW hf (by rw [sa_add hpre (by omega)]; omega) fun p hp => by
      rw [sa_add hpre (by omega)]
      rcases hp with h | h <;> omega
  have hw : ∀ o, o + 8 ≤ 32 → word st'.data.dmem (outP m + BitVec.ofNat 64 o) = (loadSym wS1.S1.mem 1 o 8).eval E :=
    fun o ho => hm'.word hwf (r := 1) (sz := 32) (by rw [rg]; rfl) rfl ho
  have hld : ∀ o, o + 8 ≤ 2304 → (Sym.load 0 o 8).eval E = word st.data.dmem (G m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq (r := 0) rfl hmG ho
  refine ⟨hpc', (hm'.regs .rbp _ (beq_iff_eq.mp (List.all_eq_true.mp kr .rbp (by simp)))).trans hA.fix.rbp,
    fun o ho h8 => (hsa o (by omega)).trans (hA.fix.pushes o ho h8), ?_, hA.fix.kept.trans (hm'.kept hwf),
    hm'.df.trans hA.fix.df, fun k hk c hc => ?_, (hA.fix.frame.trans hf).mono fun p hp => ?_⟩
  · rw [← sa48 m, hsa 48 (by decide), sa48]
    exact hA.fix.ret
  · obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
    all_goals obtain rfl | rfl : c = 0 ∨ c = 1 := by omega
    · rw [show 16 * 0 + 8 * 0 = 0 from rfl, hw 0 (by decide), o0, hld 192 (by decide)]
      exact hA.done 0 (by decide) 0 (by decide)
    · rw [show 16 * 0 + 8 * 1 = 8 from rfl, hw 8 (by decide), o8, hld 200 (by decide)]
      exact hA.done 0 (by decide) 1 (by decide)
    · rw [show 16 * 1 + 8 * 0 = 16 from rfl, hw 16 (by decide), o16]
      exact coefM hpre hA 0 (by decide)
    · rw [show 16 * 1 + 8 * 1 = 24 from rfl, hw 24 (by decide), o24]
      exact coefM hpre hA 0 (by decide)
  · rcases hp with h | h | h
    · exact .inr h
    · exact .inr ((inRange_iff hpre.kNw).mpr ⟨by omega, by omega⟩)
    · exact .inl ((inRange_iff hpre.oNw).mpr ⟨by omega, by omega⟩)

/-- The loop's heads, by measure. -/
def LI (kk : Nat) (m : MachineData) (n : Nat) (st : MachineState) : Prop :=
  (∃ l, OH kk m l st ∧ n = (200 - 8 * l) * 10 + 9) ∨ (∃ t, MH kk m t st ∧ n = (200 - t) * 10 + 8) ∨
    (∃ t, KH kk m t 0 st ∧ n = (200 - t) * 10 + 6) ∨ (∃ t, KH kk m t 1 st ∧ n = (200 - t) * 10 + 3)

/-- **The contract**: placed anywhere, `pair` writes `Acc8::sum` of both accumulators to the output. -/
theorem spec {kk : Nat} (hp : Placed code kk) (hal : Spec (Labels.label alL) Along.Pre Along.Post)
    (hmul : Spec (Labels.label mulL) MulUnreduced.Pre MulUnreduced.Post)
    (hred : Spec (Labels.label redL) AccReduce.Pre AccReduce.Post)
    (hmc : Spec (Labels.label "memcpy") Memcpy.Pre Memcpy.Post) :
    Spec (Host.addrOf kk) (fun m => Pre m ∧ Apt m) Post := by
  intro m ⟨hpre, ha⟩
  have fin : ∀ st, AM kk m st → Eventually (step1 Host.exe) (Ret m) st := fun st hM =>
    Eventually.bind (cstep hp hpre st hM) fun st1 h1 => Eventually.bind (sum0 hp hpre st1 h1) fun st2 h2 =>
      Eventually.bind (sum1 hp hpre st2 h2) fun st3 h3 => exit hp hpre st3 h3
  refine Eventually.bind (entry hp hpre) fun st0 h0 => ?_
  refine Sym.loop (Q := Ret m) (LI kk m) (fun n st hI => ?_) (Or.inl ⟨0, h0, rfl⟩)
  rcases hI with ⟨l, hO, rfl⟩ | ⟨t, hH, rfl⟩ | ⟨t, hK, rfl⟩ | ⟨t, hK, rfl⟩
  · have := hO.lt
    exact Eventually.mono (PairSteps3.lane hp hal hpre st hO) fun st' h =>
      .inr ⟨(200 - 8 * l) * 10 + 8, by omega, .inr (.inl ⟨8 * l, h, rfl⟩)⟩
  · have := hH.lt
    exact Eventually.mono (PairSteps5.turn hp hpre ha st hH) fun st' h =>
      .inr ⟨(200 - t) * 10 + 6, by omega, .inr (.inr (.inl ⟨t, h, rfl⟩))⟩
  · have := hK.lt
    refine Eventually.bind (PairSteps6.call1 hp hmul hpre st hK) fun s1 h1 =>
      Eventually.bind (PairSteps6.call2 hp hred hpre s1 h1) fun s2 h2 =>
      Eventually.bind (PairSteps7.call3 hp hmul hpre s2 h2) fun s3 h3 =>
      Eventually.bind (PairSteps10.back hp hmc hpre s3 h3) fun s4 h4 => ?_
    rcases h4 with ⟨-, h⟩ | ⟨h, -⟩
    · exact .done _ (.inr ⟨(200 - t) * 10 + 3, by omega, .inr (.inr (.inr ⟨t, h, rfl⟩))⟩)
    · exact absurd h (by decide)
  · have := hK.lt
    refine Eventually.bind (PairSteps6.call1 hp hmul hpre st hK) fun s1 h1 =>
      Eventually.bind (PairSteps6.call2 hp hred hpre s1 h1) fun s2 h2 =>
      Eventually.bind (PairSteps7.call3 hp hmul hpre s2 h2) fun s3 h3 =>
      Eventually.bind (PairSteps10.back hp hmc hpre s3 h3) fun s4 h4 => ?_
    rcases h4 with ⟨h, -⟩ | ⟨-, h | ⟨h8, h⟩ | h⟩
    · exact absurd h (by decide)
    · have := h.lt
      exact .done _ (.inr ⟨(200 - (t + 1)) * 10 + 8, by omega, .inr (.inl ⟨t + 1, h, rfl⟩)⟩)
    · have := h.lt
      exact .done _ (.inr ⟨(200 - 8 * ((t + 1) / 8)) * 10 + 9, by omega, .inl ⟨(t + 1) / 8, h, rfl⟩⟩)
    · exact Eventually.mono (fin s4 h) fun _ h => .inl h

end

end

end X86.Pilot.PairSpec
