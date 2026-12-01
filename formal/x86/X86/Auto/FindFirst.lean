module

public import X86.Auto.FindFirstStep

/-!
# `Sequential::find_first` (`Find_first_c2cd4347`): the contract

The entry, then the head (`step1`: the exit, or `first_nonce` on batch `w + i`) and the return from the call
(`step2`: the hit's exit, or the next index), by one `Sym.loop` on `2 (n - i) + 1` at the head, `2 (n - i)` after the
call.
-/

namespace X86.Auto.FindFirst

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Auto.V X86.Code.F.Find_first_c2cd4347
open X86.Pilot.FoldReduce (firstIn Enc firstIn_cons)

@[expose] public section

section
variable [XHost] [AllocModel] {k : Nat} {m : MachineData}

omit [AllocModel] in
/-- **Back from `first_nonce`**: the hit's exit, or the next index. -/
theorem step2 (hp : Placed code k) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2H k m 2928 [] c2 (Inv2 m) g st) :
    Eventually (stepX) (fun st' => Ret m st' ∨ ∃ g', At2H k m 2928 [] c1 (Inv1 m) g' st' ∧ iN g' = iN g + 1) st := by
  obtain ⟨⟨hK, hW, hle, hres⟩, hlt, htag⟩ := id hA.p
  have hn : nOf m < 2 ^ 64 := (reg m .rdi).isLt
  have he := endC2_eval (env := c2.envAt k g st.data) (n := nOf m) (i := iN g)
    (by rw [vars_envAt, hK.1]; simp [nOf]) (by rw [vars_envAt]; simp) hn (g 24).isLt
  have ht1 : (SBool.cmp .eq .W64 (.var 25) (.lit 1)).eval (c2.envAt k g st.data) = predB m (iN g) := by
    show CmpOp.apply .eq .W64 (g 25) (BitVec.ofNat 64 1) = _
    rw [htag]
    cases predB m (iN g) <;> rfl
  have e1 : (g 24 + 1#64).toNat = iN g + 1 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.one_mod_eq_one.mpr (by decide),
      Nat.mod_eq_of_lt (by unfold iN at hlt; omega)]
  refine hA.walk hp w2 (by walk_ret) ⟨?_, ?_, trivial⟩
  · refine leafToHW hA (σ0 := Skel.idσ [18, 19, 20, 21, 22, 23]) (B := c1) (P' := Inv1 m) ok21 whole1
      fun st' hm hc => ⟨?_, fun hB => .inr ⟨_, hB, ?_⟩⟩
    · have hz : (!(SBool.cmp .eq .W64 (.var 25) (.lit 1)).eval (c2.envAt k g st.data)) = true := hc.1
      rw [ht1, Bool.not_eq_true'] at hz
      have hfr := At2H.leafFr hA rfl hm (by decide +kernel)
      refine ⟨?_, hW.step hfr, ?_, ?_⟩
      all_goals (try simp only [Keep, iN]); (try auto_ghosts)
      · exact hK
      · rw [e1]; omega
      · rw [e1, hres, firstIn_cons _ hlt, hz]
        rfl
    · simp only [iN]
      auto_ghosts
      exact e1
  · auto_ret hA
    have hz : (!(SBool.cmp .eq .W64 (.var 25) (.lit 1)).eval (c2.envAt k g st.data)) = false := hc.1
    rw [ht1, Bool.not_eq_false'] at hz
    have hfr := At2H.leafFr hA rfl hm (by decide +kernel)
    refine .inl ⟨h1, h2, ⟨hW.step hfr, h3⟩, ?_⟩
    rw [hres, firstIn_cons _ hlt, hz, reg,
      hm.regs .rax (.bin .merge .W8 (.lit 0) (.ite (.not endC2) (.lit 1) (.lit 0))) (by decide +kernel),
      flagT (he.trans (decide_eq_false (by omega))), reg,
      hm.regs .rdx (.bin .add .W64 (.var 24) (.lit 0)) (by decide +kernel)]
    refine ⟨rfl, fun j hj => ?_⟩
    have hj' : some (iN g) = some j := hj
    cases hj'
    rw [ev_bin, ev_var, ev_lit, vars_envAt, ap_add, BitVec.add_zero]
    simp

/-- **`find_first`'s contract.** -/
theorem spec (hp : Placed code k)
    (hfn : Spec (Labels.label X86.Code.F.Lanes_first_nonce_b25aaf49.sym) FirstNonce.Pre FirstNonce.Post) :
    Spec (Host.addrOf k) PreV PostV := fun m hpre =>
  (entry hp hpre).bind fun _ ⟨g, hA⟩ =>
    Sym.loop (Q := Ret m) (fun n st => (∃ g, n = 2 * (nOf m - iN g) + 1 ∧ At2H k m 2928 [] c1 (Inv1 m) g st) ∨
      ∃ g, n = 2 * (nOf m - iN g) ∧ At2H k m 2928 [] c2 (Inv2 m) g st)
      (fun _ _ h => h.elim
        (fun ⟨g, hn, hA⟩ => (step1 hp hpre hfn hA).mono fun _ q => q.elim .inl fun ⟨g', hB⟩ =>
          .inr ⟨_, by have := hB.p.2; have := hB.p.1.2.1; omega, .inr ⟨g', rfl, { hB with p := hB.p.1 }⟩⟩)
        fun ⟨g, hn, hA⟩ => (step2 hp hA).mono fun _ q => q.elim .inl fun ⟨g', hB, e⟩ =>
          .inr ⟨_, by have := hA.p.2.1; have := hB.p.2.2.1; omega, .inl ⟨g', rfl, hB⟩⟩)
      (.inl ⟨g, rfl, hA⟩)

end

end

end X86.Auto.FindFirst
