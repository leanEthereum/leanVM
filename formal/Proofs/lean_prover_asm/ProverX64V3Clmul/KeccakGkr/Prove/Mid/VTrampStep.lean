module

public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.VTrampLoop
public import ProverX64V3Clmul.Pool.Basic

/-!
# `AtInstance::value`'s trampoline: a step (x86-64)

`edge82`: from directive `82` (past a step's bound checks, `eq[t]` and `sums[t][0]` regions `10`
and `11`), the step XORs `eq[t].mul_unreduced(sums[t][0])` into the accumulator (`acc_σBodyOf`, with
the limbs it loads, as at the entry: `limbs_of`, `vrd_same`), then reaches the next step, the next
task or the epilogue.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove.VTramp

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.FieldE (F192 F192Unreduced mulUnreduced)
open ProverX64V3Clmul.KeccakGkr.OpenAtInstanceClosure1 (code)
/-! ## A step's product -/

public section

variable [Host]

omit [Host] in
theorem ofNat_sub_one {L : Nat} (h1 : 1 ≤ L) (h2 : L < 2 ^ 64) :
    BitVec.ofNat 64 L - BitVec.ofNat 64 1 = BitVec.ofNat 64 (L - 1) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, toNat_ofNat_lt h2, toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega)]
  omega

/-- **Three limbs loaded from a region** whose bytes are as at the entry, where they hold `e`. -/
theorem limbs_of {env : Env} {r : Nat} {a : BitVec 64} {m0 : DataMem} {e : F192}
    (hb : env.base r = a) (hs : ∀ i < 24, env.mem0.get? (a + BitVec.ofNat 64 i) =
      m0.get? (a + BitVec.ofNat 64 i)) (hw : F192W m0 a e) :
    (⟨(Sym.load r (8 * 0) 8).eval env, (Sym.load r (8 * 1) 8).eval env,
      (Sym.load r (8 * 2) 8).eval env⟩ : F192) = e := by
  have hl : ∀ j < 3, (Sym.load r (8 * j) 8).eval env = [e.c0, e.c1, e.c2].getD j 0 := fun j hj ↦ by
    show env.load r (8 * j) 8 = _
    rw [ProverX64V3Clmul.Pool.load_eq_wordOf, hb]
    have h := hw j hj
    rw [show wordOf env.mem0 (a + BitVec.ofNat 64 (8 * j)) 8 =
        wordOf m0 (a + BitVec.ofNat 64 (8 * j)) 8 from wordOf_congr fun i hi ↦ by
      rw [add_add]; exact hs _ (by omega), h.2, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [hl 0 (by decide), hl 1 (by decide), hl 2 (by decide)]
  rfl

namespace Cx

variable {x : Cx} (hx : x.Ok) {k : Nat}
include hx

/-- At a cut whose dirty ranges are the frame and the accumulator, the bytes the job reads are as
at the entry. -/
theorem vrd_same {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k x.m0 80 x.Out NoH A P g st) (hd : A.dirty = limFS)
    (h0 : (A.envAt k g st.data).regions[0]? = some (x.fb, 88))
    (h9 : (A.envAt k g st.data).regions[9]? = some (x.slot, 56)) {p : BitVec 64}
    (hp : VRd x.E x.M p) (hm : (x.m0.dmem.get? p).isSome) :
    st.data.dmem.get? p = x.m0.dmem.get? p := by
  refine hA.frame p fun h ↦ ?_
  rcases h with h | h | h | h
  · rw [hd] at h
    rcases inLim_fs (x := x) h0 h9 (fun q hq ↦ by
        simp only [limFS, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl
        · exact .inl ⟨rfl, by decide⟩
        · exact .inr ⟨rfl, le_refl _⟩) h with h | h
    · exact hx.J p (frame_scratch' hx h) (.inl (.inl hp))
    · exact hx.inv.slotsApart p (slot_buf hx h) hp
  · exact h
  · exact job_notOut hx (.inl (.inl hp)) h
  · unfold Unm at h
    rw [Option.isNone_iff_eq_none] at h
    rw [h] at hm
    cases hm

/-- **A step** (directive `82`): `eq[t] · sums[t][0]` XORed into the accumulator, then the next
step, the next task or the epilogue. -/
theorem edge82 (hp : Placed code k) {i t : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 80 x.Out NoH c82 (PL x (L82 x i t)) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ g',
      At2 k x.m0 80 x.Out NoH c76 (PL x (L76 x i (t + 1))) g' st' ∨
      At2 k x.m0 80 x.Out NoH c60 (PL x (L60 x (i + 1))) g' st' ∨
      At2 k x.m0 80 x.Out NoH c125 (PL x (L125 x)) g' st') st := by
  obtain ⟨hPR, ⟨hsi, hil, hti, hti1, h40, h41, h43, h44, h45, h42, hacc⟩, hte, hts, h47, h48⟩ :=
    hA.p
  have hv := hPR.1
  have hreg : (c82.envAt k g st.data).regions = x.regs10 ++ [(g 47, 24), (g 48, 24)] :=
    regions_rs12 hx (c := c82) rfl hA.fixed hv
  have h0 : (c82.envAt k g st.data).regions[0]? = some (x.fb, 88) := by rw [hreg]; rfl
  have h9 : (c82.envAt k g st.data).regions[9]? = some (x.slot, 56) := by rw [hreg]; rfl
  have h10 : (c82.envAt k g st.data).base 10 = x.E.eq + BitVec.ofNat 64 (24 * t) := by
    rw [Env.base_eq (show (c82.envAt k g st.data).regions[10]? = some (g 47, 24) by
      rw [hreg]; rfl), h47]
  have h11 : (c82.envAt k g st.data).base 11 = x.E.sums + BitVec.ofNat 64 (48 * t) := by
    rw [Env.base_eq (show (c82.envAt k g st.data).regions[11]? = some (g 48, 24) by
      rw [hreg]; rfl), h48]
  have hsc : x.c.start * x.M.chunk ≤ t := le_trans (Nat.mul_le_mul_right _ hsi) hti
  have hi1 : (i + 1) * x.M.chunk < 2 ^ 64 := mul_lt hx (by omega)
  have htl : t + 1 < 2 ^ 64 := by omega
  have hsl := stop_lt hx
  -- The product of the limbs the step loads: `eq[t]` and `sums[t][0]`.
  have hprod : prodOf (c82.envAt k g st.data) 10 11 = x.stepV t := by
    have hE : limbsOf (c82.envAt k g st.data) 10 = x.M.eqv t :=
      limbs_of h10 (fun j hj ↦ vrd_same hx hA rfl h0 h9 (eq_vrd hte j hj)
        (mapped_of_words (hx.inv.eq t hte) j (by omega))) (hx.inv.eq t hte)
    have hS : limbsOf (c82.envAt k g st.data) 11 = x.M.sumv t :=
      limbs_of h11 (fun j hj ↦ vrd_same hx hA rfl h0 h9 (sums_vrd hts j hj)
        (mapped_of_words (hx.inv.sums t hts) j (by omega))) (hx.inv.sums t hts)
    rw [prodOf, hE, hS]
    rfl
  have hacc' : ∀ {σ : List (Nat × Sym)}, (∀ q ∈ σBody, σ.lookup q.1 = some q.2) →
      accOf (gOf σ (c82.envAt k g st.data)) = x.accAt (t + 1) := fun {σ} h ↦ by
    rw [show accOf (gOf σ (c82.envAt k g st.data)) = accOfIx accIx (gOf σ (c82.envAt k g st.data)) from rfl,
      acc_σBodyOf (a := 10) (b := 11) (ix := accIx) _ h,
      show accOfIx accIx (c82.envAt k g st.data).vars = accOf g from rfl, hacc, hprod,
      accAt_succ hsc]
  have hr9 : (SBool.cmp .eq .W64 (.bin .sub .W64 (.var 44) (.lit 1)) (.lit 0)).eval
      (c82.envAt k g st.data) = decide ((i + 1) * x.M.chunk - t = 1) := by
    rw [cond_eq, eval_sub, eval_var, eval_lit, eval_lit]
    change (g 44 - _ == _) = _
    rw [h44, ofNat_sub_one (by omega) (by omega)]
    by_cases h : (i + 1) * x.M.chunk - t = 1
    · rw [h]; rfl
    · rw [decide_eq_false h]
      simp only [beq_eq_false_iff_ne, ne_eq]
      exact fun he ↦ h (by have := ofNat_inj (by omega) (by decide) he; omega)
  have hlast : (SBool.cmp .eq .W64 (.var 40) (.var 3)).eval (c82.envAt k g st.data) =
      decide (i + 1 = x.c.stop) := by
    rw [cond_eq, eval_var, eval_var]
    change (g 40 == g 3) = _
    rw [h40, g_stop hx hA.fixed]
    by_cases h : i + 1 = x.c.stop
    · rw [h]; simp
    · rw [decide_eq_false h]
      simp only [beq_eq_false_iff_ne, ne_eq]
      exact fun he ↦ h (ofNat_inj (by omega) hsl he)
  have h41' : r11N.eval (c82.envAt k g st.data) = BitVec.ofNat 64 (24 * x.M.chunk * (i + 1)) := by
    rw [r11N, eval_add, eval_chunk24 _ (g_chunk hv), eval_var,
      show (c82.envAt k g st.data).vars 41 = g 41 from rfl, h41, ← BitVec.ofNat_add]
    congr 1
    ring
  refine At2.walk hp hA w82 ⟨trivial, trivial, trivial, trivial⟩ ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_,
    fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- The next step.
    have hL : ¬ (i + 1) * x.M.chunk - t = 1 := by
      simpa only [cond_not, hr9, Bool.not_eq_true', decide_eq_false_iff_not] using hc.1
    refine .done _ ⟨_, .inl (next hx hA hPR h0 h9 rfl rfl rfl hm hpc ok_w82_step.1
      ok_w82_step.2 (by decide) ⟨hsi, hil, by omega, by omega, ?_, ?_, ?_, ?_, ?_, ?_,
        hacc' (by decide)⟩)⟩
    · rw [gOf_keep' (by decide)]; exact h40
    · rw [gOf_keep' (by decide)]; exact h41
    · rw [gOf_given' (rfl : σStep.lookup 43 = _), eval_add, eval_var, eval_lit]
      change g 43 + _ = _
      rw [h43, ← BitVec.ofNat_add]
    · rw [gOf_given' (rfl : σStep.lookup 44 = _), eval_sub, eval_var, eval_lit]
      change g 44 - _ = _
      rw [h44, ofNat_sub_one (by omega) (by omega)]
      congr 1
    · rw [gOf_given' (rfl : σStep.lookup 45 = _), eval_add, eval_var, eval_lit]
      change _ + g 45 = _
      rw [h45, ← BitVec.ofNat_add]
      congr 1
      ring
    · rw [gOf_keep' (by decide)]; exact h42
  · -- The task's last step, the claim's last task: the epilogue.
    have hl : i + 1 = x.c.stop := by
      simpa only [hlast, decide_eq_true_eq] using hc.1
    have hL : (i + 1) * x.M.chunk - t = 1 := by
      simpa only [cond_not, hr9, Bool.not_eq_false', decide_eq_true_eq] using hc.2.1
    refine .done _ ⟨_, .inr (.inr (next hx hA hPR h0 h9 rfl rfl rfl hm hpc ok_w82_end.1
      ok_w82_end.2 (by decide) ⟨by rw [gOf_keep' (by decide)]; exact h42, ?_⟩))⟩
    rw [hacc' (by decide), ← hl]
    congr 1
    omega
  · -- The task's last step: the next task.
    have hl : ¬ i + 1 = x.c.stop := by
      simpa only [hlast, decide_eq_false_iff_not] using hc.1
    have hL : (i + 1) * x.M.chunk - t = 1 := by
      simpa only [cond_not, hr9, Bool.not_eq_false', decide_eq_true_eq] using hc.2.1
    refine .done _ ⟨_, .inr (.inl (next hx hA hPR h0 h9 rfl rfl rfl hm hpc ok_w82_next.1
      ok_w82_next.2 (by decide) ⟨by omega, by omega, ?_, ?_, ?_, ?_⟩))⟩
    · rw [gOf_keep' (by decide)]; exact h40
    · rw [gOf_given' (rfl : σNext.lookup 41 = _)]; exact h41'
    · rw [gOf_keep' (by decide)]; exact h42
    · rw [hacc' (by decide)]
      congr 1
      omega

end Cx

end

end ProverX64V3Clmul.KeccakGkr.Prove.VTramp
