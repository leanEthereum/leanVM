/-
  LeanVM.Guest.B1.Shift.ShiftKSpecC

  `verify_shift` complete by re-chosen trees decorated on its round records (`VshKS`).
-/

module

public import LeanVM.Guest.B1.Shift.ShiftAccs
public import LeanVM.Guest.B1.Shift.ShiftPlain
public import LeanVM.Guest.B1.Common.KSpecBridge
import LeanVM.Guest.B1.Tables.FlatAtT
import LeanVM.Guest.B1.Common.Find
import LeanVM.Guest.ValRef
import LeanVM.Parameters.Generator
import LeanVM.Guest.Data.ValNames.verify_shift

/-!
# `verify_shift`, complete and decorated

`recHp st n R m`: the records' token cells `recCell R (m j)`, `j ≤ n`, hold the states `st j`. `VshKS S S' t`: spec
states on `t`'s token accesses decorating it, its token parameter of state `S`, its returned token of state `S'`
(`recHp` on its round records, which its accesses read: `vsh_accs`).

`verify_shift_completeAtBEKS_tr`: `verify_shift_completeAtBE_tr`'s conclusion by trees re-chosen at `vshU`,
decorated (`VshKS`) at the state after the rounds (`vshSt`), owning their token accesses (`Tree.TokOwn`), reading but
by their token loads only in the caller's words or off their records' token cells (`Tree.PlainIn`,
`vsh_tree_plainIn`).
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.Value
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.EndExec
open LeanVM.Guest.B1.Main (Layout MemL RegionL)
open LeanVM.Guest.B1.Tables (recCell MemLay)

@[expose] public section

/-! ## The round records' heap -/

open Classical in
/-- **A heap on round records**: record `j ≤ n`'s token cell `recCell R (m j)` holds `st j`. -/
noncomputable def recHp (st : ℕ → KeccakState) (n : ℕ) (R : E) (m : ℕ) (A : K) : Option KeccakState :=
  if h : ∃ j, j ≤ n ∧ A = recCell R (m * j) then some (st h.choose) else none

theorem recHp_support {st : ℕ → KeccakState} {n : ℕ} {R : E} {m : ℕ} {A : K} (h : (recHp st n R m A).isSome = true) :
    ∃ j ≤ n, A = recCell R (m * j) := by
  unfold recHp at h
  split_ifs at h with hj
  · obtain ⟨j, hj, e⟩ := hj
    exact ⟨j, hj, e⟩
  · simp at h

/-- **A heap extending the records' heap holds their states**, the pointer's address nonzero and the records' cells
below the generator's order. -/
theorem recHp_ext {st : ℕ → KeccakState} {n : ℕ} {R : E} {m : ℕ} (hm : 0 < m) (hR : R.limb 0 ≠ 0)
    (hn : m * n < 2 ^ 64 - 1)
    {Hx : K → KeccakState} (hx : ∀ A s, recHp st n R m A = some s → Hx A = s) :
    ∀ j ≤ n, Hx (recCell R (m * j)) = st j := by
  intro j hj
  have he : ∃ i, i ≤ n ∧ recCell R (m * j) = recCell R (m * i) := ⟨j, hj, rfl⟩
  apply hx
  unfold recHp
  rw [dite_eq_left_of_eq_true (eq_true he)]
  obtain ⟨hi, e⟩ := he.choose_spec
  have e' := mul_left_cancel₀ hR e
  have hle : m * he.choose ≤ m * n := Nat.mul_le_mul_left m hi
  have hle' : m * j ≤ m * n := Nat.mul_le_mul_left m hj
  have hij : m * j = m * he.choose := gpow_injOn (by simp only [Set.mem_Iio]; omega)
    (by simp only [Set.mem_Iio]; omega) e'
  rw [← Nat.eq_of_mul_eq_mul_left hm hij]

/-- **`verify_shift`'s tree decorated on its token accesses**, its token parameter of state `S`, its returned token
of state `S'`. -/
def VshKS (S S' : KeccakState) (t : Memory.Tree) : Prop :=
  t.KSpecOnIO coreProgram guestTk (fun A ↦ ∃ b, (b, A) ∈ t.accs coreProgram guestTk)
    (fun ins outs ↦ ins 0 = S ∧ outs 0 = S')

/-- **`verify_shift`'s valuation's buffers**: `r_w` at `g^eW`, the records after it at `g^(eW + 7)`, holding
`vshLay`'s words. -/
def VshQ (S : KeccakState) (xs chis out input prev : List E) (τ : ℕ) (cur : E) (tr : ℕ → E) (rd : Reader)
    (σ : Val) : Prop :=
  ∃ eW, σ (.n 8) = ofK (addressOfIndex eW) ∧ σ (.n 440) = ofK (addressOfIndex (eW + 7)) ∧
    MemLay rd (vshLay S xs chis out input prev τ cur tr eW (eW + 7))

section Placed

variable {cert : FnId → V → ℕ} {τ : ℕ} {S : KeccakState} {chis out input prev xs point : List E}
  {oc ic : List E × E} {s' : Fs} {tr : ℕ → E} {curE chiE wdE rhoE owE tbE : ℕ}

/-- **`verify_shift_completeAtBE_tr` by trees re-chosen at `vshU`, decorated on their round records**, owning their
token accesses, reading in the caller's words or off their token cells. -/
theorem verify_shift_completeAtBEKS_tr (κ : ℕ) (tr : ℕ → E) (h0 : 0 < τ) (h28 : τ ≤ 28)
    (hchl : τ ≤ chis.length) (hol : out.length = keccakOutputWords) (hil : input.length = keccakInputWords)
    (hpl : prev.length = keccakPrevWords.length)
    (hrun : RunsTo (verifyShift (chis.take τ) out input prev) ⟨S, []⟩ xs (point, oc, ic) s') (tok : E) :
    CompleteAtDTBR B2C.fs cert κ fn_idx% «verify_shift»
      (vshLin xs chis out input prev point (vshWts S (chis.take τ) point) curE chiE wdE rhoE owE)
      [tok, ofK (addressOfIndex curE), gen ^ τ, ofK (addressOfIndex chiE), ofK (addressOfIndex wdE),
        ofK (addressOfIndex rhoE), ofK (addressOfIndex owE), ofK (addressOfIndex tbE)]
      (Returns [tr τ, ofK (addressOfIndex curE) * gen ^ xs.length, ic.2, oc.2])
      (fun rd t ↦ t.Every (ExactAt coreProgram rd) ∧ VshKS S (vshSt S xs out input prev τ) t ∧
        t.TokOwn coreProgram guestTk ∧ t.PlainIn coreProgram guestTk
          (RegionL (vshLin xs chis out input prev point (vshWts S (chis.take τ) point) curE chiE wdE rhoE owE)))
      3069 := by
  have h := completeAt_flatDTBR (fs := B2C.fs) (cert := cert) vsh_find vsh_not_loop κ _ _ _ vsh_body vsh_flat
    vsh_addrs (vshSizes τ) (fun _ ↦ vshOwn S xs chis out input prev τ (ofK (addressOfIndex curE)) tr)
    (fun _ ↦ vsh_own_fit ..)
    (fun fp ↦ [vshKid τ (fp + B2C.fs fn_idx% «verify_shift») chiE rhoE tbE
      (vshLin xs chis out input prev point (vshWts S (chis.take τ) point) curE chiE wdE rhoE owE ++
        bufL (fp + B2C.fs fn_idx% «verify_shift») (vshSizes τ)
          (vshOwn S xs chis out input prev τ (ofK (addressOfIndex curE)) tr))])
    (VshQ S xs chis out input prev τ (ofK (addressOfIndex curE)) tr) [fun _ ↦ True] [vshLoopB τ] (vshLoopB τ)
    (fun fp ↦ ⟨fun _ ↦ vsh_loop_completeB κ h0 h28 hrun hchl _ _, trivial⟩)
    (fun fp ↦ by simp [kidsBoundL, vshKid]) (fun _ ↦ le_rfl)
    (fun fp k hk _ i ⟨q, hq, h1, h2⟩ ↦ by
      simp only [List.mem_singleton] at hk
      subst hk
      exact (List.mem_append.mp hq).imp (fun hq ↦ ⟨q, hq, h1, h2⟩) (fun hq ↦ ⟨q, hq, h1, h2⟩))
    (fun fp rd hB hL k hk ↦ by
      simp only [List.mem_singleton] at hk
      subst hk
      exact Main.memL_append.mpr ⟨hL, hB⟩)
    (fun fp outs ho rd hlow hB hL ↦ by
      obtain ⟨σ, hp, hdo, hh, hsz, hbs, hcm, hld, -⟩ :=
        vsh_valuation h0 h28 hrun hchl hol hil hpl κ tok _ outs ho rd hlow hB hL
      refine ⟨σ, hp, hdo, hh, hsz, hbs, hcm, hld, ?_⟩
      rw [vsh_allocs] at hbs
      simp only [List.map_cons, List.map_nil, vshSizes, bases, List.cons.injEq, and_true] at hbs
      exact ⟨_, hbs.1, hbs.2, (vsh_reads hL hB).2.2.2.2.2⟩)
  refine (h.monoV ?_ fun _ _ _ _ h => h).reout vshU_outOnly
    (ν := vshNu S xs out input prev τ (ofK (addressOfIndex curE))) fun rd t rets hlow hL hn hv hT => ?_
  · obtain ⟨h1, h2⟩ := vsh_words
    have : τ * Count.wSKt fn_idx% «verify_shift_loop0» ≤ τ * 81 := Nat.mul_le_mul_left τ h2
    simp only [vshSizes, vshLoopB, List.sum_cons, List.sum_nil]
    generalize τ * Count.wSKt fn_idx% «verify_shift_loop0» = m at this ⊢
    omega
  obtain ⟨σ, ks, rfl, ⟨eW, h8, h440, hm⟩, -⟩ := hT
  have hfree := hlow.free_eq
  have hv' := valid_reout (ν := vshNu S xs out input prev τ (ofK (addressOfIndex curE))) vshU_outOnly hfree _ hv
  refine ⟨every_exact_of_free vsh_exactFree hv' (by rw [name_reout]; rfl) rd, ?_, vsh_tokOwn h0 h28 hv h440,
    vsh_tree_plainIn hfree h0 h28 hrun hchl hol hil hpl hm hv h8 h440 _⟩
  have hx : ReadsAt rd (ofK (addressOfIndex curE)) xs := hL (curE, xs) (by simp [vshLin])
  have hrho : ReadsAt rd (ofK (addressOfIndex rhoE)) point := hL (rhoE, point) (by simp [vshLin])
  have hR0 : (ofK (addressOfIndex (eW + 7))).limb 0 ≠ 0 := by rw [limb_ofK]; exact pow_ne_zero _ g_ne_zero
  refine ⟨recHp (vshSt S xs out input prev) τ (ofK (addressOfIndex (eW + 7))) 6, fun A hA => ?_, fun Hx hHx => ?_⟩
  · obtain ⟨j, hj, rfl⟩ := recHp_support hA
    rw [vsh_accs h0 h28 hv h440]
    exact ⟨false, chainAccs_read (a := fun i => recCell (ofK (addressOfIndex (eW + 7))) (6 * i)) hj⟩
  · exact vsh_kspec hfree h0 h28 hrun hchl hx hrho hm hv h8 h440 (recHp_ext (by norm_num) hR0 (by omega) hHx)

end Placed

end
end LeanVM.Guest.B1
