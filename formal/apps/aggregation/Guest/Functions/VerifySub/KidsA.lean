/-
  Guest.Functions.VerifySub.KidsA

  `verify_sub`'s sixteen callees within their bounds by trees of their predicates (`KidsDepBPR`) on
  an honest child: `squeeze_point_from`, `opening_message`, `verify_sub_loop0` and `keccak_claims` from
  their completeness, the others from theirs as hypotheses.
-/

module

public import Guest.Functions.VerifySub.CompleteA
public import Guest.Functions.VerifySub.RhoComplete
public import Guest.Functions.FiatShamir.SqueezePointC
import Guest.Value.Bits

/-!
# The callees

`KidOk k b P`: `KidsDepBPR`'s entry for one callee `k`, on every result before it entered within `b`
words by a tree of `P`, skipped with its tail frame at most `b`. On an honest child (`ChildSegs`):

- 5, `squeeze_point_from__L{m}` from the out-of-domain grind's permutation (`spf_kidOk`);
- 6, `opening_message__L1_L1` from the run `squeeze_point_from` returned, wherever it returned it
  (`om_kidOk`);
- 10, `verify_sub_loop0`, entered when the `KECCAK` table's log height `τ` is not zero (`rho_kidOk`);
- 11, `keccak_claims` from the run `verify_tables` returned (`kc_kidOk`).

`vs_kidsDepBPR`: all sixteen within `vsBs b` by trees of `vsPsA P`, from the twelve others' `KidOk`
at bounds `b j` and predicates `P j`.
-/

namespace LeanVM.Guest.Functions.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Functions
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Node LeanVM.Guest.Memory
open Common Common.Parameters
open Common.Transcript

@[expose] public section

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ}

/-- **Callee `k` within `b` words by a tree of `P`**, on every result before it: `KidsDepBPR`'s
entry. -/
def KidOk (fs : FnId → ℕ) (cert : FnId → V → ℕ) (κ : ℕ) (k : KidD) (b : ℕ) (P : Reader → Tree → Prop) :
    Prop :=
  ∀ pv, ((k pv).taken = true → CompleteAtDTBR fs cert κ (k pv).f (k pv).Lin (k pv).args (k pv).Out P b) ∧
    ((k pv).taken = false → fs (tailKey (k pv).f) ≤ b)

theorem ptr_mul_gen (b j : ℕ) : ptr b * gen ^ j = ptr (b + j) := by
  rw [gen_pow_eq_ofK, ← ofK_mul]
  unfold Common.Parameters.addressOfIndex
  rw [← pow_add]

theorem omName_one : omName (1, 1) = fn_idx% «opening_message__L1_L1» := by decide +kernel

namespace ChildSegs

variable {bytecode : List K} {iv : Digest256} {c : Child} (S : ChildSegs bytecode iv c)

theorem μs_mem : S.μs ∈ spfDeployed := by
  have h1 := S.hmu20
  have h2 := S.hmu30
  simp only [spfDeployed, List.mem_map, List.mem_range]
  exact ⟨S.μs - 6, by unfold μs; omega, by unfold μs; omega⟩

/-- **`squeeze_point_from__L{m}`** from the out-of-domain grind's permutation at `a.1`. -/
theorem spf_kidOk (hfit : Lift.RunsFit fs cert) (κ : ℕ) (bs : List ℕ) (sqE : ℕ) (a : ℕ × ℕ × ℕ)
    (Q : VsKidSlots) :
    KidOk fs cert κ ((S.kids bs sqE a Q).getD 5 noKid) (fs (spfName S.μs)) fun _ _ ↦ True := fun _ ↦
  ⟨fun _ ↦ squeeze_point_from_completeAt fs cert hfit κ S.μs_mem S.oodSt (challengeOf S.oodSt) a.1 (vb bs 6),
    fun hf ↦ nomatch hf⟩

/-- `opening_message__L1_L1` from the state `squeeze_point_from` leaves at `st`. -/
theorem om_completeAt (hfit : Lift.RunsFit fs cert) (κ : ℕ) (bs : List ℕ) (st : ℕ) :
    CompleteAtDTB fs cert κ fn_idx% «opening_message__L1_L1»
      [(st, cellsList S.spfFs.state), (vb bs 1 + 11, [S.oodV, S.busN]), (vb bs 7, [S.oodV])]
      [ptr st, ptr (vb bs 1) * gen ^ 11, ptr (vb bs 7)]
      (RunOut S.busSt [challengeOf S.busSt, powCell S.busSt] [ptr (cG bs)]) (fun _ ↦ True)
      (fs fn_idx% «opening_message__L1_L1») := by
  have h := opening_message_completeAt fs cert hfit κ (n := 1) (by decide) S.spfFs.state [S.oodV] rfl S.busN st
    (vb bs 1 + 11) (vb bs 7)
  rw [omName_one, ptr_mul_gen] at h
  rw [ptr_mul_gen]
  exact h

/-- **`opening_message__L1_L1`** from the run `squeeze_point_from` returned. -/
theorem om_kidOk (hfit : Lift.RunsFit fs cert) (κ : ℕ) (bs : List ℕ) (sqE : ℕ) (a : ℕ × ℕ × ℕ)
    (Q : VsKidSlots) :
    KidOk fs cert κ ((S.kids bs sqE a Q).getD 6 noKid) (fs fn_idx% «opening_message__L1_L1») fun _ _ ↦ True :=
  fun pv ↦ ⟨fun _ ↦ S.om_completeAt hfit κ bs (stAt (pv.getD 5 ([], [])) 0), fun hf ↦ nomatch hf⟩

/-- **`verify_sub_loop0`**, entered when `τ ≠ 0`: the point's first `τ` coordinates copied to `rho`. -/
theorem rho_kidOk (κ : ℕ) (bs : List ℕ) (sqE : ℕ) (a : ℕ × ℕ × ℕ) (Q : VsKidSlots) {Krho : ℕ}
    (hT : TotalLeOn coreProgram fs fn_idx% «verify_sub_loop0» LoopPre
      fun a ↦ logG (a.getD 1 0) * Krho + fs fn_idx% «verify_sub_loop0»)
    (htk : fs (tailKey fn_idx% «verify_sub_loop0») ≤ fs fn_idx% «verify_sub_loop0»)
    (hτ : S.τ ≤ S.kPt.length) (hτ64 : S.τ < 2 ^ 64 - 1) :
    KidOk fs cert κ ((S.kids bs sqE a Q).getD 10 noKid) (S.τ * Krho + fs fn_idx% «verify_sub_loop0»)
      fun _ _ ↦ True := fun _ ↦
  ⟨fun ht ↦
    have ht' : decide (S.τ ≠ 0) = true := ht
    rho_completeAt (Nat.pos_of_ne_zero (of_decide_eq_true ht')) hτ64 S.kPt hτ (vb bs 14) (vb bs 9) hT κ,
    fun hf ↦ by
      have hf' : decide (S.τ ≠ 0) = false := hf
      have h0 : S.τ = 0 := of_not_not (of_decide_eq_false hf')
      show fs (tailKey fn_idx% «verify_sub_loop0») ≤ S.τ * Krho + fs fn_idx% «verify_sub_loop0»
      rw [h0, Nat.zero_mul, Nat.zero_add]
      exact htk⟩

/-- **`keccak_claims`** from the run `verify_tables` returned. -/
theorem kc_kidOk (hfit : Lift.RunsFit fs cert) (κ : ℕ) (bs : List ℕ) (sqE : ℕ) (a : ℕ × ℕ × ℕ)
    (Q : VsKidSlots) :
    KidOk fs cert κ ((S.kids bs sqE a Q).getD 11 noKid) (fs fn_idx% «keccak_claims» + 7) fun _ _ ↦ True :=
  fun pv ↦ ⟨fun _ ↦ keccak_claims_completeAt fs cert hfit κ S.vtSt (by simp [kOuts]) (by simp [kIns])
    (stAt (vtRes pv) 0) (S.cL bs) (vb bs 15), fun hf ↦ nomatch hf⟩

end ChildSegs

/-- The callees' bounds: `b j` for those assumed, the proved ones' own. -/
def vsBs (fs : FnId → ℕ) (μ τ Krho : ℕ) (b : ℕ → ℕ) : List ℕ :=
  [b 0, b 1, b 2, b 3, b 4, fs (spfName μ), fs fn_idx% «opening_message__L1_L1», b 7, b 8, b 9,
    τ * Krho + fs fn_idx% «verify_sub_loop0», fs fn_idx% «keccak_claims» + 7, b 12, b 13, b 14, b 15]

/-- The callees' predicates: `P j` for those assumed, none for the proved ones. -/
def vsPsA (P : ℕ → Reader → Tree → Prop) : List (Reader → Tree → Prop) :=
  [P 0, P 1, P 2, P 3, P 4, fun _ _ ↦ True, fun _ _ ↦ True, P 7, P 8, P 9, fun _ _ ↦ True, fun _ _ ↦ True,
    P 12, P 13, P 14, P 15]

/-- The callees whose completeness `vs_kidsDepBPR` assumes. -/
def vsAssumed : List ℕ := [0, 1, 2, 3, 4, 7, 8, 9, 12, 13, 14, 15]

/-- **`verify_sub`'s callees within their bounds** on an honest child, from the assumed callees'
`KidOk`. -/
theorem vs_kidsDepBPR {bytecode : List K} {iv : Digest256} {c : Child} (S : ChildSegs bytecode iv c)
    (hfit : Lift.RunsFit fs cert) (κ : ℕ) (bs : List ℕ) (sqE : ℕ) (a : ℕ × ℕ × ℕ) (Q : VsKidSlots) {Krho : ℕ}
    (hT : TotalLeOn coreProgram fs fn_idx% «verify_sub_loop0» LoopPre
      fun a ↦ logG (a.getD 1 0) * Krho + fs fn_idx% «verify_sub_loop0»)
    (htk : fs (tailKey fn_idx% «verify_sub_loop0») ≤ fs fn_idx% «verify_sub_loop0»)
    (hτ : S.τ ≤ S.kPt.length) (hτ64 : S.τ < 2 ^ 64 - 1) (b : ℕ → ℕ) (P : ℕ → Reader → Tree → Prop)
    (hk : ∀ j ∈ vsAssumed, KidOk fs cert κ ((S.kids bs sqE a Q).getD j noKid) (b j) (P j)) :
    KidsDepBPR fs cert κ (S.kids bs sqE a Q) (vsBs fs S.μs S.τ Krho b) (vsPsA P) := by
  have h : ∀ j, j ∈ vsAssumed → KidOk fs cert κ ((S.kids bs sqE a Q).getD j noKid) (b j) (P j) := hk
  exact ⟨h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide), h 4 (by decide),
    S.spf_kidOk hfit κ bs sqE a Q, S.om_kidOk hfit κ bs sqE a Q, h 7 (by decide), h 8 (by decide),
    h 9 (by decide), S.rho_kidOk κ bs sqE a Q hT htk hτ hτ64, S.kc_kidOk hfit κ bs sqE a Q, h 12 (by decide),
    h 13 (by decide), h 14 (by decide), h 15 (by decide), trivial⟩

/-- The callees' names: the slots' `ncp`, `nvt`, `nos`, `nterm`. -/
def vsNamesA (μ d : ℕ) (ncp nvt nos nterm : FnId) : List FnId :=
  [fn_idx% «g_power_of_word», fn_idx% «g_power_of_word», fn_idx% «log2_ceil_in_the_exponent__L0_L34», ncp,
    fn_idx% «log2_ceil_in_the_exponent__L16_L34», spfName μ, fn_idx% «opening_message__L1_L1», busGrindName (d - 20),
    fn_idx% «verify_bus_gkr», nvt, fn_idx% «verify_sub_loop0», fn_idx% «keccak_claims», fn_idx% «verify_keccak»,
    fn_idx% «ring_switch_target», nos, nterm]

theorem vs_namesA {bytecode : List K} {iv : Digest256} {c : Child} (S : ChildSegs bytecode iv c) (bs : List ℕ)
    (sqE : ℕ) (a : ℕ × ℕ × ℕ) (Q : VsKidSlots) {ncp nvt nos nterm : FnId}
    (hQ : ∀ pv, (Q.cp pv).f = ncp ∧ (Q.vt pv).f = nvt ∧ (Q.os pv).f = nos ∧ (Q.term pv).f = nterm) :
    List.Forall₂ (fun k n ↦ ∀ pv, (k pv).f = n) (S.kids bs sqE a Q) (vsNamesA S.μs S.d ncp nvt nos nterm) :=
  .cons (fun _ ↦ rfl) <| .cons (fun _ ↦ rfl) <| .cons (fun _ ↦ rfl) <| .cons (fun pv ↦ (hQ pv).1) <|
    .cons (fun _ ↦ rfl) <| .cons (fun _ ↦ rfl) <| .cons (fun _ ↦ rfl) <| .cons (fun _ ↦ rfl) <|
    .cons (fun _ ↦ rfl) <| .cons (fun pv ↦ (hQ pv).2.1) <| .cons (fun _ ↦ rfl) <| .cons (fun _ ↦ rfl) <|
    .cons (fun _ ↦ rfl) <| .cons (fun _ ↦ rfl) <| .cons (fun pv ↦ (hQ pv).2.2.1) <|
    .cons (fun pv ↦ (hQ pv).2.2.2) .nil

/-- **`verify_sub` is complete on an honest child**, from the assumed callees' `KidOk` at every frame
pointer, the slots' names and the lift obligations `VsObl`: within its frame, its buffers and the
callees' bounds `vsBs`, by a node of flat shape on `vsPsA P` whose valuation satisfies `Qn`. -/
theorem verify_sub_completeV {bytecode : List K} {iv : Digest256} {c : Child} (S : ChildSegs bytecode iv c)
    (hfit : Lift.RunsFit fs cert) (hap : VsRunsApart cert) (κ : ℕ) (sqE : ℕ) (Q : ℕ → VsKidSlots)
    (own : ℕ → List (List E)) (hown : ∀ fp, List.Forall₂ (fun c s => c.length ≤ s) (own fp) vsSizes)
    (Lin : Main.Layout) (args : List E) (Qn : Reader → Val → Prop) {Krho : ℕ}
    (hT : TotalLeOn coreProgram fs fn_idx% «verify_sub_loop0» LoopPre
      fun a ↦ logG (a.getD 1 0) * Krho + fs fn_idx% «verify_sub_loop0»)
    (htk : fs (tailKey fn_idx% «verify_sub_loop0») ≤ fs fn_idx% «verify_sub_loop0»)
    (hτ : S.τ ≤ S.kPt.length) (hτ64 : S.τ < 2 ^ 64 - 1) (b : ℕ → ℕ) (P : ℕ → Reader → Tree → Prop)
    {ncp nvt nos nterm : FnId}
    (hQ : ∀ fp pv, ((Q fp).cp pv).f = ncp ∧ ((Q fp).vt pv).f = nvt ∧ ((Q fp).os pv).f = nos ∧
      ((Q fp).term pv).f = nterm)
    (hk : ∀ fp, ∀ j ∈ vsAssumed, KidOk fs cert κ ((vsKidsAt S fs cert sqE Q fp).getD j noKid) (b j) (P j))
    (hob : VsObl S fs cert κ sqE Q own Lin args Qn) :
    CompleteAtDTBR fs cert κ fn_idx% «verify_sub» Lin args (Returns [])
      (fun rd t => Budget.FlatShape coreProgram fn_idx% «verify_sub»
          (namedP fs (vsNamesA S.μs S.d ncp nvt nos nterm) (vsBs fs S.μs S.τ Krho b) ((vsPsA P).map (· rd))) t ∧
        ∃ σ bufs ks, t = .node fn_idx% «verify_sub» σ bufs ks ∧ Qn rd σ)
      (fs fn_idx% «verify_sub» + vsSizes.sum + (vsBs fs S.μs S.τ Krho b).sum) :=
  verify_sub_completeA S hfit hap κ sqE Q own hown Lin args _ _ _ Qn (fun fp ↦ vs_namesA S _ sqE _ (Q fp) (hQ fp))
    (fun fp ↦ vs_kidsDepBPR S hfit κ _ sqE _ (Q fp) hT htk hτ hτ64 b P (hk fp)) hob

end
end LeanVM.Guest.Functions.VerifySub
