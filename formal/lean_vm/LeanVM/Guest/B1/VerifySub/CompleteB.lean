/-
  LeanVM.Guest.B1.VerifySub.CompleteB

  `verify_sub`'s callees on an honest child: their ids, and the static ones within their bounds.
-/

module

public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.B1.VerifySub.H.Kids
public import LeanVM.Guest.B1.VerifySub.BoundsB
public import LeanVM.Guest.Budget.Bounded
import LeanVM.Guest.B1.VerifySub.H.KidsB
import LeanVM.Guest.B1.VerifySub.H.TermCtx
public import LeanVM.Guest.B1.VerifySub.H.Runs
import LeanVM.Guest.B1.Fs.LeafPlaced
import LeanVM.Guest.B1.Fs.MessageComplete
import LeanVM.Guest.B1.Fs.SqueezePoint
import LeanVM.Guest.Lift.OsCallees
import LeanVM.Guest.B1.Whir.CAtoms
import LeanVM.Guest.B1.Fs.SqueezesW

/-!
# `verify_sub`'s callees within their bounds

The names of `verify_sub`'s callees at the child's shape (`squeezeName_eq`, `busGrindName_eq`, `squeezeName_mem`);
what a callee returns read through a weaker `Out` (`CompleteAtB.monoOut`, `CompleteAtDTBR.monoOut`); the static
callees within their bounds: `squeeze_point_from`'s arm (`spf_kid`, any token returned, its permutations writing
their sponges' words: `SqueezesW.free`) and `opening_message__L1_L1` (`om_kid`, any token), on the free reader where
the message's permutations are any words (`MsgR.free`).
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Node LeanVM.Guest.Memory

@[expose] public section

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ}

theorem squeezeName_eq {μ : ℕ} (h1 : 20 ≤ μ) (h2 : μ ≤ 30) :
    squeezeNames.getD (μ - 20) 0 = spfName μ := by
  interval_cases μ <;> rfl

theorem busGrindName_eq (d : ℕ) : busGrindNames.getD d 0 = busGrindName d := rfl

theorem squeezeName_mem {μ : ℕ} (h1 : 20 ≤ μ) (h2 : μ ≤ 30) :
    squeezeNames.getD (μ - 20) 0 ∈ squeezeNames := by
  interval_cases μ <;> decide

theorem mem_stOm : fn_idx% «opening_message__L1_L1» ∈ vsStaticS := by simp [vsStaticS]

theorem omName_11 : omName (1, 1) = fn_idx% «opening_message__L1_L1» := by decide +kernel

/-- **A weaker `Out`.** -/
theorem _root_.LeanVM.Guest.B1.CompleteAtB.monoOut {k : ℕ} {f : FnId} {Lin : Main.Layout} {args : List E}
    {Out Out' : List E → Main.Layout → Prop} {B : ℕ} (h : CompleteAtB fs cert k f Lin args Out B)
    (hO : ∀ r L, Out r L → Out' r L) : CompleteAtB fs cert k f Lin args Out' B := fun fp =>
  let ⟨n, Lown, rets, Lout, ho, hw, hd, hn, hr⟩ := h fp
  ⟨n, Lown, rets, Lout, hO _ _ ho, hw, hd, hn, hr⟩

/-- **A weaker `Out`.** -/
theorem _root_.LeanVM.Guest.B1.CompleteAtDTBR.monoOut {k : ℕ} {f : FnId} {Lin : Main.Layout} {args : List E}
    {Out Out' : List E → Main.Layout → Prop} {T : Reader → Tree → Prop} {B : ℕ}
    (h : CompleteAtDTBR fs cert k f Lin args Out T B) (hO : ∀ r L, Out r L → Out' r L) :
    CompleteAtDTBR fs cert k f Lin args Out' T B := fun fp =>
  let ⟨n, Lown, rets, Lout, hn, ho, hw, hd, hr⟩ := h fp
  ⟨n, Lown, rets, Lout, hn, hO _ _ ho, hw, hd, hr⟩

/-- **`opening_message__L1_L1`**: one value, then the nonce, at the cursor `b + 11`; the value stored at `o`;
on the free reader it returns any cells and token. -/
theorem om_kidB (κ : ℕ) {B : ℕ} (hT : TotalLe coreProgram fs fn_idx% «opening_message__L1_L1» fun _ ↦ B)
    (t v nn c d t' : E) (b o : ℕ) :
    CompleteAtB fs cert κ fn_idx% «opening_message__L1_L1» [(b + 11, [v, nn]), (o, [v])]
      [t, ptr b * gen ^ 11, ptr o] (Returns [c, d, t', ptr b * gen ^ 11 * gen ^ 2]) B := by
  have hok := leafSpecOk_allP msg_leafSpec (1, 1) (by simp [omDeployed])
  rw [omName_11] at hok
  have hiff := opening_message_holds (1, 1) (by simp [omDeployed])
  rw [omName_11] at hiff
  refine completeRelB_of_leaf (M := MeaningOpeningMessage 1 1)
    (Pre := fun rd a r ↦ rd.free = true ∧ a = [t, ptr b * gen ^ 11, ptr o] ∧
      r = [c, d, t', ptr b * gen ^ 11 * gen ^ 2] ∧ ReadsAt rd (ptr b * gen ^ 11) [v, nn] ∧ ReadsAt rd (ptr o) [v])
    hok hiff (fun rd a r ⟨hf, ha, hr, hc, ho⟩ ↦ ?_) (fun a r q hq j hj ↦ ?_) κ hT _ _ _ fun rd hl hL ↦
      ⟨hl.free_eq, rfl, rfl, by rw [ofK_addr_mul_gen_pow]; exact hL (_, _) List.mem_cons_self,
        hL (_, _) (List.mem_cons_of_mem _ List.mem_cons_self)⟩
  · subst ha hr
    have hc1 : ReadsAt rd (ptr b * gen ^ 11) [v] := fun k hk ↦ by
      obtain rfl : k = 0 := by simpa using hk
      exact hc 0 (by simp)
    exact ⟨[v], rfl, hc1, ho, nn, fun _ ↦ hc 1 (by simp), c, d, t', Whir.MsgR.free hf _ _ _ _ _, by
      rw [mul_assoc, ← pow_add]⟩
  · simp only [msgSpec, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · have hjl : j < [v, nn].length := by simpa using hj
      exact ⟨[v, nn].getD j 0, fun rd ⟨_, ha, _, hc, _⟩ ↦ by
        subst ha; rw [List.getD_eq_getElem _ _ hjl]; exact hc j hjl⟩
    · have hjl : j < [v].length := by simpa using hj
      exact ⟨[v].getD j 0, fun rd ⟨_, ha, _, _, ho⟩ ↦ by
        subst ha; rw [List.getD_eq_getElem _ _ hjl]; exact ho j hjl⟩

/-- **`squeeze_point_from__L{n}`**: the first challenge and the Spec's `n - 1` squeezes from `S` stored at `b`; on
the free reader its permutations write their sponges' words and it returns any token past the first squeeze. -/
theorem spf_kidB {n : ℕ} (hn : n ∈ spfDeployed) (κ : ℕ) {B : ℕ}
    (hT : TotalLe coreProgram fs (spfName n) fun _ ↦ B) (S : KeccakState) (t t' z : E) (ht : n - 1 = 0 → t' = t)
    (b : ℕ) :
    CompleteAtB fs cert κ (spfName n) [(b, z :: ((⟨S, []⟩ : Fs).squeezeN (n - 1)).1)] [t, z, ptr b]
      (Returns [t']) B := by
  set rs := ((⟨S, []⟩ : Fs).squeezeN (n - 1)).1 with hrs
  refine completeRelB_of_leaf (M := MeaningSqueezePointFrom n)
    (Pre := fun rd a r ↦ rd.free = true ∧ a = [t, z, ptr b] ∧ r = [t'] ∧ ReadsAt rd (ptr b) (z :: rs))
    (leafSpecOk_allP spf_leafSpec n hn) (squeeze_point_from_holds n hn)
    (fun rd a r ⟨hf, ha, hr, hp⟩ ↦ ?_) (fun a r q hq j hj ↦ ?_) κ hT _ _ _ fun rd hl hL ↦
      ⟨hl.free_eq, rfl, rfl, hL (_, _) List.mem_cons_self⟩
  · subst ha hr
    exact ⟨rs, t', (SqueezesW.free hf (n - 1) S t t' ht).toR, hp, rfl⟩
  · simp only [spfSpec, List.mem_cons, List.not_mem_nil, or_false] at hq
    subst hq
    have hjl : j < (z :: rs).length := by
      simp only [List.length_cons, hrs, squeezeN_length]; simp at hj; omega
    exact ⟨(z :: rs).getD j 0, fun rd ⟨_, ha, _, hp⟩ ↦ by
      subst ha; rw [List.getD_eq_getElem _ _ hjl]; exact hp j hjl⟩

namespace ChildSegs

variable {bytecode : List K} {iv : Digest256} {c : Child} (S : ChildSegs bytecode iv c)

/-- `opening_message__L1_L1` on the honest child: the bus grind's permutation's cells, any token, the cursor past
the nonce. -/
theorem om_kid (κ : ℕ) (W : VsWordsOs fs) (bs : List ℕ) (t t' : E) :
    CompleteAtB fs cert κ fn_idx% «opening_message__L1_L1»
      [(vb bs 1 + 11, [S.oodV, S.busN]), (vb bs 7, [S.oodV])] [t, ptr (vb bs 1) * gen ^ 11, ptr (vb bs 7)]
      (Returns [challengeOf S.busSt, powCell S.busSt, t', ptr (cG bs)]) (W.Kst fn_idx% «opening_message__L1_L1») := by
  have e : ptr (cG bs) = ptr (vb bs 1) * gen ^ 11 * gen ^ 2 := by
    rw [mul_assoc, ← pow_add]; exact (ofK_addr_mul_gen_pow _ _).symm
  rw [e]
  exact om_kidB κ (W.hst _ mem_stOm) t S.oodV S.busN _ _ t' (vb bs 1) (vb bs 7)

/-- `squeeze_point_from` on the honest child, at its stack log's arm, returning any token. -/
theorem spf_kid (κ : ℕ) (W : VsWordsOs fs) (bs : List ℕ) (t t' : E) :
    CompleteAtB fs cert κ (squeezeNames.getD (S.μs - 20) 0) [(vb bs 6, S.oodZ)]
      [t, challengeOf S.oodSt, ptr (vb bs 6)] (Returns [t']) (armMax W.Kst squeezeNames) := by
  have hμ1 : 20 ≤ S.μs := S.hmu20
  have hμ2 : S.μs ≤ 30 := S.hmu30
  have hm := squeezeName_mem hμ1 hμ2
  have e := squeezeName_eq hμ1 hμ2
  have hT : TotalLe coreProgram fs (spfName S.μs) fun _ ↦ W.Kst (squeezeNames.getD (S.μs - 20) 0) := by
    rw [← e]; exact W.hst _ (List.mem_append_left _ (List.mem_append_right _ hm))
  have h := spf_kidB (cert := cert) (n := S.μs) (List.mem_map.2 ⟨S.μs - 6, List.mem_range.2 (by omega), by omega⟩)
    κ hT S.oodSt t t' (challengeOf S.oodSt) (fun h ↦ absurd h (by omega)) (vb bs 6)
  rw [← e] at h
  exact h.mono le_rfl (le_armMax W.Kst hm)

end ChildSegs

end
end LeanVM.Guest.B1.VerifySub
