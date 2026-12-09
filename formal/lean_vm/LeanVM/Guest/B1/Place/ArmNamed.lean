/-
  LeanVM.Guest.B1.Place.ArmNamed

  open_stacked's named callees `opening_message`, `squeeze_point_from` and `opening_tail_round`, placed by their
  honest nodes at their call sites' sponges.
-/

module

public import LeanVM.Guest.B1.Place.ArmXT
public import LeanVM.Guest.B1.Place.OsProtoSpec
public import LeanVM.Guest.B1.Fs.SqueezePointKNode
public import LeanVM.Guest.B1.Fs.MessageKNodeC
public import LeanVM.Guest.B1.Fs.TailRoundKNode

/-!
# The named callees by their honest nodes

A named callee's tree, by its kind: `opening_message`'s a node of the Spec's data from the state `S` on the words and
nonce `m` (`OmNodeT`, `OmD`), `squeeze_point_from`'s from `S` (`SpfNodeT`, `SpfD`), `opening_tail_round`'s from `S`
on the words `w` (`OtrNodeT`, `OtrD`); each decorated from `S` (`om_kspec`, `spf_kspec`, `otr_kspec`). An arm's
callees' predicates: `armPreT H l` before level `l`'s positions, `armRestT H j` at index `j` after the levels.

`om_kidT`, `spf_kidT`, `otr_kidT`: a call at its honest values (`OmHonA`, `SpfHonA`, `OtrHonA`), on every memory
holding the caller's words, is complete placed within the callee's bound by its honest node (`om_kidBK`, `spf_kidBK`,
`otr_kidBK`), which satisfies `armXT`.
-/

namespace LeanVM.Guest.B1.Arm

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
open LeanVM.Guest.B1 LeanVM.Guest.B1.Whir
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier hiding Layout
open LeanVM.Guest.B1.Main (Layout MemL RegionL)

@[expose] public section

/-- **An `opening_message` tree is its honest node** from `S` on the words and nonce `m`. -/
def OmNodeT (S : KeccakState) (m : List E × E) (t : Tree) : Prop :=
  ∀ n nonce, osKindOf t.name = some (.msg n nonce) → ∃ σ, t = .node t.name σ [] [] ∧ OmD n S m.1 m.2 σ

/-- **A `squeeze_point_from` tree is its honest node** from `S`. -/
def SpfNodeT (S : KeccakState) (t : Tree) : Prop :=
  ∀ n, osKindOf t.name = some (.spf n) → ∃ σ, t = .node t.name σ [] [] ∧ SpfD n S σ

/-- **An `opening_tail_round` tree is its honest node** from `S` on the words `w`. -/
def OtrNodeT (S : KeccakState) (w : E × E) (t : Tree) : Prop :=
  osKindOf t.name = some .tail → ∃ σ, t = .node t.name σ [] [] ∧ OtrD S w.1 w.2 σ

theorem omNodeT_of_kind {t : Tree} {K : OsKind} (hK : osKindOf t.name = some K) (h : ∀ n nonce, K ≠ .msg n nonce)
    (S : KeccakState) (m : List E × E) : OmNodeT S m t := fun n nonce h' ↦
  absurd (Option.some.inj (hK.symm.trans h')) (h n nonce)

theorem spfNodeT_of_kind {t : Tree} {K : OsKind} (hK : osKindOf t.name = some K) (h : ∀ n, K ≠ .spf n)
    (S : KeccakState) : SpfNodeT S t := fun n h' ↦ absurd (Option.some.inj (hK.symm.trans h')) (h n)

theorem otrNodeT_of_kind {t : Tree} {K : OsKind} (hK : osKindOf t.name = some K) (h : K ≠ .tail)
    (S : KeccakState) (w : E × E) : OtrNodeT S w t := fun h' ↦ absurd (Option.some.inj (hK.symm.trans h')) h

section

variable {c : OsCfg} {args : List E} {cur tabs : E} {xs : List E} {tgt inn res : E} {pt pt1 : List E}

/-- **Level `l`'s calls before its positions**: their trees `armXT`, `opening_message`'s its honest node from the
state after the level's rounds on the level's message, `squeeze_point_from`'s from the state the message leaves. -/
abbrev armPreT (H : OsHonestA c args cur tabs xs tgt inn res pt pt1) (l : ℕ) (rd : Reader) (t : Tree) : Prop :=
  armXT rd t ∧ OmNodeT (osMsgInA c H.A0 H.sp l) (H.msg l) t ∧ SpfNodeT (osMsgOutA c H.A0 H.sp (H.msg l) l) t

/-- **The calls after the levels, at index `j`**: their trees `armXT`, closing round `j`'s `opening_tail_round` its
honest node from `osTailStA` on the round's words. -/
abbrev armRestT (H : OsHonestA c args cur tabs xs tgt inn res pt pt1) (j : ℕ) (rd : Reader) (t : Tree) : Prop :=
  armXT rd t ∧ (j < c.yrLog → OtrNodeT (osTailStA c H.sp H.tw j) (H.tw.getD j (0, 0)) t)

end

theorem omDeployed_nonce : ∀ p ∈ omDeployed, p.2 = 1 := by decide

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ} {κ : ℕ}

/-- **`opening_message` at its honest values, by its honest node.** -/
theorem om_kidT {f : FnId} {n nonce : ℕ} (hK : osKindOf f = some (.msg n nonce)) {M : Reader → Prop}
    {S : KeccakState} {m : List E × E} {a r : List E} (hH : OmHonA M S m n a r) {Lk : Layout}
    (hM : ∀ rd, LowDef κ rd → MemL rd Lk → M rd) {B : ℕ} (hT : TotalLe coreProgram fs f fun _ ↦ B) :
    CompleteAtDTBR fs cert κ f Lk a (Returns r) (fun rd t ↦ armXT rd t ∧ OmNodeT S m t) B := by
  have he := osKindEntry_ok hK
  simp only [osKindEntryOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at he
  obtain ⟨hp, rfl⟩ := he
  obtain ⟨hl, t, cu, out, t', rfl, rfl, hR⟩ := hH
  refine (om_kidBK hp (omDeployed_nonce _ hp) κ hT S m.1 m.2 t t' cu out hl
    (fun rd hl' hm ↦ hR rd (hM rd hl' hm))).toR.monoN le_rfl fun rd tr hn ⟨σ, ht, hD⟩ ↦
      ⟨armXT_of_not (by rw [hn]; exact armExactS_kind hK rfl), fun n' nonce' hK' ↦ ?_⟩
  rw [hn, hK] at hK'
  obtain ⟨rfl, -⟩ := OsKind.msg.inj (Option.some.inj hK')
  subst ht
  exact ⟨σ, rfl, hD⟩

/-- **`squeeze_point_from` at its honest values, by its honest node.** -/
theorem spf_kidT {f : FnId} {n : ℕ} (hK : osKindOf f = some (.spf n)) {M : Reader → Prop} {S : KeccakState}
    {a r : List E} (hH : SpfHonA M S n a r) {Lk : Layout} (hM : ∀ rd, LowDef κ rd → MemL rd Lk → M rd) {B : ℕ}
    (hT : TotalLe coreProgram fs f fun _ ↦ B) :
    CompleteAtDTBR fs cert κ f Lk a (Returns r) (fun rd t ↦ armXT rd t ∧ SpfNodeT S t) B := by
  have he := osKindEntry_ok hK
  simp only [osKindEntryOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at he
  obtain ⟨hn, rfl⟩ := he
  obtain ⟨t, z, p, t', rfl, rfl, hR⟩ := hH
  refine (spf_kidBK hn κ hT S t t' z p (fun rd hl hm ↦ hR rd (hM rd hl hm))).toR.monoN le_rfl
    fun rd tr hn' ⟨ht, hD⟩ ↦ ⟨armXT_of_not (by rw [hn']; exact armExactS_kind hK rfl), fun n' hK' ↦ ?_⟩
  rw [hn', hK] at hK'
  obtain rfl := OsKind.spf.inj (Option.some.inj hK')
  subst ht
  exact ⟨_, rfl, hD⟩

/-- **`opening_tail_round` at its honest values, by its honest node.** -/
theorem otr_kidT {f : FnId} (hK : osKindOf f = some .tail) {M : Reader → Prop} {S : KeccakState} {w : E × E}
    {a r : List E} (hH : OtrHonA M S w a r) {Lk : Layout} (hM : ∀ rd, LowDef κ rd → MemL rd Lk → M rd) {B : ℕ}
    (hT : TotalLe coreProgram fs f fun _ ↦ B) :
    CompleteAtDTBR fs cert κ f Lk a (Returns r) (fun rd t ↦ armXT rd t ∧ OtrNodeT S w t) B := by
  have he := osKindEntry_ok hK
  simp only [osKindEntryOk, beq_iff_eq] at he
  subst he
  obtain ⟨t, p, cl, x, t', rfl, rfl, hR⟩ := hH
  have w4 : word 4 0 = gen ^ 2 := word_two_pow (a := 2) (by decide)
  have hr : otrRetsE S p cl w.1 w.2 t' = [t', p * gen ^ 2,
      w.1 + ((⟨S, []⟩ : Fs).absorbAll [w.1, w.2] dsObserve).squeeze.1 *
        (cl + (1 + ((⟨S, []⟩ : Fs).absorbAll [w.1, w.2] dsObserve).squeeze.1) * w.2),
      ((⟨S, []⟩ : Fs).absorbAll [w.1, w.2] dsObserve).squeeze.1] := by
    simp only [otrRetsE, otrS, w4, word_one]
  rw [← hr]
  refine (otr_kidBK κ hT S t p cl x w.1 w.2 t' (fun rd hl hm ↦ hR rd (hM rd hl hm))).toR.monoN le_rfl
    fun rd tr hn ⟨ht, hD⟩ ↦ ⟨armXT_of_not (by rw [hn]; exact armExactS_kind hK rfl), fun _ ↦ ?_⟩
  subst ht
  exact ⟨_, rfl, hD⟩

end
end LeanVM.Guest.B1.Arm
