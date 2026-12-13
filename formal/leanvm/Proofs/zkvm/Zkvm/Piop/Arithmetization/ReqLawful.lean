/-
  Zkvm.Piop.Arithmetization.ReqLawful

  A circuit's requirement-channel metadata, proved interaction by interaction: `req_lawful`.
-/

module

public import Zkvm.Piop.Arithmetization.Channels
public import Clean.Circuit.Explicit

/-!
# Requirement channels, interaction by interaction

Clean asks of a circuit that its declared channel lists cover its interactions
(`Operations.RequirementsChannelsLawful`): every channel it touches is a guarantee or a requirement
channel, and every interaction off the requirement channels meets its requirements. `simp` with
`circuit_norm` proves it by normalizing the whole circuit, its messages included, which none of
the three facts reads. `ReqLawful gs rs c` says it of every offset of `c`; it holds of a bind
whose parts satisfy it (`ReqLawful.bind`), of a pull on a guarantee channel (`reqLawful_pull`) and
of any interaction on a requirement channel (`reqLawful_push`, `reqLawful_pullIf`), whatever the
message. `req_lawful` proves the field of a table's circuit from these, the circuit's `do` block
taken apart bind by bind. It pays on a circuit of many interactions (the `KECCAK` table's sixty);
on a few, `simp` costs no more than this module's import. It takes the reads, pulls, pushes and
`pure`; a circuit that also witnesses or asserts needs their lemmas added.
-/

namespace LeanVM.Arithmetization

open LeanVM.Parameters Common.Parameters Operations

@[expose] public section

/-- `c`'s operations at every offset are lawful for the guarantee channels `gs` and the
requirement channels `rs`. -/
def ReqLawful {α : Type} (gs rs : List (RawChannel K)) (c : Circuit K α) : Prop :=
  ∀ n, (c.operations n).RequirementsChannelsLawful gs rs

variable {gs rs : List (RawChannel K)}

/-- Two lawful operation lists append to a lawful one. -/
theorem requirementsChannelsLawful_append {ops₁ ops₂ : Operations K}
    (h₁ : ops₁.RequirementsChannelsLawful gs rs) (h₂ : ops₂.RequirementsChannelsLawful gs rs) :
    (ops₁ ++ ops₂).RequirementsChannelsLawful gs rs := by
  obtain ⟨a₁, b₁, c₁⟩ := h₁
  obtain ⟨a₂, b₂, c₂⟩ := h₂
  refine ⟨?_, ?_, fun env h ↦ ?_⟩
  · rw [subcircuitChannelsWithRequirements_append]
    exact List.append_subset.2 ⟨a₁, a₂⟩
  · rw [shallowChannels_append]
    intro c hc
    rcases List.mem_append.1 hc with hc | hc
    exacts [b₁ c hc, b₂ c hc]
  · rw [ConstraintsHold.Shallow, forAllNoOffset_append] at h
    rw [InChannelsOrRequirements, forAllNoOffset_append]
    exact ⟨c₁ env h.1, c₂ env h.2⟩

/-- A circuit whose parts satisfy `ReqLawful` satisfies it. -/
theorem ReqLawful.bind {α β : Type} {f : Circuit K α} {g : α → Circuit K β}
    (hf : ReqLawful gs rs f) (hg : ∀ a, ReqLawful gs rs (g a)) : ReqLawful gs rs (f >>= g) :=
  fun n ↦ by
    rw [Circuit.bind_operations_eq]
    exact requirementsChannelsLawful_append (hf n) (hg _ _)

/-- A circuit with no operations satisfies `ReqLawful`. -/
theorem ReqLawful.pure {α : Type} (a : α) : ReqLawful gs rs (pure a : Circuit K α) := fun _ ↦ by
  simp [circuit_norm]

/-- An interaction on a requirement channel, of either direction. -/
theorem reqLawful_interact {i : AbstractInteraction K} (h : i.channel ∈ rs) :
    ReqLawful gs rs (fun _ ↦ ((), [.interact i]) : Circuit K Unit) := fun _ ↦ by
  simp [circuit_norm, h]

/-- A pull on a guarantee channel: its multiplicity `1` meets a pull's requirement. -/
theorem reqLawful_pull {M : TypeMap} [ProvableType M] {ch : Channel K M} (msg : M (Expression K))
    (h : ch.toRaw ∈ gs) : ReqLawful gs rs (ch.pull msg) := fun _ ↦ by
  simp [circuit_norm, h]

theorem reqLawful_push {M : TypeMap} [ProvableType M] {ch : Channel K M} (msg : M (Expression K))
    (h : ch.toRaw ∈ rs) : ReqLawful gs rs (ch.push msg) :=
  reqLawful_interact h

theorem reqLawful_pullIf {M : TypeMap} [ProvableType M] {ch : Channel K M} (f : Expression K)
    (msg : M (Expression K)) (h : ch.toRaw ∈ rs) : ReqLawful gs rs (ch.pullIf f msg) :=
  reqLawful_interact h

/-- A constraint has no interaction. -/
theorem reqLawful_assertZero (e : Expression K) : ReqLawful gs rs (assertZero e) := fun _ ↦ by
  simp [circuit_norm]

theorem reqLawful_memRead (a c : Expression K) (v : Vector (Expression K) 2)
    (h₁ : MemPull.toRaw ∈ gs) (h₂ : MemPush.toRaw ∈ rs) : ReqLawful gs rs (memRead a c v) :=
  ReqLawful.bind (reqLawful_pull _ h₁) fun _ ↦ reqLawful_push _ h₂

theorem reqLawful_memReadIf (f a c : Expression K) (v : Vector (Expression K) 2)
    (h₁ : MemPull.toRaw ∈ rs) (h₂ : MemPush.toRaw ∈ rs) : ReqLawful gs rs (memReadIf f a c v) :=
  ReqLawful.bind (reqLawful_pullIf _ _ h₁) fun _ ↦ reqLawful_push _ h₂

theorem reqLawful_bytecodeRead (pc c o : Expression K) (op : Vector (Expression K) 12)
    (h₁ : BytecodePull.toRaw ∈ gs) (h₂ : BytecodePush.toRaw ∈ rs) :
    ReqLawful gs rs (bytecodeRead pc c o op) :=
  ReqLawful.bind (reqLawful_pull _ h₁) fun _ ↦ reqLawful_push _ h₂

/-- The `requirementsChannelsLawful` field of a table's circuit, its goal at `input` and `offset`:
the `do` block taken apart bind by bind, each lemma tried at reducible transparency so that a
mismatch fails at once, then each channel found in its list. -/
macro "req_lawful" offset:term : tactic => `(tactic| (
  refine (show ReqLawful _ _ _ from ?_) $offset
  repeat' first
    | with_reducible refine ReqLawful.bind ?_ fun _ ↦ ?_
    | with_reducible exact reqLawful_assertZero _
    | with_reducible refine reqLawful_memRead _ _ _ ?_ ?_
    | with_reducible refine reqLawful_memReadIf _ _ _ _ ?_ ?_
    | with_reducible refine reqLawful_bytecodeRead _ _ _ _ ?_ ?_
    | with_reducible refine reqLawful_pull _ ?_
    | with_reducible refine reqLawful_push _ ?_
    | with_reducible exact ReqLawful.pure _
  all_goals first
    | exact List.mem_cons_self
    | exact List.mem_cons_of_mem _ List.mem_cons_self
    | exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
    | exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        List.mem_cons_self))))

end

end LeanVM.Arithmetization
