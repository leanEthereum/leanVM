module

public import X86.Cfg.CopyHost

/-!
# Copies by a list of label swaps

`LabelPerm.swaps ps` is the bijection of labels swapping each pair of `ps` in turn (any list: a composition of
transpositions is a bijection), which the kernel evaluates on literals. For a copy `G` of a proved function `F`, `ps`
pairs each label of `G` with `F`'s at the same place (`scripts/families.py --pairs` prints them); when no label is in
two pairs, `G.map (Directive.relabel (swaps ps).f) = F` is one `decide +kernel`, with no walk re-run:

```
theorem g [XHostV] (h : Host.prog = X86.Code.prog) : Spec (Host.addrOf G.offset) Pre Post :=
  Spec.of_relabel π (letI := XHostV.relabel π (by decide +kernel)
    F.spec (Placed.relabel π (G.placed h) (by decide +kernel)) ...)
```

with `π := LabelPerm.swaps [...]` (keeping `dispatch`'s label `exemptL`, for the view host), each callee `C` placed
by `Placed.relabel π (C.placed h) (by decide +kernel)` (`C` itself when `π` fixes its labels, `C`'s copy otherwise), a
callee's contract at a label by `Spec.to_label`, at an address by `Spec.to_relabel`. A contract that is not a `Spec`
(an `Eventually` over `stepX`) transfers by `eventually_relabel_iff`.
-/

@[expose] public section

open X86

/-- The transposition of `a` and `b`. -/
def swapLabel (a b x : Label) : Label := if x = a then b else if x = b then a else x

theorem swapLabel_swapLabel (a b x : Label) : swapLabel a b (swapLabel a b x) = x := by
  unfold swapLabel
  by_cases ha : x = a
  · subst ha
    by_cases hb : b = x <;> simp [hb]
  · by_cases hb : x = b
    · subst hb; simp
    · simp [ha, hb]

/-- The pairs swapped in turn, the last first. -/
def swapsF : List (Label × Label) → Label → Label
  | [] => id
  | (a, b) :: ps => fun x => swapLabel a b (swapsF ps x)

/-- The inverse: the first first. -/
def swapsG : List (Label × Label) → Label → Label
  | [] => id
  | (a, b) :: ps => fun x => swapsG ps (swapLabel a b x)

theorem swapsG_swapsF : ∀ (ps : List (Label × Label)) (x : Label), swapsG ps (swapsF ps x) = x
  | [], _ => rfl
  | (a, b) :: ps, x => by simp only [swapsF, swapsG, swapLabel_swapLabel, swapsG_swapsF ps x]

theorem swapsF_swapsG : ∀ (ps : List (Label × Label)) (x : Label), swapsF ps (swapsG ps x) = x
  | [], _ => rfl
  | (a, b) :: ps, x => by simp only [swapsF, swapsG, swapsF_swapsG ps, swapLabel_swapLabel]

/-- The bijection swapping the pairs of `ps` in turn. -/
def LabelPerm.swaps (ps : List (Label × Label)) : LabelPerm :=
  ⟨swapsF ps, swapsG ps, swapsG_swapsF ps, swapsF_swapsG ps⟩

section
variable [XHost0] (π : LabelPerm)

/-- A contract at a label `π` fixes holds there in the renamed host. -/
theorem Spec.to_label {l : Label} (hl : π.g l = l) {P : MachineData → Prop}
    {Q : MachineData → MachineData → Prop} (h : Spec (Labels.label l) P Q) :
    letI := XHost0.relabel π; Spec (Labels.label l) P Q :=
  Spec.to_relabel_label π (by rw [hl]; exact h)

/-- The renamed host's runs are the host's. -/
theorem eventually_relabel_iff {post : MachineState → Prop} {s : MachineState} :
    (letI := XHost0.relabel π; Eventually stepX post s) ↔ Eventually stepX post s := by
  rw [stepX_relabel]

end

end
