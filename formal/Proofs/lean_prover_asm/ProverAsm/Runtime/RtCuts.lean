module

public import ProverAsm.Runtime.LocalJob

/-!
# The cuts at the C library's calls, for a `LocalJob`

`CutOk`: the clauses of `SegPost` on the ghost state for a segment that ends at a call into the allocator.
`CutOk.segPost`: with them, a segment that is not the claim's last meets `SegPost`.
`free_in`: a segment that ends at `free`, as `FreeIn` asks.
`malloc_cut`, `free_cut`, `realloc_cut`: each call gives `CutOk`, for a call that succeeds on a block that the worker holds.
The lemmas take only that the call unmaps no byte but the runtime's own (`KeptOff`), so they also hold of a runtime that does.
-/

namespace ProverAsm.Runtime.RtCuts

open NativeRustcX64

@[expose] public section

/-- **What a segment of worker `w` did to the ghost state**, from `γ` on `d` to `γ'` on `d'`: it wrote `X`, and `fr` are
the bytes it freed. -/
structure CutOk [Kraken.Labels] (rt : Runtime) (T w : Nat) (γ γ' : Ghost) (d d' : DataMem)
    (X fr : BitVec 64 → Prop) : Prop where
  ghost : GhostOk rt T γ' d'
  step : GhostStep w γ γ' d d'
  freed : ∀ q, fr q → γ'.gone q
  gone : ∀ q, γ'.gone q → γ.gone q ∨ InWords (γ.tok w) q
  live : ∀ b ∈ γ'.rt.live, b ∉ γ.rt.live ∨ b ∈ γ.tok w → b ∈ γ'.tok w
  same : SameOutside d d' (fun q ↦ X q ∨ γ.rt.own q ∨ (d.get? q).isNone)

/-- The ghost state after worker `w` gave back the block `o` and was handed the blocks `nb`, the runtime at `σ'`. -/
def swapOut (γ : Ghost) (w : Nat) (o : BitVec 64 × Nat) (nb : List (BitVec 64 × Nat)) (σ' : RtState) : Ghost :=
  ⟨σ', fun v ↦ if v = w then nb ++ (γ.tok v).filter (fun b ↦ decide (b ≠ o)) else γ.tok v,
    fun q ↦ (γ.gone q ∨ InRange o.1 o.2 q) ∧ ¬ InWords nb q⟩

/-- The ghost state after worker `w` was handed the block `b`, the runtime at `σ'`. -/
def handOut (γ : Ghost) (w : Nat) (b : BitVec 64 × Nat) (σ' : RtState) : Ghost :=
  ⟨σ', fun v ↦ if v = w then b :: γ.tok v else γ.tok v, fun q ↦ γ.gone q ∧ ¬ InRange b.1 b.2 q⟩

/-- **A segment that is not the last, from its ghost clauses.** -/
theorem CutOk.segPost [Kraken.Labels] {D : Disp} {U A : Prop} {W : Claim → BitVec 64 → Prop}
    {Q : Claim → List (BitVec 64 × Nat) → DataMem → Prop} {n : Claim → Nat}
    {B : Claim → MachineData → Nat → List (BitVec 64 × Nat) → MachineState → Prop} {c : Claim} {m0 : MachineData}
    {i : Nat} {γ γ' : Ghost} {st st' : MachineState} {X fr : BitVec 64 → Prop}
    (h : CutOk D.rt D.T c.worker γ γ' st.data.dmem st'.data.dmem X fr)
    (hX : ∀ q, X q → jWr D U W c m0 γ q ∧ ¬ D.Id q) (hB : B c m0 (i + 1) (γ'.tok c.worker) st')
    (hU : ¬ U → ∀ b ∈ lineTok (D.lines c.worker), b ∈ γ'.tok c.worker) (hA : A → Kept st.data.dmem st'.data.dmem)
    (hh : ∀ p, InHole p → (st.data.dmem.get? p).isNone → (st'.data.dmem.get? p).isNone) (hi : i + 1 ≠ n c) :
    SegPost D U A W Q n B c m0 i γ st fr st' :=
  ⟨γ', [], hB, h.ghost, h.step, h.freed, hU, hA, h.gone, fun b hb hb' ↦ .inr (h.live b hb hb'),
    fun _ hb ↦ absurd hb List.not_mem_nil, hh, fun q hq ↦ h.same q fun h1 ↦ hq (h1.imp_left (hX q)),
    by rw [ite_eq_right hi]⟩

/-- An unmapped byte was unmapped before memory that keeps the mapped bytes. -/
theorem none_back {d d' : DataMem} (hk : Kept d d') {q : BitVec 64} (hq : (d'.get? q).isNone) : (d.get? q).isNone := by
  cases hd : d.get? q with
  | none => rfl
  | some x =>
    have := hk q (by rw [hd]; rfl)
    rw [Option.isNone_iff_eq_none.mp hq] at this
    cases this

/-- What `Handed` says of a byte of the block. -/
theorem handed_src {S : Nat} {σ σ' : RtState} {G : BitVec 64 → Prop} {m m' : MachineData} {p q : BitVec 64} {n : Nat}
    (hH : Handed S σ σ' G m m' p n) (hq : InRange p n q) : σ.own q ∨ (m.dmem.get? q).isNone ∨ G q := by
  have h1 := (hH.2.2 (q - p).toNat hq).1
  rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at h1

section
variable [Kraken.Labels] {rt : Runtime} {T S w : Nat} {γ : Ghost} {σ' : RtState} {d : DataMem} {m m' : MachineData}
  {X : BitVec 64 → Prop}

/-- **Worker `w` gives back the block `o` that it holds and is handed the blocks `nb`**, perhaps over `o`'s bytes. The
runtime may unmap its own bytes and `o`'s. -/
theorem swap_core {o : BitVec 64 × Nat} {nb : List (BitVec 64 × Nat)} (hw : w < T) (hg : GhostOk rt T γ d)
    (hk : Kept d m.dmem) (hs : SameOutside d m.dmem X) (hX : ∀ q, scratch m S q ∨ InRange o.1 o.2 q → X q)
    (ho : o ∈ γ.tok w) (hk' : KeptOff (fun q ↦ γ.rt.own q ∨ InRange o.1 o.2 q) m.dmem m'.dmem)
    (hrt : RtAt rt σ' m'.dmem)
    (hso : SameOutside m.dmem m'.dmem
      (fun q ↦ γ.rt.own q ∨ scratch m S q ∨ InRange o.1 o.2 q ∨ (m.dmem.get? q).isNone))
    (hown : ∀ q, σ'.own q → γ.rt.own q ∨ (m.dmem.get? q).isNone ∨ InRange o.1 o.2 q) (htls : SameThreads γ.rt σ')
    (hlive : σ'.live = nb ++ γ.rt.live.erase o)
    (hnb : ∀ b ∈ nb, ∀ q, InRange b.1 b.2 q → γ.rt.own q ∨ (m.dmem.get? q).isNone ∨ InRange o.1 o.2 q) :
    CutOk rt T w γ (swapOut γ w o nb σ') d m'.dmem X (fun q ↦ InRange o.1 o.2 q ∧ ¬ InWords nb q) := by
  obtain ⟨⟨-, g1, -⟩, g2, g3, g4⟩ := hg
  have hol : o ∈ γ.rt.live := g2 w hw o ho
  have hpos : ∀ b ∈ γ.rt.live, 0 < b.2 := fun b hb ↦ (g1.2.2 b hb).2.2.2.2.1
  have hp : γ.rt.live.Pairwise (fun b b' ↦ Apart b.1 b.2 b'.1 b'.2) := g1.2.1
  have hap : ∀ b ∈ γ.rt.live.erase o, Apart o.1 o.2 b.1 b.2 :=
    (List.pairwise_cons.mp (hp.perm (List.perm_cons_erase hol) fun h ↦ Or.symm h)).1
  have self : ∀ b ∈ γ.rt.live, ¬ Apart b.1 b.2 b.1 b.2 := fun b hb h ↦ by
    have := hpos b hb
    unfold Apart at h
    omega
  have hEl : ∀ b ∈ γ.rt.live.erase o, b ∈ γ.rt.live ∧ b ≠ o := fun b hb ↦
    ⟨List.mem_of_mem_erase hb, fun e ↦ self o hol (hap o (e ▸ hb))⟩
  have hEn : ∀ b ∈ γ.rt.live, b ≠ o → b ∈ γ.rt.live.erase o := fun b hb hne ↦ (List.mem_erase_of_ne hne).mpr hb
  have hmem : ∀ b, b ∈ σ'.live ↔ b ∈ nb ∨ b ∈ γ.rt.live.erase o := fun b ↦ by rw [hlive, List.mem_append]
  have hp' : σ'.live.Pairwise (fun b b' ↦ Apart b.1 b.2 b'.1 b'.2) := hrt.2.1.2.1
  rw [hlive] at hp'
  -- a block handed out that was live is `o` itself
  have hnew : ∀ b ∈ nb, b ∈ γ.rt.live → b = o := fun b hb hb' ↦ Classical.byContradiction fun hne ↦
    self b hb' ((List.pairwise_append.mp hp').2.2 b hb b (hEn b hb' hne))
  have tw : ∀ b, b ∈ (swapOut γ w o nb σ').tok w ↔ b ∈ nb ∨ (b ∈ γ.tok w ∧ b ≠ o) := fun b ↦ by
    have e : (swapOut γ w o nb σ').tok w = nb ++ (γ.tok w).filter (fun b ↦ decide (b ≠ o)) := ite_eq_left rfl
    rw [e, List.mem_append, List.mem_filter, decide_eq_true_iff]
  have tv : ∀ v, v ≠ w → (swapOut γ w o nb σ').tok v = γ.tok v := fun v hv ↦ ite_eq_right hv
  have words : ∀ q, InRange o.1 o.2 q → InWords (γ.tok w) q := fun q hq ↦ ⟨o, ho, hq⟩
  have src : ∀ q, γ.rt.own q ∨ (m.dmem.get? q).isNone ∨ InRange o.1 o.2 q →
      γ.rt.own q ∨ (d.get? q).isNone ∨ InWords (γ.tok w) q := fun q hq ↦
    hq.imp_right (Or.imp (none_back hk) (words q))
  -- another worker's block is not in `w`'s hands
  have other : ∀ v < T, v ≠ w → ∀ b ∈ γ.tok v, b ≠ o ∧ b ∉ (swapOut γ w o nb σ').tok w := fun v hv hne b hb ↦ by
    have h1 : b ∉ γ.tok w := g3 v hv w hw hne b hb
    have h2 : b ≠ o := fun e ↦ h1 (e ▸ ho)
    refine ⟨h2, fun h ↦ ?_⟩
    rcases (tw b).mp h with h | h
    · exact h2 (hnew b h (g2 v hv b hb))
    · exact h1 h.1
  refine ⟨⟨hrt, fun v hv b hb ↦ ?_, fun v hv v' hv' hne b hb hb' ↦ ?_, ?_⟩,
    ⟨fun q hq hq' ↦ hk' q (fun h ↦ hq (h.imp_right (words q))) (hk q hq'), tv, fun b hb ↦ ?_,
      fun q hq ↦ src q (hown q hq), fun b hb hn q hq ↦ ?_, fun b hb ↦ ?_, fun q hq ↦ ?_, htls⟩,
    fun q hq ↦ ⟨.inr hq.1, hq.2⟩, fun q hq ↦ hq.1.imp_right (words q), fun b hb hb' ↦ ?_, fun q hq ↦ ?_⟩
  · -- the blocks in hand are live
    by_cases e : v = w
    · subst e
      rcases (tw b).mp hb with h | h
      · exact (hmem b).mpr (.inl h)
      · exact (hmem b).mpr (.inr (hEn b (g2 v hv b h.1) h.2))
    · rw [tv v e] at hb
      exact (hmem b).mpr (.inr (hEn b (g2 v hv b hb) (other v hv e b hb).1))
  · -- no two workers hold one block
    by_cases e : v = w
    · subst e
      rw [tv v' (Ne.symm hne)] at hb'
      exact (other v' hv' (Ne.symm hne) b hb').2 hb
    · rw [tv v e] at hb
      by_cases e' : v' = w
      · subst e'
        exact (other v hv e b hb).2 hb'
      · rw [tv v' e'] at hb'
        exact g3 v hv v' hv' hne b hb hb'
  · -- a freed byte is in no live block
    rintro q hq ⟨b, hb, hin⟩
    rcases (hmem b).mp hb with h | h
    · exact hq.2 ⟨b, h, hin⟩
    · rcases hq.1 with h1 | h1
      · exact g4 q h1 ⟨b, (hEl b h).1, hin⟩
      · exact apart_off (hap b h) (g1.2.2 o hol).2.1 (g1.2.2 b (hEl b h).1).2.1 h1 hin
  · by_cases e : b = o
    · exact .inr (e ▸ ho)
    · exact .inl ((hmem b).mpr (.inr (hEn b hb e)))
  · rcases (hmem b).mp hb with h | h
    · exact src q (hnb b h q hq)
    · exact absurd (hEl b h).1 hn
  · rcases (tw b).mp hb with h | h
    · by_cases hl : b ∈ γ.rt.live
      · exact .inl (hnew b h hl ▸ ho)
      · exact .inr hl
    · exact .inl h.1
  · by_cases hin : InWords nb q
    · obtain ⟨b, hb, hin⟩ := hin
      refine .inr ⟨b, (hmem b).mpr (.inl hb), fun hl ↦ ?_, hin⟩
      exact g4 q hq ⟨b, hl, hin⟩
    · exact .inl ⟨.inl hq, hin⟩
  · rcases (hmem b).mp hb with h | h
    · exact (tw b).mpr (.inl h)
    · exact (tw b).mpr (.inr ⟨hb'.resolve_left fun h' ↦ h' (hEl b h).1, (hEl b h).2⟩)
  · rw [hso q ?_, hs q fun h1 ↦ hq (.inl h1)]
    rintro (h1 | h1 | h1 | h1)
    · exact hq (.inr (.inl h1))
    · exact hq (.inl (hX q (.inl h1)))
    · exact hq (.inl (hX q (.inr h1)))
    · exact hq (.inr (.inr (none_back hk h1)))

/-- **Worker `w` is handed the block `(p, n)`**; the runtime may unmap its own bytes. -/
theorem malloc_core {p : BitVec 64} {n : Nat} (hg : GhostOk rt T γ d) (hk : Kept d m.dmem)
    (hs : SameOutside d m.dmem X) (hX : ∀ q, scratch m S q → X q) (hk' : KeptOff γ.rt.own m.dmem m'.dmem)
    (hrt : RtAt rt σ' m'.dmem)
    (hso : SameOutside m.dmem m'.dmem (fun q ↦ γ.rt.own q ∨ scratch m S q ∨ False ∨ (m.dmem.get? q).isNone))
    (hown : ∀ q, σ'.own q → γ.rt.own q ∨ (m.dmem.get? q).isNone ∨ False) (htls : SameThreads γ.rt σ')
    (hlive : σ'.live = (p, n) :: γ.rt.live)
    (hnb : ∀ q, InRange p n q → γ.rt.own q ∨ (m.dmem.get? q).isNone ∨ False) :
    CutOk rt T w γ (handOut γ w (p, n) σ') d m'.dmem X (fun _ ↦ False) := by
  obtain ⟨-, g2, g3, g4⟩ := hg
  have hmem : ∀ b, b ∈ σ'.live ↔ b = (p, n) ∨ b ∈ γ.rt.live := fun b ↦ by rw [hlive, List.mem_cons]
  have hpos : 0 < n := (hrt.2.1.2.2 (p, n) ((hmem _).mpr (.inl rfl))).2.2.2.2.1
  have hp : σ'.live.Pairwise (fun b b' ↦ Apart b.1 b.2 b'.1 b'.2) := hrt.2.1.2.1
  rw [hlive] at hp
  have hnew : (p, n) ∉ γ.rt.live := fun h' ↦ by
    have := (List.pairwise_cons.mp hp).1 (p, n) h'
    unfold Apart at this
    dsimp only at this
    omega
  have tw : ∀ b, b ∈ (handOut γ w (p, n) σ').tok w ↔ b = (p, n) ∨ b ∈ γ.tok w := fun b ↦ by
    have e : (handOut γ w (p, n) σ').tok w = (p, n) :: γ.tok w := ite_eq_left rfl
    rw [e, List.mem_cons]
  have tv : ∀ v, v ≠ w → (handOut γ w (p, n) σ').tok v = γ.tok v := fun v hv ↦ ite_eq_right hv
  have src : ∀ q, γ.rt.own q ∨ (m.dmem.get? q).isNone ∨ False →
      γ.rt.own q ∨ (d.get? q).isNone ∨ InWords (γ.tok w) q := fun q hq ↦
    hq.imp_right (Or.imp (none_back hk) False.elim)
  refine ⟨⟨hrt, fun v hv b hb ↦ ?_, fun v hv v' hv' hne b hb hb' ↦ ?_, ?_⟩,
    ⟨fun q hq hq' ↦ hk' q (fun h ↦ hq (.inl h)) (hk q hq'), tv, fun b hb ↦ .inl ((hmem b).mpr (.inr hb)),
      fun q hq ↦ src q (hown q hq), fun b hb hn q hq ↦ ?_, fun b hb ↦ ?_, fun q hq ↦ ?_, htls⟩,
    fun _ hq ↦ hq.elim, fun q hq ↦ .inl hq.1, fun b hb hb' ↦ ?_, fun q hq ↦ ?_⟩
  · by_cases e : v = w
    · subst e
      exact (hmem b).mpr (((tw b).mp hb).imp_right (g2 v hv b))
    · exact (hmem b).mpr (.inr (g2 v hv b (tv v e ▸ hb)))
  · by_cases e : v = w
    · subst e
      rw [tv v' (Ne.symm hne)] at hb'
      rcases (tw b).mp hb with h | h
      · exact hnew (h ▸ g2 v' hv' b hb')
      · exact g3 v hv v' hv' hne b h hb'
    · rw [tv v e] at hb
      by_cases e' : v' = w
      · subst e'
        rcases (tw b).mp hb' with h | h
        · exact hnew (h ▸ g2 v hv b hb)
        · exact g3 v hv v' hv' hne b hb h
      · rw [tv v' e'] at hb'
        exact g3 v hv v' hv' hne b hb hb'
  · rintro q hq ⟨b, hb, hin⟩
    rcases (hmem b).mp hb with h | h
    · subst h
      exact hq.2 hin
    · exact g4 q hq.1 ⟨b, h, hin⟩
  · rcases (hmem b).mp hb with h | h
    · subst h
      exact src q (hnb q hq)
    · exact absurd h hn
  · rcases (tw b).mp hb with h | h
    · subst h
      exact .inr hnew
    · exact .inl h
  · by_cases hin : InRange p n q
    · exact .inr ⟨(p, n), (hmem _).mpr (.inl rfl), hnew, hin⟩
    · exact .inl ⟨hq, hin⟩
  · rcases (hmem b).mp hb with h | h
    · exact (tw b).mpr (.inl h)
    · exact (tw b).mpr (.inr (hb'.resolve_left fun h' ↦ h' h))
  · rw [hso q ?_, hs q fun h1 ↦ hq (.inl h1)]
    rintro (h1 | h1 | h1 | h1)
    · exact hq (.inr (.inl h1))
    · exact hq (.inl (hX q h1))
    · exact h1
    · exact hq (.inr (.inr (none_back hk h1)))

/-- **A call that keeps the live blocks** (`__tls_get_addr`, `__cxa_thread_atexit_impl`, an allocation that failed), the
runtime at `σ'` after it: the claim holds what it held. -/
theorem quiet_core (hg : GhostOk rt T γ d) (hk : Kept d m.dmem) (hs : SameOutside d m.dmem X)
    (hX : ∀ q, scratch m S q → X q) (hk' : KeptOff γ.rt.own m.dmem m'.dmem) (hrt : RtAt rt σ' m'.dmem)
    (hso : SameOutside m.dmem m'.dmem (fun q ↦ γ.rt.own q ∨ scratch m S q ∨ False ∨ (m.dmem.get? q).isNone))
    (hown : ∀ q, σ'.own q → γ.rt.own q ∨ (m.dmem.get? q).isNone ∨ False) (htls : SameThreads γ.rt σ')
    (hlive : σ'.live = γ.rt.live) :
    CutOk rt T w γ ⟨σ', γ.tok, γ.gone⟩ d m'.dmem X (fun _ ↦ False) := by
  obtain ⟨-, g2, g3, g4⟩ := hg
  refine ⟨⟨hrt, fun v hv b hb ↦ hlive ▸ g2 v hv b hb, g3, fun q hq ↦ hlive ▸ g4 q hq⟩,
    ⟨fun q hq hq' ↦ hk' q (fun h ↦ hq (.inl h)) (hk q hq'), fun _ _ ↦ rfl, fun b hb ↦ .inl (hlive ▸ hb),
      fun q hq ↦ (hown q hq).imp_right (Or.imp (none_back hk) False.elim), fun b hb hn ↦ absurd (hlive ▸ hb) hn,
      fun _ hb ↦ .inl hb, fun _ hq ↦ .inl hq, htls⟩,
    fun _ hq ↦ hq.elim, fun _ hq ↦ .inl hq, fun b hb hb' ↦ hb'.resolve_left fun h ↦ h (hlive ▸ hb), fun q hq ↦ ?_⟩
  rw [hso q ?_, hs q fun h1 ↦ hq (.inl h1)]
  rintro (h1 | h1 | h1 | h1)
  · exact hq (.inr (.inl h1))
  · exact hq (.inl (hX q h1))
  · exact h1
  · exact hq (.inr (.inr (none_back hk h1)))

/-! ## The three calls -/

/-- **`malloc`** that gave the block `(p, n)`. -/
theorem malloc_cut {p : BitVec 64} {n : Nat} {al : BitVec 64 → Prop} (hg : GhostOk rt T γ d) (hk : Kept d m.dmem)
    (hs : SameOutside d m.dmem X) (hX : ∀ q, scratch m S q → X q) (h : Allocated rt S γ.rt σ' m m' p n al)
    (hp : p ≠ 0) :
    CutOk rt T w γ (handOut γ w (p, n) σ') d m'.dmem X (fun _ ↦ False) := by
  obtain ⟨⟨⟨-, hk'⟩, hinv, hla, hso, hown, hgot, htls⟩, hcase, -⟩ := h
  obtain ⟨-, hH, -, hlive⟩ := hcase.resolve_left fun h' ↦ hp h'.1
  exact malloc_core hg hk hs hX (fun q ho ↦ hk' q fun h ↦ h.elim ho False.elim) ⟨hinv, hla, hgot⟩ hso hown htls hlive
    fun q hq ↦ handed_src hH hq

/-- **`free`** of a block that the worker holds: `fr` is `FreeIn`'s. -/
theorem free_cut {n : Nat} (hw : w < T) (hg : GhostOk rt T γ d) (hk : Kept d m.dmem) (hs : SameOutside d m.dmem X)
    (hX : ∀ q, scratch m S q ∨ InRange (reg m .rdi) n q → X q) (ho : (reg m .rdi, n) ∈ γ.tok w)
    (h : FreePost rt S γ.rt n m m') (hp : reg m .rdi ≠ 0) :
    ∃ σ', CutOk rt T w γ (swapOut γ w (reg m .rdi, n) [] σ') d m'.dmem X
      (fun q ↦ reg m .rdi ≠ 0 ∧ InRange (reg m .rdi) n q) := by
  obtain ⟨σ', hcase, -⟩ := h
  obtain ⟨-, ⟨⟨-, hk'⟩, hinv, hla, hso, hown, hgot, htls⟩, hlive⟩ := hcase.resolve_left fun h' ↦ hp h'.1
  have h := swap_core (o := (reg m .rdi, n)) (nb := []) hw hg hk hs hX ho hk' ⟨hinv, hla, hgot⟩ hso hown htls hlive
    fun _ hb ↦ absurd hb List.not_mem_nil
  exact ⟨σ', { ghost := h.ghost, step := h.step, gone := h.gone, live := h.live, same := h.same,
                freed := fun q hq ↦ h.freed q ⟨hq.2, fun ⟨_, hb, _⟩ ↦ absurd hb List.not_mem_nil⟩ }⟩

/-- **A segment that ends at `free`**: `FreeIn`, for a block that the worker holds, off the callee's stack (`hoff`). -/
theorem free_in {st : MachineState} {n : Nat} {Rd Wr : BitVec 64 → Prop}
    {post : (BitVec 64 → Prop) → MachineState → Prop} (hS : rt.budget ≤ S) (hpc : st.pc = Kraken.label! "free")
    (hw : w < T) (hg : GhostOk rt T γ d) (hk : Kept d st.data.dmem) (hs : SameOutside d st.data.dmem X)
    (hX : ∀ q, scratch st.data S q ∨ InRange (reg st.data .rdi) n q → X q) (ho : (reg st.data .rdi, n) ∈ γ.tok w)
    (hp : reg st.data .rdi ≠ 0) (hpre : RtPre rt S γ.rt st.data) (hdf : st.data.df = false)
    (hm : Mapped st.data.dmem (reg st.data .rdi) n) (hnw : NoWrap (reg st.data .rdi) n)
    (hoff : ∀ i < n, ¬ scratchRet st.data S (reg st.data .rdi + BitVec.ofNat 64 i))
    (hRW : ∀ q, scratchRet st.data S q ∨ InRange (reg st.data .rdi) n q → Rd q ∧ Wr q)
    (hpost : ∀ σ' st', RetOf (fun m m' ↦ FreePost rt S γ.rt n m m' ∧ m'.df = false) st.data st' →
      CutOk rt T w γ (swapOut γ w (reg st.data .rdi, n) [] σ') d st'.data.dmem X
        (fun q ↦ reg st.data .rdi ≠ 0 ∧ InRange (reg st.data .rdi) n q) →
      post (fun q ↦ reg st.data .rdi ≠ 0 ∧ InRange (reg st.data .rdi) n q) st') :
    FreeIn (rt.at γ.rt) Rd Wr st post := by
  refine ⟨S, γ.rt, n, ⟨hS, rfl⟩, hpc, ⟨hpre, .inr ⟨hg.2.1 w hw _ ho, hm, hnw, hoff⟩⟩, hdf,
    fun q hq ↦ hRW q (hq.imp_right And.right), fun st' hr ↦ ?_⟩
  obtain ⟨σ', hc⟩ := free_cut hw hg hk hs hX ho hr.2.2.1 hp
  exact hpost σ' st' hr hc

/-- **`realloc`** that gave the block `(p', n)` for `(p, n0)`, which the worker holds: `fr` is `ReallocIn`'s. -/
theorem realloc_cut {p p' : BitVec 64} {n0 n : Nat} (hw : w < T) (hg : GhostOk rt T γ d) (hk : Kept d m.dmem)
    (hs : SameOutside d m.dmem X) (hX : ∀ q, scratch m S q ∨ InRange p n0 q → X q) (ho : (p, n0) ∈ γ.tok w)
    (h : RtPostRel rt S γ.rt σ' (InRange p n0) (InRange p n0) m m') (hH : Handed S γ.rt σ' (InRange p n0) m m' p' n)
    (hlive : σ'.live = (p', n) :: γ.rt.live.erase (p, n0)) :
    CutOk rt T w γ (swapOut γ w (p, n0) [(p', n)] σ') d m'.dmem X
      (fun q ↦ p' ≠ 0 ∧ InRange p n0 q ∧ ¬ InRange p' n q) := by
  obtain ⟨⟨-, hk'⟩, hinv, hla, hso, hown, hgot, htls⟩ := h
  have h := swap_core (o := (p, n0)) (nb := [(p', n)]) hw hg hk hs hX ho hk' ⟨hinv, hla, hgot⟩ hso hown htls hlive
    fun b hb q hq ↦ by
      rw [List.mem_singleton.mp hb] at hq
      exact handed_src hH hq
  exact { ghost := h.ghost, step := h.step, gone := h.gone, live := h.live, same := h.same,
            freed := fun q hq ↦ h.freed q ⟨hq.2.1, fun ⟨b, hb, hin⟩ ↦
              hq.2.2 (by rw [List.mem_singleton.mp hb] at hin; exact hin)⟩ }

end

end

end ProverAsm.Runtime.RtCuts
