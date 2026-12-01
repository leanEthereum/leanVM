module

public import X86.Auto.HintsVFresh
public import X86.Auto.VecMovV

/-!
# One ownership and movement model for moving state

A caller's memory as separated cells (`Sep`): its owned cells, the **groups**' cells and the read-only cells. A
group (`Grp`) is what an owned header points to: fixed cells `hdr` (the header, when it is a cell of its own) and
moving cells `cells d` (a function of the memory: a `Vec`'s block, the hints' entries, names and streams, a `Mem`'s
pages), decoding to `dec d`. `GV d own ro Gs`: the owned cells, the groups' headers and their cells at `d`
separated from each other and from the read-only cells, every group decoding.

**One movement relation** `Mov d d' C C' F` (the groups' cells `C` at `d`, `C'` at `d'`, written cells `F`): every
byte outside `C`, `F`, the registry and bytes not data memory unchanged; every byte of `C'` a byte of `C` or not data
memory; data memory and registry entries outside `C` kept. It is proved once: `refl`, `trans` (no side condition),
`mono`/`wi` (wider written cells), `weaken` (more cells before, fewer after: a callee moving a sub-list of the groups,
the other groups kept), `join` (a block owned since the start, or fresh, joins the groups: a push), `ofEff` (a write
inside owned cells), `fresh` (`malloc`'s block), `toEff`. `HintsMov`, `VecMov` and `Eff` are instances
(`HintsMov.mov`, `Mov.hints`, `VecMov.mov`, `Mov.vec`, `Mov.ofEff`, `Mov.toEff`).

`Sep.mov` is the call rule over the views: across a `Mov` whose written cells are matched into the owned cells (the
headers among them), the views come back over the new cells, every other owned cell and every read-only cell
unchanged (`HintsV.push`, `Sep.vecMov`, `MemV.call` are its instances).
-/

namespace X86.Auto.V

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.PushKit
open X86.Pilot.ADCallees (Strm HintsAt hBlksOf InAny)

@[expose] public section

/-- A byte of one of the cells `L`. -/
def InC (L : List Rng) (a : BitVec 64) : Prop := ∃ c ∈ L, In c a

section
variable {L L' : List Rng} {a : BitVec 64}

theorem inC_append : InC (L ++ L') a ↔ InC L a ∨ InC L' a := by
  unfold InC
  simp only [List.mem_append]
  constructor
  · rintro ⟨c, hc | hc, h⟩
    · exact .inl ⟨c, hc, h⟩
    · exact .inr ⟨c, hc, h⟩
  · rintro (⟨c, hc, h⟩ | ⟨c, hc, h⟩)
    · exact ⟨c, .inl hc, h⟩
    · exact ⟨c, .inr hc, h⟩

theorem not_inC_nil : ¬ InC [] a := fun ⟨_, h, _⟩ => nomatch h

theorem inC_of_mem {c : Rng} (hc : c ∈ L) (h : In c a) : InC L a := ⟨c, hc, h⟩

end

section
variable [AllocModel] {d d' d'' : DataMem} {C C' C'' D D' F G : List Rng}

/-- **How the groups' cells moved** from `d` to `d'`: see the file header. -/
structure Mov (d d' : DataMem) (C C' F : List Rng) : Prop where
  same : SameOutside d d' fun a => InC C a ∨ InC F a ∨ InRange base size a ∨ d.get? a = none
  new : ∀ a, InC C' a → InC C a ∨ d.get? a = none
  kept : ∀ a, ¬ InC C a → (d.get? a).isSome → (d'.get? a).isSome
  live : ∀ a, (d.get? a).isSome → ¬ InC C a → live d' a = live d a

theorem Mov.refl (d : DataMem) (C F : List Rng) : Mov d d C C F :=
  ⟨fun _ _ => rfl, fun _ h => .inl h, fun _ _ h => h, fun _ _ _ => rfl⟩

/-- A data byte outside the old cells is outside the new ones. -/
theorem Mov.out (h : Mov d d' C C' F) {a : BitVec 64} (hs : (d.get? a).isSome) (hc : ¬ InC C a) : ¬ InC C' a :=
  fun h' => by
    rcases h.new a h' with h' | h'
    · exact hc h'
    · rw [h'] at hs
      cases hs

theorem Mov.trans (h1 : Mov d d' C C' F) (h2 : Mov d' d'' C' C'' G) : Mov d d'' C C'' (F ++ G) := by
  refine ⟨fun a ha => ?_, fun a ha => ?_, fun a hc hs => h2.kept a (h1.out hs hc) (h1.kept a hc hs),
    fun a hs hc => by rw [h2.live a (h1.kept a hc hs) (h1.out hs hc), h1.live a hs hc]⟩
  · have e1 := h1.same a fun h => ha (by
      rcases h with h | h | h | h
      · exact .inl h
      · exact .inr (.inl (inC_append.mpr (.inl h)))
      · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr h)))
    refine (h2.same a fun h => ha ?_).trans e1
    rcases h with h | h | h | h
    · rcases h1.new a h with h | h
      · exact .inl h
      · exact .inr (.inr (.inr h))
    · exact .inr (.inl (inC_append.mpr (.inr h)))
    · exact .inr (.inr (.inl h))
    · rw [e1] at h
      exact .inr (.inr (.inr h))
  · rcases h2.new a ha with h | h
    · exact h1.new a h
    · by_cases hc : InC C a
      · exact .inl hc
      · right
        cases hd : d.get? a with
        | none => rfl
        | some _ =>
          have := h1.kept a hc (by rw [hd]; rfl)
          rw [h] at this
          cases this

/-- Wider written cells. -/
theorem Mov.mono (h : Mov d d' C C' F) (hF : ∀ a, InC F a → InC G a) : Mov d d' C C' G :=
  ⟨h.same.mono fun a h' => h'.imp_right (Or.imp_left (hF a)), h.new, h.kept, h.live⟩

/-- Written cells each within one of `G`. -/
theorem Mov.wi (h : Mov d d' C C' F) {I : List Nat} (hw : All2 (WIn G) I F) (hnw : ∀ c ∈ G, NoWrap c.1 c.2) :
    Mov d d' C C' G :=
  h.mono fun _ ⟨c, hc, h'⟩ => by
    obtain ⟨_, _, X, hX, hw'⟩ := forall₂_mem hw hc
    have hm := List.mem_of_getElem? hX
    exact ⟨X, hm, in_wi hw' (hnw X hm) h'⟩

/-- **More cells before, fewer after** (`C` inside `D`, `D'` inside `C'`): a callee moving some of the groups, the
others kept. -/
theorem Mov.weaken (h : Mov d d' C C' F) (hC : ∀ a, InC C a → InC D a) (hC' : ∀ a, InC D' a → InC C' a) :
    Mov d d' D D' F := by
  refine ⟨h.same.mono fun a h' => h'.imp_left (hC a), fun a ha => (h.new a (hC' a ha)).imp_left (hC a),
    fun a hD hs => h.kept a (fun hc => hD (hC a hc)) hs, fun a hs hD => h.live a hs fun hc => hD (hC a hc)⟩

/-- Groups the move did not touch, after the ones it moved. -/
theorem Mov.frame (h : Mov d d' C C' F) (E : List Rng) : Mov d d' (C ++ E) (C' ++ E) F := by
  have hC : ∀ a, InC C a → InC (C ++ E) a := fun _ h => inC_append.mpr (.inl h)
  refine ⟨h.same.mono fun a h' => h'.imp_left (hC a), fun a ha => ?_,
    fun a hD hs => h.kept a (fun hc => hD (hC a hc)) hs, fun a hs hD => h.live a hs fun hc => hD (hC a hc)⟩
  rcases inC_append.mp ha with h' | h'
  · exact (h.new a h').imp_left (hC a)
  · exact .inl (inC_append.mpr (.inr h'))

/-- **Cells joining the groups** (a block owned since `d` or not data memory there: a push). -/
theorem Mov.join (h : Mov d d' C C' F) (hD : ∀ a, InC D a → InC C a ∨ d.get? a = none) : Mov d d' C (C' ++ D) F :=
  ⟨h.same, fun a ha => (inC_append.mp ha).elim (h.new a) (hD a), h.kept, h.live⟩

/-- **A store inside the groups' cells or cells `G`** after a move (data memory and the registry kept, the cells
`C''` after it among `C'`). -/
theorem Mov.store {d0 : DataMem} (h : Mov d0 d C C' F) (hs : SameOutside d d' fun a => InC C' a ∨ InC G a)
    (hC : ∀ a, InC C'' a → InC C' a) (hk : Kept d d') (hl : ∀ q, AllocModel.live d' q = AllocModel.live d q) :
    Mov d0 d' C C'' (F ++ G) :=
  h.trans ⟨hs.mono fun _ h' => h'.imp_right .inl, fun a h' => .inl (hC a h'), fun a _ hs => hk a hs,
    fun a _ _ => hl a⟩

/-- **A write inside cells `F`**, data memory and the registry kept: the groups unchanged. -/
theorem Mov.ofEff (he : Eff d d' F) (hl : ∀ q, AllocModel.live d' q = AllocModel.live d q) (C : List Rng)
    : Mov d d' C C F :=
  ⟨he.same.mono fun _ h => .inr h, fun _ h => .inl h, fun a _ h => he.kept a h, fun a _ _ => hl a⟩

/-- **An allocation** (`malloc`'s block, `Fresh` and `Adds`, nonempty) besides writes inside `F`. -/
theorem Mov.fresh (he : Eff d d' F) {p : BitVec 64} {n : Nat} (hf : Fresh d d' p n) (ha : Adds d d' p n)
    (hn : 0 < n) (C : List Rng) : Mov d d' C C F := by
  refine ⟨he.same.mono fun _ h => .inr h, fun _ h => .inl h, fun a _ h => he.kept a h, fun a hs _ => ?_⟩
  refine ha.keep a fun e => ?_
  have h0 := hf.2.1 0 hn
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, ← e] at h0
  rw [h0] at hs
  cases hs

/-- Wider written cells of an `Eff`. -/
theorem Eff.mono (h : Eff d d' F) (hF : ∀ a, InC F a → InC G a) : Eff d d' G :=
  ⟨h.same.mono fun a h' => h'.imp_left (hF a), h.kept⟩

/-- **No group moved**: the move is an `Eff`. -/
theorem Mov.toEff (h : Mov d d' [] C' F) : Eff d d' F :=
  ⟨h.same.mono fun a h' => by
    rcases h' with h' | h' | h' | h'
    · exact h' |>.elim (fun x hx => nomatch hx.1)
    · exact .inl h'
    · exact .inr (.inl h')
    · exact .inr (.inr h'), fun a hs => h.kept a not_inC_nil hs⟩

/-- **A cell outside the groups and the written cells**, data memory and apart from the registry: unchanged. -/
theorem Mov.keepOn (h : Mov d d' C C' F) {c : Rng} (hm : Mapped d c.1 c.2) (hn : NoWrap c.1 c.2)
    (hr : Apart c.1 c.2 base size) (hC : ∀ a, In c a → ¬ InC C a) (hF : ∀ a, In c a → ¬ InC F a) : SameOn d d' c :=
  fun a ha => h.same a fun h' => by
    rcases h' with h' | h' | h' | h'
    · exact hC a ha h'
    · exact hF a ha h'
    · exact not_in_apart hn base_nw hr ha h'
    · have := mapped_at hm hn ha
      rw [h'] at this
      cases this

/-! ## The views: cells well formed, the call rule -/

/-- Cells data memory, not wrapping, apart from the registry and from each other. -/
structure CellsOk (d : DataMem) (L : List Rng) : Prop where
  map : ∀ c ∈ L, Mapped d c.1 c.2
  nw : ∀ c ∈ L, NoWrap c.1 c.2
  reg : ∀ c ∈ L, Apart c.1 c.2 base size
  pw : L.Pairwise Ap

theorem CellsOk.nil (d : DataMem) : CellsOk d [] :=
  ⟨fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil,
    fun _ h => absurd h List.not_mem_nil, List.Pairwise.nil⟩

theorem CellsOk.append {L L' : List Rng} (h : CellsOk d L) (h' : CellsOk d L')
    (hap : ∀ x ∈ L, ∀ y ∈ L', Ap x y) : CellsOk d (L ++ L') := by
  refine ⟨fun c hc => ?_, fun c hc => ?_, fun c hc => ?_, List.pairwise_append.mpr ⟨h.pw, h'.pw, hap⟩⟩
  · exact (List.mem_append.mp hc).elim (h.map c) (h'.map c)
  · exact (List.mem_append.mp hc).elim (h.nw c) (h'.nw c)
  · exact (List.mem_append.mp hc).elim (h.reg c) (h'.reg c)

/-- The groups' cells of a `Sep`. -/
theorem Sep.cellsOk {own ro : List Rng} (hS : Sep d (own ++ C) ro) : CellsOk d C :=
  ⟨fun c hc => hS.map c (by simp [hc]), fun c hc => hS.nw c (by simp [hc]), fun c hc => hS.reg c (by simp [hc]),
    (List.pairwise_append.mp hS.pw).2.1⟩

section
variable {own ro : List Rng}

/-- A byte of an owned or read-only cell is in none of the groups' cells. -/
theorem Sep.notC (hS : Sep d (own ++ C) ro) {c : Rng} (hc : c ∈ own ++ ro) {a : BitVec 64} (ha : In c a) :
    ¬ InC C a := fun ⟨b, hb, h'⟩ => by
  have hcm : c ∈ own ++ C ++ ro := by
    rcases List.mem_append.mp hc with hc | hc <;> simp [hc]
  have hbm : b ∈ own ++ C ++ ro := by simp [hb]
  have hap : Ap c b := by
    rcases List.mem_append.mp hc with hc | hc
    · exact (List.pairwise_append.mp hS.pw).2.2 c hc b hb
    · exact ap_symm (hS.ro b (List.mem_append_right _ hb) c hc)
  exact not_in_ap hap (hS.nw c hcm) (hS.nw b hbm) ha h'

/-- A new cell is apart from every owned and read-only cell. -/
theorem Sep.apMov (hS : Sep d (own ++ C) ro) (hm : Mov d d' C C' F) {c : Rng} (hc : c ∈ own ++ ro) {b : Rng}
    (hb : b ∈ C') : Ap c b := by
  have hcm : c ∈ own ++ C ++ ro := by
    rcases List.mem_append.mp hc with hc | hc <;> simp [hc]
  by_cases h0 : c.2 = 0
  · exact .inl h0
  by_cases h1 : b.2 = 0
  · exact .inr (.inl h1)
  refine .inr (.inr (apart_of_out (hS.nw c hcm) (by omega) (by omega) fun i hi h => ?_))
  have hs := mapped_at (hS.map c hcm) (hS.nw c hcm) h
  rcases hm.new _ ⟨b, hb, in_off b.1 hi⟩ with h' | h'
  · exact hS.notC hc h h'
  · rw [h'] at hs
    cases hs

/-- **The call rule over moving groups**: across a `Mov` of the groups' cells `C` to `C'` (well formed at `d'`),
its written cells `F` matched into the owned cells `I`: the views over the new cells, every other owned cell and
every read-only cell unchanged. -/
theorem Sep.mov (hS : Sep d (own ++ C) ro) (hm : Mov d d' C C' F) (hC : CellsOk d' C') {I : List Nat}
    (hF : All2 (WIn own) I F) :
    Sep d' (own ++ C') ro ∧ (∀ i c, own[i]? = some c → i ∉ I → SameOn d d' c) ∧ ∀ c ∈ ro, SameOn d d' c := by
  have hcm : ∀ c ∈ own ++ ro, c ∈ own ++ C ++ ro := fun c hc => by
    rcases List.mem_append.mp hc with hc | hc <;> simp [hc]
  have hsame : ∀ c ∈ own ++ ro, (∀ a, In c a → ¬ InC F a) → SameOn d d' c := fun c hc hF' =>
    hm.keepOn (hS.map c (hcm c hc)) (hS.nw c (hcm c hc)) (hS.reg c (hcm c hc)) (fun _ h => hS.notC hc h) hF'
  have hmap : ∀ c ∈ own ++ ro, Mapped d' c.1 c.2 := fun c hc i hi =>
    hm.kept _ (hS.notC hc (in_off c.1 hi)) (hS.map c (hcm c hc) i hi)
  have hpw := List.pairwise_append.mp hS.pw
  have hcase : ∀ c ∈ own ++ C' ++ ro, c ∈ own ++ ro ∨ c ∈ C' := fun c hc => by
    simp only [List.mem_append] at hc ⊢
    rcases hc with (hc | hc) | hc
    · exact .inl (.inl hc)
    · exact .inr hc
    · exact .inl (.inr hc)
  refine ⟨⟨fun c hc => ?_, fun c hc => ?_, fun c hc => ?_, List.pairwise_append.mpr ⟨hpw.1, hC.pw,
    fun c hc b hb => hS.apMov hm (List.mem_append_left _ hc) hb⟩, fun x hx y hy => ?_⟩, fun i c hc hi => ?_,
    fun c hc => ?_⟩
  · rcases hcase c hc with hc | hc
    · exact hmap c hc
    · exact hC.map c hc
  · rcases hcase c hc with hc | hc
    · exact hS.nw c (hcm c hc)
    · exact hC.nw c hc
  · rcases hcase c hc with hc | hc
    · exact hS.reg c (hcm c hc)
    · exact hC.reg c hc
  · rcases List.mem_append.mp hx with hx | hx
    · exact hS.ro x (List.mem_append_left _ hx) y hy
    · exact ap_symm (hS.apMov hm (List.mem_append_right _ hy) hx)
  · have hc' : (own ++ C ++ ro)[i]? = some c := by
      rw [List.append_assoc, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hc).1]
      exact hc
    exact hsame c (List.mem_append_left _ (List.mem_of_getElem? hc)) fun a ha =>
      hS.notMatched (All2.wInApp hF) hc' hi ha
  · refine hsame c (List.mem_append_right _ hc) fun a ha ⟨f, hf, h'⟩ => ?_
    obtain ⟨_, _, ⟨X, hX, hw⟩⟩ := forall₂_mem hF hf
    have hXo := List.mem_of_getElem? hX
    have hXn := hS.nw X (by simp [hXo])
    exact not_in_ap (hS.ro X (by simp [hXo]) c hc) hXn (hS.nw c (hcm c (List.mem_append_right _ hc)))
      (in_wi hw hXn h') ha

/-- **A site**: across a callee's move (its written cells matched into the owned cells `I`, each inside one of the
function's written cells `Fw`), the views over the new cells and the function's move since the entry `d0`. -/
theorem Sep.site {d0 : DataMem} {C0 Fw : List Rng} (hS : Sep d (own ++ C) ro) (h0 : Mov d0 d C0 C Fw)
    (hm : Mov d d' C C' F) (hC : CellsOk d' C') {I : List Nat} (hF : All2 (WIn own) I F)
    (hFw : ∀ a, InC F a → InC Fw a) :
    Sep d' (own ++ C') ro ∧ Mov d0 d' C0 C' Fw ∧ (∀ i c, own[i]? = some c → i ∉ I → SameOn d d' c) ∧
      ∀ c ∈ ro, SameOn d d' c := by
  obtain ⟨h1, h2, h3⟩ := hS.mov hm hC hF
  exact ⟨h1, (h0.trans hm).mono fun a h => (inC_append.mp h).elim id (hFw a), h2, h3⟩

end

end

end


end X86.Auto.V
