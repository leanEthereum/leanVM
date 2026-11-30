module

public import X86.Auto.Pool
public import X86.Std.Vec

/-!
# Views: memory as separated cells

A function's memory facts as a separating conjunction: `Sep d own ro` (owned cells pairwise apart, read-only cells
apart from the owned ones, every cell data memory, not wrapping, apart from the registry), the registry as `Live R d B`
(the blocks `B` live, every other entry `R`'s), contents as Props over `d` carried by `SameOn`.

A callee's cells are matched into the caller's by index lists (`Sep.sub`: `Forall₂ (WIn own) I own'`, each callee
cell `Wi` inside its container); a callee's effect is `Eff d d' F` (bytes outside `F`, the registry and bytes that
were not data memory unchanged) and the frame rule `Sep.frame` keeps every caller cell `F` misses, its bytes
unchanged (`SameOn`). Fresh blocks join by `Sep.fresh`, the registry changes by `Live.adds`/`Live.same`.
-/

namespace X86.Auto.V

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel

@[expose] public section

/-- A cell: `n` bytes from an address. -/
abbrev Rng := BitVec 64 × Nat

/-- `a` is a byte of `c`. -/
abbrev In (c : Rng) (a : BitVec 64) : Prop := InRange c.1 c.2 a

/-- Two cells apart, or one empty. -/
abbrev Ap (x y : Rng) : Prop := SepH x.1 x.2 y.1 y.2

/-- `c'` inside `c`. -/
abbrev Wi (c' c : Rng) : Prop := Within c'.1 c'.2 c.1 c.2

/-- Every byte of `c` the same in `d` and `d'`. -/
def SameOn (d d' : DataMem) (c : Rng) : Prop := ∀ a, In c a → d'.get? a = d.get? a

/-- Cell `c'` inside cell `i` of `cs`. -/
def WIn (cs : List Rng) (i : Nat) (c' : Rng) : Prop := ∃ c, cs[i]? = some c ∧ Wi c' c

/-! ## Cells -/

theorem wi_refl (c : Rng) : Wi c c := ⟨Nat.le_refl _, Nat.le_refl _⟩

/-- `l` bytes at offset `o` of a cell. -/
theorem wi_off {x : BitVec 64} {n o l : Nat} (hnw : NoWrap x n) (h : o + l ≤ n) (hl : 0 < l) :
    Wi (x + BitVec.ofNat 64 o, l) (x, n) := by
  unfold NoWrap at hnw
  show x.toNat ≤ (x + BitVec.ofNat 64 o).toNat ∧ (x + BitVec.ofNat 64 o).toNat + l ≤ x.toNat + n
  rw [toNat_add_ofNat _ _ (by omega)]
  omega

theorem in_wi {c' c : Rng} (hw : Wi c' c) (hnw : NoWrap c.1 c.2) {a : BitVec 64} (h : In c' a) : In c a := by
  have h' := nowrap_within hw hnw
  unfold NoWrap at hnw h'
  obtain ⟨_, _⟩ := hw
  rw [In, inRange_iff h'] at h
  rw [In, inRange_iff hnw]
  omega

theorem ap_wi {x y X Y : Rng} (hx : Wi x X) (hy : Wi y Y) (h : Ap X Y) : Ap x y := by
  obtain ⟨_, _⟩ := hx
  obtain ⟨_, _⟩ := hy
  rcases h with h | h | h
  · exact .inl (by omega)
  · exact .inr (.inl (by omega))
  · unfold Apart at h
    exact .inr (.inr (by unfold Apart; omega))

theorem apart_wi {x X : Rng} (hx : Wi x X) {b : BitVec 64} {n : Nat} (h : Apart X.1 X.2 b n) : Apart x.1 x.2 b n := by
  obtain ⟨_, _⟩ := hx
  unfold Apart at h ⊢
  omega

theorem ap_symm {x y : Rng} (h : Ap x y) : Ap y x := by
  rcases h with h | h | h
  · exact .inr (.inl h)
  · exact .inl h
  · exact .inr (.inr h.symm)

/-- No byte in two apart cells. -/
theorem not_in_ap {x y : Rng} (h : Ap x y) (hx : NoWrap x.1 x.2) (hy : NoWrap y.1 y.2) {a : BitVec 64}
    (h1 : In x a) (h2 : In y a) : False := by
  rcases h with h | h | h
  · unfold In InRange at h1; omega
  · unfold In InRange at h2; omega
  · exact not_in_apart hx hy h h1 h2

/-- Apart cells, both nonempty. -/
theorem Ap.apart {x y : Rng} (h : Ap x y) (hx : 0 < x.2) (hy : 0 < y.2) : Apart x.1 x.2 y.1 y.2 := by
  rcases h with h | h | h
  · omega
  · omega
  · exact h

/-- Two lists related pointwise. -/
inductive All2 {α β : Type} (R : α → β → Prop) : List α → List β → Prop
  | nil : All2 R [] []
  | cons {a : α} {b : β} {l1 : List α} {l2 : List β} : R a b → All2 R l1 l2 → All2 R (a :: l1) (b :: l2)

theorem forall₂_mem {α β : Type} {R : α → β → Prop} {l1 : List α} {l2 : List β} (h : All2 R l1 l2) {y : β}
    (hy : y ∈ l2) : ∃ x ∈ l1, R x y := by
  induction h with
  | nil => cases hy
  | cons hr _ ih =>
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨_, List.mem_cons_self .., hr⟩
    · obtain ⟨x, hx, h⟩ := ih hy
      exact ⟨x, List.mem_cons_of_mem _ hx, h⟩

theorem forall₂_mem_left {α β : Type} {R : α → β → Prop} {l1 : List α} {l2 : List β} (h : All2 R l1 l2)
    {x : α} (hx : x ∈ l1) : ∃ y ∈ l2, R x y := by
  induction h with
  | nil => cases hx
  | cons hr _ ih =>
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨_, List.mem_cons_self .., hr⟩
    · obtain ⟨y, hy, h⟩ := ih hx
      exact ⟨y, List.mem_cons_of_mem _ hy, h⟩

/-! ## Separated cells -/

section
variable [AllocModel]

/-- **Separated cells** at `d`: `own` (owned, `&mut`: pairwise apart) and `ro` (shared, `&`: apart from every owned
cell, overlapping each other freely); every cell data memory, not wrapping, apart from the registry. -/
structure Sep (d : DataMem) (own ro : List Rng) : Prop where
  map : ∀ c ∈ own ++ ro, Mapped d c.1 c.2
  nw : ∀ c ∈ own ++ ro, NoWrap c.1 c.2
  reg : ∀ c ∈ own ++ ro, Apart c.1 c.2 base size
  pw : own.Pairwise Ap
  ro : ∀ x ∈ own, ∀ y ∈ ro, Ap x y

/-- **A change of memory** inside the cells `F`, the registry and bytes that were not data memory; data memory kept. -/
structure Eff (d d' : DataMem) (F : List Rng) : Prop where
  same : SameOutside d d' fun a => (∃ c ∈ F, In c a) ∨ InRange base size a ∨ d.get? a = none
  kept : Kept d d'

variable {d d' : DataMem} {own ro : List Rng}

theorem Sep.kept (h : Sep d own ro) (hk : Kept d d') : Sep d' own ro :=
  ⟨fun c hc => (h.map c hc).of_kept hk, h.nw, h.reg, h.pw, h.ro⟩

omit [AllocModel] in
theorem mem_own {i : Nat} {c : Rng} (hc : own[i]? = some c) : c ∈ own ++ ro :=
  List.mem_append_left _ (List.mem_of_getElem? hc)

/-- Two owned cells at different indices: apart. -/
theorem Sep.ap_own (h : Sep d own ro) {i j : Nat} {x y : Rng} (hi : own[i]? = some x) (hj : own[j]? = some y)
    (hij : i ≠ j) : Ap x y := by
  obtain ⟨hi', rfl⟩ := List.getElem?_eq_some_iff.mp hi
  obtain ⟨hj', rfl⟩ := List.getElem?_eq_some_iff.mp hj
  have hp := List.pairwise_iff_getElem.mp h.pw
  rcases Nat.lt_or_gt_of_ne hij with hl | hl
  · exact hp i j hi' hj' hl
  · exact ap_symm (hp j i hj' hi' hl)

/-- An owned cell and a cell of `own ++ ro` at another index: apart. -/
theorem Sep.ap_idx (h : Sep d own ro) {i j : Nat} {x y : Rng} (hi : own[i]? = some x) (hj : (own ++ ro)[j]? = some y)
    (hij : i ≠ j) : Ap x y := by
  rcases Nat.lt_or_ge j own.length with hl | hl
  · rw [List.getElem?_append_left hl] at hj
    exact h.ap_own hi hj hij
  · rw [List.getElem?_append_right hl] at hj
    exact h.ro x (List.mem_of_getElem? hi) y (List.mem_of_getElem? hj)

/-- A cell inside an index of `own ++ ro`: its container's facts. -/
theorem Sep.wIn (h : Sep d own ro) {j : Nat} {c' : Rng} (hw : WIn (own ++ ro) j c') :
    Mapped d c'.1 c'.2 ∧ NoWrap c'.1 c'.2 ∧ Apart c'.1 c'.2 base size := by
  obtain ⟨c, hc, hw⟩ := hw
  have hm := List.mem_of_getElem? hc
  have hn := h.nw c hm
  have hb : X86.Cfg.Within c'.1 c'.2 c.1 c.2 := hw
  exact ⟨mapped_sub (h.map c hm) hn hb.1 hb.2, nowrap_within hw hn, apart_wi hw (h.reg c hm)⟩

omit [AllocModel] in
theorem wIn_append {i : Nat} {c' : Rng} (h : WIn own i c') : WIn (own ++ ro) i c' := by
  obtain ⟨c, hc, hw⟩ := h
  exact ⟨c, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hc).1 ▸ hc, hw⟩

/-- **Matching**: a callee's cells from the caller's, by index (owned ones injectively, read-only ones anywhere but
in the owned ones' containers), each inside its container. -/
theorem Sep.sub (h : Sep d own ro) {own' ro' : List Rng} {I J : List Nat} (hI : I.Nodup)
    (ho : All2 (WIn own) I own') (hr : All2 (WIn (own ++ ro)) J ro')
    (hJ : ∀ j ∈ J, j ∉ I) : Sep d own' ro' := by
  have hc : ∀ c ∈ own' ++ ro', ∃ j, WIn (own ++ ro) j c := fun c hc => by
    rcases List.mem_append.mp hc with hc | hc
    · obtain ⟨i, _, hw⟩ := forall₂_mem ho hc
      exact ⟨i, wIn_append hw⟩
    · obtain ⟨j, _, hw⟩ := forall₂_mem hr hc
      exact ⟨j, hw⟩
  refine ⟨fun c h' => ?_, fun c h' => ?_, fun c h' => ?_, ?_, ?_⟩
  · obtain ⟨j, hw⟩ := hc c h'
    exact (h.wIn hw).1
  · obtain ⟨j, hw⟩ := hc c h'
    exact (h.wIn hw).2.1
  · obtain ⟨j, hw⟩ := hc c h'
    exact (h.wIn hw).2.2
  · clear hr hJ hc
    induction ho with
    | nil => exact .nil
    | @cons i c' I' own'' hw _ ih =>
      obtain ⟨hi, hI'⟩ := List.nodup_cons.mp hI
      refine List.Pairwise.cons (fun y hy => ?_) (ih hI')
      obtain ⟨j, hj, ⟨Y, hY, hwy⟩⟩ := forall₂_mem ‹All2 (WIn own) I' own''› hy
      obtain ⟨X, hX, hwx⟩ := hw
      exact ap_wi hwx hwy (h.ap_own hX hY fun e => hi (e ▸ hj))
  · intro x hx y hy
    obtain ⟨i, hi, ⟨X, hX, hwx⟩⟩ := forall₂_mem ho hx
    obtain ⟨j, hj, ⟨Y, hY, hwy⟩⟩ := forall₂_mem hr hy
    exact ap_wi hwx hwy (h.ap_idx hX hY fun e => hJ j hj (e ▸ hi))

/-- **The frame rule**: a change inside owned cells `I` (`F` matched into them) keeps the separation and every
other cell's bytes. -/
theorem Sep.frame (h : Sep d own ro) {F : List Rng} (he : Eff d d' F) {I : List Nat}
    (hF : All2 (WIn own) I F) :
    Sep d' own ro ∧ (∀ i c, own[i]? = some c → i ∉ I → SameOn d d' c) ∧ ∀ c ∈ ro, SameOn d d' c := by
  have key : ∀ j c, (own ++ ro)[j]? = some c → j ∉ I → SameOn d d' c := fun j c hc hj a ha => by
    have hm := List.mem_of_getElem? hc
    refine he.same a fun hx => ?_
    rcases hx with ⟨c'', hc'', ha''⟩ | hx | hx
    · obtain ⟨i, hi, ⟨X, hX, hw⟩⟩ := forall₂_mem hF hc''
      have hXn := h.nw X (mem_own hX)
      exact not_in_ap (h.ap_idx hX hc fun e => hj (e ▸ hi)) hXn (h.nw c hm) (in_wi hw hXn ha'') ha
    · exact not_in_apart (h.nw c hm) base_nw (h.reg c hm) ha hx
    · have := mapped_at (h.map c hm) (h.nw c hm) ha
      rw [hx] at this
      cases this
  refine ⟨h.kept he.kept, fun i c hc hi => key i c (List.getElem?_append_left
    (List.getElem?_eq_some_iff.mp hc).1 ▸ hc) hi, fun c hc => ?_⟩
  obtain ⟨j, hj, e⟩ := List.getElem_of_mem hc
  refine key (own.length + j) c ?_ fun hI => ?_
  · rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, List.getElem?_eq_getElem hj, e]
  · obtain ⟨_, _, ⟨X, hX, _⟩⟩ := forall₂_mem_left hF hI
    have := (List.getElem?_eq_some_iff.mp hX).1
    omega

/-- **A fresh block** joins the owned cells. -/
theorem Sep.fresh (h : Sep d own ro) (h' : Sep d' own ro) {p : BitVec 64} {n : Nat} (hf : Fresh d d' p n) :
    Sep d' (own ++ [(p, n)]) ro := by
  have hp : ∀ c ∈ own ++ ro, Ap c (p, n) := fun c hc => sep_fresh (h.map c hc) hf.2.1
  have hm : ∀ c ∈ own ++ [(p, n)] ++ ro, c ∈ own ++ ro ∨ c = (p, n) := fun c hc => by
    simp only [List.mem_append, List.mem_singleton] at hc ⊢
    rcases hc with (hc | hc) | hc
    · exact .inl (.inl hc)
    · exact .inr hc
    · exact .inl (.inr hc)
  refine ⟨fun c hc => ?_, fun c hc => ?_, fun c hc => ?_, ?_, fun x hx y hy => ?_⟩
  · rcases hm c hc with hc | rfl
    · exact h'.map c hc
    · exact hf.2.2.1
  · rcases hm c hc with hc | rfl
    · exact h.nw c hc
    · exact hf.1
  · rcases hm c hc with hc | rfl
    · exact h.reg c hc
    · exact hf.2.2.2
  · exact List.pairwise_append.mpr ⟨h.pw, List.pairwise_singleton _ _, fun x hx y hy => by
      rw [List.mem_singleton.mp hy]
      exact hp x (List.mem_append_left _ hx)⟩
  · rcases List.mem_append.mp hx with hx | hx
    · exact h.ro x hx y hy
    · rw [List.mem_singleton.mp hx]
      exact ap_symm (hp y (List.mem_append_right _ hy))

/-! ## Contents -/

omit [AllocModel] in
theorem SameOn.sub {c c' : Rng} (h : SameOn d d' c) (hw : Wi c' c) (hnw : NoWrap c.1 c.2) : SameOn d d' c' :=
  fun a ha => h a (in_wi hw hnw ha)

omit [AllocModel] in
theorem SameOn.trans {d'' : DataMem} {c : Rng} (h : SameOn d d' c) (h' : SameOn d' d'' c) : SameOn d d'' c :=
  fun a ha => (h' a ha).trans (h a ha)

omit [AllocModel] in
/-- A word of an unchanged cell. -/
theorem SameOn.word {c : Rng} (h : SameOn d d' c) (hnw : NoWrap c.1 c.2) {o : Nat} (ho : o + 8 ≤ c.2) :
    word d' (c.1 + BitVec.ofNat 64 o) = word d (c.1 + BitVec.ofNat 64 o) :=
  word_congr fun i hi => h _ (inRange_off hnw (by omega))

omit [AllocModel] in
/-- The items of an unchanged cell. -/
theorem SameOn.items {α : Type} {D : RustStd.Dec α} {p : BitVec 64} {n : Nat} (h : SameOn d d' (p, D.e * n))
    (hnw : NoWrap p (D.e * n)) : RustStd.itemsAt D d' p n = RustStd.itemsAt D d p n :=
  RustStd.itemsAt_keep (X := fun a => ¬ In (p, D.e * n) a) (fun a ha => h a (Classical.not_not.mp ha))
    fun i hi hn => hn (by
      have := inRange_off (o := 0) hnw (i := i) (by omega)
      rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this)

/-! ## The registry -/

/-- **The registry view**: the blocks `B` live with their sizes, every other entry `R`'s. -/
structure Live (R : BitVec 64 → Option Nat) (d : DataMem) (B : List Rng) : Prop where
  blk : ∀ b ∈ B, live d b.1 = some b.2
  rest : ∀ p, p ∉ B.map Prod.fst → live d p = R p

variable {R : BitVec 64 → Option Nat} {B : List Rng}

/-- The registry's bytes unchanged. -/
theorem Live.same (h : Live R d B) (hs : ∀ a, InRange base size a → d'.get? a = d.get? a) : Live R d' B := by
  have e : live d' = live d := live_congr fun i hi => hs _ (by
    have h' := inRange_off (o := 0) (i := i) base_nw (by omega)
    rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h')
  exact ⟨fun b hb => e ▸ h.blk b hb, fun p hp => e ▸ h.rest p hp⟩

/-- **An allocation**: the block joins `B`. -/
theorem Live.adds (h : Live R d B) {p : BitVec 64} {n : Nat} (ha : Adds d d' p n) : Live R d' (B ++ [(p, n)]) := by
  have hne : ∀ b ∈ B, b.1 ≠ p := fun b hb e => by
    have := h.blk b hb
    rw [e, ha.was] at this
    cases this
  refine ⟨fun b hb => ?_, fun q hq => ?_⟩
  · rcases List.mem_append.mp hb with hb | hb
    · rw [ha.keep _ (hne b hb)]
      exact h.blk b hb
    · rw [List.mem_singleton.mp hb]
      exact ha.new
  · simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append, List.mem_singleton, not_or] at hq
    rw [ha.keep q hq.2]
    exact h.rest q hq.1

end

end

end X86.Auto.V
