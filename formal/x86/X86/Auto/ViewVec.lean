module

public import X86.Auto.ViewInv
public import X86.Std.VecPush
public import X86.Std.VecDrop
public import X86.Std.WithCap

/-!
# Vector views

`VecV D d h p cap len f`: the `Vec<T>` whose header is at `h`: capacity `cap`, block `p`, length `len`, item `i < len`
(decoded by `D`) `f i`. Its cells are the header `(h, 24)` and the block `(p, D.e * cap)`: the header an owned cell of
the views, the block one of their blocks (or a caller's cell). It moves with its two cells (`VecV.keep`; `keepV`
from a step's unchanged cells by their indices); its fields are the model's reads (`capEq`, `ptrEq`, `lenEq`, item
`i`, `VecV.items`). X86/Std's vector lemmas over it: `VecV.vecAt` (`VecAt` from the views), `VecV.push`
(`pushStore`), `VecV.withCap`, `VecV.grown` (`grow_one`), `VecV.drop` (`free`'s postcondition as `Views.free`'s
pieces).

`cells [h…]`: a matching's `All2 (WIn L) I L'` with each callee cell its container after rewriting by `h…`; a cell
that is not leaves its `Wi` goal, in order.
-/

namespace X86.Auto.V

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.RustStd

@[expose] public section

/-- Two words: an `F128`, a pair of `u64`. -/
def decPair : Dec (BitVec 64 × BitVec 64) :=
  ⟨16, fun d a => (word d a, word d (a + BitVec.ofNat 64 8)), fun d d' a h => by
    refine Prod.ext (word_congr fun i hi => h i (by omega)) (word_congr fun i hi => ?_)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact h _ (by omega)⟩

section
variable {α : Type} {D : Dec α} {d d' : DataMem} {h p : BitVec 64} {cap len : Nat} {f : Nat → α}

/-- **A vector's contents**: the header at `h` is `(cap, p, len)`, `p` nonnull, item `i < len` is `f i`. -/
structure VecV (D : Dec α) (d : DataMem) (h p : BitVec 64) (cap len : Nat) (f : Nat → α) : Prop where
  nz : p ≠ 0
  capEq : capAt d h = cap
  ptrEq : ptrAt d h = p
  lenEq : lenAt d h = len
  le : len ≤ cap
  get : ∀ i < len, D.get d (p + BitVec.ofNat 64 (D.e * i)) = f i

theorem slot_le {i len cap : Nat} (e : Nat) (hi : i < len) (hl : len ≤ cap) : e * i + e ≤ e * cap := by
  rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)

/-- **A vector through a change** that keeps its header's and its block's bytes. -/
theorem VecV.keep (hv : VecV D d h p cap len f) (h1 : SameOn d d' (h, 24)) (n1 : NoWrap h 24)
    (h2 : SameOn d d' (p, D.e * cap)) (n2 : NoWrap p (D.e * cap)) : VecV D d' h p cap len f := by
  have h0 := h1.word n1 (o := 0) (by dsimp only; omega)
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h0
  refine ⟨hv.nz, by unfold capAt; rw [h0]; exact hv.capEq, (h1.word n1 (o := 8) (by dsimp only; omega)).trans hv.ptrEq,
    by unfold lenAt; rw [h1.word n1 (o := 16) (by dsimp only; omega)]; exact hv.lenEq, hv.le, fun i hi => ?_⟩
  rw [← hv.get i hi]
  refine D.loc _ _ _ fun k hk => ?_
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have := slot_le D.e hi hv.le
  exact h2 _ (Pilot.DispatchKit.inRange_self n2 (by omega))

variable [AllocModel] in
/-- **A vector through a step**, its header cell `i` and its block cell `j` among those the step kept. -/
theorem VecV.keepV (hv : VecV D d h p cap len f) {L ro : List Rng} (hS : Sep d L ro) {I : List Nat}
    (hk : ∀ i c, L[i]? = some c → i ∉ I → SameOn d d' c) (i j : Nat) (hi : L[i]? = some (h, 24) := by rfl)
    (hj : L[j]? = some (p, D.e * cap) := by rfl) (hiI : i ∉ I := by decide) (hjI : j ∉ I := by decide) :
    VecV D d' h p cap len f :=
  hv.keep (hk i _ hi hiI) (hS.nw _ (List.mem_append_left _ (List.mem_of_getElem? hi))) (hk j _ hj hjI)
    (hS.nw _ (List.mem_append_left _ (List.mem_of_getElem? hj)))

/-- A vector through an unchanged memory. -/
theorem VecV.ofEq (hv : VecV D d h p cap len f) (he : ∀ a, d'.get? a = d.get? a) : VecV D d' h p cap len f := by
  have hw : ∀ a, word d' a = word d a := fun a => word_congr fun _ _ => he _
  refine ⟨hv.nz, by unfold capAt; rw [hw]; exact hv.capEq, (hw _).trans hv.ptrEq,
    by unfold lenAt; rw [hw]; exact hv.lenEq, hv.le, fun i hi => ?_⟩
  rw [← hv.get i hi]
  exact D.loc _ _ _ fun _ _ => he _

/-- The items, as X86/Std reads them. -/
theorem VecV.items (hv : VecV D d h p cap len f) : items D d h = (List.range len).map f := by
  unfold RustStd.items itemsAt
  rw [hv.ptrEq, hv.lenEq]
  exact List.map_congr_left fun i hi => hv.get i (List.mem_range.mp hi)

/-- A vector from its header's words. -/
theorem VecV.ofWords (hnz : p ≠ 0) (h0 : word d h = BitVec.ofNat 64 cap) (h1 : word d (h + BitVec.ofNat 64 8) = p)
    (h2 : word d (h + BitVec.ofNat 64 16) = BitVec.ofNat 64 len) (hc : cap < 2 ^ 64) (hl : len ≤ cap)
    (hg : ∀ i < len, D.get d (p + BitVec.ofNat 64 (D.e * i)) = f i) : VecV D d h p cap len f :=
  ⟨hnz, by unfold capAt; rw [h0, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hc, h1,
    by unfold lenAt; rw [h2, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega), hl, hg⟩

/-- The capacity word: nonzero for a nonzero capacity. -/
theorem VecV.capW (hv : VecV D d h p cap len f) (hc : cap ≠ 0) : word d h ≠ 0 := fun e => by
  have := hv.capEq
  unfold capAt at this
  rw [e] at this
  exact hc this.symm

/-- The capacity word as a number. -/
theorem VecV.capWord (hv : VecV D d h p cap len f) (hc : cap < 2 ^ 64) : word d h = BitVec.ofNat 64 cap := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc]
  exact hv.capEq

/-- The length word as a number. -/
theorem VecV.lenWord (hv : VecV D d h p cap len f) (hc : len < 2 ^ 64) :
    word d (h + BitVec.ofNat 64 16) = BitVec.ofNat 64 len := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc]
  exact hv.lenEq

/-! ## X86/Std over vector views -/

section
variable [AllocModel] {d0 : DataMem} {own ro B : List Rng}

/-- **`VecAt` from the views**: the header and the (nonempty) block cells of the views, the block live. -/
theorem VecV.vecAt (hv : VecV D d h p cap len f) {L : List Rng} (hS : Sep d L ro) {i j : Nat}
    (hh : L[i]? = some (h, 24)) (hb : L[j]? = some (p, D.e * cap)) (hij : j ≠ i) (hlv : live d p = some (cap * D.e))
    (hfit : cap * D.e < 2 ^ 63) (hp : 0 < D.e * cap) : VecAt d h D.e := by
  have hbL := List.mem_append_left ro (List.mem_of_getElem? hb)
  have e : cap * D.e = D.e * cap := Nat.mul_comm _ _
  refine ⟨by rw [hv.lenEq, hv.capEq]; exact hv.le, by rw [hv.capEq]; exact hfit, fun _ => ?_⟩
  rw [hv.capEq, hv.ptrEq, e]
  exact ⟨hv.nz, by rw [← e]; exact hlv, hS.map _ hbL, hS.nw _ hbL, hS.reg _ hbL,
    (hS.ap_own hb hh hij).apart hp (by show 0 < 24; decide)⟩

/-- The views through an unchanged memory. -/
theorem Views.ofEq (hV : Views d0 d own ro B) (he : ∀ a, d'.get? a = d.get? a) : Views d0 d' own ro B :=
  ⟨hV.sep.kept fun a ha => by rw [he]; exact ha, hV.rg.same fun a _ => he a,
    fun c hc a ha => (he a).trans (hV.ro c hc a ha), fun a ha => by rw [he]; exact hV.kept a ha, hV.fresh, hV.was,
    hV.pos⟩

/-- **`free(p)` of a vector's block** (`dropPost` over views): `Views.free`'s pieces, the call's window the only
other cell written. -/
theorem VecV.drop {m m' : MachineData} (hv : VecV D m.dmem h p cap len f) (hlv : live m.dmem p = some (D.e * cap))
    (hdi : reg m .rdi = p) (hq : FreePost m m') :
    SameOutside m.dmem m'.dmem (fun a => In (p, D.e * cap) a ∨ InRange base size a ∨
      ∃ c ∈ [(win m, stack)], In c a) ∧
    (∀ a, ¬ In (p, D.e * cap) a → (m.dmem.get? a).isSome → (m'.dmem.get? a).isSome) ∧ live m'.dmem p = none ∧
      ∀ q, q ≠ p → live m'.dmem q = live m.dmem q := by
  obtain ⟨-, hq2⟩ := hq
  rw [hdi] at hq2
  obtain ⟨-, hlive, hkeep, hfr, hsv⟩ := hq2 _ hlv hv.nz
  exact ⟨hfr.mono fun a h => h.imp_right (Or.imp_right fun h => ⟨_, List.mem_singleton_self _, h⟩), hsv.2.1, hlive,
    hkeep⟩

/-- A block with no entry now: none of the views' blocks, so as at the entry. -/
theorem Views.liveNew (hV : Views d0 d own ro B) {x : BitVec 64} (h : live d x = none) : live d x = live d0 x :=
  hV.rg.rest x fun hm => by
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hm
    rw [hV.rg.blk b hb] at h
    cases h

/-- **A push's store and length** over a vector view (`pushStore`): the item `f' len` stored, the others kept, the
header's capacity and pointer kept, the registry kept. -/
theorem VecV.push (hv : VecV D d h p cap len f) (hV : VecAt d h D.e) (he : 0 < D.e) (hlt : len < cap)
    (hvn : NoWrap h 24) (hvG : Apart h 24 base size)
    (hf : SameOutside d d' fun q => InRange (p + BitVec.ofNat 64 (D.e * len)) D.e q ∨
      InRange (h + BitVec.ofNat 64 16) 8 q)
    (hlen : lenAt d' h = len + 1) (hk : Kept d d') {f' : Nat → α} (hf' : ∀ i < len, f' i = f i)
    (hx : D.get d' (p + BitVec.ofNat 64 (D.e * len)) = f' len) :
    VecV D d' h p cap (len + 1) f' ∧ ∀ q, live d' q = live d q := by
  have hc := hv.capEq
  have hp := hv.ptrEq
  have hl := hv.lenEq
  rw [← hl, ← hp] at hf
  rw [← hl] at hlen
  obtain ⟨-, hcw, hpw, hlv, hit⟩ := pushStore hV he (by omega) hvn hvG hf hlen hk
  simp only [RustStd.items, hpw, hp, hlen, hl] at hit
  have hcap : capAt d' h = cap := by unfold capAt; rw [hcw]; exact hc
  refine ⟨⟨hv.nz, hcap, hpw.trans hp, by rw [hlen, hl], by omega, fun i hi => ?_⟩, hlv⟩
  have e1 := congrArg (·[i]?) hit
  simp only [itemsAt, List.getElem?_map, List.getElem?_range hi, Option.map_some] at e1
  rcases Nat.lt_or_ge i len with h' | h'
  · rw [List.getElem?_append_left (by simpa using h'), List.getElem?_map, List.getElem?_range h', Option.map_some,
      Option.some.injEq] at e1
    rw [e1, hv.get i h', hf' i h']
  · have : i = len := by omega
    subst this
    exact hx

omit [AllocModel] in
/-- **`Vec::with_capacity`'s header** `(cap, p, 0)` over a block `p`: the empty vector. -/
theorem VecV.empty (hnz : p ≠ 0) (h0 : word d h = BitVec.ofNat 64 cap) (h1 : word d (h + BitVec.ofNat 64 8) = p)
    (h2 : word d (h + BitVec.ofNat 64 16) = 0) (hc : cap < 2 ^ 64) : VecV D d h p cap 0 f :=
  VecV.ofWords hnz h0 h1 h2 hc (Nat.zero_le _) fun _ hi => absurd hi (Nat.not_lt_zero _)

/-- **`malloc`'s success as an effect**: its window and the fresh block (whose bytes were not data memory), the
block fresh and added, `Saved`. -/
theorem mallocE {m m' : MachineData} (hq : Success MallocPost m m') :
    Eff m.dmem m'.dmem [(win m, stack)] ∧ Fresh m.dmem m'.dmem (reg m' .rax) (reg m .rdi).toNat ∧
      Adds m.dmem m'.dmem (reg m' .rax) (reg m .rdi).toNat ∧ Saved m m' := by
  obtain ⟨⟨-, hnz, hsv⟩, hne⟩ := hq
  obtain ⟨hfr, -, hadd, hfm⟩ := hnz hne
  refine ⟨⟨hfm.mono fun a h => ?_, hsv.2.1⟩, hfr, hadd, hsv⟩
  rcases h with h | h | h
  · exact .inr (.inr (fresh_none hfr.1 hfr.2.1 h))
  · exact .inr (.inl h)
  · exact .inl ⟨_, List.mem_singleton_self _, h⟩

/-- **Back from `grow_one`** over a vector view of `w`-word items: the new capacity and block, the items kept. -/
theorem VecV.grown {a e w : Nat} {m m' : MachineData} {g : Nat → List (BitVec 64)}
    (hv : VecV (Dec.words w) m.dmem h p cap len g) (hg : Grown a e w h m m') :
    VecV (Dec.words w) m'.dmem h (ptrAt m'.dmem h) (ncap e cap) len g := by
  obtain ⟨hV, hc, hl, hel, -⟩ := id hg
  rw [hv.capEq] at hc
  have hge : cap + 1 ≤ ncap e cap := Nat.le_trans (Nat.le_max_right (2 * cap) (cap + 1)) (Nat.le_max_right _ _)
  have hc0 : capAt m'.dmem h ≠ 0 := by rw [hc]; omega
  rw [hv.lenEq] at hl hel
  rw [hv.ptrEq] at hel
  rw [← itemsAt_words, ← itemsAt_words] at hel
  refine ⟨(hV.own hc0).1, hc, rfl, by rw [hl], by have := hv.le; omega, fun i hi => ?_⟩
  have e1 := congrArg (·[i]?) hel
  simp only [itemsAt, List.getElem?_map, List.getElem?_range hi, Option.map_some, Option.some.injEq] at e1
  rw [e1, hv.get i hi]

end

end

/-! ## Matching cells -/

theorem All2.append {α β : Type} {R : α → β → Prop} {a1 a2 : List α} {b1 b2 : List β} (h1 : All2 R a1 b1)
    (h2 : All2 R a2 b2) : All2 R (a1 ++ a2) (b1 ++ b2) := by
  induction h1 with
  | nil => exact h2
  | cons hr _ ih => exact .cons hr ih

section
variable [AllocModel] {d : DataMem} {L ro : List Rng}

/-- **A read-only byte in no matched cell**: in none of the owned cells' (by `Sep`), the read-only ones' by `hro`. -/
theorem Sep.notInAll (h : Sep d L ro) {a : BitVec 64} (ha : (a, 1) ∈ ro) {J : List Nat} {cs : List Rng}
    (hr : All2 (WIn (L ++ ro)) J cs)
    (hro : ∀ j c, (L ++ ro)[j]? = some c → L.length ≤ j → j ∈ J → ¬ In c a) : ∀ c ∈ cs, ¬ In c a := by
  intro c hc hin
  obtain ⟨j, hj, ⟨X, hX, hw⟩⟩ := forall₂_mem hr hc
  have hXn := h.nw X (List.mem_of_getElem? hX)
  rcases Nat.lt_or_ge j L.length with hl | hl
  · rw [List.getElem?_append_left hl] at hX
    exact h.notIn ha (List.mem_of_getElem? hX) (in_wi hw hXn hin)
  · exact hro j X hX hl hj (in_wi hw hXn hin)

end

/-- `cells [h…]`: an `All2 (WIn L) I L'` (a matching's index list), each callee cell its container (`wi_refl`)
after rewriting by those of `h…` that apply, in order; the `Wi` goals of the other cells are left, in order. -/
syntax "cells" (" [" term,* "]")? : tactic

macro_rules
  | `(tactic| cells) => `(tactic| cells [])
  | `(tactic| cells [$hs,*]) => do
    let mut t ← `(tactic| exact wi_refl _)
    for h in hs.getElems.reverse do
      t ← `(tactic| ((try rw [$h:term]); $t))
    let seq ← `(Lean.Parser.Tactic.tacticSeq| $t:tactic)
    `(tactic| (repeat' (first | exact All2.nil | refine All2.cons ⟨_, rfl, ?_⟩ ?_ | $seq)))

end

end X86.Auto.V
