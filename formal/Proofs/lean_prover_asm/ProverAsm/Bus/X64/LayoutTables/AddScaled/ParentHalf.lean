module

public import ProverAsm.Bus.X64.LayoutTables.AddScaled.ParentNewLoop
public import ProverAsm.Bus.X64.LayoutTables.AddScaled.SplitUp

/-!
# `Form::add_scaled`: the full parent's half taking the key

Once the new node's children are relinked, the code inserts the key going up and the right half `r` into the part
of the full parent the child's edge `i` is in (`halfN`: the parent's left part `hL0` for `i ≤ 5`, else the new node
`hR0`) at its index `halfIdx i`, as into a parent with room; that part is then `insP`'s left or right half
(`half_split`). `CHalf` states the insertion's slots (`HalfAt`, as `PFit`'s) with the other part (`otherN`) in
memory; `CHLink` the half's relinks (`LinkAt` of `insP` of the half). `chalf_init` starts it from the new node's
relinks; `hlink_init` from the slots, the new edge and the length; `hlink_relink` relinks a child, `hlink_done` gives
the climb one level up (`split_up`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.AddScaled

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutTables ProverAsm.Bus.X64.LayoutTables.Frame ProverAsm.Model.Layout.Verifier
open ProverAsm.Bus.X64.LayoutTables.Clone (BlocksOk InW)

set_option Elab.async false

@[expose] public section

/-! ## The half -/

/-- The part of the full parent `p` the key goes into: its left part for `i ≤ 5`, else its right part at `b`. -/
def halfN (b : BitVec 64) (p : Node) (i : Nat) (l : Node) : Node := if i ≤ 5 then hL0 p i l else hR0 b p i l

/-- The other part. -/
def otherN (b : BitVec 64) (p : Node) (i : Nat) (l : Node) : Node := if i ≤ 5 then hR0 b p i l else hL0 p i l

/-- The half's parent link: the parent's for the left part, none for the new node. -/
def halfPar (cx : Path) (i : Nat) : Option (BitVec 64 × Nat) := if i ≤ 5 then parOf cx else none

/-- The other part's parent link. -/
def otherPar (cx : Path) (i : Nat) : Option (BitVec 64 × Nat) := if i ≤ 5 then none else parOf cx

/-- The child's index in the half. -/
def halfIdx (i : Nat) : Nat := if i ≤ 5 then i else i - (midOld i + 1)

theorem half_idx {i : Nat} (hi : i ≤ 11) :
    (i ≤ 5 → i ≤ midOld i) ∧ (¬i ≤ 5 → midOld i + 1 ≤ i ∧ i - (midOld i + 1) ≤ 10 - midOld i) := by
  unfold midOld splitIdx
  constructor <;> intro h <;> split_ifs <;> omega

/-- **The half's shape**: its address, its keys (`mid`, or `10 - mid`), one more edge, `l` at its index. -/
theorem half_shape {p : Node} (hk : p.keys.length = 11) (he : p.edges.length = 12) {i : Nat} (hi : i ≤ 11)
    (b : BitVec 64) (l : Node) :
    (halfN b p i l).addr = (if i ≤ 5 then p.addr else b) ∧
      (halfN b p i l).keys.length = (if i ≤ 5 then midOld i else 10 - midOld i) ∧
      (halfN b p i l).edges.length = (halfN b p i l).keys.length + 1 ∧ halfIdx i ≤ (halfN b p i l).keys.length ∧
      (halfN b p i l).edges[halfIdx i]? = some l := by
  obtain ⟨a, ks, es⟩ := p
  simp only [Node.keys, Node.edges] at hk he
  have hmb := midOld_bounds i
  obtain ⟨h1, h2⟩ := half_idx hi
  by_cases h5 : i ≤ 5
  · have := h1 h5
    simp only [halfN, halfIdx, h5, ite_true, hL0, Node.addr, Node.keys, Node.edges, List.length_take,
      List.length_set]
    refine ⟨trivial, by omega, by omega, by omega, ?_⟩
    rw [List.getElem?_take_of_lt (by omega), List.getElem?_set_self (by omega)]
  · obtain ⟨h3, h4⟩ := h2 h5
    simp only [halfN, halfIdx, h5, ite_false, hR0, Node.addr, Node.keys, Node.edges, List.length_drop,
      List.length_set]
    refine ⟨trivial, by omega, by omega, by omega, ?_⟩
    rw [List.getElem?_drop, show midOld i + 1 + (i - (midOld i + 1)) = i by omega, List.getElem?_set_self (by omega)]

/-- The half holds at most six keys. -/
theorem half_len {p : Node} (hk : p.keys.length = 11) (he : p.edges.length = 12) {i : Nat} (hi : i ≤ 11)
    (b : BitVec 64) (l : Node) : (halfN b p i l).keys.length ≤ 6 := by
  have := (half_shape hk he hi b l).2.1
  have hmb := midOld_bounds i
  split at this <;> omega

/-- The half is an internal node's 640 bytes. -/
theorem half_size {p : Node} (hk : p.keys.length = 11) (he : p.edges.length = 12) {i : Nat} (hi : i ≤ 11)
    (b : BitVec 64) (l : Node) : Node.size (halfN b p i l).edges = 640 :=
  size_ne fun h0 => by have := (half_shape hk he hi b l).2.2.1; rw [h0] at this; simp at this

/-- A list with `c` at `j` is itself with `c` set there. -/
theorem set_of_get {es : List Node} {j : Nat} {c : Node} (h : es[j]? = some c) : es.set j c = es := by
  obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp h
  exact List.set_getElem_self hj

/-- **The half with the key is `insP`'s half**, the other part its other half. -/
theorem half_split {p : Node} (hk : p.keys.length = 11) (he : p.edges.length = 12) {i : Nat} (hi : i ≤ 11)
    (l : Node) (kup : KV) (r : Node) (b : BitVec 64) :
    insP (halfN b p i l) (halfIdx i) l kup r = (if i ≤ 5 then splitLeft p i l kup r else splitRight b p i l kup r) ∧
      otherN b p i l = (if i ≤ 5 then splitRight b p i l kup r else splitLeft p i l kup r) := by
  obtain ⟨hL, hR, -⟩ := split_halves hk he hi l kup r b
  by_cases h5 : i ≤ 5
  · simp only [halfN, otherN, halfIdx, h5, ite_true]; exact ⟨(hL h5).1.symm, (hL h5).2.symm⟩
  · simp only [halfN, otherN, halfIdx, h5, ite_false]; exact ⟨(hR h5).2.symm, (hR h5).1.symm⟩

/-- A byte of a child's blocks is its node's. -/
theorem child_in {a : BitVec 64} {ks : List KV} {es : List Node} {c : Node} (hc : c ∈ es) {q : BitVec 64}
    (h : InRegions c.blocks q) : InRegions (Node.mk a ks es).blocks q := by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
  exact Clone.inRegions_child hj h

/-- **`insP`'s halves' children**: the parent's with `l`, or `r`. -/
theorem split_child {p : Node} {i : Nat} (hie : i < p.edges.length) {l : Node} {kup : KV} {r : Node} {b : BitVec 64}
    {c : Node} (hc : c ∈ (splitLeft p i l kup r).edges ∨ c ∈ (splitRight b p i l kup r).edges) :
    c ∈ (p.setEdge i l).edges ∨ c = r := by
  have hE : c ∈ (insP p i l kup r).edges := by
    rcases hc with hc | hc
    · exact List.mem_of_mem_take hc
    · exact List.mem_of_mem_drop hc
  obtain ⟨a, ks, es⟩ := p
  have hie' : i + 1 ≤ (es.set i l).length := by simp only [List.length_set]; exact hie
  rcases (List.mem_insertIdx hie').mp hE with h | h
  · exact .inr h
  · exact .inl h

/-- **A byte of `insP`'s halves' blocks**: of the parent's own bytes, of the new node's, of a child of the parent
with `l`, or of `r`. -/
theorem split_frame {p : Node} {i : Nat} (hel : p.edges.length = p.keys.length + 1) (hie : i < p.edges.length)
    (hk : p.keys.length = 11) {l : Node} {kup : KV} {r : Node} {b : BitVec 64} {q : BitVec 64}
    (h : OwnKids (p.setEdge i l) q ∨ InRange b 640 q ∨ InRegions r.blocks q) :
    InRegions ((splitLeft p i l kup r).blocks ++ (splitRight b p i l kup r).blocks) q := by
  have hs := splitIdx_lt i
  obtain ⟨hE, hK⟩ := insP_len hel hie l kup r
  have hinL : ∀ x, x ∈ (splitLeft p i l kup r).blocks → x ∈ (splitLeft p i l kup r).blocks ++
      (splitRight b p i l kup r).blocks := fun x hx => List.mem_append_left _ hx
  have hinR : ∀ x, x ∈ (splitRight b p i l kup r).blocks → x ∈ (splitLeft p i l kup r).blocks ++
      (splitRight b p i l kup r).blocks := fun x hx => List.mem_append_right _ hx
  -- a child of `insP`: of one half
  have hch : ∀ c ∈ (insP p i l kup r).edges, InRegions c.blocks q →
      InRegions ((splitLeft p i l kup r).blocks ++ (splitRight b p i l kup r).blocks) q := by
    intro c hc hq
    rw [← List.take_append_drop (splitIdx i + 1) (insP p i l kup r).edges] at hc
    rcases List.mem_append.mp hc with hc | hc
    · obtain ⟨x, hx, hr⟩ := child_in (a := p.addr) (ks := (insP p i l kup r).keys.take (splitIdx i)) hc hq
      exact ⟨x, hinL x hx, hr⟩
    · obtain ⟨x, hx, hr⟩ := child_in (a := b) (ks := (insP p i l kup r).keys.drop (splitIdx i + 1)) hc hq
      exact ⟨x, hinR x hx, hr⟩
  have hEl : (insP p i l kup r).edges.length = 13 := by omega
  obtain ⟨a, ks, es⟩ := p
  simp only [Node.keys, Node.edges] at hel hie hk
  have hie' : i + 1 ≤ (es.set i l).length := by simp only [List.length_set]; exact hie
  have hneL : (insP (.mk a ks es) i l kup r).edges.take (splitIdx i + 1) ≠ [] := fun h0 => by
    have := congrArg List.length h0; simp only [List.length_take, List.length_nil] at this; omega
  have hneR : (insP (.mk a ks es) i l kup r).edges.drop (splitIdx i + 1) ≠ [] := fun h0 => by
    have := congrArg List.length h0; simp only [List.length_drop, List.length_nil] at this; omega
  rcases h with (h | ⟨x, hx, hr⟩) | h | h
  · refine ⟨_, hinL _ (by unfold splitLeft; rw [Clone.blocks_mk]; exact List.mem_cons_self), ?_⟩
    rw [size_ne hneL]; exact h
  · obtain ⟨_, hl, hx⟩ := List.mem_flatten.mp hx
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hl
    exact hch c ((List.mem_insertIdx hie').mpr (.inr hc)) ⟨x, hx, hr⟩
  · refine ⟨_, hinR _ (by unfold splitRight; rw [Clone.blocks_mk]; exact List.mem_cons_self), ?_⟩
    rw [size_ne hneR]; exact h
  · exact hch r ((List.mem_insertIdx hie').mpr (.inl rfl)) h

/-- **Two parts of blocks apart** share no byte, either way. -/
theorem parts_apart {A K B : List (BitVec 64 × Nat)} (h : BlocksOk (A ++ K ++ B)) {q : BitVec 64} :
    (InRegions A q → ¬InRegions B q) ∧ (InRegions B q → ¬InRegions A q) := by
  have hs : (A ++ B).Sublist (A ++ K ++ B) := (List.sublist_append_left A K).append (List.Sublist.refl B)
  have hpw := h.1.sublist hs
  have hnw : ∀ x ∈ A ++ B, NoWrap x.1 x.2 := fun x hx => h.2 x (hs.subset hx)
  refine ⟨fun hA => apart_bytes hpw hnw hA, fun hB hA => apart_bytes hpw hnw hA hB⟩

/-- **The halves' blocks apart**: `insP`'s and the new node's. -/
theorem halves_ok {p : Node} {i : Nat} (hel : p.edges.length = p.keys.length + 1) (hie : i < p.edges.length)
    (hk : p.keys.length = 11) {l : Node} {kup : KV} {r : Node} {b : BitVec 64}
    (hbo : BlocksOk ((insP p i l kup r).blocks ++ [(b, 640)])) :
    BlocksOk ((splitLeft p i l kup r).blocks ++ (splitKey p i l kup r).1.block 8 ++
        (splitRight b p i l kup r).blocks) :=
  have hsb := split_blocks hel hie hk l kup r b
  ⟨(hsb.pairwise_iff fun h => apart_symm h).mpr hbo.1, fun x hx => hbo.2 x (hsb.mem_iff.mp hx)⟩

/-- **The half's and the other part's facts**: `insP` of the half and the other part are `insP`'s halves, their
blocks apart (`BlocksOk`, no byte shared) and the world's; the half's children the parent's with `l`, or `r`. -/
theorem half_parts {p : Node} {i : Nat} (hel : p.edges.length = p.keys.length + 1) (hie : i < p.edges.length)
    (hk : p.keys.length = 11) {l : Node} {kup : KV} {r : Node} {b : BitVec 64}
    (hbo : BlocksOk ((insP p i l kup r).blocks ++ [(b, 640)])) :
    BlocksOk (insP (halfN b p i l) (halfIdx i) l kup r).blocks ∧ BlocksOk (otherN b p i l).blocks ∧
      (∀ q, InRegions (insP (halfN b p i l) (halfIdx i) l kup r).blocks q → ¬InRegions (otherN b p i l).blocks q) ∧
      (∀ x ∈ (insP (halfN b p i l) (halfIdx i) l kup r).blocks ++ (otherN b p i l).blocks,
        x ∈ (insP p i l kup r).blocks ++ [(b, 640)]) ∧
      (∀ c ∈ (insP (halfN b p i l) (halfIdx i) l kup r).edges, c ∈ (p.setEdge i l).edges ∨ c = r) := by
  have he : p.edges.length = 12 := by omega
  obtain ⟨hP, hO⟩ := half_split hk he (show i ≤ 11 by omega) l kup r b
  have hok := halves_ok hel hie hk hbo (b := b)
  have hsb := split_blocks hel hie hk l kup r b
  have hsubL : ∀ x ∈ (splitLeft p i l kup r).blocks, x ∈ (insP p i l kup r).blocks ++ [(b, 640)] := fun x hx =>
    hsb.mem_iff.mp (by simp [hx])
  have hsubR : ∀ x ∈ (splitRight b p i l kup r).blocks, x ∈ (insP p i l kup r).blocks ++ [(b, 640)] := fun x hx =>
    hsb.mem_iff.mp (by simp [hx])
  have okL : BlocksOk (splitLeft p i l kup r).blocks :=
    ⟨hok.1.sublist (List.sublist_append_left _ _ |>.trans (List.sublist_append_left _ _)),
      fun x hx => hok.2 x (by simp [hx])⟩
  have okR : BlocksOk (splitRight b p i l kup r).blocks :=
    ⟨hok.1.sublist (List.sublist_append_right _ _), fun x hx => hok.2 x (by simp [hx])⟩
  have hch : ∀ c, c ∈ (splitLeft p i l kup r).edges ∨ c ∈ (splitRight b p i l kup r).edges →
      c ∈ (p.setEdge i l).edges ∨ c = r := fun c hc => split_child hie hc
  rw [hP, hO]
  by_cases h5 : i ≤ 5
  · simp only [h5, ite_true]
    refine ⟨okL, okR, fun q hq => (parts_apart hok).1 hq, fun x hx => ?_, fun c hc => hch c (.inl hc)⟩
    rcases List.mem_append.mp hx with hx | hx
    · exact hsubL x hx
    · exact hsubR x hx
  · simp only [h5, ite_false]
    refine ⟨okR, okL, fun q hq => (parts_apart hok).2 hq, fun x hx => ?_, fun c hc => hch c (.inr hc)⟩
    rcases List.mem_append.mp hx with hx | hx
    · exact hsubR x hx
    · exact hsubL x hx

/-! ## The insertion's states -/

/-- The middle's value going up (159 to 161). -/
abbrev MidV (p : Node) (i : Nat) (g' : Nat → BitVec 64) : Prop :=
  ∃ h : midOld i < p.keys.length, Limbs p.keys[midOld i].2.2 (g' 159) (g' 160) (g' 161)

/-- **The half's slots**, as `PFit`'s: its keys (`Gap`), its edges from the new one's (`EGap`), its length and
parent link, the key going up's header (`kh`) and value (`kv`) at the index `j`. -/
def HalfAt (d : DataMem) (H : Node) (j : Nat) (par : Option (BitVec 64 × Nat)) (kup : KV)
    (mk mv me kh kv : Bool) : Prop :=
  Gap d H.addr H.keys j mk mv ∧ EGap d H.addr H.edges (j + 1) me ∧ WordAt d (off H.addr 538) 2 H.keys.length ∧
    ParAt d H.addr par ∧ (kh = true → KeyAt d H.addr j kup) ∧ (kv = true → ValAt d H.addr j kup)

/-- A state's facts on the half (or `insP` of it), the index and the ghosts. -/
abbrev HFacts := Node → Nat → (Nat → BitVec 64) → Prop

section
variable [Kraken.Labels] (m0 : MachineData) (S : Nat)

/-- **The half taking the key** (`ui0` to `ui4`): the other part in memory; the half below its parent and `r` with
none at `d2`, since then memory changed only on the stack and in the half's 640 bytes; its slots (`HalfAt`); the
middle key and value; the state's facts `E`. -/
abbrev CHalf (mk mv me kh kv : Bool) (E : HFacts) : SpC := fun p i cx l kup r g' d =>
  NodeAt d ((g' 103).toNat + 1) (otherPar cx i) (otherN (g' 130) p i l) ∧
    (∃ d2 : DataMem, NodeAt d2 ((g' 103).toNat + 1) (halfPar cx i) (halfN (g' 130) p i l) ∧
      NodeAt d2 (g' 103).toNat none r ∧ Kept d2 d ∧
      SameOutside d2 d (fun q => scratchRet m0 S q ∨ InRange (halfN (g' 130) p i l).addr 640 q)) ∧
    HalfAt d (halfN (g' 130) p i l) (halfIdx i) (halfPar cx i) kup mk mv me kh kv ∧
    MidKey p i g' ∧ MidV p i g' ∧ E (halfN (g' 130) p i l) (halfIdx i) g'

end

/-- **The half's relinks** from child `J` on (`uj0` to `uk4`): the other part in memory, `insP` of the half with
its children from `J` on to relink; the middle key and value; the state's facts `E` on `insP` of the half. -/
abbrev CHLink (J : Nat) (E : HFacts) : SpC := fun p i cx l kup r g' d =>
  NodeAt d ((g' 103).toNat + 1) (otherPar cx i) (otherN (g' 130) p i l) ∧
    LinkAt d (g' 103).toNat (halfPar cx i) (insP (halfN (g' 130) p i l) (halfIdx i) l kup r) J ∧
    halfIdx i + 1 ≤ J ∧ MidKey p i g' ∧ MidV p i g' ∧
    E (insP (halfN (g' 130) p i l) (halfIdx i) l kup r) (halfIdx i) g'

/-- The ghosts the half's states read but their facts': `PSp`'s, the side (131), the middle key and value. -/
def BaseG (j : Nat) : Prop := SpG j ∨ j = 131 ∨ j = 134 ∨ j = 137 ∨ j = 140 ∨ j = 159 ∨ j = 160 ∨ j = 161

theorem midKey_congr {p : Node} {i : Nat} {g' g'' : Nat → BitVec 64} (h : MidKey p i g')
    (hg : ∀ j, BaseG j → g'' j = g' j) : MidKey p i g'' := by
  obtain ⟨hm, e137, e134, e140⟩ := h
  exact ⟨hm, by rw [hg 137 (by unfold BaseG SpG UpG; omega)]; exact e137,
    by rw [hg 134 (by unfold BaseG SpG UpG; omega)]; exact e134,
        by rw [hg 140 (by unfold BaseG SpG UpG; omega)]; exact e140⟩

theorem midV_congr {p : Node} {i : Nat} {g' g'' : Nat → BitVec 64} (h : MidV p i g')
    (hg : ∀ j, BaseG j → g'' j = g' j) : MidV p i g'' := by
  obtain ⟨hm, hv⟩ := h
  refine ⟨hm, ?_⟩
  rw [hg 159 (by unfold BaseG SpG UpG; omega), hg 160 (by unfold BaseG SpG UpG; omega),
    hg 161 (by unfold BaseG SpG UpG; omega)]
  exact hv

/-- **The half's slots from the node**: none moved, nothing written. -/
theorem halfAt_of {d : DataMem} {h : Nat} {par : Option (BitVec 64 × Nat)} {H : Node} (hn : NodeAt d (h + 1) par H)
    (j : Nat) (kup : KV) : HalfAt d H j par kup false false false false false := by
  obtain ⟨a, ks, es⟩ := H
  have hpar := nodeAt_par hn
  have hg := gap_node hn j
  rw [NodeAt.eq_def] at hn
  obtain ⟨-, hlen, -, -, -, hpos⟩ := hn
  refine ⟨hg, fun k hk => ?_, hlen, hpar, fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
  rw [slot_false]
  exact ((hpos (by omega)).2 k hk).1

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {f g : FormRs} {tf tg : Option Node}
  {m0 : MachineData}

/-- **The key going up's and `r`'s bytes** while the parent splits: off the stack, the new node and the parent's own
bytes and children. -/
theorem kr_off (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : 368 ≤ S) {hl : Nat} {p : Node} {i : Nat}
    {cx : Path} {l : Node} {kup : KV} {r : Node} {b : BitVec 64} {g' : Nat → BitVec 64} {d1 : MachineData}
    (hU : Up rt S σ0 m0 f g tf tg hl ((p, i) :: cx) l kup r [(b, 640)] g' d1) {q : BitVec 64}
    (hq : InRegions (kup.1.block 8 ++ r.blocks) q) :
    ¬(scratchRet m0 S q ∨ InRange b 640 q ∨ OwnKids (p.setEdge i l) q) := by
  obtain ⟨σ, bl, hWM, hk0, hbo, hbl, -⟩ := up_insP_ws hpre hU
  obtain ⟨hie, hel, -⟩ := up_head hU
  have hP := insP_parts hel hie l kup r
  have hpw := (hP.pairwise_iff fun h => apart_symm h).mp (List.pairwise_append.mp hbo.1).1
  have hin : ∀ x ∈ (p.setEdge i l).blocks ++ (kup.1.block 8 ++ r.blocks), x ∈ (insP p i l kup r).blocks :=
    fun x hx => hP.mem_iff.mpr hx
  have hsz : Node.size (p.setEdge i l).edges = 640 := by
    obtain ⟨a, ks, es⟩ := p
    exact size_ne fun h0 => by
      have := congrArg List.length h0
      simp only [Node.setEdge, Node.edges, List.length_set, List.length_nil] at this
      simp only [Node.edges] at hie
      omega
  obtain ⟨x, hx, hxr⟩ := hq
  have hxI : x ∈ (insP p i l kup r).blocks := hin x (List.mem_append_right _ hx)
  rintro (h | h | h)
  · exact (worldM_byte hpre hS hk0 hWM (.inr ⟨x, hbl x (List.mem_append_left _ hxI), hxr⟩)).2.2 h
  · exact not_apart_of hxr h (hbo.2 x (List.mem_append_left _ hxI))
      (hbo.2 _ (List.mem_append_right _ (List.mem_singleton_self _)))
      ((List.pairwise_append.mp hbo.1).2.2 x hxI (b, 640) (List.mem_singleton_self _))
  · exact apart_bytes hpw (fun y hy => hbo.2 y (List.mem_append_left _ (hin y hy))) (ownKids_in hsz h) ⟨x, hx, hxr⟩

/-- **`r` kept** while the parent splits. -/
theorem r_kept (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : 368 ≤ S) {hl : Nat} {p : Node} {i : Nat}
    {cx : Path} {l : Node} {kup : KV} {r : Node} {b : BitVec 64} {g' : Nat → BitVec 64} {d1 : MachineData}
    {d : DataMem} (hU : Up rt S σ0 m0 f g tf tg hl ((p, i) :: cx) l kup r [(b, 640)] g' d1)
    (hs : SameOutside d1.dmem d (fun q => scratchRet m0 S q ∨ InRange b 640 q ∨ OwnKids (p.setEdge i l) q ∨
      (false = true ∧ InRegions r.blocks q))) :
    NodeAt d hl none r := by
  obtain ⟨-, -, -, -, -, -, hnr⟩ := up_insP_ws hpre hU
  refine Clone.nodeAt_congr _ hnr fun q hq => hs q fun hr => ?_
  have hq' : InRegions (kup.1.block 8 ++ r.blocks) q := by
    obtain ⟨x, hx, hxr⟩ := not_not.mp hq; exact ⟨x, List.mem_append_right _ hx, hxr⟩
  rcases hr with h | h | h | ⟨h, -⟩
  · exact kr_off hpre hS hU hq' (.inl h)
  · exact kr_off hpre hS hU hq' (.inr (.inl h))
  · exact kr_off hpre hS hU hq' (.inr (.inr h))
  · cases h

/-- **The key going up kept** while the parent splits. -/
theorem kup_kept (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : 368 ≤ S) {hl : Nat} {p : Node} {i : Nat}
    {cx : Path} {l : Node} {kup : KV} {r : Node} {b : BitVec 64} {g' : Nat → BitVec 64} {d1 : MachineData}
    {d : DataMem} (hU : Up rt S σ0 m0 f g tf tg hl ((p, i) :: cx) l kup r [(b, 640)] g' d1) {half : Bool}
    (hs : SameOutside d1.dmem d (fun q => scratchRet m0 S q ∨ InRange b 640 q ∨ OwnKids (p.setEdge i l) q ∨
      (half = true ∧ InRegions r.blocks q))) :
    KeyBuf d kup := by
  obtain ⟨σ, bl, -, -, hbo, -, -⟩ := up_insP_ws hpre hU
  obtain ⟨hie, hel, -⟩ := up_head hU
  have hP := insP_parts hel hie l kup r
  have hpw := (hP.pairwise_iff fun h => apart_symm h).mp (List.pairwise_append.mp hbo.1).1
  have hnw : ∀ y ∈ kup.1.block 8 ++ r.blocks, NoWrap y.1 y.2 := fun y hy =>
    hbo.2 y (List.mem_append_left _ (hP.mem_iff.mpr (List.mem_append_right _ hy)))
  have hkr := (List.pairwise_append.mp hpw).2.1
  obtain ⟨k1, k2, k3, k4, k5⟩ := up_keyBuf hU
  refine ⟨k1, k2, k3, k4, fun j hj => Clone.usizeAt_congr hs (k5 j hj) fun t ht hr => ?_⟩
  have hq : InRegions (kup.1.block 8) (off kup.1.ptr (8 * j) + BitVec.ofNat 64 t) :=
    keyBuf_in k1 (by rw [off, addr_add]; exact Clone.inRange_add (by omega))
  have hq' : InRegions (kup.1.block 8 ++ r.blocks) (off kup.1.ptr (8 * j) + BitVec.ofNat 64 t) := by
    obtain ⟨x, hx, hxr⟩ := hq; exact ⟨x, List.mem_append_left _ hx, hxr⟩
  rcases hr with h | h | h | ⟨-, h⟩
  · exact kr_off hpre hS hU hq' (.inl h)
  · exact kr_off hpre hS hU hq' (.inr (.inl h))
  · exact kr_off hpre hS hU hq' (.inr (.inr h))
  · exact apart_bytes hkr hnw hq h

/-- **The half's state from the new node's relinks**, all done: the other part and the half in memory, no slot
moved. -/
theorem chalf_init (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : 368 ≤ S) {K : Nat}
    {E : Node → Nat → Node → (Nat → BitVec 64) → Prop} {g' g'' : Nat → BitVec 64} {d d' : MachineData}
    (hP : PSp rt S σ0 m0 f g tf tg false (CNew K E) g' d) (hK : ∀ p i l, E p i l g' → K = 11 - midOld i)
    (hg : ∀ j, NewG j → g'' j = g' j) (h159 : g'' 159 = g' 143) (h160 : g'' 160 = g' 144)
    (h161 : g'' 161 = g' 145) {E' : HFacts}
    (hE : ∀ p i cx l kup r, CNew K E p i cx l kup r g' d.dmem → SplitI i g' → g' 100 = p.addr →
      p.keys.length = 11 → p.edges.length = 12 → i ≤ 11 → E' (halfN (g' 130) p i l) (halfIdx i) g'')
    (hd : d'.dmem = d.dmem) (hdf : d'.df = d.df) :
    PSp rt S σ0 m0 f g tf tg false (CHalf m0 S false false false false false E') g'' d' := by
  obtain ⟨h130, p, i, cx, l, kup, r, d1, hU, g100, g101, g102, hK', hlen, g111, hSI, hk1, hdf1, hs1, hCC⟩ := hP
  obtain ⟨hie, hel, -⟩ := up_head hU
  have he12 : p.edges.length = 12 := by omega
  have hE' := hE p i cx l kup r hCC hSI g100 hlen he12 (by omega)
  obtain ⟨hL, hLk, hMK, ⟨hm', hv⟩, -, hRl, hEp⟩ := hCC
  rw [hK p i l hEp, ← hRl] at hLk
  have hRn : NodeAt d.dmem ((g' 103).toNat + 1) none (hR0 (g' 130) p i l) := link_done hLk
  have hr := r_kept hpre hS hU hs1
  have e103 : g'' 103 = g' 103 := hg 103 (by unfold NewG SpG UpG; omega)
  have e130 : g'' 130 = g' 130 := hg 130 (by unfold NewG SpG UpG; omega)
  refine psp_of hpre hS hU (fun j hj => hg j (.inl hj)) (by rw [hg 131 (by unfold NewG SpG UpG; omega)]) h130
    ⟨g100, g101, g102, hK', hlen, g111, hSI⟩ (by rw [hd]; exact hk1) (by rw [hdf]; exact hdf1) (by rw [hd]; exact hs1)
    ?_
  obtain ⟨hm, e137, e134, e140⟩ := hMK
  have hhalf : NodeAt d.dmem ((g' 103).toNat + 1) (halfPar cx i) (halfN (g' 130) p i l) := by
    by_cases h5 : i ≤ 5
    · simp only [halfN, halfPar, h5, ite_true]; exact hL
    · simp only [halfN, halfPar, h5, ite_false]; exact hRn
  have hoth : NodeAt d.dmem ((g' 103).toNat + 1) (otherPar cx i) (otherN (g' 130) p i l) := by
    by_cases h5 : i ≤ 5
    · simp only [otherN, otherPar, h5, ite_true]; exact hRn
    · simp only [otherN, otherPar, h5, ite_false]; exact hL
  rw [hd]
  show NodeAt d.dmem ((g'' 103).toNat + 1) (otherPar cx i) (otherN (g'' 130) p i l) ∧ _
  rw [e103, e130]
  exact ⟨hoth, ⟨d.dmem, hhalf, hr, fun _ h => h, fun _ _ => rfl⟩, halfAt_of hhalf _ kup,
    ⟨hm, by rw [hg 137 (by unfold NewG SpG UpG; omega)]; exact e137,
        by rw [hg 134 (by unfold NewG SpG UpG; omega)]; exact e134,
      by rw [hg 140 (by unfold NewG SpG UpG; omega)]; exact e140⟩, ⟨hm', by rw [h159, h160, h161]; exact hv⟩, hE'⟩

omit [Host] in
/-- **A key's buffer of an internal node**: off its 640 bytes, one of its blocks. -/
theorem key_blk (Q : Node) (hok : BlocksOk Q.blocks) (hsz : Node.size Q.edges = 640) {kv : KV} (hkv : kv ∈ Q.keys)
    (hc : kv.1.cap ≠ 0) {q : BitVec 64} (hr : InRange kv.1.ptr (8 * kv.1.cap) q) :
    ¬InRange Q.addr 640 q ∧ (kv.1.ptr, 8 * kv.1.cap) ∈ Q.blocks := by
  obtain ⟨a, ks, es⟩ := Q
  replace hsz : Node.size es = 640 := hsz
  have hb : (kv.1.ptr, 8 * kv.1.cap) ∈ ks.flatMap (·.1.block 8) :=
    List.mem_flatMap.mpr ⟨kv, hkv, by simp [Buf.block, hc]⟩
  refine ⟨fun h => Clone.rest_not_node hok ⟨_, List.mem_append_left _ hb, hr⟩ (by rw [hsz]; exact h), ?_⟩
  rw [Clone.blocks_mk]; exact List.mem_cons_of_mem _ (List.mem_append_left _ hb)

omit [Host] in
/-- **Child `J` of a node relinked**, `link_step` for any node. -/
theorem link_step' {d d' : DataMem} {h : Nat} {par : Option (BitVec 64 × Nat)} (Q : Node) {J : Nat}
    (hL : LinkAt d h par Q J) (hbo : BlocksOk Q.blocks) (hJ : J < Q.edges.length)
    (hp : UsizeAt d' Q.edges[J].addr Q.addr.toNat) (hjw : WordAt d' (off Q.edges[J].addr 536) 2 J)
    {R : BitVec 64 → Prop} (hs : SameOutside d d' R)
    (hR : ∀ q, R q → ¬InRegions Q.blocks q ∨ InW Q.edges[J].addr [(0, 8), (536, 2)] q) :
    LinkAt d' h par Q (J + 1) := by
  obtain ⟨a, ks, es⟩ := Q
  exact link_step hL hbo hJ hp hjw hs hR

/-- **The half's side facts**: its shape, its 640 bytes mapped and off the stack, its keys' buffers and the key going
up's off its 640 bytes and the stack, the key going up in its buffer. -/
def HSide (d : DataMem) (H : Node) (j : Nat) (kup : KV) : Prop :=
  H.keys.length ≤ 6 ∧ j ≤ H.keys.length ∧ H.edges.length = H.keys.length + 1 ∧ NoWrap H.addr 640 ∧
    (∀ q, InRange H.addr 640 q → (d.get? q).isSome ∧ ¬scratchRet m0 S q) ∧
    (∀ q, InBufs H.keys q → ¬InRange H.addr 640 q ∧ ¬scratchRet m0 S q) ∧ KeyBuf d kup ∧
    (∀ q, InRange kup.1.ptr (8 * kup.2.1.length) q → ¬InRange H.addr 640 q ∧ ¬scratchRet m0 S q)

/-- **The half's side facts in the climb**, from the half's keys at their slots: its side facts (`HSide`); its
640 bytes and the stack off the other part's blocks; its 640 bytes the new node's or the parent's; `insP` of it
apart and off the stack. -/
theorem half_side (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : 368 ≤ S) {hl : Nat} {p : Node} {i : Nat}
    {cx : Path} {l : Node} {kup : KV} {r : Node} {b : BitVec 64} {g' : Nat → BitVec 64} {d1 d : MachineData}
    {mk mv : Bool} (hU : Up rt S σ0 m0 f g tf tg hl ((p, i) :: cx) l kup r [(b, 640)] g' d1)
    (hlen : p.keys.length = 11) (hk1 : Kept d1.dmem d.dmem) (hdf1 : d.df = false) {half : Bool}
    (hs1 : SameOutside d1.dmem d.dmem (fun q => scratchRet m0 S q ∨ InRange b 640 q ∨ OwnKids (p.setEdge i l) q ∨
      (half = true ∧ InRegions r.blocks q)))
    (hgap : Gap d.dmem (halfN b p i l).addr (halfN b p i l).keys (halfIdx i) mk mv) :
    HSide (m0 := m0) (S := S) d.dmem (halfN b p i l) (halfIdx i) kup ∧
      (∀ q, scratchRet m0 S q ∨ InRange (halfN b p i l).addr 640 q → ¬InRegions (otherN b p i l).blocks q) ∧
      (∀ q, InRange (halfN b p i l).addr 640 q → InRange b 640 q ∨ OwnKids (p.setEdge i l) q) ∧
      BlocksOk (insP (halfN b p i l) (halfIdx i) l kup r).blocks ∧
      (∀ q, scratchRet m0 S q → ¬InRegions (insP (halfN b p i l) (halfIdx i) l kup r).blocks q) := by
  obtain ⟨σ, bl, hWM, hk0, hpb, hbb, -, hnwp, hnwb, hbl, hbo⟩ := psp_world hpre hS hU hk1 hdf1 hs1
  obtain ⟨hie, hel, -⟩ := up_head hU
  have he12 : p.edges.length = 12 := by omega
  have hi11 : i ≤ 11 := by omega
  obtain ⟨hPok, -, hPO, hPbl, -⟩ := half_parts hel hie hlen hbo (b := b) (kup := kup) (r := r) (l := l)
  obtain ⟨hHa, hHk, hHe, hjL, hHl⟩ := half_shape hlen he12 hi11 b l
  have hH6 := half_len hlen he12 hi11 b l
  set H := halfN b p i l with hHdef
  set j := halfIdx i with hjdef
  have hjE : j < H.edges.length := by omega
  have hPsz := insP_size hjE l kup r
  have hw : ∀ x ∈ (insP H j l kup r).blocks, x ∈ bl := fun x hx =>
    (List.mem_append.mp (hPbl x (List.mem_append_left _ hx))).elim (hbl x) fun h => (List.mem_singleton.mp h) ▸ hbb
  have hwO : ∀ x ∈ (otherN b p i l).blocks, x ∈ bl := fun x hx =>
    (List.mem_append.mp (hPbl x (List.mem_append_right _ hx))).elim (hbl x) fun h => (List.mem_singleton.mp h) ▸ hbb
  have hHbl : (H.addr, 640) ∈ bl := by
    rw [hHa]; split
    · exact hpb
    · exact hbb
  have hnwH : NoWrap H.addr 640 := by
    rw [hHa]; split
    · exact hnwp
    · exact hnwb
  -- a key of `insP` of the half: its buffer off the half's 640 bytes and the stack
  have hkeyP : ∀ kv ∈ (insP H j l kup r).keys, ∀ q, InRange kv.1.ptr (8 * kv.2.1.length) q →
      kv.2.1.length ≤ kv.1.cap → ¬InRange H.addr 640 q ∧ ¬scratchRet m0 S q := by
    intro kv hkv q hq hcap
    have hc : kv.1.cap ≠ 0 := by unfold InRange at hq; omega
    have hr' : InRange kv.1.ptr (8 * kv.1.cap) q := by unfold InRange at hq ⊢; omega
    have hQ := key_blk (insP H j l kup r) hPok hPsz hkv hc hr'
    exact ⟨hQ.1, (worldM_byte hpre hS hk0 hWM (.inr ⟨_, hw _ hQ.2, hr'⟩)).2.2⟩
  have hkupB := kup_kept hpre hS hU hs1
  have hmemP : ∀ kv ∈ H.keys, kv ∈ (insP H j l kup r).keys := fun kv hkv => (List.mem_insertIdx hjL).mpr (.inr hkv)
  have hpa : (p.setEdge i l).addr = p.addr := by obtain ⟨a, ks, es⟩ := p; rfl
  refine ⟨⟨hH6, hjL, hHe, hnwH, fun q hq => ?_, fun q ⟨k, hk', hq⟩ => ?_, hkupB, fun q hq => ?_⟩,
    fun q hq ⟨x, hx, hxr⟩ => ?_, fun q hq => ?_, hPok,
    fun q h ⟨x, hx, hxr⟩ => (worldM_byte hpre hS hk0 hWM (.inr ⟨x, hw x hx, hxr⟩)).2.2 h⟩
  · have := worldM_byte hpre hS hk0 hWM (.inr ⟨_, hHbl, hq⟩)
    exact ⟨this.1, this.2.2⟩
  · have hcap : H.keys[k].2.1.length ≤ H.keys[k].1.cap := ((hgap k hk').1).1.2.2.2.1
    exact hkeyP _ (hmemP _ (List.getElem_mem hk')) q hq hcap
  · exact hkeyP kup ((List.mem_insertIdx hjL).mpr (.inl rfl)) q hq hkupB.1
  · rcases hq with h | h
    · exact (worldM_byte hpre hS hk0 hWM (.inr ⟨x, hwO x hx, hxr⟩)).2.2 h
    · exact hPO q (insP_own hjE h) ⟨x, hx, hxr⟩
  · rw [hHa] at hq
    split at hq
    · exact .inr (.inl (by rw [hpa]; exact hq))
    · exact .inl hq

/-- **A step of the half's insertion**: memory changed on the stack and in the half's 640 bytes, the half's slots
as the caller has them (`hH`, from the side facts and the slots before), the facts `E` to `E'`. -/
theorem chalf_step (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : 368 ≤ S)
    {mk mv me kh kv mk' mv' me' kh' kv' : Bool} {E E' : HFacts} {g' g'' : Nat → BitVec 64} {d d' : MachineData}
    (hP : PSp rt S σ0 m0 f g tf tg false (CHalf m0 S mk mv me kh kv E) g' d) (hk : Kept d.dmem d'.dmem)
    (hdf : d'.df = false) {R : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem R)
    (hR : ∀ H j, E H j g' → ∀ q, R q → scratchRet m0 S q ∨ InRange H.addr 640 q)
    (hH : ∀ H j par kup, E H j g' → UpKey kup g' → HSide (S := S) (m0 := m0) d.dmem H j kup →
      HalfAt d.dmem H j par kup mk mv me kh kv → HalfAt d'.dmem H j par kup mk' mv' me' kh' kv')
    (hg : ∀ j, BaseG j → g'' j = g' j) (hE : ∀ H j, E H j g' → E' H j g'') :
    PSp rt S σ0 m0 f g tf tg false (CHalf m0 S mk' mv' me' kh' kv' E') g'' d' := by
  obtain ⟨h130, p, i, cx, l, kup, r, d1, hU, g100, g101, g102, hK, hlen, g111, hSI, hk1, hdf1, hs1, hO,
    ⟨d2, hH2, hr2, hk2, hs2⟩, hHA, hMK, hMV, hE0⟩ := hP
  obtain ⟨hside, hoff, hfr, -, -⟩ := half_side hpre hS hU hlen hk1 hdf1 hs1 hHA.1
  have hHA' := hH _ _ (halfPar cx i) kup hE0 hK hside hHA
  -- the other part: off the half's 640 bytes and the stack
  have hO' : NodeAt d'.dmem ((g' 103).toNat + 1) (otherPar cx i) (otherN (g' 130) p i l) :=
    Clone.nodeAt_congr _ hO fun q hq => hs q fun hr => hoff q (hR _ _ hE0 q hr) (not_not.mp hq)
  have e103 : g'' 103 = g' 103 := hg 103 (by unfold BaseG SpG UpG; omega)
  have e130 : g'' 130 = g' 130 := hg 130 (by unfold BaseG SpG UpG; omega)
  refine psp_of hpre hS hU (fun j hj => hg j (.inl hj)) (by rw [hg 131 (by unfold BaseG SpG UpG; omega)]) h130
    ⟨g100, g101, g102, hK, hlen, g111, hSI⟩ (hk1.trans hk) hdf ((hs1.trans hs).mono fun q hq => ?_) ?_
  · rcases hq with h | h
    · exact h
    · rcases hR _ _ hE0 q h with h' | h'
      · exact .inl h'
      · exact .inr ((hfr q h').elim .inl fun h => .inr (.inl h))
  · show NodeAt d'.dmem ((g'' 103).toNat + 1) (otherPar cx i) (otherN (g'' 130) p i l) ∧ _
    rw [e103, e130]
    exact ⟨hO', ⟨d2, hH2, hr2, hk2.trans hk, (hs2.trans hs).mono fun q hq => hq.elim id (hR _ _ hE0 q)⟩, hHA',
      midKey_congr hMK hg, midV_congr hMV hg, hE _ _ hE0⟩

/-- A block of the world is not at `0`. -/
theorem worldM_blk_ne {σ : RtState} {bl : List (BitVec 64 × Nat)} {d : MachineData}
    (hW : WorldM rt σ0 m0 tf σ bl d) {b : BitVec 64 × Nat} (hb : b ∈ bl) : b.1 ≠ 0 := by
  obtain ⟨⟨⟨-, ⟨-, -, hmap⟩, -⟩, -⟩, -, ⟨r, -, hl⟩, -, -⟩ := hW
  exact (hmap _ (hl.symm.mem_iff.mp (List.mem_append_left _ hb))).2.2.1

/-- **The climb's height below a parent** fits a word with one more. -/
theorem up_height (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : 368 ≤ S) {hl : Nat} {p : Node} {i : Nat}
    {cx : Path} {l : Node} {kup : KV} {r : Node} {ws : List (BitVec 64 × Nat)} {g' : Nat → BitVec 64}
    {d : MachineData} (hU : Up rt S σ0 m0 f g tf tg hl ((p, i) :: cx) l kup r ws g' d) : hl + 1 < 2 ^ 64 := by
  have := (up_self hpre hS hU).1.1
  simp only [List.length_cons] at this
  omega

/-- **The half's child `J` relinked**: its parent link (the half, `J`) written, memory changed only there and on the
stack. -/
theorem hlink_relink (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : 368 ≤ S) {J : Nat} {E E' : HFacts}
    {g' : Nat → BitVec 64} {d : MachineData} (hP : PSp rt S σ0 m0 f g tf tg true (CHLink J E) g' d)
    {cA : BitVec 64} (hC : ∀ P j, E P j g' → ∃ h : J < P.edges.length, cA = P.edges[J].addr)
    {d' : MachineData} (hk : Kept d.dmem d'.dmem) (hdf : d'.df = false) {R : BitVec 64 → Prop}
    (hs : SameOutside d.dmem d'.dmem R) (hR : ∀ q, R q → scratchRet m0 S q ∨ InW cA [(0, 8), (536, 2)] q)
    (hp : ∀ P j, E P j g' → UsizeAt d'.dmem cA P.addr.toNat) (hj : WordAt d'.dmem (off cA 536) 2 J)
    {g'' : Nat → BitVec 64} (hg : ∀ j, BaseG j → g'' j = g' j) (hE : ∀ P j, E P j g' → E' P j g'') :
    PSp rt S σ0 m0 f g tf tg true (CHLink (J + 1) E') g'' d' := by
  obtain ⟨h130, p, i, cx, l, kup, r, d1, hU, g100, g101, g102, hK, hlen, g111, hSI, hk1, hdf1, hs1, hO, hL, hJ1,
    hMK, hMV, hE0⟩ := hP
  obtain ⟨σ, bl, hWM, hk0, -, hbb, -, -, -, hbl, hbo⟩ := psp_world hpre hS hU hk1 hdf1 hs1
  obtain ⟨hie, hel, -⟩ := up_head hU
  obtain ⟨hPok, -, hPO, hPbl, hPch⟩ := half_parts hel hie hlen hbo
  have hw : ∀ x ∈ (insP (halfN (g' 130) p i l) (halfIdx i) l kup r).blocks ++ (otherN (g' 130) p i l).blocks,
      x ∈ bl := fun x hx => (List.mem_append.mp (hPbl x hx)).elim (hbl x)
        fun h => (List.mem_singleton.mp h) ▸ hbb
  have hscr : ∀ q, scratchRet m0 S q → ∀ x ∈ (insP (halfN (g' 130) p i l) (halfIdx i) l kup r).blocks ++
      (otherN (g' 130) p i l).blocks, ¬InRange x.1 x.2 q := fun q h x hx hr =>
    (worldM_byte hpre hS hk0 hWM (.inr ⟨x, hw x hx, hr⟩)).2.2 h
  have hpa := hp _ _ hE0
  obtain ⟨hJl, rfl⟩ := hC _ _ hE0
  have hnwc := hPok.2 _ (child_blk hJl)
  have hinW : ∀ q, InW (insP (halfN (g' 130) p i l) (halfIdx i) l kup r).edges[J].addr [(0, 8), (536, 2)] q →
      InRegions (insP (halfN (g' 130) p i l) (halfIdx i) l kup r).edges[J].blocks q := fun q hq =>
    inW_child hnwc hq
  have hscrP : ∀ q, scratchRet m0 S q → ¬InRegions (insP (halfN (g' 130) p i l) (halfIdx i) l kup r).blocks q :=
    fun q h ⟨x, hx, hr⟩ => hscr q h x (List.mem_append_left _ hx) hr
  have hL' : LinkAt d'.dmem (g' 103).toNat (halfPar cx i) (insP (halfN (g' 130) p i l) (halfIdx i) l kup r)
      (J + 1) :=
    link_step' _ hL hPok hJl hpa hj hs fun q hq => (hR q hq).imp (hscrP q) id
  have hO' : NodeAt d'.dmem ((g' 103).toNat + 1) (otherPar cx i) (otherN (g' 130) p i l) :=
    Clone.nodeAt_congr _ hO fun q hq => hs q fun hr => by
      obtain ⟨x, hx, hxr⟩ := not_not.mp hq
      rcases hR q hr with h | h
      · exact hscr q h x (List.mem_append_right _ hx) hxr
      · exact hPO q (Clone.inRegions_child hJl (hinW q h)) ⟨x, hx, hxr⟩
  have e103 : g'' 103 = g' 103 := hg 103 (by unfold BaseG SpG UpG; omega)
  have e130 : g'' 130 = g' 130 := hg 130 (by unfold BaseG SpG UpG; omega)
  refine psp_of hpre hS hU (fun j hj => hg j (.inl hj)) (by rw [hg 131 (by unfold BaseG SpG UpG; omega)]) h130
    ⟨g100, g101, g102, hK, hlen, g111, hSI⟩ (hk1.trans hk) hdf ((hs1.trans hs).mono fun q hq => ?_) ?_
  · rcases hq with h | h
    · exact h
    · rcases hR q h with h' | h'
      · exact .inl h'
      · obtain ⟨x, hx, hxr⟩ := hinW q h'
        rcases hPch _ (List.getElem_mem hJl) with hc | hc
        · exact .inr (.inr (.inl (.inr ⟨x, List.mem_flatten.mpr ⟨_, List.mem_map_of_mem hc, hx⟩, hxr⟩)))
        · exact .inr (.inr (.inr ⟨rfl, by rw [← hc]; exact ⟨x, hx, hxr⟩⟩))
  · show NodeAt d'.dmem ((g'' 103).toNat + 1) (otherPar cx i) (otherN (g'' 130) p i l) ∧ _
    rw [e103, e130]
    exact ⟨hO', hL', by omega, midKey_congr hMK hg, midV_congr hMV hg, hE _ _ hE0⟩

/-- **The half's relinks done**: `insP`'s halves in memory, so the climb one level up with the middle key; the
parent's parent link. -/
theorem hlink_done (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : 368 ≤ S) {J : Nat} {E : HFacts}
    {g' : Nat → BitVec 64} {d : MachineData} (hP : PSp rt S σ0 m0 f g tf tg true (CHLink J E) g' d)
    (hJ : ∀ P j, E P j g' → J = P.edges.length) {g'' : Nat → BitVec 64} (hg : ∀ j, UpG j → g'' j = g' j) :
    ∃ p i cx l kup r, Up rt S σ0 m0 f g tf tg ((g' 103).toNat + 1) cx (splitLeft p i l kup r)
      (splitKey p i l kup r) (splitRight (g' 130) p i l kup r) [] g'' d ∧
      (splitLeft p i l kup r).addr = g' 100 ∧ (splitRight (g' 130) p i l kup r).addr = g' 130 ∧
      (∃ h : midOld i < p.keys.length, splitKey p i l kup r = p.keys[midOld i]) ∧ MidKey p i g' ∧ MidV p i g' ∧
      (g' 103).toNat + 1 < 2 ^ 64 ∧
      ((cx = [] ∧ UsizeAt d.dmem (g' 100) 0) ∨
        ∃ pp ii cx', cx = (pp, ii) :: cx' ∧ UsizeAt d.dmem (g' 100) pp.addr.toNat ∧ pp.addr ≠ 0) := by
  obtain ⟨h130, p, i, cx, l, kup, r, d1, hU, g100, g101, g102, hK, hlen, g111, hSI, hk1, hdf1, hs1, hO, hL, hJ1,
    hMK, hMV, hE0⟩ := hP
  obtain ⟨hie, hel, -⟩ := up_head hU
  have he12 : p.edges.length = 12 := by omega
  have hi11 : i ≤ 11 := by omega
  obtain ⟨hPs, hOs⟩ := half_split hlen he12 hi11 l kup r (g' 130)
  rw [hJ _ _ hE0] at hL
  have hPn : NodeAt d.dmem ((g' 103).toNat + 1) (halfPar cx i)
      (insP (halfN (g' 130) p i l) (halfIdx i) l kup r) := link_done hL
  have hLn : NodeAt d.dmem ((g' 103).toNat + 1) (parOf cx) (splitLeft p i l kup r) := by
    by_cases h5 : i ≤ 5
    · rw [hPs] at hPn; simpa [h5, halfPar] using hPn
    · rw [hOs] at hO; simpa [h5, otherPar] using hO
  have hRn : NodeAt d.dmem ((g' 103).toNat + 1) none (splitRight (g' 130) p i l kup r) := by
    by_cases h5 : i ≤ 5
    · rw [hOs] at hO; simpa [h5, otherPar] using hO
    · rw [hPs] at hPn; simpa [h5, halfPar] using hPn
  have hUp := split_up hpre hS hU hlen hk1 hdf1 (hs1.mono fun q hq => by
    rcases hq with h | h | h | ⟨-, h⟩
    · exact .inl h
    · exact .inr (split_frame hel hie hlen (.inr (.inl h)))
    · exact .inr (split_frame hel hie hlen (.inl h))
    · exact .inr (split_frame hel hie hlen (.inr (.inr h)))) hLn hRn hg
  have hLa : (splitLeft p i l kup r).addr = g' 100 := g100.symm
  have hkey := (split_halves hlen he12 hi11 l kup r (g' 130)).2.2
  have hmb := midOld_bounds i
  have hpar := nodeAt_par (par := parOf cx) (a := p.addr) (by unfold splitLeft at hLn; exact hLn)
  rw [← g100] at hpar
  obtain ⟨σ, bl, hWM, -, -, -, hctx⟩ := up_worldM hU
  refine ⟨p, i, cx, l, kup, r, hUp, hLa, rfl, ⟨by omega, by
    rw [hkey, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]⟩, hMK, hMV,
    up_height hpre hS hU, ?_⟩
  rcases hcx : cx with _ | ⟨⟨pp, ii⟩, cx'⟩
  · rw [hcx] at hpar; exact .inl ⟨rfl, hpar⟩
  · rw [hcx] at hpar
    exact .inr ⟨pp, ii, cx', rfl, hpar.1, worldM_blk_ne hWM
      (hctx (pp, ii) (List.mem_cons_of_mem _ (by rw [hcx]; exact List.mem_cons_self)))⟩

end

end

end ProverAsm.Bus.X64.LayoutTables.AddScaled
