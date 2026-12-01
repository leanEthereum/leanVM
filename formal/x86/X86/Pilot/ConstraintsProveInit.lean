module

public import X86.Pilot.ConstraintsProveMax
public import X86.Pilot.ConstraintsProveKit2
import all X86.Pilot.ConstraintsProveWalksA
public meta import X86.Code.F.Constraints_prove_cc680035
public meta import X86.Sym

/-!
# `constraints::prove`: the tables' loop (`InitOk`)

Walk `w54`: table `i` (region 2, 72 bytes of the tables' block at `tp + 72 i`) written from air `i` (region 1, its 88
bytes): no state (`-1`), the air's address, its columns' slice and `tau`, the weight one; RAX and R14 moved on; to 54
while RAX misses `72 nA`, else to 71 with the count in RAX and `n` in RBX.
-/

namespace X86.Pilot.ConstraintsProveInit

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.ADCallees
open X86.Pilot.StackOpenModel X86.Pilot.ConstraintsProveModel X86.Pilot.ConstraintsProveDefs
open X86.Pilot.ConstraintsProveCuts X86.Pilot.ConstraintsProveSteps X86.Pilot.ConstraintsProveKit
open X86.Pilot.ConstraintsProveMax X86.Pilot.ConstraintsProveWalksA X86.Code.F.Constraints_prove_cc680035
open X86.Pilot.StackOpenDefs (at')

@[expose] public section

/-- Parts of apart ranges are apart. -/
theorem Apart.sub {a b a' b' : BitVec 64} {n k n' k' : Nat} (h : Apart a n b k) (h1 : a.toNat ≤ a'.toNat)
    (h2 : a'.toNat + n' ≤ a.toNat + n) (h3 : b.toNat ≤ b'.toNat) (h4 : b'.toNat + k' ≤ b.toNat + k) :
    Apart a' n' b' k' := by
  unfold Apart
  rcases h with h' | h' <;> omega

theorem addB (x y : BitVec 64) : BinOp.apply .add .W64 x y = x + y := by
  simp only [BinOp.apply, low_W64, ext_W64]

theorem addNN (a b : Nat) :
    BinOp.apply .add .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = BitVec.ofNat 64 (a + b) := by
  rw [addB, BitVec.ofNat_add]

theorem at_at (a : BitVec 64) (o o' : Nat) : at' (at' a o) o' = at' a (o + o') := by
  simp only [at', BitVec.add_assoc, ← BitVec.ofNat_add]

/-- **A table without a state, through writes missing its 72 bytes.** -/
theorem tabAt_keep {d0 d d' : DataMem} {p a : BitVec 64} {t : Tab} {rows : Nat} (h : TabAt d0 d p a t rows)
    (hs : t.state = none) {X : BitVec 64 → Prop} (hf : SameOutside d d' X) (hn : p.toNat + 72 ≤ 2 ^ 64)
    (hX : ∀ q, X q → q.toNat < p.toNat ∨ p.toNat + 72 ≤ q.toNat) : TabAt d0 d' p a t rows := by
  have hw : ∀ o, o + 8 ≤ 72 → word d' (at' p o) = word d (at' p o) := fun o ho =>
    keepW hf (by rw [toNat_add_ofNat _ _ (by omega)]; omega) fun q hq => by
      rw [toNat_add_ofNat _ _ (by omega)]; have := hX q hq; omega
  have hst := h.state
  rw [hs] at hst
  refine ⟨h.air, (hw 24 (by decide)).trans h.form, ⟨(hw 32 (by decide)).trans h.cols.1,
    (hw 40 (by decide)).trans h.cols.2⟩, (hw 48 (by decide)).trans h.tau, ?_, ?_⟩
  · have e : at' p 56 + 8#64 = at' p 64 := at_at p 56 8
    have hwt := h.weight
    unfold word128 at hwt ⊢
    rw [e] at hwt ⊢
    rw [hw 64 (by decide), hw 56 (by decide)]
    exact hwt
  · have h0 := hw 0 (by decide)
    simp only [at', BitVec.add_zero] at h0
    rw [hs]
    exact h0.trans hst

section
variable [XHostV] [AllocModel]

/-- The frame's words lie in the stack. -/
theorem fa_stack {K Kc D : Nat} {m : MachineData} (hpre : Pre K Kc D m) {o : Nat} (ho : o + 8 ≤ 800) {i : Nat}
    (hi : i < 8) : InRange (W K m) (stack + K + 8) (G m + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := by
  obtain ⟨g1, g2, g3, gw, gs, gg, gr, -⟩ := geo hpre
  rw [inRange_iff (by omega), toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega),
    toNat_add_ofNat _ _ (by omega)]
  omega

/-- **The frame's words, through writes inside an owned block.** -/
theorem ws_blk {K Kc D : Nat} {m : MachineData} (hpre : Pre K Kc D m) {d d' : DataMem}
    {bs : List (BitVec 64 × Nat)} (hH : Heap K m d bs) {r : BitVec 64 × Nat} (hr : r ∈ bs)
    {ws : List (Nat × BitVec 64)} (h : WordsAt d (G m) ws) (hws : ∀ p ∈ ws, p.1 + 8 ≤ 800) {X : BitVec 64 → Prop}
    (hf : SameOutside d d' X) (hX : ∀ q, X q → InRange r.1 r.2 q) : WordsAt d' (G m) ws := by
  have hst : (W K m).toNat + (stack + K + 8) ≤ 2 ^ 64 := (hpre.wMap (Stack K m) (by simp)).2
  have hnw := (hH.map r hr).2
  unfold NoWrap at hnw
  refine h.keep hf fun p hp i hi hx => ?_
  have hq := hX _ hx
  have hs := fa_stack hpre (hws p hp) hi
  have hr0 : r.2 ≠ 0 := by intro h0; unfold InRange at hq; omega
  have hA := ConstraintsProveKit.blk_wr hH hr (w := Stack K m) (by simp [wrL]) hr0 (by show stack + K + 8 ≠ 0; omega)
  unfold Apart at hA
  rw [inRange_iff (by omega)] at hq
  rw [inRange_iff hst] at hs
  simp only [Stack] at hA
  omega

omit [XHostV] [AllocModel] in
/-- The table air `t` gives, without a state. -/
theorem tab_new (m : MachineData) {t : Nat} (ht : t < nA m) :
    (Tab.new ((airsOf m).getD t tab0.air)).air = airAt m.dmem (airA m t) := by
  simp only [Tab.new, airsOf, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range ht,
    Option.map_some, Option.getD_some]

end

end

end X86.Pilot.ConstraintsProveInit
