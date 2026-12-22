module

public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.Quicksort.Pres8
public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.InsertMath
public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.Sort4.Model

/-!
# `quicksort`'s small sort: the insertions' kit

The insertion of a half's words into the scratch reads the scratch's words and a size word of
`sizes`, compares with the closure's key (`lessIb_eval`, `lessId_eval`: `KeyLt`), and stores one
word of the scratch (`piece_store`).
-/

namespace ProverAsm.Bus.X64.LayoutOf.StackOffsets.Quicksort

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Whir

set_option Elab.async false

@[expose] public section

/-! ## The compares -/

/-- `!is_less(x, y)` as the first compare computes it, `sa`, `sb` the sizes of `y` and `x`. -/
def lessIb (sa sb xa xb : Sym) : SBool :=
  .not (.cmp .eq .W8 (.ite (.not (.cmp .eq .W64 sa sb)) (Sort4.bit32 (.cmp .ult .W64 sa sb))
    (Sort4.bit32 (.cmp .ult .W64 xa xb))) (.lit 1))

/-- `is_less(x, y)` as the inner compare computes it. -/
def lessId (sa sb xa xb : Sym) : SBool :=
  .not (.cmp .eq .W8 (.bin .and .W8 (Sort4.lessBit sa sb xa xb) (Sort4.lessBit sa sb xa xb)) (.lit 0))

/-- **A failed bounds check is refuted** by the index's bound. -/
theorem panic_false [Kraken.Labels] {env : Env} {x y : Sym}
    (h : (SBool.not (.cmp .ult .W64 x y)).eval env = true)
    (hxy : (x.eval env).toNat < (y.eval env).toNat) : False := by
  simp only [SBool.eval, CmpOp.apply, low, Bool.not_eq_true'] at h
  simp only [Width.bits, BitVec.setWidth_eq, BitVec.ult, decide_eq_false_iff_not] at h
  omega

theorem getD_left {l r : List Nat} {a : Nat} (ha : a < l.length) : (l ++ r).getD a 0 = l.getD a 0 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left ha]

theorem isLess_eq_keyLt (sizes : List Nat) (x y : Nat) : Sort4.isLess sizes x y = decide (KeyLt sizes x y) :=
  rfl

/-! ## One insertion, on lists -/

/-- The window grown by one word. -/
theorem W_succ (xs : List Nat) {o i : Nat} (h : o + i < xs.length) :
    W xs o (i + 1) = W xs o i ++ [xs.getD (o + i) 0] := by
  rw [W_add]
  simp only [W, List.drop_eq_getElem_cons h, List.take_succ_cons, List.take_zero, getD_eq h]

/-- **One insertion's result**: the window's sort with `x = xs[o + i]` in the hole at `h`, `x` not
below the word before the hole and below the words after it, is the sort of the window grown by
`x`. -/
theorem ins_done (sizes xs : List Nat) {o i h : Nat} (hi : o + i < xs.length) (hh : h ≤ i)
    (hlo : 0 < h → ¬KeyLt sizes (xs.getD (o + i) 0) ((keySort sizes (W xs o i)).getD (h - 1) 0))
    (hhi : ∀ r, h ≤ r → r < i →
      KeyLt sizes (xs.getD (o + i) 0) ((keySort sizes (W xs o i)).getD r 0)) :
    holeAt (keySort sizes (W xs o i) ++ [xs.getD (o + i) 0]) h i (xs.getD (o + i) 0) =
      keySort sizes (W xs o (i + 1)) := by
  set K := keySort sizes (W xs o i)
  set x := xs.getD (o + i) 0
  have hK : K.length = i := length_keySort_W sizes xs (by omega)
  have hLi : (K ++ [x]).getD i 0 = x := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hK, Nat.sub_self]; rfl
  have hLr : ∀ r < i, (K ++ [x]).getD r 0 = K.getD r 0 := fun r hr => getD_left (by omega)
  have hlen : (K ++ [x]).length = i + 1 := by simp [hK]
  have hp := holeAt_perm (L := K ++ [x]) hh (by omega)
  have hs := holeAt_sorted (L := K ++ [x]) (sizes := sizes) hh (by omega)
    (by rw [List.take_left' hK]; exact keySort_sorted _ _)
    (fun h0 => by rw [hLi, hLr _ (by omega)]; exact hlo h0)
    (fun r h1 h2 => by rw [hLi, hLr _ h2]; exact hhi r h1 h2)
  rw [hLi] at hp hs
  rw [List.take_of_length_le (by rw [holeAt_length hh (by omega), hlen])] at hs
  refine eq_keySort sizes (hp.trans ?_) hs
  rw [W_succ xs hi]
  exact (keySort_perm sizes _).append_right _

section
variable [Kraken.Labels] {env : Env}

theorem lessIb_eval (sa sb xa xb : Sym) :
    (lessIb sa sb xa xb).eval env =
      !Sort4.isLessV (sa.eval env) (sb.eval env) (xa.eval env) (xb.eval env) := by
  unfold lessIb Sort4.isLessV
  simp only [SBool.eval, Sym.eval, Sort4.eval_bit32, CmpOp.apply, low]
  by_cases h : sa.eval env = sb.eval env <;> by_cases h2 : (sa.eval env).toNat < (sb.eval env).toNat <;>
    by_cases h3 : (xa.eval env).toNat < (xb.eval env).toNat <;>
    simp [h, h2, h3, BitVec.ult, Sort4.bitv, Width.bits]

theorem lessId_eval (sa sb xa xb : Sym) :
    (lessId sa sb xa xb).eval env =
      Sort4.isLessV (sa.eval env) (sb.eval env) (xa.eval env) (xb.eval env) := by
  unfold lessId
  simp only [SBool.eval, Sym.eval, Sort4.eval_lessBit]
  cases Sort4.isLessV (sa.eval env) (sb.eval env) (xa.eval env) (xb.eval env) <;> decide

end

/-- **The compare is the closure's key.** -/
theorem isLessV_key (sizes : List Nat) {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64)
    (hsx : sizes.getD x 0 < 2 ^ 64) (hsy : sizes.getD y 0 < 2 ^ 64) :
    Sort4.isLessV (BitVec.ofNat 64 (sizes.getD y 0)) (BitVec.ofNat 64 (sizes.getD x 0))
      (BitVec.ofNat 64 x) (BitVec.ofNat 64 y) = decide (KeyLt sizes x y) := by
  rw [Sort4.isLessV_eq sizes hx hy hsx hsy, isLess_eq_keyLt]

section
variable [Host] {rt : Runtime} {S L : Nat} {σ : RtState} {sizes xs : List Nat}
  {e c sp : BitVec 64} {m0 : MachineData} {k : Nat}

/-! ## `sizes` -/

/-- `sizes`' length is below `2^64`. -/
theorem slen_lt (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) : sizes.length < 2 ^ 64 := by
  obtain ⟨hall, -⟩ := rsAll_ok hpre
  have := (hall (sp, 8 * sizes.length) (by simp [rsAll, rsMine])).1.1
  unfold NoWrap at this; simp only at this; omega

/-- A size is below `2^64`. -/
theorem size_lt (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) (x : Nat) :
    sizes.getD x 0 < 2 ^ 64 := by
  by_cases hx : x < sizes.length
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hx, Option.getD_some]
    exact ((pre_parts hpre).2.2.2.2.2.2.2.2.2.2.1.2.2.2.2 x hx).1
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
    exact Nat.two_pow_pos 64

/-- **A size's word**, a read-only region of the function's own bytes. -/
theorem size_regionOk (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) {B : Cut2} {r x : Nat}
    (hro : r ∈ B.ro) (hb : r ∉ B.born) (hx : x < sizes.length) :
    RegionOk σ S m0 B r (sp + BitVec.ofNat 64 x * BitVec.ofNat 64 8) 8 := by
  obtain ⟨hall, -⟩ := rsAll_ok hpre
  have hnw := (hall (sp, 8 * sizes.length) (by simp [rsAll, rsMine])).1.1
  unfold NoWrap at hnw; simp only at hnw
  rw [Sort4.ofNat_mul8]
  refine .inr (.inl ⟨hro, hb, by decide, ?_, fun i hi => ?_⟩)
  · unfold NoWrap; rw [toNat_add_ofNat _ _ (by omega)]; omega
  · rw [addr_add]
    exact mine_pre hpre (x := (sp, 8 * sizes.length)) (by simp [rsMine]) (by simp only; omega)

/-- **A size**, read from a region at its word. -/
theorem load_size' (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) {env : Env}
    {r x : Nat} (hr : env.regions[r]? = some (sp + BitVec.ofNat 64 x * BitVec.ofNat 64 8, 8))
    (hk : Keeps σ S m0 env.mem0) (hx : x < sizes.length) :
    env.load r 0 8 = BitVec.ofNat 64 (sizes.getD x 0) :=
  Sort4.load_size hr (sizes_of hpre hk) hx

/-! ## The scratch's words -/

omit [Host] in
/-- **A word of a piece**, read from a region at it. -/
theorem load_piece [Kraken.Labels] {env : Env} {r o t n : Nat} {ys : List Nat}
    (hr : env.regions[r]? = some (reg m0 .rdx + BitVec.ofNat 64 (8 * (o + t)), n))
    (hp : UsizesAt env.mem0 (reg m0 .rdx + BitVec.ofNat 64 (8 * o)) ys) (ht : t < ys.length) :
    env.load r 0 8 = BitVec.ofNat 64 (ys.getD t 0) := by
  have hu := hp.2 t ht
  rw [List.getElem_eq_getD 0, off, addr_add, ← Nat.mul_add,
    show reg m0 .rdx + BitVec.ofNat 64 (8 * (o + t)) =
      reg m0 .rdx + BitVec.ofNat 64 (8 * (o + t)) + BitVec.ofNat 64 0 by simp] at hu
  exact Coarsen.load_usize hr hu

/-- **A word stored in a piece**: the leaf changed only the word `w` of the scratch and the frame. -/
theorem piece_store (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) {w : Nat} {d d' : MachineData}
    {R : BitVec 64 → Prop} (hso : SameOutside d.dmem d'.dmem R)
    (hR : ∀ a, R a → InRange (reg m0 .rdx + BitVec.ofNat 64 (8 * w)) 8 a ∨ FrameByte m0 a)
    (hS : 128 ≤ S) {o : Nat} {ys : List Nat} (hp : Piece m0 d o ys)
    (hroom : o + ys.length ≤ (reg m0 .rcx).toNat) (hw1 : o ≤ w) (hw2 : w < o + ys.length) {v : Nat}
    (hv : UsizeAt d'.dmem (reg m0 .rdx + BitVec.ofNat 64 (8 * w)) v) :
    Piece m0 d' o (ys.set (w - o) v) := by
  have hnw := (s_region hpre).1.1
  unfold NoWrap at hnw
  refine StackOffsets.UsizesAt.set hp (by rwa [addr_add, ← Nat.mul_add, Nat.add_sub_cancel' hw1])
    fun t ht hout => hso _ fun h => ?_
  rcases hR _ h with h | h
  · rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), addr_add,
      toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)] at h
    omega
  · exact (VS.ok hpre (piece_vs hpre (o := o) (m := ys.length) hroom (i := t) ht)).2.1
      ((h.ok hpre hS).1)

/-- **A piece apart from the stored word** is kept. -/
theorem piece_keep' (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) {w : Nat} {d d' : MachineData}
    {R : BitVec 64 → Prop} (hso : SameOutside d.dmem d'.dmem R)
    (hR : ∀ a, R a → InRange (reg m0 .rdx + BitVec.ofNat 64 (8 * w)) 8 a ∨ FrameByte m0 a)
    (hS : 128 ≤ S) {o : Nat} {ys : List Nat} (hp : Piece m0 d o ys)
    (hroom : o + ys.length ≤ (reg m0 .rcx).toNat) (hw : w + 1 ≤ (reg m0 .rcx).toNat)
    (hap : w < o ∨ o + ys.length ≤ w) : Piece m0 d' o ys := by
  have hnw := (s_region hpre).1.1
  unfold NoWrap at hnw
  refine StackOffsets.UsizesAt.of_eq hp fun t ht => hso _ fun h => ?_
  rcases hR _ h with h | h
  · rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), addr_add,
      toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)] at h
    omega
  · exact (VS.ok hpre (piece_vs hpre (o := o) (m := ys.length) hroom (i := t) ht)).2.1
      ((h.ok hpre hS).1)

/-- `v` is kept by a leaf that changes only words of the scratch and the frame. -/
theorem v_keep' (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) {d d' : MachineData}
    {R : BitVec 64 → Prop} (hso : SameOutside d.dmem d'.dmem R)
    (hR : ∀ a, R a → (∃ w, w + 1 ≤ (reg m0 .rcx).toNat ∧
      InRange (reg m0 .rdx + BitVec.ofNat 64 (8 * w)) 8 a) ∨ FrameByte m0 a)
    (hS : 128 ≤ S) (hv : UsizesAt d.dmem (reg m0 .rdi) xs) : UsizesAt d'.dmem (reg m0 .rdi) xs :=
  StackOffsets.UsizesAt.of_eq hv fun t ht => hso _ fun h => by
    rcases hR _ h with ⟨w, hw, h⟩ | h
    · exact v_not_piece hpre (o' := w) (m' := 1) (by decide) hw ht (by simpa using h)
    · exact (VS.ok hpre (v_vs hpre ht)).2.1 (h.ok hpre hS).1

/-- **`v`'s and the scratch's bytes across a leaf that writes the frame only.** -/
theorem vs_frame (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) (hS : 128 ≤ S)
    {d d' : MachineData} {R : BitVec 64 → Prop} (hso : SameOutside d.dmem d'.dmem R)
    (hR : ∀ a, R a → FrameByte m0 a) {b : BitVec 64} {ys : List Nat} (hys : UsizesAt d.dmem b ys)
    (hvs : ∀ i < 8 * ys.length, VS m0 (b + BitVec.ofNat 64 i)) : UsizesAt d'.dmem b ys :=
  StackOffsets.UsizesAt.of_eq hys fun i hi => hso _ fun h =>
    (VS.ok hpre (hvs i hi)).2.1 ((hR _ h).ok hpre hS).1

/-- A byte of a leaf's write `(r, lo, lo + 8)` to a region at the scratch's word `w - lo / 8`. -/
theorem inLim_word (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) {env : Env}
    {r lo b : Nat} (hlo : lo % 8 = 0) (hb : b + lo / 8 + 1 ≤ (reg m0 .rcx).toNat)
    {n : Nat} (hr : env.regions[r]? = some (reg m0 .rdx + BitVec.ofNat 64 (8 * b), n))
    {a : BitVec 64} (h : InLim env [(r, lo, lo + 8)] a) :
    InRange (reg m0 .rdx + BitVec.ofNat 64 (8 * (b + lo / 8))) 8 a := by
  have hnw := (s_region hpre).1.1
  unfold NoWrap at hnw
  obtain ⟨q, hq, bb, sz, hbb, h1, h2⟩ := h
  rw [List.mem_singleton] at hq
  subst hq
  rw [hr, Option.some.injEq, Prod.mk.injEq] at hbb
  obtain ⟨rfl, rfl⟩ := hbb
  simp only at h1 h2
  rw [toNat_add_ofNat _ _ (by omega)] at h1 h2
  rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)]
  omega

end

end

end ProverAsm.Bus.X64.LayoutOf.StackOffsets.Quicksort
