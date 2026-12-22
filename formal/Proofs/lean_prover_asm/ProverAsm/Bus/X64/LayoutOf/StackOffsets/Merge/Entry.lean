module

public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.Merge.Facts

/-!
# `bidirectional_merge`: the loop's state

After `i` steps the front has taken `a` words of `l` and `b` of `r`, `M.drop i` the merge of what is
left (`Front`); the back has left `a'` of `l` and `b'` of `r`, `M.take (n - i)` their merge
(`Back`); the first `i` and the last `i` words of the destination are `M`'s (`Written`). `LoopAt`
adds the pointers: `left`, `right`, `left_rev + 8`, `right_rev + 8`, `dst`.

The words the loop reads are the function's own (`load_v`, `load_len`, `load_sp`), its regions at
the head the frame, those words and two words of the destination (`l_regions`).
-/

namespace ProverAsm.Bus.X64.LayoutOf.StackOffsets.Merge

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Whir
open ProverX64V3Clmul.Verifier.StackOffsetsClosure0Closure03
open Sort4 (bitv)

set_option Elab.async false

@[expose] public section

/-- The merge of `l` and `r`. -/
abbrev mergeM (sizes l r : List Nat) : List Nat := List.merge l r (keyLeB sizes)

/-- The front after `i` steps: `a` words of `l` and `b` of `r` taken, `M.drop i` the merge of the
rest. -/
def Front (sizes l r : List Nat) (i a b : Nat) : Prop :=
  a ≤ l.length ∧ b ≤ r.length ∧ a + b = i ∧
    (mergeM sizes l r).drop i = List.merge (l.drop a) (r.drop b) (keyLeB sizes)

/-- The back after `i` steps: `a` words of `l` and `b` of `r` left, `M.take (n - i)` their merge. -/
def Back (sizes l r : List Nat) (i a b : Nat) : Prop :=
  a ≤ l.length ∧ b ≤ r.length ∧ a + b + i = (l ++ r).length ∧
    (mergeM sizes l r).take ((l ++ r).length - i) = List.merge (l.take a) (r.take b) (keyLeB sizes)

/-- The destination's first `i` and last `i` words are `M`'s. -/
def Written (d : DataMem) (dst : BitVec 64) (M : List Nat) (i : Nat) : Prop :=
  ∀ j < M.length, (j < i ∨ M.length - i ≤ j) → UsizeAt d (off dst (8 * j)) (M.getD j 0)

/-- The loop's state after `i` steps: the front's `a`, `b`, the back's `a'`, `b'`; RDI, RBX `left`,
`right` (ghosts 19, 20), `left_rev + 8`, `right_rev + 8` (21, 22), RDX the front's word (23); the
words written. -/
def LoopAt [Kraken.Labels] (rt : Runtime) (σ : RtState) (sizes l r : List Nat) (m0 : MachineData)
    (i a b a' b' : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  d.df = false ∧ rt.Inv σ d.dmem ∧ Front sizes l r i a b ∧ Back sizes l r i a' b' ∧
    g 19 = off (reg m0 .rdi) (8 * a) ∧ g 20 = off (reg m0 .rdi) (8 * (l.length + b)) ∧
    g 21 + 8#64 = off (reg m0 .rdi) (8 * a') ∧
    g 22 + 8#64 = off (reg m0 .rdi) (8 * (l.length + b')) ∧ g 23 = off (reg m0 .rdx) (8 * i) ∧
    Written d.dmem (reg m0 .rdx) (mergeM sizes l r) i

/-- The loop's counters: R12 `-i` (ghost 24), the back's first word (25), `-(len / 2)` (26), the
back's word (31). -/
def Counters (l r : List Nat) (m0 : MachineData) (i : Nat) (g : Nat → BitVec 64) : Prop :=
  g 24 = -BitVec.ofNat 64 i ∧ g 25 = off (reg m0 .rdx) (8 * ((l ++ r).length - 1)) ∧
    g 26 = -BitVec.ofNat 64 l.length ∧
    g 31 = off (reg m0 .rdx) (8 * ((l ++ r).length - 1 - i))

/-- The facts at the loop's head: `i < len / 2` steps made. -/
def PL [Kraken.Labels] (rt : Runtime) (σ : RtState) (sizes l r : List Nat) (m0 : MachineData) (i : Nat)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  i < l.length ∧ ∃ a b a' b', LoopAt rt σ sizes l r m0 i a b a' b' g d ∧ Counters l r m0 i g

/-- The address of `sizes[x]`. -/
abbrev sizeAddr (sp : BitVec 64) (x : Nat) : BitVec 64 := sp + BitVec.ofNat 64 x * BitVec.ofNat 64 8

/-- The facts after the bounds checks: the head's; `*right` and `*left` (ghosts 33, 34); the
addresses of the sizes of `*left`, `*right`, `*left_rev`, `*right_rev` (27 to 30). -/
def PLs [Kraken.Labels] (rt : Runtime) (σ : RtState) (sizes l r : List Nat) (sp : BitVec 64) (m0 : MachineData)
    (i : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  i < l.length ∧ ∃ a b a' b', LoopAt rt σ sizes l r m0 i a b a' b' g d ∧ Counters l r m0 i g ∧
    g 33 = BitVec.ofNat 64 (r.getD b 0) ∧ g 34 = BitVec.ofNat 64 (l.getD a 0) ∧
    g 27 = sizeAddr sp (l.getD a 0) ∧ g 28 = sizeAddr sp (r.getD b 0) ∧
    g 29 = sizeAddr sp (l.getD (a' - 1) 0) ∧ g 30 = sizeAddr sp (r.getD (b' - 1) 0)

/-- The facts at the loop's exit: `len / 2` steps made. -/
def PX [Kraken.Labels] (rt : Runtime) (σ : RtState) (sizes l r : List Nat) (m0 : MachineData)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ a b a' b', LoopAt rt σ sizes l r m0 l.length a b a' b' g d

/-! ## The code's arithmetic -/

theorem add64 (x y : BitVec 64) : BinOp.apply .add .W64 x y = x + y := by
  simp [BinOp.apply, low, ext]

theorem sub64 (x y : BitVec 64) : BinOp.apply .sub .W64 x y = x - y := by
  simp [BinOp.apply, low, ext]

theorem bit8 (c : Bool) :
    BinOp.apply .mul .W64 (UnOp.apply (.zext .W8) .W32 (bitv c)) (BitVec.ofNat 64 8) =
      BitVec.ofNat 64 (8 * c.toNat) := by
  cases c <;> decide

theorem nbit8 (c : Bool) :
    BinOp.apply .mul .W64 (UnOp.apply (.zext .W8) .W32
      (BinOp.apply .merge .W8 (bitv c) (BinOp.apply .xor .W8 (bitv c) (BitVec.ofNat 64 1))))
      (BitVec.ofNat 64 8) = BitVec.ofNat 64 (8 * (!c).toNat) := by
  cases c <;> decide

theorem sbit8 (c : Bool) :
    BinOp.apply .shl .W32 (UnOp.apply (.zext .W8) .W32 (bitv c)) (BitVec.ofNat 64 3) =
      BitVec.ofNat 64 (8 * c.toNat) := by
  cases c <;> decide

theorem m8_eq : BitVec.ofNat 64 18446744073709551608 = -BitVec.ofNat 64 8 := by decide

theorem off_sub (v : BitVec 64) (x y : Nat) : off v (x + y) - BitVec.ofNat 64 y = off v x := by
  rw [off, off, BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.add_sub_cancel]

theorem off_add (v : BitVec 64) (x y : Nat) : off v x + BitVec.ofNat 64 y = off v (x + y) := by
  rw [off, off, addr_add]

/-- The word before `left_rev + 8`. -/
theorem pred8 {g v : BitVec 64} {a : Nat} (h : g + 8#64 = off v (8 * a)) (ha : 1 ≤ a) :
    g = off v (8 * (a - 1)) := by
  rw [← off_sub v (8 * (a - 1)) 8, show 8 * (a - 1) + 8 = 8 * a by omega, ← h]
  exact (BitVec.add_sub_cancel g 8#64).symm

theorem shr1 (x : BitVec 64) :
    BinOp.apply .shr .W64 x (BitVec.ofNat 64 1) = BitVec.ofNat 64 (x.toNat / 2) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, low, ext, shiftCount, shiftMask, Width.bits, BitVec.setWidth_eq,
    BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) x.isLt),
    show (BitVec.setWidth 8 1#64).toNat &&& 63 = 1 by decide, BitVec.ushiftRight_eq,
    BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

/-- **A failed bounds check is refuted** by the index's bound. -/
theorem panic_false [Kraken.Labels] {env : Env} {x y : Sym}
    (h : (SBool.not (.cmp .ult .W64 x y)).eval env = true)
    (hxy : (x.eval env).toNat < (y.eval env).toNat) : False := by
  simp only [SBool.eval, CmpOp.apply, low, Bool.not_eq_true'] at h
  simp only [Width.bits, BitVec.setWidth_eq, BitVec.ult, decide_eq_false_iff_not] at h
  omega

/-! ## The words read -/

theorem getD_left {l r : List Nat} {a : Nat} (ha : a < l.length) : (l ++ r).getD a 0 = l.getD a 0 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left ha]

theorem getD_right {l r : List Nat} (b : Nat) : (l ++ r).getD (l.length + b) 0 = r.getD b 0 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
    Nat.add_sub_cancel_left]

section
variable [Host] {rt : Runtime} {S : Nat} {σ : RtState} {sizes l r : List Nat} {sp : BitVec 64}
  {m0 : MachineData} {k : Nat}

omit [Host] in
/-- **A word of `v`**: its 8 bytes the function's own, not wrapping. -/
theorem vword_mine [Kraken.Labels] (hpre : MergePre rt S σ sizes l r sp m0) {j : Nat} (hj : j < (l ++ r).length) :
    NoWrap (off (reg m0 .rdi) (8 * j)) 8 ∧
      ∀ i < 8, Mine σ S m0 (l ++ r).length (off (reg m0 .rdi) (8 * j) + BitVec.ofNat 64 i) := by
  have hnw := (pre_parts hpre).2.1.1
  unfold NoWrap at hnw
  refine ⟨?_, fun i hi => ?_⟩
  · unfold NoWrap; rw [off, toNat_add_ofNat _ _ (by omega)]; omega
  · rw [off, addr_add]
    exact mine_pre hpre (x := (reg m0 .rdi, 8 * (l ++ r).length)) (by simp [rsPre]) (by simp only; omega)

omit [Host] in
/-- **A size**: its 8 bytes the function's own, not wrapping. -/
theorem size_mine [Kraken.Labels] (hpre : MergePre rt S σ sizes l r sp m0) {x : Nat} (hx : x < sizes.length) :
    NoWrap (sp + BitVec.ofNat 64 x * BitVec.ofNat 64 8) 8 ∧
      ∀ i < 8, Mine σ S m0 (l ++ r).length (sp + BitVec.ofNat 64 x * BitVec.ofNat 64 8 +
        BitVec.ofNat 64 i) := by
  have hnw := (pre_parts hpre).2.2.2.2.2.2.2.2.2.2.1.2.2.1
  unfold NoWrap at hnw
  rw [Sort4.ofNat_mul8]
  refine ⟨?_, fun i hi => ?_⟩
  · unfold NoWrap; rw [toNat_add_ofNat _ _ (by omega)]; omega
  · rw [addr_add]
    exact mine_pre hpre (x := (sp, 8 * sizes.length)) (by simp [rsPre]) (by simp only; omega)

omit [Host] in
/-- The closure's reference: its 16 bytes the function's own, not wrapping. -/
theorem ref_mine [Kraken.Labels] (hpre : MergePre rt S σ sizes l r sp m0) :
    NoWrap (reg m0 .rcx) 16 ∧
      ∀ i < 16, Mine σ S m0 (l ++ r).length (reg m0 .rcx + BitVec.ofNat 64 i) :=
  ⟨((pre_parts hpre).2.2.2.2.2.2.2.2.2.2.2.1.1 (reg m0 .rcx, 16) (by simp [rsPre])).1.1,
    fun i hi => mine_pre hpre (x := (reg m0 .rcx, 16)) (by simp [rsPre]) hi⟩

omit [Host] in
/-- A word of `v`, read from a region at it. -/
theorem load_v [Kraken.Labels] (hpre : MergePre rt S σ sizes l r sp m0) {env : Env} {q j : Nat}
    (hr : env.regions[q]? = some (off (reg m0 .rdi) (8 * j), 8)) (hj : j < (l ++ r).length)
    (hk : Keeps σ S m0 (l ++ r).length env.mem0) :
    env.load q 0 8 = BitVec.ofNat 64 ((l ++ r).getD j 0) :=
  Sort4.load_elem hr (src_of hpre hk) hj

omit [Host] in
/-- `sizes`' length, read from a region at the closure's reference. -/
theorem load_len [Kraken.Labels] (hpre : MergePre rt S σ sizes l r sp m0) {env : Env} {q : Nat}
    (hr : env.regions[q]? = some (reg m0 .rcx, 16)) (hk : Keeps σ S m0 (l ++ r).length env.mem0) :
    env.load q 8 8 = BitVec.ofNat 64 sizes.length :=
  Coarsen.load_usize hr (ref_of hpre hk).2.1

omit [Host] in
/-- `sizes`' address, read from a region at the closure's reference. -/
theorem load_sp [Kraken.Labels] (hpre : MergePre rt S σ sizes l r sp m0) {env : Env} {q : Nat}
    (hr : env.regions[q]? = some (reg m0 .rcx, 16)) (hk : Keeps σ S m0 (l ++ r).length env.mem0) :
    env.load q 0 8 = sp := by
  have hu := (ref_of hpre hk).1
  rw [show reg m0 .rcx = reg m0 .rcx + BitVec.ofNat 64 0 by simp] at hu
  rw [Coarsen.load_usize hr hu, BitVec.ofNat_toNat, BitVec.setWidth_eq]

omit [Host] in
/-- `sizes`' length is below `2^64`. -/
theorem slen_lt [Kraken.Labels] (hpre : MergePre rt S σ sizes l r sp m0) : sizes.length < 2 ^ 64 := by
  have := (pre_parts hpre).2.2.2.2.2.2.2.2.2.2.1.2.2.1
  unfold NoWrap at this; omega

omit [Host] in
/-- A word of `v` is an index of `sizes`. -/
theorem word_lt [Kraken.Labels] (hpre : MergePre rt S σ sizes l r sp m0) {j : Nat} (hj : j < (l ++ r).length) :
    (l ++ r).getD j 0 < sizes.length := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
  exact (pre_parts hpre).2.2.2.2.2.2.2.2.1 _ (List.getElem_mem _)

omit [Host] in
/-- A word of `v` against `sizes`' length, as words. -/
theorem word_lt' [Kraken.Labels] (hpre : MergePre rt S σ sizes l r sp m0) {j : Nat} (hj : j < (l ++ r).length) :
    (BitVec.ofNat 64 ((l ++ r).getD j 0)).toNat < (BitVec.ofNat 64 sizes.length).toNat := by
  have h1 := word_lt hpre hj
  have h2 := slen_lt hpre
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt h2]
  exact h1

omit [Host] in
/-- A size is below `2^64`. -/
theorem size_lt [Kraken.Labels] (hpre : MergePre rt S σ sizes l r sp m0) (x : Nat) : sizes.getD x 0 < 2 ^ 64 := by
  by_cases hx : x < sizes.length
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hx, Option.getD_some]
    exact ((pre_parts hpre).2.2.2.2.2.2.2.2.2.2.1.2.2.2 x hx).1
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
    exact Nat.two_pow_pos 64

/-! ## The loop's regions -/

omit [Host] in
/-- **The loop head's regions**: the frame, the closure's reference, the four words read, the two
written. -/
theorem l_regions [Kraken.Labels] (hpre : MergePre rt S σ sizes l r sp m0) {g : Nat → BitVec 64}
    {i a b a' b' : Nat} (hi : i < l.length) (hF : Front sizes l r i a b) (hB : Back sizes l r i a' b')
    (e17 : g 17 = rspOf m0 - BitVec.ofNat 64 72) (e2 : g 2 = reg m0 .rcx)
    (e19 : g 19 = off (reg m0 .rdi) (8 * a)) (e20 : g 20 = off (reg m0 .rdi) (8 * (l.length + b)))
    (e21 : g 21 + 8#64 = off (reg m0 .rdi) (8 * a'))
    (e22 : g 22 + 8#64 = off (reg m0 .rdi) (8 * (l.length + b')))
    (e23 : g 23 = off (reg m0 .rdx) (8 * i))
    (e31 : g 31 = off (reg m0 .rdx) (8 * ((l ++ r).length - 1 - i))) :
    (∀ (q : Nat) bb n, (lh.regions g)[q]? = some (bb, n) →
      RegionOk σ S m0 (l ++ r).length lh q bb n) ∧
    (∀ (q q2 : Nat) bb b2, q ≠ q2 → (lh.regions g)[q]? = some (bb, 8) →
      (lh.regions g)[q2]? = some (b2, 8) → q ∉ lh.ro → q2 ∉ lh.ro →
      DstWord m0 (l ++ r).length bb → DstWord m0 (l ++ r).length b2 → Apart bb 8 b2 8) := by
  obtain ⟨-, -, -, hh, -⟩ := pre_parts hpre
  obtain ⟨ha, hb, hab, -⟩ := hF
  obtain ⟨ha', hb', hab', -⟩ := hB
  have hn : (l ++ r).length = l.length + r.length := List.length_append
  have hv : ∀ j, j < (l ++ r).length → ∀ bb n, (bb, n) = (off (reg m0 .rdi) (8 * j), 8) →
      ∀ q ∈ lh.ro, RegionOk σ S m0 (l ++ r).length lh q bb n := fun j hj bb n he q hq => by
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    exact .inl ⟨hq, by decide, (vword_mine hpre hj).1, (vword_mine hpre hj).2⟩
  have hd : ∀ j, j < (l ++ r).length → ∀ bb n, (bb, n) = (off (reg m0 .rdx) (8 * j), 8) →
      ∀ q ∉ lh.ro, RegionOk σ S m0 (l ++ r).length lh q bb n := fun j hj bb n he q hq => by
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    exact .inr ⟨hq, .inr ⟨rfl, j, hj, rfl⟩⟩
  refine ⟨fun q bb n hq => ?_, fun q q2 bb b2 hne hq hq2 hro hro2 hw hw2 => ?_⟩
  · rw [Cut.regions_get] at hq
    match q, hq with
    | 0, hq =>
      refine .inr ⟨by decide, .inl ⟨rfl, ?_⟩⟩
      rw [← Option.some.inj hq]; exact congrArg (·, 80) e17
    | 1, hq =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hq).symm
      refine .inl ⟨by decide, by decide, ?_, fun j hj => ?_⟩
      · show NoWrap (g 2) 16; rw [e2]; exact (ref_mine hpre).1
      · show Mine σ S m0 _ (g 2 + _); rw [e2]; exact (ref_mine hpre).2 j hj
    | 2, hq => exact hv a (by omega) bb n (by rw [← e19]; exact (Option.some.inj hq).symm) 2 (by decide)
    | 3, hq =>
      exact hv (l.length + b) (by omega) bb n (by rw [← e20]; exact (Option.some.inj hq).symm) 3
        (by decide)
    | 4, hq =>
      exact hv (a' - 1) (by omega) bb n
        (by rw [← pred8 e21 (by omega)]; exact (Option.some.inj hq).symm) 4 (by decide)
    | 5, hq =>
      exact hv (l.length + b' - 1) (by omega) bb n
        (by rw [show l.length + b' - 1 = l.length + b' - 1 from rfl, ← pred8 e22 (by omega)]
            exact (Option.some.inj hq).symm) 5 (by decide)
    | 6, hq => exact hd i (by omega) bb n (by rw [← e23]; exact (Option.some.inj hq).symm) 6 (by decide)
    | 7, hq =>
      exact hd ((l ++ r).length - 1 - i) (by omega) bb n
        (by rw [← e31]; exact (Option.some.inj hq).symm) 7 (by decide)
    | q + 8, hq => cases hq
  · -- the two written words, `i` and `n - 1 - i`
    have hro' : ∀ {q} {bb : BitVec 64}, (lh.regions g)[q]? = some (bb, 8) → q ∉ lh.ro →
        q = 6 ∧ bb = g 23 ∨ q = 7 ∧ bb = g 31 := fun {q} {bb} hq hro => by
      rw [Cut.regions_get] at hq
      match q, hq, hro with
      | 0, hq, _ => cases hq
      | 1, _, hro => exact absurd (by decide) hro
      | 2, _, hro => exact absurd (by decide) hro
      | 3, _, hro => exact absurd (by decide) hro
      | 4, _, hro => exact absurd (by decide) hro
      | 5, _, hro => exact absurd (by decide) hro
      | 6, hq, _ => exact .inl ⟨rfl, (Prod.mk.inj (Option.some.inj hq)).1.symm⟩
      | 7, hq, _ => exact .inr ⟨rfl, (Prod.mk.inj (Option.some.inj hq)).1.symm⟩
      | q + 8, hq, _ => cases hq
    have hap := dstWord_apart hpre (j := i) (j2 := (l ++ r).length - 1 - i) (by omega) (by omega)
      (by omega)
    rw [← e23, ← e31] at hap
    rcases hro' hq hro with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases hro' hq2 hro2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd rfl hne
    · exact hap
    · unfold Apart at hap ⊢; omega
    · exact absurd rfl hne

end

end

end ProverAsm.Bus.X64.LayoutOf.StackOffsets.Merge
