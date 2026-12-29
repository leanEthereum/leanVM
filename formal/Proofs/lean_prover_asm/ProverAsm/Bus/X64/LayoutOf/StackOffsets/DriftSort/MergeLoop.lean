module

public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.DriftSort.MergeCp
public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.DriftSort.RunEnd
public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.Merge.Model

/-!
# `drift::sort`'s physical merge: the loops' states

After the shorter run's copy into the scratch (`mc`), the merge of the left run `X` and the right run
`Y` into `M = merge X Y` (`mergeXY`), sorted:
- `Y` the shorter: from the end (`md`, `MdAt`), `a` words of `X` and `b` of `Y` left; `v` holds
  `X.take a`, a gap of `b` words, then `M.drop (a + b)`, where `M.take (a + b)` is the merge of
  `X.take a` and `Y.take b` (`Merge.back_step`);
- else from the start (`mu`, `MuAt`), `a` words of `X` and `b` of `Y` taken; `v` holds
  `M.take (a + b)`, a gap of `|X| - a` words, then `Y.drop b`, where `M.drop (a + b)` is the merge of
  `X.drop a` and `Y.drop b` (`Merge.front_step`).
The last `memcpy` fills the gap from the scratch; then the merge is done (`mf`, `mf_step`).

`MCtx` is what the loops' cuts know besides `v`, the scratch and the pointers.
-/

namespace ProverAsm.Bus.X64.LayoutOf.StackOffsets.DriftSort

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Whir
open ProverX64V3Clmul.Verifier.StackOffsetsClosure0Closure05
open ProverAsm.Commit.X64 (ult_toNat eq_toNat)
open ScratchSort (Hv BornApart FrameByte RegionOk)

set_option Elab.async false

@[expose] public section

variable {Stp : MachineState → Prop}

theorem frameCut_md : FrameCut md := ⟨rfl, fun q hq => by simpa [md, mcut] using hq⟩
theorem frameCut_md1 : FrameCut md1 := ⟨rfl, fun q hq => by simpa [md1, mcut] using hq⟩
theorem frameCut_mu : FrameCut mu := ⟨rfl, fun q hq => by simpa [mu, mcut] using hq⟩
theorem frameCut_mu1 : FrameCut mu1 := ⟨rfl, fun q hq => by simpa [mu1, mcut] using hq⟩
theorem frameCut_mf : FrameCut mf := ⟨rfl, fun q hq => by simpa [mf, mcut] using hq⟩

/-- The merge of the runs `X` and `Y` by the key. -/
abbrev mergeXY (sizes X Y : List Nat) : List Nat := List.merge X Y (keyLeB sizes)

/-- **The physical merge's context**: as `Mrg` but for `v`'s words; `sizes`' pointer (66) and length
(67), `c` (68); both runs sorted and not empty. -/
def MCtx [Kraken.Labels] (m0 : MachineData) (sizes xs : List Nat) (eager : Bool) (c sp : BitVec 64)
    (g : Nat → BitVec 64) (d : DataMem) (W X Y N R rs ds : List Nat) : Prop :=
  Clo m0 c g ∧ MgOk m0 g ∧ (g 49).toNat ≤ 64 ∧ g 66 = sp ∧ g 67 = BitVec.ofNat 64 sizes.length ∧ g 68 = c ∧
    (W ++ X ++ Y ++ N ++ R).Perm xs ∧ RunsAt sizes (reg m0 .rcx).toNat eager rs W ∧ rs.head? = some 1 ∧
    StackAt d (rspOf m0 - BitVec.ofNat 64 816) rs ds ∧ DepthsOk ds ∧
    RunOk sizes (reg m0 .rcx).toNat eager (g 33).toNat N ∧ (N = [] → R = []) ∧ (N = [] → (g 49).toNat = 0) ∧
    (g 23).toNat = W.length + X.length + Y.length ∧ (g 50).toNat = rs.length ∧
    (g 54).toNat = X.length + Y.length ∧ X.Pairwise (KeyLe sizes) ∧ Y.Pairwise (KeyLe sizes) ∧
    0 < X.length ∧ 0 < Y.length ∧ g 55 = reg m0 .rdi + BitVec.ofNat 64 (8 * W.length)

/-- **The merge from the end's state** (`md`): `a` words of `X` and `b` of `Y` left, the scratch
holding `Y`; the left run's end (57) and its last word (61), the scratch's end (59) and its last word
(60), the output word (58). -/
def MdAt [Kraken.Labels] (m0 : MachineData) (sizes : List Nat) (g : Nat → BitVec 64) (d : DataMem)
    (W X Y N R : List Nat) (a b : Nat) : Prop :=
  0 < a ∧ a ≤ X.length ∧ 0 < b ∧ b ≤ Y.length ∧ Y.length ≤ (reg m0 .rcx).toNat ∧
    (∃ G : List Nat, G.length = b ∧
      UsizesAt d (reg m0 .rdi) (W ++ X.take a ++ G ++ (mergeXY sizes X Y).drop (a + b) ++ N ++ R)) ∧
    UsizesAt d (reg m0 .rdx) Y ∧
    (mergeXY sizes X Y).take (a + b) = List.merge (X.take a) (Y.take b) (keyLeB sizes) ∧
    g 57 = reg m0 .rdi + BitVec.ofNat 64 (8 * (W.length + a)) ∧
    g 61 = reg m0 .rdi + BitVec.ofNat 64 (8 * (W.length + (a - 1))) ∧
    g 59 = reg m0 .rdx + BitVec.ofNat 64 (8 * b) ∧ g 60 = reg m0 .rdx + BitVec.ofNat 64 (8 * (b - 1)) ∧
    g 58 = reg m0 .rdi + BitVec.ofNat 64 (8 * (W.length + (a + b - 1)))

/-- **The merge from the start's state** (`mu`): `a` words of `X` and `b` of `Y` taken, the scratch
holding `X`; the right run's word (57) and end (61), the scratch's word (59) and end (60), the output
word (58). -/
def MuAt [Kraken.Labels] (m0 : MachineData) (sizes : List Nat) (g : Nat → BitVec 64) (d : DataMem)
    (W X Y N R : List Nat) (a b : Nat) : Prop :=
  a < X.length ∧ b < Y.length ∧ X.length ≤ (reg m0 .rcx).toNat ∧
    (∃ G : List Nat, G.length = X.length - a ∧
      UsizesAt d (reg m0 .rdi) (W ++ (mergeXY sizes X Y).take (a + b) ++ G ++ Y.drop b ++ N ++ R)) ∧
    UsizesAt d (reg m0 .rdx) X ∧
    (mergeXY sizes X Y).drop (a + b) = List.merge (X.drop a) (Y.drop b) (keyLeB sizes) ∧
    g 57 = reg m0 .rdi + BitVec.ofNat 64 (8 * (W.length + (X.length + b))) ∧
    g 61 = reg m0 .rdi + BitVec.ofNat 64 (8 * (W.length + (X.length + Y.length))) ∧
    g 59 = reg m0 .rdx + BitVec.ofNat 64 (8 * a) ∧ g 60 = reg m0 .rdx + BitVec.ofNat 64 (8 * X.length) ∧
    g 58 = reg m0 .rdi + BitVec.ofNat 64 (8 * (W.length + (a + b)))

/-- **The facts at `md`**. -/
def PMd [Kraken.Labels] (m0 : MachineData) (sizes xs : List Nat) (eager : Bool) (c sp : BitVec 64)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ W X Y N R rs ds a b, MCtx m0 sizes xs eager c sp g d.dmem W X Y N R rs ds ∧
    MdAt m0 sizes g d.dmem W X Y N R a b

/-- **The facts at `md1`**: `md`'s, the two words (62 the scratch's, 63 the left run's) and their
sizes' addresses (65, 64). -/
def PMd1 [Kraken.Labels] (m0 : MachineData) (sizes xs : List Nat) (eager : Bool) (c sp : BitVec 64)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ W X Y N R rs ds a b, MCtx m0 sizes xs eager c sp g d.dmem W X Y N R rs ds ∧
    MdAt m0 sizes g d.dmem W X Y N R a b ∧ g 62 = BitVec.ofNat 64 (Y.getD (b - 1) 0) ∧
    g 63 = BitVec.ofNat 64 (X.getD (a - 1) 0) ∧ g 64 = sp + BitVec.ofNat 64 (X.getD (a - 1) 0) * BitVec.ofNat 64 8 ∧
    g 65 = sp + BitVec.ofNat 64 (Y.getD (b - 1) 0) * BitVec.ofNat 64 8

/-- **The facts at `mu`**. -/
def PMu [Kraken.Labels] (m0 : MachineData) (sizes xs : List Nat) (eager : Bool) (c sp : BitVec 64)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ W X Y N R rs ds a b, MCtx m0 sizes xs eager c sp g d.dmem W X Y N R rs ds ∧
    MuAt m0 sizes g d.dmem W X Y N R a b

/-- **The facts at `mu1`**: `mu`'s, the two words (62 the right run's, 63 the scratch's) and their
sizes' addresses (64, 65). -/
def PMu1 [Kraken.Labels] (m0 : MachineData) (sizes xs : List Nat) (eager : Bool) (c sp : BitVec 64)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ W X Y N R rs ds a b, MCtx m0 sizes xs eager c sp g d.dmem W X Y N R rs ds ∧
    MuAt m0 sizes g d.dmem W X Y N R a b ∧ g 62 = BitVec.ofNat 64 (Y.getD b 0) ∧
    g 63 = BitVec.ofNat 64 (X.getD a 0) ∧ g 64 = sp + BitVec.ofNat 64 (Y.getD b 0) * BitVec.ofNat 64 8 ∧
    g 65 = sp + BitVec.ofNat 64 (X.getD a 0) * BitVec.ofNat 64 8

/-- **The facts at `mf`**: the merge done, `c` (68). -/
def PMf [Kraken.Labels] (m0 : MachineData) (sizes xs : List Nat) (eager : Bool) (c : BitVec 64)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Clo m0 c g ∧ MgOk m0 g ∧ (g 49).toNat ≤ 64 ∧ g 68 = c ∧ Done m0 sizes xs eager g d.dmem

/-- The merge from the end's words left, by their addresses: the left run's end, the scratch's end
past its start (ghost 3). -/
def mdLeft (g : Nat → BitVec 64) : Nat := (g 57).toNat + (g 59 - g 3).toNat

/-- The merge from the start's words left, by their addresses: the right run's and the scratch's. -/
def muLeft (g : Nat → BitVec 64) : Nat := (g 61 - g 57).toNat + (g 60 - g 59).toNat

/-! ## Lists and addresses -/

theorem merge_sorted (sizes : List Nat) {X Y : List Nat} (hX : X.Pairwise (KeyLe sizes))
    (hY : Y.Pairwise (KeyLe sizes)) : (mergeXY sizes X Y).Pairwise (KeyLe sizes) := by
  show (List.merge X Y (keyLeB sizes)).Pairwise _
  rw [merge_eq_keySort sizes hX hY]; exact keySort_sorted sizes _

theorem merge_perm (sizes X Y : List Nat) : (mergeXY sizes X Y).Perm (X ++ Y) := List.merge_perm_append _

theorem merge_length (sizes X Y : List Nat) : (mergeXY sizes X Y).length = X.length + Y.length := by
  rw [(merge_perm sizes X Y).length_eq, List.length_append]

theorem apart_symm {a b : BitVec 64} {n m : Nat} (h : Apart a n b m) : Apart b m a n := by
  unfold Apart at h ⊢; omega

/-- Words `i` and `j` of a range, apart. -/
theorem words_apart {p : BitVec 64} {i j : Nat} (hij : i ≠ j) (hp : p.toNat + 8 * (max i j + 1) ≤ 2 ^ 64) :
    Apart (p + BitVec.ofNat 64 (8 * i)) 8 (p + BitVec.ofNat 64 (8 * j)) 8 := by
  unfold Apart
  rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]
  omega

/-- `p + 8 i` equals `p + 8 j` only for `i = j`. -/
theorem addr_inj {p : BitVec 64} {i j : Nat} (hi : p.toNat + 8 * i < 2 ^ 64) (hj : p.toNat + 8 * j < 2 ^ 64) :
    CmpOp.apply .eq .W64 (p + BitVec.ofNat 64 (8 * i)) (p + BitVec.ofNat 64 (8 * j)) = decide (i = j) := by
  rw [eq_toNat, toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]
  exact decide_eq_decide.mpr (by omega)

/-- A word of `W ++ [z] ++ Q`, rewritten in place. -/
theorem UsizesAt.set1 {d d' : DataMem} {b : BitVec 64} {P Q : List Nat} {z z' : Nat}
    (h : UsizesAt d b (P ++ [z] ++ Q)) (hz : UsizeAt d' (b + BitVec.ofNat 64 (8 * P.length)) z')
    (he : ∀ t < 8 * (P.length + 1 + Q.length), (t < 8 * P.length ∨ 8 * (P.length + 1) ≤ t) →
      d'.get? (b + BitVec.ofNat 64 t) = d.get? (b + BitVec.ofNat 64 t)) :
    UsizesAt d' b (P ++ [z'] ++ Q) := by
  have hnw := h.1
  unfold NoWrap at hnw
  simp only [List.length_append, List.length_singleton] at hnw
  refine UsizesAt.splice h
      ⟨by unfold NoWrap; simp only [List.length_singleton]; rw [toNat_add_ofNat _ _ (by omega)]; omega,
    fun i hi => ?_⟩ rfl fun t ht hout => he t (by simp only [List.length_append, List.length_singleton] at ht; omega)
      (by simpa using hout)
  simp only [List.length_singleton, Nat.lt_one_iff] at hi
  subst hi
  simpa [off] using hz

section
variable [Kraken.Labels] {E : Env}

omit [Kraken.Labels] in
theorem zext_bitv (q : Bool) :
    UnOp.apply (.zext .W8) .W32 (Sort4.bitv q) = BitVec.ofNat 64 (if q then 1 else 0) := by
  cases q <;> decide

omit [Kraken.Labels] in
theorem notB_bitv (q : Bool) :
    BinOp.apply .merge .W8 (Sort4.bitv q) (BinOp.apply .xor .W8 (Sort4.bitv q) (BitVec.ofNat 64 1)) =
      Sort4.bitv (!q) := by
  cases q <;> decide

omit [Kraken.Labels] in
theorem t32_bitv (q : Bool) : UnOp.apply .trunc .W32 (Sort4.bitv q) = Sort4.bitv q := by
  cases q <;> decide

omit [Kraken.Labels] in
theorem sel_bitv (q : Bool) :
    CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (Sort4.bitv q) (Sort4.bitv q)) (BitVec.ofNat 64 0) = !q :=
  andB_eq q

omit [Kraken.Labels] in
/-- `p + 8 n` plus `8` when `q`. -/
theorem step8 (p : BitVec 64) (n : Nat) (q : Bool) :
    BinOp.apply .add .W64 (p + BitVec.ofNat 64 (8 * n))
      (BinOp.apply .mul .W64 (BitVec.ofNat 64 (if q then 1 else 0)) (BitVec.ofNat 64 8)) =
      p + BitVec.ofNat 64 (8 * (n + if q then 1 else 0)) := by
  simp only [BinOp.apply, low_W64, ext_W64, Sort4.ofNat_mul8, off_add]
  rw [Nat.mul_add]

omit [Kraken.Labels] in
/-- `-8 + (p + 8 (n + 1))` plus `8` when `q`. -/
theorem dstep8 (p : BitVec 64) (n : Nat) (q : Bool) :
    BinOp.apply .add .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551608) (p + BitVec.ofNat 64 (8 *
        (n + 1))))
      (BinOp.apply .mul .W64 (BitVec.ofNat 64 (if q then 1 else 0)) (BitVec.ofNat 64 8)) =
      p + BitVec.ofNat 64 (8 * (n + if q then 1 else 0)) := by
  rw [dec8_addr, step8]

omit [Kraken.Labels] in
/-- `(p + 8 (n + 1)) + -8`: `p + 8 n`. -/
theorem add_m8 (p : BitVec 64) (n : Nat) :
    BinOp.apply .add .W64 (p + BitVec.ofNat 64 (8 * (n + 1))) (BitVec.ofNat 64 18446744073709551608) =
      p + BitVec.ofNat 64 (8 * n) := by
  have := dec8_addr p n
  simp only [BinOp.apply, low_W64, ext_W64] at this ⊢
  rw [← this, BitVec.add_comm]

omit [Kraken.Labels] in
/-- `p + 8 n` is `p` only for `n = 0`, `8 n` below `2^64`. -/
theorem add_eq_self (p : BitVec 64) {n : Nat} (hn : 8 * n < 2 ^ 64) :
    CmpOp.apply .eq .W64 (p + BitVec.ofNat 64 (8 * n)) p = decide (n = 0) := by
  simp only [CmpOp.apply, low_W64]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
  constructor
  · intro h
    have h' : BitVec.ofNat 64 (8 * n) = 0 := by
      have := congrArg (· - p) h
      simpa [BitVec.add_comm p, BitVec.add_sub_cancel] using this
    have := congrArg BitVec.toNat h'
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn] at this
    simp at this
    omega
  · rintro rfl; simp

omit [Kraken.Labels] in
/-- `(p + 8 n) - p`: `8 n`. -/
theorem sub_base (p : BitVec 64) (n : Nat) :
    BinOp.apply .sub .W64 (p + BitVec.ofNat 64 (8 * n)) p = BitVec.ofNat 64 (8 * n) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [BitVec.add_comm, BitVec.add_sub_cancel]

end

/-! ## The regions of the loops' cuts -/

section
variable [Host] {rt : Runtime} {S : Nat} {σ : RtState} {eager : Bool} {sizes xs : List Nat}
  {c sp : BitVec 64} {m0 : MachineData} {k : Nat}

/-- **A word of the scratch**, a born region. -/
theorem swin_regionOk (hpre : DriftSortPreP rt S σ eager sizes xs c sp m0) {B : Cut2} {r o n : Nat}
    (hro : r ∉ B.ro) (hborn : r ∈ B.born) (hn : 0 < n) (hle : o + n ≤ 8 * (reg m0 .rcx).toNat) :
    RegionOk 816 σ S m0 B r (reg m0 .rdx + BitVec.ofNat 64 o) n := by
  have hnw := (pre_base hpre).s_region.1.1
  unfold NoWrap at hnw
  refine .inr (.inr ⟨hro, hborn, hn, ?_, fun i hi => .inr ?_⟩)
  · unfold NoWrap; rw [toNat_add_ofNat _ _ (by omega)]; omega
  · rw [inRange_iff hnw, addr_add, toNat_add_ofNat _ _ (by omega)]
    omega

omit [Host] in
/-- The regions past `rs0` of a cut whose regions are `rs0 ++ L`. -/
theorem ext_ok {B : Cut2} {g : Nat → BitVec 64} {L : List (Nat × Nat)} (hrs : B.rs = rs0 ++ L)
    (h : ∀ i (hi : i < L.length), RegionOk 816 σ S m0 B (4 + i) (g L[i].1) L[i].2) :
    ∀ r b n, 4 ≤ r → (B.regions g)[r]? = some (b, n) → RegionOk 816 σ S m0 B r b n := by
  intro r b n hr hbr
  rw [Cut.regions_get, hrs, List.getElem?_append_right (by simp [rs0]; omega)] at hbr
  simp only [rs0, List.length_cons, List.length_nil] at hbr
  have hi : r - 4 < L.length := by
    by_contra hn
    rw [List.getElem?_eq_none (by omega)] at hbr
    cases hbr
  rw [List.getElem?_eq_getElem hi] at hbr
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbr)
  have := h (r - 4) hi
  rwa [show 4 + (r - 4) = r by omega] at this

omit [Host] in
/-- The born words of a loop's cut, regions `4` to `6`, pairwise apart. -/
theorem born3 {B : Cut2} {g : Nat → BitVec 64} {j4 j5 j6 : Nat} {L : List (Nat × Nat)}
    (hrs : B.rs = rs0 ++ (j4, 8) :: (j5, 8) :: (j6, 8) :: L) (hbn : B.born = [4, 5, 6])
    (h45 : Apart (g j4) 8 (g j5) 8) (h46 : Apart (g j4) 8 (g j6) 8) (h56 : Apart (g j5) 8 (g j6) 8) :
    BornApart B g := by
  intro r r2 b b2 n n2 hne hr hr2 hb hb2
  rw [hbn] at hr hr2
  rw [Cut.regions_get, hrs] at hb hb2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr hr2
  rcases hr with rfl | rfl | rfl <;> rcases hr2 with rfl | rfl | rfl <;>
    simp only [rs0, List.cons_append, List.nil_append, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb hb2 <;>
    obtain ⟨rfl, rfl⟩ := hb <;> obtain ⟨rfl, rfl⟩ := hb2 <;>
    first | exact absurd rfl hne | assumption | exact apart_symm ‹_›

/-- **A leaf that writes the frame and one word** (region `6`, at `g j6`): every byte of `v` and the
scratch outside it kept. -/
theorem vs_kept (hS : 816 ≤ S) (hpre : DriftSortPreP rt S σ eager sizes xs c sp m0) {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st s : MachineState} {Sy : SState}
    (hA : At2 k m0 816 (Out σ S m0) (Hv m0) A P g st (rtRel σ.own)) (hcA : FrameCut A) {j6 : Nat}
    (h6 : A.rs[6]? = some (j6, 8)) (hm : Match (A.envAt k g st.data) Sy s.data)
    (hw : writesWithin Sy lim6 = true) {a : BitVec 64} (ha : ScratchSort.VS m0 a)
    (hout : ¬InRange (g j6) 8 a) : s.data.dmem.get? a = st.data.dmem.get? a := by
  have hb := pre_base hpre
  refine hm.sameOutside_within hA.wf hw a fun ⟨p, hp, b, sz, hbp, h1, h2⟩ => ?_
  simp only [lim6, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact (ScratchSort.VS.ok (F := 816) hb ha).2.1
      (ScratchSort.dirty_frame hA hcA ⟨_, List.mem_singleton_self _, b, sz, hbp, h1, h2⟩ |>.ok hb hS).1
  · rw [regions_of h6] at hbp
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbp)
    have hnw := hA.wf.noWrap 6 _ _ (regions_of h6)
    simp only at h1 h2
    exact hout (by rw [inRange_iff hnw]; omega)

/-- **A leaf that writes only the frame**: every byte of `v` and the scratch kept. -/
theorem vs_kept0 (hS : 816 ≤ S) (hpre : DriftSortPreP rt S σ eager sizes xs c sp m0) {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st s : MachineState} {Sy : SState}
    (hA : At2 k m0 816 (Out σ S m0) (Hv m0) A P g st (rtRel σ.own)) (hcA : FrameCut A)
    (hm : Match (A.envAt k g st.data) Sy s.data) (hw : writesWithin Sy [(0, 0, 816)] = true) {a : BitVec 64}
    (ha : ScratchSort.VS m0 a) : s.data.dmem.get? a = st.data.dmem.get? a := by
  have hb := pre_base hpre
  exact hm.sameOutside_within hA.wf hw a fun h =>
    (ScratchSort.VS.ok (F := 816) hb ha).2.1 (ScratchSort.dirty_frame hA hcA h |>.ok hb hS).1

/-- `MCtx` across a leaf that keeps the ghosts below `56` and `66` to `68`, and the stack. -/
theorem MCtx.next {g g' : Nat → BitVec 64} {d d' : DataMem} {W X Y N R rs ds : List Nat}
    (h : MCtx m0 sizes xs eager c sp g d W X Y N R rs ds) (e : ∀ j < 56, g' j = g j) (e66 : g' 66 = sp)
    (e67 : g' 67 = BitVec.ofNat 64 sizes.length) (e68 : g' 68 = c)
    (hst : StackAt d' (rspOf m0 - BitVec.ofNat 64 816) rs ds) : MCtx m0 sizes xs eager c sp g' d' W X Y N R rs ds := by
  obtain ⟨⟨c18, c19, c20⟩, hmg, h49, -, -, -, hp, hW, hhd, -, hds, hN, hNR, hN49, h23, h50, h54, hX, hY, hX0, hY0,
    h55⟩ := h
  refine ⟨⟨(e 18 (by decide)).trans c18, (e 19 (by decide)).trans c19, (e 20 (by decide)).trans c20⟩, ?_,
    by rwa [e 49 (by decide)], e66, e67, e68, hp, hW, hhd, hst, hds, by rwa [e 33 (by decide)],
    hNR, by rwa [e 49 (by decide)], by rwa [e 23 (by decide)], by rwa [e 50 (by decide)],
    by rwa [e 54 (by decide)], hX, hY, hX0, hY0, by rwa [e 55 (by decide)]⟩
  unfold MgOk; rw [e 27 (by decide)]; exact hmg

/-- The cut's `c` alias (`cAl`): ghost 68 is `c`, region 3's base. -/
theorem cAl_ok {B : Cut2} {g : Nat → BitVec 64} {d : MachineData} (h3 : B.rs[3]? = some (20, 16))
    (hc : Clo m0 c g) (h68 : g 68 = c) :
    ∀ q ∈ cAl, q.1.eval (B.envAt k g d) = (B.envAt k g d).base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  intro q hq
  simp only [cAl, List.mem_singleton] at hq
  subst hq
  show g 68 = _
  rw [ScratchSort.base_of h3, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, h68, hc.2.2]


/-- `v`'s and the scratch's ranges are apart: a word of the scratch and a word of `v`. -/
theorem sv_apart (hpre : DriftSortPreP rt S σ eager sizes xs c sp m0) {o i n : Nat} (hn : 0 < n)
    (ho : o + n ≤ 8 * (reg m0 .rcx).toNat) (hi : i + n ≤ 8 * xs.length) :
    Apart (reg m0 .rdx + BitVec.ofNat 64 o) n (reg m0 .rdi + BitVec.ofNat 64 i) n := by
  have hb := pre_base hpre
  have hend := hb.v_end
  have hnws := hb.s_region.1.1
  unfold NoWrap at hnws
  have hap : Apart (reg m0 .rdi) (8 * xs.length) (reg m0 .rdx) (8 * (reg m0 .rcx).toNat) :=
    List.rel_of_pairwise_cons hb.regions.2 (List.mem_cons_self ..)
  unfold Apart at hap ⊢
  rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]
  omega

/-- **The merge's last `memcpy`**, from a loop's cut (born regions `4` to `6`, `clim3`): the scratch's
words `ys` (at its word `o`) fill the gap `G` after `P`; `P ++ ys ++ T` the merged words, the merge
done at `mf`. -/
theorem to_mf (hS : 816 ≤ S) (hpre : DriftSortPreP rt S σ eager sizes xs c sp m0) (hcpy : MemcpySpec (S - 816))
    {A : Cut2} {Q : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st s : MachineState}
    {Sy : SState} (hA : At2 k m0 816 (Out σ S m0) (Hv m0) A (Pq rt σ S m0 A Q) g st (rtRel σ.own)) (hcA : FrameCut A)
    {j4 j5 j6 : Nat} {L : List (Nat × Nat)} (hrsA : A.rs = rs0 ++ (j4, 8) :: (j5, 8) :: (j6, 8) :: L)
    (hbnA : A.born = [4, 5, 6]) (hm : Match (A.envAt k g st.data) Sy s.data) (hrsp : Sy.reg .rsp = some (.ptr 0 0))
    (hpc : Stop.Ok (A.envAt k g st.data) k s (.call "memcpy" 305))
    (hok : callOk2 [] [] [] A mf 4 Sy (writable A) clim3 [] = true)
    {W X Y N R rs ds P G T ys : List Nat} {o : Nat}
    (hctx : MCtx m0 sizes xs eager c sp g s.data.dmem W X Y N R rs ds)
    (hv : UsizesAt s.data.dmem (reg m0 .rdi) (W ++ P ++ G ++ T ++ N ++ R)) (hG : G.length = ys.length)
    (hys : UsizesAt s.data.dmem (reg m0 .rdx + BitVec.ofNat 64 (8 * o)) ys)
    (ho : o + ys.length ≤ (reg m0 .rcx).toNat) (hM : P ++ ys ++ T = mergeXY sizes X Y)
    (hrdi : reg s.data .rdi = reg m0 .rdi + BitVec.ofNat 64 (8 * (W.length + P.length)))
    (hrsi : reg s.data .rsi = reg m0 .rdx + BitVec.ofNat 64 (8 * o))
    (hrdx : reg s.data .rdx = BitVec.ofNat 64 (8 * ys.length)) :
    Eventually (step1 Host.exe) (fun st2 =>
      (∃ g', At2 k m0 816 (Out σ S m0) (Hv m0) mf (Pq rt σ S m0 mf (PMf m0 sizes xs eager c)) g' st2 (rtRel σ.own) ∧
        KeepM g g') ∨ Stp st2) s := by
  have hb := pre_base hpre
  have hend := hb.v_end
  obtain ⟨-, -, hregA, -, -⟩ := hA.p
  obtain ⟨hclo, hmg, h49, -, -, h68, hperm, hW, hhd, hst, hds, hN, hNR, hN49, h23, h50, h54, hX, hY, -, -, -⟩ :=
    hctx
  have hlen := hperm.length_eq
  have hMl := merge_length sizes X Y
  rw [← hM] at hMl
  have hl := hv.1
  simp only [List.length_append] at hlen hMl
  have e17 := ScratchSort.base17 hA
  have hlenv : W.length + P.length + G.length + T.length + N.length + R.length = xs.length := by omega
  have hWin : ScratchSort.Within (reg m0 .rdi + BitVec.ofNat 64 (8 * (W.length + P.length)), 8 * ys.length)
      (reg m0 .rdi, 8 * xs.length) := by
    unfold ScratchSort.Within; simp only; rw [toNat_add_ofNat _ _ (by omega)]; omega
  have hnws := hb.s_region.1.1
  unfold NoWrap at hnws
  have hsrc : ys = [] ∨ ScratchSort.InVS m0 xs (reg m0 .rdx + BitVec.ofNat 64 (8 * o), 8 * ys.length) := by
    rcases Nat.eq_zero_or_pos ys.length with h0 | h0
    · exact .inl (List.eq_nil_of_length_eq_zero h0)
    · refine .inr (.inr ?_)
      unfold ScratchSort.Within; simp only; rw [toNat_add_ofNat _ _ (by omega)]; omega
  have hst' : Apart (reg m0 .rdi + BitVec.ofNat 64 (8 * (W.length + P.length))) (8 * ys.length)
      (reg m0 .rdx + BitVec.ofNat 64 (8 * o)) (8 * ys.length) := by
    rcases Nat.eq_zero_or_pos ys.length with h0 | h0
    · unfold Apart; omega
    · exact apart_symm (sv_apart hpre (by omega) (by omega) (by omega))
  have hcl : ∀ r b n, (A.regions g)[r]? = some (b, n) → r ∈ A.born → ∀ i < n,
      InLim (A.envAt k g st.data) clim3 (b + BitVec.ofNat 64 i) := by
    intro r b n hbr hr i hi
    have hnw := hA.wf.noWrap r b n hbr
    have hbr' := hbr
    rw [Cut.regions_get, hrsA] at hbr'
    rw [hbnA] at hr
    have hq : (r, 0, n) ∈ clim3 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl <;>
        simp only [rs0, List.cons_append, List.nil_append, List.getElem?_cons_succ, List.getElem?_cons_zero,
          Option.map_some, Option.some.injEq, Prod.mk.injEq] at hbr' <;> obtain ⟨-, rfl⟩ := hbr' <;> decide
    exact ⟨(r, 0, n), hq, b, n, hbr, by simp only; rw [toNat_add_ofNat _ _ (by omega)]; omega,
      by simp only; rw [toNat_add_ofNat _ _ (by omega)]; omega⟩
  have hclv : ∀ a, InLim (A.envAt k g st.data) clim3 a → ScratchSort.VS m0 a := by
    intro a ⟨q, hq, b, sz, hbq, h1, h2⟩
    have hbq' : (A.regions g)[q.1]? = some (b, sz) := hbq
    rw [Cut.regions_get, hrsA] at hbq'
    simp only [clim3, List.mem_cons, List.not_mem_nil, or_false] at hq
    have key : q.1 ∈ A.born ∧ q.2.1 = 0 ∧ q.2.2 = sz := by
      rw [hbnA]
      rcases hq with rfl | rfl | rfl <;>
        simp only [rs0, List.cons_append, List.nil_append, List.getElem?_cons_succ, List.getElem?_cons_zero,
          Option.map_some, Option.some.injEq, Prod.mk.injEq] at hbq' <;> obtain ⟨-, rfl⟩ := hbq' <;> decide
    obtain ⟨hr, h0, hsz⟩ := key
    obtain ⟨i, hi, rfl⟩ := addr_of_range (b := b) (a := a) (by omega) (by omega)
    exact hregA.bornVS q.1 hr b sz hbq i (hsz ▸ hi)
  have hrcx := hA.fixed.regs .rdx
  obtain ⟨hreg, hba⟩ := rs0_regsOk hpre (B := mf) (g := gOf [] (A.envAt k g st.data)) rfl (by decide) rfl e17 hclo
  refine (ScratchSort.memcpy_at (Q' := fun g' d => PMf m0 sizes xs eager c g' d ∧ KeepM g g')
    hb hS hcpy hA hcA frameCut_mf (by decide) rfl hm hrsp hpc rfl hok hcl hclv
    hsrc (.inl hWin) hst' hrdi hrsi hrdx hys hreg hba
    (fun d2 hk2 q hq => by
      have hq' : q ∈ clos ++ cAl := hq
      rcases List.mem_append.mp hq' with hq | hq
      · exact clos_al hpre (B := mf) (g := gOf [] (A.envAt k g st.data)) rfl hclo hk2 (hA.fixed.regs .r9) q hq
      · exact cAl_ok (B := mf) rfl hclo h68 q hq)
    fun d2 hys2 hvs hfr _ => ⟨⟨hclo, hmg, h49, h68, W, P ++ ys ++ T, N, R, rs, ds, ?_, ?_, hW, hhd,
      stackAt_frame hst hds (by have := hb.stack.1; omega) hfr, hds, hN, hNR, hN49, ?_, h50, ?_, ?_⟩,
      gOf_none (by decide), gOf_none (by decide)⟩).mono fun _ h => h.imp (fun ⟨g', h⟩ => ⟨g', at2_and h⟩) id
  · have e : W ++ P ++ G ++ T ++ N ++ R = (W ++ P) ++ G ++ (T ++ N ++ R) := by simp only [List.append_assoc]
    rw [e] at hv
    have := UsizesAt.splice (M' := ys) hv (by simpa [Nat.mul_add] using hys2) hG.symm fun t ht hout => by
      simp only [List.length_append] at ht hout
      refine hvs _ (.inl ?_) fun h => ?_
      · rw [(pre_base hpre).2.2.1, inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)]; omega
      · rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega),
          toNat_add_ofNat _ _ (by omega)] at h
        omega
    simpa only [List.append_assoc] using this
  · rw [hM]
    refine List.Perm.trans ?_ hperm
    simp only [List.append_assoc]
    exact List.Perm.append_left W (((merge_perm sizes X Y).append_right _).trans
        (by simp only [List.append_assoc]; rfl))
  · show (g 23).toNat = _; simp only [List.length_append]; omega
  · show (g 54).toNat = _; simp only [List.length_append]; omega
  · rw [hM]; exact merge_sorted sizes hX hY

/-! ## The merge done -/

/-- **From `mf`**: the merge done, to the push or the merge loop's head. -/
theorem mf_step (hp : Placed code k) (hS : 816 ≤ S) (hpre : DriftSortPreP rt S σ eager sizes xs c sp m0)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 816 (Out σ S m0) (Hv m0) mf (Pq rt σ S m0 mf (PMf m0 sizes xs eager c)) g st (rtRel σ.own)) :
    Eventually (step1 Host.exe) (fun st =>
      (∃ g', At2 k m0 816 (Out σ S m0) (Hv m0) mh (Pq rt σ S m0 mh (PMh m0 sizes xs eager c)) g' st (rtRel σ.own) ∧
        ToMh g g') ∨
      ∃ g', At2 k m0 816 (Out σ S m0) (Hv m0) ps (Pq rt σ S m0 ps (PPs m0 sizes xs eager c)) g' st (rtRel σ.own) ∧
        g' 23 = g 23) st := by
  obtain ⟨-, -, -, -, hclo, hmg, h49, -, hD⟩ := hA.p
  have hr0 : (mf.envAt k g st.data).regions[0]? = some (rspOf m0 - BitVec.ofNat 64 816, 824) := by
    rw [← ScratchSort.base17 hA]; rfl
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hs⟩ := wMerge_stack
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, s33, s34⟩ := hs
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wMf ⟨trivial, trivial, trivial⟩
    ⟨fun s ⟨hm, hc, hpc⟩ => .done _ (.inr ⟨gOf (σMerged (.lit 1)) (mf.envAt k g st.data), ?_, gOf_none (by decide)⟩),
      fun s ⟨hm, hc, hpc⟩ => .done _ (.inl ⟨gOf (σMerged (.var 50)) (mf.envAt k g st.data), ?_,
          ⟨gOf_none (by decide), rfl⟩⟩), trivial⟩
  all_goals
    have h1 : (CmpOp.apply .ult .W64 (g 50) (BitVec.ofNat 64 1) ||
      CmpOp.apply .eq .W64 (g 50) (BitVec.ofNat 64 1)) = _ := hc.1
    rw [ult_toNat, eq_toNat, BitVec.toNat_ofNat] at h1
  · exact done_ps hpre hS hA frameCut_mf rfl hr0 hclo hmg h49 hD hm hpc okMfPs s33 (by
      simp only [Bool.or_eq_true, decide_eq_true_eq] at h1; omega)
  · exact done_mh hpre hS hA frameCut_mf rfl hr0 hclo hmg h49 hD hm hpc okMfMh s34 (by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at h1; omega)

end

end

end ProverAsm.Bus.X64.LayoutOf.StackOffsets.DriftSort
