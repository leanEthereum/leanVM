module

public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.Quicksort.EqEnd
public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.Quicksort.WalksP4
public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.Fill

/-!
# `quicksort`'s first partition: the right part's reversed copy

After `memcpy` of the left part (`cp1`), the scratch's right part, stored reversed at its end, is
copied back into `v` after the left part in its order: by sixteen words (`w16`), then four (`w4`),
then one (`w1`). `PRW` is the copy after `cc` words, `cur`'s words then `rcopy q cur cc`; `PW16`,
`PW4`, `PW1` add the loops' registers. `cp1_step`: from `cp1` to the loop its length picks. The left
part is shorter than `cur` (the pivot is not less than itself), so the copy is never empty: the
edges past it are refuted.
-/

namespace ProverAsm.Bus.X64.LayoutOf.StackOffsets.Quicksort

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Whir
open ProverX64V3Clmul.Verifier.StackOffsetsClosure0Closure06

set_option Elab.async false

@[expose] public section

variable {Stp : MachineState → Prop}

/-! ## The code's arithmetic -/

/-- Equal `BitVec.ofNat`s from equal remainders. -/
theorem ofNat_congr {x y : Nat} (h : x % 2 ^ 64 = y % 2 ^ 64) : BitVec.ofNat 64 x = BitVec.ofNat 64 y :=
  BitVec.eq_of_toNat_eq (by simpa only [BitVec.toNat_ofNat] using h)

theorem neg_ofNat {x : Nat} (h : x ≤ 2 ^ 64) : -BitVec.ofNat 64 x = BitVec.ofNat 64 (2 ^ 64 - x) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_neg, BitVec.toNat_ofNat]
  omega

/-- `a - b` of naturals, `b ≤ a`, in 64 bits. -/
theorem ofNat_sub' {a b : Nat} (h : b ≤ a) :
    BitVec.ofNat 64 (a - b) = BitVec.ofNat 64 a - BitVec.ofNat 64 b := by
  rw [eq_sub_iff_add_eq, ← BitVec.ofNat_add, Nat.sub_add_cancel h]

/-- `b + 8 n - 8 m` with the code's literal for `-8 m`. -/
theorem add_lit_words (b : BitVec 64) {n m c : Nat} (hm : m ≤ n)
    (hc : BitVec.ofNat 64 c = -(BitVec.ofNat 64 8 * BitVec.ofNat 64 m)) :
    b + BitVec.ofNat 64 c + BitVec.ofNat 64 (n * 8) = b + BitVec.ofNat 64 (8 * (n - m)) := by
  rw [hc, BitVec.ofNat_mul, BitVec.ofNat_mul, ofNat_sub' hm]
  ring

/-- `b + x - m` with the code's literal for `-m`. -/
theorem add_lit (b : BitVec 64) {x m c : Nat} (hm : m ≤ x) (hc : BitVec.ofNat 64 c = -BitVec.ofNat 64 m) :
    b + BitVec.ofNat 64 x + BitVec.ofNat 64 c = b + BitVec.ofNat 64 (x - m) := by
  rw [hc, ofNat_sub' hm]
  ring

/-- `x` with its low `k` bits cleared. -/
theorem and_low {x : Nat} (hx : x < 2 ^ 64) {k : Nat} (hk : k ≤ 64) :
    BitVec.ofNat 64 x &&& BitVec.ofNat 64 (2 ^ 64 - 2 ^ k) = BitVec.ofNat 64 (2 ^ k * (x / 2 ^ k)) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt (by have := Nat.two_pow_pos k; omega),
    StackOffsets.and_mask x 64 k hx hk, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mul_div_le x _) hx),
    Nat.mul_comm]

section
variable [Kraken.Labels] {E : Env}

theorem ev_sub (a b : Sym) : (Sym.bin .sub .W64 a b).eval E = a.eval E - b.eval E := by
  simp [Sym.eval, BinOp.apply, low, ext]

theorem ev_and (a b : Sym) : (Sym.bin .and .W64 a b).eval E = a.eval E &&& b.eval E := by
  simp [Sym.eval, BinOp.apply, low, ext]

theorem ev_neg (a : Sym) : (Sym.un .neg .W64 a).eval E = -a.eval E := by
  simp [Sym.eval, UnOp.apply, low, ext]

theorem ev_shl3 (a : Sym) : (Sym.bin .shl .W64 a (.lit 3)).eval E = a.eval E * BitVec.ofNat 64 8 := by
  show BinOp.apply .shl .W64 (a.eval E) (BitVec.ofNat 64 3) = _
  simp only [BinOp.apply, low, ext, shiftCount, shiftMask, Width.bits, BitVec.setWidth_eq]
  rw [show (BitVec.setWidth 8 (BitVec.ofNat 64 3)).toNat &&& 63 = 3 by decide, BitVec.shiftLeft_eq_mul_twoPow]
  rfl

/-- The right part's length, `n - l`, as the code computes it. -/
theorem ev_rlen {n l : Nat} (h23 : E.vars 23 = BitVec.ofNat 64 n) (h32 : E.vars 32 = BitVec.ofNat 64 l)
    (hl : l ≤ n) :
    (Sym.bin .sub .W64 (.var 23) (.var 32)).eval E = BitVec.ofNat 64 (n - l) := by
  rw [ev_sub]
  show E.vars 23 - E.vars 32 = _
  rw [h23, h32, ofNat_sub' hl]

/-- Two counts compared. -/
theorem ev_ultN {a b : Sym} {x y : Nat} (ha : a.eval E = BitVec.ofNat 64 x) (hb : b.eval E = BitVec.ofNat 64 y)
    (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) : (SBool.cmp .ult .W64 a b).eval E = decide (x < y) := by
  rw [ev_ult, ha, hb, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]

/-- Two words of `v` or two counts compared for equality. -/
theorem ev_eqN {a b : Sym} {x y : Nat} (ha : a.eval E = BitVec.ofNat 64 x) (hb : b.eval E = BitVec.ofNat 64 y)
    (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) : (SBool.cmp .eq .W64 a b).eval E = decide (x = y) := by
  rw [ev_eq64, ha, hb]
  simp only [decide_eq_decide]
  exact ⟨fun h => by
    have := congrArg BitVec.toNat h
    rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at this,
    fun h => by rw [h]⟩

end

/-! ## The copy's facts -/

/-- `cur`'s words after the left part's copy to its start and `cc` words of the right part copied
after it. -/
abbrev rcopy (q : Nat → Bool) (cur : List Nat) (cc : Nat) : List Nat :=
  cur.filter q ++ (cur.filter fun x => !q x).take cc ++ cur.drop ((cur.filter q).length + cc)

theorem rcopy_zero (q : Nat → Bool) (cur : List Nat) : rcopy q cur 0 = lcopy q cur := by
  simp only [rcopy, lcopy, List.take_zero, List.append_nil, Nat.add_zero]

/-- **A partition's right part's copy after `cc` words**, with the side `q`: `cur`'s words
`rcopy q cur cc`, the right part's length (ghost 66). -/
def PRW [Kraken.Labels] (q : Nat → Bool) (L ℓ : Nat) (m0 : MachineData) (sizes xs A cur B : List Nat)
    (e c sp : BitVec 64) (pp cc : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PCW q L ℓ m0 sizes xs A cur B e c sp pp (rcopy q cur cc) g d ∧
    g 66 = BitVec.ofNat 64 (cur.filter fun x => !q x).length ∧ cc ≤ (cur.filter fun x => !q x).length

/-- **The copy by sixteen words** (`w16`) after `cc` words, a multiple of `16`, sixteen more left
before the last multiple of `16`: the scratch's end less `32` bytes (ghost 61), `-cc` (62), `v + 96`
past the copied words (63), the multiple of `16` and its negation (65, 64), the regions' bases (67,
68): the scratch's `16` words before the copied ones, `v`'s `16` words after them. -/
def PW16 [Kraken.Labels] (q : Nat → Bool) (L ℓ : Nat) (m0 : MachineData) (sizes xs A cur B : List Nat)
    (e c sp : BitVec 64) (pp cc : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PRW q L ℓ m0 sizes xs A cur B e c sp pp cc g d ∧
    g 61 = reg m0 .rdx + BitVec.ofNat 64 (8 * (cur.length - 4)) ∧ g 62 = -BitVec.ofNat 64 cc ∧
    g 63 = g 22 + BitVec.ofNat 64 (8 * ((cur.filter q).length + cc + 12)) ∧
    g 65 = BitVec.ofNat 64 (16 * ((cur.filter fun x => !q x).length / 16)) ∧
    g 64 = -BitVec.ofNat 64 (16 * ((cur.filter fun x => !q x).length / 16)) ∧
    g 67 = reg m0 .rdx + BitVec.ofNat 64 (8 * (cur.length - cc - 16)) ∧
    g 68 = g 22 + BitVec.ofNat 64 (8 * ((cur.filter q).length + cc)) ∧
    cc % 16 = 0 ∧ cc + 16 ≤ 16 * ((cur.filter fun x => !q x).length / 16)

/-- **The copy by four words** (`w4`) after `cc` words, four more left before the last multiple of
`4`: the scratch's `4` words before the copied ones (ghosts 61, 67), `cc` (62), `v` past the left
part (63), the multiple of `4` (65), `v`'s `4` words after the copied ones (68). -/
def PW4 [Kraken.Labels] (q : Nat → Bool) (L ℓ : Nat) (m0 : MachineData) (sizes xs A cur B : List Nat)
    (e c sp : BitVec 64) (pp cc : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PRW q L ℓ m0 sizes xs A cur B e c sp pp cc g d ∧
    g 61 = reg m0 .rdx + BitVec.ofNat 64 (8 * (cur.length - cc - 4)) ∧ g 62 = BitVec.ofNat 64 cc ∧
    g 63 = g 22 + BitVec.ofNat 64 (8 * (cur.filter q).length) ∧
    g 65 = BitVec.ofNat 64 (4 * ((cur.filter fun x => !q x).length / 4)) ∧ g 67 = g 61 ∧
    g 68 = g 22 + BitVec.ofNat 64 (8 * ((cur.filter q).length + cc)) ∧
    cc % 4 = 0 ∧ cc + 4 ≤ 4 * ((cur.filter fun x => !q x).length / 4)

/-- **The copy by one word** (`w1`) after `cc` words, one more left: the scratch's word before the
copied ones (ghosts 61, 67), `v`'s index after them (62) and its word (68). -/
def PW1 [Kraken.Labels] (q : Nat → Bool) (L ℓ : Nat) (m0 : MachineData) (sizes xs A cur B : List Nat)
    (e c sp : BitVec 64) (pp cc : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PRW q L ℓ m0 sizes xs A cur B e c sp pp cc g d ∧
    g 61 = reg m0 .rdx + BitVec.ofNat 64 (8 * (cur.length - cc - 1)) ∧
    g 62 = BitVec.ofNat 64 ((cur.filter q).length + cc) ∧ g 67 = g 61 ∧
    g 68 = g 22 + BitVec.ofNat 64 (8 * ((cur.filter q).length + cc)) ∧
    cc + 1 ≤ (cur.filter fun x => !q x).length

/-- The first partition's left part is shorter than `cur`: the pivot is not less than itself. -/
theorem left_lt {sizes cur : List Nat} {pp : Nat} (h : pp < cur.length) :
    (cur.filter (qP sizes cur pp)).length < cur.length :=
  List.length_filter_lt_length_iff_exists.mpr ⟨_, getD_mem h, by
    show ¬ltP sizes (cur.getD pp 0) (cur.getD pp 0) = true
    rw [ltP_self]; decide⟩

theorem rcopy_length (q : Nat → Bool) (cur : List Nat) {cc : Nat}
    (h : cc ≤ (cur.filter fun x => !q x).length) : (rcopy q cur cc).length = cur.length := by
  have := List.length_eq_length_filter_add (l := cur) q
  simp only [rcopy, List.length_append, List.length_take, List.length_drop]
  omega

/-- `rcopy` around the `w` words a copy writes: before it, `cur`'s words there; after it, the right
part's. -/
theorem rcopy_split (q : Nat → Bool) (cur : List Nat) (cc w : Nat) :
    rcopy q cur cc = (cur.filter q ++ (cur.filter fun x => !q x).take cc) ++
      (cur.drop ((cur.filter q).length + cc)).take w ++
        (cur.drop ((cur.filter q).length + cc)).drop w ∧
    rcopy q cur (cc + w) = (cur.filter q ++ (cur.filter fun x => !q x).take cc) ++
      ((cur.filter fun x => !q x).drop cc).take w ++
        (cur.drop ((cur.filter q).length + cc)).drop w := by
  refine ⟨by simp only [rcopy, List.append_assoc, List.take_append_drop], ?_⟩
  have hd : (cur.drop ((cur.filter q).length + cc)).drop w =
      cur.drop ((cur.filter q).length + (cc + w)) := by
    rw [List.drop_drop]; congr 1; omega
  rw [hd, rcopy, List.take_add]
  simp only [List.append_assoc]

/-- The whole right part copied: `cur` with its left part first and its right part after. -/
theorem rcopy_all (q : Nat → Bool) (cur : List Nat) :
    rcopy q cur (cur.filter fun x => !q x).length = cur.filter q ++ cur.filter fun x => !q x := by
  have := List.length_eq_length_filter_add (l := cur) q
  simp only [rcopy, List.take_length]
  rw [List.drop_eq_nil_of_le (by omega :
    cur.length ≤ (cur.filter q).length + (cur.filter fun x => !q x).length), List.append_nil]

/-- The left part and the right part are a permutation of `cur`. -/
theorem split_perm (q : Nat → Bool) (cur : List Nat) :
    (cur.filter q ++ cur.filter fun x => !q x).Perm cur :=
  List.filter_append_perm q cur

theorem frameCut_w16 : FrameCut w16 := ⟨rfl, fun q hq => by simpa [w16, cpCut] using hq⟩
theorem frameCut_w4 : FrameCut w4 := ⟨rfl, fun q hq => by simpa [w4, cpCut] using hq⟩
theorem frameCut_w1 : FrameCut w1 := ⟨rfl, fun q hq => by simpa [w1, cpCut] using hq⟩

section
variable [Host] {rt : Runtime} {S L : Nat} {σ : RtState} {sizes xs : List Nat}
  {e c sp : BitVec 64} {m0 : MachineData} {k : Nat}

/-- **The facts after a scan at other ghosts** that agree on the loop's, the pivot's, `sizes`', the
left count's. -/
theorem PCW.ghosts {q : Nat → Bool} {L' ℓ pp : Nat} {A cur B w : List Nat} {g g' : Nat → BitVec 64}
    {d : MachineData} (h : PCW q L' ℓ m0 sizes xs A cur B e c sp pp w g d)
    (f : ∀ j, j ∈ lfJ ++ [28, 32, 43, 44] → g' j = g j) :
    PCW q L' ℓ m0 sizes xs A cur B e c sp pp w g' d := by
  obtain ⟨⟨e18, e19, e20, e21, e42⟩, ⟨e22, e23, hv, hperm, hks⟩, h33, e25, hℓ, hℓL, hanc, hℓ0, hpv,
    e28, e43, e44, e32, hparts⟩ := h
  have fl : ∀ j, j ∈ lfJ → g' j = g j := fun j hj => f j (List.mem_append_left _ hj)
  exact ⟨⟨by rw [fl 18 (by simp)]; exact e18, by rw [fl 19 (by simp)]; exact e19,
    by rw [fl 20 (by simp)]; exact e20, by rw [fl 21 (by simp)]; exact e21,
    by rw [fl 42 (by simp)]; exact e42⟩,
    ⟨by rw [fl 22 (by simp)]; exact e22, by rw [fl 23 (by simp)]; exact e23, hv, hperm, hks⟩, h33,
    by rw [fl 25 (by simp)]; exact e25, hℓ, hℓL, by unfold Anc; rw [fl 24 (by simp)]; exact hanc, hℓ0,
    hpv.ghosts fl, by rw [f 28 (by simp)]; exact e28, by rw [f 43 (by simp)]; exact e43,
    by rw [f 44 (by simp)]; exact e44, by rw [f 32 (by simp)]; exact e32, hparts⟩

/-- **The facts after a scan across a change of memory** that keeps `v` and the scratch. -/
theorem PCW.keep (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) {q : Nat → Bool} {L' ℓ pp : Nat}
    {A cur B w : List Nat} {g : Nat → BitVec 64} {d d' : MachineData}
    (h : PCW q L' ℓ m0 sizes xs A cur B e c sp pp w g d) (hw : w.length = cur.length)
    (hk : ∀ a, VS m0 a → d'.dmem.get? a = d.dmem.get? a) :
    PCW q L' ℓ m0 sizes xs A cur B e c sp pp w g d' := by
  obtain ⟨hclo, ⟨e22, e23, hv, hperm, hks⟩, h33, e25, hℓ, hℓL, hanc, hℓ0, hpv, e28, e43, e44, e32,
    hparts⟩ := h
  have hlen : (A ++ cur ++ B).length = xs.length := hperm.length_eq
  simp only [List.length_append] at hlen
  have := (pre_parts hpre).2.2.2.2.2.2.1
  exact ⟨hclo, ⟨e22, e23, StackOffsets.UsizesAt.of_eq hv fun i hi => hk _ (v_vs hpre (by
    simp only [List.length_append, hw] at hi; omega)), hperm, hks⟩, h33, e25, hℓ, hℓL, hanc, hℓ0,
    hpv, e28, e43, e44, e32, hparts.keep hpre (by simp) (by omega) hk⟩

/-- **The copy's facts at other ghosts** that agree on `PCW`'s and the right part's length. -/
theorem PRW.ghosts {q : Nat → Bool} {L' ℓ pp cc : Nat} {A cur B : List Nat} {g g' : Nat → BitVec 64}
    {d : MachineData} (h : PRW q L' ℓ m0 sizes xs A cur B e c sp pp cc g d)
    (f : ∀ j, j ∈ lfJ ++ [28, 32, 43, 44, 66] → g' j = g j) :
    PRW q L' ℓ m0 sizes xs A cur B e c sp pp cc g' d :=
  ⟨h.1.ghosts fun j hj => f j
      (by simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hj ⊢; omega),
    by rw [f 66 (by simp)]; exact h.2.1, h.2.2⟩

/-- **The copy's facts across a change of memory** that keeps `v` and the scratch. -/
theorem PRW.keep (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) {q : Nat → Bool} {L' ℓ pp cc : Nat}
    {A cur B : List Nat} {g : Nat → BitVec 64} {d d' : MachineData}
    (h : PRW q L' ℓ m0 sizes xs A cur B e c sp pp cc g d)
    (hk : ∀ a, VS m0 a → d'.dmem.get? a = d.dmem.get? a) :
    PRW q L' ℓ m0 sizes xs A cur B e c sp pp cc g d' :=
  ⟨h.1.keep hpre (rcopy_length q cur h.2.2) hk, h.2⟩

/-- **The copy before its first word**, from the facts after the left part's copy, at ghosts that
agree on theirs and hold the right part's length. -/
theorem PRW.of_pcp {q : Nat → Bool} {L' ℓ pp : Nat} {A cur B : List Nat} {g g' : Nat → BitVec 64}
    {d : MachineData} (h : PCPW q L' ℓ m0 sizes xs A cur B e c sp pp g d)
    (f : ∀ j, j ∈ lfJ ++ [28, 32, 43, 44] → g' j = g j)
    (h66 : g' 66 = BitVec.ofNat 64 (cur.filter fun x => !q x).length) :
    PRW q L' ℓ m0 sizes xs A cur B e c sp pp 0 g' d :=
  ⟨by rw [rcopy_zero]; exact h.ghosts f, h66, Nat.zero_le _⟩

/-! ## The copies' regions -/

/-- **A copy's regions**: the scratch's `w` words from its word `j` (region 5, ghost 67) and `cur`'s
`w` words from its word `j'` (region 6, ghost 68). -/
theorem cp_regs (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) {B : Cut2} {w : Nat} (hw : 0 < w)
    (hrs : B.rs = rs0 ++ [(67, 8 * w), (68, 8 * w)]) (hb : B.born = [5, 6])
    (hro : 0 ∉ B.ro ∧ 1 ∈ B.ro ∧ 2 ∈ B.ro ∧ 3 ∈ B.ro ∧ 4 ∈ B.ro ∧ 5 ∉ B.ro ∧ 6 ∉ B.ro)
    {g : Nat → BitVec 64} {A cur B' : List Nat} (hperm : (A ++ cur ++ B').Perm xs) (hclo : Clo m0 e c g)
    (e17 : g 17 = rspOf m0 - BitVec.ofNat 64 128)
    (e22 : g 22 = reg m0 .rdi + BitVec.ofNat 64 (8 * A.length)) {j j' : Nat}
    (e67 : g 67 = reg m0 .rdx + BitVec.ofNat 64 (8 * j)) (e68 : g 68 = g 22 + BitVec.ofNat 64 (8 * j'))
    (hj : j + w ≤ cur.length) (hj' : j' + w ≤ cur.length) :
    RegsOk σ S m0 B g ∧ BornApart B g := by
  obtain ⟨-, -, -, -, -, -, hrcx, -⟩ := pre_parts hpre
  have hlen : (A ++ cur ++ B').length = xs.length := hperm.length_eq
  simp only [List.length_append] at hlen
  have hrcx' : cur.length ≤ (reg m0 .rcx).toNat := by omega
  have r5 : (B.regions g)[5]? = some (g 67, 8 * w) := by rw [Cut.regions_get, hrs]; rfl
  have r6 : (B.regions g)[6]? = some (g 68, 8 * w) := by rw [Cut.regions_get, hrs]; rfl
  refine regs_of hpre hclo e17 (by rw [hrs]; rfl) ⟨hro.1, hro.2.1, hro.2.2.1, hro.2.2.2.1, hro.2.2.2.2.1⟩
    (by rw [hb]; decide) (fun r hr b n hbr => ?_) (fun r r2 b b2 n n2 hlt hr hr2 hb' hb2 => ?_)
  · have hr' : r = 5 ∨ r = 6 := by
      by_contra h
      rw [Cut.regions_get, hrs, List.getElem?_eq_none (by simp [rs0]; omega)] at hbr
      cases hbr
    rcases hr' with rfl | rfl
    · rw [r5] at hbr
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbr).symm
      rw [e67]
      exact s_born hpre hro.2.2.2.2.2.1 (by rw [hb]; simp) hw (by omega)
    · rw [r6] at hbr
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbr).symm
      rw [e68, e22]
      exact cur_born hpre hperm hro.2.2.2.2.2.2 (by rw [hb]; simp) hw hj'
  · rw [hb] at hr hr2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr hr2
    obtain ⟨rfl, rfl⟩ : r = 5 ∧ r2 = 6 := by omega
    rw [r5] at hb'
    rw [r6] at hb2
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb').symm
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb2).symm
    rw [e67, e68, e22, cur_addr]
    exact Apart.symm' (vs_apart hpre (by omega) (by omega) hw hw)

/-! ## A leaf at the copies' cuts -/

/-- The copies' alias at a ghost's word: `v + 8 x` at region `r`'s offset `o`. -/
theorem al_eq {B' : Cut2} {g : Nat → BitVec 64} {d : MachineData} {s : Sym} {j r n : Nat} {o : Int}
    (h : B'.rs[r]? = some (j, n)) (hs : s.eval (B'.envAt k g d) = g j + BitVec.ofInt 64 o) :
    s.eval (B'.envAt k g d) = (B'.envAt k g d).base r + BitVec.ofInt 64 o := by
  rw [base_of h]
  exact hs

/-- **A leaf at a copy's cut** (`Bc`, `w` words a round), its facts `Q'` at the leaf's state, given
the copy's facts with the regions' bases (ghosts 67, 68) and the aliases past the closure's. -/
theorem to_cpc (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) (hS : 128 ≤ S) {A' Bc : Cut2}
    {Q Q' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    {Sy : SState} (hA : At2 k m0 128 (Out σ S m0) (Hv m0) A' (Pq rt σ S m0 A' Q) g st (rtRel σ.own))
    (hcA : FrameCut A') (hcB : FrameCut Bc) (hdB : (0, 0, 128) ∈ Bc.dirty) (hbd : Bc.bounds = [])
    {w : Nat} (hw : 0 < w) (hrs : Bc.rs = rs0 ++ [(67, 8 * w), (68, 8 * w)]) (hb : Bc.born = [5, 6])
    (hro : 0 ∉ Bc.ro ∧ 1 ∈ Bc.ro ∧ 2 ∈ Bc.ro ∧ 3 ∈ Bc.ro ∧ 4 ∈ Bc.ro ∧ 5 ∉ Bc.ro ∧ 6 ∉ Bc.ro)
    {al : List (Sym × Nat × Int)} (halB : Bc.aliases = clos2 ++ al)
    (hm : Match (A'.envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + Bc.i))
    {σ' : List (Nat × Sym)} {p : Nat} (hok : edgeOkF 18 σ' A' Bc p Sy (writable A') = true)
    (hk' : Keeps σ S m0 st'.data.dmem) {q : Nat → Bool} {ℓ pp cc : Nat} {A cur B : List Nat}
    (hP : PRW q L ℓ m0 sizes xs A cur B e c sp pp cc (gOf σ' (A'.envAt k g st.data)) st'.data)
    {j j' : Nat} (e67 : gOf σ' (A'.envAt k g st.data) 67 = reg m0 .rdx + BitVec.ofNat 64 (8 * j))
    (e68 : gOf σ' (A'.envAt k g st.data) 68 =
      gOf σ' (A'.envAt k g st.data) 22 + BitVec.ofNat 64 (8 * j'))
    (hj : j + w ≤ cur.length) (hj' : j' + w ≤ cur.length)
    (hal : ∀ a ∈ al, a.1.eval (Bc.envAt k (gOf σ' (A'.envAt k g st.data)) st'.data) =
      (Bc.envAt k (gOf σ' (A'.envAt k g st.data)) st'.data).base a.2.1 + BitVec.ofInt 64 a.2.2)
    (hQ : Q' (gOf σ' (A'.envAt k g st.data)) st'.data) :
    At2 k m0 128 (Out σ S m0) (Hv m0) Bc (Pq rt σ S m0 Bc Q') (gOf σ' (A'.envAt k g st.data)) st' (rtRel σ.own) := by
  have e17 := e17_edge hA hok
  obtain ⟨⟨hclo, ⟨e22, -, -, hperm, -⟩, -⟩, -⟩ := hP
  obtain ⟨hreg', hba'⟩ := cp_regs hpre hw hrs hb hro hperm hclo e17 e22 e67 e68 hj hj'
  refine next_at hpre hS hA hcA hcB hdB hm hpc hok hreg' hba' (fun a ha => ?_)
    (fun a ha => by rw [hbd] at ha; cases ha) hQ
  rw [halB] at ha
  rcases List.mem_append.mp ha with ha | ha
  · exact clos2_al hpre (B := Bc) (by rw [hrs]; rfl) e17 hclo hk' a ha
  · exact hal a ha

/-- `v`'s length, below `2^64`. -/
theorem cur_lt {A cur B : List Nat} (hpre : QuicksortPre rt S σ L sizes xs e c sp m0)
    (hperm : (A ++ cur ++ B).Perm xs) : cur.length < 2 ^ 64 := by
  have := v_end hpre; have hlen := hperm.length_eq; simp only [List.length_append] at hlen; omega

/-- **A leaf at a copy by sixteen words** (`Bc`: `w16` or `x16`), its facts `Q'` at the leaf's
state, given the copy's (`PW16`). -/
theorem to_c16 (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) (hS : 128 ≤ S) {A' Bc : Cut2}
    {Q Q' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    {Sy : SState} (hA : At2 k m0 128 (Out σ S m0) (Hv m0) A' (Pq rt σ S m0 A' Q) g st (rtRel σ.own))
    (hcA : FrameCut A') (hcB : FrameCut Bc) (hdB : (0, 0, 128) ∈ Bc.dirty) (hbd : Bc.bounds = [])
    (hrs : Bc.rs = rs0 ++ [(67, 8 * 16), (68, 8 * 16)]) (hb : Bc.born = [5, 6])
    (hro : 0 ∉ Bc.ro ∧ 1 ∈ Bc.ro ∧ 2 ∈ Bc.ro ∧ 3 ∈ Bc.ro ∧ 4 ∈ Bc.ro ∧ 5 ∉ Bc.ro ∧ 6 ∉ Bc.ro)
    (halB : Bc.aliases = clos2 ++ [(add64 (.var 61) (mul8 (.var 62)), 5, 96), (.var 63, 6, 96)])
    (hm : Match (A'.envAt k g st.data) Sy st'.data)
    (hpc : st'.pc = Host.addrOf (k + Bc.i)) {σ' : List (Nat × Sym)} {p : Nat}
    (hok : edgeOkF 18 σ' A' Bc p Sy (writable A') = true) (hk' : Keeps σ S m0 st'.data.dmem)
    {q : Nat → Bool} {ℓ pp cc : Nat} {A cur B : List Nat}
    (hP : PW16 q L ℓ m0 sizes xs A cur B e c sp pp cc (gOf σ' (A'.envAt k g st.data)) st'.data)
    (hQ : Q' (gOf σ' (A'.envAt k g st.data)) st'.data) :
    At2 k m0 128 (Out σ S m0) (Hv m0) Bc (Pq rt σ S m0 Bc Q') (gOf σ' (A'.envAt k g st.data)) st' (rtRel σ.own) := by
  set g' := gOf σ' (A'.envAt k g st.data) with hg'
  obtain ⟨⟨⟨-, ⟨-, -, -, hperm, -⟩, -⟩, -, hcr⟩, e61, e62, e63, -, -, e67, e68, -, hc16⟩ :=
    _root_.id hP
  have hlr := List.length_eq_length_filter_add (l := cur) q
  have hrl : 16 * ((cur.filter fun x => !q x).length / 16) ≤ (cur.filter fun x => !q x).length :=
    Nat.mul_div_le _ _
  have hn := cur_lt hpre hperm
  refine to_cpc hpre hS hA hcA hcB hdB hbd (w := 16) (by decide) hrs hb hro halB
    hm hpc hok hk' hP.1 e67 e68 (by omega) (by omega) (fun a ha => ?_) hQ
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl
  · refine al_eq (j := 67) (n := 128) (by rw [hrs]; rfl) ?_
    rw [ev_add, ev_mul8]
    show g' 61 + g' 62 * BitVec.ofNat 64 8 = g' 67 + BitVec.ofInt 64 96
    rw [e61, e62, e67, neg_ofNat (by omega), ofNat_mul8',
      show BitVec.ofInt 64 96 = BitVec.ofNat 64 96 from rfl, addr_add, addr_add]
    congr 1
    exact ofNat_congr (by omega)
  · refine al_eq (j := 68) (n := 128) (by rw [hrs]; rfl) ?_
    show g' 63 = g' 68 + BitVec.ofInt 64 96
    rw [e63, e68, show BitVec.ofInt 64 96 = BitVec.ofNat 64 96 from rfl, addr_add, Nat.mul_add]

/-- **A leaf at `w16`**, its facts at the leaf's state. -/
theorem to_w16 (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) (hS : 128 ≤ S) {A' : Cut2}
    {Q : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    {Sy : SState} (hA : At2 k m0 128 (Out σ S m0) (Hv m0) A' (Pq rt σ S m0 A' Q) g st (rtRel σ.own))
    (hcA : FrameCut A') (hm : Match (A'.envAt k g st.data) Sy st'.data)
    (hpc : st'.pc = Host.addrOf (k + w16.i)) {σ' : List (Nat × Sym)} {p : Nat}
    (hok : edgeOkF 18 σ' A' w16 p Sy (writable A') = true) (hk' : Keeps σ S m0 st'.data.dmem)
    {q : Nat → Bool} {ℓ pp cc : Nat} {A cur B : List Nat}
    (hP : PW16 q L ℓ m0 sizes xs A cur B e c sp pp cc (gOf σ' (A'.envAt k g st.data)) st'.data) :
    At2 k m0 128 (Out σ S m0) (Hv m0) w16 (Pq rt σ S m0 w16 (PW16 q L ℓ m0 sizes xs A cur B e c sp pp cc))
      (gOf σ' (A'.envAt k g st.data)) st' (rtRel σ.own) :=
  to_c16 hpre hS hA hcA frameCut_w16 (by decide) rfl rfl rfl (by decide) rfl hm hpc hok hk' hP hP

/-- **A leaf at `w4`**, its facts at the leaf's state. -/
theorem to_w4 (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) (hS : 128 ≤ S) {A' : Cut2}
    {Q : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    {Sy : SState} (hA : At2 k m0 128 (Out σ S m0) (Hv m0) A' (Pq rt σ S m0 A' Q) g st (rtRel σ.own))
    (hcA : FrameCut A') (hm : Match (A'.envAt k g st.data) Sy st'.data)
    (hpc : st'.pc = Host.addrOf (k + w4.i)) {σ' : List (Nat × Sym)} {p : Nat}
    (hok : edgeOkF 18 σ' A' w4 p Sy (writable A') = true) (hk' : Keeps σ S m0 st'.data.dmem)
    {q : Nat → Bool} {ℓ pp cc : Nat} {A cur B : List Nat}
    (hP : PW4 q L ℓ m0 sizes xs A cur B e c sp pp cc (gOf σ' (A'.envAt k g st.data)) st'.data) :
    At2 k m0 128 (Out σ S m0) (Hv m0) w4 (Pq rt σ S m0 w4 (PW4 q L ℓ m0 sizes xs A cur B e c sp pp cc))
      (gOf σ' (A'.envAt k g st.data)) st' (rtRel σ.own) := by
  set g' := gOf σ' (A'.envAt k g st.data) with hg'
  obtain ⟨⟨⟨-, ⟨-, -, -, hperm, -⟩, -⟩, -, hcr⟩, e61, e62, e63, -, e67, e68, -, hc4⟩ := _root_.id hP
  have hlr := List.length_eq_length_filter_add (l := cur) q
  have hrl : 4 * ((cur.filter fun x => !q x).length / 4) ≤ (cur.filter fun x => !q x).length :=
    Nat.mul_div_le _ _
  have z0 : BitVec.ofInt 64 0 = 0#64 := rfl
  refine to_cpc hpre hS hA hcA frameCut_w4 (by decide) rfl (w := 4) (by decide) rfl rfl (by decide) rfl
    hm hpc hok hk' hP.1 (e67.trans e61) e68 (by omega) (by omega) (fun a ha => ?_) hP
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl
  · refine al_eq (j := 67) (n := 32) rfl ?_
    show g' 61 = g' 67 + BitVec.ofInt 64 0
    rw [z0, BitVec.add_zero, e67]
  · refine al_eq (j := 68) (n := 32) rfl ?_
    rw [ev_add, ev_mul8]
    show g' 63 + g' 62 * BitVec.ofNat 64 8 = g' 68 + BitVec.ofInt 64 0
    rw [z0, BitVec.add_zero, e63, e62, e68, ofNat_mul8', addr_add, ← Nat.mul_add]

/-- **A leaf at a copy by one word** (`Bc`: `w1` or `x1`), its facts `Q'` at the leaf's state, given
the copy's (`PW1`). -/
theorem to_c1 (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) (hS : 128 ≤ S) {A' Bc : Cut2}
    {Q Q' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    {Sy : SState} (hA : At2 k m0 128 (Out σ S m0) (Hv m0) A' (Pq rt σ S m0 A' Q) g st (rtRel σ.own))
    (hcA : FrameCut A') (hcB : FrameCut Bc) (hdB : (0, 0, 128) ∈ Bc.dirty) (hbd : Bc.bounds = [])
    (hrs : Bc.rs = rs0 ++ [(67, 8 * 1), (68, 8 * 1)]) (hb : Bc.born = [5, 6])
    (hro : 0 ∉ Bc.ro ∧ 1 ∈ Bc.ro ∧ 2 ∈ Bc.ro ∧ 3 ∈ Bc.ro ∧ 4 ∈ Bc.ro ∧ 5 ∉ Bc.ro ∧ 6 ∉ Bc.ro)
    (halB : Bc.aliases = clos2 ++ [(.var 61, 5, 0), (add64 (.var 22) (mul8 (.var 62)), 6, 0)])
    (hm : Match (A'.envAt k g st.data) Sy st'.data)
    (hpc : st'.pc = Host.addrOf (k + Bc.i)) {σ' : List (Nat × Sym)} {p : Nat}
    (hok : edgeOkF 18 σ' A' Bc p Sy (writable A') = true) (hk' : Keeps σ S m0 st'.data.dmem)
    {q : Nat → Bool} {ℓ pp cc : Nat} {A cur B : List Nat}
    (hP : PW1 q L ℓ m0 sizes xs A cur B e c sp pp cc (gOf σ' (A'.envAt k g st.data)) st'.data)
    (hQ : Q' (gOf σ' (A'.envAt k g st.data)) st'.data) :
    At2 k m0 128 (Out σ S m0) (Hv m0) Bc (Pq rt σ S m0 Bc Q') (gOf σ' (A'.envAt k g st.data)) st' (rtRel σ.own) := by
  set g' := gOf σ' (A'.envAt k g st.data) with hg'
  obtain ⟨⟨⟨-, ⟨-, -, -, hperm, -⟩, -⟩, -, hcr⟩, e61, e62, e67, e68, hc1⟩ := _root_.id hP
  have hlr := List.length_eq_length_filter_add (l := cur) q
  have z0 : BitVec.ofInt 64 0 = 0#64 := rfl
  refine to_cpc hpre hS hA hcA hcB hdB hbd (w := 1) (by decide) hrs hb hro halB
    hm hpc hok hk' hP.1 (e67.trans e61) e68 (by omega) (by omega) (fun a ha => ?_) hQ
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl
  · refine al_eq (j := 67) (n := 8) (by rw [hrs]; rfl) ?_
    show g' 61 = g' 67 + BitVec.ofInt 64 0
    rw [z0, BitVec.add_zero, e67]
  · refine al_eq (j := 68) (n := 8) (by rw [hrs]; rfl) ?_
    rw [ev_add, ev_mul8]
    show g' 22 + g' 62 * BitVec.ofNat 64 8 = g' 68 + BitVec.ofInt 64 0
    rw [z0, BitVec.add_zero, e62, e68, ofNat_mul8']

/-- **A leaf at `w1`**, its facts at the leaf's state. -/
theorem to_w1 (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) (hS : 128 ≤ S) {A' : Cut2}
    {Q : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    {Sy : SState} (hA : At2 k m0 128 (Out σ S m0) (Hv m0) A' (Pq rt σ S m0 A' Q) g st (rtRel σ.own))
    (hcA : FrameCut A') (hm : Match (A'.envAt k g st.data) Sy st'.data)
    (hpc : st'.pc = Host.addrOf (k + w1.i)) {σ' : List (Nat × Sym)} {p : Nat}
    (hok : edgeOkF 18 σ' A' w1 p Sy (writable A') = true) (hk' : Keeps σ S m0 st'.data.dmem)
    {q : Nat → Bool} {ℓ pp cc : Nat} {A cur B : List Nat}
    (hP : PW1 q L ℓ m0 sizes xs A cur B e c sp pp cc (gOf σ' (A'.envAt k g st.data)) st'.data) :
    At2 k m0 128 (Out σ S m0) (Hv m0) w1 (Pq rt σ S m0 w1 (PW1 q L ℓ m0 sizes xs A cur B e c sp pp cc))
      (gOf σ' (A'.envAt k g st.data)) st' (rtRel σ.own) :=
  to_c1 hpre hS hA hcA frameCut_w1 (by decide) rfl rfl rfl (by decide) rfl hm hpc hok hk' hP hP

/-! ## A round of a copy -/

/-- **A round of a copy**: a leaf that wrote `v`'s `w` words after the left part and `cc` words of
the right part with the scratch's `w` words before the `cc` last ones, in reverse order, and the frame
only. The copy after `cc + w` words. -/
theorem rev_store (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) (hS : 128 ≤ S) {A' : Cut2}
    {Q : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    {Sy : SState} (hA : At2 k m0 128 (Out σ S m0) (Hv m0) A' (Pq rt σ S m0 A' Q) g st (rtRel σ.own))
    (hcA : FrameCut A') (hm : Match (A'.envAt k g st.data) Sy st'.data) {w : Nat}
    (hww : writesWithin Sy [(0, 0, 128), (6, 0, 8 * w)] = true) (hW : RevW Sy w)
    {q : Nat → Bool} {L' ℓ pp cc : Nat} {A cur B : List Nat}
    (hP : PRW q L' ℓ m0 sizes xs A cur B e c sp pp cc g st.data)
    (hcw : cc + w ≤ (cur.filter fun x => !q x).length)
    (r5 : (A'.envAt k g st.data).regions[5]? =
      some (reg m0 .rdx + BitVec.ofNat 64 (8 * (cur.length - cc - w)), 8 * w))
    (r6 : (A'.envAt k g st.data).regions[6]? =
      some (g 22 + BitVec.ofNat 64 (8 * ((cur.filter q).length + cc)), 8 * w)) :
    PRW q L' ℓ m0 sizes xs A cur B e c sp pp (cc + w) g st'.data := by
  obtain ⟨⟨hclo, ⟨e22, e23, hv, hperm, hks⟩, h33, e25, hℓ, hℓL, hanc, hℓ0, hpv, e28, e43, e44, e32,
    hparts⟩, e66, -⟩ := hP
  obtain ⟨l, hl⟩ : ∃ l, l = cur.filter q := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R, R = cur.filter fun x => !q x := ⟨_, rfl⟩
  have hcw' : cc + w ≤ R.length := hR ▸ hcw
  have hRc : ∀ x ∈ R, x ∈ cur := fun x hx => List.mem_of_mem_filter (hR ▸ hx)
  rw [← hl] at r6
  have hlr : cur.length = l.length + R.length := by rw [hl, hR]; exact List.length_eq_length_filter_add q
  have hlen : (A ++ cur ++ B).length = xs.length := hperm.length_eq
  simp only [List.length_append] at hlen
  have hend := v_end hpre
  have hrdi : (reg m0 .rdi + BitVec.ofNat 64 (8 * (A.length + (l.length + cc)))).toNat =
      (reg m0 .rdi).toNat + 8 * (A.length + (l.length + cc)) := toNat_add_ofNat _ _ (by omega)
  have hso := hm.sameOutside_within hA.wf hww
  -- the leaf wrote the frame and `v`'s words `[|A| + |l| + cc, … + w)` only
  have hk : ∀ a, VS m0 a →
      ¬InRange (reg m0 .rdi + BitVec.ofNat 64 (8 * (A.length + (l.length + cc)))) (8 * w) a →
      st'.data.dmem.get? a = st.data.dmem.get? a := fun a hva hout => hso a fun ⟨p, hp, b, sz, hb, h1, h2⟩ => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact (VS.ok hpre hva).2.1
        ((dirty_frame hA hcA ⟨_, List.mem_singleton_self _, b, sz, hb, h1, h2⟩).ok hpre hS).1
    · dsimp only at hb h1 h2
      rw [r6, e22, cur_addr] at hb
      obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj hb).symm
      refine hout ?_
      rw [inRange_iff (by omega)]
      rw [hrdi] at h1 h2 ⊢
      omega
  -- the new words: the scratch's, reversed
  have hrev := hparts.2
  unfold Piece at hrev
  rw [← hR] at hrev
  have hR' : R.reverse.length = R.length := List.length_reverse
  have hnew : UsizesAt st'.data.dmem (reg m0 .rdi + BitVec.ofNat 64 (8 * (A.length + (l.length + cc))))
      ((R.drop cc).take w) := by
    have hlw : ((R.drop cc).take w).length = w := by simp only [List.length_take, List.length_drop]; omega
    refine ⟨by unfold NoWrap; rw [hlw, hrdi]; omega, fun j hj => ?_⟩
    rw [hlw] at hj
    have hu := Coarsen.usize_leaf hm r6 (off := 8 * j) (by omega) (hW j hj)
    have hs := hrev.2 (R.length - cc - 1 - j) (by rw [hR']; omega)
    rw [off, addr_add, show 8 * (cur.length - R.length) + 8 * (R.length - cc - 1 - j) =
      8 * (cur.length - cc - w) + 8 * (w - 1 - j) by omega, ← addr_add] at hs
    have hld : (A'.envAt k g st.data).load 5 (8 * (w - 1 - j)) 8 =
        BitVec.ofNat 64 (R.reverse[R.length - cc - 1 - j]'(by rw [hR']; omega)) :=
      Coarsen.load_usize r5 hs
    have hrj : R.reverse[R.length - cc - 1 - j]'(by rw [hR']; omega) = R[cc + j]'(by omega) := by
      rw [List.getElem_reverse]; congr 1; omega
    have hx : R[cc + j]'(by omega) < 2 ^ 64 := (cur_word hpre hperm (hRc _ (List.getElem_mem _))).2
    rw [show (Sym.load 5 (8 * (w - 1 - j)) 8).eval (A'.envAt k g st.data) =
        (A'.envAt k g st.data).load 5 (8 * (w - 1 - j)) 8 from rfl, hld, hrj, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hx, e22, cur_addr, addr_add] at hu
    rw [off, addr_add, List.getElem_take, List.getElem_drop,
      show 8 * (A.length + (l.length + cc)) + 8 * j = 8 * A.length + 8 * (l.length + cc + j) by omega]
    exact hu
  -- `v` with the new words
  obtain ⟨hs1, hs2⟩ := rcopy_split q cur cc w
  rw [← hl, ← hR] at hs1 hs2
  have hpl : (A ++ (l ++ R.take cc)).length = A.length + (l.length + cc) := by
    simp only [List.length_append, List.length_take]; omega
  have hmid : ((cur.drop (l.length + cc)).take w).length = w := by
    simp only [List.length_take, List.length_drop]; omega
  rw [hs1, show A ++ (l ++ R.take cc ++ (cur.drop (l.length + cc)).take w ++
      (cur.drop (l.length + cc)).drop w) ++ B = A ++ (l ++ R.take cc) ++
      (cur.drop (l.length + cc)).take w ++ ((cur.drop (l.length + cc)).drop w ++ B) by
    simp only [List.append_assoc]] at hv
  have hv' := UsizesAt.splice hv (by rw [hpl]; exact hnew)
    (by rw [hmid]; simp only [List.length_take, List.length_drop]; omega) fun t ht hout => by
      simp only [List.length_append, hpl, hmid, List.length_drop] at ht hout
      refine hk _ (v_vs hpre (by omega)) fun h => ?_
      rw [inRange_iff (by omega), toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)] at h
      omega
  refine ⟨⟨hclo, ⟨e22, e23, ?_, hperm, hks⟩, h33, e25, hℓ, hℓL, hanc, hℓ0, hpv, e28, e43, e44, e32,
    hparts.keep_v hpre (by omega) (by have := (pre_parts hpre).2.2.2.2.2.2.1; omega)
      (o := A.length + (l.length + cc)) (w := w) (by omega) hk⟩, e66, hcw⟩
  rw [hs2]
  simpa only [List.append_assoc] using hv'


/-! ## After the left part's copy -/

/-- `v`'s length and the left count as the copies' code computes with them. -/
theorem cp_counts {q : Nat → Bool} {L' ℓ pp : Nat} {A cur B w : List Nat} {g : Nat → BitVec 64}
    {d : MachineData} (hpre : QuicksortPre rt S σ L sizes xs e c sp m0)
    (h : PCW q L' ℓ m0 sizes xs A cur B e c sp pp w g d) :
    g 23 = BitVec.ofNat 64 cur.length ∧ g 32 = BitVec.ofNat 64 (cur.filter q).length ∧
      cur.length < 2 ^ 64 ∧
      cur.length = (cur.filter q).length + (cur.filter fun x => !q x).length :=
  ⟨h.2.1.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.1, cur_lt hpre h.2.1.2.2.2.1,
    List.length_eq_length_filter_add q⟩

/-- **After the first partition's left part's copy** (`cp1`): the right part's reversed copy by
sixteen, four or one words (`w16`, `w4`, `w1`). The right part is not empty: the edges to the equal
partition, the recursion and the bounds check are refuted. -/
theorem cp1_step (hp : Placed code k) (hS : 128 ≤ S) (hpre : QuicksortPre rt S σ L sizes xs e c sp m0)
    {ℓ pp : Nat} {A cur B : List Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 128 (Out σ S m0) (Hv m0) cp1
      (Pq rt σ S m0 cp1 (PCP1 L ℓ m0 sizes xs A cur B e c sp pp)) g st (rtRel σ.own)) :
    Eventually (step1 Host.exe) (fun st =>
      (∃ g, At2 k m0 128 (Out σ S m0) (Hv m0) w16
        (Pq rt σ S m0 w16 (PW16 (qP sizes cur pp) L ℓ m0 sizes xs A cur B e c sp pp 0)) g st (rtRel σ.own)) ∨
      (∃ g, At2 k m0 128 (Out σ S m0) (Hv m0) w4
        (Pq rt σ S m0 w4 (PW4 (qP sizes cur pp) L ℓ m0 sizes xs A cur B e c sp pp 0)) g st (rtRel σ.own)) ∨
      (∃ g, At2 k m0 128 (Out σ S m0) (Hv m0) w1
        (Pq rt σ S m0 w1 (PW1 (qP sizes cur pp) L ℓ m0 sizes xs A cur B e c sp pp 0)) g st (rtRel σ.own)) ∨
      Stp st) st := by
  obtain ⟨-, -, hreg, -, hP⟩ := hA.p
  obtain ⟨e23, e32, hn, hlr⟩ := cp_counts hpre hP
  have hlt := left_lt (sizes := sizes) hP.2.2.2.2.2.2.2.2.1.1
  set E := cp1.envAt k g st.data with hE
  set n := cur.length
  set l := (cur.filter (qP sizes cur pp)).length
  set R := (cur.filter fun x => !qP sizes cur pp x).length
  have h3 : (Sym.var 3).eval E = reg m0 .rdx := hA.fixed.regs .rdx
  have v23 : (Sym.var 23).eval E = BitVec.ofNat 64 n := e23
  have v32 : (Sym.var 32).eval E = BitVec.ofNat 64 l := e32
  have c23 : (SBool.cmp .eq .W64 (.var 23) (.var 32)).eval E = false := by
    rw [ev_eqN v23 v32 hn (by omega)]; simp only [decide_eq_false_iff_not]; omega
  have hsub : (Sym.bin .sub .W64 (.var 23) (.var 32)).eval E = BitVec.ofNat 64 R := by
    rw [ev_rlen e23 e32 (by omega)]; congr 1; omega
  have c16 : (SBool.cmp .ult .W64 (.bin .sub .W64 (.var 23) (.var 32)) (.lit 16)).eval E = decide (R < 16) :=
    ev_ultN hsub rfl (by omega) (by decide)
  have c4 : (SBool.cmp .ult .W64 (.bin .sub .W64 (.var 23) (.var 32)) (.lit 4)).eval E = decide (R < 4) :=
    ev_ultN hsub rfl (by omega) (by decide)
  have hwr := wrCp1
  have hkept : ∀ {st' : MachineState} {Sy : SState}, Match E Sy st'.data →
      writesWithin Sy [(0, 0, 128)] = true → ∀ a, VS m0 a → st'.data.dmem.get? a = st.data.dmem.get? a :=
    fun hm hw a ha => frame_kept hpre hS hA frameCut_cp1 hm hw ha
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wCp1
    ⟨trivial, trivial, rfl, trivial, trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_,
    fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- `n = l`: refuted
    have h : (SBool.cmp .eq .W64 (.var 23) (.var 32)).eval E = true := hc.2.1
    rw [c23] at h; cases h
  · -- `n < l`: refuted
    have h : (SBool.cmp .ult .W64 (.var 23) (.var 32)).eval E = true := hc.1
    rw [ev_ultN v23 v32 hn (by omega)] at h
    exact absurd (of_decide_eq_true h) (by omega)
  · -- `n = l`: refuted
    have h : (SBool.cmp .eq .W64 (.var 23) (.var 32)).eval E = true := hc.2.2.1
    rw [c23] at h; cases h
  · -- sixteen words or more
    have h1 : (!(SBool.cmp .ult .W64 (.bin .sub .W64 (.var 23) (.var 32)) (.lit 16)).eval E) = true := hc.1
    rw [c16] at h1
    have hR16 : 16 ≤ R := by simpa using h1
    have hk' := keeps_leaf hpre hS hA frameCut_cp1 hreg.bornVS hm (ww_of_edgeOkF okCp1W16).1
    have f : ∀ j, j ∈ lfJ ++ [28, 32, 43, 44] → gOf σCp1W16 E j = g j := fix_of (by decide)
    have h66 : gOf σCp1W16 E 66 = BitVec.ofNat 64 R :=
      (gOf_sv (s := .bin .sub .W64 (.var 23) (.var 32)) rfl).trans hsub
    have hand : (Sym.bin .and .W64 (.bin .sub .W64 (.var 23) (.var 32)) (.lit 18446744073709551600)).eval E =
        BitVec.ofNat 64 (16 * (R / 16)) := by
      rw [ev_and, hsub, show (Sym.lit 18446744073709551600).eval E = BitVec.ofNat 64 (2 ^ 64 - 2 ^ 4) from rfl,
        and_low (by omega) (by decide)]
      rfl
    refine .done _ (.inl ⟨_, to_w16 hpre hS hA frameCut_cp1 hm hpc okCp1W16 hk'
      ⟨(PRW.of_pcp hP f h66).keep hpre (hkept hm hwr.2.2.2.1), ?_, ?_, ?_,
        (gOf_sv (s := .bin .and .W64 (.bin .sub .W64 (.var 23) (.var 32)) (.lit 18446744073709551600)) rfl).trans hand,
        ?_, ?_, ?_, rfl, by omega⟩⟩)
    · rw [gOf_sv (s := add64 (add64 (.var 3) (.lit 18446744073709551584))
        (.bin .mul .W64 (.var 23) (.lit 8))) rfl, ev_add, ev_add, ev_mulLit v23, h3]
      exact add_lit_words _ (by omega) rfl
    · rw [gOf_sv (s := .lit 0) rfl]; rfl
    · rw [gOf_sv (s := add64 (add64 (.var 22) (.lit 96)) (.bin .mul .W64 (.var 32) (.lit 8))) rfl,
        ev_add, ev_add, ev_mulLit v32, f 22 (by decide)]
      show g 22 + BitVec.ofNat 64 96 + _ = _
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 96 + l * 8 = 8 * (l + 0 + 12) by omega]
    · rw [gOf_sv (s := .un .neg .W64 (.bin .and .W64 (.bin .sub .W64 (.var 23) (.var 32))
        (.lit 18446744073709551600))) rfl, ev_neg, hand]
    · rw [gOf_sv (s := add64 (add64 (add64 (add64 (.var 3)
        (.lit 18446744073709551584)) (.bin .mul .W64 (.var 23) (.lit 8))) (.bin .mul .W64 (.lit 0) (.lit 8)))
        (.lit 18446744073709551520)) rfl, ev_add, ev_add, ev_add, ev_add, ev_mulLit v23,
        ev_mulLit (a := .lit 0) (y := 0) rfl, h3]
      show reg m0 .rdx + BitVec.ofNat 64 18446744073709551584 + BitVec.ofNat 64 (n * 8) +
        BitVec.ofNat 64 (0 * 8) + BitVec.ofNat 64 18446744073709551520 = _
      rw [add_lit_words _ (m := 4) (c := 18446744073709551584) (by omega) rfl, Nat.zero_mul,
          show BitVec.ofNat 64 0 = 0#64 from rfl,
        BitVec.add_zero, add_lit _ (m := 96) (c := 18446744073709551520) (by omega) rfl,
        show 8 * (n - 4) - 96 = 8 * (cur.length - 0 - 16) by omega]
    · rw [gOf_sv (s := add64 (add64 (add64 (.var 22) (.lit 96))
        (.bin .mul .W64 (.var 32) (.lit 8))) (.lit 18446744073709551520)) rfl, ev_add, ev_add, ev_add,
        ev_mulLit v32, f 22 (by decide)]
      show g 22 + BitVec.ofNat 64 96 + BitVec.ofNat 64 (l * 8) + BitVec.ofNat 64 18446744073709551520 = _
      rw [BitVec.add_assoc (g 22), ← BitVec.ofNat_add, add_lit _ (m := 96) (c := 18446744073709551520) (by omega) rfl,
        show 96 + l * 8 - 96 = 8 * ((cur.filter (qP sizes cur pp)).length + 0) by omega]
  · -- four to fifteen words
    have h1 : (!(SBool.cmp .ult .W64 (.bin .sub .W64 (.var 23) (.var 32)) (.lit 16)).eval E) = false := hc.1
    have h2 : (!(SBool.cmp .ult .W64 (.bin .sub .W64 (.var 23) (.var 32)) (.lit 4)).eval E) = true := hc.2.1
    rw [c4] at h2
    have hR4 : 4 ≤ R := by simpa using h2
    have hk' := keeps_leaf hpre hS hA frameCut_cp1 hreg.bornVS hm (ww_of_edgeOkF okCp1W4).1
    have f : ∀ j, j ∈ lfJ ++ [28, 32, 43, 44] → gOf σCp1W4 E j = g j := fix_of (by decide)
    have h66 : gOf σCp1W4 E 66 = BitVec.ofNat 64 R :=
      (gOf_sv (s := .bin .sub .W64 (.var 23) (.var 32)) rfl).trans hsub
    have v61 : gOf σCp1W4 E 61 = reg m0 .rdx + BitVec.ofNat 64 (8 * (n - 0 - 4)) := by
      rw [gOf_sv (s := add64 (add64 (.var 3) (.lit 18446744073709551584))
        (.bin .mul .W64 (.var 23) (.lit 8))) rfl, ev_add, ev_add, ev_mulLit v23, h3,
        Nat.sub_zero]
      exact add_lit_words _ (by omega) rfl
    refine .done _ (.inr (.inl ⟨_, to_w4 hpre hS hA frameCut_cp1 hm hpc okCp1W4 hk'
      ⟨(PRW.of_pcp hP f h66).keep hpre (hkept hm hwr.2.2.2.2.1), v61, ?_, ?_, ?_, ?_, ?_, rfl, by omega⟩⟩))
    · rw [gOf_sv (s := .lit 0) rfl]; rfl
    · rw [gOf_sv (s := add64 (.var 22) (.bin .mul .W64 (.var 32) (.lit 8))) rfl, ev_add,
        ev_mulLit v32, f 22 (by decide), Nat.mul_comm]
      rfl
    · rw [gOf_sv (s := .bin .and .W64 (.bin .sub .W64 (.var 23) (.var 32)) (.lit 18446744073709551612)) rfl,
        ev_and, hsub, show (Sym.lit 18446744073709551612).eval E = BitVec.ofNat 64 (2 ^ 64 - 2 ^ 2) from rfl,
        and_low (by omega) (by decide)]
      rfl
    · rw [gOf_sv (s := add64 (add64 (.var 3) (.lit 18446744073709551584))
        (.bin .mul .W64 (.var 23) (.lit 8))) rfl]
      exact (gOf_sv (σ' := σCp1W4) (j := 61) rfl).symm
    · rw [gOf_sv (s := add64 (add64 (.var 22) (.bin .mul .W64 (.var 32) (.lit 8)))
        (.bin .mul .W64 (.lit 0) (.lit 8))) rfl, ev_add, ev_add, ev_mulLit v32,
        ev_mulLit (a := .lit 0) (y := 0) rfl, f 22 (by decide), Nat.zero_mul,
        show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, Nat.add_zero, Nat.mul_comm]
      rfl
  · -- one to three words
    have h1 : (!(SBool.cmp .ult .W64 (.bin .sub .W64 (.var 23) (.var 32)) (.lit 4)).eval E) = false := hc.1
    rw [c4] at h1
    have hk' := keeps_leaf hpre hS hA frameCut_cp1 hreg.bornVS hm (ww_of_edgeOkF okCp1W1).1
    have f : ∀ j, j ∈ lfJ ++ [28, 32, 43, 44] → gOf σCp1W1 E j = g j := fix_of (by decide)
    have h66 : gOf σCp1W1 E 66 = BitVec.ofNat 64 R :=
      (gOf_sv (s := .bin .sub .W64 (.var 23) (.var 32)) rfl).trans hsub
    have v61 : gOf σCp1W1 E 61 = reg m0 .rdx + BitVec.ofNat 64 (8 * (n - 0 - 1)) := by
      rw [gOf_sv (s := add64 (add64 (.var 3) (.lit 18446744073709551608))
        (.bin .mul .W64 (.var 23) (.lit 8))) rfl, ev_add, ev_add, ev_mulLit v23, h3,
        Nat.sub_zero]
      exact add_lit_words _ (by omega) rfl
    refine .done _ (.inr (.inr (.inl ⟨_, to_w1 hpre hS hA frameCut_cp1 hm hpc okCp1W1 hk'
      ⟨(PRW.of_pcp hP f h66).keep hpre (hkept hm hwr.2.2.2.2.2), v61, ?_, ?_, ?_, by omega⟩⟩)))
    · rw [gOf_sv (s := .var 32) rfl, Nat.add_zero]; exact e32
    · rw [gOf_sv (s := add64 (add64 (.var 3) (.lit 18446744073709551608))
        (.bin .mul .W64 (.var 23) (.lit 8))) rfl]
      exact (gOf_sv (σ' := σCp1W1) (j := 61) rfl).symm
    · rw [gOf_sv (s := add64 (.var 22) (.bin .mul .W64 (.var 32) (.lit 8))) rfl, ev_add,
        ev_mulLit v32, f 22 (by decide), Nat.add_zero, Nat.mul_comm]
      rfl
end

end

end ProverAsm.Bus.X64.LayoutOf.StackOffsets.Quicksort
