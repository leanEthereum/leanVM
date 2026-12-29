module

public import ProverAsm.Bus.X64.LayoutTables.AddScaled.LeafSplit
public import ProverAsm.Bus.X64.LayoutTables.AddScaled.Kv
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.LayoutTables.AddScaled.InsCuts
public meta import Bridge.ProverX64V3Clmul.Code.Verifier.FormAddScaled

/-!
# `Form::add_scaled`: the full leaf's halves

After the copies the leaf `a` keeps its first `mid` keys (its length word `mid`), the new leaf `b` holds
the keys past the middle (`ls5`). The key goes into one half (`Sides`): the left one, the leaf, for the
edge `≤ 5`, else the right one. That half's keys from the index on move a slot on (`ls5_step` to `ls6`,
`ls6_step` to `ls7`), or none move at its end; then the key's slot is written (`ls8`).

`Split`: the world as at `ls5` (`d0`), memory since changed only in the two leaves and on the stack; the
halves in memory (`HalvesAt`); the middle key, going up, its words and its value's limbs.
-/

namespace ProverAsm.Bus.X64.LayoutTables.AddScaled

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Bus.X64.LayoutTables ProverAsm.Bus.X64.LayoutTables.Frame ProverAsm.Model.Layout.Verifier
open ProverAsm.Bus.X64.LayoutOf.DyingNext (add_eq mul_eq load_usize cmp_ult cmp_eq)
open ProverAsm.Bus.X64.LayoutTables.Clone (usizeAt_congr usizesAt_congr esAt_congr wordAt_congr)
open ProverX64V3Clmul.Verifier.FormAddScaled

set_option Elab.async false

@[expose] public section

/-! ## The halves -/

/-- The two halves: the one the key goes in (`ha`, its keys `hks`, its parent link `hpar`) with its keys
from `i` on moved (`mk`, `mv`), and the other (`oa`, `oks`, `opar`), each with its length word. -/
def HalvesAt (d : DataMem) (mk mv : Bool) (i : Nat) (ha : BitVec 64) (hks : List KV)
    (hpar : Option (BitVec 64 × Nat)) (oa : BitVec 64) (oks : List KV) (opar : Option (BitVec 64 × Nat)) :
    Prop :=
  Gap d ha hks i mk mv ∧ WordAt d (off ha 538) 2 hks.length ∧ ParAt d ha hpar ∧
    Gap d oa oks i false false ∧ WordAt d (off oa 538) 2 oks.length ∧ ParAt d oa opar

/-- Which half the key goes in: the leaf `a` (its first `mid` keys, the parent link `par`) for `left`,
else the new leaf `b` (the keys past the middle, no parent). -/
def Sides (left : Prop) [Decidable left] (a b : BitVec 64) (ks : List KV) (mid : Nat) (par : Option (BitVec 64 × Nat))
    (ha : BitVec 64) (hks : List KV) (hpar : Option (BitVec 64 × Nat)) (oa : BitVec 64) (oks : List KV)
    (opar : Option (BitVec 64 × Nat)) : Prop :=
  if left then ha = a ∧ hks = ks.take mid ∧ hpar = par ∧ oa = b ∧ oks = ks.drop (mid + 1) ∧ opar = none
  else ha = b ∧ hks = ks.drop (mid + 1) ∧ hpar = none ∧ oa = a ∧ oks = ks.take mid ∧ opar = par

theorem inBufs_take {ks : List KV} {n : Nat} {p : BitVec 64} (h : InBufs (ks.take n) p) : InBufs ks p := by
  obtain ⟨j, hj, hr⟩ := h
  rw [List.length_take] at hj
  exact ⟨j, by omega, by simpa using hr⟩

theorem inBufs_drop {ks : List KV} {n : Nat} {p : BitVec 64} (h : InBufs (ks.drop n) p) : InBufs ks p := by
  obtain ⟨j, hj, hr⟩ := h
  rw [List.length_drop] at hj
  exact ⟨n + j, by omega, by simpa using hr⟩

/-- The keys of a side are the leaf's. -/
theorem sides_bufs {left : Prop} [Decidable left] {a b : BitVec 64} {ks : List KV} {mid : Nat}
    {par : Option (BitVec 64 × Nat)}
    {ha : BitVec 64} {hks : List KV} {hpar : Option (BitVec 64 × Nat)} {oa : BitVec 64} {oks : List KV}
    {opar : Option (BitVec 64 × Nat)} (h : Sides left a b ks mid par ha hks hpar oa oks opar) {p : BitVec 64} :
    (InBufs hks p → InBufs ks p) ∧ (InBufs oks p → InBufs ks p) := by
  unfold Sides at h
  split at h
  · obtain ⟨-, rfl, -, -, rfl, -⟩ := h; exact ⟨inBufs_take, inBufs_drop⟩
  · obtain ⟨-, rfl, -, -, rfl, -⟩ := h; exact ⟨inBufs_drop, inBufs_take⟩

/-- The two halves are the leaf and the new leaf. -/
theorem sides_addr {left : Prop} [Decidable left] {a b : BitVec 64} {ks : List KV} {mid : Nat}
    {par : Option (BitVec 64 × Nat)}
    {ha : BitVec 64} {hks : List KV} {hpar : Option (BitVec 64 × Nat)} {oa : BitVec 64} {oks : List KV}
    {opar : Option (BitVec 64 × Nat)} (h : Sides left a b ks mid par ha hks hpar oa oks opar) :
    (ha = a ∧ oa = b) ∨ (ha = b ∧ oa = a) := by
  unfold Sides at h
  split at h
  · exact .inl ⟨h.1, h.2.2.2.1⟩
  · exact .inr ⟨h.1, h.2.2.2.1⟩

/-- The sides by `left`. -/
theorem sides_mk (left : Prop) [Decidable left] (a b : BitVec 64) (ks : List KV) (mid : Nat)
    (par : Option (BitVec 64 × Nat)) :
    Sides left a b ks mid par (if left then a else b) (if left then ks.take mid else ks.drop (mid + 1))
      (if left then par else none) (if left then b else a) (if left then ks.drop (mid + 1) else ks.take mid)
      (if left then none else par) := by
  unfold Sides
  by_cases hl : left <;> simp [hl]

/-- **The halves by `left`**, from the leaf's and the new leaf's facts. -/
theorem halves_of {d : DataMem} {i : Nat} {a b : BitVec 64} {L R : List KV} {par : Option (BitVec 64 × Nat)}
    (ha : Gap d a L i false false ∧ WordAt d (off a 538) 2 L.length ∧ ParAt d a par)
    (hb : Gap d b R i false false ∧ WordAt d (off b 538) 2 R.length ∧ ParAt d b none)
    (left : Prop) [Decidable left] :
    HalvesAt d false false i (if left then a else b) (if left then L else R) (if left then par else none)
      (if left then b else a) (if left then R else L) (if left then none else par) := by
  by_cases hl : left
  · simp only [hl, ↓reduceIte]; exact ⟨ha.1, ha.2.1, ha.2.2, hb.1, hb.2.1, hb.2.2⟩
  · simp only [hl, ↓reduceIte]; exact ⟨hb.1, hb.2.1, hb.2.2, ha.1, ha.2.1, ha.2.2⟩

/-- Ranges of two apart blocks are apart. -/
theorem apart_offs {a b : BitVec 64} (hnwa : NoWrap a 544) (hnwb : NoWrap b 544) (hab : Apart a 544 b 544)
    {o n o' n' : Nat} (h : o + n ≤ 544) (h' : o' + n' ≤ 544) (hn : 0 < n := by omega) (hn' : 0 < n' := by omega) :
    Apart (off a o) n (off b o') n' := by
  unfold NoWrap at hnwa hnwb
  unfold Apart at hab ⊢
  simp only [off]
  rw [toNat_add_ofNat a o (by omega), toNat_add_ofNat b o' (by omega)]
  omega

/-- Ranges of one block apart. -/
theorem apart_in {a : BitVec 64} (hnw : NoWrap a 544) {o n o' n' : Nat} (h : o + n ≤ o' ∨ o' + n' ≤ o)
    (h1 : o + n ≤ 544) (h2 : o' + n' ≤ 544) (hn : 0 < n := by omega) (hn' : 0 < n' := by omega) :
    Apart (off a o) n (off a o') n' := by
  unfold NoWrap at hnw
  unfold Apart
  simp only [off]
  rw [toNat_add_ofNat a o (by omega), toNat_add_ofNat a o' (by omega)]
  omega

/-- **A node's slots, length and parent link kept** by memory that changes off it and its keys' buffers. -/
theorem side_keep {d d' : DataMem} {c : BitVec 64} {ks : List KV} {i : Nat} {mk mv : Bool}
    {par : Option (BitVec 64 × Nat)} (hg : Gap d c ks i mk mv) (hw : WordAt d (off c 538) 2 ks.length)
    (hp : ParAt d c par) (hL : ks.length < 11) {R : BitVec 64 → Prop} (hs : SameOutside d d' R)
    (hR : ∀ p, R p → ¬InRange c 544 p ∧ ¬InBufs ks p) :
    Gap d' c ks i mk mv ∧ WordAt d' (off c 538) 2 ks.length ∧ ParAt d' c par := by
  refine ⟨gap_keep hg hL hs hR, wordAt_congr hs hw fun t ht h => (hR _ h).1 ?_,
    parAt_congr hp hs (fun t ht h => (hR _ h).1 (Clone.inRange_add (by omega))) fun t ht h => (hR _ h).1 ?_⟩
  · rw [off, addr_add]; exact Clone.inRange_add (by omega)
  · rw [off, addr_add]; exact Clone.inRange_add (by omega)

/-- **The halves kept** by memory that changes off both nodes and their keys' buffers. -/
theorem halves_keep {d d' : DataMem} {mk mv : Bool} {i : Nat} {ha : BitVec 64} {hks : List KV}
    {hpar : Option (BitVec 64 × Nat)} {oa : BitVec 64} {oks : List KV} {opar : Option (BitVec 64 × Nat)}
    (h : HalvesAt d mk mv i ha hks hpar oa oks opar) (hl : hks.length < 11) (hl' : oks.length < 11)
    {R : BitVec 64 → Prop} (hs : SameOutside d d' R)
    (hR : ∀ p, R p → ¬InRange ha 544 p ∧ ¬InBufs hks p ∧ ¬InRange oa 544 p ∧ ¬InBufs oks p) :
    HalvesAt d' mk mv i ha hks hpar oa oks opar := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  obtain ⟨g1, g2, g3⟩ := side_keep h1 h2 h3 hl hs fun p hp => ⟨(hR p hp).1, (hR p hp).2.1⟩
  obtain ⟨g4, g5, g6⟩ := side_keep h4 h5 h6 hl' hs fun p hp => ⟨(hR p hp).2.2.1, (hR p hp).2.2.2⟩
  exact ⟨g1, g2, g3, g4, g5, g6⟩

/-- A leaf's first `n` keys at their slots. -/
theorem gap_take {d : DataMem} {a : BitVec 64} {ks : List KV} {i : Nat} (h : Gap d a ks i false false)
    (n : Nat) : Gap d a (ks.take n) i false false := fun j hj => by
  rw [List.length_take] at hj
  have := h j (by omega)
  simp only [slot_false] at this ⊢
  simpa using this

/-- **The new leaf's keys**, copied past the middle: the leaf's keys past `mid` at their slots. -/
theorem gap_copied {d : DataMem} {a b : BitVec 64} {ks : List KV} {mid : Nat} (hl : ks.length = 11) (hm : mid ≤ 6)
    (hg : Gap d a ks 0 false false) (hnw : NoWrap b 544) (h8 : Copied d a b mid 8) (h272 : Copied d a b mid 272)
    (i : Nat) : Gap d b (ks.drop (mid + 1)) i false false := fun j hj => by
  rw [List.length_drop] at hj
  simp only [slot_false]
  have hjk : mid + 1 + j < ks.length := by omega
  obtain ⟨hk, hv⟩ := hg (mid + 1 + j) hjk
  simp only [slot_false] at hk hv
  rw [List.getElem_drop]
  unfold KeyAt at hk ⊢
  unfold ValAt at hv ⊢
  unfold Copied at h8 h272
  have hk' : UsizesAt d (off (off a (8 + 24 * (mid + 1))) (24 * j)) ks[mid + 1 + j].1 ks[mid + 1 + j].2.1 := by
    rw [off_add, show 8 + 24 * (mid + 1) + 24 * j = 8 + 24 * (mid + 1 + j) by ring]; exact hk
  have hv' : EsAt d (off (off a (272 + 24 * (mid + 1))) (24 * j)) [ks[mid + 1 + j].2.2] := by
    rw [off_add, show 272 + 24 * (mid + 1) + 24 * j = 272 + 24 * (mid + 1 + j) by ring]; exact hv
  have k2 := usizesAt_copied (o := 24 * j) h8 hk' (by omega) hk.2
  have v2 := esAt_copied (o := 24 * j) h272 hv' (by omega) (by
    rw [off_add]; unfold NoWrap at hnw ⊢; rw [off, toNat_add_ofNat _ _ (by omega)]; omega)
  rw [off_add] at k2 v2
  exact ⟨k2, v2⟩

/-! ## The code's values -/

/-- `cmpb $0, 16(%rsp)`'s choice by the side: the leaf for the left, the new leaf for the right. -/
abbrev selS (x y : Sym) : Sym := .ite (.cmp .eq .W8 (.un (.bytes 0 1) .W64 (.var 64)) (.lit 0)) x y

/-- The half (73). -/
abbrev halfS : Sym := selS (.ptr 7 0) (.ptr 6 0)

/-- Three times the index in the half (79). -/
abbrev i3S : Sym := .bin .add .W64 (.var 62) (.bin .mul .W64 (.var 62) (.lit 2))

/-- The key's slot in the half (74). -/
abbrev slotHS : Sym := .bin .add .W64 (.lit 8) (.bin .add .W64 halfS (.bin .mul .W64 i3S (.lit 8)))

/-- The half's length (78): the middle the leaf's new length, else the new leaf's word. -/
abbrev hlenS : Sym := .un (.zext .W16) .W32 (selS (.un (.bytes 0 2) .W64 (.un .trunc .W16 (.var 63))) (.load 6 538 2))

/-- The middle's value's limbs (81, 82, 83). -/
abbrev σMid : List (Nat × Sym) :=
  [(81, .loadx 7 272 (.var 71) 8), (82, .loadx 7 280 (.var 71) 8), (83, .loadx 7 288 (.var 71) 8)]

/-- The ghosts `ls5 → ls8` sets (the key at the half's end). -/
abbrev σLs5End : List (Nat × Sym) :=
  [(74, slotHS), (79, i3S), (78, hlenS), (73, halfS), (30, .ptr 7 0), (65, .ptr 6 0)] ++ σMid ++
    [(80, selS (.ptr 7 538) (.ptr 6 538)), (84, .ptr 7 0)]

/-- The ghosts `ls5 → ls6` sets (the half's keys moved): `24 · idx` (76), the size (77). -/
abbrev σLs5Mv : List (Nat × Sym) :=
  [(30, .ptr 7 0), (65, .ptr 6 0)] ++ σMid ++ [(73, halfS), (74, slotHS), (78, hlenS), (76, x24 62),
    (77, .bin .add .W64 (.bin .shl .W32 (.bin .sub .W32 hlenS (.var 62)) (.lit 3))
      (.bin .mul .W64 (.bin .shl .W32 (.bin .sub .W32 hlenS (.var 62)) (.lit 3)) (.lit 2)))]

theorem sel_eval [Kraken.Labels] {env : Env} {left : Prop} [Decidable left]
    (h : env.vars 64 = if left then 0#64 else 1#64) (x y : Sym) :
    (selS x y).eval env = if left then x.eval env else y.eval env := by
  show (if CmpOp.apply .eq .W8 (UnOp.apply (.bytes 0 1) .W64 (env.vars 64)) (BitVec.ofNat 64 0) then _ else _) = _
  by_cases hl : left
  · have e : CmpOp.apply .eq .W8 (UnOp.apply (.bytes 0 1) .W64 (env.vars 64)) (BitVec.ofNat 64 0) = true := by
      rw [h]; simp only [hl, ↓reduceIte]; decide
    rw [e]; simp only [hl, ↓reduceIte]
  · have e : CmpOp.apply .eq .W8 (UnOp.apply (.bytes 0 1) .W64 (env.vars 64)) (BitVec.ofNat 64 0) = false := by
      rw [h]; simp only [hl, ↓reduceIte]; decide
    rw [e]; simp only [hl, ↓reduceIte, Bool.false_eq_true]

theorem size_val : ∀ L < 7, ∀ i ≤ L,
    BinOp.apply .add .W64 (BinOp.apply .shl .W32 (BinOp.apply .sub .W32 (BitVec.ofNat 64 L) (BitVec.ofNat 64 i))
        (BitVec.ofNat 64 3))
      (BinOp.apply .mul .W64 (BinOp.apply .shl .W32 (BinOp.apply .sub .W32 (BitVec.ofNat 64 L) (BitVec.ofNat 64 i))
        (BitVec.ofNat 64 3)) (BitVec.ofNat 64 2)) = BitVec.ofNat 64 (24 * (L - i)) := by
  decide

theorem i3_eq {x : BitVec 64} (h : x.toNat ≤ 11) :
    BinOp.apply .add .W64 x (BinOp.apply .mul .W64 x (BitVec.ofNat 64 2)) = BitVec.ofNat 64 (3 * x.toNat) :=
  BitVec.eq_of_toNat_eq (by rw [triple_toNat h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])

/-- `8 + (c + 8 · 3i)`: the slot `i` of the node at `c`. -/
theorem slot_off (c : BitVec 64) (i : Nat) :
    BinOp.apply .add .W64 (BitVec.ofNat 64 8) (BinOp.apply .add .W64 c
      (BinOp.apply .mul .W64 (BitVec.ofNat 64 (3 * i)) (BitVec.ofNat 64 8))) = off c (8 + 24 * i) := by
  have e : BitVec.ofNat 64 (8 + 24 * i) = BitVec.ofNat 64 8 + BitVec.ofNat 64 (3 * i) * BitVec.ofNat 64 8 := by
    rw [← BitVec.ofNat_mul, ← BitVec.ofNat_add]; congr 1; ring
  rw [add_eq, add_eq, mul_eq, off, e]
  ring

/-! ## The split's state -/

section
variable [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData) (f g : FormRs)
  (tf tg : Option Node)

/-- **The split leaf** with the key's half's keys from the index (62) on moved (`mk`, `mv`): the world as
at `d0` (the new leaf (65) a spare block), memory since changed only in the leaf (30), the new leaf and
on the stack; the halves in memory; the half (73), its length (78), the key's slot in it (74); the middle
key's capacity (68), pointer (69), length (70) and value's limbs (81, 82, 83). -/
def Split (mk mv : Bool) (g' : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ t h k kb m c T cx a ks d0 ha hks hpar oa oks opar,
    Full rt σ0 m0 f g tf tg t h k kb m c T cx a ks [(g' 65, 544)] g' d0 ∧
    KeptRel (rtRel σ0.own) m0.dmem d0.dmem ∧ Kept d0.dmem d.dmem ∧ d.df = false ∧
    SameOutside d0.dmem d.dmem (fun p => InRange a 544 p ∨ InRange (g' 65) 544 p ∨ scratchRet m0 S p) ∧
    Sides ((g' 49).toNat ≤ 5) a (g' 65) ks (g' 63).toNat (parOf cx) ha hks hpar oa oks opar ∧
    HalvesAt d.dmem mk mv (g' 62).toNat ha hks hpar oa oks opar ∧ (g' 62).toNat ≤ hks.length ∧
    g' 73 = ha ∧ (g' 78).toNat = hks.length ∧ g' 74 = off ha (8 + 24 * (g' 62).toNat) ∧
    ∃ hmid : (g' 63).toNat < ks.length, g' 68 = BitVec.ofNat 64 ks[(g' 63).toNat].1.cap ∧
      g' 69 = ks[(g' 63).toNat].1.ptr ∧ g' 70 = BitVec.ofNat 64 ks[(g' 63).toNat].2.1.length ∧
      Limbs ks[(g' 63).toNat].2.2 (g' 81) (g' 82) (g' 83)

/-- `ls6`: the half's keys moved; `24 · idx` (76), the values' size (77). -/
def PLs6 (g' : Nat → BitVec 64) (d : MachineData) : Prop :=
  Split rt S σ0 m0 f g tf tg true false g' d ∧ (g' 76).toNat = 24 * (g' 62).toNat ∧
    (g' 77).toNat = 24 * ((g' 78).toNat - (g' 62).toNat)

/-- `ls8`: the gap made in the half; three times the index (79), the half's length word (80), the leaf
(84). -/
def PLs8 (g' : Nat → BitVec 64) (d : MachineData) : Prop :=
  Split rt S σ0 m0 f g tf tg true true g' d ∧ (g' 79).toNat = 3 * (g' 62).toNat ∧ g' 80 = off (g' 73) 538 ∧
    g' 84 = g' 30

end

sym_walk wLs5 := run code jt cuts ls5.i ls5.S

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {f g : FormRs} {tf tg : Option Node}
  {m0 : MachineData} {g' : Nat → BitVec 64} {st : MachineState}

/-- **`Full` with other ghosts** that agree on its own (22 to 30, 49, 62 to 65). -/
theorem full_congr {t : Node} {h kk : Nat} {kb : Buf} {m : List Nat} {c : E} {T : Node} {cx : Path}
    {a : BitVec 64} {ks : List KV} {d : MachineData} {g'' : Nat → BitVec 64}
    (hF : Full rt σ0 m0 f g tf tg t h kk kb m c T cx a ks [(g' 65, 544)] g' d)
    (hg : ∀ j, (22 ≤ j ∧ j ≤ 30) ∨ j = 49 ∨ (62 ≤ j ∧ j ≤ 65) → g'' j = g' j) :
    Full rt σ0 m0 f g tf tg t h kk kb m c T cx a ks [(g'' 65, 544)] g'' d := by
  obtain ⟨σ, xs, hG, hW, hCl, hSp, hAr, hPS, h30, hf, h11, hsg⟩ := hF
  have e65 := hg 65 (by omega)
  refine ⟨σ, xs, got_congr hG fun j h1 h2 => hg j (by omega), by rw [e65]; exact hW, ?_, by rw [e65]; exact hSp,
    hAr, hPS, by rw [hg 30 (by omega)]; exact h30, by rw [hg 49 (by omega)]; exact hf, h11, ?_⟩
  · unfold Clone; rw [hg 28 (by omega), hg 29 (by omega)]; exact hCl
  · unfold SplitG
    rw [hg 49 (by omega), hg 62 (by omega), hg 63 (by omega), hg 64 (by omega)]
    exact hsg

/-- **`ls8`'s regions, new**: the key's slot and the length word of the half, the leaf's parent word. -/
theorem fresh_ls8 (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : 368 ≤ S) {σ : RtState} {fc : FormRs}
    {T : Node} {ys : List (BitVec 64 × Nat)} {d0 d : MachineData} (hk0 : KeptRel (rtRel σ0.own) m0.dmem d0.dmem)
    (hW : World rt σ0 m0 tf σ fc (some T) ys d0) (hk : Kept d0.dmem d.dmem) {a b ha : BitVec 64}
    (hav : (a, 544) ∈ formBlocks (some T) ++ ys) (hbv : (b, 544) ∈ formBlocks (some T) ++ ys)
    (hab : Apart a 544 b 544) (hha : ha = a ∨ ha = b) {gB : Nat → BitVec 64}
    (h17 : gB 17 = rspOf m0 - BitVec.ofNat 64 368) (h5 : gB 5 = reg m0 .rdi)
    (hgot : gB 18 = gotAddr "malloc" ∧ gB 19 = gotAddr "memcpy" ∧ gB 20 = gotAddr "free" ∧
      gB 21 = gotAddr "memmove") {i : Nat} (hi : i ≤ 6)
    (h74 : gB 74 = off ha (8 + 24 * i)) (h80 : gB 80 = off ha 538) (h84 : gB 84 = a) :
    Fresh2 m0 d (Out 368 (xs0 m0 tf) σ0 S m0) ls8 gB 6 := by
  have hnwa : NoWrap a 544 := world_nowrap hpre hW hav
  have hnwb : NoWrap b 544 := world_nowrap hpre hW hbv
  have hhv : (ha, 544) ∈ formBlocks (some T) ++ ys := by rcases hha with rfl | rfl <;> assumption
  have hnwh : NoWrap ha 544 := world_nowrap hpre hW hhv
  have e6 : (ls8.regions gB)[6]? = some (gB 74, 288) := rfl
  have e7 : (ls8.regions gB)[7]? = some (gB 80, 2) := rfl
  have e8 : (ls8.regions gB)[8]? = some (gB 84, 8) := rfl
  have hlt : ∀ r b sz, (ls8.regions gB)[r]? = some (b, sz) → r < 9 := fun r b sz hb => by
    have := regions_lt (B := ls8.toCut) hb; have : ls8.rs.length = 9 := rfl; omega
  -- the leaf's parent word apart from the half's ranges
  have h8a : ∀ {o n}, 8 ≤ o → o + n ≤ 544 → 0 < n → Apart (off ha o) n (off a 0) 8 := fun {o n} h1 h2 h3 => by
    rcases hha with rfl | rfl
    · exact apart_in hnwh (.inr (by omega)) h2 (by omega)
    · exact apart_offs hnwb hnwa (apart_symm hab) h2 (by omega)
  have ea : a = off a 0 := by simp [off]
  have key : ∀ r b sz, 6 ≤ r → (ls8.regions gB)[r]? = some (b, sz) →
      (r = 6 ∧ b = off ha (8 + 24 * i) ∧ sz = 288) ∨ (r = 7 ∧ b = off ha 538 ∧ sz = 2) ∨
        (r = 8 ∧ b = off a 0 ∧ sz = 8) := by
    intro r b sz hr hb
    have := hlt r b sz hb
    obtain h6 | h7 | h8 : r = 6 ∨ r = 7 ∨ r = 8 := by omega
    · rw [h6, e6, Option.some.injEq, Prod.mk.injEq] at hb
      exact .inl ⟨h6, by rw [← hb.1, h74], hb.2.symm⟩
    · rw [h7, e7, Option.some.injEq, Prod.mk.injEq] at hb
      exact .inr (.inl ⟨h7, by rw [← hb.1, h80], hb.2.symm⟩)
    · rw [h8, e8, Option.some.injEq, Prod.mk.injEq] at hb
      exact .inr (.inr ⟨h8, by rw [← hb.1, h84, ← ea], hb.2.symm⟩)
  have h67 : Apart (off ha (8 + 24 * i)) 288 (off ha 538) 2 := apart_in hnwh (.inl (by omega)) (by omega) (by omega)
  have h68 := h8a (o := 8 + 24 * i) (n := 288) (by omega) (by omega) (by omega)
  have h78 := h8a (o := 538) (n := 2) (by omega) (by omega) (by omega)
  refine fresh2_kept (fresh_world_rw hpre hS hk0 hW (by decide +kernel) h17 h5 hgot (fun r hr b sz hb => ?_)
    (fun r r2 hr hr2 hne b sz b2 sz2 hb hb2 => ?_)) hk
  · rcases key r b sz hr hb with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact ⟨by decide, by decide, _, hhv, 8 + 24 * i, by omega, rfl⟩
    · exact ⟨by decide, by decide, _, hhv, 538, by omega, rfl⟩
    · exact ⟨by decide, by decide, _, hav, 0, by omega, rfl⟩
  · have k1 := key r b sz hr hb
    have k2 := key r2 b2 sz2 hr2 hb2
    clear hb hb2
    generalize off ha (8 + 24 * i) = A at k1 k2 h67 h68
    generalize off ha 538 = B at k1 k2 h67 h78
    generalize off a 0 = C at k1 k2 h68 h78
    rcases k1 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    rcases k2 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    first
      | exact absurd rfl hne
      | exact h67 | exact apart_symm h67 | exact h68 | exact apart_symm h68 | exact h78 | exact apart_symm h78

/-- **`ls8`'s aliases**: the key's slot from the half and three times the index, the length word, the leaf. -/
theorem al_ls8 {gB : Nat → BitVec 64} {D : MachineData} {i : Nat} (h79 : (gB 79).toNat = 3 * i)
    (h74 : gB 74 = off (gB 73) (8 + 24 * i)) (h80 : gB 80 = off (gB 73) 538) (h84 : gB 84 = gB 30) :
    ∀ q ∈ ls8.aliases, q.1.eval (ls8.envAt k gB D) = (ls8.envAt k gB D).base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  have e79 : gB 79 = BitVec.ofNat 64 (3 * i) := by rw [← h79]; simp
  intro q hq
  simp only [ls8, mkA, mk, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · show BinOp.apply .add .W64 (gB 73) (BinOp.apply .mul .W64 (gB 79) (BitVec.ofNat 64 8)) =
      gB 74 + BitVec.ofInt 64 (-8)
    have e : BitVec.ofNat 64 (8 + 24 * i) = BitVec.ofNat 64 8 + BitVec.ofNat 64 (3 * i) * BitVec.ofNat 64 8 := by
      rw [← BitVec.ofNat_mul, ← BitVec.ofNat_add]; congr 1; ring
    rw [add_eq, mul_eq, h74, e79, off, e, show BitVec.ofInt 64 (-8) = -8 from rfl, n8]
    ring
  · show gB 73 = gB 80 + BitVec.ofInt 64 (-538)
    rw [h80, off, show BitVec.ofInt 64 (-538) = -538 from rfl, n538]
    ring
  · show gB 30 = gB 84 + BitVec.ofInt 64 0
    rw [h84, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]

end

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {f g : FormRs} {tf tg : Option Node}
  {m0 : MachineData} {g' : Nat → BitVec 64} {st : MachineState}

/-- **A key's buffer of the leaf misses a spare block.** -/
theorem buf_not_spare (hpre : AddScaledPre rt S σ0 f g tf tg m0) {σ : RtState} {fc : FormRs} {T : Node}
    {ys : List (BitVec 64 × Nat)} {d : MachineData} (hW : World rt σ0 m0 tf σ fc (some T) ys d) {cx : Path}
    {a : BitVec 64} {ks : List KV} (hT : plug cx (.mk a ks []) = T) (hok : PathOk cx)
    {par : Option (BitVec 64 × Nat)} (hn : NodeAt d.dmem 0 par (.mk a ks [])) {y : BitVec 64 × Nat}
    (hy : y ∈ ys) {p : BitVec 64} (hp : InBufs ks p) : ¬InRange y.1 y.2 p := by
  obtain ⟨j, hj, hr⟩ := hp
  have hk := (gap_leaf hn 0 j hj).1
  rw [slot_false] at hk
  have hcap : ks[j].2.1.length ≤ ks[j].1.cap := hk.1.2.2.2.1
  have hpos : 0 < ks[j].2.1.length := by unfold InRange at hr; omega
  have hr' : InRange ks[j].1.ptr (8 * ks[j].1.cap) p := by unfold InRange at hr ⊢; omega
  have hin : (ks[j].1.ptr, 8 * ks[j].1.cap) ∈ ks.flatMap (·.1.block 8) := by
    refine List.mem_flatMap.mpr ⟨ks[j], List.getElem_mem hj, ?_⟩
    simp [Buf.block, show ks[j].1.cap ≠ 0 by omega]
  have hblk : (ks[j].1.ptr, 8 * ks[j].1.cap) ∈ formBlocks (some T) := by
    show _ ∈ T.blocks
    rw [← hT]
    exact blocks_plug cx _ hok _ (by
      rw [Clone.blocks_mk]; exact List.mem_append_left _ (List.mem_cons_of_mem _ hin))
  have hap := (List.pairwise_append.mp hW.2.2.2.2.2.2.1).2.2 _ hblk y hy
  have hnb := world_nowrap hpre hW (List.mem_append_left _ hblk)
  have hny := world_nowrap hpre hW (List.mem_append_right _ hy)
  intro hyp
  unfold InRange at hyp hr'
  unfold NoWrap at hnb hny
  unfold Apart at hap
  rw [BitVec.toNat_sub] at hyp hr'
  dsimp only at hnb hny hap
  omega

/-- **`ls5`'s leaves**: memory changes on the scratch stack and in the leaf's length word. -/
theorem ls5_mem (hS : 368 ≤ S) (hC : Ctx rt 368 S (xs0 m0 tf) σ0 m0) {P : (Nat → BitVec 64) → MachineData → Prop}
    (hA : At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) ls5 P g' st (rtRel σ0.own)) {Sy : SState}
        {st' : MachineState}
    (hm : Match (ls5.envAt k g' st.data) Sy st'.data) {l1 : List (Nat × Nat × Nat)}
    (hw : writesWithin Sy (l1 ++ [(7, 538, 540)]) = true)
    (hl1 : l1.all (fun q => q.1 == 0 && decide (q.2.2 ≤ 376)) = true) {a : BitVec 64} (h30 : g' 30 = a)
    (hnw : NoWrap a 544) :
    SameOutside st.data.dmem st'.data.dmem (fun p => scratchRet m0 S p ∨ InRange (off a 538) 2 p) := by
  have hc : Std0 ls5 = true := by decide +kernel
  refine fun p hp => hm.sameOutside_within hA.wf hw p fun hR => hp ?_
  rcases inLim_append.mp hR with h | h
  · have hf := frame_of_lim hA (rs0_of_std hc) hS hC hl1 h
    exact .inl (frame_stack hC hf.1 hf.2)
  · obtain ⟨q, hq, b', sz', hb', h1, h2⟩ := h
    rw [List.mem_singleton] at hq
    subst hq
    rw [show (ls5.envAt k g' st.data).regions[7]? = some (g' 30, 544) from rfl, h30, Option.some.injEq,
      Prod.mk.injEq] at hb'
    obtain ⟨rfl, rfl⟩ := hb'
    exact .inr ((inRange_off_iff hnw (by omega) (by omega)).mpr ⟨h1, h2⟩)

/-- **After the copies** (`ls5`): the leaf's length the middle, the middle's value read; the key's half
chosen. At its end the key's slot (`ls8`), else its keys from the index on move a slot on (`ls6`). -/
theorem ls5_step (hp : Placed code k) {Sr : Nat} (hmm : MemmoveSpec Sr) (hSr : Sr + 368 ≤ S)
    (hpre : AddScaledPre rt S σ0 f g tf tg m0)
    (hA : At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) ls5 (PLs4 rt σ0 m0 f g tf tg true) g' st
        (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' =>
      (∃ g'', At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) ls8 (PLs8 rt S σ0 m0 f g tf tg) g'' st'
          (rtRel σ0.own) ∧
        μ (.ls 8) g'' < μ (.ls 5) g') ∨
      (∃ g'', At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) ls6 (PLs6 rt S σ0 m0 f g tf tg) g'' st'
          (rtRel σ0.own) ∧
        μ (.ls 6) g'' < μ (.ls 5) g'))
      st := by
  have hS : 368 ≤ S := by omega
  have hC := ctx hpre hS
  have hc : Std0 ls5 = true := by decide +kernel
  obtain ⟨h65, t, h, kk, kb, m, c, T, cx, a, ks, hFull, hu0, hw538, hcp8, hcp272, hmk, g68, g69, g70, g71, g72⟩ :=
    hA.p
  have hcp272 := hcp272 rfl
  obtain ⟨σ, xs, hG, hW, hCl, hSp, hAr, hPS, h30, hf, h11, hsg⟩ := id hFull
  obtain ⟨h17, h5, h18, h19, h20, h21⟩ := base0 hA hc
  have hmid : 4 ≤ (g' 63).toNat ∧ (g' 63).toNat ≤ 6 := by rw [hsg.1]; exact midOld_bounds _
  obtain ⟨f1, -⟩ := findKey_spec m ks
  rw [hf] at f1
  have hil : (g' 49).toNat ≤ 11 := by simp at f1; omega
  -- the half's length and the index in it
  have hlen_idx : ∀ i ≤ 11, (if i ≤ 5 then i else i - (midOld i + 1)) ≤
      (if i ≤ 5 then midOld i else 10 - midOld i) := by decide
  have hidx : (g' 62).toNat ≤ (if (g' 49).toNat ≤ 5 then (g' 63).toNat else 10 - (g' 63).toNat) := by
    rw [hsg.2.2, hsg.1]; exact hlen_idx _ hil
  set mid := (g' 63).toNat with hmid_def
  set idx := (g' 62).toNat with hidx_def
  have hidx6 : idx ≤ 6 := by split at hidx <;> omega
  set b := g' 65 with hb_def
  have hL : (ks.take mid).length = mid := by rw [List.length_take]; omega
  have hR : (ks.drop (mid + 1)).length = 10 - mid := by rw [List.length_drop]; omega
  -- the blocks
  have hblk := leaf_blk hAr.1 hPS.ok
  have hav : (a, 544) ∈ formBlocks (some T) ++ ([(b, 544)] ++ xs) := List.mem_append_left _ hblk
  have hbv : (b, 544) ∈ formBlocks (some T) ++ ([(b, 544)] ++ xs) := by simp
  have hnwa : NoWrap a 544 := world_nowrap hpre hW hav
  have hnwb : NoWrap b 544 := world_nowrap hpre hW hbv
  have hab : Apart a 544 b 544 := (List.pairwise_append.mp hW.2.2.2.2.2.2.1).2.2 (a, 544) hblk (b, 544) (by simp)
  have hwd : ∀ p, InRegions (formBlocks (some T) ++ ([(b, 544)] ++ xs)) p → ¬scratchRet m0 S p := fun p hp =>
    (world_byte hpre hS hA.kept hW (.inr hp)).2.2
  have hwa : ∀ x < 544, ¬scratchRet m0 S (a + BitVec.ofNat 64 x) := fun x hx => hwd _ ⟨_, hav, Clone.inRange_add hx⟩
  have hwb : ∀ x < 544, ¬scratchRet m0 S (b + BitVec.ofNat 64 x) := fun x hx => hwd _ ⟨_, hbv, Clone.inRange_add hx⟩
  have hnab : ∀ p, InRange a 544 p → ¬InRange b 544 p := fun p h1 h2 => by
    obtain ⟨x, hx, rfl⟩ : ∃ x < 544, p = a + BitVec.ofNat 64 x := by
      obtain ⟨_, hb', x, hx, e⟩ := InRegions.cases (rs := [(a, 544)]) ⟨_, List.mem_singleton_self _, h1⟩
      rw [List.mem_singleton.mp hb'] at hx e; exact ⟨x, hx, e⟩
    exact not_inRange_of_apart hnwa hnwb hab hx h2
  -- the leaf and the new leaf at `ls5`
  have hn := leaf_nodeAt hW hAr.1 hPS (by omega)
  have hgl := gap_leaf hn 0
  have hpar := nodeAt_par hn
  have hbufs : ∀ p, InBufs ks p → ¬InRange a 544 p ∧ InRegions (formBlocks (some T) ++ ([(b, 544)] ++ xs)) p :=
    fun p hp => leaf_bufs hpre hW hAr.1 hPS.ok hn hp
  have hbR := gap_copied h11 hmid.2 hgl hnwb hcp8 hcp272 idx
  have hglI := gap_leaf hn idx
  -- the sides
  set hks := (if (g' 49).toNat ≤ 5 then ks.take mid else ks.drop (mid + 1)) with hks_def
  set ha := (if (g' 49).toNat ≤ 5 then a else b) with ha_def
  have hksl : hks.length = if (g' 49).toNat ≤ 5 then mid else 10 - mid := by
    by_cases hl : (g' 49).toNat ≤ 5 <;> simp [hks_def, hl, hL, hR]
  have hha : ha = a ∨ ha = b := by by_cases hl : (g' 49).toNat ≤ 5 <;> simp [ha_def, hl]
  have hidx' : idx ≤ hks.length := by rw [hksl]; exact hidx
  -- the code's values at `ls5`
  set env := ls5.envAt k g' st.data with henv
  have e6 : env.regions[6]? = some (b, 544) := rfl
  have e7 : env.regions[7]? = some (g' 30, 544) := rfl
  have hb6 : env.base 6 = b := Env.base_eq e6
  have hb7 : env.base 7 = a := (Env.base_eq e7).trans h30
  have h64 : env.vars 64 = if (g' 49).toNat ≤ 5 then 0#64 else 1#64 := hsg.2.1
  have e63 : g' 63 = BitVec.ofNat 64 mid := by simp [hmid_def]
  have e62 : g' 62 = BitVec.ofNat 64 idx := by simp [hidx_def]
  have halfE : halfS.eval env = ha := by
    rw [sel_eval h64]
    show (if _ then env.base 7 + BitVec.ofInt 64 0 else env.base 6 + BitVec.ofInt 64 0) = _
    rw [hb7, hb6, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, BitVec.add_zero]
  have hlenE : hlenS.eval env = BitVec.ofNat 64 hks.length := by
    have hl6 : env.load 6 538 2 = BitVec.ofNat 64 (10 - mid) :=
      ProverAsm.Bus.X64.LayoutOf.DyingNext.load_word (by decide) (by rw [hb6]; exact hw538) (by omega)
    show UnOp.apply (.zext .W16) .W32 ((selS _ _).eval env) = _
    rw [sel_eval h64, hksl]
    by_cases hl : (g' 49).toNat ≤ 5
    · simp only [hl, ↓reduceIte]
      show UnOp.apply (.zext .W16) .W32 (UnOp.apply (.bytes 0 2) .W64 (UnOp.apply .trunc .W16 (g' 63))) = _
      rw [e63]
      have : ∀ j < 7, UnOp.apply (.zext .W16) .W32 (UnOp.apply (.bytes 0 2) .W64
          (UnOp.apply .trunc .W16 (BitVec.ofNat 64 j))) = BitVec.ofNat 64 j := by decide
      exact this mid (by omega)
    · simp only [hl, ↓reduceIte]
      show UnOp.apply (.zext .W16) .W32 (env.load 6 538 2) = _
      rw [hl6]
      have : ∀ j < 7, UnOp.apply (.zext .W16) .W32 (BitVec.ofNat 64 (10 - j)) = BitVec.ofNat 64 (10 - j) := by
        decide
      exact this mid (by omega)
  have hlenN : (BitVec.ofNat 64 hks.length).toNat = hks.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by rw [hksl]; split <;> omega)]
  have i3E : i3S.eval env = BitVec.ofNat 64 (3 * idx) := i3_eq (x := g' 62) (by omega)
  have slotE : slotHS.eval env = off ha (8 + 24 * idx) := by
    show BinOp.apply .add .W64 (BitVec.ofNat 64 8) (BinOp.apply .add .W64 (halfS.eval env)
      (BinOp.apply .mul .W64 (i3S.eval env) (BitVec.ofNat 64 8))) = _
    rw [halfE, i3E]; exact slot_off ha idx
  -- the middle's value
  have hvm := (gap_leaf hn 0 mid hmk).2
  rw [slot_false] at hvm
  unfold ValAt at hvm
  have hlimb : ∀ j : Fin 3, env.load 7 (272 + 8 * j.val + (g' 71).toNat) 8 =
      BitVec.ofNat 64 (ks[mid].2.2.limb j).lane.toNat := fun j => by
    refine load_usize ?_
    rw [hb7, g71, show 272 + 8 * j.val + 24 * mid = 272 + 24 * mid + 8 * j.val by omega, BitVec.ofNat_add,
      ← BitVec.add_assoc]
    exact esAt_limb hvm j
  have hLimbs : Limbs ks[mid].2.2 ((Sym.loadx 7 272 (.var 71) 8).eval env) ((Sym.loadx 7 280 (.var 71) 8).eval env)
      ((Sym.loadx 7 288 (.var 71) 8).eval env) := by
    have h0 : env.load 7 (272 + (g' 71).toNat) 8 = _ := hlimb 0
    have h1 : env.load 7 (280 + (g' 71).toNat) 8 = _ := hlimb 1
    have h2 : env.load 7 (288 + (g' 71).toNat) 8 = _ := hlimb 2
    show Limbs _ (env.load 7 (272 + (g' 71).toNat) 8) (env.load 7 (280 + (g' 71).toNat) 8)
      (env.load 7 (288 + (g' 71).toNat) 8)
    rw [h0, h1, h2]
    exact limbs_eq _
  -- after the leaf: the leaf's length the middle; the halves in memory
  have hafter : ∀ {Sy : SState} {st' : MachineState}, Match env Sy st'.data → ∀ {l1 : List (Nat × Nat × Nat)},
      writesWithin Sy (l1 ++ [(7, 538, 540)]) = true → l1.all (fun q => q.1 == 0 && decide (q.2.2 ≤ 376)) = true →
      (∀ t < 2, findWrite 7 (538 + t) Sy.mem = some (.un .trunc .W16 (.var 63), t)) →
      SameOutside st.data.dmem st'.data.dmem (fun p => scratchRet m0 S p ∨ InRange (off a 538) 2 p) ∧
      HalvesAt st'.data.dmem false false idx ha hks (if (g' 49).toNat ≤ 5 then parOf cx else none)
        (if (g' 49).toNat ≤ 5 then b else a) (if (g' 49).toNat ≤ 5 then ks.drop (mid + 1) else ks.take mid)
        (if (g' 49).toNat ≤ 5 then none else parOf cx) := by
    intro Sy st' hm l1 hw hl1 hwr
    have hs1 := ls5_mem hS hC hA hm hw hl1 h30 hnwa
    have hR1a : ∀ x w, x + w ≤ 538 → ∀ t < w,
        ¬(scratchRet m0 S (off a x + BitVec.ofNat 64 t) ∨ InRange (off a 538) 2 (off a x + BitVec.ofNat 64 t)) :=
      fun x w hxw t ht h => h.elim (fun h' => hwa (x + t) (by omega) (by rw [off, addr_add] at h'; exact h'))
        fun h' => not_inRange_slot (by omega) (by omega) (.inl hxw) t ht h'
    have hR1a0 : ∀ t < 8, ¬(scratchRet m0 S (a + BitVec.ofNat 64 t) ∨ InRange (off a 538) 2 (a + BitVec.ofNat 64 t)) :=
      fun t ht => by
        have := hR1a 0 8 (by omega) t ht
        rwa [off, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
    have hR1buf : ∀ p, InBufs ks p → ¬(scratchRet m0 S p ∨ InRange (off a 538) 2 p) := fun p hp h =>
      h.elim (fun h' => hwd p (hbufs p hp).2 h') fun h' => (hbufs p hp).1 (inRange_leaf h' (by omega))
    have hR1b : ∀ p, (scratchRet m0 S p ∨ InRange (off a 538) 2 p) → ¬InRange b 544 p := fun p h hb' =>
      h.elim (fun h' => hwd p ⟨_, hbv, hb'⟩ h') fun h' => hnab p (inRange_leaf h' (by omega)) hb'
    have hLa : Gap st'.data.dmem a (ks.take mid) idx false false :=
      gap_frame (gap_take hglI mid) hs1 fun j hj => by
        simp only [slot_false]
        rw [hL] at hj
        exact ⟨hR1a _ 24 (by omega), hR1a _ 24 (by omega),
          fun u hu => hR1buf _ (inBufs_take ⟨j, by rw [hL]; exact hj, Clone.inRange_add hu⟩)⟩
    have hLw : WordAt st'.data.dmem (off a 538) 2 (ks.take mid).length := by
      rw [hL, ← h30]
      refine word16_wrote_sym hm e7 (o := 538) (by decide) (by omega) ?_ hwr
      show UnOp.apply .trunc .W16 (g' 63) = _
      rw [e63]
      have : ∀ j < 7, UnOp.apply .trunc .W16 (BitVec.ofNat 64 j) = BitVec.ofNat 64 j := by decide
      exact this mid (by omega)
    have hLp : ParAt st'.data.dmem a (parOf cx) :=
      parAt_congr hpar hs1 hR1a0 fun t ht => hR1a 536 2 (by omega) t ht
    have hRb := side_keep hbR (by rw [hR]; exact hw538) (show ParAt _ b none from hu0)
        (by rw [hR]; omega) hs1 fun p hp =>
      ⟨hR1b p hp, fun hb' => hR1buf p (inBufs_drop hb') hp⟩
    exact ⟨hs1, halves_of ⟨hLa, hLw, hLp⟩ hRb ((g' 49).toNat ≤ 5)⟩
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wLs5 ⟨trivial, rfl, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hcd, hpc⟩ => ?_, fun st1 ⟨hm, hcd, hpc⟩ => ?_, trivial⟩
  · -- the key at the half's end: `ls8`
    have c1 : (CmpOp.apply .ult .W64 (hlenS.eval env) (g' 62) || CmpOp.apply .eq .W64 (hlenS.eval env) (g' 62)) =
        true := hcd.1
    rw [hlenE, cmp_ult, cmp_eq, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, hlenN] at c1
    have hend : idx = hks.length := by
      rcases c1 with e | e
      · rw [← hidx_def] at e; omega
      · have := congrArg BitVec.toNat e
        rw [hlenN, ← hidx_def] at this
        omega
    obtain ⟨hs1, hH⟩ := hafter hm (l1 := [(0, 80, 88), (0, 192, 200), (0, 184, 192), (0, 200, 208)])
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have hH' : HalvesAt st'.data.dmem true true idx ha hks (if (g' 49).toNat ≤ 5 then parOf cx else none)
        (if (g' 49).toNat ≤ 5 then b else a) (if (g' 49).toNat ≤ 5 then ks.drop (mid + 1) else ks.take mid)
        (if (g' 49).toNat ≤ 5 then none else parOf cx) := by
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hH
      refine ⟨?_, h2, h3, h4, h5, h6⟩
      rw [hend] at h1 ⊢
      exact gap_end h1
    set g'' := gOf σLs5End env with hg''
    have hg : ∀ j, j ≤ 29 ∨ (31 ≤ j ∧ j ≤ 64) ∨ (66 ≤ j ∧ j ≤ 72) → g'' j = g' j := fun j hj => by
      rw [hg'', gOf, sv_of_not_mem _ (by simp; omega)]; rfl
    have g30 : g'' 30 = g' 30 := by
      show env.base 7 + BitVec.ofInt 64 0 = _
      rw [Env.base_eq e7, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    have g65 : g'' 65 = g' 65 := by
      show env.base 6 + BitVec.ofInt 64 0 = _
      rw [Env.base_eq e6, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    have g73 : g'' 73 = ha := halfE
    have g74 : g'' 74 = off ha (8 + 24 * idx) := slotE
    have g78 : (g'' 78).toNat = hks.length := by show (hlenS.eval env).toNat = _; rw [hlenE, hlenN]
    have g79 : (g'' 79).toNat = 3 * idx := by show (i3S.eval env).toNat = _; rw [i3E, BitVec.toNat_ofNat]; omega
    have g80 : g'' 80 = off ha 538 := by
      show (selS (.ptr 7 538) (.ptr 6 538)).eval env = _
      rw [sel_eval h64]
      show (if _ then env.base 7 + BitVec.ofInt 64 538 else env.base 6 + BitVec.ofInt 64 538) = _
      rw [hb7, hb6, ha_def]
      by_cases hl : (g' 49).toNat ≤ 5 <;> simp only [hl, ↓reduceIte] <;> rfl
    have g84 : g'' 84 = a := by
      show env.base 7 + BitVec.ofInt 64 0 = _
      rw [hb7, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    have gF : ∀ j, (22 ≤ j ∧ j ≤ 30) ∨ j = 49 ∨ (62 ≤ j ∧ j ≤ 65) → g'' j = g' j := fun j hj => by
      rcases Nat.lt_or_ge j 30 with h' | h'
      · exact hg j (by omega)
      · rcases Nat.lt_or_ge 30 j with h'' | h''
        · rcases Nat.lt_or_ge j 65 with h3 | h3
          · exact hg j (by omega)
          · obtain rfl : j = 65 := by omega
            exact g65
        · obtain rfl : j = 30 := by omega
          exact g30
    have hk1 : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
    have hFull' := full_congr hFull gF
    refine .done _ (.inl ⟨g'', At2.nextOut hA hm hpc (B := ls8) (σ := σLs5End) (p := 6)
      (lim := [(0, 80, 88), (0, 192, 200), (0, 184, 192), (0, 200, 208), (7, 538, 540)]) (by decide +kernel)
      (fresh_ls8 (gB := g'') hpre hS hA.kept hW hk1 hav hbv hab hha ((hg 17 (by omega)).trans h17)
        ((hg 5 (by omega)).trans h5)
        ⟨(hg 18 (by omega)).trans h18, (hg 19 (by omega)).trans h19,
          (hg 20 (by omega)).trans h20, (hg 21 (by omega)).trans h21⟩
        hidx6 g74 g80 g84)
      (al_ls8 (gB := g'') g79 (by rw [g73]; exact g74) (by rw [g73]; exact g80) (by rw [g84, g30, h30]))
      (fun q hq => alignB_bd (g' := g'') hpre hS (c := ls8) (by decide +kernel) ((hg 17 (by omega)).trans h17) q
        (by rwa [show ls8.bounds = alignB from rfl] at hq)) ?_ ?_, mu_rank rfl (by simp [Pos.Ok]) (by decide)⟩)
    · -- the bytes written: the frame's, or the leaves', outer memory or the heap part
      have hsplit : ∀ q ∈ ls5.dirty ++ [(0, 80, 88), (0, 192, 200), (0, 184, 192), (0, 200, 208), (7, 538, 540)],
          (q.1 = 6 ∧ q.2.2 ≤ 544) ∨ (q.1 = 7 ∧ q.2.2 ≤ 544) ∨
            q ∈ ([(0, 0, 368), (5, 0, 24), (0, 80, 88), (0, 192, 200), (0, 184, 192), (0, 200, 208)] :
              List (Nat × Nat × Nat)) := by decide +kernel
      rintro p (⟨q, hq, b', sz', hb', h1, h2⟩ | h)
      · rcases hsplit q hq with ⟨h6, hq2⟩ | ⟨h7, hq2⟩ | hq'
        · rw [h6, e6, Option.some.injEq, Prod.mk.injEq] at hb'
          obtain ⟨rfl, rfl⟩ := hb'
          have hin : InRegions (formBlocks (some T) ++ ([(b, 544)] ++ xs)) p :=
            ⟨_, hbv, show InRange b 544 p from (inRange_iff (by unfold NoWrap at hnwb; omega)).mpr ⟨by omega, by omega⟩⟩
          exact (world_out hW hin (g' := g'')).elim (fun h => .inr (.inr (.inl h))) fun h => .inr (.inl h)
        · rw [h7, e7, h30, Option.some.injEq, Prod.mk.injEq] at hb'
          obtain ⟨rfl, rfl⟩ := hb'
          have hin : InRegions (formBlocks (some T) ++ ([(b, 544)] ++ xs)) p :=
            ⟨_, hav, show InRange a 544 p from (inRange_iff (by unfold NoWrap at hnwa; omega)).mpr ⟨by omega, by omega⟩⟩
          exact (world_out hW hin (g' := g'')).elim (fun h => .inr (.inr (.inl h))) fun h => .inr (.inl h)
        · exact .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel) ⟨q, hq', b', sz', hb', h1, h2⟩)
      · exact .inr (.inl h)
    · -- the state
      change PLs8 rt S σ0 m0 f g tf tg g'' st'.data
      refine ⟨⟨t, h, kk, kb, m, c, T, cx, a, ks, st.data, ha, hks, if (g' 49).toNat ≤ 5 then parOf cx else none,
        if (g' 49).toNat ≤ 5 then b else a, if (g' 49).toNat ≤ 5 then ks.drop (mid + 1) else ks.take mid,
        if (g' 49).toNat ≤ 5 then none else parOf cx, hFull', hA.kept, hk1,
        (df_leaf hm).trans hW.2.1, hs1.mono fun p hp => hp.elim (fun h => .inr (.inr h))
          fun h => .inl (inRange_leaf h (by omega)), ?_, ?_, ?_, g73, g78, ?_, ?_⟩, ?_, by rw [g73]; exact g80,
        by rw [g84, g30, h30]⟩
      · rw [hg 49 (by omega), g65, hg 63 (by omega)]
        exact sides_mk _ a b ks mid (parOf cx)
      · rw [hg 62 (by omega)]; exact hH'
      · rw [hg 62 (by omega)]; exact hidx'
      · rw [hg 62 (by omega)]; exact g74
      · rw [hg 63 (by omega), hg 68 (by omega), hg 69 (by omega), hg 70 (by omega)]
        exact ⟨hmk, g68, g69, g70, hLimbs⟩
      · rw [hg 62 (by omega)]; exact g79
  · -- the half's keys from the index on move a slot on: `memmove`
    have c1 : (CmpOp.apply .ult .W64 (hlenS.eval env) (g' 62) || CmpOp.apply .eq .W64 (hlenS.eval env) (g' 62)) =
        false := hcd.1
    rw [hlenE, cmp_ult, cmp_eq, Bool.or_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne, hlenN] at c1
    have hkl6 : hks.length ≤ 6 := by rw [hksl]; split <;> omega
    have hlt : idx < hks.length := by
      rcases Nat.lt_or_ge idx hks.length with h' | h'
      · exact h'
      · exact absurd (BitVec.eq_of_toNat_eq (by rw [hlenN, ← hidx_def]; omega)) c1.2
    obtain ⟨hs1, hH⟩ := hafter hm
      (l1 := [(0, 0, 8), (0, 32, 40), (0, 16, 24), (0, 56, 64), (0, 24, 32), (0, 80, 88), (0, 192, 200), (0, 184, 192),
        (0, 200, 208)]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    obtain ⟨hg1, hg2, hg3, hg4, hg5, hg6⟩ := hH
    have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
    have hk01 : KeptRel (rtRel σ0.own) m0.dmem st1.data.dmem := hA.kept.trans hk1
    have hrsp := rsp_leaf hA hc hm (by decide +kernel)
    have hhv : (ha, 544) ∈ formBlocks (some T) ++ ([(b, 544)] ++ xs) :=
        by rcases hha with e | e <;> rw [e] <;> assumption
    have hnwh : NoWrap ha 544 := world_nowrap hpre hW hhv
    have x24E : (x24 62).eval env = BitVec.ofNat 64 (24 * idx) := (x24_eq (x := g' 62) (by omega)).1
    -- the call's arguments
    have hrdi : reg st1.data .rdi = off ha (32 + 24 * idx) := by
      rw [show reg st1.data .rdi = _ from
        hm.regs .rdi (.bin .add .W64 (.lit 24) (.bin .add .W64 (.bin .add .W64 (.lit 8) halfS) (x24 62)))
          (by decide +kernel)]
      show BinOp.apply .add .W64 (BitVec.ofNat 64 24) (BinOp.apply .add .W64
        (BinOp.apply .add .W64 (BitVec.ofNat 64 8) (halfS.eval env)) ((x24 62).eval env)) = _
      have e : BitVec.ofNat 64 (32 + 24 * idx) = BitVec.ofNat 64 24 + BitVec.ofNat 64 8 + BitVec.ofNat 64 (24 * idx) :=
          by
        rw [← BitVec.ofNat_add, ← BitVec.ofNat_add]
      simp only [halfE, x24E, add_eq, off, e]
      ring
    have hrsi : reg st1.data .rsi = off ha (8 + 24 * idx) := by
      rw [show reg st1.data .rsi = _ from hm.regs .rsi slotHS (by decide +kernel)]; exact slotE
    have hrdx : (reg st1.data .rdx).toNat = 24 * (hks.length - idx) := by
      rw [show reg st1.data .rdx = _ from hm.regs .rdx
        (.bin .add .W64 (.bin .shl .W32 (.bin .sub .W32 hlenS (.var 62)) (.lit 3))
          (.bin .mul .W64 (.bin .shl .W32 (.bin .sub .W32 hlenS (.var 62)) (.lit 3)) (.lit 2))) (by decide +kernel)]
      show (BinOp.apply .add .W64 (BinOp.apply .shl .W32 (BinOp.apply .sub .W32 (hlenS.eval env) (g' 62))
        (BitVec.ofNat 64 3)) (BinOp.apply .mul .W64 (BinOp.apply .shl .W32 (BinOp.apply .sub .W32
          (hlenS.eval env) (g' 62)) (BitVec.ofNat 64 3)) (BitVec.ofNat 64 2))).toNat = _
      rw [hlenE, e62, size_val _ (by omega) _ (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hwh1 : ∀ x < 544, (st1.data.dmem.get? (ha + BitVec.ofNat 64 x)).isSome ∧
        ¬scratchRet m0 S (ha + BitVec.ofNat 64 x) := fun x hx =>
      ⟨hk1 _ (world_byte hpre hS hA.kept hW (.inr ⟨_, hhv, Clone.inRange_add hx⟩)).1,
        hwd _ ⟨_, hhv, Clone.inRange_add hx⟩⟩
    have hPc : MemmovePre Sr st1.data ∧ st1.data.df = false :=
      ⟨memmove_pre hpre hS hSr hk01 hrsp hnwh hwh1 (by omega) (by omega) (by omega) (by omega) hrdi hrsi hrdx,
        (df_leaf hm).trans hW.2.1⟩
    refine Eventually.mono (At2.call hA hm hpc hmm hPc rfl (B := ls6) (σ := σLs5Mv) (res := []) (resM := []) (p := 6)
      (lim := [(0, 0, 8), (0, 32, 40), (0, 16, 24), (0, 56, 64), (0, 24, 32), (0, 80, 88), (0, 192, 200), (0, 184, 192),
        (0, 200, 208), (7, 538, 540)]) (clim := [(6, 0, 544), (7, 0, 544)]) (cp := [])
      (Rc := scratch st1.data Sr) (by decide +kernel) ?_) fun st2 h => .inr
          ⟨_, h, mu_rank rfl (by simp [Pos.Ok]) (by decide)⟩
    intro st2 ⟨hq, hdf2⟩
    obtain ⟨hby, hs12, hk12, hsv⟩ :=
      memmove_post hpre hS hSr hrsp (fun x hx => (hwh1 x hx).2) (by omega) hrdi hrsi hrdx hq
    have hdst : ∀ p, InRange (off ha (32 + 24 * idx)) (24 * (hks.length - idx)) p → InRange ha 544 p :=
      fun p h => inRange_leaf h (by omega)
    have hscr : ∀ p, scratch st1.data Sr p → ¬InRegions (formBlocks (some T) ++ ([(b, 544)] ++ xs)) p :=
      fun p h hin => hwd p hin (callee_out hC hSr hrsp h).2.2
    have hbufb : ∀ p, InBufs ks p → ¬InRange b 544 p := fun p hp =>
      buf_not_spare hpre hW hAr.1 hPS.ok hn (y := (b, 544)) (by simp) hp
    set g'' := gC σLs5Mv [] [] env st2.data with hg''
    have hgO : ∀ j, g'' j = gOf σLs5Mv env j := fun j => gC_gok σLs5Mv [] [] env st2.data j (by simp [exOf])
    refine ⟨⟨hs12.mono fun p hp => hp.elim (fun h => .inr (.inl h)) fun h => .inl ?_,
        fun p hp => .inl (callee_out hC hSr hrsp hp).1,
        fun r b' sz hr j hj hrc => ?_, Kept.toRel hk12, hsv⟩,
      (fun c hc => by cases hc), fresh2_none (Nat.le_of_eq rfl), (fun q hq => by cases hq),
      (fun q hq => by cases hq), ?_, ?_⟩
    · -- the destination: a byte of the half, region 6 or 7
      have hp := (inRange_iff (by unfold NoWrap at hnwh; omega)).mp (hdst p h)
      rcases hha with e | e
      · rw [e] at hp
        exact inLim_append (l1 := [(6, 0, 544)]).mpr (.inr ⟨_, List.mem_singleton_self _, a, 544,
          by rw [e7, h30], show a.toNat + 0 ≤ p.toNat by omega, hp.2⟩)
      · rw [e] at hp
        exact inLim_append (l1 := [(6, 0, 544)]).mpr (.inl ⟨_, List.mem_singleton_self _, b, 544, e6,
          show b.toNat + 0 ≤ p.toNat by omega, hp.2⟩)
    · -- the cut's regions miss the scratch stack
      have : r < 8 := by
        have := regions_lt (B := ls5.toCut) (g' := g') hr
        have : ls5.rs.length = 8 := rfl
        omega
      rcases Nat.lt_or_ge r 6 with h6 | h6
      · exact std_not_scratch hpre hS hA hc hSr hrsp h6 hr hj hrc
      · obtain rfl | rfl : r = 6 ∨ r = 7 := by omega
        · rw [e6, Option.some.injEq, Prod.mk.injEq] at hr
          obtain ⟨rfl, rfl⟩ := hr
          exact hscr _ hrc ⟨_, hbv, Clone.inRange_add hj⟩
        · rw [e7, h30, Option.some.injEq, Prod.mk.injEq] at hr
          obtain ⟨rfl, rfl⟩ := hr
          exact hscr _ hrc ⟨_, hav, Clone.inRange_add hj⟩
    · -- the bytes written: the frame's, or the leaves', outer memory or the heap part
      have hsplit : ∀ q ∈ ls5.dirty ++ [(0, 0, 8), (0, 32, 40), (0, 16, 24), (0, 56, 64), (0, 24, 32), (0, 80, 88),
          (0, 192, 200), (0, 184, 192), (0, 200, 208), (7, 538, 540)] ++ [(6, 0, 544), (7, 0, 544)],
          (q.1 = 6 ∧ q.2.2 ≤ 544) ∨ (q.1 = 7 ∧ q.2.2 ≤ 544) ∨
            q ∈ ([(0, 0, 368), (5, 0, 24), (0, 0, 8), (0, 32, 40), (0, 16, 24), (0, 56, 64), (0, 24, 32), (0, 80, 88),
              (0, 192, 200), (0, 184, 192), (0, 200, 208)] : List (Nat × Nat × Nat)) := by decide +kernel
      rintro p (⟨q, hq, b', sz', hb', h1, h2⟩ | h)
      · rcases hsplit q hq with ⟨h6, hq2⟩ | ⟨h7, hq2⟩ | hq'
        · rw [h6, e6, Option.some.injEq, Prod.mk.injEq] at hb'
          obtain ⟨rfl, rfl⟩ := hb'
          have hin : InRegions (formBlocks (some T) ++ ([(b, 544)] ++ xs)) p :=
            ⟨_, hbv, show InRange b 544 p from (inRange_iff (by unfold NoWrap at hnwb; omega)).mpr ⟨by omega, by omega⟩⟩
          exact (world_out hW hin (g' := g'')).elim (fun h => .inr (.inr (.inl h))) fun h => .inr (.inl h)
        · rw [h7, e7, h30, Option.some.injEq, Prod.mk.injEq] at hb'
          obtain ⟨rfl, rfl⟩ := hb'
          have hin : InRegions (formBlocks (some T) ++ ([(b, 544)] ++ xs)) p :=
            ⟨_, hav, show InRange a 544 p from (inRange_iff (by unfold NoWrap at hnwa; omega)).mpr ⟨by omega, by omega⟩⟩
          exact (world_out hW hin (g' := g'')).elim (fun h => .inr (.inr (.inl h))) fun h => .inr (.inl h)
        · exact .inl (covered_all (ex := exOf [] []) (gC_gok _ _ _ _ _) (by decide +kernel)
            ⟨q, hq', b', sz', hb', h1, h2⟩)
      · exact .inr (.inl h)
    -- the half's keys moved, the rest kept
    have hR12 : ∀ p, (scratch st1.data Sr p ∨ InRange (off ha (32 + 24 * idx)) (24 * (hks.length - idx)) p) →
        InRange (off ha (32 + 24 * idx)) (24 * (hks.length - idx)) p ∨ ¬(InRange ha 544 p ∨ InBufs hks p) :=
      fun p hp => hp.elim (fun h => .inr fun h' => h'.elim (fun h'' => hscr p h ⟨_, hhv, h''⟩)
        fun h'' => hscr p h ((hbufs p ((sides_bufs
            (sides_mk ((g' 49).toNat ≤ 5) a b ks mid (parOf cx))).1 h'')).2)) .inl
    have hbufh : ∀ p, InBufs hks p → ¬InRange ha 544 p := fun p hp hr => by
      have hp' := (sides_bufs (sides_mk ((g' 49).toNat ≤ 5) a b ks mid (parOf cx))).1 hp
      rcases hha with e | e <;> rw [e] at hr
      · exact (hbufs p hp').1 hr
      · exact hbufb p hp' hr
    have hgap := gap_keys (by omega) hidx' hg1 hby hs12 hR12 hbufh
    obtain ⟨hlen2, hpar2⟩ := lenPar_keep hg2 hg3 hnwh hs12 (by omega) (by omega) fun p hp =>
      (hR12 p hp).elim .inr fun h => .inl fun h' => h (.inl h')
    have hoa : ∀ p, InRange (off ha (32 + 24 * idx)) (24 * (hks.length - idx)) p →
        ¬InRange (if (g' 49).toNat ≤ 5 then b else a) 544 p := fun p h ho => by
      have hh := hdst p h
      by_cases hl : (g' 49).toNat ≤ 5
      · simp only [ha_def, hl, ↓reduceIte] at hh ho; exact hnab p hh ho
      · simp only [ha_def, hl, ↓reduceIte] at hh ho; exact hnab p ho hh
    have hoks : ∀ p, InBufs (if (g' 49).toNat ≤ 5 then ks.drop (mid + 1) else ks.take mid) p → InBufs ks p :=
      fun p hp => (sides_bufs (sides_mk ((g' 49).toNat ≤ 5) a b ks mid (parOf cx))).2 hp
    have hol : (if (g' 49).toNat ≤ 5 then ks.drop (mid + 1) else ks.take mid).length < 11 := by
      split <;> simp <;> omega
    have hov' : ((if (g' 49).toNat ≤ 5 then b else a), 544) ∈ formBlocks (some T) ++ ([(b, 544)] ++ xs) := by
      by_cases hl : (g' 49).toNat ≤ 5 <;> simp only [hl, ↓reduceIte] <;> assumption
    obtain ⟨hg4', hg5', hg6'⟩ := side_keep hg4 hg5 hg6 hol hs12 fun p hp => by
      rcases hp with h | h
      · exact ⟨fun ho => hscr p h ⟨_, hov', ho⟩, fun hb' => hscr p h (hbufs p (hoks p hb')).2⟩
      · refine ⟨hoa p h, fun hb' => ?_⟩
        have hh := hdst p h
        rcases hha with e | e <;> rw [e] at hh
        · exact (hbufs p (hoks p hb')).1 hh
        · exact hbufb p (hoks p hb') hh
    -- the ghosts
    have hg : ∀ j, j ≤ 29 ∨ (31 ≤ j ∧ j ≤ 64) ∨ (66 ≤ j ∧ j ≤ 72) → g'' j = g' j := fun j hj => by
      rw [hgO, gOf, sv_of_not_mem _ (by simp; omega)]; rfl
    have g30 : g'' 30 = g' 30 := by
      rw [hgO]
      show env.base 7 + BitVec.ofInt 64 0 = _
      rw [Env.base_eq e7, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    have g65 : g'' 65 = g' 65 := by
      rw [hgO]
      show env.base 6 + BitVec.ofInt 64 0 = _
      rw [Env.base_eq e6, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    have gF : ∀ j, (22 ≤ j ∧ j ≤ 30) ∨ j = 49 ∨ (62 ≤ j ∧ j ≤ 65) → g'' j = g' j := fun j hj => by
      rcases Nat.lt_or_ge j 30 with h' | h'
      · exact hg j (by omega)
      · rcases Nat.lt_or_ge 30 j with h'' | h''
        · rcases Nat.lt_or_ge j 65 with h3 | h3
          · exact hg j (by omega)
          · obtain rfl : j = 65 := by omega
            exact g65
        · obtain rfl : j = 30 := by omega
          exact g30
    have g73 : g'' 73 = ha := by rw [hgO]; exact halfE
    have g74 : g'' 74 = off ha (8 + 24 * idx) := by rw [hgO]; exact slotE
    have g78 : (g'' 78).toNat = hks.length := by rw [hgO]; show (hlenS.eval env).toNat = _; rw [hlenE, hlenN]
    have g76 : (g'' 76).toNat = 24 * idx := by
      rw [hgO]; show ((x24 62).eval env).toNat = _; rw [x24E, BitVec.toNat_ofNat]; omega
    have g77 : (g'' 77).toNat = 24 * (hks.length - idx) := by
      rw [hgO]
      show (BinOp.apply .add .W64 (BinOp.apply .shl .W32 (BinOp.apply .sub .W32 (hlenS.eval env) (g' 62))
        (BitVec.ofNat 64 3)) (BinOp.apply .mul .W64 (BinOp.apply .shl .W32 (BinOp.apply .sub .W32
          (hlenS.eval env) (g' 62)) (BitVec.ofNat 64 3)) (BitVec.ofNat 64 2))).toNat = _
      rw [hlenE, e62, size_val _ (by omega) _ (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hLimbs' : Limbs ks[mid].2.2 (g'' 81) (g'' 82) (g'' 83) := by rw [hgO, hgO, hgO]; exact hLimbs
    refine ⟨⟨t, h, kk, kb, m, c, T, cx, a, ks, st.data, ha, hks, if (g' 49).toNat ≤ 5 then parOf cx else none,
        if (g' 49).toNat ≤ 5 then b else a, if (g' 49).toNat ≤ 5 then ks.drop (mid + 1) else ks.take mid,
        if (g' 49).toNat ≤ 5 then none else parOf cx, full_congr hFull gF, hA.kept, hk1.trans hk12, hdf2,
        (hs1.trans hs12).mono fun p hp => ?_, ?_, ?_, ?_, g73, g78, ?_, ?_⟩, ?_, ?_⟩
    · rcases hp with (h | h) | h | h
      · exact .inr (.inr h)
      · exact .inl (inRange_leaf h (by omega))
      · exact .inr (.inr (callee_out hC hSr hrsp h).2.2)
      · have := hdst p h
        rcases hha with e | e <;> rw [e] at this
        · exact .inl this
        · exact .inr (.inl (by rw [g65]; exact this))
    · rw [hg 49 (by omega), g65, hg 63 (by omega)]
      exact sides_mk _ a b ks mid (parOf cx)
    · rw [hg 62 (by omega)]; exact ⟨hgap, hlen2, hpar2, hg4', hg5', hg6'⟩
    · rw [hg 62 (by omega)]; exact hidx'
    · rw [hg 62 (by omega)]; exact g74
    · rw [hg 63 (by omega), hg 68 (by omega), hg 69 (by omega), hg 70 (by omega)]
      exact ⟨hmk, g68, g69, g70, hLimbs'⟩
    · rw [hg 62 (by omega)]; exact g76
    · rw [hg 62 (by omega), g78]; exact g77

end

/-- The ghosts `ls7 → ls8` sets: three times the index (79), the half's length word (80), the leaf (84). -/
abbrev σLs7 : List (Nat × Sym) := [(79, i3S), (80, .bin .add .W64 (.var 73) (.lit 538)), (84, .var 30)]

sym_walk wLs6 := run code jt cuts ls6.i ls6.S
sym_walk wLs7 := run code jt cuts ls7.i ls7.S

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {f g : FormRs} {tf tg : Option Node}
  {m0 : MachineData} {g' : Nat → BitVec 64} {st : MachineState}

/-- **The half's keys moved** (`ls6`): its values' `memmove`, on to `ls7`. -/
theorem ls6_step (hp : Placed code k) {Sr : Nat} (hmm : MemmoveSpec Sr) (hSr : Sr + 368 ≤ S)
    (hpre : AddScaledPre rt S σ0 f g tf tg m0)
    (hA : At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) ls6 (PLs6 rt S σ0 m0 f g tf tg) g' st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => ∃ g'',
      At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) ls7 (Split rt S σ0 m0 f g tf tg true true) g'' st'
          (rtRel σ0.own) ∧
        μ (.ls 7) g'' < μ (.ls 6) g') st := by
  have hS : 368 ≤ S := by omega
  have hC := ctx hpre hS
  have hc : Std0 ls6 = true := by decide +kernel
  obtain ⟨⟨t, h, kk, kb, m, c, T, cx, a, ks, d0, ha, hks, hpar, oa, oks, opar, hFull, hk0, hk, hdf, hs0, hSd, hH,
    hidx, g73, g78, g74, hmidx⟩, g76, g77⟩ := hA.p
  obtain ⟨σ, xs, hG, hW, hCl, hSp, hAr, hPS, h30, hf, h11, hsg⟩ := id hFull
  have hmid : 4 ≤ (g' 63).toNat ∧ (g' 63).toNat ≤ 6 := by rw [hsg.1]; exact midOld_bounds _
  set b := g' 65 with hb_def
  set idx := (g' 62).toNat with hidx_def
  have hblk := leaf_blk hAr.1 hPS.ok
  have hav : (a, 544) ∈ formBlocks (some T) ++ ([(b, 544)] ++ xs) := List.mem_append_left _ hblk
  have hbv : (b, 544) ∈ formBlocks (some T) ++ ([(b, 544)] ++ xs) := by simp
  have hnwa : NoWrap a 544 := world_nowrap hpre hW hav
  have hnwb : NoWrap b 544 := world_nowrap hpre hW hbv
  have hab : Apart a 544 b 544 := (List.pairwise_append.mp hW.2.2.2.2.2.2.1).2.2 (a, 544) hblk (b, 544) (by simp)
  have hwd : ∀ p, InRegions (formBlocks (some T) ++ ([(b, 544)] ++ xs)) p → ¬scratchRet m0 S p := fun p hp =>
    (world_byte hpre hS hk0 hW (.inr hp)).2.2
  have hn := leaf_nodeAt hW hAr.1 hPS (by omega)
  have hbufs : ∀ p, InBufs ks p → ¬InRange a 544 p ∧ InRegions (formBlocks (some T) ++ ([(b, 544)] ++ xs)) p :=
    fun p hp => leaf_bufs hpre hW hAr.1 hPS.ok hn hp
  have hbufb : ∀ p, InBufs ks p → ¬InRange b 544 p := fun p hp =>
    buf_not_spare hpre hW hAr.1 hPS.ok hn (y := (b, 544)) (by simp) hp
  have hlens : hks.length ≤ 6 ∧ oks.length ≤ 6 := by
    unfold Sides at hSd
    split at hSd <;> obtain ⟨-, rfl, -, -, rfl, -⟩ := hSd <;> simp <;> omega
  have hab' := sides_addr hSd
  have hhv : (ha, 544) ∈ formBlocks (some T) ++ ([(b, 544)] ++ xs) := by
    rcases hab' with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;> assumption
  have hov : (oa, 544) ∈ formBlocks (some T) ++ ([(b, 544)] ++ xs) := by
    rcases hab' with ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e] <;> assumption
  have hnwh : NoWrap ha 544 := world_nowrap hpre hW hhv
  have hbh : ∀ p, InBufs hks p → InBufs ks p := fun _ => (sides_bufs hSd).1
  have hbo : ∀ p, InBufs oks p → InBufs ks p := fun _ => (sides_bufs hSd).2
  have hnho : ∀ p, InRange ha 544 p → ¬InRange oa 544 p := fun p h1 h2 => by
    have hap : Apart ha 544 oa 544 := by
      rcases hab' with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2]
      · exact hab
      · exact apart_symm hab
    have hnwo : NoWrap oa 544 := world_nowrap hpre hW hov
    unfold InRange at h1 h2
    unfold NoWrap at hnwh hnwo
    unfold Apart at hap
    rw [BitVec.toNat_sub] at h1 h2
    omega
  have hbufn : ∀ p, InBufs ks p → ¬InRange ha 544 p ∧ ¬InRange oa 544 p := fun p hp => by
    rcases hab' with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2]
    · exact ⟨(hbufs p hp).1, hbufb p hp⟩
    · exact ⟨hbufb p hp, (hbufs p hp).1⟩
  have hL78 : (g' 78).toNat = hks.length := g78
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wLs6 ⟨rfl, trivial⟩ ?_
  refine ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hk01 : KeptRel (rtRel σ0.own) m0.dmem st1.data.dmem := hA.kept.trans hk1
  have hrsp := rsp_leaf hA hc hm (by decide +kernel)
  have hs1 : SameOutside st.data.dmem st1.data.dmem (scratchRet m0 S) := fun p hp =>
    hm.sameOutside_within hA.wf (lim := [(0, 0, 8)]) (by decide +kernel) p fun hR => hp (by
      have hf := frame_of_lim hA (rs0_of_std hc) hS hC (lim := [(0, 0, 8)]) (by decide +kernel) hR
      exact frame_stack hC hf.1 hf.2)
  obtain ⟨hg1, hg2, hg3, hg4, hg5, hg6⟩ := halves_keep hH (by omega) (by omega) hs1 fun p hp =>
    ⟨fun h => hwd p ⟨_, hhv, h⟩ hp, fun h => hwd p (hbufs p (hbh p h)).2 hp, fun h => hwd p ⟨_, hov, h⟩ hp,
      fun h => hwd p (hbufs p (hbo p h)).2 hp⟩
  -- the call's arguments
  have hrdi : reg st1.data .rdi = off ha (296 + 24 * idx) := by
    rw [show reg st1.data .rdi = _ from hm.regs .rdi (.bin .add .W64 (.lit 296) (.bin .add .W64 (.var 73) (.var 76)))
      (by decide +kernel)]
    show BinOp.apply .add .W64 (BitVec.ofNat 64 296) (BinOp.apply .add .W64 (g' 73) (g' 76)) = _
    have e76 : g' 76 = BitVec.ofNat 64 (24 * idx) := by rw [← g76]; simp
    have e : BitVec.ofNat 64 (296 + 24 * idx) = BitVec.ofNat 64 296 + BitVec.ofNat 64 (24 * idx) := by
      rw [← BitVec.ofNat_add]
    rw [add_eq, add_eq, g73, e76, off, e]
    ring
  have hrsi : reg st1.data .rsi = off ha (272 + 24 * idx) := by
    rw [show reg st1.data .rsi = _ from hm.regs .rsi (.bin .add .W64 (.lit 272) (.bin .add .W64 (.var 73) (.var 76)))
      (by decide +kernel)]
    show BinOp.apply .add .W64 (BitVec.ofNat 64 272) (BinOp.apply .add .W64 (g' 73) (g' 76)) = _
    have e76 : g' 76 = BitVec.ofNat 64 (24 * idx) := by rw [← g76]; simp
    have e : BitVec.ofNat 64 (272 + 24 * idx) = BitVec.ofNat 64 272 + BitVec.ofNat 64 (24 * idx) := by
      rw [← BitVec.ofNat_add]
    rw [add_eq, add_eq, g73, e76, off, e]
    ring
  have hrdx : (reg st1.data .rdx).toNat = 24 * (hks.length - idx) := by
    rw [show reg st1.data .rdx = _ from hm.regs .rdx (.var 77) (by decide +kernel), ← hL78]; exact g77
  have hwh1 : ∀ x < 544, (st1.data.dmem.get? (ha + BitVec.ofNat 64 x)).isSome ∧
      ¬scratchRet m0 S (ha + BitVec.ofNat 64 x) := fun x hx =>
    ⟨(hk.trans hk1) _ (world_byte hpre hS hk0 hW (.inr ⟨_, hhv, Clone.inRange_add hx⟩)).1,
      hwd _ ⟨_, hhv, Clone.inRange_add hx⟩⟩
  have hPc : MemmovePre Sr st1.data ∧ st1.data.df = false :=
    ⟨memmove_pre hpre hS hSr hk01 hrsp hnwh hwh1 (by omega) (by omega) (by omega) (by omega) hrdi hrsi hrdx,
      (df_leaf hm).trans hdf⟩
  refine Eventually.mono (At2.call hA hm hpc hmm hPc rfl (B := ls7) (σ := []) (res := []) (resM := []) (p := 6)
    (lim := [(0, 0, 8)]) (clim := []) (cp := [])
    (Rc := fun p => scratch st1.data Sr p ∨ InRange (off ha (296 + 24 * idx)) (24 * (hks.length - idx)) p)
    (by decide +kernel) ?_) fun st2 h => ⟨_, h, mu_rank rfl (by simp [Pos.Ok]) (by decide)⟩
  intro st2 ⟨hq, hdf2⟩
  obtain ⟨hby, hs12, hk12, hsv⟩ :=
    memmove_post hpre hS hSr hrsp (fun x hx => (hwh1 x hx).2) (by omega) hrdi hrsi hrdx hq
  have hdst : ∀ p, InRange (off ha (296 + 24 * idx)) (24 * (hks.length - idx)) p → InRange ha 544 p := fun p h =>
    inRange_leaf h (by omega)
  have hscr : ∀ p, scratch st1.data Sr p → ¬InRegions (formBlocks (some T) ++ ([(b, 544)] ++ xs)) p :=
    fun p h hin => hwd p hin (callee_out hC hSr hrsp h).2.2
  set env := ls6.envAt k g' st.data
  set g'' := gC [] [] [] env st2.data
  have hgg : g'' = g' := funext fun j => by
    rw [show g'' j = _ from gC_gok [] [] [] env st2.data j (by simp [exOf])]
    rfl
  refine ⟨⟨hs12.mono fun p hp => .inr (.inl hp),
      fun p hp => hp.elim (fun h => .inl (callee_out hC hSr hrsp h).1) fun h =>
        (world_out hW ⟨_, hhv, hdst p h⟩ (g' := g')).elim .inl fun h => h.elim (fun h => .inl (.inl h)) .inr,
      fun r b' sz hr j hj hrc => ?_, Kept.toRel hk12, hsv⟩,
    (fun c hc => by cases hc), fresh2_none (Nat.le_of_eq rfl), (fun q hq => by cases hq),
    (fun q hq => by cases hq),
    fun p h => h.elim (fun h => .inl (covered_all (ex := exOf [] []) (gC_gok _ _ _ _ _) (by decide +kernel) h))
      (fun h => .inr (.inl h)), ?_⟩
  · have hr6 : r < 6 := by
      have := regions_lt (B := ls6.toCut) (g' := g') hr
      have : ls6.rs.length = 6 := rfl
      omega
    rcases hrc with h | h
    · exact std_not_scratch hpre hS hA hc hSr hrsp hr6 hr hj h
    · exact world_not_std hpre hS hA hc hk0 hW hr6 hr hj ⟨_, hhv, hdst _ h⟩
  -- the half's values moved, the rest kept
  have hR12 : ∀ p, (scratch st1.data Sr p ∨ InRange (off ha (296 + 24 * idx)) (24 * (hks.length - idx)) p) →
      InRange (off ha (296 + 24 * idx)) (24 * (hks.length - idx)) p ∨ ¬(InRange ha 544 p ∨ InBufs hks p) :=
    fun p hp => hp.elim (fun h => .inr fun h' => h'.elim (fun h'' => hscr p h ⟨_, hhv, h''⟩)
      fun h'' => hscr p h (hbufs p (hbh p h'')).2) .inl
  have hgap := gap_vals (by omega) hidx hnwh hg1 hby hs12 hR12 fun p hp => (hbufn p (hbh p hp)).1
  obtain ⟨hlen2, hpar2⟩ := lenPar_keep hg2 hg3 hnwh hs12 (by omega) (by omega) fun p hp =>
    (hR12 p hp).elim .inr fun h => .inl fun h' => h (.inl h')
  obtain ⟨hg4', hg5', hg6'⟩ := side_keep hg4 hg5 hg6 (by omega) hs12 fun p hp => by
    rcases hp with h | h
    · exact ⟨fun ho => hscr p h ⟨_, hov, ho⟩, fun hb' => hscr p h (hbufs p (hbo p hb')).2⟩
    · exact ⟨hnho p (hdst p h), fun hb' => (hbufn p (hbo p hb')).1 (hdst p h)⟩
  rw [hgg]
  refine ⟨t, h, kk, kb, m, c, T, cx, a, ks, d0, ha, hks, hpar, oa, oks, opar, hFull, hk0, (hk.trans hk1).trans hk12,
    hdf2, ((hs0.trans hs1).trans hs12).mono fun p hp => ?_, hSd, ⟨hgap, hlen2, hpar2, hg4', hg5', hg6'⟩, hidx, g73,
    g78, g74, hmidx⟩
  rcases hp with (h | h) | h | h
  · exact h
  · exact .inr (.inr h)
  · exact .inr (.inr (callee_out hC hSr hrsp h).2.2)
  · rcases hab' with ⟨e, -⟩ | ⟨e, -⟩ <;> have := hdst p h <;> rw [e] at this
    · exact .inl this
    · exact .inr (.inl this)

/-- **The half's slots moved** (`ls7`): on to the key's slot (`ls8`). -/
theorem ls7_step (hp : Placed code k) (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : 368 ≤ S)
    (hA : At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) ls7 (Split rt S σ0 m0 f g tf tg true true) g' st
        (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => ∃ g'',
      At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) ls8 (PLs8 rt S σ0 m0 f g tf tg) g'' st' (rtRel σ0.own) ∧
        μ (.ls 8) g'' < μ (.ls 7) g') st := by
  have hc : Std0 ls7 = true := by decide +kernel
  obtain ⟨t, h, kk, kb, m, c, T, cx, a, ks, d0, ha, hks, hpar, oa, oks, opar, hFull, hk0, hk, hdf, hs0, hSd, hH,
    hidx, g73, g78, g74, hmidx⟩ := hA.p
  obtain ⟨σ, xs, hG, hW, hCl, hSp, hAr, hPS, h30, hf, h11, hsg⟩ := id hFull
  have hmid : 4 ≤ (g' 63).toNat ∧ (g' 63).toNat ≤ 6 := by rw [hsg.1]; exact midOld_bounds _
  have hlens : hks.length ≤ 6 := by
    unfold Sides at hSd
    split at hSd <;> obtain ⟨-, rfl, -, -, -, -⟩ := hSd <;> simp <;> omega
  have hblk := leaf_blk hAr.1 hPS.ok
  have hav : (a, 544) ∈ formBlocks (some T) ++ ([(g' 65, 544)] ++ xs) := List.mem_append_left _ hblk
  have hbv : (g' 65, 544) ∈ formBlocks (some T) ++ ([(g' 65, 544)] ++ xs) := by simp
  have hab : Apart a 544 (g' 65) 544 :=
    (List.pairwise_append.mp hW.2.2.2.2.2.2.1).2.2 (a, 544) hblk (g' 65, 544) (by simp)
  have hha : ha = a ∨ ha = g' 65 := by
    rcases sides_addr hSd with ⟨e, -⟩ | ⟨e, -⟩
    · exact .inl e
    · exact .inr e
  obtain ⟨h17, h5, h18, h19, h20, h21⟩ := base0 hA hc
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wLs7 ⟨trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, _, hpc⟩ => .done _
      ⟨gOf σLs7 (ls7.envAt k g' st.data), ?_, mu_rank rfl (by simp [Pos.Ok]) (by decide)⟩, trivial⟩
  have hmem := mem_same hm hA.wf (by decide +kernel)
  have hk1 : Kept st.data.dmem st'.data.dmem := fun p h => by rw [hmem]; exact h
  set g'' := gOf σLs7 (ls7.envAt k g' st.data) with hg''
  have hg : ∀ j, j ≠ 79 → j ≠ 80 → j ≠ 84 → g'' j = g' j := fun j h1 h2 h3 => by
    rw [hg'', gOf, sv_of_not_mem _ (by simp; omega)]; rfl
  have g79 : (g'' 79).toNat = 3 * (g' 62).toNat := by
    show (BinOp.apply .add .W64 (g' 62) (BinOp.apply .mul .W64 (g' 62) (BitVec.ofNat 64 2))).toNat = _
    exact triple_toNat (by omega)
  have g80 : g'' 80 = off (g' 73) 538 := by
    show BinOp.apply .add .W64 (g' 73) (BitVec.ofNat 64 538) = _
    rw [add_eq]
  have g84 : g'' 84 = g' 30 := rfl
  have hidx6 : (g' 62).toNat ≤ 6 := by omega
  have gF : ∀ j, (22 ≤ j ∧ j ≤ 30) ∨ j = 49 ∨ (62 ≤ j ∧ j ≤ 65) → g'' j = g' j := fun j hj =>
    hg j (by omega) (by omega) (by omega)
  refine next_as hA hm hpc (B := ls8) (σ := σLs7) (p := 6) (lim := []) (by decide +kernel) (by decide +kernel)
    (fresh_ls8 (gB := g'') hpre hS hk0 hW (hk.trans hk1) hav hbv hab hha
      ((hg 17 (by omega) (by omega) (by omega)).trans h17) ((hg 5 (by omega) (by omega) (by omega)).trans h5)
      ⟨(hg 18 (by omega) (by omega) (by omega)).trans h18, (hg 19 (by omega) (by omega) (by omega)).trans h19,
        (hg 20 (by omega) (by omega) (by omega)).trans h20, (hg 21 (by omega) (by omega) (by omega)).trans h21⟩
      hidx6 ((hg 74 (by omega) (by omega) (by omega)).trans g74) (by rw [g80, g73]) (g84.trans h30))
    (al_ls8 (gB := g'') (i := (g' 62).toNat) g79
      (by rw [hg 74 (by omega) (by omega) (by omega), hg 73 (by omega) (by omega) (by omega), g73]; exact g74)
      (by rw [g80, hg 73 (by omega) (by omega) (by omega)]) (by rw [g84, hg 30 (by omega) (by omega) (by omega)]))
    (fun q hq => alignB_bd (g' := g'') hpre hS (c := ls8) (by decide +kernel)
      ((hg 17 (by omega) (by omega) (by omega)).trans h17) q (by rwa [show ls8.bounds = alignB from rfl] at hq)) ?_
  have e3 : ∀ j, j ≠ 79 → j ≠ 80 → j ≠ 84 → g'' j = g' j := hg
  change PLs8 rt S σ0 m0 f g tf tg g'' st'.data
  refine ⟨⟨t, h, kk, kb, m, c, T, cx, a, ks, d0, ha, hks, hpar, oa, oks, opar, full_congr hFull gF, hk0, hk.trans hk1,
    (df_leaf hm).trans hdf, fun p hp => by rw [hmem]; exact hs0 p hp, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [e3 49 (by omega) (by omega) (by omega), e3 65 (by omega) (by omega) (by omega),
      e3 63 (by omega) (by omega) (by omega)]; exact hSd
  · rw [hmem, e3 62 (by omega) (by omega) (by omega)]; exact hH
  · rw [e3 62 (by omega) (by omega) (by omega)]; exact hidx
  · rw [e3 73 (by omega) (by omega) (by omega)]; exact g73
  · rw [e3 78 (by omega) (by omega) (by omega)]; exact g78
  · rw [e3 74 (by omega) (by omega) (by omega), e3 62 (by omega) (by omega) (by omega)]; exact g74
  · rw [e3 63 (by omega) (by omega) (by omega), e3 68 (by omega) (by omega) (by omega),
      e3 69 (by omega) (by omega) (by omega), e3 70 (by omega) (by omega) (by omega),
      e3 81 (by omega) (by omega) (by omega), e3 82 (by omega) (by omega) (by omega),
      e3 83 (by omega) (by omega) (by omega)]; exact hmidx
  · rw [g79, e3 62 (by omega) (by omega) (by omega)]
  · rw [g80, e3 73 (by omega) (by omega) (by omega)]
  · rw [g84, e3 30 (by omega) (by omega) (by omega)]

end

end

end ProverAsm.Bus.X64.LayoutTables.AddScaled
