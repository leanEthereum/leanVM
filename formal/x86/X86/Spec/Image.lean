module

public import X86.Labels

/-!
# The loaded image and where the data sits

The program's data, as `lake exe ingest` writes it (`X86.Code.image`): a tree from each data item's label to its
directives, its address in the binary and the log of its alignment (`DataTree`, keyed as `X86.Labels`'s tree).

- `DirsAt d a ds`: data memory `d` holds the directives `ds` from `a`: a byte array's bytes, a word's value (Kraken's
  `ConstExpr.interp` over the word's own bytes) little-endian, a label nothing. `Loaded t d`: every item of `t` at its
  label. `Loaded.bytesAt` reads an item of byte arrays alone as its bytes; `Loaded.of_sameOutside` keeps the image
  across a write outside it.
- Sizes without a layout (`usize`, `usizes`: an instruction counts 1): a list free of instructions (`instrFree`) spans
  its size in every layout (`Host.addrOf_span`), and any list spans it in the layout of unit instructions
  (`sizeBefore_span`). `AtBinary t`: every item at its address in the binary.
-/

namespace X86

@[expose] public section

/-- A search tree from label keys (`labelKey`) to data items: the label, its directives, its address in the binary
and the log of its alignment. -/
inductive DataTree where
  | leaf
  | node (left : DataTree) (key : Nat) (label : Label) (dirs : List Directive) (addr align : Nat) (right : DataTree)

/-- The directives and address of the item labeled `x`, whose key is `kx`. -/
def DataTree.findKey : DataTree → Nat → Label → Option (List Directive × Nat)
  | .leaf, _, _ => none
  | .node l k lab ds a _ r, kx, x =>
    if kx = k then (if lab = x then some (ds, a) else none) else if kx < k then l.findKey kx x else r.findKey kx x

/-- The directives and address of the item labeled `x`. -/
def DataTree.find (t : DataTree) (x : Label) : Option (List Directive × Nat) := t.findKey (labelKey x) x

/-- `P` holds of every item. -/
def DataTree.All (P : Label → List Directive → Nat → Prop) : DataTree → Prop
  | .leaf => True
  | .node l _ lab ds a _ r => l.All P ∧ P lab ds a ∧ r.All P

theorem DataTree.All.findKey {P : Label → List Directive → Nat → Prop} :
    ∀ {t : DataTree} {kx : Nat} {x : Label} {ds : List Directive} {a : Nat}, t.All P →
      t.findKey kx x = some (ds, a) → P x ds a
  | .leaf, _, _, _, _, _, hf => by simp [DataTree.findKey] at hf
  | .node l k lab ds' a' _ r, kx, x, ds, a, ⟨hl, hp, hr⟩, hf => by
    unfold DataTree.findKey at hf
    split at hf
    · split at hf
      · next he =>
        simp only [Option.some.injEq, Prod.mk.injEq] at hf
        obtain ⟨rfl, rfl⟩ := hf
        exact he ▸ hp
      · simp at hf
    · split at hf
      · exact hl.findKey hf
      · exact hr.findKey hf

theorem DataTree.All.find {P : Label → List Directive → Nat → Prop} {t : DataTree} {x : Label}
    {ds : List Directive} {a : Nat} (h : t.All P) (hf : t.find x = some (ds, a)) : P x ds a :=
  h.findKey hf

theorem DataTree.All.imp {P Q : Label → List Directive → Nat → Prop} (hPQ : ∀ l ds a, P l ds a → Q l ds a) :
    ∀ {t : DataTree}, t.All P → t.All Q
  | .leaf, _ => trivial
  | .node _ _ _ _ _ _ _, ⟨hl, hp, hr⟩ => ⟨hl.imp hPQ, hPQ _ _ _ hp, hr.imp hPQ⟩

theorem DataTree.All.and {P Q : Label → List Directive → Nat → Prop} :
    ∀ {t : DataTree}, t.All P → t.All Q → t.All fun l ds a => P l ds a ∧ Q l ds a
  | .leaf, _, _ => trivial
  | .node _ _ _ _ _ _ _, ⟨hl, hp, hr⟩, ⟨hl', hq, hr'⟩ => ⟨hl.and hl', ⟨hp, hq⟩, hr.and hr'⟩

/-- Every item's address is below `2^64` and a multiple of its alignment. -/
def DataTree.aligned : DataTree → Bool
  | .leaf => true
  | .node l _ _ _ a k r => l.aligned && (a < 2 ^ 64 && a % 2 ^ k == 0) && r.aligned

theorem DataTree.all_aligned : ∀ {t : DataTree}, t.aligned = true → t.All fun _ _ a => a < 2 ^ 64
  | .leaf, _ => trivial
  | .node l _ _ _ _ _ r, h => by
    simp only [DataTree.aligned, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨all_aligned h.1.1, h.1.2.1, all_aligned h.2⟩

/-! ## Data in memory -/

/-- `n` little-endian bytes of `v`. -/
def leBytesOf (n : Nat) (v : BitVec 64) : List UInt8 := (List.range n).map fun i => UInt8.ofNat (v.toNat / 2 ^ (8 * i))

/-- Data memory `d` holds the directives from `a`. -/
def DirsAt [Labels] (d : DataMem) : Int64 → List Directive → Prop
  | _, [] => True
  | a, .label _ :: ds => DirsAt d a ds
  | a, .byteArray bs :: ds => BytesAt d a.toBitVec bs.data.toList ∧ DirsAt d (a + .ofNat bs.size) ds
  | a, .word n e :: ds =>
    BytesAt d a.toBitVec (leBytesOf n (e.interp ⟨a, a + .ofNat n⟩).toBitVec) ∧ DirsAt d (a + .ofNat n) ds
  | _, .instr _ :: _ => False

/-- Every item of `t` is at its label. -/
def Loaded [Labels] (t : DataTree) (d : DataMem) : Prop := t.All fun l ds _ => DirsAt d (Labels.label l) ds

/-- The bytes of a list of byte arrays and labels, or `none`. -/
def constBytes : List Directive → Option (List UInt8)
  | [] => some []
  | .label _ :: ds => constBytes ds
  | .byteArray bs :: ds => (constBytes ds).map (bs.data.toList ++ ·)
  | _ :: _ => none

theorem BytesAt.append {d : DataMem} {a : BitVec 64} {xs ys : List UInt8} (hx : BytesAt d a xs)
    (hy : BytesAt d (a + BitVec.ofNat 64 xs.length) ys) : BytesAt d a (xs ++ ys) := fun i hi => by
  by_cases h : i < xs.length
  · rw [List.getElem_append_left h]
    exact hx i h
  · have hj : i - xs.length < ys.length := by simp at hi; omega
    rw [List.getElem_append_right (by omega)]
    have := hy (i - xs.length) hj
    rwa [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_sub_cancel' (by omega)] at this

theorem toBitVec_add_ofNat (a : Int64) (n : Nat) : (a + .ofNat n).toBitVec = a.toBitVec + BitVec.ofNat 64 n := by
  rw [Int64.toBitVec_add, Int64.toBitVec_ofNat']

theorem DirsAt.bytesAt [Labels] {d : DataMem} :
    ∀ {ds : List Directive} {a : Int64} {bs : List UInt8}, DirsAt d a ds → constBytes ds = some bs →
      BytesAt d a.toBitVec bs
  | [], _, bs, _, hb => by
    simp only [constBytes, Option.some.injEq] at hb
    subst hb
    exact fun i hi => absurd hi (Nat.not_lt_zero _)
  | .label _ :: ds, _, _, h, hb => DirsAt.bytesAt (ds := ds) h hb
  | .byteArray arr :: ds, a, bs, ⟨h1, h2⟩, hb => by
    simp only [constBytes] at hb
    obtain ⟨rest, hr, rfl⟩ := Option.map_eq_some_iff.mp hb
    refine h1.append ?_
    have := DirsAt.bytesAt h2 hr
    rwa [toBitVec_add_ofNat, ByteArray.size, ← Array.length_toList] at this
  | .word _ _ :: _, _, _, _, hb => by simp [constBytes] at hb
  | .instr _ :: _, _, _, h, _ => h.elim

/-- **An item of byte arrays is its bytes**, at its label. -/
theorem Loaded.bytesAt [Labels] {t : DataTree} {d : DataMem} (h : Loaded t d) {l : Label} {bs : List UInt8}
    (hb : (t.find l).bind (constBytes ·.1) = some bs) : BytesAt d (Labels.label l).toBitVec bs := by
  obtain ⟨⟨ds, a⟩, hf, hc⟩ := Option.bind_eq_some_iff.mp hb
  exact DirsAt.bytesAt (DataTree.All.find h hf) hc

/-- The directives of the item labeled `l`, at its label. -/
theorem Loaded.dirsAt [Labels] {t : DataTree} {d : DataMem} (h : Loaded t d) {l : Label} {ds : List Directive}
    (hf : (t.find l).map (·.1) = some ds) : DirsAt d (Labels.label l) ds := by
  obtain ⟨⟨ds', a⟩, hf', rfl⟩ := Option.map_eq_some_iff.mp hf
  exact DataTree.All.find h hf'

/-- The bytes of the item labeled `l`, if byte arrays alone, else none. -/
def DataTree.bytesOf (t : DataTree) (l : Label) : List UInt8 := ((t.find l).bind (constBytes ·.1)).getD []

/-- **Memory at a label holds the program's data there**, for any label. -/
theorem Loaded.bytesOf [Labels] {t : DataTree} {d : DataMem} (h : Loaded t d) (l : Label) :
    BytesAt d (Labels.label l).toBitVec (t.bytesOf l) := by
  unfold DataTree.bytesOf
  cases hb : (t.find l).bind (constBytes ·.1) with
  | none => exact fun i hi => absurd hi (Nat.not_lt_zero _)
  | some bs => exact h.bytesAt hb

/-- The bytes the directives fill, in any layout: an instruction counts 1. -/
def usize : Directive → Nat
  | .instr _ => 1
  | .label _ => 0
  | .byteArray arr => arr.size
  | .word n _ => n

/-- The bytes a list fills, an instruction counted 1. -/
def usizes (ds : List Directive) : Nat := (ds.map usize).sum

/-- No instruction. -/
def instrFree (ds : List Directive) : Bool := ds.all fun | .instr _ => false | _ => true

theorem DirsAt.congr [Labels] {d d' : DataMem} {R : BitVec 64 → Prop} (hs : SameOutside d d' R) :
    ∀ {ds : List Directive} {a : Int64}, (∀ i < usizes ds, ¬ R (a.toBitVec + BitVec.ofNat 64 i)) →
      DirsAt d a ds → DirsAt d' a ds
  | [], _, _, _ => trivial
  | .label _ :: ds, a, hR, h => DirsAt.congr hs (ds := ds) (by simpa [usizes, usize] using hR) h
  | .byteArray arr :: ds, a, hR, ⟨h1, h2⟩ => by
    simp only [usizes, List.map_cons, List.sum_cons, usize] at hR
    refine ⟨fun i hi => ?_, DirsAt.congr hs (fun i hi => ?_) h2⟩
    · rw [hs _ (hR i (by simp only [Array.length_toList] at hi; exact Nat.lt_add_right _ hi))]
      exact h1 i hi
    · have := hR (arr.size + i) (by simp only [usizes] at hi; omega)
      rwa [toBitVec_add_ofNat, BitVec.add_assoc, ← BitVec.ofNat_add]
  | .word n e :: ds, a, hR, ⟨h1, h2⟩ => by
    simp only [usizes, List.map_cons, List.sum_cons, usize] at hR
    refine ⟨fun i hi => ?_, DirsAt.congr hs (fun i hi => ?_) h2⟩
    · simp only [leBytesOf, List.length_map, List.length_range] at hi
      rw [hs _ (hR i (Nat.lt_add_right _ hi))]
      exact h1 i (by simpa [leBytesOf] using hi)
    · have := hR (n + i) (by simp only [usizes] at hi; omega)
      rwa [toBitVec_add_ofNat, BitVec.add_assoc, ← BitVec.ofNat_add]
  | .instr _ :: _, _, _, h => h.elim

/-- **The image is kept by a write outside it.** -/
theorem Loaded.of_sameOutside [Labels] {t : DataTree} {d d' : DataMem} {R : BitVec 64 → Prop} (h : Loaded t d)
    (hs : SameOutside d d' R)
    (hR : t.All fun l ds _ => ∀ i < usizes ds, ¬ R ((Labels.label l).toBitVec + BitVec.ofNat 64 i)) : Loaded t d' :=
  (DataTree.All.and h hR).imp fun _ _ _ ⟨hd, hr⟩ => hd.congr hs hr

/-! ## Where the data sits -/

/-- Every item at its address in the binary. -/
def DataTree.AtBinary [Labels] (t : DataTree) : Prop := t.All fun l _ a => Labels.label l = Int64.ofNat a

/-- **An item at its address in the binary is aligned as there.** -/
theorem DataTree.AtBinary.aligned [Labels] {t : DataTree} (h : t.AtBinary) {l : Label} {k : Nat}
    (hf : (t.find l).map (fun x => decide (x.2 < 2 ^ 64 ∧ x.2 % 2 ^ k = 0)) = some true) :
    (Labels.label l).toBitVec.toNat % 2 ^ k = 0 := by
  obtain ⟨⟨ds, a⟩, hf', hc⟩ := Option.map_eq_some_iff.mp hf
  simp only [decide_eq_true_eq] at hc
  rw [DataTree.All.find h hf', Int64.toBitVec_ofNat', BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc.1]
  exact hc.2

theorem usize_eq [Layout] {d : Directive} (k : Nat) (hd : ∀ i, d ≠ .instr i) :
    Kraken.Layout.size d k = usize d := by
  cases d with
  | instr i => exact absurd rfl (hd i)
  | label _ => rfl
  | byteArray _ => rfl
  | word _ _ => rfl

/-- **A list of directives spans its size**, in a layout where each of them takes its `usize`. -/
theorem sizeBefore_span (L : Layout) {prog ds : List Directive} {o : Nat} (hin : ds.IsInfixAt prog o)
    (hL : ∀ d ∈ ds, ∀ k, L.size d k = usize d) :
    (L.apply prog).sizeBefore (o + ds.length) = (L.apply prog).sizeBefore o + usizes ds := by
  induction ds generalizing o with
  | nil => simp [usizes]
  | cons d ds ih =>
    obtain ⟨hd, htl⟩ := hin.cons
    have hsucc : (L.apply prog).sizeBefore (o + 1) = (L.apply prog).sizeBefore o + usize d := by
      have hc : (L.apply prog).program[o]? = some {directive := d, size := L.size d o} := by
        simp [Kraken.Layout.apply, List.getElem?_mapIdx, hd]
      simp only [Kraken.Executable.sizeBefore]
      rw [List.take_add_one, hc]
      simp [hL d List.mem_cons_self o]
    rw [List.length_cons, show o + (ds.length + 1) = o + 1 + ds.length by omega,
      ih htl fun d' hd' k => hL d' (List.mem_cons_of_mem _ hd') k, hsucc]
    simp only [usizes, List.map_cons, List.sum_cons]
    omega

/-- **A list free of instructions spans its size in every layout.** -/
theorem Host.addrOf_span [Host] {ds : List Directive} {o : Nat} (hin : ds.IsInfixAt Host.prog o)
    (hf : instrFree ds = true) : Host.addrOf (o + ds.length) = Host.addrOf o + .ofNat (usizes ds) := by
  have hL : ∀ d ∈ ds, ∀ k, Host.layout.size d k = usize d := fun d hd k => usize_eq k fun i hi => by
    subst hi
    have := List.all_eq_true.mp hf _ hd
    simp at this
  simp only [Host.addrOf, Host.exe, Kraken.Executable.addrOf]
  rw [sizeBefore_span Host.layout hin hL, Int64.ofNat_add, Int64.add_assoc]

theorem usizes_computed (l : Label) (a : ByteArray) : usizes [.label l, .byteArray a] = a.size := by
  simp [usizes, usize]

theorem usizes_pad (n : Nat) : usizes [.byteArray ⟨Array.replicate n 0⟩] = n := by
  simp [usizes, usize, ByteArray.size]

/-- **A data item's label is where its piece sits**, once the program's labels are checked. -/
theorem label_of_labelsAt [Host] {t : LabelTree} (ht : labelsAt t 0 Host.prog = true) {ds : List Directive}
    {o : Nat} {l : Label} (hin : ds.IsInfixAt Host.prog o) (h0 : ds[0]? = some (.label l)) :
    Labels.label l = Host.addrOf o :=
  label_eq_addrOf (findIdx?_of_labelsAt ht (by simpa using hin.getElem? h0))

/-! ## A host of unit instructions -/

/-- Instructions of a byte each, from `start`. -/
@[instance_reducible] def unitLayout (start : Int64) : Layout where
  start := start
  instrSize _ := 1
  instrSize_pos _ := Nat.one_pos

theorem unit_size (s : Int64) (d : Directive) (k : Nat) : (unitLayout s).size d k = usize d := by
  cases d <;> rfl

theorem sizeBefore_le_length (e : Kraken.Executable Instr ConstExpr) (j : Nat) :
    e.sizeBefore j ≤ e.sizeBefore e.program.length := by
  by_cases h : j ≤ e.program.length
  · exact e.sizeBefore_mono h
  · simp only [Kraken.Executable.sizeBefore, List.take_of_length_le (Nat.le_of_lt (Nat.lt_of_not_le h)),
      List.take_length, Nat.le_refl]

theorem ofNat_inj_lt {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) (h : Int64.ofNat x = Int64.ofNat y) : x = y := by
  have := congrArg (fun v : Int64 => v.toBitVec.toNat) h
  simp only [Int64.toBitVec_ofNat', BitVec.toNat_ofNat] at this
  rwa [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at this

/-- The host of unit instructions whose directive `k` is at `a`, its thread-local symbols at `tp`. -/
@[instance_reducible] def unitHost (prog : Program) (k : Nat) (a : Int64)
    (h : ((unitLayout 0).apply prog).sizeBefore prog.length < 2 ^ 64) (tp : Label → Int64 := fun _ => 0) : Host where
  prog := prog
  layout := unitLayout (a - .ofNat (((unitLayout 0).apply prog).sizeBefore k))
  gotSlot _ := 0
  tpoff := tp
  addr_determines_offset j j' he := by
    change ((unitLayout 0).apply prog).sizeBefore j = ((unitLayout 0).apply prog).sizeBefore j'
    have hlen : ((unitLayout 0).apply prog).program.length = prog.length := List.length_mapIdx
    have hj := sizeBefore_le_length ((unitLayout 0).apply prog) j
    have hj' := sizeBefore_le_length ((unitLayout 0).apply prog) j'
    rw [hlen] at hj hj'
    have he' : Int64.ofNat (((unitLayout 0).apply prog).sizeBefore j) =
        Int64.ofNat (((unitLayout 0).apply prog).sizeBefore j') :=
      (Int64.add_right_inj _).mp he
    exact ofNat_inj_lt (Nat.lt_of_le_of_lt hj h) (Nat.lt_of_le_of_lt hj' h) he'

theorem unitHost_addrOf {prog : Program} {k : Nat} {a : Int64}
    {h : ((unitLayout 0).apply prog).sizeBefore prog.length < 2 ^ 64} {tp : Label → Int64} (n : Nat) :
    @Host.addrOf (unitHost prog k a h tp) n =
      a - .ofNat (((unitLayout 0).apply prog).sizeBefore k) + .ofNat (((unitLayout 0).apply prog).sizeBefore n) :=
  rfl

theorem ofNat_sub_add {a c d : Nat} (h : c ≤ d) :
    Int64.ofNat a - Int64.ofNat c + Int64.ofNat d = Int64.ofNat (a + (d - c)) := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left, Int64.ofNat_add, Int64.ofNat_add, Int64.add_comm (Int64.ofNat c),
    ← Int64.add_assoc, Int64.add_assoc (Int64.ofNat a - Int64.ofNat c), Int64.add_comm (Int64.ofNat e),
    ← Int64.add_assoc, Int64.sub_add_cancel]

end

end X86
