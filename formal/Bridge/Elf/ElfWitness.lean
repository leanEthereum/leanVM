module

public import Kraken.Layout
public import Bridge.Elf.Infix

/-!
# Generic helpers for instantiating Kraken's single `Host` on real linked ELF binaries

Builds a flat Kraken `Executable` from any non-overlapping list of code and `.rodata` sections by
sorting sections by unsigned 64-bit virtual address and inserting `.word gap zeroConst` fillers
between adjacent sections. Discharges the three structural obligations of a real-ELF `Host`:

1. `flatSecsOk_addr_determines_offset`: sorted non-overlapping sections with `lastEnd < 2^64`
   imply `addr_determines_offset` on the flattened `Executable`.
2. `flat_isInfixAt` and `flatSecsOk_addrOf`: every section sits as an infix at `flatOffsetOf`
   with exact starting address `Int64.ofNat sec.vaddr`.
3. `findIdx?_label_of_nodup`: globally distinct label names (`Nodup`) imply every `.label l`
   in every section resolves to its exact directive index (`Placed`) and exact virtual address.
-/

namespace NativeRustc.ElfWitness

open Kraken

@[expose] public section

/-- A layout's sizes, of any program: Kraken's `Layout p` without the program. `size d i` is the
size Kraken's `Layout.size` gives directive `d` at index `i` (`Sizes.toLayout_size`). -/
structure Sizes where
  start : Int64
  instrSize : Nat → Nat
  instrSize_pos : ∀ i, 0 < instrSize i
  alignSize : Nat → Nat

/-- The size of directive `d` at index `i`, as `Kraken.Layout.size` reads it. -/
def Sizes.size {Instr Const : Type} (l : Sizes) : Directive Instr Const → Nat → Nat
  | .instr _, i => l.instrSize i
  | .label _, _ => 0
  | .byteArray arr, _ => arr.size
  | .word bytes _, _ => bytes
  | .align _ _, i => l.alignSize i
  | .nop _, i => l.instrSize i
  | .nops bytes, _ => bytes

/-- Kraken's layout of `p` with these sizes. -/
@[instance_reducible]
def Sizes.toLayout {Instr Const : Type} (l : Sizes) (p : Program Instr Const) : Layout p where
  start := l.start
  instrSize := l.instrSize
  instrSize_pos := l.instrSize_pos
  alignSize := l.alignSize

/-- `p` laid out with these sizes. -/
def Sizes.apply {Instr Const : Type} (l : Sizes) (p : Program Instr Const) : Executable Instr Const :=
  {startAddr := l.start, program := p.mapIdx fun idx directive => {directive, size := l.size directive idx}}

/-- Extract the label name if a directive is `.label`. -/
def labelOf {Instr Const : Type} : Directive Instr Const → Option Label
  | .label l => some l
  | _ => none

/-- All label names across a single program. -/
def progLabels {Instr Const : Type} (prog : Program Instr Const) : List Label :=
  prog.filterMap labelOf

/-- Injective encoding of bytes as a `Nat` (base 257, digits `b + 1`) for fast kernel `Nodup`. -/
def encBytes : List UInt8 → Nat
  | [] => 0
  | b :: bs => b.toNat + 1 + 257 * encBytes bs

/-- Injective encoding of a `Label` as a `Nat`. -/
def labelKey (s : Label) : Nat := encBytes s.toByteArray.data.toList

/-- Balanced radix-2 tree of `Nat`s for O(log N) kernel instruction-size lookup. -/
inductive NatTree where
  | leaf (v : Nat)
  | node (l r : NatTree)

/-- Lookup index `n` in a `NatTree` (O(log N) steps in the Lean kernel). -/
def NatTree.get : NatTree → Nat → Nat
  | .leaf v, _ => v
  | .node l r, n => if n % 2 == 0 then l.get (n / 2) else r.get (n / 2)

/-- Split a list into even-indexed and odd-indexed elements in one linear pass. -/
def splitEvenOdd {α : Type _} (xs : List α) : List α × List α :=
  xs.foldr (fun x (e, o) => (x :: o, e)) ([], [])

/-- Build a `NatTree` of depth at most `fuel` from a list of `Nat`s (pure `List`, no `Array`). -/
def NatTree.ofListAux : Nat → List Nat → NatTree
  | 0, xs => .leaf (xs.headD 1)
  | _ + 1, [] => .leaf 1
  | _ + 1, [v] => .leaf v
  | fuel + 1, xs =>
    let (evens, odds) := splitEvenOdd xs
    .node (ofListAux fuel evens) (ofListAux fuel odds)

/-- Build a `NatTree` supporting up to `2^20` directives, the bound that `X64ElfLayout.structuralOk` checks and
`structuralOk_of_linear` uses. -/
def NatTree.ofList (xs : List Nat) : NatTree :=
  NatTree.ofListAux 20 xs

/-- Whether a directive's size is the layout's (`.instr`, `.align` and `.nop`), not its own. -/
def sizedByLayout {Instr Const : Type} : Directive Instr Const → Bool
  | .instr _ | .align _ _ | .nop _ => true
  | _ => false

/-- Aligns per-instruction byte sizes to directive indices: the sizes are those of the `.instr`,
`.align` and `.nop` directives, in order (`sizedByLayout`). Another directive gets a filler `1`, which
`Layout.size` does not read. A sized directive past the end of `szs`, or of size `0`, also gets `1`,
which misplaces every later directive: use it only where `instrSizesFit prog szs`.
`verifyX64ElfBytes` ensures it: `matchX64Program` accepts a function's sizes only when they are
its instructions' decoded sizes and its alignments' padding. The `max 1` keeps
`Layout.instrSize_pos`. -/
def instrSizeList {Instr Const : Type} : Program Instr Const → List Nat → List Nat
  | [], _ => []
  | d :: ds, s :: ss => if sizedByLayout d then max 1 s :: instrSizeList ds ss
    else 1 :: instrSizeList ds (s :: ss)
  | _ :: ds, [] => 1 :: instrSizeList ds []

/-- Whether `szs` gives one positive size to each directive of `prog` that the layout sizes, in
order. -/
def instrSizesFit {Instr Const : Type} (prog : Program Instr Const) (szs : List Nat) : Bool :=
  (prog.filter sizedByLayout).length == szs.length && szs.all (0 < ·)

/-- Linear-time indexed sum over a list (avoids `List.mapIdx` / `Array.push` in the kernel). -/
def sumIdx {α : Type _} (g : Nat → α → Nat) : List α → Nat → Nat → Nat
  | [], _, acc => acc
  | a :: as, i, acc => sumIdx g as (i + 1) (acc + g i a)

/-- Pure `Bool` duplicate check on `List Nat` for fast kernel/runtime `Nodup` certification. -/
def allDistinct : List Nat → Bool
  | [] => true
  | x :: xs => !(xs.elem x) && allDistinct xs

/-- A section (code function or `.rodata` table) to place into a single flat Kraken `Executable`. -/
structure FlatSec (Instr Const : Type) where
  vaddr    : Nat
  prog     : Program Instr Const
  dirSizes : List Nat
  byteLen  : Nat

/-- Insert a `FlatSec` into an address-sorted list. -/
def insertByVaddr {Instr Const : Type} (s : FlatSec Instr Const) :
    List (FlatSec Instr Const) → List (FlatSec Instr Const)
  | [] => [s]
  | x :: xs => if s.vaddr ≤ x.vaddr then s :: x :: xs else x :: insertByVaddr s xs

/-- Sort sections by ascending unsigned virtual address. -/
def sortByVaddr {Instr Const : Type} : List (FlatSec Instr Const) → List (FlatSec Instr Const)
  | [] => []
  | s :: ss => insertByVaddr s (sortByVaddr ss)

/-- Flatten address-sorted sections into one `Program`, filling every inter-section gap with
`.word gap zeroConst`. Executing a non-zero `.word` produces `.unimplemented` in Kraken. -/
def flattenProg {Instr Const : Type} (zeroConst : Const) :
    List (FlatSec Instr Const) → Program Instr Const
  | [] => []
  | [s] => s.prog
  | s₁ :: s₂ :: rest =>
    s₁.prog ++ [.word (s₂.vaddr - (s₁.vaddr + s₁.byteLen)) zeroConst] ++
      flattenProg zeroConst (s₂ :: rest)

/-- Flatten per-directive `instrSize` lists to match `flattenProg` (inserting dummy `1` for each
`.word` filler). -/
def flattenDirSizes {Instr Const : Type} : List (FlatSec Instr Const) → List Nat
  | [] => []
  | [s] => s.dirSizes
  | s₁ :: s₂ :: rest =>
    s₁.dirSizes ++ [1] ++ flattenDirSizes (s₂ :: rest)

/-- Starting virtual address of a flattened section list. -/
def flatStartAddr {Instr Const : Type} : List (FlatSec Instr Const) → Int64
  | [] => 0
  | s :: _ => Int64.ofNat s.vaddr

/-- Directive offset of section `idx` inside `flattenProg zeroConst secs`. -/
def flatOffsetOf {Instr Const : Type} : List (FlatSec Instr Const) → Nat → Nat
  | [], _ => 0
  | _ :: _, 0 => 0
  | s :: rest, i + 1 => s.prog.length + 1 + flatOffsetOf rest i

/-- Laid-out byte size of `prog` starting at global directive index `k`. -/
def progByteSize {Instr Const : Type} (l : Sizes) (prog : Program Instr Const)
    (k : Nat) : Nat :=
  sumIdx (fun i d => l.size d i) prog k 0

/-- Check that a sorted list of sections matches `l`'s byte lengths, is pairwise non-overlapping,
and fits strictly below `2^64`. -/
def flatSecsOk {Instr Const : Type} (l : Sizes) :
    List (FlatSec Instr Const) → Nat → Bool
  | [], _ => true
  | [s], k =>
    decide (progByteSize l s.prog k = s.byteLen) &&
    decide (s.vaddr + s.byteLen < 2 ^ 64)
  | s₁ :: s₂ :: rest, k =>
    decide (progByteSize l s₁.prog k = s₁.byteLen) &&
    decide (s₁.vaddr + s₁.byteLen ≤ s₂.vaddr) &&
    flatSecsOk l (s₂ :: rest) (k + s₁.prog.length + 1)

end

public section

theorem Sizes.toLayout_size {Instr Const : Type} (l : Sizes) (p : Program Instr Const) {i : Nat}
    {d : Directive Instr Const} (h : p[i]? = some d) : (l.toLayout p).size i = l.size d i := by
  simp only [Layout.size, h]
  cases d <;> rfl

/-- Kraken's layout of `p` with these sizes lays it out as `Sizes.apply` does. -/
theorem Sizes.toLayout_apply {Instr Const : Type} (l : Sizes) (p : Program Instr Const) :
    (l.toLayout p).apply p = l.apply p := by
  simp only [Layout.apply, Sizes.apply]
  congr 1
  apply List.ext_getElem?
  intro i
  simp only [List.getElem?_mapIdx]
  cases h : p[i]? with
  | none => simp
  | some d => simp [Sizes.toLayout_size l p h]

theorem allDistinct_sound : ∀ {l : List Nat}, allDistinct l = true → l.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    simp only [allDistinct, Bool.and_eq_true, Bool.not_eq_true'] at h
    exact List.nodup_cons.mpr ⟨by simpa using h.1, allDistinct_sound h.2⟩

theorem encBytes_inj : ∀ {l l' : List UInt8}, encBytes l = encBytes l' → l = l'
  | [], [], _ => rfl
  | [], _ :: _, h => by simp only [encBytes] at h; omega
  | _ :: _, [], h => by simp only [encBytes] at h; omega
  | b :: bs, b' :: bs', h => by
    simp only [encBytes] at h
    have hb := b.toNat_lt
    have hb' := b'.toNat_lt
    have h1 : b.toNat = b'.toNat := by omega
    have h2 : encBytes bs = encBytes bs' := by omega
    rw [UInt8.toNat_inj.mp h1, encBytes_inj h2]

theorem labelKey_inj {s t : Label} (h : labelKey s = labelKey t) : s = t := by
  have hd : s.toByteArray.data = t.toByteArray.data := Array.toList_inj.mp (encBytes_inj h)
  apply String.toByteArray_inj.mp
  calc s.toByteArray = ⟨s.toByteArray.data⟩ := rfl
    _ = ⟨t.toByteArray.data⟩ := by rw [hd]
    _ = t.toByteArray := rfl

theorem nodup_of_labelKeys {L : List Label} (h : (L.map labelKey).Nodup) : L.Nodup :=
  List.Pairwise.of_map labelKey (fun _ _ hk he => hk (congrArg labelKey he)) h

theorem mem_insertByVaddr {Instr Const : Type} (s : FlatSec Instr Const)
    (xs : List (FlatSec Instr Const)) (y : FlatSec Instr Const) :
    y ∈ insertByVaddr s xs ↔ y = s ∨ y ∈ xs := by
  induction xs with
  | nil => simp [insertByVaddr]
  | cons x rest ih =>
    unfold insertByVaddr
    split
    · simp [List.mem_cons]
    · simp only [List.mem_cons, ih]
      grind

theorem mem_sortByVaddr {Instr Const : Type} (xs : List (FlatSec Instr Const))
    (y : FlatSec Instr Const) :
    y ∈ sortByVaddr xs ↔ y ∈ xs := by
  induction xs with
  | nil => simp [sortByVaddr]
  | cons x rest ih =>
    simp only [sortByVaddr, mem_insertByVaddr, List.mem_cons, ih]

theorem sumIdx_eq {α : Type _} (g : Nat → α → Nat) (l : List α) (i acc : Nat) :
    sumIdx g l i acc = acc + (l.mapIdx (fun j a => g (i + j) a)).sum := by
  induction l generalizing i acc with
  | nil => simp [sumIdx]
  | cons a as ih =>
    simp only [sumIdx, List.mapIdx_cons, List.sum_cons, Nat.add_zero]
    rw [ih (i + 1) (acc + g i a)]
    have hfn : (fun j x => g (i + 1 + j) x) = (fun j x => g (i + (j + 1)) x) := by
      funext j x; congr 1; omega
    rw [hfn]
    omega

theorem int64_add_ofNat_toNat_eq {a : Int64} {n : Nat}
    (hlt : a.toBitVec.toNat + n < 2 ^ 64) :
    (a + Int64.ofNat n).toBitVec.toNat = a.toBitVec.toNat + n := by
  have h1 : (a + Int64.ofNat n).toBitVec = a.toBitVec + BitVec.ofNat 64 n := rfl
  rw [h1, BitVec.toNat_add, BitVec.toNat_ofNat]
  have hn : n < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt hlt]

theorem sizeBefore_le_total {Instr Const : Type} (e : Executable Instr Const) (j : Nat) :
    e.sizeBefore j ≤ e.sizeBefore e.program.length := by
  by_cases h : j ≤ e.program.length
  · exact e.sizeBefore_mono h
  · have hge : e.program.length ≤ j := Nat.le_of_not_le h
    unfold Executable.sizeBefore
    simp only [List.take_of_length_le hge, List.take_length]
    exact Nat.le_refl _

/-- If `start + totalSize < 2^64`, then addresses inside `e` uniquely determine offsets. -/
theorem executable_addr_determines_offset_of_noWrap {Instr Const : Type}
    (e : Executable Instr Const)
    (hno : e.startAddr.toBitVec.toNat + e.sizeBefore e.program.length < 2 ^ 64) (j k : Nat)
    (haddr : e.addrOf j = e.addrOf k) : e.sizeBefore j = e.sizeBefore k := by
  have hj := sizeBefore_le_total e j
  have hk := sizeBefore_le_total e k
  have h1 := congrArg (fun x : Int64 => x.toBitVec.toNat) haddr
  change (e.startAddr + Int64.ofNat (e.sizeBefore j)).toBitVec.toNat =
    (e.startAddr + Int64.ofNat (e.sizeBefore k)).toBitVec.toNat at h1
  rw [int64_add_ofNat_toNat_eq (by omega), int64_add_ofNat_toNat_eq (by omega)] at h1
  omega

/-- Every section `secs[m]` sits as an infix of `flattenProg zeroConst secs` at `flatOffsetOf secs m`. -/
theorem flat_isInfixAt {Instr Const : Type} (zeroConst : Const) :
    ∀ (secs : List (FlatSec Instr Const)) (m : Nat) (hm : m < secs.length),
      secs[m].prog.IsInfixAt (flattenProg zeroConst secs) (flatOffsetOf secs m)
  | [], _, hm => by simp at hm
  | [s], 0, _ => by
    simp only [flattenProg, flatOffsetOf, List.getElem_cons_zero]
    exact ⟨[], by simp⟩
  | [s], _ + 1, hm => by simp at hm
  | s₁ :: s₂ :: rest, 0, _ => by
    simp only [flattenProg, flatOffsetOf, List.getElem_cons_zero, List.IsInfixAt, List.drop_zero,
      List.append_assoc]
    exact ⟨[.word (s₂.vaddr - (s₁.vaddr + s₁.byteLen)) zeroConst] ++ flattenProg zeroConst (s₂ :: rest),
      rfl⟩
  | s₁ :: s₂ :: rest, m + 1, hm => by
    simp only [flattenProg, flatOffsetOf, List.getElem_cons_succ, List.IsInfixAt]
    have hm' : m < (s₂ :: rest).length := by simp at hm; omega
    have ih := flat_isInfixAt zeroConst (s₂ :: rest) m hm'
    have hdrop : (s₁.prog ++ [Directive.word (s₂.vaddr - (s₁.vaddr + s₁.byteLen)) zeroConst] ++
        flattenProg zeroConst (s₂ :: rest)).drop (s₁.prog.length + 1 + flatOffsetOf (s₂ :: rest) m) =
        (flattenProg zeroConst (s₂ :: rest)).drop (flatOffsetOf (s₂ :: rest) m) := by
      have hlen : (s₁.prog ++ [Directive.word (s₂.vaddr - (s₁.vaddr + s₁.byteLen)) zeroConst]).length =
          s₁.prog.length + 1 := by simp
      rw [List.drop_append, List.drop_of_length_le (by rw [hlen]; omega), List.nil_append, hlen,
        Nat.add_sub_cancel_left]
    rw [hdrop]
    exact ih

private def spanSize {Instr Const : Type} (l : Sizes) (p : Program Instr Const)
    (k : Nat) : Nat :=
  (p.mapIdx (fun j d => l.size d (k + j))).sum

private theorem progByteSize_eq_spanSize {Instr Const : Type} (l : Sizes)
    (p : Program Instr Const) (k : Nat) :
    progByteSize l p k = spanSize l p k := by
  unfold progByteSize spanSize
  rw [sumIdx_eq, Nat.zero_add]

private theorem spanSize_append {Instr Const : Type} (l : Sizes)
    (p₁ p₂ : Program Instr Const) (k : Nat) :
    spanSize l (p₁ ++ p₂) k = spanSize l p₁ k + spanSize l p₂ (k + p₁.length) := by
  unfold spanSize
  induction p₁ generalizing k with
  | nil => simp
  | cons d ds ih =>
    simp only [List.cons_append, List.mapIdx_cons, List.sum_cons, Nat.add_zero, List.length_cons]
    have h1 : (fun j (x : Directive Instr Const) => l.size x (k + (j + 1))) =
        (fun j (x : Directive Instr Const) => l.size x (k + 1 + j)) := by
      funext j x; congr 1; omega
    rw [h1, ih (k + 1)]
    have h2 : k + 1 + ds.length = k + (ds.length + 1) := by omega
    rw [h2, Nat.add_assoc]

private theorem spanSize_word {Instr Const : Type} (l : Sizes)
    (gap : Nat) (z : Const) (k : Nat) :
    spanSize l ([.word gap z] : Program Instr Const) k = gap := by
  simp [spanSize, Sizes.size]

private theorem sizeBefore_apply_eq_spanSize {Instr Const : Type} (l : Sizes)
    (p : Program Instr Const) (n : Nat) :
    (l.apply p).sizeBefore n = spanSize l (p.take n) 0 := by
  unfold Executable.sizeBefore Sizes.apply spanSize
  simp only [Nat.zero_add]
  congr 1
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp

private theorem flatSecsOk_spanSize_total {Instr Const : Type} (l : Sizes)
    (zeroConst : Const) :
    ∀ (secs : List (FlatSec Instr Const)) (k : Nat),
      (hne : secs ≠ []) →
      flatSecsOk l secs k = true →
      (secs[0]'(List.length_pos_iff.mpr hne)).vaddr + spanSize l (flattenProg zeroConst secs) k < 2 ^ 64 ∧
        (secs[0]'(List.length_pos_iff.mpr hne)).vaddr + spanSize l (flattenProg zeroConst secs) k =
          (secs.getLast hne).vaddr + (secs.getLast hne).byteLen
  | [], _, hne, _ => (hne rfl).elim
  | [s], k, _, hok => by
    simp only [flatSecsOk, Bool.and_eq_true, decide_eq_true_eq, progByteSize_eq_spanSize] at hok
    simp only [flattenProg, List.getElem_cons_zero, List.getLast_singleton]
    omega
  | s₁ :: s₂ :: rest, k, _, hok => by
    simp only [flatSecsOk, Bool.and_eq_true, decide_eq_true_eq, progByteSize_eq_spanSize] at hok
    obtain ⟨⟨hsz1, hle⟩, hrest⟩ := hok
    have ih := flatSecsOk_spanSize_total l zeroConst (s₂ :: rest) (k + s₁.prog.length + 1)
      (List.cons_ne_nil _ _) hrest
    simp only [flattenProg, List.getElem_cons_zero] at ih ⊢
    rw [spanSize_append, spanSize_append, spanSize_word, hsz1]
    have hidx : k + (s₁.prog ++ [Directive.word (s₂.vaddr - (s₁.vaddr + s₁.byteLen)) zeroConst]).length =
        k + s₁.prog.length + 1 := by simp [Nat.add_assoc]
    rw [hidx]
    have hlast : (s₁ :: s₂ :: rest).getLast (List.cons_ne_nil _ _) =
        (s₂ :: rest).getLast (List.cons_ne_nil _ _) := rfl
    rw [hlast]
    omega

/-- `flatSecsOk` implies `startAddr + totalSize < 2^64` on the flattened `Executable`. -/
theorem flatSecsOk_noWrap {Instr Const : Type} (l : Sizes) (zeroConst : Const)
    (secs : List (FlatSec Instr Const)) (hne : secs ≠ [])
    (hstart : l.start = flatStartAddr secs) (hok : flatSecsOk l secs 0 = true) :
    let e := l.apply (flattenProg zeroConst secs)
    e.startAddr.toBitVec.toNat + e.sizeBefore e.program.length < 2 ^ 64 := by
  dsimp only
  have hlen : (l.apply (flattenProg zeroConst secs)).program.length =
      (flattenProg zeroConst secs).length := by simp [Sizes.apply]
  rw [hlen, sizeBefore_apply_eq_spanSize, List.take_length]
  have htot := (flatSecsOk_spanSize_total l zeroConst secs 0 hne hok).1
  cases secs with
  | nil => exact (hne rfl).elim
  | cons s₀ rest =>
    simp only [flatStartAddr] at hstart
    have hstartEq : (l.apply (flattenProg zeroConst (s₀ :: rest))).startAddr = Int64.ofNat s₀.vaddr :=
      hstart
    rw [hstartEq]
    have hvlt : s₀.vaddr < 2 ^ 64 := by simp at htot; omega
    have hnat : (Int64.ofNat s₀.vaddr).toBitVec.toNat = s₀.vaddr := by
      change (BitVec.ofNat 64 s₀.vaddr).toNat = s₀.vaddr
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hvlt]
    rw [hnat]
    simpa using htot

/-- `flatSecsOk` discharges `Host.addr_determines_offset` for the flattened `Executable`. -/
theorem flatSecsOk_addr_determines_offset {Instr Const : Type} (l : Sizes)
    (zeroConst : Const) (secs : List (FlatSec Instr Const)) (hne : secs ≠ [])
    (hstart : l.start = flatStartAddr secs) (hok : flatSecsOk l secs 0 = true) (j k : Nat) :
    let e := l.apply (flattenProg zeroConst secs)
    e.addrOf j = e.addrOf k → e.sizeBefore j = e.sizeBefore k :=
  executable_addr_determines_offset_of_noWrap _ (flatSecsOk_noWrap l zeroConst secs hne hstart hok) j k

private theorem flatSecsOk_spanSize_prefix {Instr Const : Type} (l : Sizes)
    (zeroConst : Const) :
    ∀ (secs : List (FlatSec Instr Const)) (k m : Nat) (hm : m < secs.length),
      flatSecsOk l secs k = true →
      secs[0].vaddr + spanSize l ((flattenProg zeroConst secs).take (flatOffsetOf secs m)) k =
        secs[m].vaddr
  | [], _, _, hm, _ => by simp at hm
  | [s], k, 0, _, _ => by
    simp [flattenProg, flatOffsetOf, spanSize]
  | [s], _, _ + 1, hm, _ => by simp at hm
  | s₁ :: s₂ :: rest, k, 0, _, _ => by
    simp [flattenProg, flatOffsetOf, spanSize]
  | s₁ :: s₂ :: rest, k, m + 1, hm, hok => by
    simp only [flatSecsOk, Bool.and_eq_true, decide_eq_true_eq, progByteSize_eq_spanSize] at hok
    obtain ⟨⟨hsz1, hle⟩, hrest⟩ := hok
    have hm' : m < (s₂ :: rest).length := by simp at hm; omega
    have ih := flatSecsOk_spanSize_prefix l zeroConst (s₂ :: rest) (k + s₁.prog.length + 1) m hm' hrest
    simp only [flattenProg, flatOffsetOf, List.getElem_cons_zero, List.getElem_cons_succ] at ih ⊢
    have hpreLen : (s₁.prog ++ [Directive.word (s₂.vaddr - (s₁.vaddr + s₁.byteLen)) zeroConst]).length =
        s₁.prog.length + 1 := by simp
    have htake : (s₁.prog ++ [Directive.word (s₂.vaddr - (s₁.vaddr + s₁.byteLen)) zeroConst] ++
        flattenProg zeroConst (s₂ :: rest)).take
        (s₁.prog.length + 1 + flatOffsetOf (s₂ :: rest) m) =
        s₁.prog ++ [Directive.word (s₂.vaddr - (s₁.vaddr + s₁.byteLen)) zeroConst] ++
        (flattenProg zeroConst (s₂ :: rest)).take (flatOffsetOf (s₂ :: rest) m) := by
      rw [List.take_append, hpreLen, List.take_of_length_le (by rw [hpreLen]; omega),
        Nat.add_sub_cancel_left]
    rw [htake, spanSize_append, spanSize_append, spanSize_word, hsz1]
    have hidx : k + (s₁.prog ++ [Directive.word (s₂.vaddr - (s₁.vaddr + s₁.byteLen)) zeroConst]).length =
        k + s₁.prog.length + 1 := by simp [Nat.add_assoc]
    rw [hidx]
    omega

/-- Every section `secs[m]` starts at its exact virtual address `Int64.ofNat secs[m].vaddr`
in the flattened `Executable`. -/
theorem flatSecsOk_addrOf {Instr Const : Type} (l : Sizes) (zeroConst : Const)
    (secs : List (FlatSec Instr Const)) (hstart : l.start = flatStartAddr secs)
    (hok : flatSecsOk l secs 0 = true) {m : Nat} (hm : m < secs.length) :
    (l.apply (flattenProg zeroConst secs)).addrOf (flatOffsetOf secs m) =
      Int64.ofNat secs[m].vaddr := by
  have hpref := flatSecsOk_spanSize_prefix l zeroConst secs 0 m hm hok
  cases secs with
  | nil => simp at hm
  | cons s₀ rest =>
    simp only [flatStartAddr] at hstart
    unfold Executable.addrOf
    have hstartEq : (l.apply (flattenProg zeroConst (s₀ :: rest))).startAddr = Int64.ofNat s₀.vaddr :=
      hstart
    rw [hstartEq, sizeBefore_apply_eq_spanSize]
    have hadd : Int64.ofNat s₀.vaddr +
        Int64.ofNat (spanSize l ((flattenProg zeroConst (s₀ :: rest)).take (flatOffsetOf (s₀ :: rest) m)) 0) =
        Int64.ofNat (s₀.vaddr +
          spanSize l ((flattenProg zeroConst (s₀ :: rest)).take (flatOffsetOf (s₀ :: rest) m)) 0) := by
      apply Int64.toBitVec_inj.mp
      change BitVec.ofNat 64 s₀.vaddr + BitVec.ofNat 64 _ = BitVec.ofNat 64 _
      rw [← BitVec.ofNat_add]
    rw [hadd]
    exact congrArg Int64.ofNat hpref

/-- If all labels in `prog` are distinct (`Nodup`), then `.label l` at index `idx` is the first
occurrence of `.label l` in `prog` (`findIdx? = some idx`). -/
theorem findIdx?_label_of_nodup {Instr Const : Type} [DecidableEq Instr] [DecidableEq Const]
    (prog : Program Instr Const) (hnodup : (progLabels prog).Nodup)
    {idx : Nat} (hidx : idx < prog.length) {l : Label} (hl : prog[idx] = .label l) :
    prog.findIdx? (· = .label l) = some idx := by
  rw [List.findIdx?_eq_some_iff_getElem]
  refine ⟨hidx, by simp [hl], fun j hj => ?_⟩
  simp only [decide_eq_true_eq]
  intro hjl
  -- Show `progLabels prog` would contain two copies of `l`, contradicting `hnodup`.
  have hsplit : prog = prog.take idx ++ [prog[idx]] ++ prog.drop (idx + 1) := by
    rw [List.append_assoc, List.singleton_append, List.getElem_cons_drop, List.take_append_drop]
  have hnodup' : ((prog.take idx).filterMap labelOf ++ [l] ++
      (prog.drop (idx + 1)).filterMap labelOf).Nodup := by
    have h1 := congrArg (List.filterMap labelOf) hsplit
    rw [List.filterMap_append, List.filterMap_append, List.filterMap_cons, List.filterMap_nil,
      hl, labelOf] at h1
    simpa [progLabels, h1] using hnodup
  have hmem_take : prog[j] ∈ prog.take idx := by
    rw [List.mem_iff_getElem]
    exact ⟨j, by simp only [List.length_take]; omega, by simp⟩
  have hl_in_take : l ∈ (prog.take idx).filterMap labelOf :=
    List.mem_filterMap.mpr ⟨prog[j], hmem_take, by rw [hjl]; rfl⟩
  have hdisj := List.nodup_append.mp (List.nodup_append.mp hnodup').1
  exact hdisj.2.2 l hl_in_take l List.mem_cons_self rfl

end

end NativeRustc.ElfWitness
