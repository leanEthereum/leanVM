module

public import Bridge.Elf.X64.BinaryBridge
import all Bridge.Elf.X64.BinaryBridge

/-!
# A linear structural check, and the addresses of a placed function

`structuralOk_of_linear` proves `X64ElfLayout.structuralOk` from checks that walk each section's
program and sizes once (`linearSecsOk`), without evaluating the layout's radix tree
(`NatTree.ofList`), so the kernel decides them over a function of thousands of directives.

`X64ElfLayout.structuralOk_addrOf` gives, for the `Host` that `mkX64Host` builds, the address of
every directive of a code function: its section's address plus the bytes of the directives before
it (`codeOffset`), each directive's bytes read from the layout's sizes (`directiveBytes`).

The proofs read the body of `mkX64Host` and `BinaryBridge`'s private lemmas through
`import all Bridge.Elf.X64.BinaryBridge`, as `VmAsm.Witness.Arm`'s layout reads `mkArmHost`
(`import all Bridge.Elf.Arm.BinaryBridge`). Only this module imports it so.
-/

namespace NativeRustcX64.BinaryBridge

open Kraken NativeRustc.ElfWitness NativeRustcX64

@[expose] public section

/-- The bytes a directive takes when the layout gives it the size `n` (`Sizes.size`, for a size
read as `max 1 n`). -/
def directiveBytes {I C : Type} (d : Directive I C) (n : Nat) : Nat :=
  match d with
  | .instr _ => max 1 n
  | .label _ => 0
  | .byteArray a => a.size
  | .word n _ => n
  | .align _ _ => max 1 n
  | .nop _ => max 1 n
  | .nops b => b

/-- The non-tree part of the structural check. It walks each program and width row once. -/
def linearSecsOk {I C : Type} : List (FlatSec I C) → Bool
  | [] => true
  | [s] => linearSecOk s && decide (s.vaddr + s.byteLen < 2 ^ 64)
  | s :: t :: ss => linearSecOk s && decide (s.vaddr + s.byteLen ≤ t.vaddr) && linearSecsOk (t :: ss)
where
  /-- Length and byte sum of one section. -/
  linearSecOk (s : FlatSec I C) : Bool :=
    decide (s.prog.length = s.dirSizes.length) &&
      decide ((s.prog.zipWith directiveBytes s.dirSizes).sum = s.byteLen)

/-- The bytes of the first `j` directives of a code function with instruction sizes `szs`. -/
def codeOffset (prog : Program) (szs : List Nat) (j : Nat) : Nat :=
  ((prog.zipWith directiveBytes (instrSizeList prog szs)).take j).sum

end

private theorem progByteSize_eq {I C : Type} (l : Sizes) (p : Program I C)
    (sizes : List Nat) (k : Nat) (hlen : p.length = sizes.length)
    (hread : ∀ i (hi : i < sizes.length), l.instrSize (k + i) = max 1 sizes[i])
    (halign : ∀ i (hi : i < sizes.length), l.alignSize (k + i) = max 1 sizes[i]) :
    progByteSize l p k = (p.zipWith directiveBytes sizes).sum := by
  have loop (acc : Nat) :
      sumIdx (fun i d => l.size d i) p k acc = acc + (p.zipWith directiveBytes sizes).sum := by
    induction p generalizing sizes k acc with
    | nil => simp [sumIdx]
    | cons d p ih =>
      cases sizes with
      | nil => simp at hlen
      | cons s sizes =>
        have thisSize : l.size d k = directiveBytes d s := by
          have hh := hread 0 (Nat.zero_lt_succ _)
          have ha := halign 0 (Nat.zero_lt_succ _)
          rw [Nat.add_zero] at hh ha
          cases d <;> first | rfl | exact hh | exact ha
        have htail : ∀ i (hi : i < sizes.length), l.instrSize (k + 1 + i) = max 1 sizes[i] := by
          intro i hi
          have hh := hread (i + 1) (Nat.succ_lt_succ hi)
          rw [show k + (i + 1) = k + 1 + i by omega] at hh
          exact hh
        have htailA : ∀ i (hi : i < sizes.length), l.alignSize (k + 1 + i) = max 1 sizes[i] := by
          intro i hi
          have hh := halign (i + 1) (Nat.succ_lt_succ hi)
          rw [show k + (i + 1) = k + 1 + i by omega] at hh
          exact hh
        rw [sumIdx, ih sizes (k + 1) (by simpa using hlen) htail htailA, thisSize]
        simp [Nat.add_assoc]
  exact (loop 0).trans (Nat.zero_add _)

private theorem startSizes {I C : Type} (s : FlatSec I C) (ss : List (FlatSec I C))
    (i : Nat) (hi : i < s.dirSizes.length) :
    ∃ hj : i < (flattenDirSizes (s :: ss)).length,
      (flattenDirSizes (s :: ss))[i] = s.dirSizes[i] := by
  cases ss with
  | nil => exact ⟨hi, rfl⟩
  | cons t ss =>
    simp only [flattenDirSizes, List.append_assoc]
    exact ⟨by simp; omega, List.getElem_append_left hi⟩

private theorem tailSizes {I C : Type} (s t : FlatSec I C) (ss : List (FlatSec I C))
    (i : Nat) (hi : i < (flattenDirSizes (t :: ss)).length) :
    ∃ hj : s.dirSizes.length + 1 + i < (flattenDirSizes (s :: t :: ss)).length,
      (flattenDirSizes (s :: t :: ss))[s.dirSizes.length + 1 + i] =
        (flattenDirSizes (t :: ss))[i] := by
  simp only [flattenDirSizes]
  refine ⟨by simp only [List.length_append, List.length_cons, List.length_nil]; omega, ?_⟩
  rw [List.getElem_append_right (by simp)]
  simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add,
    Nat.add_sub_cancel_left]

public section

/-- Transfer a direct section check to `flatSecsOk` using the flattened lookup relation. -/
theorem flatSecsOk_of_linear {I C : Type} (l : Sizes) (ss : List (FlatSec I C))
    (k : Nat) (hok : linearSecsOk ss = true)
    (hread : ∀ i (hi : i < (flattenDirSizes ss).length),
      l.instrSize (k + i) = max 1 (flattenDirSizes ss)[i])
    (halign : ∀ i (hi : i < (flattenDirSizes ss).length),
      l.alignSize (k + i) = max 1 (flattenDirSizes ss)[i]) : flatSecsOk l ss k = true := by
  induction ss generalizing k with
  | nil => rfl
  | cons s ss ih =>
    have bytes (hs : linearSecsOk.linearSecOk s = true) : progByteSize l s.prog k = s.byteLen := by
      simp only [linearSecsOk.linearSecOk, Bool.and_eq_true, decide_eq_true_eq] at hs
      refine (progByteSize_eq l s.prog s.dirSizes k hs.1 ?_ ?_).trans hs.2
      · intro i hi
        obtain ⟨hj, he⟩ := startSizes s ss i hi
        rw [hread i hj, he]
      · intro i hi
        obtain ⟨hj, he⟩ := startSizes s ss i hi
        rw [halign i hj, he]
    cases ss with
    | nil =>
      simp only [linearSecsOk, Bool.and_eq_true] at hok
      simp only [flatSecsOk, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨bytes hok.1, of_decide_eq_true hok.2⟩
    | cons t ss =>
      simp only [linearSecsOk, Bool.and_eq_true] at hok
      simp only [flatSecsOk, Bool.and_eq_true, decide_eq_true_eq]
      have hlen := hok.1.1
      simp only [linearSecsOk.linearSecOk, Bool.and_eq_true, decide_eq_true_eq] at hlen
      refine ⟨⟨bytes hok.1.1, of_decide_eq_true hok.1.2⟩, ih _ hok.2 ?_ ?_⟩
      · intro i hi
        obtain ⟨hj, he⟩ := tailSizes s t ss i hi
        rw [hlen.1, show k + s.dirSizes.length + 1 + i = k + (s.dirSizes.length + 1 + i) by omega]
        rw [hread _ hj, he]
      · intro i hi
        obtain ⟨hj, he⟩ := tailSizes s t ss i hi
        rw [hlen.1, show k + s.dirSizes.length + 1 + i = k + (s.dirSizes.length + 1 + i) by omega]
        rw [halign _ hj, he]

end

private theorem splitEvenOdd_cons {α : Type} (x : α) (xs : List α) :
    splitEvenOdd (x :: xs) = (x :: (splitEvenOdd xs).2, (splitEvenOdd xs).1) := by
  simp [splitEvenOdd, List.foldr]

private theorem splitEvenOdd_getElem? {α : Type} (xs : List α) (n : Nat) :
    (splitEvenOdd xs).1[n]? = xs[2 * n]? ∧ (splitEvenOdd xs).2[n]? = xs[2 * n + 1]? := by
  induction xs generalizing n with
  | nil => simp [splitEvenOdd]
  | cons x xs ih =>
    rw [splitEvenOdd_cons]
    constructor
    · cases n with
      | zero => rfl
      | succ n =>
        rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega]
        exact (ih n).2
    · exact (ih n).1

private theorem get_ofListAux (fuel : Nat) (xs : List Nat) (n v : Nat)
    (h : xs[n]? = some v) (hf : n < 2 ^ fuel) : (NatTree.ofListAux fuel xs).get n = v := by
  induction fuel generalizing xs n with
  | zero =>
    have hn : n = 0 := by omega
    subst n
    cases xs with
    | nil => simp at h
    | cons x xs => simpa [NatTree.ofListAux, NatTree.get] using h
  | succ fuel ih =>
    cases xs with
    | nil => simp at h
    | cons a xs =>
      cases xs with
      | nil =>
        have hn : n = 0 := List.getElem?_eq_some_iff.mp h |>.1 |> fun hlen => by simpa using hlen
        subst n
        simpa [NatTree.ofListAux, NatTree.get] using h
      | cons b xs =>
        have hh : n / 2 < 2 ^ fuel := by rw [Nat.pow_succ] at hf; omega
        change (if n % 2 == 0 then (NatTree.ofListAux fuel (splitEvenOdd (a :: b :: xs)).1).get (n / 2)
          else (NatTree.ofListAux fuel (splitEvenOdd (a :: b :: xs)).2).get (n / 2)) = v
        simp only [beq_iff_eq]
        split
        · apply ih _ _ _ hh
          rw [(splitEvenOdd_getElem? (a :: b :: xs) (n / 2)).1, show 2 * (n / 2) = n by omega]
          exact h
        · apply ih _ _ _ hh
          rw [(splitEvenOdd_getElem? (a :: b :: xs) (n / 2)).2, show 2 * (n / 2) + 1 = n by omega]
          exact h

/-- The layout's size of the flattened directive `i` is its entry of `flattenDirSizes`. -/
private theorem flatLayout_instrSize (spec : X64ElfSpec) (lay : X64ElfLayout)
    (hb : (flattenDirSizes (lay.sortedSections spec)).length ≤ 1048576) (i : Nat)
    (h : i < (flattenDirSizes (lay.sortedSections spec)).length) :
    (lay.flatLayout spec).instrSize i = max 1 (flattenDirSizes (lay.sortedSections spec))[i] ∧
      (lay.flatLayout spec).alignSize i = max 1 (flattenDirSizes (lay.sortedSections spec))[i] := by
  have hg := get_ofListAux 20 _ i _ (List.getElem?_eq_getElem h) (by omega)
  exact ⟨congrArg (max 1) hg, congrArg (max 1) hg⟩

/-- The same structural certificate as the linker check, without executing radix lookups. -/
public theorem structuralOk_of_linear (spec : X64ElfSpec) (lay : X64ElfLayout)
    (hc : lay.codeAddrs.length = spec.codeFns.length)
    (hi : lay.instrSizes.length = spec.codeFns.length)
    (hr : lay.rodataAddrs.length = spec.rodataSecs.length)
    (hb : (flattenDirSizes (lay.sortedSections spec)).length ≤ 1048576)
    (hs : linearSecsOk (lay.sortedSections spec) = true)
    (hn : allDistinct ((progLabels (lay.flatProg spec)).map labelKey) = true) :
    lay.structuralOk spec = true := by
  have hf := flatSecsOk_of_linear (lay.flatLayout spec) (lay.sortedSections spec) 0 hs
    (fun i h => by rw [Nat.zero_add]; exact (flatLayout_instrSize spec lay hb i h).1)
    (fun i h => by rw [Nat.zero_add]; exact (flatLayout_instrSize spec lay hb i h).2)
  simp only [X64ElfLayout.structuralOk, hc, hi, hr, Bool.and_eq_true, decide_eq_true_eq, hb, hf, hn,
    and_self]

/-! ## A check over every directive -/

private theorem flattenProg_all {I C : Type} (p : Directive I C → Bool) (z : C)
    (hword : ∀ n, p (.word n z) = true) :
    ∀ secs : List (FlatSec I C), (∀ s ∈ secs, s.prog.all p = true) → (flattenProg z secs).all p = true
  | [], _ => rfl
  | [s], h => h s List.mem_cons_self
  | s₁ :: s₂ :: rest, h => by
    simp only [flattenProg, List.all_append, List.all_cons, List.all_nil, Bool.and_true,
      Bool.and_eq_true]
    exact ⟨⟨h s₁ List.mem_cons_self, hword _⟩,
      flattenProg_all p z hword (s₂ :: rest) fun s hs => h s (List.mem_cons_of_mem _ hs)⟩

/-- **A check over the flattened program.** A directive check `p` holds on every directive of
`lay.flatProg spec` (the program of the `Host` that `mkX64Host` builds) if it holds on every
directive of every code function of `spec`, and on every label, byte array and word: the
`.rodata` sections, the GOT slots and the gaps between sections are made of these. The kernel
evaluates only the code functions' check, without sorting or flattening the sections. -/
public theorem X64ElfLayout.flatProg_all (spec : X64ElfSpec) (lay : X64ElfLayout) (p : Directive → Bool)
    (hcode : spec.codeFns.all (fun f => f.2.all p) = true) (hlabel : ∀ l, p (.label l) = true)
    (hbytes : ∀ a, p (.byteArray a) = true) (hword : ∀ n c, p (.word n c) = true) :
    (lay.flatProg spec).all p = true := by
  refine flattenProg_all p _ (fun n => hword n _) _ fun s hs => ?_
  rw [X64ElfLayout.sortedSections, mem_sortByVaddr] at hs
  simp only [X64ElfLayout.rawSections, List.mem_append, List.mem_map] at hs
  rcases hs with ⟨⟨⟨f, a⟩, szs⟩, hm, rfl⟩ | ⟨⟨⟨l, bs⟩, a⟩, _, rfl⟩ | ⟨⟨sym, a⟩, _, rfl⟩
  · exact List.all_eq_true.mp hcode f (List.of_mem_zip (List.of_mem_zip hm).1).1
  · simp [x64RodataFlatSec, hlabel, hbytes]
  · simp [x64GotFlatSec, hlabel, hword]

private theorem mkX64Host_prog' (spec : X64ElfSpec) (lay : X64ElfLayout) (hst : lay.structuralOk spec = true) :
    (mkX64Host spec lay hst).prog = lay.flatProg spec := rfl

/-- The program of the `Host` that `mkX64Host` builds is `lay.flatProg spec`; not by `rfl` where
`mkX64Host`'s body is not exposed. -/
public theorem mkX64Host_prog (spec : X64ElfSpec) (lay : X64ElfLayout) (hst : lay.structuralOk spec = true) :
    (mkX64Host spec lay hst).prog = lay.flatProg spec :=
  mkX64Host_prog' spec lay hst

/-- `X64ElfLayout.flatProg_all` for the program of the `Host` that `mkX64Host` builds. -/
public theorem mkX64Host_prog_all (spec : X64ElfSpec) (lay : X64ElfLayout) (hst : lay.structuralOk spec = true)
    (p : Directive → Bool) (hcode : spec.codeFns.all (fun f => f.2.all p) = true)
    (hlabel : ∀ l, p (.label l) = true) (hbytes : ∀ a, p (.byteArray a) = true)
    (hword : ∀ n c, p (.word n c) = true) :
    (mkX64Host spec lay hst).prog.all p = true := by
  rw [mkX64Host_prog]
  exact X64ElfLayout.flatProg_all spec lay p hcode hlabel hbytes hword

/-! ## The addresses of a placed function -/

private theorem length_instrSizeList {I C : Type} :
    ∀ (p : Program I C) (szs : List Nat), (instrSizeList p szs).length = p.length
  | [], _ => rfl
  | d :: ds, s :: ss => by
    simp only [instrSizeList]
    split <;> simp [length_instrSizeList]
  | _ :: ds, [] => by simp [instrSizeList, length_instrSizeList]

/-- Every section of `lay.sortedSections spec` has one size per directive. -/
private theorem length_dirSizes (spec : X64ElfSpec) (lay : X64ElfLayout) :
    ∀ s ∈ lay.sortedSections spec, s.dirSizes.length = s.prog.length := by
  intro s hs
  rw [X64ElfLayout.sortedSections, mem_sortByVaddr] at hs
  simp only [X64ElfLayout.rawSections, List.mem_append, List.mem_map] at hs
  rcases hs with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
  · exact length_instrSizeList _ _
  · rfl
  · rfl

/-- Directive `j` of section `m` is at `flatOffsetOf secs m + j` of `flattenDirSizes`, as of
`flattenProg` (`flat_isInfixAt`). -/
private theorem flattenDirSizes_offset {I C : Type} :
    ∀ (secs : List (FlatSec I C)), (∀ s ∈ secs, s.dirSizes.length = s.prog.length) →
      ∀ (m : Nat) (hm : m < secs.length) (j : Nat) (hj : j < secs[m].dirSizes.length),
        (flattenDirSizes secs)[flatOffsetOf secs m + j]? = some secs[m].dirSizes[j]
  | [], _, _, hm, _, _ => by simp at hm
  | [s], _, 0, _, j, hj => by
    simp [flattenDirSizes, flatOffsetOf]
  | [s], _, _ + 1, hm, _, _ => by simp at hm
  | s₁ :: s₂ :: rest, _, 0, _, j, hj => by
    simp only [List.getElem_cons_zero] at hj ⊢
    simp only [flattenDirSizes, flatOffsetOf, Nat.zero_add, List.append_assoc]
    rw [List.getElem?_append_left hj, List.getElem?_eq_getElem hj]
  | s₁ :: s₂ :: rest, hall, m + 1, hm, j, hj => by
    have hm' : m < (s₂ :: rest).length := by simp at hm; omega
    have ih := flattenDirSizes_offset (s₂ :: rest) (fun s hs => hall s (List.mem_cons_of_mem _ hs))
      m hm' j hj
    have h1 := hall s₁ List.mem_cons_self
    simp only [flattenDirSizes, flatOffsetOf, List.getElem_cons_succ] at ih ⊢
    rw [List.getElem?_append_right (by simp; omega)]
    simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add]
    rw [show s₁.prog.length + 1 + flatOffsetOf (s₂ :: rest) m + j - (s₁.dirSizes.length + 1) =
      flatOffsetOf (s₂ :: rest) m + j by omega]
    exact ih

private theorem ofNat_add_ofNat (a b : Nat) : Int64.ofNat a + Int64.ofNat b = Int64.ofNat (a + b) := by
  apply Int64.toBitVec_inj.mp
  change BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b)
  rw [← BitVec.ofNat_add]

/-- **The addresses of a placed code function.** If `lay.structuralOk spec`, the `Host` that
`mkX64Host` builds places code function `i` at some `k` (`Placed`), and its directive `j` (or the
end, at `j` its length) at the function's address plus the bytes of the directives before it
(`codeOffset`, from the function's instruction sizes in `lay`). -/
public theorem X64ElfLayout.structuralOk_addrOf (spec : X64ElfSpec) (lay : X64ElfLayout)
    (hst : lay.structuralOk spec = true) {i : Nat} (hi : i < spec.codeFns.length) :
    letI : Host := mkX64Host spec lay hst
    ∃ k, Placed spec.codeFns[i].2 k ∧ ∀ j ≤ spec.codeFns[i].2.length,
      Host.addrOf (k + j) =
        Int64.ofNat (lay.codeAddrs.getD i 0 + codeOffset spec.codeFns[i].2 (lay.instrSizes.getD i []) j) := by
  have hst' := hst
  simp only [X64ElfLayout.structuralOk, Bool.and_eq_true, decide_eq_true_eq] at hst'
  obtain ⟨⟨⟨⟨⟨hlenC, hlenS⟩, _⟩, hb⟩, hflatOk⟩, _⟩ := hst'
  have hnodup := mkX64Host_nodup spec lay hst
  letI host : Host := mkX64Host spec lay hst
  have hmem : x64CodeFlatSec lay.codeAddrs[i] spec.codeFns[i].2 lay.instrSizes[i] ∈ lay.sortedSections spec :=
    (mem_sortByVaddr _ _).mpr (mem_rawSections_code spec lay hlenC hlenS hi)
  have hgetC : lay.codeAddrs.getD i 0 = lay.codeAddrs[i] := by
    simp [List.getD, show i < lay.codeAddrs.length by omega]
  have hgetS : lay.instrSizes.getD i [] = lay.instrSizes[i] := by
    simp [List.getD, show i < lay.instrSizes.length by omega]
  rw [hgetC, hgetS]
  generalize lay.codeAddrs[i] = a at hmem ⊢
  generalize lay.instrSizes[i] = szs at hmem ⊢
  generalize spec.codeFns[i].2 = F at hmem ⊢
  obtain ⟨m, hm, hsec_eq⟩ := List.mem_iff_getElem.mp hmem
  have hinf : F.IsInfixAt Host.prog (flatOffsetOf (lay.sortedSections spec) m) := by
    have h := flat_isInfixAt (.int64 0) (lay.sortedSections spec) m hm
    rw [hsec_eq] at h
    exact h
  refine ⟨flatOffsetOf (lay.sortedSections spec) m, ⟨hinf, fun j hj => ?_⟩, ?_⟩
  · cases hd : F[j] with
    | label l =>
      obtain ⟨hkj, hget⟩ := isInfixAt_getElem hinf hj
      exact findIdx?_label_of_nodup Host.prog hnodup hkj (hget.trans hd)
    | instr _ | byteArray _ | word _ _ | align _ _ | nop _ | nops _ => trivial
  have hbase : Host.addrOf (flatOffsetOf (lay.sortedSections spec) m) = Int64.ofNat a := by
    have h := flatSecsOk_addrOf (lay.flatLayout spec) (.int64 0) (lay.sortedSections spec) rfl hflatOk hm
    rw [← Sizes.toLayout_apply] at h
    refine h.trans ?_
    rw [hsec_eq]
    rfl
  have hds : (lay.sortedSections spec)[m].dirSizes = instrSizeList F szs := by
    rw [hsec_eq]
    rfl
  have hdsLen : (instrSizeList F szs).length = F.length := length_instrSizeList F szs
  intro j hj
  induction j with
  | zero => simpa [codeOffset] using hbase
  | succ j ih =>
    have hjF : j < F.length := by omega
    obtain ⟨hkj, hget⟩ := isInfixAt_getElem hinf hjF
    have hprog : Host.prog[flatOffsetOf (lay.sortedSections spec) m + j]? = some F[j] := by
      rw [List.getElem?_eq_getElem hkj, hget]
    have hjd : j < (lay.sortedSections spec)[m].dirSizes.length := by rw [hds, hdsLen]; exact hjF
    have hflat := flattenDirSizes_offset (lay.sortedSections spec) (length_dirSizes spec lay) m hm j hjd
    have hfl : flatOffsetOf (lay.sortedSections spec) m + j < (flattenDirSizes (lay.sortedSections spec)).length := by
      rcases Nat.lt_or_ge (flatOffsetOf (lay.sortedSections spec) m + j)
        (flattenDirSizes (lay.sortedSections spec)).length with h | h
      · exact h
      · rw [List.getElem?_eq_none h] at hflat
        cases hflat
    have hentry : (flattenDirSizes (lay.sortedSections spec))[flatOffsetOf (lay.sortedSections spec) m + j] =
        (instrSizeList F szs)[j]'(by omega) := by
      rw [List.getElem?_eq_getElem hfl, Option.some.injEq] at hflat
      rw [hflat]
      simp only [hds]
    have hsz := flatLayout_instrSize spec lay hb (flatOffsetOf (lay.sortedSections spec) m + j) hfl
    rw [hentry] at hsz
    have hsize : Host.layout.size (flatOffsetOf (lay.sortedSections spec) m + j) =
        directiveBytes F[j] ((instrSizeList F szs)[j]'(by omega)) := by
      change ((lay.flatLayout spec).toLayout (lay.flatProg spec)).size _ = _
      rw [Sizes.toLayout_size _ _ hprog]
      generalize F[j] = d
      cases d <;> first | rfl | exact hsz.1 | exact hsz.2
    have hstep : codeOffset F szs (j + 1) =
        codeOffset F szs j + directiveBytes F[j] ((instrSizeList F szs)[j]'(by omega)) := by
      unfold codeOffset
      rw [List.take_add_one, List.sum_append, List.getElem?_zipWith, List.getElem?_eq_getElem hjF,
        List.getElem?_eq_getElem (by omega)]
      simp
    rw [← Nat.add_assoc, Host.addrOf_succ hprog, ih (by omega), hsize, ofNat_add_ofNat, hstep,
      Nat.add_assoc]

end NativeRustcX64.BinaryBridge
