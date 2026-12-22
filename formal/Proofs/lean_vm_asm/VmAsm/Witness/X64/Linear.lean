module

public import Bridge.Elf.X64.BinaryBridge

/-! A linear certificate for section sizes, with the layout's radix tree read by a lookup lemma. -/

namespace VmAsm.Witness.X64

open Kraken NativeRustc.ElfWitness

private def directiveBytes {I C : Type} (d : Directive I C) (n : Nat) : Nat :=
  match d with
  | .instr _ => max 1 n
  | .label _ => 0
  | .byteArray a => a.size
  | .word n _ => n
  | .align _ _ => max 1 n
  | .nop _ => max 1 n
  | .nops b => b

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

/-- The non-tree part of the structural check. It walks each program and width row once. -/
public def linearSecsOk {I C : Type} : List (FlatSec I C) → Bool
  | [] => true
  | [s] => linearSecOk s && decide (s.vaddr + s.byteLen < 2 ^ 64)
  | s :: t :: ss => linearSecOk s && decide (s.vaddr + s.byteLen ≤ t.vaddr) && linearSecsOk (t :: ss)
where
  /-- Length and byte sum of one section. -/
  linearSecOk (s : FlatSec I C) : Bool :=
    decide (s.prog.length = s.dirSizes.length) &&
      decide ((s.prog.zipWith directiveBytes s.dirSizes).sum = s.byteLen)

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

/-- Transfer a direct section check to `flatSecsOk` using the flattened lookup relation. -/
public theorem flatSecsOk_of_linear {I C : Type} (l : Sizes) (ss : List (FlatSec I C))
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

open NativeRustcX64.BinaryBridge in
/-- The same structural certificate as the linker check, without executing radix lookups. -/
public theorem structuralOk_of_linear (spec : X64ElfSpec) (lay : X64ElfLayout)
    (hc : lay.codeAddrs.length = spec.codeFns.length)
    (hi : lay.instrSizes.length = spec.codeFns.length)
    (hr : lay.rodataAddrs.length = spec.rodataSecs.length)
    (hb : (flattenDirSizes (lay.sortedSections spec)).length ≤ 65536)
    (hs : linearSecsOk (lay.sortedSections spec) = true)
    (hn : allDistinct ((progLabels (lay.flatProg spec)).map labelKey) = true) :
    lay.structuralOk spec = true := by
  have hread (i : Nat) (h : i < (flattenDirSizes (lay.sortedSections spec)).length) :
      max 1 ((NatTree.ofListAux 16 (flattenDirSizes (lay.sortedSections spec))).get i) =
        max 1 (flattenDirSizes (lay.sortedSections spec))[i] := by
    rw [get_ofListAux 16 _ i _ (List.getElem?_eq_getElem h) (by omega)]
  have hf := flatSecsOk_of_linear (lay.flatLayout spec) (lay.sortedSections spec) 0 hs
    (fun i h => by rw [Nat.zero_add]; exact hread i h)
    (fun i h => by rw [Nat.zero_add]; exact hread i h)
  simp only [X64ElfLayout.structuralOk, hc, hi, hr, Bool.and_eq_true, decide_eq_true_eq, hb, hf, hn,
    and_self]

end VmAsm.Witness.X64
