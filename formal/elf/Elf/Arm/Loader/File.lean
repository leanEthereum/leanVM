module

public import Elf.Arm.Loader

/-!
# The file theorem: an accepted file is loaded

`loaded_of_strictCodeOk`: the memory of a loaded file that passes `strictCodeOk` is `Loaded` in the
sense of `Elf.Arm.ByteMachine`.
-/

namespace NativeRustcArm.Loader

open NativeRustc.Binary.Elf64 NativeRustc.Binary.Arm
open NativeRustcArm.BinaryBridge NativeRustcArm.ByteMachine

/-- A segment that maps `a`. -/
private def Maps (p : Phdr) (a : Nat) : Prop := p.pVaddr ≤ a ∧ a < p.pVaddr + p.pMemsz

private theorem segByte_none {f : File} {p : Phdr} {a : Nat} (h : ¬ Maps p a) :
    segByte f p a = none := by
  simp only [segByte]
  split
  · rename_i hm
    exact absurd hm h
  · rfl

/-- Two `PT_LOAD` segments of a file with disjoint segments that map the same address are the same. -/
private theorem maps_unique {f : File} (hd : f.loadSegmentsDisjoint AARCH64_PAGE_SIZE = true)
    {p q : Phdr} (hp : p ∈ f.loadSegments) (hq : q ∈ f.loadSegments) {a : Nat}
    (hpa : Maps p a) (hqa : Maps q a) : p = q := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hq
  by_cases hij : i = j
  · subst hij; rfl
  · exfalso
    simp only [File.loadSegmentsDisjoint, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hd
    have h := hd.2 i hi j hj
    simp only [beq_iff_eq, hij, ↓reduceIte, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj,
      decide_eq_true_eq] at h
    simp only [Maps] at hpa hqa
    simp only [pageAlignDown, pageAlignUp, AARCH64_PAGE_SIZE] at h
    omega

private theorem findSome_unique {α β : Type} (g : α → Option β) (p : α) :
    ∀ (l : List α), p ∈ l → (∀ q ∈ l, q ≠ p → g q = none) → l.findSome? g = g p := by
  intro l
  induction l with
  | nil => intro h; cases h
  | cons x xs ih =>
    intro hmem hne
    by_cases hx : x = p
    · subst hx
      cases hg : g x with
      | some v => simp [hg]
      | none =>
        simp only [List.findSome?_cons, hg]
        refine List.findSome?_eq_none_iff.mpr fun q hq => ?_
        by_cases hqx : q = x
        · rw [hqx, hg]
        · exact hne q (List.mem_cons_of_mem _ hq) hqx
    · rw [List.findSome?_cons, hne x List.mem_cons_self hx]
      exact ih ((List.mem_cons.mp hmem).resolve_left (Ne.symm hx))
        (fun q hq hqn => hne q (List.mem_cons_of_mem _ hq) hqn)

/-- The bounds of a `PT_LOAD` segment of a file with disjoint segments. -/
private theorem seg_bounds {f : File} (hd : f.loadSegmentsDisjoint AARCH64_PAGE_SIZE = true)
    {p : Phdr} (hp : p ∈ f.loadSegments) : p.pFilesz ≤ p.pMemsz := by
  simp only [File.loadSegmentsDisjoint, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hd
  exact (hd.1 p hp).1.1.1.2

/-- **A slice of the file is in the loaded memory.** In a file with disjoint segments, the bytes
that `vaddrToSlice` reads at an address are the bytes the loader model holds there. -/
public theorem holds_of_slice {f : File} (hd : f.loadSegmentsDisjoint AARCH64_PAGE_SIZE = true)
    {vaddr size : Nat} {slice : ByteArray} (hs : f.vaddrToSlice vaddr size = some slice) :
    Holds (loadMem f) vaddr slice := by
  unfold File.vaddrToSlice at hs
  cases hfind : f.findLoadSegment vaddr size with
  | none => simp [hfind] at hs
  | some p =>
    simp only [hfind, sliceBytes] at hs
    unfold File.findLoadSegment at hfind
    have hp := List.mem_of_find?_eq_some hfind
    have hpred := List.find?_some hfind
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hpred
    obtain ⟨⟨h1, h2⟩, h3⟩ := hpred
    have hfm := seg_bounds hd hp
    split at hs
    · simp only [Option.some.injEq] at hs
      subst hs
      intro i hi
      have hsz : i < size := by
        simp only [ByteArray.size_extract] at hi
        omega
      have hmap : Maps p (vaddr + i) := ⟨by omega, by omega⟩
      unfold loadMem
      rw [findSome_unique _ p _ hp fun q hq hqn =>
        segByte_none fun hqa => hqn (maps_unique hd hq hp hqa hmap)]
      have h4 : vaddr + i < p.pVaddr + p.pFilesz := by omega
      have h5 : p.pOffset + (vaddr + i - p.pVaddr) < f.bytes.size := by omega
      have h6 : p.pVaddr ≤ vaddr + i ∧ vaddr + i < p.pVaddr + p.pMemsz := hmap
      simp only [segByte, h6, h4, h5, and_self, ↓reduceIte, ↓reduceDIte, ByteArray.get,
        ByteArray.data_extract, Array.getElem_extract, Option.some.injEq]
      congr 1
      omega
    · rename_i hn
      exact absurd h3 hn

/-- **A file that passes `strictCodeOk` is loaded**: its memory holds, at the address `lay` gives
each function of `spec`, bytes that `matchArmProgram` accepts under the label table of `lay`. -/
public theorem loaded_of_strictCodeOk {spec : ArmElfSpec} {f : File} {lay : ArmElfLayout}
    (h : strictCodeOk spec f lay = true) :
    Loaded (loadMem f) (tableLookup (lay.labelTable spec)) (lay.placedFns spec) := by
  simp only [strictCodeOk, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨hd, -⟩, hall⟩ := h
  intro fn hfn
  simp only [ArmElfLayout.placedFns, List.mem_map] at hfn
  obtain ⟨p, hp, rfl⟩ := hfn
  have hp' := (hall p hp).2
  cases hs : f.vaddrToSlice p.2 (countArmInstrs p.1.2 * 4) with
  | none => simp [hs] at hp'
  | some slice =>
    simp only [hs] at hp'
    refine ⟨slice, holds_of_slice hd hs, ?_⟩
    cases hm : matchArmProgram slice p.2 p.1.2 (tableLookup (lay.labelTable spec)) (fun _ => false)
        false with
    | ok u => rfl
    | error e => simp [hm, Except.isOk, Except.toBool] at hp'

/-- **A file that passes `strictRodataOk` holds its tables.** In a file with disjoint segments, the
memory of the loaded file holds each table of `spec` that has a byte at its address in `lay`, and
the table does not wrap around the address space. -/
public theorem table_of_strictRodataOk {spec : ArmElfSpec} {f : File} {lay : ArmElfLayout}
    (hd : f.loadSegmentsDisjoint AARCH64_PAGE_SIZE = true) (h : strictRodataOk spec f lay = true)
    {lbl : Label} {bs : List UInt8} {va : Nat}
    (hp : ((lbl, bs), va) ∈ spec.rodataSecs.zip lay.rodataAddrs) (hne : bs ≠ []) :
    (∀ i (hi : i < bs.length), loadMem f (va + i) = some bs[i]) ∧ va + bs.length ≤ 2 ^ 64 := by
  simp only [strictRodataOk, List.all_eq_true, Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h _ hp with he | ⟨hro, hsl⟩
  · exact absurd (List.isEmpty_iff.mp he) hne
  · cases hs : f.vaddrToSlice va bs.length with
    | none => simp [hs] at hsl
    | some slice =>
      simp only [hs, beq_iff_eq] at hsl
      subst hsl
      have hholds := holds_of_slice hd hs
      refine ⟨fun i hi => ?_, ?_⟩
      · have hi' : i < slice.size := by simpa using hi
        rw [hholds i hi']
        simp only [ByteArray.get, Array.getElem_toList]
      · have hlen : slice.data.toList.length = slice.size := Array.length_toList
        rw [hlen]
        unfold File.vaddrToSlice at hs
        cases hfind : f.findLoadSegment va slice.size with
        | none => simp [hfind] at hs
        | some p =>
          unfold File.findLoadSegment at hfind
          have hmem := List.mem_of_find?_eq_some hfind
          have hpred := List.find?_some hfind
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hpred
          have hfm := seg_bounds hd hmem
          simp only [File.loadSegmentsDisjoint, Bool.and_eq_true, List.all_eq_true,
            decide_eq_true_eq] at hd
          have hup := (hd.1 p hmem).2
          simp only [pageAlignUp, AARCH64_PAGE_SIZE] at hup
          omega

/-- A file that passes `strictFileOk` passes `strictCodeOk` and `strictRodataOk`. -/
public theorem strictFileOk_iff {spec : ArmElfSpec} {f : File} {lay : ArmElfLayout} :
    strictFileOk spec f lay = true ↔
      strictCodeOk spec f lay = true ∧ strictRodataOk spec f lay = true := by
  simp only [strictFileOk, Bool.and_eq_true]

/-- The segments of a file that passes `strictCodeOk` are disjoint. -/
public theorem disjoint_of_strictCodeOk {spec : ArmElfSpec} {f : File} {lay : ArmElfLayout}
    (h : strictCodeOk spec f lay = true) : f.loadSegmentsDisjoint AARCH64_PAGE_SIZE = true := by
  simp only [strictCodeOk, Bool.and_eq_true] at h
  exact h.1.1

/-- The layout of a file that passes `strictCodeOk` passes the structural checks. -/
public theorem structuralOk_of_strictCodeOk {spec : ArmElfSpec} {f : File} {lay : ArmElfLayout}
    (h : strictCodeOk spec f lay = true) : lay.structuralOk spec = true := by
  simp only [strictCodeOk, Bool.and_eq_true] at h
  exact h.1.2

private theorem forIn_ok_mem {α ε : Type} {g : α → PUnit → Except ε (ForInStep PUnit)}
    (hy : ∀ a r, g a ⟨⟩ = .ok r → r = .yield ⟨⟩) :
    ∀ (l : List α) (u : PUnit), forIn l PUnit.unit g = .ok u → ∀ a ∈ l, g a ⟨⟩ = .ok (.yield ⟨⟩) := by
  intro l
  induction l with
  | nil => intro _ _ a ha; cases ha
  | cons x xs ih =>
    intro u h a ha
    rw [List.forIn_cons] at h
    cases hx : g x ⟨⟩ with
    | error e => simp [hx, bind, Except.bind] at h
    | ok r =>
      have hr := hy x r hx
      subst hr
      simp only [hx, bind, Except.bind] at h
      rcases List.mem_cons.mp ha with rfl | ha'
      · exact hx
      · exact ih u h a ha'

/-- **The checker's byte checks give `strictCodeOk`.** If `verifyArmElf` accepts a layout for a
specification that lets no label stay unresolved, with no relaxed `ADRP` pair, then the file parses
and passes `strictCodeOk`. -/
public theorem strictCodeOk_of_verifyArmElf {spec : ArmElfSpec} {elfBytes : ByteArray}
    {lay : ArmElfLayout} (hext : spec.allowExt = fun _ => false)
    (hok : verifyArmElf spec elfBytes lay false = .ok ()) :
    ∃ f, parse elfBytes = .ok f ∧ strictCodeOk spec f lay = true := by
  have hst := verifyArmElf_structuralOk hok
  have h := verifyArmElf_bytes hok
  unfold verifyArmElfBytes at h
  simp only [bind, Except.bind, throw, throwThe, MonadExceptOf.throw, pure, Except.pure] at h
  cases hp : parse elfBytes with
  | error e => simp [hp] at h
  | ok f =>
    refine ⟨f, rfl, ?_⟩
    simp only [hp] at h
    split at h
    · cases h
    split at h
    · cases h
    rename_i hmach hdis
    split at h
    · cases h
    split at h
    · cases h
    split at h
    · cases h
    rename_i hstk _ _ _ v hcode
    have hdis' : f.loadSegmentsDisjoint AARCH64_PAGE_SIZE = true := by
      cases hd : f.loadSegmentsDisjoint AARCH64_PAGE_SIZE
      · rw [hd] at hdis
        exact absurd rfl hdis
      · rfl
    have hbody := forIn_ok_mem (by
      intro a r hr
      split at hr
      · cases hr
      split at hr
      · cases hr
      split at hr
      · split at hr
        · cases hr
        · cases hr; rfl
      · cases hr) _ _ hcode
    simp only [strictCodeOk, hst, List.all_eq_true, Bool.and_eq_true]
    refine ⟨⟨hdis', trivial⟩, ?_⟩
    intro x hx
    have hb := hbody x hx
    split at hb
    · cases hb
    rename_i hex
    split at hb
    · cases hb
    have hex' : f.isExecNonWritable x.2 (countArmInstrs x.1.2 * 4) = true := by
      cases he : f.isExecNonWritable x.2 (countArmInstrs x.1.2 * 4)
      · rw [he] at hex
        exact absurd rfl hex
      · rfl
    refine ⟨hex', ?_⟩
    split at hb
    · rename_i slice hs
      rw [hs]
      split at hb
      · cases hb
      · rename_i u hm
        rw [hext] at hm
        change (matchArmProgram slice x.2 x.1.2 (tableLookup (lay.labelTable spec)) (fun _ => false)
          false).isOk = true
        rw [show matchArmProgram slice x.2 x.1.2 (tableLookup (lay.labelTable spec))
          (fun _ => false) false = Except.ok u from hm]
        rfl
    · cases hb

/-- **The checker's `.rodata` checks give `strictRodataOk`.** If `verifyArmElf` accepts a layout for
a specification, then the file parses and passes `strictRodataOk`. -/
public theorem strictRodataOk_of_verifyArmElf {spec : ArmElfSpec} {elfBytes : ByteArray}
    {lay : ArmElfLayout} (hok : verifyArmElf spec elfBytes lay false = .ok ()) :
    ∃ f, parse elfBytes = .ok f ∧ strictRodataOk spec f lay = true := by
  have h := verifyArmElf_bytes hok
  unfold verifyArmElfBytes at h
  simp only [bind, Except.bind, throw, throwThe, MonadExceptOf.throw, pure, Except.pure] at h
  cases hp : parse elfBytes with
  | error e => simp [hp] at h
  | ok f =>
    refine ⟨f, rfl, ?_⟩
    simp only [hp] at h
    split at h
    · cases h
    split at h
    · cases h
    split at h
    · cases h
    split at h
    · cases h
    split at h
    · cases h
    split at h
    · cases h
    rename_i v hro
    have hbody := forIn_ok_mem (by
      intro a r hr
      split at hr
      · cases hr
      split at hr
      · cases hr
      split at hr
      · split at hr
        · cases hr
        · cases hr; rfl
      · cases hr) _ _ hro
    simp only [strictRodataOk, List.all_eq_true, Bool.or_eq_true, Bool.and_eq_true]
    intro x hx
    have hb := hbody x hx
    split at hb
    · cases hb
    rename_i hread
    split at hb
    · cases hb
    refine .inr ⟨by simpa using hread, ?_⟩
    split at hb
    · rename_i slice hs
      rw [hs]
      split at hb
      · cases hb
      · rename_i hne
        simpa using hne
    · cases hb

/-- **The checker's byte checks give `strictFileOk`.** If `verifyArmElf` accepts a layout for a
specification that lets no label stay unresolved, with no relaxed `ADRP` pair, then the file parses
and passes `strictFileOk`. -/
public theorem strictFileOk_of_verifyArmElf {spec : ArmElfSpec} {elfBytes : ByteArray}
    {lay : ArmElfLayout} (hext : spec.allowExt = fun _ => false)
    (hok : verifyArmElf spec elfBytes lay false = .ok ()) :
    ∃ f, parse elfBytes = .ok f ∧ strictFileOk spec f lay = true := by
  obtain ⟨f, hp, hc⟩ := strictCodeOk_of_verifyArmElf hext hok
  obtain ⟨f', hp', hr⟩ := strictRodataOk_of_verifyArmElf hok
  rw [hp] at hp'
  cases hp'
  exact ⟨f, hp, strictFileOk_iff.mpr ⟨hc, hr⟩⟩

/-- **The file theorem.** If `checkLinkedElfArm` accepts a file for a specification that lets no
label stay unresolved, with no relaxed `ADRP` pair, then the memory of the loaded file holds, at the
address the layout gives each function, bytes that `matchArmProgram` accepts for it under the label
table of the layout. -/
public theorem loaded_of_checkLinkedElfArm {spec : ArmElfSpec} {elfBytes : ByteArray}
    {entryHints : List (String × Nat)} {lay : ArmElfLayout} {f : File}
    (hext : spec.allowExt = fun _ => false)
    (hok : checkLinkedElfArm spec elfBytes entryHints = .ok lay)
    (hp : parse elfBytes = .ok f) :
    Loaded (loadMem f) (tableLookup (lay.labelTable spec)) (lay.placedFns spec) := by
  obtain ⟨f', hp', hs⟩ := strictCodeOk_of_verifyArmElf hext (checkLinkedElfArm_verify hok)
  rw [hp] at hp'
  cases hp'
  exact loaded_of_strictCodeOk hs

/-- `strictCodeOk` from its parts: for a function whose bytes are known, it is enough that the file
holds those bytes at the function's address. -/
public theorem strictCodeOk_of_slices {spec : ArmElfSpec} {f : File} {lay : ArmElfLayout}
    (hd : f.loadSegmentsDisjoint AARCH64_PAGE_SIZE = true) (hst : lay.structuralOk spec = true)
    (h : ∀ p ∈ spec.codeFns.zip lay.codeAddrs,
      f.isExecNonWritable p.2 (countArmInstrs p.1.2 * 4) = true ∧
      ∃ slice, f.vaddrToSlice p.2 (countArmInstrs p.1.2 * 4) = some slice ∧
        matchArmProgram slice p.2 p.1.2 (tableLookup (lay.labelTable spec)) (fun _ => false) false =
          .ok ()) :
    strictCodeOk spec f lay = true := by
  simp only [strictCodeOk, hd, hst, Bool.and_self, Bool.true_and, List.all_eq_true,
    Bool.and_eq_true]
  intro p hp
  obtain ⟨hex, slice, hs, hm⟩ := h p hp
  refine ⟨hex, ?_⟩
  rw [hs]
  change (matchArmProgram slice p.2 p.1.2 (tableLookup (lay.labelTable spec)) (fun _ => false)
    false).isOk = true
  rw [hm]
  rfl

/-- `strictRodataOk` from its parts: for a table whose bytes are known, it is enough that the file
holds those bytes at the table's address, in a readable segment that is not writable. -/
public theorem strictRodataOk_of_slices {spec : ArmElfSpec} {f : File} {lay : ArmElfLayout}
    (h : ∀ p ∈ spec.rodataSecs.zip lay.rodataAddrs, p.1.2 = [] ∨
      (f.isReadOnly p.2 p.1.2.length = true ∧
        ∃ slice, f.vaddrToSlice p.2 p.1.2.length = some slice ∧ slice.data.toList = p.1.2)) :
    strictRodataOk spec f lay = true := by
  simp only [strictRodataOk, List.all_eq_true, Bool.or_eq_true, Bool.and_eq_true]
  intro p hp
  rcases h p hp with he | ⟨hro, slice, hs, hl⟩
  · exact .inl (by simp [he])
  · exact .inr ⟨hro, by simp [hs, hl]⟩

/-- A parsed file holds the bytes it was parsed from. -/
public theorem parse_bytes {bs : ByteArray} {f : File} (h : parse bs = .ok f) : f.bytes = bs := by
  unfold parse at h
  simp only [bind, Except.bind, throw, throwThe, MonadExceptOf.throw, pure, Except.pure] at h
  repeat' split at h
  all_goals first
    | (injection h with h; subst h; rfl)
    | cases h

end NativeRustcArm.Loader
