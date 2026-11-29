module

public import X86.Pilot.DropPgmLoop

/-!
# The drop glue of `Program`: the contract

The loops by `Sym.loop` (`loop48` over the vector at 48, `loopI` over a vector's elements, `loopO` over the vector
at 160), then `spec`: the steps in order, the tag's three ways.
-/

namespace X86.Pilot.DropPgm

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.DropKit X86.Pilot.DropCall X86.Code.F.Ptr_drop_glue_10
open X86.Pilot.DropSeq2 (pM)

@[expose] public section

section
variable [AllocModel] {m : MachineData}

theorem loop48 [Host] {k : Nat} (hp : Placed code k) (hfree : Spec (Labels.label "free") FreePre FreePost)
    (hpre : Pre m) {st : MachineState} (h : At k 28 m (L28 m 0) (rs28 m 0) false st ∧ 0 < len48 m ∨
      At k 37 m (L28 m (len48 m)) (rsA m (p48 m)) false st) :
    Eventually (step1 Host.exe) (At k 37 m (L28 m (len48 m)) (rsA m (p48 m)) false) st := by
  rcases h with ⟨h0, hl⟩ | h37
  · refine Sym.loop (Q := At k 37 m (L28 m (len48 m)) (rsA m (p48 m)) false)
      (fun n st => (∃ i, n = 2 * (len48 m - i) ∧ i < len48 m ∧ At k 28 m (L28 m i) (rs28 m i) false st) ∨
        (∃ i, n + 1 = 2 * (len48 m - i) ∧ i < len48 m ∧ At k 33 m (L28 m (i + 1)) (rs28 m i) false st))
      (fun n st hI => ?_) (.inl ⟨0, rfl, hl, h0⟩)
    rcases hI with ⟨i, rfl, hi, hA⟩ | ⟨i, hn, hi, hB⟩
    · exact Eventually.mono (s28 hp hfree hpre hi hA) fun s' hb =>
        .inr ⟨2 * (len48 m - i) - 1, by omega, .inr ⟨i, by omega, hi, hb⟩⟩
    · exact Eventually.mono (s33 hp hpre hi hB) fun s' h => h.elim
        (fun ⟨ha, hlt⟩ => .inr ⟨2 * (len48 m - (i + 1)), by omega, .inl ⟨i + 1, rfl, hlt, ha⟩⟩) .inl
  · exact .done _ h37

theorem loopI [Host] {k : Nat} (hp : Placed code k) (hfree : Spec (Labels.label "free") FreePre FreePost)
    (hpre : Pre m) (ht : tagOf m.dmem (pM m) = 0) {i : Nat} (hi : i < len160 m) {st : MachineState}
    (h : At k 82 m (L82 m i 0) (rs82 m i 0) true st ∧ 0 < ilen m i ∨
      At k 91 m (L75 m i ++ inner m.dmem (oe m i) (ilen m i)) (rs91 m i) true st) :
    Eventually (step1 Host.exe) (At k 91 m (L75 m i ++ inner m.dmem (oe m i) (ilen m i)) (rs91 m i) true) st := by
  rcases h with ⟨h0, hl⟩ | h91
  · refine Sym.loop (Q := At k 91 m (L75 m i ++ inner m.dmem (oe m i) (ilen m i)) (rs91 m i) true)
      (fun n st => (∃ j, n = 2 * (ilen m i - j) ∧ j < ilen m i ∧ At k 82 m (L82 m i j) (rs82 m i j) true st) ∨
        (∃ j, n + 1 = 2 * (ilen m i - j) ∧ j < ilen m i ∧ At k 87 m (L82 m i (j + 1)) (rs82 m i j) true st))
      (fun n st hI => ?_) (.inl ⟨0, rfl, hl, h0⟩)
    rcases hI with ⟨j, rfl, hj, hA⟩ | ⟨j, hn, hj, hB⟩
    · exact Eventually.mono (s82 hp hfree hpre ht hi hj hA) fun s' hb =>
        .inr ⟨2 * (ilen m i - j) - 1, by omega, .inr ⟨j, by omega, hj, hb⟩⟩
    · exact Eventually.mono (s87 hp hpre hj hB) fun s' h => h.elim
        (fun ⟨ha, hlt⟩ => .inr ⟨2 * (ilen m i - (j + 1)), by omega, .inl ⟨j + 1, rfl, hlt, ha⟩⟩) .inl
  · exact .done _ h91

/-- A vector of the vector at 160: its elements, its buffer. -/
theorem stepO [Host] {k : Nat} (hp : Placed code k) (hfree : Spec (Labels.label "free") FreePre FreePost)
    (hpre : Pre m) (ht : tagOf m.dmem (pM m) = 0) {i : Nat} (hi : i < len160 m) {st : MachineState}
    (h : At k 75 m (L75 m i) (rs75 m i) true st) :
    Eventually (step1 Host.exe) (At k 97 m (L75 m (i + 1)) (rs91 m i) true) st :=
  Eventually.bind (s75 hp hpre ht hi h) fun _ h1 =>
    Eventually.bind (loopI hp hfree hpre ht hi h1) fun _ h2 => s91 hp hfree hpre ht hi h2

theorem loopO [Host] {k : Nat} (hp : Placed code k) (hfree : Spec (Labels.label "free") FreePre FreePost)
    (hpre : Pre m) (ht : tagOf m.dmem (pM m) = 0) {st : MachineState} (hl : 0 < len160 m)
    (h0 : At k 75 m (L75 m 0) (rs75 m 0) true st) :
    Eventually (step1 Host.exe) (At k 101 m (L75 m (len160 m)) [(.r14, p160 m)] true) st := by
  refine Sym.loop (Q := At k 101 m (L75 m (len160 m)) [(.r14, p160 m)] true)
    (fun n st => (∃ i, n = 2 * (len160 m - i) ∧ i < len160 m ∧ At k 75 m (L75 m i) (rs75 m i) true st) ∨
      (∃ i, n + 1 = 2 * (len160 m - i) ∧ i < len160 m ∧ At k 97 m (L75 m (i + 1)) (rs91 m i) true st))
    (fun n st hI => ?_) (.inl ⟨0, rfl, hl, h0⟩)
  rcases hI with ⟨i, rfl, hi, hA⟩ | ⟨i, hn, hi, hB⟩
  · exact Eventually.mono (stepO hp hfree hpre ht hi hA) fun s' hb =>
      .inr ⟨2 * (len160 m - i) - 1, by omega, .inr ⟨i, by omega, hi, hb⟩⟩
  · exact Eventually.mono (s97 hp hpre hi hB) fun s' h => h.elim
      (fun ⟨ha, hlt⟩ => .inr ⟨2 * (len160 m - (i + 1)), by omega, .inl ⟨i + 1, rfl, hlt, ha⟩⟩) .inl

/-- **The contract of the drop glue of `Program`**: placed anywhere, given `free`'s and `Drop4`'s contracts, it
frees every block of the `Program` (`blkM`), its stack `K` the only other change. -/
theorem spec [Host] {k : Nat} (hp : Placed code k) (hfree : Spec (Labels.label "free") FreePre FreePost)
    (hd4 : Spec (Labels.label X86.Code.F.Drop_4.sym) Drop4.Pre Drop4.Post) : Spec (Host.addrOf k) Pre Post := by
  intro m hpre
  refine Eventually.bind (entry hp hfree hpre) fun _ h1 => ?_
  refine Eventually.bind (s13 hp hd4 hpre h1) fun _ h2 => ?_
  refine Eventually.bind (s18 hp hfree hpre h2) fun _ h3 => ?_
  refine Eventually.bind (s22 hp hpre h3) fun _ h4 => ?_
  refine Eventually.bind (loop48 hp hfree hpre h4) fun _ h5 => ?_
  refine Eventually.bind (s37 hp hfree hpre h5) fun _ h6 => ?_
  refine Eventually.bind (s42 hp hfree hpre h6) fun _ h7 => ?_
  refine Eventually.bind (s47 hp hfree hpre h7) fun _ h8 => ?_
  refine Eventually.bind (s52 hp hpre h8) fun _ h9 => ?_
  rcases h9 with hr | ⟨ht, hl, h75⟩ | ⟨ht, h101⟩
  · exact .done _ hr
  · exact Eventually.bind (loopO hp hfree hpre ht hl h75) fun _ h => s101 hp hfree hpre ht h
  · exact s101 hp hfree hpre ht h101

end

end

end X86.Pilot.DropPgm
