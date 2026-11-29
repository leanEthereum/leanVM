/-
  LeanVM.Guest.Compiled.Cpl.Pipeline

  The back end's pipeline `compileTraced` accepts the guest: from the pieces' compilation
  (`guest_compiles`), the constant parameters written in the guest's input, the hoisting test of
  every entry and the frame offsets of the statement's functions.
-/

module

public import LeanVM.Guest.Compiled.Cpl.HoistAt
public import LeanVM.Guest.Compiled.Cpl.Placed
public import LeanVM.Compiler.Complete.ProgramChecked
public import LeanVM.Guest.Bytecode

/-!
# The guest through `compileTraced`

`compileTraced p` places `withConstTable p` as `lowerProgram` does, hoists the placed functions'
`HeapBuf` reservations (`hoistFns`), checks the witness streams' names (`checkStreams`) and the
assembled code's frame offsets (`checkCode`). For the guest:

* the input already holds its constant parameters (`withConstTable guestTraced = guestTraced`);
* `lowerPlaced guestTraced` gives `guestPlaced` and the pieces' slots (`guest_lowerPlaced`), entry
  `j` of `guestPlaced` being `placedG j` (`guestPlaced_get`), from the pieces' `lowerProgram`;
* every entry passes `hoistOkAt` (`HoistAll`), so `hoistFns` gives `guestHoisted` and
  `checkStreams` passes;
* the hoisted functions have the code of `lowerProgram`'s (`hoistFn_ops`), so the assembled code
  is the statement's table's, whose offsets `OffsetsAll` checks.

`guest_compileTraced`: `compileTraced guestTraced = .ok guestAssembled`; `guestAssembled_size`,
`guestAssembled_toFunctions`, `guestAssembled_program`: its size is `2^19`, its functions the
statement's table, its program the statement's `guestProgram`.
-/

namespace LeanVM.Guest.Compiled.Cpl

open LeanVM.Compiler LeanVM.Core GuestPiece

@[expose] public section

/-- The guest's placed functions, entry by entry (what `lowerPlaced` gives, `guest_lowerPlaced`). -/
noncomputable def guestPlaced : List Placed := (List.range guestTraced.length).map placedG

/-- The guest's placed functions, hoisted. -/
noncomputable def guestHoisted : List Lowered := (guestPlaced.map (·.fn)).map hoistedOf

/-- **The guest assembled by `compileTraced`.** -/
noncomputable def guestAssembled : Assembled := Compiler.assemble guestHoisted guestSlots

/-! ## Placement -/

theorem placeFns_length {loops : Loops} {sigs : SMap (ℕ × ℕ)} :
    ∀ (tfs : List TracedFn) (t : Tables) (placed : List Placed) (t' : Tables),
      placeFns loops sigs tfs t = .ok (placed, t') → placed.length = tfs.length
  | [], t, placed, t', h => by
      simp only [placeFns, Except.ok.injEq, Prod.mk.injEq] at h
      rw [← h.1]
      rfl
  | tf :: tfs, t, placed, t', h => by
      obtain ⟨pf, t1, pfs, -, hrest, rfl⟩ := placeFns_cons_inv h
      simp [placeFns_length tfs _ _ _ hrest]

theorem lowerPlaced_placeProgram {p : List TracedFn} {placed : List Placed} {slots : Array KVal}
    (h : lowerPlaced p = .ok (placed, slots)) : ∃ tables, placeProgram p = .ok (placed, tables) := by
  unfold lowerPlaced at h
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i fns tables hp
      dsimp only at h
      split at h
      · cases h
      · cases h
        exact ⟨tables, hp⟩

/-- `lowerPlaced` places the guest, with the pieces' slots and `lowerProgram`'s code. The placed
functions are left as `r.1`: a definition matching on `lowerPlaced guestTraced` would have the
kernel run the placement. -/
theorem guest_lowerPlaced_ex : ∃ r, lowerPlaced guestTraced = .ok r ∧
    r.1.map (fun pf => (emitFn pf.fn).1) = guestFns ∧ r.2 = guestSlots := by
  have h := guest_compiles.1
  rw [lowerProgram_eq] at h
  cases hl : lowerPlaced guestTraced with
  | error e => rw [hl] at h; cases h
  | ok r =>
    rw [hl] at h
    simp only [Except.map, Except.ok.injEq, Prod.mk.injEq] at h
    exact ⟨r, rfl, h⟩

theorem lowerPlaced_guest_length {r : List Placed × Array KVal} (hl : lowerPlaced guestTraced = .ok r) :
    r.1.length = guestTraced.length := by
  obtain ⟨tables, hp⟩ := lowerPlaced_placeProgram (show lowerPlaced guestTraced = .ok (r.1, r.2) from hl)
  exact placeFns_length _ _ _ _ (placeProgram_ok hp).2.2.2.2

theorem lowerPlaced_guest_get {r : List Placed × Array KVal} (hl : lowerPlaced guestTraced = .ok r)
    {j : ℕ} (hj : j < guestTraced.length) : r.1[j]? = some (placedG j) := by
  obtain ⟨tables, hp⟩ := lowerPlaced_placeProgram (show lowerPlaced guestTraced = .ok (r.1, r.2) from hl)
  obtain ⟨placed, tables', pf, t', hpp, hget, hpf⟩ :=
    placed_of_pieces loopsG_eq sigsG_eq checks_ok outs_length cfs_length guest_pieces hj
  rw [hp] at hpp
  obtain ⟨rfl, -⟩ := Prod.mk.inj (Except.ok.inj hpp)
  obtain ⟨-, -, t'', hG⟩ := guest_placed hj
  rw [hG] at hpf
  obtain ⟨rfl, -⟩ := Prod.mk.inj (Except.ok.inj hpf)
  exact hget

theorem guestPlaced_get {j : ℕ} (hj : j < guestTraced.length) : guestPlaced[j]? = some (placedG j) := by
  simp [guestPlaced, hj]

theorem lowerPlaced_guest_fst {r : List Placed × Array KVal} (hl : lowerPlaced guestTraced = .ok r) :
    r.1 = guestPlaced := by
  apply List.ext_getElem?
  intro j
  by_cases hj : j < guestTraced.length
  · rw [lowerPlaced_guest_get hl hj, guestPlaced_get hj]
  · rw [List.getElem?_eq_none (by rw [lowerPlaced_guest_length hl]; omega),
      List.getElem?_eq_none (by simp [guestPlaced]; omega)]

/-- **`lowerPlaced` places the guest**, with the pieces' slots. -/
theorem guest_lowerPlaced : lowerPlaced guestTraced = .ok (guestPlaced, guestSlots) := by
  obtain ⟨r, hl, -, h2⟩ := guest_lowerPlaced_ex
  rw [hl, ← lowerPlaced_guest_fst hl, ← h2]

/-- `lowerProgram`'s functions for the guest are the placed functions emitted. -/
theorem guestFns_eq : guestFns = guestPlaced.map fun pf => (emitFn pf.fn).1 := by
  obtain ⟨r, hl, h1, -⟩ := guest_lowerPlaced_ex
  rw [← h1, lowerPlaced_guest_fst hl]

theorem guestPlaced_mem {pf : Placed} (h : pf ∈ guestPlaced) :
    ∃ j < guestTraced.length, pf = placedG j := by
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp h
  exact ⟨j, List.mem_range.mp hj, rfl⟩

/-! ## Hoisting and streams -/

theorem hoistFns_map {sigs : SMap (ℕ × ℕ)} {f : PFn → Lowered} :
    ∀ pfs : List PFn, (∀ pf ∈ pfs, hoistFn (((sigs[pf.name]?).map (·.1)).getD 0) pf = .ok (f pf)) →
      hoistFns sigs pfs = .ok (pfs.map f)
  | [], _ => rfl
  | pf :: pfs, h => by
      simp only [hoistFns, h pf List.mem_cons_self,
        hoistFns_map pfs fun q hq => h q (List.mem_cons_of_mem _ hq), List.map_cons]

theorem checkStreams_ok {fns : List Lowered} (h : ∀ f ∈ fns, streamsOkL f = true) :
    checkStreams fns = .ok () := by
  unfold checkStreams
  have hn : fns.findSome? (fun f => ((f.code.toList.flatMap fun ins => ins.hints.flatMap streamsOf).find?
      (!streamNameOk ·)).map (f.name, ·)) = none := by
    rw [List.findSome?_eq_none_iff]
    intro f hf
    have hs := h f hf
    unfold streamsOkL at hs
    rw [Option.map_eq_none_iff, List.find?_eq_none]
    intro s hm
    simp [← streamNameOkK_eq, List.all_eq_true.mp hs s hm]
  rw [hn]

theorem entryOk_placed (hh : HoistAll) {j : ℕ} (hj : j < guestTraced.length) :
    entryOk j (placedG j).fn = true := by
  have := hh j hj
  rw [hoistOkAt, (guest_placed hj).1] at this
  exact this

theorem hoisted_placed (hh : HoistAll) {pf : Placed} (h : pf ∈ guestPlaced) :
    hoistFn (hoistArg pf.fn) pf.fn = .ok (hoistedOf pf.fn) ∧ streamsOkL (hoistedOf pf.fn) = true := by
  obtain ⟨j, hj, rfl⟩ := guestPlaced_mem h
  have := entryOk_spec (entryOk_placed hh hj)
  exact ⟨this.1, this.2.1⟩

/-! ## The assembled code -/

theorem assemble_code_dropHints (fns : List Lowered) (slots : Array KVal) :
    (Compiler.assemble (fns.map Lowered.dropHints) slots).code = (Compiler.assemble fns slots).code := by
  simp only [assemble_def, withTables_dropHints, layout_dropHints]
  apply Array.toList_inj.mp
  rw [assembleAt_code, assembleAt_code, resolvedFrom_dropHints]

theorem rangesFrom_flatten (l : Layout) (C : Array OffsetInstruction) :
    ∀ (fs : List Lowered) (pc : ℕ) (X : List OffsetInstruction), C.toList = X ++ resolvedFrom l fs pc →
      X.length = pc →
      ((rangesFrom fs pc).flatMap fun x => (chunked (C.extract x.2.1 (x.2.1 + x.2.2)).toList).flatten) =
        resolvedFrom l fs pc
  | [], _, _, _, _ => rfl
  | f :: fs, pc, X, hC, hX => by
      have hlen := resolvedFn_length l (l.entry.getD f.name pc) f
      have hrest := rangesFrom_flatten l C fs (pc + f.code.size) (X ++ resolvedFn l (l.entry.getD f.name pc) f)
        (by rw [hC, resolvedFrom, List.append_assoc]) (by rw [List.length_append, hX, hlen])
      rw [rangesFrom, List.flatMap_cons, hrest]
      dsimp only
      rw [(chunked_ok _).2, Array.toList_extract, List.extract_eq_take_drop, hC, List.drop_left' hX,
        Nat.add_sub_cancel_left, resolvedFrom, List.take_left' hlen]

/-- The assembled code is its functions' chunks, in order. -/
theorem assembleAt_flatten (l : Layout) (size : ℕ) (fns : List Lowered) :
    ((assembleAt l size fns).toFunctions.flatMap fun cf => cf.chunks.flatten) =
      (assembleAt l size fns).code.toList := by
  unfold Assembled.toFunctions
  rw [assembleAt_fns, List.flatMap_map, assembleAt_code]
  exact rangesFrom_flatten l _ fns 0 [] (by rw [assembleAt_code]; rfl) rfl

theorem assemble_offsets {fns : List Lowered} {slots : Array KVal}
    (h : (Compiler.assemble fns slots).toFunctions.all (fun cf => cf.chunks.all (·.all offsetsOkB)) = true) :
    (Compiler.assemble fns slots).code.all offsetsOkB = true := by
  rw [← Array.all_toList, assemble_def, ← assembleAt_flatten, List.all_flatMap]
  rw [assemble_def] at h
  simpa [List.all_flatten] using h

/-! ## The pipeline -/

theorem guestHoisted_opsKey (hh : HoistAll) : guestHoisted.map opsKey = guestFns.map opsKey := by
  rw [guestHoisted, guestFns_eq, List.map_map, List.map_map, List.map_map]
  apply List.map_congr_left
  intro pf hpf
  exact hoistFn_ops (hoisted_placed hh hpf).1

theorem guestAssembled_code (hh : HoistAll) : guestAssembled.code = (Compiler.assemble guestFns guestSlots).code := by
  rw [guestAssembled, ← assemble_code_dropHints, Complete.map_dropHints_of_opsKey (guestHoisted_opsKey hh),
    assemble_code_dropHints]

theorem guest_hoistFns (hh : HoistAll) :
    hoistFns sigsG (guestPlaced.map (·.fn)) = .ok guestHoisted := by
  refine hoistFns_map _ fun pf hpf => ?_
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hpf
  exact (hoisted_placed hh hq).1

theorem guest_checkStreams (hh : HoistAll) : checkStreams guestHoisted = .ok () := by
  refine checkStreams_ok fun f hf => ?_
  obtain ⟨pf, hpf, rfl⟩ := List.mem_map.mp hf
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hpf
  exact (hoisted_placed hh hq).2

theorem guest_checkCode (hh : HoistAll) (ho : OffsetsAll) :
    checkCode guestAssembled = .ok guestAssembled := by
  have hcode : guestAssembled.code.all offsetsOkB = true := by
    rw [guestAssembled_code hh]
    exact assemble_offsets (by rw [guest_compiles.2.1]; exact ho)
  unfold checkCode
  simp only [hcode, ↓reduceIte]

/-- `compileTraced` from its steps, the program a variable: unfolding it at the guest would have
the kernel evaluate the steps. -/
theorem compileTraced_of {p : List TracedFn} {r : List Placed × Array KVal} {fns : List Lowered}
    {a : Assembled} (h₁ : lowerPlaced (withConstTable p) = .ok r)
    (h₂ : hoistFns (sigTable (withConstTable p)) (r.1.map (·.fn)) = .ok fns)
    (h₃ : checkStreams fns = .ok ()) (h₄ : checkCode (Compiler.assemble fns r.2) = .ok a) :
    compileTraced p = .ok a := by
  unfold compileTraced
  rw [h₁]
  dsimp only
  rw [h₂]
  dsimp only
  rw [h₃]
  exact h₄

/-- **`compileTraced` accepts the guest**, its input holding its constant parameters, every entry
passing the hoisting test and the statement's functions' offsets below `2^28`. -/
theorem guest_compileTraced (hc : withConstTable guestTraced = guestTraced) (hh : HoistAll)
    (ho : OffsetsAll) : compileTraced guestTraced = .ok guestAssembled := by
  have h₁ : lowerPlaced (withConstTable guestTraced) = .ok (guestPlaced, guestSlots) := by
    rw [hc]
    exact guest_lowerPlaced
  have h₂ : hoistFns (sigTable (withConstTable guestTraced)) ((guestPlaced, guestSlots).1.map (·.fn)) =
      .ok guestHoisted := by
    dsimp only
    rw [hc, sigsG_eq]
    exact guest_hoistFns hh
  exact compileTraced_of h₁ h₂ (guest_checkStreams hh) (guest_checkCode hh ho)

theorem guestAssembled_size (hh : HoistAll) : guestAssembled.size = 2 ^ 19 := by
  have A := assemble_dropHints guestHoisted guestSlots
  have B := assemble_dropHints guestFns guestSlots
  rw [Complete.map_dropHints_of_opsKey (guestHoisted_opsKey hh)] at A
  rw [guestAssembled, ← A.1, B.1, guest_compiles.2.2]

theorem guestAssembled_program (hh : HoistAll) (hl : 19 ≤ Parameters.maxLogBytecode) :
    guestAssembled.program 19 hl = guestProgram := by
  have A := assemble_dropHints guestHoisted guestSlots
  have B := assemble_dropHints guestFns guestSlots
  rw [Complete.map_dropHints_of_opsKey (guestHoisted_opsKey hh)] at A
  rw [guestAssembled, ← A.2, B.2, Assembled.program, guest_compiles.2.1]
  exact LeanVM.Guest.guestProgram_eq.symm

end
end LeanVM.Guest.Compiled.Cpl
