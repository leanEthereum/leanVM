/-
  LeanVM.Compiler.Sound.Placed

  A program assembled from placed functions given as data: their emission is the bytecode, and the jump tables hold
  what they fill.
-/

module

public import LeanVM.Compiler.Kernel.Prim
public import LeanVM.Compiler.Sound.Assembled
public import LeanVM.Compiler.Sound.Slices

/-!
# A program assembled from placed functions

The placed functions of a program are data (`Emitted`), whatever wrote them. `Emitted.Ok` is what the kernel checks of
one: its instructions, resolved at the layout, are the compiled function's code, and the jump table slots it fills are
the ones recorded. `headsOk` checks the numbers of all of them in one walk: ids, entries, frames and lengths against the
outputs `os` that give the layout and the slots.

`placed_assembles`: from these, the slots written once each (`slotsOk`) and `__jump_tables`' code, the emitted functions
assemble to the compiled functions, padded to `2 ^ k` slots, and the jump tables hold every slot a `match` fills and
every shared table. `PlacedProgram` is that conclusion; `lowerProgram` appears nowhere in it.
-/

namespace LeanVM.Compiler

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core

@[expose] public section

/-- A placed function with what its emission is checked against. -/
structure Emitted where
  pf : Placed
  /-- The pc of its first instruction. -/
  pc : ℕ
  /-- The frame size its instructions are resolved with: `main`'s holds the jump tables too. -/
  frame : ℕ
  /-- The jump table slots it fills, each `(slot, instruction)`. -/
  fills : List (ℕ × ℕ)
  /-- The compiled function. -/
  cf : CompiledFunction

/-- **The emission of one placed function**: its instructions, resolved, are the compiled function's code, and it fills
the slots recorded. -/
def Emitted.Ok (l : Layout) (x : Emitted) : Prop :=
  (blockOps x.pf.fn.body 0).map (resolveOp l x.pc x.frame) = x.cf.chunks.flatten ∧
    blockFills x.pf.fn.id x.pf.fn.body 0 = fillsAt x.pf.fn.id x.fills

/-- `Emitted.Ok` from the kernel's two equations, the chunks joined by the recursor. -/
theorem Emitted.ok_of_eqs {l : Layout} {x : Emitted}
    (h : (blockOps x.pf.fn.body 0).map (resolveOp l x.pc x.frame) = flatR x.cf.chunks)
    (hf : blockFills x.pf.fn.id x.pf.fn.body 0 = fillsAt x.pf.fn.id x.fills) : x.Ok l :=
  ⟨by rw [h, flatR_eq], hf⟩

/-- `Emitted.Ok` from the function's slices. -/
theorem Emitted.ok_of_slices {l : Layout} {x : Emitted} {n : ℕ} {fl : List (ℕ × ℕ)}
    (hcs : Core.chunked chunkSize x.cf.chunks x.cf.instructionCount = true)
    (h : BlockAt (resolveOp l x.pc x.frame) x.pf.fn.id x.cf.chunks x.pf.fn.body 0 n fl)
    (hn : n = x.cf.instructionCount) (hf : fl = x.fills) : x.Ok l := by
  subst hf
  exact h.whole hcs hn

/-- The numbers of the placed functions `xs`, the first at `pc`: each has the next id of `ids`, the entry past the ones
before it, the next frame size of `frs` to be resolved with, its own frame size and length those of the next output of
`os`, and its compiled function that entry and length and no name. -/
def headsOk : ℕ → List FnId → List FnOut → List ℕ → List Emitted → Bool
  | _, [], [], [], [] => true
  | pc, i :: ids, o :: os, fr :: frs, x :: xs =>
      Nat.beq x.pf.fn.id i && (Nat.beq x.pc pc && (Nat.beq x.frame fr && (Nat.beq x.pf.fn.frameSize o.frame &&
        (Nat.beq x.cf.entryPc pc && (Nat.beq x.cf.instructionCount o.size && (decide (x.cf.name = "") &&
          natSeqK (Nat.add pc o.size) fun pc => headsOk pc ids os frs xs))))))
  | _, _, _, _, _ => false

theorem chunked_eq_of_chunks : ∀ (cs : List (List OffsetInstruction)) (n fuel : ℕ),
    Core.chunked chunkSize cs n = true → 0 < n → n / chunkSize < fuel → Compiler.chunked.go fuel cs.flatten = cs
  | [], n, _, h, hn, _ => by simp [Core.chunked] at h; omega
  | c :: cs, n, 0, _, _, hf => absurd hf (Nat.not_lt_zero _)
  | c :: cs, n, fuel + 1, h, hn, hf => by
      have hs : chunkSize = 2048 := rfl
      unfold Core.chunked at h
      split at h
      · next hle =>
          simp only [Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq] at h
          obtain ⟨rfl, hc⟩ := h
          have hne : c.isEmpty = false := by
            rw [List.isEmpty_eq_false_iff, ← List.length_pos_iff]; omega
          simp only [List.flatten_cons, List.flatten_nil, List.append_nil, Compiler.chunked.go, hne,
            Bool.false_eq_true, ↓reduceIte]
          rw [List.take_of_length_le (by omega), List.drop_eq_nil_of_le (by omega)]
          cases fuel <;> rfl
      · next hle =>
          simp only [Bool.and_eq_true, beq_iff_eq] at h
          have hne : (c ++ cs.flatten).isEmpty = false := by
            rw [List.isEmpty_eq_false_iff, ← List.length_pos_iff, List.length_append]; omega
          simp only [List.flatten_cons, Compiler.chunked.go, hne, Bool.false_eq_true, ↓reduceIte]
          rw [← h.1, List.take_left, List.drop_left,
            chunked_eq_of_chunks cs (n - chunkSize) fuel h.2 (by omega) (by rw [hs] at hf hle ⊢; omega)]

/-- **Well-chunked code is the chunks its join is cut in.** -/
theorem chunked_flatten {cs : List (List OffsetInstruction)} {n : ℕ} (h : Core.chunked chunkSize cs n = true)
    (hn : 0 < n) : Compiler.chunked cs.flatten = cs := by
  unfold Compiler.chunked
  exact chunked_eq_of_chunks cs n _ h hn (by rw [(chunked_spec (by decide) h).1]; exact Nat.lt_succ_self _)

/-- The emissions of a program's functions, as `ChainOut` states them. -/
theorem chainOut_of_emitted {l : Layout} : ∀ (xs : List Emitted) (tfs : List TracedFn) (os : List FnOut)
    (frs : List ℕ) (pc : ℕ), headsOk pc (tfs.map (·.core.id)) os frs xs = true →
      xs.map (·.fills) = os.map (·.fills) → (∀ x ∈ xs, x.Ok l) →
      (∀ x ∈ xs, Core.chunked chunkSize x.cf.chunks x.cf.instructionCount = true) →
      (∀ x ∈ xs, 0 < x.cf.instructionCount) →
      ChainOut l pc (xs.map (·.pf)) tfs os frs (xs.map (·.cf))
  | [], [], [], [], _, _, _, _, _, _ => trivial
  | x :: xs, tf :: tfs, o :: os, fr :: frs, pc, h, hfl, hok, hch, hpos => by
      simp only [List.map_cons, headsOk, natSeqK_eq, Bool.and_eq_true, Nat.beq_eq, decide_eq_true_eq,
        List.cons.injEq, List.forall_mem_cons, Nat.add_eq] at h hfl hok hch hpos
      obtain ⟨hid, hpc, hfr, hframe, hent, hcount, hname, hrest⟩ := h
      obtain ⟨hcode, hfills⟩ := hok.1
      have hsize : (emitFn x.pf.fn).1.code.size = o.size := by
        have := congrArg List.length hcode
        rw [List.length_map, blockOps_length, (chunked_spec (by decide) hch.1).1] at this
        rw [emitFn_size, this, hcount]
      have hres : resolvedFn l pc { (emitFn x.pf.fn).1 with frameSize := fr } = x.cf.chunks.flatten := by
        rw [← hcode, ← hpc, ← hfr]
        simp only [resolvedFn]
        rw [← emitFn_ops, opsOf, List.map_map]
        rfl
      refine ⟨⟨?_, hid, hframe, hsize, hname, hent, hcount, ?_⟩,
        chainOut_of_emitted xs tfs os frs _ hrest hfl.2 hok.2 hch.2 hpos.2⟩
      · rw [emitFn_fills, hfills, fillsAt, hfl.1, hid]
      · rw [hres, chunked_flatten hch.1 hpos.1]
  | [], _ :: _, _, _, _, h, _, _, _, _ => by simp [headsOk] at h
  | [], [], _ :: _, _, _, h, _, _, _, _ => by simp [headsOk] at h
  | [], [], [], _ :: _, _, h, _, _, _, _ => by simp [headsOk] at h
  | _ :: _, [], _, _, _, h, _, _, _, _ => by simp [headsOk] at h
  | _ :: _, _ :: _, [], _, _, h, _, _, _, _ => by simp [headsOk] at h
  | _ :: _, _ :: _, _ :: _, [], _, h, _, _, _, _ => by simp [headsOk] at h

/-- **A program assembled from placed functions**: `placed` are functions of the program `p`, in order; their labelled
code with the jump tables' slots `slots` assembles to the functions `cfs`, padded to `2 ^ k` slots; and the slots hold
what the functions' `match`es fill, each function finding its own written, and the shared tables of `tables`. -/
structure PlacedProgram (p : List TracedFn) (placed : List Placed) (tables : Tables) (slots : Slots)
    (cfs : List CompiledFunction) (k : ℕ) : Prop where
  ids : placed.map (·.fn.id) = p.map (·.core.id)
  main : (p.map (·.core.id)).head? = some 1
  noJt : 0 ∉ p.map (·.core.id)
  nodup : (p.map (·.core.id)).Nodup
  loop : ((loopTable p)[(1 : FnId)]?).any (·.registered) = false
  fills : ∀ pf ∈ placed, FillsIn (slots.forFn pf.fn.id) (emitFn pf.fn).2.toList
  shared : SharedIn slots.vals tables
  functions : (assemble (placed.map fun pf => (emitFn pf.fn).1) slots).toFunctions = cfs
  size : (assemble (placed.map fun pf => (emitFn pf.fn).1) slots).size = 2 ^ k

/-- The functions of placed functions whose emissions are the compiled functions `cfs` (`ChainOut`). -/
theorem placedProgram_of_chainOut {p : List TracedFn} {placed : List Placed} {os : List FnOut}
    {cfJt : CompiledFunction} {cfs : List CompiledFunction} {loops : Loops} {l : Layout} {slots : Slots} {k : ℕ}
    (hout : ChainOut l slots.early placed p os (framesOf (tablesEnd os).len os) cfs)
    (hloops : loopTable p = loops)
    (hl : layoutInfo (infoOfOuts p os slots.early) (baseOf os) = l) (hchecks : progChecks p loops = true)
    (hos : os.length = p.length) (hcfs : cfs.length = p.length)
    (hslots : slotsOk os = true) (hvals : slotsOfOuts p os = slots.vals) (hseen : seenOk slots p os = true)
    (hne : (tablesEnd os).len ≠ 0)
    (hjt : cfJt = ⟨"", 0, slots.early, chunked (resolvedFn l 0 (jtOf (baseOf os) slots))⟩)
    (hsize : nextPow2 (slots.early + (os.map (·.size)).sum + 1) = 2 ^ k) (hk : k ≤ 128) :
    PlacedProgram p placed (tablesEnd os) slots (cfJt :: cfs) k := by
  set n := (tablesEnd os).len with hn
  simp only [progChecks, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_eq_eq_not, Bool.not_true] at hchecks
  obtain ⟨⟨⟨hmain, hjtn⟩, hdist⟩, hloopm⟩ := hchecks
  have hids : placed.map (·.fn.id) = p.map (·.core.id) := chainOut_names _ _ _ _ _ _ hout
  have hfills : fillsOf placed = fillsOfOuts p os := fillsOf_of_chainOut _ _ _ _ _ _ hout
  simp only [slotsOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hslots
  obtain ⟨hnd, hlt⟩ := hslots
  have hkeys : (fillsOfOuts p os).map (·.1) ++ (entriesL (tablesEnd os).shared).map (·.1) =
      slotKeys os := by
    rw [fillsOfOuts_keys p os hos, entriesL_keys]
    rfl
  have hhold : slotsHold slots.vals (fillsOf placed) (tablesEnd os).shared = true := by
    have := slotsHold_of_keys (t := tablesEnd os) (len := (tablesEnd os).len)
      (hkeys ▸ natsDistinct_nodup hnd) (hkeys ▸ hlt)
    rw [entries_eq, tableSlots_eq] at this
    rw [hfills, ← hvals]
    exact this
  simp only [seenOk, Bool.and_eq_true, Nat.ble_eq] at hseen
  have hseen' := seen_of_chainOut _ _ _ _ _ _ hout hseen.2
  suffices h : (assemble (placed.map fun pf => (emitFn pf.fn).1) slots).toFunctions = cfJt :: cfs ∧
      (assemble (placed.map fun pf => (emitFn pf.fn).1) slots).size = 2 ^ k from
    ⟨hids, hmain, by simpa using hjtn, namesDistinct_nodup hdist, by rw [hloops]; exact hloopm,
      fun pf hpf => FillsIn.forGroup (fun x hx => (slotsHold_spec hhold).1 x (List.mem_flatMap.mpr ⟨pf, hpf, hx⟩))
        (hseen' pf hpf), (slotsHold_spec hhold).2, h.1, h.2⟩
  -- the program's first function is `main`
  have hlenp := chainOut_length _ _ _ _ _ _ hout
  obtain ⟨pf0, pfs, rfl⟩ : ∃ pf0 pfs, placed = pf0 :: pfs := by
    cases placed with
    | nil =>
        cases p with
        | nil => simp at hmain
        | cons _ _ => simp at hlenp
    | cons pf0 pfs => exact ⟨pf0, pfs, rfl⟩
  obtain ⟨tf0, p', rfl⟩ : ∃ tf0 p', p = tf0 :: p' := by
    cases p with
    | nil => simp at hlenp
    | cons tf0 p' => exact ⟨tf0, p', rfl⟩
  obtain ⟨o0, os', rfl⟩ : ∃ o0 os', os = o0 :: os' := by
    cases os with
    | nil => simp at hos
    | cons o0 os' => exact ⟨o0, os', rfl⟩
  obtain ⟨cf0, cfs', rfl⟩ : ∃ cf0 cfs', cfs = cf0 :: cfs' := by
    cases cfs with
    | nil => simp at hcfs
    | cons cf0 cfs' => exact ⟨cf0, cfs', rfl⟩
  have hsz : slots.size = n := by
    rw [Slots.size, ← hvals]
    simp [slotsOfOuts, slotsFrom, hn]
  have hsne : slots.isEmpty = false := by
    rw [Slots.isEmpty, Array.isEmpty_eq_false_iff, ← Array.size_pos_iff]
    rw [Slots.size] at hsz
    omega
  have hout' := hout
  obtain ⟨⟨_, _, h3, _⟩, hrest⟩ := hout
  have hwt : withTables (List.map (fun pf => (emitFn pf.fn).1) (pf0 :: pfs)) slots =
      (jtOf (baseOf (o0 :: os')) slots ::
        List.zipWith (fun pf fr => { (emitFn pf.fn).1 with frameSize := fr }) (pf0 :: pfs)
          (framesOf n (o0 :: os')), baseOf (o0 :: os')) := by
    simp only [List.map_cons, withTables, hsne, Bool.false_eq_true, ↓reduceIte, framesOf,
      List.zipWith_cons_cons, baseOf, List.head?_cons, Option.map_some, Option.getD_some, h3]
    rw [chainOut_frames pfs p' os' _ cfs' _ hrest rfl, hsz]
  have hfr := chainOut_frames pfs p' os' _ cfs' _ hrest rfl
  have hnames : ((withTables (List.map (fun pf => (emitFn pf.fn).1) (pf0 :: pfs)) slots).1.map
      (·.id)) = 0 :: (tf0 :: p').map (·.core.id) := by
    rw [hwt]
    obtain ⟨h1, h2⟩ := List.cons_eq_cons.mp (chainOut_names _ _ _ _ _ _ hout')
    simp only [List.map_cons, jtOf, framesOf, List.zipWith_cons_cons, List.cons.injEq, true_and]
    refine ⟨h1, ?_⟩
    rw [← h2, hfr, List.map_map]
    rfl
  have hnd' : ((withTables (List.map (fun pf => (emitFn pf.fn).1) (pf0 :: pfs)) slots).1.map
      (·.id)).Nodup := by
    rw [hnames, List.nodup_cons]
    exact ⟨by simpa using hjtn, namesDistinct_nodup hdist⟩
  have hjsz : (jtOf (baseOf (o0 :: os')) slots).code.size = slots.early := by
    exact jtOf_size (hsz ▸ hseen.1)
  have htot : totalSize (withTables (List.map (fun pf => (emitFn pf.fn).1) (pf0 :: pfs)) slots).1 =
      slots.early + ((o0 :: os').map (·.size)).sum := by
    rw [hwt, totalSize_cons, chainOut_sizes _ _ _ _ _ _ hout', hjsz]
  have hsize' : (assemble (List.map (fun pf => (emitFn pf.fn).1) (pf0 :: pfs)) slots).size = 2 ^ k := by
    rw [assemble_def, assembleAt_size, layout_size, htot, hsize]
  refine ⟨?_, hsize'⟩
  rw [assemble_toFunctions _ _ hnd' (by rw [hsize']; exact Nat.pow_le_pow_right (by norm_num) hk)]
  have hinfo : (jtOf (baseOf (o0 :: os')) slots :: List.zipWith
      (fun pf fr => { (emitFn pf.fn).1 with frameSize := fr }) (pf0 :: pfs)
        (framesOf n (o0 :: os'))).map infoOf = infoOfOuts (tf0 :: p') (o0 :: os') slots.early := by
    rw [List.map_cons, chainOut_infoAt _ _ _ _ _ _ hout', infoOfOuts, infoOf, hjsz]
    simp only [jtOf, hsz, ← hn]
  rw [hwt]
  simp only
  rw [hinfo, hl]
  simp only [fnsFrom, Nat.zero_add, hjsz]
  rw [fnsFrom_of_chainOut _ _ _ _ _ _ hout', hjt]

/-- **A program assembled from placed functions given as data**, each function's emission checked (`Emitted.Ok`). -/
theorem placed_assembles {p : List TracedFn} {xs : List Emitted} {os : List FnOut} {cfJt : CompiledFunction}
    {cfs : List CompiledFunction} {loops : Loops} {l : Layout} {slots : Slots} {k : ℕ}
    (hok : ∀ x ∈ xs, x.Ok l) (hcfs : xs.map (·.cf) = cfs) (hfills : xs.map (·.fills) = os.map (·.fills))
    (hheads : headsOk slots.early (p.map (·.core.id)) os (framesOf (tablesEnd os).len os) xs = true)
    (hchunked : ∀ cf ∈ cfs, Core.chunked chunkSize cf.chunks cf.instructionCount = true)
    (hpos : ∀ cf ∈ cfs, 0 < cf.instructionCount)
    (hloops : loopTable p = loops) (hl : layoutInfo (infoOfOuts p os slots.early) (baseOf os) = l)
    (hchecks : progChecks p loops = true) (hos : os.length = p.length) (hlen : cfs.length = p.length)
    (hslots : slotsOk os = true) (hvals : slotsOfOuts p os = slots.vals) (hseen : seenOk slots p os = true)
    (hne : (tablesEnd os).len ≠ 0)
    (hjt : cfJt = ⟨"", 0, slots.early, chunked (resolvedFn l 0 (jtOf (baseOf os) slots))⟩)
    (hsize : nextPow2 (slots.early + (os.map (·.size)).sum + 1) = 2 ^ k) (hk : k ≤ 128) :
    PlacedProgram p (xs.map (·.pf)) (tablesEnd os) slots (cfJt :: cfs) k := by
  subst hcfs
  exact placedProgram_of_chainOut (chainOut_of_emitted xs p os _ _ hheads hfills hok
    (fun x hx => hchunked _ (List.mem_map_of_mem hx)) fun x hx => hpos _ (List.mem_map_of_mem hx))
    hloops hl hchecks hos hlen hslots hvals hseen hne hjt hsize hk


/-! ## What a proof about a run reads of it -/

namespace PlacedProgram

variable {p : List TracedFn} {placed : List Placed} {tables : Tables} {slots : Slots}
  {cfs : List CompiledFunction} {k : ℕ}

theorem length_eq (h : PlacedProgram p placed tables slots cfs k) : placed.length = p.length := by
  simpa using congrArg List.length h.ids

end PlacedProgram

end
end LeanVM.Compiler
