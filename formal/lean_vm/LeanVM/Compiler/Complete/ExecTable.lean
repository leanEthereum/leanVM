/-
  LeanVM.Compiler.Complete.ExecTable

  Piece B of the executor's completeness on the back end's programs: the assembled program
  decodes, and the executor's table of hints is the hoisted code's, resolved (`hint_table`).
-/

module

public import LeanVM.Compiler.Complete.ExecSpec

/-!
# The hint table

`hint_table : HintTableStmt`.

* Decoding: every instruction of the statement's program is one of the assembled code or the
  padding (`instructionAtPc_mem`), and `compileTraced` checked every frame offset of the code
  below `2^28` (`compileTraced_offsets`), which is what `Decodable` asks (`decodable_of_offsets`).
* Hints: `assembleAt` lists a function's hints at its instructions' pcs in increasing order
  (`hintsFrom`, `assembleAt_hints`); `Ctx.of` writes them into an array of empty lists, so the
  entry at a pc is the hints listed at it, or none (`fold_set_ne`, `fold_set_eq`). The hoisted
  functions have the code, names and frame sizes of the world's (`hoistFns_ops`), so the same
  layout (`layout_opsKey`): a function's hints sit at its entry `W.ent`, resolved at its frame
  size; the jump tables' `SET`s carry none.
-/

namespace LeanVM.Compiler.Complete

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest

@[expose] public section

/-! ## The pipeline -/

theorem compileTraced_parts {p : List TracedFn} {a : Assembled} (h : compileTraced p = .ok a) :
    ∃ r fns, lowerPlaced (withConstTable p) = .ok r ∧
      hoistFns (sigTable (withConstTable p)) (r.1.map (·.fn)) = .ok fns ∧ a = assemble fns r.2 := by
  unfold compileTraced at h
  split at h
  · cases h
  · next r hl =>
    split at h
    · cases h
    · next fns hf =>
      split at h
      · cases h
      · exact ⟨r, fns, hl, hf, (checkCode_ok h).1⟩

theorem lowerPlaced_ok {p : List TracedFn} {r : List Placed × Array KVal}
    (h : lowerPlaced p = .ok r) : ∃ t, placeProgram p = .ok (r.1, t) := by
  unfold lowerPlaced at h
  split at h
  · cases h
  · split at h
    · cases h
    · next fns tables hp =>
      refine ⟨tables, ?_⟩
      have e : fns = r.1 := by
        revert h
        dsimp only
        split
        · intro h; cases h
        · intro h; cases h; rfl
      rw [← e]
      exact hp

theorem hoistFns_mem {sigs : FMap (ℕ × ℕ)} :
    ∀ {pfs : List PFn} {fns : List Lowered}, hoistFns sigs pfs = .ok fns → ∀ pf ∈ pfs,
      ∃ l ∈ fns, hoistFn (((sigs[pf.id]?).map (·.1)).getD 0) pf = .ok l
  | [], _, _, _, hpf => absurd hpf (by simp)
  | q :: pfs, fns, h, pf, hpf => by
      unfold hoistFns at h
      split at h
      · cases h
      · next l hl =>
        split at h
        · cases h
        · next ls hls =>
          cases h
          rcases List.mem_cons.mp hpf with rfl | hpf
          · exact ⟨l, by simp, hl⟩
          · obtain ⟨l', hl', h'⟩ := hoistFns_mem hls pf hpf
            exact ⟨l', by simp [hl'], h'⟩

/-! ## Layout of functions with the same code -/

theorem opsKey_with {m m' : Lowered} (h : opsKey m = opsKey m') (S : ℕ) :
    opsKey { m with frameSize := S } = opsKey { m' with frameSize := S } := by
  simp only [opsKey, Prod.mk.injEq] at h ⊢
  exact ⟨h.1, h.2.1, h.2.2.1, trivial⟩

theorem withTables_opsKey {fs gs : List Lowered} (h : fs.map opsKey = gs.map opsKey)
    (slots : Array KVal) :
    (withTables fs slots).1.map opsKey = (withTables gs slots).1.map opsKey ∧
      (withTables fs slots).2 = (withTables gs slots).2 := by
  cases fs with
  | nil =>
    cases gs with
    | nil => exact ⟨rfl, rfl⟩
    | cons _ _ => simp at h
  | cons m ms =>
    cases gs with
    | nil => simp at h
    | cons m' ms' =>
      simp only [List.map_cons, List.cons.injEq] at h
      obtain ⟨h1, h2⟩ := h
      have hfr : m.frameSize = m'.frameSize := congrArg (·.2.2.2) h1
      dsimp only [withTables]
      split
      · exact ⟨by simp only [List.map_cons, h1, h2], hfr⟩
      · refine ⟨?_, hfr⟩
        simp only [List.map_cons, List.cons.injEq]
        refine ⟨by rw [hfr], by rw [hfr]; exact opsKey_with h1 _, h2⟩

theorem foldl_layoutStep_opsKey : ∀ {fs gs : List Lowered}, fs.map opsKey = gs.map opsKey →
    ∀ x, fs.foldl layoutStep x = gs.foldl layoutStep x
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | f :: fs, g :: gs, h, x => by
      simp only [List.map_cons, List.cons.injEq] at h
      have hs : layoutStep x f = layoutStep x g := by
        have h1 := h.1
        simp only [opsKey, Prod.mk.injEq] at h1
        obtain ⟨hn, -, hc, hfr⟩ := h1
        have hsz : f.code.size = g.code.size := by simpa using congrArg Array.size hc
        simp only [layoutStep, hn, hfr, hsz]
      rw [List.foldl_cons, List.foldl_cons, hs, foldl_layoutStep_opsKey h.2]

theorem layout_opsKey {fs gs : List Lowered} (h : fs.map opsKey = gs.map opsKey) (tb : ℕ) :
    layout fs tb = layout gs tb := by
  rw [layout_eq, layout_eq, foldl_layoutStep_opsKey h]

theorem names_of_opsKey {fs gs : List Lowered} (h : fs.map opsKey = gs.map opsKey) :
    fs.map (·.id) = gs.map (·.id) := by
  have e : ∀ l : List Lowered, l.map (·.id) = (l.map opsKey).map (·.1) := fun l => by
    rw [List.map_map]; rfl
  rw [e, h, ← e]

/-- A function of the lowered program is one of the laid out program, its frame aside. -/
theorem withTables_mem {fns : List Lowered} (slots : Array KVal) {l : Lowered} (hl : l ∈ fns) :
    ∃ S, (⟨l.id, l.name, l.code, S⟩ : Lowered) ∈ (withTables fns slots).1 := by
  cases fns with
  | nil => simp at hl
  | cons m rest =>
    dsimp only [withTables]
    split
    · exact ⟨l.frameSize, hl⟩
    · rcases List.mem_cons.mp hl with rfl | h
      · exact ⟨l.frameSize + slots.size, by simp⟩
      · exact ⟨l.frameSize, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)⟩

/-! ## Decoding -/

theorem led_mem {α : Type} : ∀ (l : List α) (n : ℕ) (d : α),
    listElementOrDefault l n d ∈ l ∨ listElementOrDefault l n d = d
  | [], _, _ => .inr rfl
  | _ :: _, 0, _ => .inl (by simp [listElementOrDefault])
  | x :: as, n + 1, d => by
      rcases led_mem as n d with h | h
      · exact .inl (List.mem_cons_of_mem x h)
      · exact .inr h

/-- An instruction of the functions is one of their chunks' or the padding. -/
theorem instructionAtPc_mem (S : List OffsetInstruction) : ∀ (fs : List CompiledFunction),
    (∀ f ∈ fs, ∀ c ∈ f.chunks, ∀ x ∈ c, x ∈ S) → ∀ pc,
      instructionAtPc fs pc ∈ S ∨ instructionAtPc fs pc = .padding
  | [], _, _ => .inr rfl
  | f :: fs, h, pc => by
      unfold instructionAtPc
      split
      · unfold CompiledFunction.instructionAt
        rcases led_mem f.chunks ((pc - f.entryPc) / chunkSize) [] with hc | hc
        · rcases led_mem (listElementOrDefault f.chunks ((pc - f.entryPc) / chunkSize) [])
              ((pc - f.entryPc) % chunkSize) .padding with hx | hx
          · exact .inl (h f (by simp) _ hc _ hx)
          · exact .inr hx
        · rw [hc]
          exact .inr rfl
      · exact instructionAtPc_mem S fs (fun f' hf' => h f' (List.mem_cons_of_mem _ hf')) pc

/-- Every instruction of the statement's program of an assembled program is one of its code or
the padding. -/
theorem program_mem (a : Assembled) {logSize : ℕ} (hl : logSize ≤ maxLogBytecode)
    (i : Fin (2 ^ logSize)) :
    ∃ x, (x ∈ a.code.toList ∨ x = .padding) ∧
      (a.program logSize hl).instructions i = x.toLeanIsaInstruction := by
  refine ⟨instructionAtPc a.toFunctions i, instructionAtPc_mem _ _ ?_ i, rfl⟩
  intro f hf c hc x hx
  rw [toFunctions_eq, List.mem_map] at hf
  obtain ⟨r, -, rfl⟩ := hf
  have hflat := (chunked_ok (a.code.extract r.2.1 (r.2.1 + r.2.2)).toList).2
  have hx' : x ∈ (a.code.extract r.2.1 (r.2.1 + r.2.2)).toList := by
    rw [← hflat]
    exact List.mem_flatten.mpr ⟨c, hc, hx⟩
  rw [Array.toList_extract, List.extract_eq_take_drop] at hx'
  exact List.mem_of_mem_drop (List.mem_of_mem_take hx')

theorem two_pow_28 : (2 : ℕ) ^ 28 = 268435456 := by norm_num

/-- **An instruction whose frame offsets are below `2^28` decodes.** -/
theorem decodable_of_offsets {ins : OffsetInstruction} (h : offsetsOkB ins = true) :
    LeanVM.Prover.Exec.Decodable ins.toLeanIsaInstruction := by
  cases ins with
  | xor a b c =>
    simp only [offsetsOkB, decide_eq_true_eq] at h
    dsimp only [OffsetInstruction.toLeanIsaInstruction, LeanVM.Prover.Exec.Decodable,
      LeanVM.Prover.Exec.IsOff]
    exact ⟨⟨a, h.1, rfl⟩, ⟨b, h.2.1, rfl⟩, ⟨c, h.2.2, rfl⟩⟩
  | mul a b c =>
    simp only [offsetsOkB, decide_eq_true_eq] at h
    dsimp only [OffsetInstruction.toLeanIsaInstruction, LeanVM.Prover.Exec.Decodable,
      LeanVM.Prover.Exec.IsOff]
    exact ⟨⟨a, h.1, rfl⟩, ⟨b, h.2.1, rfl⟩, ⟨c, h.2.2, rfl⟩⟩
  | set o k0 k1 =>
    simp only [offsetsOkB, decide_eq_true_eq] at h
    dsimp only [OffsetInstruction.toLeanIsaInstruction, LeanVM.Prover.Exec.Decodable,
      LeanVM.Prover.Exec.IsOff]
    exact ⟨o, h, rfl⟩
  | deref a b c mode =>
    simp only [offsetsOkB, decide_eq_true_eq] at h
    dsimp only [OffsetInstruction.toLeanIsaInstruction, LeanVM.Prover.Exec.Decodable,
      LeanVM.Prover.Exec.IsOff]
    exact ⟨⟨a, h.1, rfl⟩, ⟨b, h.2.1, rfl⟩, ⟨c, h.2.2, rfl⟩⟩
  | jump a b c =>
    simp only [offsetsOkB, decide_eq_true_eq] at h
    dsimp only [OffsetInstruction.toLeanIsaInstruction, LeanVM.Prover.Exec.Decodable,
      LeanVM.Prover.Exec.IsOff]
    exact ⟨⟨a, h.1, rfl⟩, ⟨b, h.2.1, rfl⟩, ⟨c, h.2.2, rfl⟩⟩
  | keccak m0 m1 m2 m3 tail b8 cap out inOdd outOdd outCells =>
    simp only [offsetsOkB, decide_eq_true_eq] at h
    obtain ⟨h0, h1, h2, h3, ht, hb, hc, ho⟩ := h
    rw [two_pow_28] at h0 h1 h2 h3 ht hb hc ho
    dsimp only [OffsetInstruction.toLeanIsaInstruction, LeanVM.Prover.Exec.Decodable,
      LeanVM.Prover.Exec.IsOff]
    rw [two_pow_28]
    refine ⟨fun ⟨c, hc13⟩ => ?_, ⟨out, ho, rfl⟩⟩
    unfold keccakInputCellOffset
    by_cases h4 : c < 4
    · rw [dite_eq_left h4]
      interval_cases c
      · exact ⟨m0, h0, rfl⟩
      · exact ⟨m1, h1, rfl⟩
      · exact ⟨m2, h2, rfl⟩
      · exact ⟨m3, h3, rfl⟩
    · rw [dite_eq_right h4]
      by_cases h8 : c < 8
      · rw [ite_eq_left h8]
        exact ⟨c - 4 + tail, by omega, by rw [pow_add]⟩
      · rw [ite_eq_right h8]
        by_cases h9 : c = 8
        · rw [ite_eq_left h9]
          exact ⟨b8, hb, rfl⟩
        · rw [ite_eq_right h9]
          exact ⟨c - 9 + cap, by omega, by rw [pow_add]⟩

/-- **The program `compileTraced` assembles decodes**, at any size. -/
theorem compileTraced_decodable {p : List TracedFn} {a : Assembled} (h : compileTraced p = .ok a)
    {logSize : ℕ} (hl : logSize ≤ maxLogBytecode) (i : Fin (2 ^ logSize)) :
    LeanVM.Prover.Exec.Decodable ((a.program logSize hl).instructions i) := by
  obtain ⟨x, hx, he⟩ := program_mem a hl i
  rw [he]
  apply decodable_of_offsets
  rcases hx with hx | rfl
  · exact Array.all_eq_true_iff_forall_mem.mp (compileTraced_offsets h) x (Array.mem_toList_iff.mp hx)
  · rfl

/-! ## The assembled hints -/

/-- The hints of the instructions `is` of a function of frame size `S`, from pc `pc`, resolved at
`l`, as `assembleAt` lists them: one entry per instruction with hints. -/
def insHints (l : Layout) (S : ℕ) : List LInstr → ℕ → List (ℕ × List RHint)
  | [], _ => []
  | ins :: is, pc =>
      (if ins.hints.isEmpty then [] else [(pc, ins.hints.map (resolveHint l S))]) ++
        insHints l S is (pc + 1)

/-- The hints of the functions `fns` laid out from pc `pc`. -/
def hintsFrom (l : Layout) : List Lowered → ℕ → List (ℕ × List RHint)
  | [], _ => []
  | f :: fs, pc => insHints l f.frameSize f.code.toList pc ++ hintsFrom l fs (pc + f.code.size)

theorem inner_fold_hints (l : Layout) (pc0 S : ℕ) : ∀ (is : List LInstr)
    (code : Array OffsetInstruction) (hints : Array (Nat × List RHint)),
    (is.foldl (fun (y : Array OffsetInstruction × Array (Nat × List RHint)) ins =>
      (y.1.push (resolveOp l pc0 S ins.op),
        if ins.hints.isEmpty then y.2 else y.2.push (y.1.size, ins.hints.map (resolveHint l S))))
      (code, hints)).2.toList = hints.toList ++ insHints l S is code.size
  | [], _, _ => by simp [insHints]
  | i :: is, code, hints => by
      rw [List.foldl_cons, inner_fold_hints l pc0 S is]
      by_cases hi : i.hints.isEmpty <;> simp [insHints, hi]

theorem asmStep_hints (l : Layout)
    (x : Array OffsetInstruction × Array (Nat × List RHint) × Array (String × Nat × Nat))
    (f : Lowered) :
    (asmStep l x f).2.1.toList = x.2.1.toList ++ insHints l f.frameSize f.code.toList x.1.size := by
  simp only [asmStep]
  rw [← Array.foldl_toList]
  exact inner_fold_hints l _ _ _ _ _

theorem asm_fold_hints (l : Layout) : ∀ (fns : List Lowered)
    (x : Array OffsetInstruction × Array (Nat × List RHint) × Array (String × Nat × Nat)),
    (fns.foldl (asmStep l) x).2.1.toList = x.2.1.toList ++ hintsFrom l fns x.1.size
  | [], x => by simp [hintsFrom]
  | f :: fs, x => by
      have hsz : (asmStep l x f).1.size = x.1.size + f.code.size := by
        rw [← Array.length_toList, asmStep_code]
        simp [resolvedFn_length]
      rw [List.foldl_cons, asm_fold_hints l fs (asmStep l x f), asmStep_hints, hsz]
      simp [hintsFrom]

theorem assembleAt_hints (l : Layout) (size : ℕ) (fns : List Lowered) :
    (assembleAt l size fns).hints.toList = hintsFrom l fns 0 := by
  rw [assembleAt_eq]
  simpa using asm_fold_hints l fns (#[], #[], #[])

theorem insHints_keys (l : Layout) (S : ℕ) : ∀ (is : List LInstr) (pc : ℕ),
    ∀ q ∈ insHints l S is pc, pc ≤ q.1 ∧ q.1 < pc + is.length
  | [], _, q, h => by simp [insHints] at h
  | i :: is, pc, q, h => by
      simp only [insHints, List.mem_append] at h
      rcases h with h | h
      · split at h
        · simp at h
        · simp only [List.mem_singleton] at h
          subst h
          simp
      · have := insHints_keys l S is (pc + 1) q h
        simp only [List.length_cons]
        omega

theorem hintsFrom_keys (l : Layout) : ∀ (fs : List Lowered) (pc : ℕ),
    ∀ q ∈ hintsFrom l fs pc, pc ≤ q.1 ∧ q.1 < pc + totalSize fs
  | [], _, q, h => by simp [hintsFrom] at h
  | f :: fs, pc, q, h => by
      simp only [hintsFrom, List.mem_append] at h
      rw [totalSize_cons]
      rcases h with h | h
      · have := insHints_keys l f.frameSize f.code.toList pc q h
        rw [Array.length_toList] at this
        omega
      · have := hintsFrom_keys l fs (pc + f.code.size) q h
        omega

theorem hintsFrom_append (l : Layout) : ∀ (a b : List Lowered) (pc : ℕ),
    hintsFrom l (a ++ b) pc = hintsFrom l a pc ++ hintsFrom l b (pc + totalSize a)
  | [], b, pc => by simp [hintsFrom]
  | f :: fs, b, pc => by
      simp [hintsFrom, hintsFrom_append l fs b, Nat.add_assoc]

/-- The hints at instruction `i` of a function: those before at lower pcs, those after at
higher. -/
theorem insHints_at (l : Layout) (S : ℕ) : ∀ (is : List LInstr) (pc i : ℕ) (hi : i < is.length),
    ∃ A B, insHints l S is pc =
        A ++ (if is[i].hints.isEmpty then [] else [(pc + i, is[i].hints.map (resolveHint l S))]) ++
          B ∧
      (∀ q ∈ A, q.1 < pc + i) ∧ (∀ q ∈ B, pc + i < q.1)
  | [], _, _, hi => absurd hi (by simp)
  | ins :: is, pc, 0, _ =>
      ⟨[], insHints l S is (pc + 1), by simp [insHints], by simp, fun q hq => by
        have := insHints_keys l S is (pc + 1) q hq
        omega⟩
  | ins :: is, pc, i + 1, hi => by
      obtain ⟨A, B, h, hA, hB⟩ := insHints_at l S is (pc + 1) i (by simpa using hi)
      refine ⟨(if ins.hints.isEmpty then [] else [(pc, ins.hints.map (resolveHint l S))]) ++ A, B,
        ?_, ?_, fun q hq => by have := hB q hq; omega⟩
      · rw [show pc + (i + 1) = pc + 1 + i by omega]
        simp [insHints, h]
      · intro q hq
        simp only [List.mem_append] at hq
        rcases hq with hq | hq
        · split at hq
          · simp at hq
          · simp only [List.mem_singleton] at hq
            subst hq
            simp
        · have := hA q hq
          omega

theorem insHints_nil (l : Layout) (S : ℕ) : ∀ (is : List LInstr) (pc : ℕ),
    (∀ ins ∈ is, ins.hints = []) → insHints l S is pc = []
  | [], _, _ => rfl
  | ins :: is, pc, h => by
      have h0 : ins.hints = [] := h ins (by simp)
      simp [insHints, h0, insHints_nil l S is (pc + 1) fun x hx => h x (by simp [hx])]

/-! ## The executor's table -/

section Table

variable {β : Type} (F : Array β → ℕ × β → Array β)
  (hF : ∀ A p h, F A (p, h) = A.setIfInBounds p h)
include hF

theorem fold_set_size : ∀ (hs : List (ℕ × β)) (A : Array β), (hs.foldl F A).size = A.size
  | [], _ => rfl
  | (p, h) :: hs, A => by
      rw [List.foldl_cons, fold_set_size hs, hF, Array.size_setIfInBounds]

theorem fold_set_ne (q : ℕ) : ∀ (hs : List (ℕ × β)) (A : Array β), (∀ x ∈ hs, x.1 ≠ q) →
    (hs.foldl F A)[q]? = A[q]?
  | [], _, _ => rfl
  | (p, h) :: hs, A, hne => by
      rw [List.foldl_cons, fold_set_ne q hs _ (fun x hx => hne x (by simp [hx])), hF,
        Array.getElem?_setIfInBounds_ne (hne (p, h) (by simp))]

theorem fold_set_eq {q : ℕ} {h : β} {pre post : List (ℕ × β)} (A : Array β) (hq : q < A.size)
    (hpost : ∀ x ∈ post, x.1 ≠ q) : ((pre ++ (q, h) :: post).foldl F A)[q]? = some h := by
  rw [List.foldl_append, List.foldl_cons, fold_set_ne F hF q post _ hpost, hF,
    Array.getElem?_setIfInBounds_self_of_lt (by rw [fold_set_size F hF]; exact hq)]

end Table

theorem ctx_hints {prog : LeanIsaProgram} {adv : LeanVM.Prover.Exec.Advice}
    {C : LeanVM.Prover.Exec.Ctx} (h : LeanVM.Prover.Exec.Ctx.of prog adv = .ok C) :
    ∃ F : Array (List XHint) → ℕ × List XHint → Array (List XHint),
      (∀ A p h, F A (p, h) = A.setIfInBounds p h) ∧
        C.hints = adv.hints.foldl F (Array.replicate (2 ^ prog.logSize) []) := by
  simp only [LeanVM.Prover.Exec.Ctx.of, LeanVM.Prover.Exec.bind_ok, LeanVM.Prover.Exec.pure_ok]
    at h
  obtain ⟨ops, -, rfl⟩ := h
  refine ⟨_, ?_, rfl⟩
  intro A p h
  rfl

/-- The executor's hint, mapped over an assembled entry. -/
def xEntry (q : ℕ × List RHint) : ℕ × List XHint := (q.1, q.2.map execHint)

/-- **The executor's table at a pc** of the hints `A ++ M ++ B`, the keys of `A` and `B` not that
pc: the hints of `M`'s entry at it, if any, else none. -/
theorem table_at {F : Array (List XHint) → ℕ × List XHint → Array (List XHint)}
    (hF : ∀ A p h, F A (p, h) = A.setIfInBounds p h) {n q : ℕ} (hq : q < n)
    {A B : List (ℕ × List RHint)} (hA : ∀ x ∈ A, x.1 ≠ q) (hB : ∀ x ∈ B, x.1 ≠ q)
    (c : Bool) (hs : List RHint) :
    (((A ++ (if c then [] else [(q, hs)]) ++ B).map xEntry).foldl F
      (Array.replicate n []))[q]? = some (if c then [] else hs.map execHint) := by
  have hA' : ∀ x ∈ A.map xEntry, x.1 ≠ q := by
    simp only [List.mem_map]
    rintro _ ⟨x, hx, rfl⟩
    exact hA x hx
  have hB' : ∀ x ∈ B.map xEntry, x.1 ≠ q := by
    simp only [List.mem_map]
    rintro _ ⟨x, hx, rfl⟩
    exact hB x hx
  cases c with
  | true =>
    simp only [↓reduceIte, List.append_nil, List.map_append]
    rw [fold_set_ne F hF q _ _ (by
      intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact hA' x hx
      · exact hB' x hx), Array.getElem?_replicate, ite_eq_left hq]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, List.map_append, List.map_cons,
      List.append_assoc, List.cons_append, List.nil_append]
    exact fold_set_eq F hF _ (by simpa using hq) hB'

/-! ## The theorem -/

/-- **B. The hint table.** -/
theorem hint_table : HintTableStmt := by
  intro p a hp κ₀ W hWp hW hs
  refine ⟨compileTraced_decodable hp W.hl, ?_⟩
  obtain ⟨r, fns', hlp, hho, ha⟩ := compileTraced_parts hp
  rw [← hWp] at hlp hho
  have hl := (compileChecked_ok hW).1
  have hlr : lowerProgram W.p = .ok (r.1.map fun pf => (emitFn pf.fn).1, r.2) := by
    rw [lowerProgram_eq, hlp]
    rfl
  rw [hl] at hlr
  obtain ⟨hfns, hslots⟩ := Prod.mk.inj (Except.ok.inj hlr)
  obtain ⟨t, hpp⟩ := lowerPlaced_ok hlp
  have hplaced : W.placed = r.1 := by simp [World.placed, hpp]
  have hko : fns'.map opsKey = W.fns.map opsKey := by
    rw [hoistFns_ops hho, hfns, List.map_map, List.map_map]
    rfl
  have hwt := withTables_opsKey hko W.slots
  rw [← hslots] at ha
  -- the laid out hoisted functions
  generalize hHs : (withTables fns' W.slots).1 = Hs at hwt
  have hlay : layout Hs (withTables fns' W.slots).2 = layout (withTables W.fns W.slots).1
      (withTables W.fns W.slots).2 := by
    rw [layout_opsKey hwt.1, hwt.2]
  have hWl : W.layout = (layout Hs (withTables fns' W.slots).2).1 := by
    rw [hlay]; rfl
  have hasm : a = assembleAt (layout Hs (withTables fns' W.slots).2).1
      (layout Hs (withTables fns' W.slots).2).2 Hs := by
    rw [ha, assemble_def, hHs]
  have hWc : W.Compiled := ⟨hl, by rw [← (compileTraced_program hp hWp hl).1]; exact hs⟩
  have hnd : (Hs.map (·.id)).Nodup := by
    rw [names_of_opsKey hwt.1]
    exact World.nodup hWc
  have hgt : totalSize Hs < 2 ^ W.logSize := by
    have := assemble_size_gt fns' W.slots
    rw [hHs, ← ha, hs] at this
    exact this
  -- the advice's hints
  intro streams C hC
  obtain ⟨F, hF, hCh⟩ := ctx_hints hC
  have hadv : (advOf a streams).hints = (hintsFrom (layout Hs (withTables fns' W.slots).2).1 Hs 0).map
      xEntry := by
    rw [← assembleAt_hints _ (layout Hs (withTables fns' W.slots).2).2, ← hasm]
    rfl
  generalize hLd : (layout Hs (withTables fns' W.slots).2).1 = L at hWl hadv
  have hlog : (a.program W.logSize W.hl).logSize = W.logSize := rfl
  rw [hadv, hlog] at hCh
  rw [hCh]
  refine ⟨fun i hi => ?_, fun tf htf pf hpa => ?_⟩
  · -- the jump tables' `SET`s
    have hne : fns' ≠ [] := by
      intro h0
      have hp0 := (placeProgram_ok hpp).1
      have hn := (placed_names hWc).1
      rw [hplaced] at hn
      have hr : r.1 = [] := by
        have := congrArg List.length hko
        rw [h0, hfns] at this
        simpa [eq_comm] using this
      rw [hr] at hn
      rw [← hn] at hp0
      simp at hp0
    obtain ⟨m, rest, rfl⟩ := List.exists_cons_of_ne_nil hne
    have hsne : W.slots.isEmpty = false := by
      cases h : W.slots.isEmpty
      · rfl
      · simp only [Array.isEmpty_iff] at h
        simp [h] at hi
    have hle := slots_le_total W.slots hne
    rw [hHs, hsne] at hle
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hle
    have hsplit : ∃ jt : Lowered,
        Hs = jt :: { m with frameSize := m.frameSize + W.slots.size } :: rest ∧
          jt.code.size = W.slots.size ∧ ∀ ins ∈ jt.code.toList, ins.hints = [] := by
      rw [← hHs]
      dsimp only [withTables]
      simp only [hsne, Bool.false_eq_true, ↓reduceIte]
      refine ⟨_, rfl, by simp, ?_⟩
      intro ins hins
      simp only [Array.toList_map, List.mem_map] at hins
      obtain ⟨⟨k, j⟩, -, rfl⟩ := hins
      rfl
    obtain ⟨jt, hsp, hjs, hjh⟩ := hsplit
    rw [hsp, hintsFrom, insHints_nil _ _ _ _ hjh, List.nil_append, Nat.zero_add]
    rw [fold_set_ne F hF i _ _ (by
      intro x hx
      rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
      have := (hintsFrom_keys L _ _ y hy).1
      rw [hjs] at this
      exact Nat.ne_of_gt (Nat.lt_of_lt_of_le hi this)), Array.getElem?_replicate,
      ite_eq_left (by omega)]
  · -- a function's instructions
    obtain ⟨hpm, hpn⟩ := hpa
    rw [hplaced] at hpm
    obtain ⟨l, hlm, hlh⟩ := hoistFns_mem hho pf.fn (List.mem_map_of_mem hpm)
    rw [hpn] at hlh
    refine ⟨l, hlh, fun i hi => ?_⟩
    have hln : l.id = tf.core.id := by
      rw [← hpn]
      exact congrArg (·.1) (hoistFn_ops hlh)
    obtain ⟨S, hSm⟩ := withTables_mem W.slots hlm
    rw [hHs] at hSm
    obtain ⟨preH, postH, hsp⟩ := List.append_of_mem hSm
    have hent := layout_entry (withTables fns' W.slots).2 hnd hsp
    have hfr := layout_frame (withTables fns' W.slots).2 hnd hsp
    rw [hLd] at hent hfr
    dsimp only at hent hfr
    have hWent : W.ent tf.core.id = totalSize preH := by
      rw [World.ent, hWl, KMap.getD_eq_getD_getElem?, ← hln, hent]
      rfl
    have hWfr : W.layout.frame.getD tf.core.id 0 = S := by
      rw [hWl, KMap.getD_eq_getD_getElem?, ← hln, hfr]
      rfl
    rw [hWent, hWfr, ← hWl]
    have hi' : i < l.code.toList.length := by simpa using hi
    obtain ⟨A, B, hAB, hA, hB⟩ := insHints_at W.layout S l.code.toList (totalSize preH) i hi'
    have hfromH : hintsFrom W.layout Hs 0 =
        (hintsFrom W.layout preH 0 ++ A) ++
          (if l.code.toList[i].hints.isEmpty then []
            else [(totalSize preH + i, l.code.toList[i].hints.map (resolveHint W.layout S))]) ++
          (B ++ hintsFrom W.layout postH (totalSize preH + l.code.size)) := by
      rw [hsp, hintsFrom_append, Nat.zero_add]
      show hintsFrom W.layout preH 0 ++ (insHints W.layout S l.code.toList (totalSize preH) ++
        hintsFrom W.layout postH (totalSize preH + l.code.size)) = _
      rw [hAB]
      simp only [List.append_assoc]
    have hlt : totalSize preH + i < 2 ^ W.logSize := by
      have : totalSize preH + l.code.size ≤ totalSize Hs := by
        rw [hsp]
        simp
      omega
    rw [hfromH, table_at hF hlt (A := hintsFrom W.layout preH 0 ++ A)
      (B := B ++ hintsFrom W.layout postH (totalSize preH + l.code.size)) ?_ ?_]
    · have e : l.code.toList[i] = l.code[i] := by simp
      rw [e]
      cases hE : l.code[i].hints.isEmpty
      · simp [List.map_map, Function.comp_def]
      · rw [List.isEmpty_iff] at hE
        simp [hE]
    · intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · have := (hintsFrom_keys W.layout preH 0 x hx).2
        omega
      · have := hA x hx
        omega
    · intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · have := hB x hx
        omega
      · have := (hintsFrom_keys W.layout postH _ x hx).1
        omega

end
end LeanVM.Compiler.Complete
