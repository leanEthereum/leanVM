module

public import LeanVM.Prover.ExecuteOp
public import LeanVM.Prover.ExecuteStream
import Mathlib.Data.List.Forall2

/-!
# The executor's `KECCAK`

`keccak_ok` takes a successful `KECCAK` step apart, and `keccak_spec` makes it a step of the ISA:
on a final memory extending the state after it, the step reads the cells the executor read, forms
the same input with the hinted value it took, and reads back the output cells it wrote.
-/

namespace LeanVM.Prover.Exec

open LeanVM.Parameters LeanVM.Semantics

@[expose] public section

theorem exMapM_ok {ε α β : Type} (f : α → Except ε β) :
    ∀ (l : List α) (l' : List β), l.mapM f = .ok l' → List.Forall₂ (fun a b ↦ f a = .ok b) l l'
  | [], l', h => by simp only [List.mapM_nil, pure_ok] at h; subst h; exact .nil
  | a :: l, l', h => by
    simp only [List.mapM_cons, bind_ok, pure_ok] at h
    obtain ⟨b, hb, bs, hbs, rfl⟩ := h
    exact .cons hb (exMapM_ok f l bs hbs)

theorem forall₂_getElem {α β : Type} {R : α → β → Prop} {l₁ : List α} {l₂ : List β}
    (h : List.Forall₂ R l₁ l₂) {i : ℕ} (h₁ : i < l₁.length) (h₂ : i < l₂.length) :
    R l₁[i] l₂[i] := by
  have := (List.forall₂_iff_get.mp h).2 i h₁ h₂
  simp only [List.get_eq_getElem] at this
  exact this

/-- A relation over `finRange n` holds at each index's entry. -/
theorem forall₂_finRange {n : ℕ} {β : Type} {R : Fin n → β → Prop} {l : List β}
    (h : List.Forall₂ R (List.finRange n) l) (d : β) (c : Fin n) : R c (l.getD c.val d) := by
  have hl : l.length = n := by rw [← h.length_eq, List.length_finRange]
  have := forall₂_getElem h (i := c.val) (by simp) (by omega)
  simp only [List.getElem_finRange, Fin.cast_mk] at this
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
  exact this

/-- A list related entry by entry to the images of `l` is their list. -/
theorem forall₂_eq_map {α β : Type} {f : α → β} :
    ∀ {l : List α} {l' : List β}, List.Forall₂ (fun a b ↦ b = f a) l l' → l' = l.map f
  | _, _, .nil => rfl
  | _, _, .cons h t => by rw [List.map_cons, h, forall₂_eq_map t]

theorem guard_some {p : Prop} [Decidable p] (hp : p) : guard p = some () := by
  simp [guard, hp]

/-- A `KECCAK`'s cell `c`, at `fp`. -/
def kCell (fp : ℕ) (ins : Array ℕ) (c : Fin 13) : ℕ := fp + ins.getD c.val 0

/-- The cells a `KECCAK` at `fp` reads: those its flags do not leave unread. -/
def kReads (fp : ℕ) (ins : Array ℕ) (f : KeccakFlags) : List ℕ :=
  ((List.finRange 13).filter fun c ↦ !f.unread c).map (kCell fp ins)

/-- The hinted value a `KECCAK` with the flags `f` reads from the entry `free`, the last one
hinted: none if there is none or it sets a bit past the value (`hintedValue`). -/
def kHint (f : KeccakFlags) (free : Option (E × E)) : Option (Vector UInt8 18) :=
  free.bind fun e ↦ hintedValue e.1 e.2 (if f.enc then 4 else 18)

/-- The hinted value a `KECCAK` with the flags `f` takes, `free` the last entry hinted: zeros for a
step that takes none. -/
def kFree (f : KeccakFlags) (free : Option (E × E)) : Vector UInt8 18 :=
  if f.free then (kHint f free).getD (Vector.replicate 18 0) else Vector.replicate 18 0

/-- An entry gives a hinted value of `n` bytes exactly when its bytes past the first `n` are zero. -/
theorem hintedValue_isSome {a b : E} {n : ℕ} :
    (hintedValue a b n).isSome = true ↔ ∀ x ∈ (a.toBytes ++ b.toBytes).drop n, x = 0 := by
  simp only [hintedValue]
  split <;> rename_i h <;> simpa using h

/-- A `KECCAK`'s output, from its cells' words, its immediate and flags and its hinted value `v`;
`none` where `keccakInput`'s guards fail. -/
def kOutput (cells : Fin 13 → E) (imm : K) (f : KeccakFlags) (v : Vector UInt8 18) :
    Option KeccakState :=
  (keccakInput f cells imm v.toList).map keccakF1600

/-- A step that takes no hinted value forms its input without one. -/
theorem keccakInput_of_not_free {f : KeccakFlags} (hf : f.free = false) (cells : Fin 13 → E)
    (imm : K) (v w : List UInt8) : keccakInput f cells imm v = keccakInput f cells imm w := by
  simp only [KeccakFlagBits.free, Bool.or_eq_false_iff] at hf
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hf
  simp [keccakInput, h1, h2, h3, h4, h5]

/-- The cells a `KECCAK` at `fp` writes its output to, with their words, `m` the memory it runs
on: under `st` the thirteen cells of its state, under a stream write its two cells, otherwise
the first and second output cells its flags ask. -/
def kWrites (m : Mem) (fp out : ℕ) (f : KeccakFlags) (output : KeccakState) : List (ℕ × E) :=
  if f.st then (List.finRange 13).map fun c ↦ (fp + (out + c.val), cellsOfState output f.outOdd c)
  else match f.sw with
  | some c =>
    let w := streamCells c (m.peek (fp + out)) (m.peek (fp + (out + 1))) (outputValue output)
    [(fp + out, w.1), (fp + (out + 1), w.2)]
  | none =>
    (if f.w0 then [(fp + out, firstOutputCell output)] else []) ++
      (if f.w1 then [(fp + (out + 1), secondOutputCell f.trunc output)] else [])

theorem kWrites_fst {m : Mem} {fp out : ℕ} {f : KeccakFlags} {O : KeccakState} {x : ℕ × E}
    (hx : x ∈ kWrites m fp out f O) : ∃ c < 13, x.1 = fp + (out + c) := by
  unfold kWrites at hx
  split at hx
  · obtain ⟨c, -, rfl⟩ := List.mem_map.mp hx
    exact ⟨c.val, c.isLt, rfl⟩
  split at hx
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact ⟨0, by omega, rfl⟩
    · exact ⟨1, by omega, rfl⟩
  · rcases List.mem_append.mp hx with hx | hx <;> split_ifs at hx <;>
      simp only [List.mem_singleton, List.not_mem_nil] at hx
    · exact ⟨0, by omega, by rw [hx]; rfl⟩
    · exact ⟨1, by omega, by rw [hx]⟩

/-! ## The pieces of a step -/

theorem kReads_eq {fp : ℕ} {ins : Array ℕ} {f : KeccakFlags} {input : List (ℕ × E)}
    (h : ∀ c : Fin 13, f.unread c = false → (input.getD c.val (0, 0)).1 = kCell fp ins c) :
    ((List.finRange 13).filter fun c ↦ !f.unread c).map (fun c ↦ (input.getD c.val (0, 0)).1) =
      kReads fp ins f :=
  List.map_congr_left fun c hc ↦ h c (by simpa using (List.mem_filter.mp hc).2)

/-- **A successful `KECCAK` step**, taken apart: its cells, their words `cells` (an unread one
`0`), its hinted value, its output and its writes. -/
theorem keccak_ok {C : Ctx} {s s' : St} {ins : Array ℕ} {out : ℕ} {imm : K}
    {f : KeccakFlags} (e : runOp C s (.keccak ins out imm f) = .ok s') :
    ∃ (cells : Fin 13 → E) (output : KeccakState) (m1 : Mem),
      (∀ c, f.unread c = false → kCell s.fp ins c < maxCells) ∧
      (∀ c, f.unread c = false → s.mem.get (kCell s.fp ins c) = some (cells c)) ∧
      (∀ c, f.unread c = true → cells c = 0) ∧
      (f.free = true → (kHint f s.free).isSome = true) ∧
      kOutput cells imm f (kFree f s.free) = some output ∧
      (∀ c ∈ (kWrites s.mem s.fp out f output).map (·.1), c < maxCells) ∧
      s.fp + out < maxCells ∧
      (kWrites s.mem s.fp out f output).foldlM (fun m x ↦ m.put x.1 x.2) s.mem = .ok m1 ∧
      s' = { s with
        mem := (kReads s.fp ins f ++ (kWrites s.mem s.fp out f output).map (·.1)).foldl Mem.ensure m1
        pc := s.pc + 1
        keccakFree := if f.free then s.keccakFree.push (s.pc, s.fp, kFree f s.free) else s.keccakFree
        free := if f.free then none else s.free } := by
  cases hf : f.free <;> cases hst : f.st <;> cases hsw : f.sw <;> cases h1 : f.w1 <;>
    simp only [runOp, hf, hst, hsw, h1, Bool.false_eq_true, ↓reduceIte, bind_ok, pure_ok] at e
  all_goals obtain ⟨input, hinput, e⟩ := e
  -- the hinted value
  all_goals first
    | (have _ : f.free = true := hf
       split at e
       on_goal 2 => cases e
       rename_i a b hab
       split at e
       on_goal 2 => cases e
       rename_i v0 hv
       simp only [bind_ok, pure_ok] at e
       obtain ⟨⟨v, s1⟩, hx, e⟩ := e
       simp only [Prod.mk.injEq] at hx
       obtain ⟨rfl, rfl⟩ := hx
       have hfv : (f.free = true → (kHint f s.free).isSome = true) ∧ v0 = kFree f s.free := by
         simp [kFree, kHint, hf, hab, hv])
    | (obtain ⟨⟨v, s1⟩, hx, e⟩ := e
       simp only [Prod.mk.injEq] at hx
       obtain ⟨rfl, rfl⟩ := hx
       have hfv : (f.free = true → (kHint f s.free).isSome = true) ∧
           Vector.replicate 18 (0 : UInt8) = kFree f s.free := by
         simp [kFree, hf])
  all_goals
    split at e
    on_goal 2 => cases e
    rename_i inp hinp
    simp only [bind_ok, pure_ok] at e
    obtain ⟨base, hbase, e⟩ := e
    obtain ⟨rfl, hbase'⟩ := cellAt_ok hbase
  -- the writes
  all_goals first
    | (have _ : f.sw.isSome = true := by simp [hsw]
       obtain ⟨next, hnext, writes, hx, e⟩ := e
       obtain ⟨rfl, hnext'⟩ := cellAt_ok hnext
       have hw : writes = kWrites s.mem s.fp out f (keccakF1600 inp) ∧
           (∀ x ∈ writes, x.1 < maxCells) := by
         subst hx
         refine ⟨by simp only [kWrites, hst, hsw, Bool.false_eq_true, ↓reduceIte]; rfl,
           by simp [hbase', hnext']⟩)
    | (obtain ⟨w1, rfl, writes, hx, e⟩ := e
       have hw : writes = kWrites s.mem s.fp out f (keccakF1600 inp) ∧
           (∀ x ∈ writes, x.1 < maxCells) := by
         subst hx
         refine ⟨by simp only [kWrites, hst, hsw, h1, Bool.false_eq_true, ↓reduceIte], ?_⟩
         split_ifs <;> simp [hbase'])
    | (have _ : f.w1 = true := h1
       obtain ⟨next, hnext, w1, rfl, writes, hx, e⟩ := e
       obtain ⟨rfl, hnext'⟩ := cellAt_ok hnext
       have hw : writes = kWrites s.mem s.fp out f (keccakF1600 inp) ∧
           (∀ x ∈ writes, x.1 < maxCells) := by
         subst hx
         refine ⟨by simp only [kWrites, hst, hsw, h1, Bool.false_eq_true, ↓reduceIte], ?_⟩
         split_ifs <;> simp [hbase', hnext'])
    | (have _ : f.st = true := hst
       obtain ⟨writes, hx, e⟩ := e
       have hw : writes = kWrites s.mem s.fp out f (keccakF1600 inp) ∧
           (∀ x ∈ writes, x.1 < maxCells) := by
         have h2 := exMapM_ok _ _ _ hx
         have h3 : List.Forall₂ (fun (c : Fin 13) (x : ℕ × E) ↦ x =
             (s.fp + (out + c.val), cellsOfState (keccakF1600 inp) f.outOdd c)) (List.finRange 13)
             writes := h2.imp fun c x h ↦ by
           simp only [bind_ok, pure_ok] at h
           obtain ⟨d, hd, rfl⟩ := h
           rw [(cellAt_ok hd).1]
         have h4 := forall₂_eq_map (f := fun c : Fin 13 ↦
           (s.fp + (out + c.val), cellsOfState (keccakF1600 inp) f.outOdd c)) h3
         refine ⟨by rw [h4]; simp only [kWrites, hst, ↓reduceIte], fun x hx ↦ ?_⟩
         rw [h4] at hx
         obtain ⟨c, -, rfl⟩ := List.mem_map.mp hx
         have h5 := forall₂_finRange h2 (0, 0) c
         simp only [bind_ok, pure_ok] at h5
         obtain ⟨d, hd, -⟩ := h5
         obtain ⟨rfl, hlt⟩ := cellAt_ok hd
         exact hlt)
  all_goals
    obtain ⟨s2, hs2, rfl⟩ := e
    obtain ⟨m, hm', rfl⟩ := St.withMem_ok hs2
    simp only [bind_ok, pure_ok] at hm'
    obtain ⟨m1, hm1, rfl⟩ := hm'
    obtain ⟨rfl, hwl⟩ := hw
    obtain ⟨hfs, hfv⟩ := hfv
    have hin := exMapM_ok _ _ _ hinput
    have hcells : ∀ c : Fin 13, (f.unread c = true → (input.getD c.val (0, 0)).2 = 0) ∧
        (f.unread c = false → kCell s.fp ins c < maxCells ∧
          (input.getD c.val (0, 0)).1 = kCell s.fp ins c ∧
          s.mem.get (kCell s.fp ins c) = some (input.getD c.val (0, 0)).2) := by
      intro c
      have h := forall₂_finRange hin (0, 0) c
      cases hs : f.unread c <;> simp only [hs, Bool.false_eq_true, ↓reduceIte, pure_ok, bind_ok] at h
      · obtain ⟨cell, hc, w, hw, hx⟩ := h
        obtain ⟨rfl, hlt⟩ := cellAt_ok hc
        rw [← hx]
        exact ⟨fun h' ↦ absurd h' (by simp), fun _ ↦ ⟨hlt, rfl, Mem.read_ok hw⟩⟩
      · exact ⟨fun _ ↦ by rw [← h], fun h' ↦ absurd h' (by simp)⟩
    rw [← hfv]
    refine ⟨fun c ↦ (input.getD c.val (0, 0)).2, keccakF1600 inp, m1,
      fun c hc ↦ ((hcells c).2 hc).1, fun c hc ↦ ((hcells c).2 hc).2.2, fun c ↦ (hcells c).1,
      fun h ↦ hfs (hf.trans h), ?_, fun c hc ↦ ?_, hbase', hm1, ?_⟩
    · unfold kOutput; dsimp only at hinp; rw [hinp]; rfl
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hc; exact hwl x hx
    · simp only [kReads_eq fun c hc ↦ ((hcells c).2 hc).2.1, Bool.false_eq_true, ↓reduceIte]

/-! ## The step -/

/-- What the output cells a `KECCAK` at `fp` reads back hold on `rd`, its output `output`: under
`st` its thirteen cells, under a stream write its value in the window of the two cells,
otherwise its first and second output cells as its flags ask. -/
def KOut (rd : K → Option E) (fp out : ℕ) (f : KeccakFlags) (output : KeccakState) : Prop :=
  if f.st then ∀ c : Fin 13, rd (g ^ (fp + (out + c.val))) = some (cellsOfState output f.outOdd c)
  else match f.sw with
  | some c => ∃ a b, rd (g ^ (fp + out)) = some a ∧ rd (g ^ (fp + (out + 1))) = some b ∧
      streamWindow c a b = outputValue output
  | none => (f.w0 = true → rd (g ^ (fp + out)) = some (firstOutputCell output)) ∧
      (f.w1 = true → rd (g ^ (fp + (out + 1))) = some (secondOutputCell f.trunc output))

theorem outputValue_length (output : KeccakState) : (outputValue output).length = 18 := by
  simp [outputValue, Protocol.KeccakHash.wordBytes]

/-- A reader that reads a `KECCAK`'s writes reads its output back. -/
theorem kOut_of_writes {rd : K → Option E} {m : Mem} {fp out : ℕ} {f : KeccakFlags}
    {output : KeccakState} (hw : ∀ x ∈ kWrites m fp out f output, rd (g ^ x.1) = some x.2) :
    KOut rd fp out f output := by
  unfold KOut
  unfold kWrites at hw
  split
  · rename_i hst
    simp only [hst, ↓reduceIte] at hw
    exact fun c ↦ hw _ (List.mem_map.mpr ⟨c, List.mem_finRange c, rfl⟩)
  rename_i hst
  simp only [hst, Bool.false_eq_true, ↓reduceIte] at hw
  split
  · rename_i c hc
    simp only [hc] at hw
    refine ⟨_, _, hw _ (List.mem_cons_self ..),
      hw _ (List.mem_cons_of_mem _ (List.mem_singleton_self _)), ?_⟩
    exact streamWindow_streamCells c _ _ (outputValue_length output)
  · rename_i hc
    simp only [hc] at hw
    exact ⟨fun h ↦ hw (fp + out, firstOutputCell output) (List.mem_append_left _ (by simp [h])),
      fun h ↦ hw (fp + (out + 1), secondOutputCell f.trunc output)
        (List.mem_append_right _ (by simp [h]))⟩

/-- Reading the thirteen cells: each read cell's word, `0` for an unread one. -/
theorem readCells_eq {read : K → Option E} {fp : K} {offset : Fin 13 → K}
    {unread : Fin 13 → Bool} {f : Fin 13 → E}
    (h : ∀ c, unread c = false → read (fp * offset c) = some (f c))
    (h0 : ∀ c, unread c = true → f c = 0) : readCells read fp offset unread = some f := by
  have key : ∀ l : List (Fin 13), l.foldr (fun (c : Fin 13) (acc : Option (Fin 13 → E)) ↦ do
      let v ← if unread c then pure 0 else read (fp * offset c)
      let rest ← acc
      pure fun c' ↦ if c' = c then v else rest c') (some fun _ ↦ (0 : E)) =
        some fun c' ↦ if c' ∈ l then f c' else 0 := by
    intro l
    induction l with
    | nil => simp
    | cons c l ih =>
      rw [List.foldr_cons, ih]
      cases hs : unread c
      · simp only [Bool.false_eq_true, ↓reduceIte, h c hs, Option.bind_eq_bind, Option.bind_some,
          Option.pure_def, Option.some.injEq]
        funext c'
        by_cases hc : c' = c
        · subst hc; simp
        · simp [hc]
      · simp only [↓reduceIte, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
          Option.some.injEq]
        funext c'
        by_cases hc : c' = c
        · subst hc; simp [h0 c' hs]
        · simp [hc]
  unfold readCells
  rw [key]
  congr 1; funext c; simp

/-- **A `KECCAK` is a step of the ISA** on a reader that reads its cells' words `cells`, whose
hinted value gives its output, and that reads its output back. -/
theorem keccak_exec {rd : K → Option E} {free : Registers K → Vector UInt8 18} {pc fp out : ℕ}
    {om : Vector K 6} {orun ob8 ocap imm : K} {f : KeccakFlags} {cells : Fin 13 → E}
    {output : KeccakState}
    (hc : readCells rd (g ^ fp) (keccakCellOffset om orun ob8 ocap) f.unread = some cells)
    (hin : kOutput cells imm f (free ⟨g ^ pc, g ^ fp⟩) = some output)
    (hout : KOut rd fp out f output) :
    executeWith rd free ⟨g ^ pc, g ^ fp⟩ (.keccak om orun ob8 ocap (g ^ out) imm f) =
      some ⟨g ^ (pc + 1), g ^ fp⟩ := by
  obtain ⟨input, hinput, rfl⟩ := Option.map_eq_some_iff.mp hin
  have hg : ∀ k : ℕ, g ^ fp * (g ^ k * g ^ out) = g ^ (fp + (out + k)) := fun k ↦ by
    rw [← pow_add, ← pow_add, Nat.add_comm k out]
  unfold KOut at hout
  simp only [executeWith, hc, hinput, Option.bind_eq_bind, Option.bind_some, Registers.next,
    ← pow_succ']
  split
  · rename_i hst
    simp only [hst, ↓reduceIte] at hout
    simp only [hg, hout, Option.pure_def]
    rfl
  rename_i hst
  simp only [hst, Bool.false_eq_true, ↓reduceIte] at hout
  split
  · rename_i c hsw
    simp only [hsw] at hout
    obtain ⟨a, b, ha, hb, hw⟩ := hout
    have ha' : rd (g ^ fp * g ^ out) = some a := by rw [← pow_add]; exact ha
    have hb' : rd (g ^ fp * g ^ (out + 1)) = some b := by rw [← pow_add]; exact hb
    simp only [ha', hb', guard_some hw, Option.bind_some, Option.pure_def]
  · rename_i hsw
    simp only [hsw] at hout
    obtain ⟨h0, h1⟩ := hout
    have h0' : f.w0 = true → rd (g ^ fp * g ^ out) = some (firstOutputCell (keccakF1600 input)) :=
      fun h ↦ by rw [← pow_add]; exact h0 h
    have h1' : f.w1 = true →
        rd (g ^ fp * g ^ (out + 1)) = some (secondOutputCell f.trunc (keccakF1600 input)) :=
      fun h ↦ by rw [← pow_add]; exact h1 h
    cases hw0 : f.w0 <;> cases hw1 : f.w1
    · simp only [Bool.false_eq_true, ↓reduceIte, Option.pure_def]
    · simp only [Bool.false_eq_true, ↓reduceIte, Option.pure_def, Option.bind_some,
        guard_some (h1' hw1)]
    · simp only [Bool.false_eq_true, ↓reduceIte, Option.pure_def, Option.bind_some,
        guard_some (h0' hw0)]
    · simp only [↓reduceIte, Option.pure_def, Option.bind_some, guard_some (h0' hw0),
        guard_some (h1' hw1)]

/-- A `KECCAK` step moves to the next instruction, whatever its hinted values. -/
theorem executeWith_keccak_next {rd : K → Option E} {fr : Registers K → Vector UInt8 18}
    {r r' : Registers K} {om : Vector K 6} {orun ob8 ocap oout imm : K} {f : KeccakFlags}
    (h : executeWith rd fr r (.keccak om orun ob8 ocap oout imm f) = some r') : r' = r.next := by
  unfold executeWith at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at h
  obtain ⟨_, -, _, -, h⟩ := h
  have last : ∀ {x : Option Unit}, (x.bind fun _ ↦ some r.next) = some r' → r' = r.next :=
    fun h ↦ by obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.mp h; exact (Option.some.inj h).symm
  split at h
  · exact last h
  split at h
  · obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.mp h
    exact last h
  split at h
  · obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · exact last h
    · exact (Option.some.inj h).symm
  · split at h
    · exact last h
    · exact (Option.some.inj h).symm

/-- **A step's successor does not depend on the hinted values.** -/
theorem executeWith_free_eq {rd : K → Option E} {f1 f2 : Registers K → Vector UInt8 18}
    {r r1 r2 : Registers K} {ins : LeanIsaInstruction} (h1 : executeWith rd f1 r ins = some r1)
    (h2 : executeWith rd f2 r ins = some r2) : r1 = r2 := by
  cases ins with
  | keccak => rw [executeWith_keccak_next h1, executeWith_keccak_next h2]
  | _ => exact Option.some.inj (h1.symm.trans h2)

/-- A successful `KECCAK` extends the memory and keeps it well formed, every write landing. -/
theorem keccak_mem {C : Ctx} {s s' : St} {ins : Array ℕ} {out : ℕ} {imm : K}
    {f : KeccakFlags} (hs : s.Good) (e : runOp C s (.keccak ins out imm f) = .ok s') :
    ∃ (cells : Fin 13 → E) (output : KeccakState),
      s.mem ≤ s'.mem ∧ s'.Good ∧
      (∀ c, f.unread c = false → s.mem.get (kCell s.fp ins c) = some (cells c)) ∧
      (∀ c, f.unread c = true → cells c = 0) ∧
      kOutput cells imm f (kFree f s.free) = some output ∧
      (∀ x ∈ kWrites s.mem s.fp out f output, s'.mem.get x.1 = some x.2) ∧
      s'.pc = s.pc + 1 ∧ s'.fp = s.fp ∧ s'.steps = s.steps ∧
      s'.keccakFree = (if f.free then s.keccakFree.push (s.pc, s.fp, kFree f s.free)
        else s.keccakFree) := by
  obtain ⟨cells, output, m1, -, hget, h0, -, hout, -, -, hm1, rfl⟩ := keccak_ok e
  have hW := Mem.foldlM_ok (fun m (x : ℕ × E) ↦ m.put x.1 x.2)
    (fun x m ↦ m.get x.1 = some x.2) (fun _ _ _ h hle ↦ hle.get _ _ h)
    (fun _ _ _ hm e ↦ Mem.put_ok hm e) _ _ _ hs.wf hm1
  obtain ⟨hle2, hwf2⟩ := Mem.foldl_ensure _ m1 hW.2.1
  exact ⟨cells, output, Mem.le_trans hW.1 hle2, ⟨hwf2, hs.dl⟩, hget, h0, hout,
    fun x hx ↦ hle2.get _ _ (hW.2.2 x hx), rfl, rfl, rfl, rfl⟩

/-- **A successful `KECCAK` is a step of the ISA**, with the hinted value it recorded. -/
theorem keccak_spec {C : Ctx} {s s' : St} {ins : Array ℕ} {out : ℕ} {imm : K}
    {f : KeccakFlags} {om : Vector K 6} {orun ob8 ocap : K} {l : List ℕ}
    (hins : ins = l.toArray)
    (hl : List.Forall₂ (fun c k ↦ g ^ k = keccakCellOffset om orun ob8 ocap c) (List.finRange 13) l)
    (hs : s.Good) (hfp : s.fp < maxCells) (hpc : s.pc < C.ops.size)
    (e : runOp C s (.keccak ins out imm f) = .ok s') :
    OpSpec (.keccak om orun ob8 ocap (g ^ out) imm f) C.ops.size s s' := by
  obtain ⟨cells, output, hle, hgood, hget, h0, hout, hw, hpc', hfp', hst, hkf⟩ := keccak_mem hs e
  refine ⟨hgood, hle, hst, by omega, by omega, ?_, fun M rd free hM hF hfree ↦ ?_⟩
  · rw [hkf]; split_ifs
    · exact Or.inr ⟨_, rfl⟩
    · exact Or.inl rfl
  rw [hpc', hfp']
  refine keccak_exec (cells := cells) (readCells_eq (fun c hc ↦ ?_) h0) ?_
    (kOut_of_writes (m := s.mem) fun x hx ↦ hF.get hM (hw x hx))
  · have hk := forall₂_finRange hl 0 c
    subst hins
    rw [← hk, ← pow_add]
    have := hF.get (Mem.le_trans hle hM) (hget c hc)
    simpa [kCell] using this
  · cases hfr : f.free
    · rwa [kOutput, keccakInput_of_not_free hfr _ _ _ (kFree f s.free).toList]
    · rw [hfree (kFree f s.free) (by rw [hkf, hfr]; rfl)]
      exact hout

end

end LeanVM.Prover.Exec
