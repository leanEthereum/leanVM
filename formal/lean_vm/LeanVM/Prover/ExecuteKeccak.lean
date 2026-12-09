module

public import LeanVM.Prover.ExecuteOp
import Mathlib.Data.List.Forall2

/-!
# The executor's `KECCAK`

`keccak_ok` takes a successful `KECCAK` step apart.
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

theorem guard_some {p : Prop} [Decidable p] (hp : p) : guard p = some () := by
  simp [guard, hp]

/-- A `KECCAK`'s message cell `c`, at `fp`. -/
def kCell (fp : ℕ) (ins : Array ℕ) (c : Fin 9) : ℕ := fp + ins.getD c.val 0

/-- The message cells a `KECCAK` at `fp` reads: those its flags do not skip. -/
def kReads (fp : ℕ) (ins : Array ℕ) (f : KeccakFlags) : List ℕ :=
  ((List.finRange 9).filter fun c ↦ !f.skips c).map (kCell fp ins)

/-- The message cells' words on `M`, a skipped cell `0`. -/
def kCells (M : ℕ → E) (fp : ℕ) (ins : Array ℕ) (f : KeccakFlags) (c : Fin 9) : E :=
  if f.skips c then 0 else M (kCell fp ins c)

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

/-- A `KECCAK`'s output, from its message cells' words, its immediate and flags, the state `prev`
it continues and its hinted value `v`; `none` where `keccakInput`'s guards fail. -/
def kOutput (cells : Fin 9 → E) (imm : K) (f : KeccakFlags) (prev : KeccakState)
    (v : Vector UInt8 18) : Option KeccakState :=
  (keccakInput f cells imm prev v.toList).map keccakF1600

/-- The two cells a stream write at byte `2c` leaves of the cells `a` and `b`: `value` at bytes
`2c` to `2c + 17`, the others as they were. -/
def streamCells (c : Fin 8) (a b : E) (value : List UInt8) : E × E :=
  let bytes := a.toBytes ++ b.toBytes
  let bytes := bytes.take (2 * c.val) ++ value ++ bytes.drop (2 * c.val + 18)
  let word (i : Nat) : K := K.ofLane (Protocol.KeccakHash.littleEndianLane bytes i)
  (E.ofLimbs (word 0) (word 1), E.ofLimbs (word 2) (word 3))

/-- The cells a `KECCAK` at `fp` writes its output to, with their words, `m` the memory it runs
on: a stream write's two cells, or the first and second output cells its flags ask. -/
def kWrites (m : Mem) (fp out : ℕ) (f : KeccakFlags) (output : KeccakState) : List (ℕ × E) :=
  match f.sw with
  | some c =>
    let w := streamCells c (m.peek (fp + out)) (m.peek (fp + (out + 1))) (outputValue output)
    [(fp + out, w.1), (fp + (out + 1), w.2)]
  | none =>
    (if f.w0 then [(fp + out, firstOutputCell output)] else []) ++
      (if f.w1 then [(fp + (out + 1), secondOutputCell f.trunc output)] else [])

/-- The token cells a `KECCAK` at `fp` writes. -/
def kMore (fp out : ℕ) (flags : KeccakFlags) : List ℕ :=
  if flags.more then [fp + (out + 2)] else []

/-- What a `KECCAK`'s previous state is, as the executor finds it: through the token cell's class
for a linked one. -/
def KPrev (s : St) (tok : ℕ) (linked : Bool) (prev : KeccakState) (continues : Option ℕ)
    (tokCells : List ℕ) : Prop :=
  (linked = true ∧ s.fp + tok < maxCells ∧ ∃ w, s.mem.tokenOf (s.fp + tok) = some w ∧
      s.live[w]? = some prev ∧ continues = some w ∧ tokCells = [s.fp + tok]) ∨
    (linked = false ∧ prev = zeroState ∧ continues = none ∧ tokCells = [])

theorem kWrites_fst {m : Mem} {fp out : ℕ} {f : KeccakFlags} {O : KeccakState} {x : ℕ × E}
    (hx : x ∈ kWrites m fp out f O) : x.1 = fp + out ∨ x.1 = fp + (out + 1) := by
  unfold kWrites at hx
  split at hx
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rcases List.mem_append.mp hx with hx | hx <;> split_ifs at hx <;>
      simp only [List.mem_singleton, List.not_mem_nil] at hx
    · exact Or.inl (by rw [hx])
    · exact Or.inr (by rw [hx])

/-- An unlinked step's input does not read the previous state. -/
theorem keccakInput_fresh {f : KeccakFlags} (hl : f.linked = false) {cells : Fin 9 → E} {imm : K}
    {prev : KeccakState} {v : List UInt8} :
    keccakInput f cells imm prev v = keccakInput f cells imm zeroState v := by
  simp only [KeccakFlagBits.linked, Bool.or_eq_false_iff] at hl
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hl
  simp [keccakInput, h1, h2, h3, h4]

/-! ## The pieces of a step -/

theorem kReads_eq {fp : ℕ} {ins : Array ℕ} {f : KeccakFlags} {input : List (ℕ × E)}
    (h : ∀ c : Fin 9, f.skips c = false → (input.getD c.val (0, 0)).1 = kCell fp ins c) :
    ((List.finRange 9).filter fun c ↦ !f.skips c).map (fun c ↦ (input.getD c.val (0, 0)).1) =
      kReads fp ins f :=
  List.map_congr_left fun c hc ↦ h c (by simpa using (List.mem_filter.mp hc).2)

/-- **A successful `KECCAK` step**, taken apart: its cells, its message cells' words `cells` (a
skipped one `0`), its hinted value, the state it continues, its input and its writes. -/
theorem keccak_ok {C : Ctx} {s s' : St} {ins : Array ℕ} {tok out : ℕ} {imm : K}
    {f : KeccakFlags} (e : runOp C s (.keccak ins tok out imm f) = .ok s') :
    ∃ (cells : Fin 9 → E) (prev : KeccakState) (continues : Option ℕ) (tokCells : List ℕ)
      (output : KeccakState) (m1 m2 : Mem),
      (∀ c, f.skips c = false → kCell s.fp ins c < maxCells) ∧
      (∀ c, f.skips c = false → s.mem.get (kCell s.fp ins c) = some (cells c)) ∧
      (∀ c, f.skips c = true → cells c = 0) ∧
      (f.free = true → (kHint f s.free).isSome = true) ∧
      KPrev s tok f.linked prev continues tokCells ∧
      kOutput cells imm f prev (kFree f s.free) = some output ∧
      (f.sw.isSome = true → (cells 0).limb 0 = 0) ∧
      (∀ c ∈ (kWrites s.mem s.fp out f output).map (·.1) ++ kMore s.fp out f, c < maxCells) ∧
      s.fp + out < maxCells ∧
      (kWrites s.mem s.fp out f output).foldlM (fun m x ↦ m.put x.1 x.2) s.mem = .ok m1 ∧
      (kMore s.fp out f).foldlM (fun m c ↦ m.putToken c s.keccak.size) m1 = .ok m2 ∧
      s' = { s with
        mem := (kReads s.fp ins f ++ tokCells ++ (kWrites s.mem s.fp out f output).map (·.1) ++
          kMore s.fp out f).foldl Mem.ensure m2
        pc := s.pc + 1
        keccak := s.keccak.push ⟨s.pc, s.fp, continues, f.more, kFree f s.free⟩
        live := let live := match continues with
            | some w => s.live.erase w
            | none => s.live
          if f.more then live.insert s.keccak.size output else live
        free := if f.free then none else s.free } := by
  cases hf : f.free <;> cases hl : f.linked <;> cases hm : f.more <;> cases hsw : f.sw <;>
    cases h1 : f.w1 <;>
    simp only [runOp, hf, hl, hm, hsw, h1, Bool.false_eq_true, ↓reduceIte, bind_ok, pure_ok] at e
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
  -- the state continued
  all_goals first
    | (have _ : f.linked = true := hl
       obtain ⟨c, hc, e⟩ := e
       obtain ⟨rfl, hc'⟩ := cellAt_ok hc
       split at e
       on_goal 2 => cases e
       rename_i w hw
       split at e
       on_goal 2 => cases e
       rename_i st hst
       simp only [bind_ok, pure_ok] at e
       obtain ⟨⟨prev, continues, tokCells⟩, hx, e⟩ := e
       simp only [Prod.mk.injEq] at hx
       have hprev : KPrev s tok f.linked prev continues tokCells := by
         obtain ⟨rfl, rfl, rfl⟩ := hx
         exact Or.inl ⟨hl, hc', w, hw, hst, rfl, rfl⟩
       clear hx)
    | (obtain ⟨⟨prev, continues, tokCells⟩, hx, e⟩ := e
       simp only [Prod.mk.injEq] at hx
       have hprev : KPrev s tok f.linked prev continues tokCells := by
         obtain ⟨rfl, rfl, rfl⟩ := hx
         exact Or.inr ⟨hl, rfl, rfl, rfl⟩
       clear hx)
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
       split at e
       on_goal 1 => cases e
       rename_i h0
       simp only [bind_ok, pure_ok] at e
       obtain ⟨next, hnext, writes, hx, e⟩ := e
       obtain ⟨rfl, hnext'⟩ := cellAt_ok hnext
       have hw : writes = kWrites s.mem s.fp out f (keccakF1600 inp) ∧
           (∀ x ∈ writes, x.1 < maxCells) ∧ (f.sw.isSome = true → (input.getD 0 (0, 0)).2.limb 0 = 0) := by
         subst hx
         refine ⟨by simp only [kWrites, hsw]; rfl, by simp [hbase', hnext'], fun _ ↦ by simpa using h0⟩)
    | (have _ : f.w1 = true := h1
       obtain ⟨next, hnext, w1, rfl, writes, hx, e⟩ := e
       obtain ⟨rfl, hnext'⟩ := cellAt_ok hnext
       have hw : writes = kWrites s.mem s.fp out f (keccakF1600 inp) ∧
           (∀ x ∈ writes, x.1 < maxCells) ∧ (f.sw.isSome = true → (input.getD 0 (0, 0)).2.limb 0 = 0) := by
         subst hx
         refine ⟨by simp only [kWrites, hsw, h1]; rfl, ?_, by simp [hsw]⟩
         split_ifs <;> simp [hbase', hnext'])
    | (obtain ⟨w1, rfl, writes, hx, e⟩ := e
       have hw : writes = kWrites s.mem s.fp out f (keccakF1600 inp) ∧
           (∀ x ∈ writes, x.1 < maxCells) ∧ (f.sw.isSome = true → (input.getD 0 (0, 0)).2.limb 0 = 0) := by
         subst hx
         refine ⟨by simp only [kWrites, hsw, h1]; rfl, ?_, by simp [hsw]⟩
         split_ifs <;> simp [hbase'])
  -- the token
  all_goals first
    | (have _ : f.more = true := hm
       obtain ⟨d, hd, more, hx, e⟩ := e
       obtain ⟨rfl, hd'⟩ := cellAt_ok hd
       have hmo : more = kMore s.fp out f ∧ ∀ c ∈ more, c < maxCells := by
         subst hx; exact ⟨by simp [kMore, hm], by simpa using hd'⟩)
    | (obtain ⟨more, hx, e⟩ := e
       have hmo : more = kMore s.fp out f ∧ ∀ c ∈ more, c < maxCells := by
         subst hx; exact ⟨by simp [kMore, hm], by simp⟩)
  all_goals
    obtain ⟨s2, hs2, rfl⟩ := e
    obtain ⟨m, hm', rfl⟩ := St.withMem_ok hs2
    simp only [bind_ok, pure_ok] at hm'
    obtain ⟨m1, hm1, m2, hm2, rfl⟩ := hm'
    obtain ⟨rfl, hwl, hsw0⟩ := hw
    obtain ⟨rfl, hml⟩ := hmo
    obtain ⟨hfs, hfv⟩ := hfv
    have hin := exMapM_ok _ _ _ hinput
    have hcells : ∀ c : Fin 9, (f.skips c = true → (input.getD c.val (0, 0)).2 = 0) ∧
        (f.skips c = false → kCell s.fp ins c < maxCells ∧
          (input.getD c.val (0, 0)).1 = kCell s.fp ins c ∧
          s.mem.get (kCell s.fp ins c) = some (input.getD c.val (0, 0)).2) := by
      intro c
      have h := forall₂_finRange hin (0, 0) c
      cases hs : f.skips c <;> simp only [hs, Bool.false_eq_true, ↓reduceIte, pure_ok, bind_ok] at h
      · obtain ⟨cell, hc, w, hw, hx⟩ := h
        obtain ⟨rfl, hlt⟩ := cellAt_ok hc
        rw [← hx]
        exact ⟨fun h' ↦ absurd h' (by simp), fun _ ↦ ⟨hlt, rfl, Mem.read_ok hw⟩⟩
      · exact ⟨fun _ ↦ by rw [← h], fun h' ↦ absurd h' (by simp)⟩
    rw [← hfv]
    refine ⟨fun c ↦ (input.getD c.val (0, 0)).2, prev, continues, tokCells, keccakF1600 inp, m1, m2,
      fun c hc ↦ ((hcells c).2 hc).1, fun c hc ↦ ((hcells c).2 hc).2.2, fun c ↦ (hcells c).1,
      fun h ↦ hfs (hf.trans h), hl ▸ hprev, ?_, hsw ▸ hsw0, fun c hc ↦ ?_, hbase', hm1, hm2, ?_⟩
    · unfold kOutput; dsimp only at hinp; rw [hinp]; rfl
    · rcases List.mem_append.mp hc with hc | hc
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hc; exact hwl x hx
      · exact hml c hc
    · first
        | (simp only [kReads_eq fun c hc ↦ ((hcells c).2 hc).2.1, Bool.false_eq_true, ↓reduceIte]; done)
        | (simp only [kReads_eq fun c hc ↦ ((hcells c).2 hc).2.1, Bool.false_eq_true, ↓reduceIte]; rfl)

end

end LeanVM.Prover.Exec
