module

public import LeanVM.Prover.ExecuteComplete
import Mathlib.Tactic.NormNum
import LeanVM.Semantics.Lemmas
import LeanVM.Prover.ExecuteSound
import LeanVM.Prover.ExecuteKeccak
import LeanVM.Prover.ExecuteCompleteKeccak
import Mathlib.Tactic.IntervalCases

/-!
# The executor follows a tracked reference run

`execute_of_track`: the executor returns an execution of a valid reference execution's steps,
its opcode counts the reference's and its memory at most the reference's, when the reference run
can be **tracked** (`TRun`): along it, a set of cells the executor has surely written, its bump
pointer and its streams' cursors (`Track`), such that at each step every hint finds what it needs
(`HintAt`: its inputs among the written cells, its allocation at the bump pointer where the
reference holds the base, its witness entry the next of its stream and the reference's words) and
the instruction finds its inputs written (`OpAt`, the executor's own rules). The track is the
whole interface: a compiler's completeness proof gives a `TRun` and never mentions the executor's
states.

The proof is `execute_complete_inv` (`ExecuteComplete.lean`) with the invariant "the state keeps a
track the rest of the run is tracked from" (`Keeps`): each hint and instruction the executor runs
writes at least what the track adds (`runHint_keeps`, `runOp_keeps`).
-/

namespace LeanVM.Prover.Exec

open LeanVM.Parameters LeanVM.Semantics

@[expose] public section

/-! ## Tracks -/

/-- **A track** of the executor along a reference run: cells it has surely written, its bump
pointer, each stream's cursor. -/
structure Track where
  W : ℕ → Prop
  next : ℕ
  cur : String → ℕ

/-- The track with the cells `P` written too. -/
def Track.add (a : Track) (P : ℕ → Prop) : Track := ⟨fun c ↦ a.W c ∨ P c, a.next, a.cur⟩

/-- The track with the run of `len` cells from `b` written. -/
def Track.addRun (a : Track) (b len : ℕ) : Track := a.add fun c ↦ b ≤ c ∧ c < b + len

/-- The track with `size` cells reserved and the base written to cell `p`. -/
def Track.alloc (a : Track) (p size : ℕ) : Track :=
  ⟨fun c ↦ a.W c ∨ c = p, a.next + size, a.cur⟩

/-- The track with stream `name`'s cursor one further. -/
def Track.pop (a : Track) (name : String) : Track :=
  ⟨a.W, a.next, Function.update a.cur name (a.cur name + 1)⟩

/-- **The state keeps the track**: every cell the track writes is written, the bump pointer and
the cursors are the track's, the memory used within `U` cells. -/
structure Keeps (U : ℕ) (a : Track) (s : St) : Prop where
  w : ∀ c, a.W c → s.mem.written c = true
  next : s.nextFree = a.next
  cur : ∀ n, s.cursor.getD n 0 = a.cur n
  used : s.mem.used ≤ U

/-! ## What a step needs of the track -/

/-- An allocation of `size` cells, its base written to cell `p`: the reference holds the bump
pointer's power there, and the reservation fits in `U` cells. -/
def AllocA (M : ℕ → E) (U : ℕ) (a : Track) (p size : ℕ) : Prop :=
  p < maxCells ∧ p < U ∧ a.next + size ≤ U ∧ U ≤ maxCells ∧ M p = ofK (g ^ a.next)

/-- Cell `c`, written, holds the pointer `g^b`, `b < maxCells`. -/
def PtrA (M : ℕ → E) (a : Track) (c b : ℕ) : Prop := a.W c ∧ M c = ofK (g ^ b) ∧ b < maxCells

/-- The run of `vs` from `b` within `U` cells, the reference's words. -/
def RunA (M : ℕ → E) (U b : ℕ) (vs : List E) : Prop :=
  ∀ k (h : k < vs.length), b + k < U ∧ U ≤ maxCells ∧ M (b + k) = vs[k]

/-- Where a hint's run of cells starts, from the frame `fp`. -/
def DestA (M : ℕ → E) (a : Track) (fp : ℕ) (b : ℕ) : BitsDest → Prop
  | .stack base => b = fp + base
  | .heap ptr => PtrA M a (fp + ptr) b

/-- The next entry of stream `name` on the track is `e`. -/
def StreamA (C : Ctx) (a : Track) (name : String) (e : List E) : Prop :=
  ∃ entries, C.streams[name]? = some entries ∧ entries[a.cur name]? = some e

/-- `⌈log₂⌉` of the integer of the `nbits` reference words from `b`, as `log2Ceil` reads them. -/
def log2CeilM (M : ℕ → E) (b nbits : ℕ) : ℕ :=
  let word := (List.range nbits).foldl (fun w j ↦ if M (b + j) = 0 then w else w + 2 ^ j) 0
  if word ≤ 1 then 0 else Nat.log2 (word - 1) + 1

/-- **What hint `h` needs of the track at the frame `fp`, and the track after it.** -/
def HintAt (C : Ctx) (M : ℕ → E) (U fp : ℕ) (a : Track) : Hint → Track → Prop
  | .frameAddress offset, a' => fp + offset < maxCells ∧ a' = a
  | .alloc ptr size, a' => AllocA M U a (fp + ptr) size ∧ a' = a.alloc (fp + ptr) size
  | .allocDyn ptr size, a' => ∃ n, PtrA M a (fp + size) n ∧ AllocA M U a (fp + ptr) n ∧
      a' = a.alloc (fp + ptr) n
  | .allocArm ptr sel sizes, a' => ∃ k n, PtrA M a (fp + sel) k ∧ sizes[k]? = some n ∧
      AllocA M U a (fp + ptr) n ∧ a' = a.alloc (fp + ptr) n
  | .cellAddress ptr cell, a' => fp + cell < maxCells ∧ fp + ptr < maxCells ∧ fp + ptr < U ∧
      M (fp + ptr) = ofK (g ^ (fp + cell)) ∧ a' = a.add (· = fp + ptr)
  | .allocFrames ptr size stop startInverse tail, a' => ∃ v n, a.W (fp + stop) ∧
      M (fp + stop) = ofK v ∧ v * startInverse = g ^ n ∧ n < maxCells ∧
      AllocA M U a (fp + ptr) (size * n + tail) ∧ a' = a.alloc (fp + ptr) (size * n + tail)
  | .witnessStack name base len, a' => ∃ e, StreamA C a name e ∧ e.length = len ∧ 0 < len ∧
      RunA M U (fp + base) e ∧ a' = (a.pop name).addRun (fp + base) len
  | .witnessHeap name ptr lo len, a' => ∃ b e, PtrA M a (fp + ptr) b ∧ StreamA C a name e ∧
      e.length = len ∧ 0 < len ∧ RunA M U (b + lo) e ∧ a' = (a.pop name).addRun (b + lo) len
  | .log2Ceil bits dst nbits floor, a' => ∃ b, DestA M a fp b bits ∧ (∀ j < nbits, a.W (b + j)) ∧
      b + nbits ≤ maxCells ∧ fp + dst < maxCells ∧ fp + dst < U ∧
      M (fp + dst) = ofK (g ^ max (log2CeilM M b nbits) floor) ∧ a' = a.add (· = fp + dst)
  | .bitDecompose value bits nbits, a' => a.W (fp + value) ∧ 0 < nbits ∧ ∃ b, DestA M a fp b bits ∧
      RunA M U b ((List.range nbits).map fun j ↦ bitWord ((wordNat (M (fp + value))).testBit j)) ∧
      a' = a.addRun b nbits
  | .bitDecomposeExp value bits nbits, a' => nbits ≤ 62 ∧ 0 < nbits ∧ ∃ n b, a.W (fp + value) ∧
      M (fp + value) = ofK (g ^ n) ∧ n < 2 ^ nbits ∧ DestA M a fp b bits ∧
      RunA M U b ((List.range nbits).map fun j ↦ bitWord (n.testBit j)) ∧ a' = a.addRun b nbits
  | .windowsExp value dest pos start width count, a' => a.W (fp + value) ∧ 0 < count ∧
      ∃ b, DestA M a fp b dest ∧ b + pos + count ≤ maxCells ∧
      RunA M U (b + pos) ((List.range count).map fun i ↦
        ofK (g ^ ((wordNat (M (fp + value)) >>> (start + i * width)) % 2 ^ width))) ∧
      a' = a.addRun (b + pos) count
  | .digitDecomposeExp value dst nbits ndigits digitBits start startCell, a' => nbits ≤ 62 ∧
      0 < ndigits ∧ ∃ n st b, a.W (fp + value) ∧ M (fp + value) = ofK (g ^ n) ∧ n < 2 ^ nbits ∧
      (match startCell with
        | none => st = start
        | some c => a.W (fp + c) ∧ M (fp + c) = ofK (g ^ st) ∧ st < 2 ^ 7) ∧
      DestA M a fp b dst ∧
      RunA M U b ((List.range ndigits).map fun j ↦ ofK (g ^
        (if 128 ≤ st + digitBits * j then 0 else (n >>> (st + digitBits * j)) % 2 ^ digitBits))) ∧
      a' = a.addRun b ndigits
  | .fieldLimbs value base len, a' => a.W (fp + value) ∧ 0 < len ∧
      RunA M U (fp + base) ((List.range len).map fun j ↦
        ofK ([(M (fp + value)).limb 0, (M (fp + value)).limb 1, (M (fp + value)).limb 2].getD j 0)) ∧
      a' = a.addRun (fp + base) len
  | .inverse value dst, a' => a.W (fp + value) ∧ fp + dst < maxCells ∧ fp + dst < U ∧
      M (fp + dst) = (if M (fp + value) = 0 then 0 else (M (fp + value))⁻¹) ∧
      a' = a.add (· = fp + dst)

/-- **The hints at a `pc`, in order**, each from the track the previous one leaves. -/
def HintsAt (C : Ctx) (M : ℕ → E) (U fp : ℕ) : Track → List Hint → Track → Prop
  | a, [], a' => a' = a
  | a, h :: hs, a' => ∃ a1, HintAt C M U fp a h a1 ∧ HintsAt C M U fp a1 hs a'

/-- **What instruction `op` needs of the track at the frame `fp`, and the track after it**: its
inputs written (`OpModed`'s), and then every cell it reads or writes written, a `DEREF` of a cell
that meets an unwritten one linking them (written neither). -/
def OpAt (M : ℕ → E) (fp : ℕ) (a : Track) : Op → Track → Prop
  | .xor x y z, a' => a.W (fp + x) ∧ a.W (fp + y) ∧ a' = a.add (· = fp + z)
  | .mul x y z, a' => ((a.W (fp + x) ∧ a.W (fp + y)) ∨
      (a.W (fp + z) ∧ a.W (fp + x) ∧ M (fp + x) ≠ 0) ∨
      (a.W (fp + z) ∧ a.W (fp + y) ∧ M (fp + y) ≠ 0)) ∧
      a' = a.add fun c ↦ c = fp + x ∨ c = fp + y ∨ c = fp + z
  | .set o _, a' => a' = a.add (· = fp + o)
  | .deref o1 o2 o3 mode, a' => a.W (fp + o1) ∧ ∃ b < maxCells, (M (fp + o1)).limb 0 * g ^ o2 = g ^ b ∧
      a' = (match mode with
        | .cell => a.add fun c ↦ (a.W b ∨ a.W (fp + o3)) ∧ (c = b ∨ c = fp + o3)
        | .pc | .fp => a.add (· = b))
  | .jump c d f, a' => a.W (fp + c) ∧ a.W (fp + d) ∧ a.W (fp + f) ∧
      (M (fp + c) ≠ 0 → ∃ k < maxCells, (M (fp + f)).limb 0 = g ^ k) ∧ a' = a
  | .keccak ins out f, a' => (∀ c : Fin 17, a.W (kCell fp ins c)) ∧
      -- A placed write keeps `M`'s other bytes in every state at the frame holding the track.
      (∀ s : St, s.fp = fp → Agree s.mem M → (∀ c, a.W c → s.mem.written c = true) →
        KeccakPlacedOk M s out f) ∧
      a' = a.add fun c ↦ ∃ k < f.written, c = fp + (out + k)

/-- **A tracked run** of `j` more steps of the reference `img` from the registers `(pc, fp)` with
the track `a`: at the halting state, or each step's hints and instruction finding what they need,
and the rest tracked from wherever the reference goes. -/
inductive TRun {κ : ℕ} (prog : LeanIsaProgram) (img : MemoryImage κ) (C : Ctx) :
    ℕ → ℕ → ℕ → Track → Prop
  | halt {pc fp : ℕ} {a : Track} : TRun prog img C 0 pc fp a
  | step {j pc fp : ℕ} {a a1 a2 : Track} {op : Op} : C.ops[pc]? = some op →
      HintsAt C (refMem img) (2 ^ κ) fp a ((C.hints[pc]?).getD []) a1 →
      OpAt (refMem img) fp a1 op a2 →
      (∀ pc' fp', LeanVM.Semantics.step prog img ⟨g ^ pc, g ^ fp⟩ = some ⟨g ^ pc', g ^ fp'⟩ →
        pc' < C.ops.size → fp' < maxCells → TRun prog img C j pc' fp' a2) →
      TRun prog img C (j + 1) pc fp a

/-! ## Writes -/

theorem Mem.written_mono {m m' : Mem} (h : m ≤ m') {c : ℕ} (hw : m.written c = true) :
    m'.written c = true := by
  obtain ⟨v, hv⟩ := Mem.get_of_written hw
  simp only [Mem.written, h.get c v hv, Option.isSome_some]

theorem Mem.written_of_get {m : Mem} {c : ℕ} {v : E} (h : m.get c = some v) : m.written c = true := by
  simp only [Mem.written, h, Option.isSome_some]

theorem Mem.put_used {m m' : Mem} {c : ℕ} {v : E} (e : m.put c v = .ok m') :
    m'.used = max m.used (c + 1) := by
  simp only [Mem.put] at e
  generalize hm1 : m.ensure c = m1 at e
  have hu : m1.used = max m.used (c + 1) := by rw [← hm1]; rfl
  obtain ⟨cells, vals, members, links, used⟩ := m1
  simp only at e hu
  split at e <;> (try split at e) <;> (try split_ifs at e) <;>
    first
    | (simp only [pure_ok] at e; subst e; exact hu)
    | simp at e

/-- A run of writes: every cell written, `used` covering them. -/
theorem putRun_writes {b : ℕ} {vs : List E} {m m' : Mem} (hm : m.WF) (e : putRun b vs m = .ok m') :
    (∀ k < vs.length, m'.written (b + k) = true) ∧ m'.used ≤ max m.used (b + vs.length) := by
  have key : ∀ (l : List (E × ℕ)) (m m' : Mem), m.WF → l.foldlM (fun m x ↦ m.put (b + x.2) x.1) m = .ok m' →
      (∀ x ∈ l, m'.written (b + x.2) = true) ∧
        m'.used ≤ max m.used (l.foldr (fun x n ↦ max (b + x.2 + 1) n) 0) := by
    intro l
    induction l with
    | nil =>
      intro m m' _ e
      simp only [List.foldlM_nil, pure_ok] at e; subst e
      exact ⟨by simp, le_max_left _ _⟩
    | cons x l ih =>
      intro m m' hm e
      rw [List.foldlM_cons, bind_ok] at e
      obtain ⟨m1, e1, e⟩ := e
      obtain ⟨hle1, hwf1, hput⟩ := Mem.put_ok hm e1
      have hu1 := Mem.put_used e1
      obtain ⟨hw, hu⟩ := ih m1 m' hwf1 e
      have hle : m1 ≤ m' := (Mem.foldlM_ok _ (fun _ _ ↦ True) (fun _ _ _ _ _ ↦ trivial)
        (fun m x m' hm e ↦ ⟨(Mem.put_ok hm e).1, (Mem.put_ok hm e).2.1, trivial⟩) l m1 m' hwf1 e).1
      refine ⟨fun y hy ↦ ?_, ?_⟩
      · rcases List.mem_cons.mp hy with rfl | hy
        · exact Mem.written_mono hle (Mem.written_of_get hput)
        · exact hw y hy
      · simp only [List.foldr_cons]
        omega
  unfold putRun at e
  obtain ⟨hw, hu⟩ := key _ m m' hm e
  have hfold : ∀ (l : List E) (i : ℕ), (l.zipIdx i).foldr (fun x n ↦ max (b + x.2 + 1) n) 0 ≤
      b + i + l.length := by
    intro l
    induction l with
    | nil => intro i; simp
    | cons v l ih =>
      intro i
      simp only [List.zipIdx_cons, List.foldr_cons, List.length_cons]
      have := ih (i + 1)
      omega
  refine ⟨fun k hk ↦ ?_, ?_⟩
  · exact hw (vs[k], k) (List.mem_zipIdx_iff_getElem?.mpr (by simp [hk]))
  · have := hfold vs 0
    simp only [Nat.add_zero] at this
    omega

/-! ## Hints keep the track -/

section Hints

variable {C : Ctx} {M : ℕ → E} {U : ℕ} {a : Track} {s : St}

theorem Keeps.peek (hs : Fine M s) (hk : Keeps U a s) {c : ℕ} (hc : a.W c) : s.mem.peek c = M c :=
  hs.agree.peek (hk.w c hc)

theorem Keeps.ptr (hs : Fine M s) (hk : Keeps U a s) {c b : ℕ} (h : PtrA M a c b) : PtrAt s c b :=
  ⟨by rw [hk.peek hs h.1, h.2.1], h.2.2⟩

/-- A state with another logarithm table keeps the track. -/
theorem Keeps.dl (hk : Keeps U a s) (D : Dlog) : Keeps U a { s with dl := D } :=
  ⟨hk.w, hk.next, hk.cur, hk.used⟩

theorem allocate_keeps (hwf : s.mem.WF) (hk : Keeps U a s) {ptr size : ℕ}
    (ha : AllocA M U a (s.fp + ptr) size) {s' : St} (e : allocate s ptr size = .ok s') :
    Keeps U (a.alloc (s.fp + ptr) size) s' := by
  unfold allocate at e
  rw [bind_ok] at e
  obtain ⟨cell, hcell, e⟩ := e
  obtain ⟨rfl, -⟩ := cellAt_ok hcell
  dsimp only at e
  split at e
  · cases e
  rw [bind_ok] at e
  obtain ⟨s1, h1, e⟩ := e
  simp only [pure_ok] at e
  subst e
  obtain ⟨m, hm, rfl⟩ := St.withMem_ok h1
  obtain ⟨hp, hpU, hnU, -, -⟩ := ha
  have hwf' : (if s.nextFree < s.nextFree + size then s.mem.ensure (s.nextFree + size - 1)
      else s.mem).WF := by
    split_ifs
    · exact hwf.ensure _
    · exact hwf
  obtain ⟨hle, -, hget⟩ := Mem.put_ok hwf' hm
  have hu := Mem.put_used hm
  have hle0 : s.mem ≤ (if s.nextFree < s.nextFree + size then s.mem.ensure (s.nextFree + size - 1)
      else s.mem) := by
    split_ifs
    · exact Mem.le_ensure _ _
    · exact Mem.le_refl _
  refine ⟨fun c hc ↦ ?_, by simp only [Track.alloc, hk.next], hk.cur, ?_⟩
  · rcases hc with hc | rfl
    · exact Mem.written_mono (Mem.le_trans hle0 hle) (hk.w c hc)
    · exact Mem.written_of_get hget
  · have := hk.used
    have hn := hk.next
    rw [hu]
    split_ifs <;> (try simp only [Mem.ensure_used]) <;> omega

theorem logOr_eq {s s' : St} {x : K} {b k : ℕ} {f : Fault} (hs : s.Good)
    (h : s.logOr x b f = .ok (k, s')) : (∃ D, s' = { s with dl := D }) ∧ g ^ k = x ∧ k < b :=
  ⟨St.logOr_dl h, (St.logOr_ok hs h).2⟩

theorem St.good_of_fine (hs : Fine M s) : s.Good := ⟨hs.agree.wf, hs.dl⟩

/-- The exponent a logarithm finds of a written pointer is the track's. -/
theorem log_of_ptr (hs : Fine M s) (hk : Keeps U a s) {c n k : ℕ} {f : Fault} {s1 : St} {what : String}
    {x : K} (hp : PtrA M a c n) (hx : inK what (s.mem.peek c) = .ok x)
    (h : s.logOr x maxCells f = .ok (k, s1)) : k = n ∧ ∃ D, s1 = { s with dl := D } := by
  obtain ⟨hD, hg, hlt⟩ := logOr_eq (St.good_of_fine hs) h
  rw [hk.peek hs hp.1, hp.2.1, inK_ofK] at hx
  cases hx
  refine ⟨gpow_inj (by rw [maxCells_eq] at hlt; omega) (by have := hp.2.2; rw [maxCells_eq] at this; omega)
    hg, hD⟩

theorem heapBase_eq (hs : Fine M s) (hk : Keeps U a s) {c b n : ℕ} {what : String} {s1 : St}
    (hp : PtrA M a c n) (h : heapBase s c what = .ok (b, s1)) : b = n ∧ ∃ D, s1 = { s with dl := D } := by
  unfold heapBase at h
  rw [bind_ok] at h
  obtain ⟨x, hx, h⟩ := h
  exact log_of_ptr hs hk hp hx h

theorem bitsBase_eq (hs : Fine M s) (hk : Keeps U a s) {d : BitsDest} {len b b' : ℕ} {what : String}
    {s1 : St} (hd : DestA M a s.fp b d) (h : bitsBase s d len what = .ok (b', s1)) :
    b' = b ∧ ∃ D, s1 = { s with dl := D } := by
  cases d with
  | stack base =>
    simp only [bitsBase, bind_ok, pure_ok, Prod.mk.injEq] at h
    obtain ⟨c, hc, rfl, rfl⟩ := h
    exact ⟨(runAt_ok hc).1.trans hd.symm, s.dl, rfl⟩
  | heap ptr =>
    simp only [bitsBase, bind_ok, pure_ok, Prod.mk.injEq] at h
    obtain ⟨c, hc, ⟨b1, s2⟩, h1, c2, hc2, rfl, rfl⟩ := h
    obtain ⟨rfl, -⟩ := cellAt_ok hc
    obtain ⟨rfl, hD⟩ := heapBase_eq hs hk hd h1
    exact ⟨(runAt_ok hc2).1.trans (by simp), hD⟩

theorem pop_eq {s1 : St} {name : String} {len : ℕ} {v : List E} (h : pop C s name len = .ok (v, s1)) :
    (∃ entries, C.streams[name]? = some entries ∧ entries[s.cursor.getD name 0]? = some v) ∧
      s1 = { s with cursor := s.cursor.insert name (s.cursor.getD name 0 + 1) } := by
  unfold pop at h
  split at h
  · rename_i entries hent
    dsimp only at h
    split at h
    · rename_i e he
      split_ifs at h
      · cases h
      · simp only [pure_ok, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨⟨entries, hent, he⟩, rfl⟩
    · simp at h
  · simp at h

theorem Keeps.popped (hk : Keeps U a s) {name : String} :
    Keeps U (a.pop name) { s with cursor := s.cursor.insert name (s.cursor.getD name 0 + 1) } := by
  refine ⟨hk.w, hk.next, fun n ↦ ?_, hk.used⟩
  simp only [Track.pop, Std.HashMap.getD_insert]
  by_cases hn : name = n
  · subst hn; simp [hk.cur]
  · simp [hn, Function.update_of_ne (Ne.symm hn), hk.cur n]

theorem RunA.lt {b : ℕ} {vs : List E} (h : RunA M U b vs) : ∀ k < vs.length, b + k < U :=
  fun k hk ↦ (h k hk).1

theorem putRun_keeps (hk : Keeps U a s) {b n : ℕ} {vs : List E} (hl : vs.length = n)
    (hb : ∀ k < n, b + k < U) {s' : St} (e : s.withMem (putRun b vs) = .ok s') (hwf : s.mem.WF) :
    Keeps U (a.addRun b n) s' := by
  subst hl
  obtain ⟨m, hm, rfl⟩ := St.withMem_ok e
  obtain ⟨hw, hu⟩ := putRun_writes hwf hm
  have hle := (putRun_ok hwf hm).1
  refine ⟨fun c hc ↦ ?_, hk.next, hk.cur, ?_⟩
  · rcases hc with hc | ⟨h1, h2⟩
    · exact Mem.written_mono hle (hk.w c hc)
    · have := hw (c - b) (by omega)
      rwa [show b + (c - b) = c by omega] at this
  · show m.used ≤ U
    have := hk.used
    rcases Nat.eq_zero_or_pos vs.length with h0 | h0
    · rw [List.length_eq_zero_iff] at h0
      subst h0
      simp only [putRun, List.zipIdx_nil, List.foldlM_nil, pure_ok] at hm
      subst hm; omega
    · have := hb (vs.length - 1) (by omega); omega

theorem put_keeps (hk : Keeps U a s) {c : ℕ} {v : E} (hc : c < U) {s' : St}
    (e : s.withMem (·.put c v) = .ok s') (hwf : s.mem.WF) : Keeps U (a.add (· = c)) s' := by
  obtain ⟨m, hm, rfl⟩ := St.withMem_ok e
  obtain ⟨hle, -, hget⟩ := Mem.put_ok hwf hm
  have hu := Mem.put_used hm
  refine ⟨fun c' hc' ↦ ?_, hk.next, hk.cur, ?_⟩
  · rcases hc' with hc' | rfl
    · exact Mem.written_mono hle (hk.w c' hc')
    · exact Mem.written_of_get hget
  · have := hk.used; dsimp only; omega

theorem addRun_length {f : ℕ → E} {n : ℕ} : ((List.range n).map f).length = n := by simp

/-- **A hint keeps the track**: what it needs on the track holds, and it writes what the track
adds. -/
theorem runHint_keeps (hs : Fine M s) (hk : Keeps U a s) {h : Hint} {a' : Track}
    (hh : HintAt C M U s.fp a h a') {s' : St} (e : runHint C s h = .ok s') : Keeps U a' s' := by
  have hg := St.good_of_fine hs
  cases h with
  | frameAddress offset =>
    obtain ⟨-, rfl⟩ := hh
    simp only [runHint, bind_ok, pure_ok] at e
    obtain ⟨c, -, rfl⟩ := e
    exact hk.dl _
  | alloc ptr size =>
    obtain ⟨ha, rfl⟩ := hh
    exact allocate_keeps hs.agree.wf hk ha e
  | allocDyn ptr size =>
    obtain ⟨n, hp, ha, rfl⟩ := hh
    simp only [runHint, bind_ok] at e
    obtain ⟨c, hc, sz, hsz, ⟨k, s1⟩, h1, e⟩ := e
    obtain ⟨rfl, -⟩ := cellAt_ok hc
    obtain ⟨rfl, D, rfl⟩ := log_of_ptr hs hk hp hsz h1
    exact allocate_keeps (M := M) (s := { s with dl := D }) hs.agree.wf (hk.dl D) ha e
  | allocArm ptr sel sizes =>
    obtain ⟨k, n, hp, hkn, ha, rfl⟩ := hh
    simp only [runHint, bind_ok] at e
    obtain ⟨c, hc, x, hx, ⟨k', s1⟩, h1, e⟩ := e
    obtain ⟨rfl, -⟩ := cellAt_ok hc
    obtain ⟨rfl, D, rfl⟩ := log_of_ptr hs hk hp hx h1
    dsimp only at e
    rw [hkn] at e
    exact allocate_keeps (M := M) (s := { s with dl := D }) hs.agree.wf (hk.dl D) ha e
  | cellAddress ptr cell =>
    obtain ⟨-, -, hpU, -, rfl⟩ := hh
    simp only [runHint, bind_ok] at e
    obtain ⟨c, -, p, hp, e⟩ := e
    obtain ⟨rfl, -⟩ := cellAt_ok hp
    exact put_keeps hk hpU e hs.agree.wf
  | allocFrames ptr size stop startInverse tail =>
    obtain ⟨v, n, hw, hv, hvn, hn, ha, rfl⟩ := hh
    simp only [runHint, bind_ok] at e
    obtain ⟨c, hc, sp, hsp, e⟩ := e
    obtain ⟨rfl, -⟩ := cellAt_ok hc
    rw [hk.peek hs hw, hv, inK_ofK] at hsp
    cases hsp
    split_ifs at e
    · simp [bind_ok] at e
    rw [bind_ok] at e
    obtain ⟨⟨k, s1⟩, h1, e⟩ := e
    obtain ⟨⟨D, rfl⟩, hgk, hlt⟩ := logOr_eq hg h1
    rw [hvn] at hgk
    have hkn : k = n := gpow_inj (by rw [maxCells_eq] at hlt; omega) (by rw [maxCells_eq] at hn; omega) hgk
    subst hkn
    exact allocate_keeps (M := M) (s := { s with dl := D }) hs.agree.wf (hk.dl D) ha e
  | witnessStack name base len =>
    obtain ⟨en, ⟨entries, h1, h2⟩, hl, -, hr, rfl⟩ := hh
    simp only [runHint, bind_ok] at e
    obtain ⟨b, hb, ⟨v, s1⟩, hpop, e⟩ := e
    obtain ⟨rfl, -⟩ := runAt_ok hb
    obtain ⟨⟨entries', h1', h2'⟩, rfl⟩ := pop_eq hpop
    rw [h1] at h1'
    cases h1'
    rw [hk.cur, h2] at h2'
    cases h2'
    exact putRun_keeps hk.popped hl (hl ▸ hr.lt) e hs.agree.wf
  | witnessHeap name ptr lo len =>
    obtain ⟨b, en, hp, ⟨entries, h1, h2⟩, hl, -, hr, rfl⟩ := hh
    simp only [runHint, bind_ok] at e
    obtain ⟨c, hc, ⟨b', s1⟩, hb1, r, hr0, ⟨v, s2⟩, hpop, e⟩ := e
    obtain ⟨rfl, -⟩ := cellAt_ok hc
    obtain ⟨rfl, D, rfl⟩ := heapBase_eq hs hk hp hb1
    obtain ⟨rfl, -⟩ := runAt_ok hr0
    obtain ⟨⟨entries', h1', h2'⟩, rfl⟩ := pop_eq hpop
    rw [h1] at h1'
    cases h1'
    dsimp only at h2'
    rw [hk.cur, h2] at h2'
    cases h2'
    exact putRun_keeps (s := { s with dl := D, cursor := s.cursor.insert name (s.cursor.getD name 0 + 1) })
      (hk.dl D).popped hl (hl ▸ hr.lt) e hs.agree.wf
  | log2Ceil bits dst nbits floor =>
    obtain ⟨b, hd, -, -, -, hdU, -, rfl⟩ := hh
    simp only [runHint, bind_ok] at e
    obtain ⟨⟨b', s1⟩, h1, d, hd', e⟩ := e
    obtain ⟨rfl, D, rfl⟩ := bitsBase_eq hs hk hd h1
    obtain ⟨rfl, -⟩ := cellAt_ok hd'
    exact put_keeps (hk.dl D) hdU e hs.agree.wf
  | bitDecompose value bits nbits =>
    obtain ⟨-, -, b, hd, hr, rfl⟩ := hh
    simp only [runHint, bind_ok] at e
    obtain ⟨c, -, ⟨b', s1⟩, h1, e⟩ := e
    obtain ⟨rfl, D, rfl⟩ := bitsBase_eq hs hk hd h1
    exact putRun_keeps (hk.dl D) addRun_length (by simpa using hr.lt) e hs.agree.wf
  | bitDecomposeExp value bits nbits =>
    obtain ⟨-, -, n, b, -, -, -, hd, hr, rfl⟩ := hh
    simp only [runHint, bind_ok] at e
    obtain ⟨c, -, n', -, ⟨b', s1⟩, h1, e⟩ := e
    obtain ⟨rfl, D, rfl⟩ := bitsBase_eq hs hk hd h1
    exact putRun_keeps (hk.dl D) addRun_length (by simpa using hr.lt) e hs.agree.wf
  | windowsExp value dest pos start width count =>
    obtain ⟨-, -, b, hd, -, hr, rfl⟩ := hh
    simp only [runHint, bind_ok] at e
    obtain ⟨c, -, ⟨b', s1⟩, h1, e⟩ := e
    obtain ⟨rfl, D, rfl⟩ := bitsBase_eq hs hk hd h1
    exact putRun_keeps (hk.dl D) addRun_length (by simpa using hr.lt) e hs.agree.wf
  | digitDecomposeExp value dst nbits ndigits digitBits start startCell =>
    obtain ⟨-, -, n, st, b, -, -, -, -, hd, hr, rfl⟩ := hh
    simp only [runHint, bind_ok] at e
    obtain ⟨c, -, n', -, e⟩ := e
    split at e
    · simp only [bind_ok] at e
      obtain ⟨st', -, ⟨b', s1⟩, h1, e⟩ := e
      obtain ⟨rfl, D, rfl⟩ := bitsBase_eq hs hk hd h1
      exact putRun_keeps (hk.dl D) addRun_length (by simpa using hr.lt) e hs.agree.wf
    · simp only [bind_ok] at e
      obtain ⟨c', -, st', -, ⟨b', s1⟩, h1, e⟩ := e
      obtain ⟨rfl, D, rfl⟩ := bitsBase_eq hs hk hd h1
      exact putRun_keeps (hk.dl D) addRun_length (by simpa using hr.lt) e hs.agree.wf
  | fieldLimbs value base len =>
    obtain ⟨-, -, hr, rfl⟩ := hh
    simp only [runHint, bind_ok] at e
    obtain ⟨c, -, b, hb, e⟩ := e
    obtain ⟨rfl, -⟩ := runAt_ok hb
    exact putRun_keeps hk addRun_length (by simpa using hr.lt) e hs.agree.wf
  | inverse value dst =>
    obtain ⟨-, -, hdU, -, rfl⟩ := hh
    simp only [runHint, bind_ok] at e
    obtain ⟨c, -, d, hd, e⟩ := e
    obtain ⟨rfl, -⟩ := cellAt_ok hd
    exact put_keeps hk hdU e hs.agree.wf
end Hints

/-! ## Instructions keep the track -/

section Ops

variable {C : Ctx} {a : Track} {s : St} {κ : ℕ} {img : MemoryImage κ}

/-- A cell the reference reads is in its image. -/
theorem img_lt (hκ : κ ≤ 28) {c : ℕ} {v : E} (hc : c < maxCells) (h : img.read (g ^ c) = some v) :
    c < 2 ^ κ := by
  obtain ⟨i, hi, -⟩ := (MemoryImage.read_eq_some_iff (by omega) img).mp h
  have hi' : (i : ℕ) < 2 ^ 28 := lt_of_lt_of_le i.isLt (Nat.pow_le_pow_right (by norm_num) hκ)
  have hci : c = i := gpow_inj (by rw [maxCells_eq] at hc; omega) (by omega) hi
  rw [hci]
  exact i.isLt

@[simp] theorem Mem.written_ensure (m : Mem) (c x : ℕ) : (m.ensure c).written x = m.written x := rfl

theorem Mem.written_of_read {m : Mem} {c : ℕ} {v : E} (h : m.read c = .ok v) : m.written c = true :=
  Mem.written_of_get (Mem.read_ok h)

theorem foldl_ensure_used : ∀ (l : List ℕ) (m : Mem) {U : ℕ}, m.used ≤ U → (∀ c ∈ l, c < U) →
    (l.foldl Mem.ensure m).used ≤ U
  | [], _, _, h, _ => h
  | c :: l, m, U, h, hl => foldl_ensure_used l (m.ensure c)
      (by simp only [Mem.ensure_used]; have := hl c (by simp); omega)
      fun x hx ↦ hl x (List.mem_cons_of_mem _ hx)

theorem foldl_ensure_written : ∀ (l : List ℕ) (m : Mem) (x : ℕ),
    (l.foldl Mem.ensure m).written x = m.written x
  | [], _, _ => rfl
  | c :: l, m, x => (foldl_ensure_written l (m.ensure c) x).trans (Mem.written_ensure m c x)

theorem xor_keeps (hκ : κ ≤ 28) (hk : Keeps (2 ^ κ) a s) (hwf : s.mem.WF) {x y z : ℕ} {r' : Registers K}
    (hex : executeWith img.read ⟨g ^ s.pc, g ^ s.fp⟩ (.xor (g ^ x) (g ^ y) (g ^ z)) = some r')
    {s' : St} (e : runOp C s (.xor x y z) = .ok s') : Keeps (2 ^ κ) (a.add (· = s.fp + z)) s' := by
  simp only [executeWith, Option.bind_eq_bind, Option.bind_eq_some_iff] at hex
  obtain ⟨vA, hA, vB, hB, vC, hC, -⟩ := hex
  simp only [runOp, bind_ok] at e
  obtain ⟨ca, hca, cb, hcb, cc, hcc, va, -, vb, -, s1, hs1, e⟩ := e
  simp only [pure_ok] at e; subst e
  obtain ⟨m, hm, rfl⟩ := St.withMem_ok hs1
  rw [bind_ok] at hm
  obtain ⟨m1, hm1, hm⟩ := hm
  simp only [pure_ok] at hm; subst hm
  obtain ⟨hle1, -, hput⟩ := Mem.put_ok hwf hm1
  have hu := Mem.put_used hm1
  obtain ⟨rfl, ha⟩ := cellAt_ok hca
  obtain ⟨rfl, hb⟩ := cellAt_ok hcb
  obtain ⟨rfl, hc⟩ := cellAt_ok hcc
  rw [← pow_add] at hA hB hC
  have h1 := img_lt hκ ha hA
  have h2 := img_lt hκ hb hB
  have h3 := img_lt hκ hc hC
  refine ⟨fun c hc' ↦ ?_, hk.next, hk.cur, ?_⟩
  · simp only [Mem.written_ensure]
    rcases hc' with hc' | rfl
    · exact Mem.written_mono hle1 (hk.w c hc')
    · exact Mem.written_of_get hput
  · show ((m1.ensure _).ensure _).used ≤ _
    simp only [Mem.ensure_used]
    have := hk.used
    omega

theorem set_keeps (hκ : κ ≤ 28) (hk : Keeps (2 ^ κ) a s) (hwf : s.mem.WF) {o : ℕ} {k : E}
    {r' : Registers K} (hex : executeWith img.read ⟨g ^ s.pc, g ^ s.fp⟩ (.setConstant (g ^ o) k) = some r')
    {s' : St} (e : runOp C s (.set o k) = .ok s') : Keeps (2 ^ κ) (a.add (· = s.fp + o)) s' := by
  simp only [executeWith, Option.bind_eq_bind, Option.bind_eq_some_iff] at hex
  obtain ⟨v, hv, -⟩ := hex
  simp only [runOp, bind_ok] at e
  obtain ⟨c, hc, s1, hs1, e⟩ := e
  simp only [pure_ok] at e; subst e
  obtain ⟨rfl, hcl⟩ := cellAt_ok hc
  rw [← pow_add] at hv
  have h := put_keeps hk (img_lt hκ hcl hv) hs1 hwf
  exact ⟨h.w, h.next, h.cur, h.used⟩

theorem mul_keeps (hκ : κ ≤ 28) (hk : Keeps (2 ^ κ) a s) (hwf : s.mem.WF) {x y z : ℕ}
    {r' : Registers K}
    (hex : executeWith img.read ⟨g ^ s.pc, g ^ s.fp⟩ (.mulNative (g ^ x) (g ^ y) (g ^ z)) = some r')
    {s' : St} (e : runOp C s (.mul x y z) = .ok s') :
    Keeps (2 ^ κ) (a.add fun c ↦ c = s.fp + x ∨ c = s.fp + y ∨ c = s.fp + z) s' := by
  simp only [executeWith, Option.bind_eq_bind, Option.bind_eq_some_iff] at hex
  obtain ⟨vA, hA, vB, hB, vC, hC, -⟩ := hex
  simp only [runOp, bind_ok] at e
  obtain ⟨ca, hca, cb, hcb, cc, hcc, s1, hs1, e⟩ := e
  simp only [pure_ok] at e; subst e
  obtain ⟨m, hm, rfl⟩ := St.withMem_ok hs1
  obtain ⟨rfl, ha⟩ := cellAt_ok hca
  obtain ⟨rfl, hb⟩ := cellAt_ok hcb
  obtain ⟨rfl, hc⟩ := cellAt_ok hcc
  rw [← pow_add] at hA hB hC
  have h1 := img_lt hκ ha hA
  have h2 := img_lt hκ hb hB
  have h3 := img_lt hκ hc hC
  have key : ∃ m1, s.mem ≤ m1 ∧ m1.WF ∧ m1.used ≤ max s.mem.used (max (s.fp + x) (s.fp + y) + 1) ∧
      ∃ va vb m2, m1.read (s.fp + x) = .ok va ∧ m1.read (s.fp + y) = .ok vb ∧
        m1.put (s.fp + z) (va * vb) = .ok m2 ∧ m = (m2.ensure (s.fp + x)).ensure (s.fp + y) := by
    split_ifs at hm <;> simp only [bind_ok, pure_ok, throw_ok, false_and, exists_false] at hm
    all_goals first
      | (obtain ⟨m1, rfl, va, hva, vb, hvb, m2, hm2, rfl⟩ := hm
         exact ⟨_, Mem.le_refl _, hwf, le_max_left _ _, va, vb, m2, hva, hvb, hm2, rfl⟩)
      | (obtain ⟨m1, hm1, va, hva, vb, hvb, m2, hm2, rfl⟩ := hm
         have hu := Mem.put_used hm1
         exact ⟨m1, (put_le hwf hm1).1, (put_le hwf hm1).2, by omega, va, vb, m2, hva, hvb, hm2, rfl⟩)
  obtain ⟨m1, hle0, hwf0, hu0, va, vb, m2, hva, hvb, hm2, rfl⟩ := key
  obtain ⟨hle1, -, hput⟩ := Mem.put_ok hwf0 hm2
  have hu1 := Mem.put_used hm2
  refine ⟨fun c hc' ↦ ?_, hk.next, hk.cur, ?_⟩
  · simp only [Mem.written_ensure]
    rcases hc' with hc' | rfl | rfl | rfl
    · exact Mem.written_mono (Mem.le_trans hle0 hle1) (hk.w c hc')
    · exact Mem.written_mono hle1 (Mem.written_of_read hva)
    · exact Mem.written_mono hle1 (Mem.written_of_read hvb)
    · exact Mem.written_of_get hput
  · show ((m2.ensure _).ensure _).used ≤ _
    simp only [Mem.ensure_used]
    have := hk.used
    omega

theorem Mem.link_used (m : Mem) (x y : ℕ) : (m.link x y).used = max m.used (max x y + 1) := by
  obtain ⟨cells, vals, members, links, used⟩ := m
  unfold Mem.link
  dsimp only
  split
  · split_ifs <;> simp [Mem.merge_used]
  · simp [Mem.join_used]
  · simp [Mem.join_used]
  · simp [Mem.join_used]

theorem deref_keeps (hκ : κ ≤ 28) (hs : Fine (refMem img) s) (hk : Keeps (2 ^ κ) a s)
    {o1 o2 o3 : ℕ} {mode : DerefMode} {a' : Track}
    (ho : OpAt (refMem img) s.fp a (.deref o1 o2 o3 mode) a') {r' : Registers K}
    (hex : executeWith img.read ⟨g ^ s.pc, g ^ s.fp⟩ (.deref (g ^ o1) (g ^ o2) (g ^ o3) mode) = some r')
    {s' : St} (e : runOp C s (.deref o1 o2 o3 mode) = .ok s') : Keeps (2 ^ κ) a' s' := by
  obtain ⟨-, b, hb, hpb, rfl⟩ := ho
  simp only [executeWith, Option.bind_eq_bind, Option.bind_eq_some_iff] at hex
  obtain ⟨p', hp', u, -, v3, h3, v2, h2, -⟩ := hex
  simp only [runOp, bind_ok] at e
  obtain ⟨a1, ha1, p, hp, e⟩ := e
  split_ifs at e with hpk
  swap
  · simp [bind_ok] at e
  simp only [bind_ok] at e
  obtain ⟨⟨a2, s2⟩, hlog, a3, ha3, s3, hs3, e⟩ := e
  simp only [pure_ok] at e; subst e
  obtain ⟨-, hgb, ha2⟩ := St.derefCell_ok (St.good_of_fine hs) hlog
  obtain ⟨D, rfl⟩ := St.derefCell_dl hlog
  obtain ⟨m', hm', rfl⟩ := St.withMem_ok hs3
  obtain ⟨rfl, ha1l⟩ := cellAt_ok ha1
  obtain ⟨rfl, ha3l⟩ := cellAt_ok ha3
  dsimp only at ha3l hm'
  have hrd := refRd_img hκ img
  rw [← pow_add] at hp' h3
  have hpM : refMem img (s.fp + o1) = p := hs.agree.get _ _ (Mem.read_ok hp)
  have hp'M := (hrd _ _ (by rw [maxCells_eq] at ha1l; omega) hp').2
  rw [hpM] at hp'M hpb
  subst hp'M
  have hab : a2 = b := gpow_inj (by rw [maxCells_eq] at ha2; omega) (by rw [maxCells_eq] at hb; omega)
    (hgb.trans hpb)
  subst hab
  rw [← hgb] at h2
  have u1 := img_lt hκ ha1l hp'
  have u2 := img_lt hκ ha2 h2
  have u3 := img_lt hκ ha3l h3
  have hU := hk.used
  have fin : ∀ m0 : Mem, s.mem ≤ m0 → m0.used ≤ 2 ^ κ → ∀ P : ℕ → Prop,
      (∀ c, P c → m0.written c = true) → ∀ t : St,
      t.mem = ((m0.ensure (s.fp + o1)).ensure a2).ensure (s.fp + o3) → t.nextFree = s.nextFree →
      t.cursor = s.cursor → Keeps (2 ^ κ) (a.add P) t := fun m0 hle hu P hP t ht hn hc ↦
    ⟨fun c hc' ↦ by
      rw [ht]
      simp only [Mem.written_ensure]
      rcases hc' with hc' | hc'
      · exact Mem.written_mono hle (hk.w c hc')
      · exact hP c hc',
    hn.trans hk.next, fun n ↦ by rw [hc]; exact hk.cur n, by
      rw [ht]
      simp only [Mem.ensure_used]; omega⟩
  cases mode with
  | cell =>
    simp only at hm'
    split_ifs at hm' with hw2 hw3
    · simp only [bind_ok, pure_ok] at hm'
      obtain ⟨m0, hm0, rfl⟩ := hm'
      obtain ⟨h1, -, h3'⟩ := Mem.put_ok hs.agree.wf hm0
      have := Mem.put_used hm0
      refine fin m0 h1 (by omega) _ (fun c ⟨_, hc⟩ ↦ ?_) _ rfl rfl rfl
      rcases hc with rfl | rfl
      · exact Mem.written_mono h1 hw2
      · exact Mem.written_of_get h3'
    · simp only [bind_ok, pure_ok] at hm'
      obtain ⟨m0, hm0, rfl⟩ := hm'
      obtain ⟨h1, -, h3'⟩ := Mem.put_ok hs.agree.wf hm0
      have := Mem.put_used hm0
      refine fin m0 h1 (by omega) _ (fun c ⟨_, hc⟩ ↦ ?_) _ rfl rfl rfl
      rcases hc with rfl | rfl
      · exact Mem.written_of_get h3'
      · exact Mem.written_mono h1 hw3
    · simp only [bind_ok, pure_ok] at hm'
      obtain ⟨m0, rfl, rfl⟩ := hm'
      have h1 := (Mem.link_ok hs.agree.wf (Mem.get_of_not_written hw2) (Mem.get_of_not_written hw3)).1
      have := Mem.link_used s.mem a2 (s.fp + o3)
      refine fin _ h1 (by omega) _ (fun c ⟨hc, _⟩ ↦ ?_) _ rfl rfl rfl
      rcases hc with hc | hc
      · exact absurd (hk.w _ hc) hw2
      · exact absurd (hk.w _ hc) hw3
  | pc =>
    simp only [bind_ok, pure_ok] at hm'
    obtain ⟨m0, hm0, rfl⟩ := hm'
    obtain ⟨h1, -, h3'⟩ := Mem.put_ok hs.agree.wf hm0
    have := Mem.put_used hm0
    exact fin m0 h1 (by omega) _ (fun c (hc : c = _) ↦ hc ▸ Mem.written_of_get h3') _ rfl rfl rfl
  | fp =>
    simp only [bind_ok, pure_ok] at hm'
    obtain ⟨m0, hm0, rfl⟩ := hm'
    obtain ⟨h1, -, h3'⟩ := Mem.put_ok hs.agree.wf hm0
    have := Mem.put_used hm0
    exact fin m0 h1 (by omega) _ (fun c (hc : c = _) ↦ hc ▸ Mem.written_of_get h3') _ rfl rfl rfl

theorem jump_keeps (hκ : κ ≤ 28) (hk : Keeps (2 ^ κ) a s) {x y z : ℕ}
    {r' : Registers K}
    (hex : executeWith img.read ⟨g ^ s.pc, g ^ s.fp⟩ (.jump (g ^ x) (g ^ y) (g ^ z)) = some r')
    {s' : St} (e : runOp C s (.jump x y z) = .ok s') : Keeps (2 ^ κ) a s' := by
  simp only [executeWith, Option.bind_eq_bind, Option.bind_eq_some_iff] at hex
  obtain ⟨vA, hA, vB, hB, vC, hC, -⟩ := hex
  simp only [runOp, bind_ok] at e
  obtain ⟨ca, hca, cb, hcb, cc, hcc, wc, -, vc, -, wd, -, vd, -, wf, -, vf, -, s1, hs1, e⟩ := e
  obtain ⟨m, hm, rfl⟩ := St.withMem_ok hs1
  simp only [pure_ok] at hm; subst hm
  obtain ⟨rfl, ha⟩ := cellAt_ok hca
  obtain ⟨rfl, hb⟩ := cellAt_ok hcb
  obtain ⟨rfl, hc⟩ := cellAt_ok hcc
  rw [← pow_add] at hA hB hC
  have h1 := img_lt hκ ha hA
  have h2 := img_lt hκ hb hB
  have h3 := img_lt hκ hc hC
  have hk1 : Keeps (2 ^ κ) a
      { s with mem := ((s.mem.ensure (s.fp + x)).ensure (s.fp + y)).ensure (s.fp + z) } :=
    ⟨fun c hc' ↦ by simp only [Mem.written_ensure]; exact hk.w c hc', hk.next, hk.cur, by
      show (((s.mem.ensure _).ensure _).ensure _).used ≤ _
      simp only [Mem.ensure_used]; have := hk.used; omega⟩
  split_ifs at e
  · simp only [pure_ok] at e; subst e; exact ⟨hk1.w, hk1.next, hk1.cur, hk1.used⟩
  · simp only [bind_ok, pure_ok] at e
    obtain ⟨⟨pc', s2⟩, h2', ⟨fp', s3⟩, h3', rfl⟩ := e
    obtain ⟨D2, rfl⟩ := St.logOr_dl h2'
    obtain ⟨D3, rfl⟩ := St.logOr_dl h3'
    exact ⟨hk1.w, hk1.next, hk1.cur, hk1.used⟩

theorem foldlM_inv {α : Type} (f : Mem → α → Except Fault Mem) (P : Mem → Prop) :
    ∀ (l : List α), (∀ m x m', x ∈ l → P m → f m x = .ok m' → P m') →
      ∀ m m', P m → l.foldlM f m = .ok m' → P m'
  | [], _, m, m', h, e => by simp only [List.foldlM_nil, pure_ok] at e; exact e ▸ h
  | x :: l, hf, m, m', h, e => by
    rw [List.foldlM_cons, bind_ok] at e
    obtain ⟨m1, e1, e⟩ := e
    exact foldlM_inv f P l (fun m y m' hy ↦ hf m y m' (List.mem_cons_of_mem _ hy)) m1 m'
      (hf m x m1 (by simp) h e1) e

/-- The cells a `KECCAK` writes its output to are its output run's. -/
theorem kWrites_fst (m : Mem) (fp out : ℕ) (f : KeccakFlags) (output : KeccakState) :
    (kWrites m fp out f output).map (·.1) =
      (List.range (f.written)).map fun k ↦ fp + (out + k) := by
  unfold kWrites
  rcases hp : f.place with _ | c
  · simp [KeccakFlagBits.written, hp]
  · rw [kPlaced_fst]
    simp [KeccakFlagBits.written, hp]

/-- The words `mapM` reads, each at its index, are in order. -/
theorem mapM_range_reads {α : Type} {f : ℕ → Option α} (d : α) : ∀ {n : ℕ} {ws : List α},
    (List.range n).mapM f = some ws → ws.length = n ∧ ∀ k < n, f k = some (ws.getD k d)
  | 0, ws, h => by
    simp only [List.range_zero, List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h
    exact ⟨rfl, fun k hk ↦ absurd hk (Nat.not_lt_zero k)⟩
  | n + 1, ws, h => by
    rw [List.range_succ, List.mapM_append] at h
    simp only [List.mapM_cons, List.mapM_nil, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at h
    obtain ⟨as, has, b, ⟨b0, hb0, _, rfl, rfl⟩, rfl⟩ := h
    obtain ⟨hl, hk⟩ := mapM_range_reads d has
    refine ⟨by simp [hl], fun k hk' ↦ ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk' with hlt | rfl
    · rw [hk k hlt]
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_left (show k < as.length by omega)]
    · rw [hb0]
      simp [List.getD_eq_getElem?_getD, hl]

/-- The reference reads a `KECCAK`'s output run: a step of it that holds finds each of its cells. -/
theorem keccak_out_reads {om : Fin 4 → K} {otail ob8 ocap : K} {ox : Fin 2 → K} {f : KeccakFlags}
    {out : ℕ} {r r' : Registers K}
    (hex : executeWith img.read r (.keccak om otail ob8 ocap (g ^ out) ox f) = some r') :
    ∀ k < f.written, ∃ v, img.read (r.fp * (g ^ k * g ^ out)) = some v := by
  simp only [executeWith, Option.bind_eq_bind, Option.bind_eq_some_iff] at hex
  obtain ⟨cells, -, input, -, hrest⟩ := hex
  intro k hk
  rcases hp : f.place with _ | c
  · rw [hp] at hrest
    have h : ∀ c : Fin 13, c.val < f.written →
        img.read (r.fp * (g ^ c.val * g ^ out)) = some (cellsOfState (keccakF1600 input) f.outOdd c) := by
      by_contra hP
      simp [guard, hP] at hrest
    have hk13 : k < 13 := Nat.lt_of_lt_of_le hk (kWritten_le f)
    exact ⟨_, h ⟨k, hk13⟩ hk⟩
  · rw [hp] at hrest
    simp only [Option.bind_eq_some_iff] at hrest
    obtain ⟨ws, hws, -⟩ := hrest
    have hn : f.written = placedCells c := by simp [KeccakFlagBits.written, hp]
    obtain ⟨-, hrd⟩ := mapM_range_reads 0 hws
    exact ⟨_, hrd k (hn ▸ hk)⟩

theorem keccak_keeps (hκ : κ ≤ 28) (hk : Keeps (2 ^ κ) a s) (hwf : s.mem.WF) {om : Fin 4 → K}
    {otail ob8 ocap : K} {ox : Fin 2 → K} {f : KeccakFlags} {L : List ℕ} {out : ℕ}
    (hL : List.Forall₂ (fun c k ↦ g ^ k = keccakInputCellOffset om otail ob8 ocap ox c)
      (List.finRange 17) L) {r' : Registers K}
    (hex : executeWith img.read ⟨g ^ s.pc, g ^ s.fp⟩
      (.keccak om otail ob8 ocap (g ^ out) ox f) = some r')
    {s' : St} (e : runOp C s (.keccak L.toArray out f) = .ok s') :
    Keeps (2 ^ κ) (a.add fun c ↦ ∃ k < f.written, c = s.fp + (out + k)) s' := by
  have hout := keccak_out_reads hex
  simp only [executeWith, Option.bind_eq_bind, Option.bind_eq_some_iff] at hex
  obtain ⟨inp, hinp, -⟩ := hex
  have hinp := readCells_some hinp
  obtain ⟨cells, output, m1, hrlt, -, -, -, hwlt, -, hm1, rfl⟩ := keccak_ok e
  have hlL : L.length = 17 := by rw [← hL.length_eq, List.length_finRange]
  have hreadsU : ∀ x ∈ kReads s.fp L.toArray, x < 2 ^ κ := by
    intro x hx
    have hxl := hrlt x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hi
    have hjL : j < L.length := by simpa using hj
    have hj' : j < 17 := hlL ▸ hjL
    have h1 := forall₂_getElem hL (i := j) (by simp [hj']) hjL
    have hr := hinp ((List.finRange 17)[j]'(by simp [hj']))
    rw [← h1, ← pow_add] at hr
    exact img_lt hκ (by simpa using hxl) (by simpa using hr)
  have houtU : ∀ k < f.written, s.fp + (out + k) < 2 ^ κ := by
    intro k hk'
    obtain ⟨v, hv⟩ := hout k hk'
    have hc : s.fp + (out + k) < maxCells := hwlt _ (by
      rw [kWrites_fst]; exact List.mem_map.mpr ⟨k, List.mem_range.mpr hk', rfl⟩)
    rw [← pow_add, ← pow_add, show s.fp + (k + out) = s.fp + (out + k) by omega] at hv
    exact img_lt hκ hc hv
  obtain ⟨hle1, -, hputs⟩ := Mem.foldlM_ok _ (fun (x : ℕ × E) (m : Mem) ↦ m.written x.1 = true)
    (fun _ _ _ h hle ↦ Mem.written_mono hle h)
    (fun _ x _ hm h ↦ ⟨(Mem.put_ok hm h).1, (Mem.put_ok hm h).2.1,
      Mem.written_of_get (Mem.put_ok hm h).2.2⟩) _ s.mem m1 hwf hm1
  have hu1 : m1.used ≤ 2 ^ κ := foldlM_inv _ (fun m ↦ m.used ≤ 2 ^ κ) _
    (fun m x m' hx hm h ↦ by
      rw [Mem.put_used h]
      have hx1 : x.1 ∈ (kWrites s.mem s.fp out f output).map (·.1) := List.mem_map_of_mem hx
      rw [kWrites_fst] at hx1
      obtain ⟨k, hk', hkx⟩ := List.mem_map.mp hx1
      have := houtU k (List.mem_range.mp hk')
      omega) s.mem m1 hk.used hm1
  refine ⟨fun c hc' ↦ ?_, hk.next, hk.cur, ?_⟩
  · rw [foldl_ensure_written]
    rcases hc' with hc' | ⟨k, hk', rfl⟩
    · exact Mem.written_mono hle1 (hk.w c hc')
    · have hmem : s.fp + (out + k) ∈ (kWrites s.mem s.fp out f output).map (·.1) := by
        rw [kWrites_fst]; exact List.mem_map.mpr ⟨k, List.mem_range.mpr hk', rfl⟩
      obtain ⟨x, hx, hx1⟩ := List.mem_map.mp hmem
      have := hputs x hx
      rwa [hx1] at this
  · exact foldl_ensure_used _ _ hu1 hreadsU

/-- **An instruction keeps the track**: what it needs on the track holds, and it writes what the
track adds. -/
theorem runOp_keeps (hκ : κ ≤ 28) (hs : Fine (refMem img) s) (hk : Keeps (2 ^ κ) a s)
    {ins : LeanIsaInstruction} {op : Op} (hop : OpOf ins op) {a' : Track}
    (ho : OpAt (refMem img) s.fp a op a') {r' : Registers K}
    (hex : executeWith img.read ⟨g ^ s.pc, g ^ s.fp⟩ ins = some r') {s' : St}
    (e : runOp C s op = .ok s') : Keeps (2 ^ κ) a' s' := by
  have hwf := hs.agree.wf
  cases op <;> cases ins <;> simp only [OpOf] at hop
  · obtain ⟨rfl, rfl, rfl⟩ := hop
    obtain ⟨-, -, rfl⟩ := ho
    exact xor_keeps hκ hk hwf hex e
  · obtain ⟨rfl, rfl, rfl⟩ := hop
    obtain ⟨-, rfl⟩ := ho
    exact mul_keeps hκ hk hwf hex e
  · obtain ⟨rfl, rfl⟩ := hop
    cases ho
    exact set_keeps hκ hk hwf hex e
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := hop
    exact deref_keeps hκ hs hk ho hex e
  · obtain ⟨rfl, rfl, rfl⟩ := hop
    obtain ⟨-, -, -, -, rfl⟩ := ho
    exact jump_keeps hκ hk hex e
  · obtain ⟨rfl, rfl, l, rfl, hl⟩ := hop
    obtain ⟨-, -, rfl⟩ := ho
    exact keccak_keeps hκ hk hwf hl hex e

/-- What an instruction needs, from the track. -/
theorem opModed_of_at {M : ℕ → E} {U : ℕ} (hs : Fine M s) (hk : Keeps U a s) {op : Op} {a' : Track}
    (ho : OpAt M s.fp a op a') : OpModed M s op := by
  cases op with
  | xor x y z => exact ⟨hk.w _ ho.1, hk.w _ ho.2.1⟩
  | mul x y z =>
    rcases ho.1 with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact Or.inl ⟨hk.w _ h1, hk.w _ h2⟩
    · exact Or.inr (Or.inl ⟨hk.w _ h1, hk.w _ h2, h3⟩)
    · exact Or.inr (Or.inr ⟨hk.w _ h1, hk.w _ h2, h3⟩)
  | set o k => trivial
  | deref o1 o2 o3 mode =>
    obtain ⟨h1, b, hb, hpb, -⟩ := ho
    exact ⟨hk.w _ h1, b, hb, hpb⟩
  | jump c d f => exact ⟨hk.w _ ho.1, hk.w _ ho.2.1, hk.w _ ho.2.2.1, ho.2.2.2.1⟩
  | keccak ins out f => exact ⟨fun c ↦ hk.w _ (ho.1 c), ho.2.1 s rfl hs.agree hk.w⟩

end Ops

/-! ## What a hint needs, from the track -/

section HintOk

variable {C : Ctx} {M : ℕ → E} {U : ℕ} {a : Track} {s : St}

theorem Keeps.lt (hs : Fine M s) (hk : Keeps U a s) {c : ℕ} (hc : a.W c) : c < maxCells :=
  lt_of_lt_of_le (hs.agree.wf.get_lt (Mem.get_of_written (hk.w c hc)).choose_spec) hs.agree.used

theorem allocOk_of (hk : Keeps U a s) {ptr size : ℕ} (ha : AllocA M U a (s.fp + ptr) size) :
    AllocOk M s ptr size := by
  obtain ⟨hp, -, hn, hU, hM⟩ := ha
  exact ⟨hp, by rw [hk.next]; omega, by rw [hk.next]; exact hM⟩

theorem runOk_of {b : ℕ} {vs : List E} (h : RunA M U b vs) : RunOk M b vs := fun k hk ↦
  ⟨by have := h k hk; omega, (h k hk).2.2⟩

theorem destOk_of (hs : Fine M s) (hk : Keeps U a s) {P : ℕ → Prop} {b : ℕ} {d : BitsDest}
    (hd : DestA M a s.fp b d) (hP : P b) : DestOk s P d := by
  cases d with
  | stack base =>
    have hd' : b = s.fp + base := hd
    show P (s.fp + base)
    rw [← hd']
    exact hP
  | heap ptr => exact ⟨b, hk.ptr hs hd, hP⟩

theorem streamNext_of (hk : Keeps U a s) {name : String} {e : List E} (h : StreamA C a name e) :
    StreamNext C s name e := by
  obtain ⟨entries, h1, h2⟩ := h
  exact ⟨entries, h1, by rw [hk.cur]; exact h2⟩

theorem log2CeilOf_eq (hs : Fine M s) (hk : Keeps U a s) {b nbits : ℕ}
    (hw : ∀ j < nbits, a.W (b + j)) : log2CeilOf s.mem b nbits = log2CeilM M b nbits := by
  unfold log2CeilOf log2CeilM
  rw [List.foldl_ext _ _ _ fun w j hj ↦ by rw [hk.peek hs (hw j (List.mem_range.mp hj))]]

/-- **A hint's needs hold** where its track's do. -/
theorem hintOk_of_at (hs : Fine M s) (hk : Keeps U a s) {h : Hint} {a' : Track}
    (hh : HintAt C M U s.fp a h a') : HintOk C M s h := by
  cases h with
  | frameAddress offset => exact hh.1
  | alloc ptr size => exact allocOk_of hk hh.1
  | allocDyn ptr size =>
    obtain ⟨n, hp, ha, -⟩ := hh
    exact ⟨n, hk.ptr hs hp, allocOk_of hk ha⟩
  | allocArm ptr sel sizes =>
    obtain ⟨k, n, hp, hkn, ha, -⟩ := hh
    exact ⟨k, n, hk.ptr hs hp, hkn, allocOk_of hk ha⟩
  | cellAddress ptr cell =>
    obtain ⟨h1, h2, -, h3, -⟩ := hh
    exact ⟨h1, h2, h3⟩
  | allocFrames ptr size stop startInverse tail =>
    obtain ⟨v, n, hw, hv, hvn, hn, ha, -⟩ := hh
    exact ⟨v, n, by rw [hk.peek hs hw, hv], hvn, hn, allocOk_of hk ha⟩
  | witnessStack name base len =>
    obtain ⟨e, he, hl, hpos, hr, -⟩ := hh
    exact ⟨e, streamNext_of hk he, hl, hpos, runOk_of hr⟩
  | witnessHeap name ptr lo len =>
    obtain ⟨b, e, hp, he, hl, hpos, hr, -⟩ := hh
    exact ⟨b, e, hk.ptr hs hp, streamNext_of hk he, hl, hpos, runOk_of hr⟩
  | log2Ceil bits dst nbits floor =>
    obtain ⟨b, hd, hw, hb, hdst, -, hM, -⟩ := hh
    exact destOk_of (P := fun b ↦ b + nbits ≤ maxCells ∧ s.fp + dst < maxCells ∧
      M (s.fp + dst) = ofK (g ^ max (log2CeilOf s.mem b nbits) floor)) hs hk hd
      ⟨hb, hdst, by rw [log2CeilOf_eq hs hk hw]; exact hM⟩
  | bitDecompose value bits nbits =>
    obtain ⟨hw, hpos, b, hd, hr, -⟩ := hh
    refine ⟨hk.lt hs hw, hpos, destOk_of hs hk hd ?_⟩
    rw [hk.peek hs hw]
    exact runOk_of hr
  | bitDecomposeExp value bits nbits =>
    obtain ⟨hn, hpos, n, b, hw, hv, hnb, hd, hr, -⟩ := hh
    exact ⟨hn, hpos, n, ⟨by rw [hk.peek hs hw, hv], hnb⟩, destOk_of hs hk hd (runOk_of hr)⟩
  | windowsExp value dest pos start width count =>
    obtain ⟨hw, hpos, b, hd, -, hr, -⟩ := hh
    refine ⟨hk.lt hs hw, hpos, destOk_of hs hk hd ?_⟩
    rw [hk.peek hs hw]
    exact runOk_of hr
  | digitDecomposeExp value dst nbits ndigits digitBits start startCell =>
    obtain ⟨hn, hpos, n, st, b, hw, hv, hnb, hst, hd, hr, -⟩ := hh
    refine ⟨hn, hpos, n, st, ⟨by rw [hk.peek hs hw, hv], hnb⟩, ?_, destOk_of hs hk hd (runOk_of hr)⟩
    cases startCell with
    | none => exact hst
    | some c =>
      obtain ⟨hwc, hvc, hst⟩ := hst
      exact ⟨by rw [hk.peek hs hwc, hvc], hst⟩
  | fieldLimbs value base len =>
    obtain ⟨hw, hpos, hr, -⟩ := hh
    refine ⟨hk.lt hs hw, hpos, ?_⟩
    rw [hk.peek hs hw]
    exact runOk_of hr
  | inverse value dst =>
    obtain ⟨hw, hd, -, hM, -⟩ := hh
    refine ⟨hk.lt hs hw, hd, ?_⟩
    rw [hk.peek hs hw]
    exact hM

end HintOk
/-! ## The run -/

section Run

variable {prog : LeanIsaProgram} {κ : ℕ} {img : MemoryImage κ} {adv : Advice} {n : ℕ}

/-- The invariant: on the executor's tables, the state keeps a track the rest of the reference
run is tracked from. -/
def TrackInv (prog : LeanIsaProgram) (img : MemoryImage κ) (adv : Advice) (n : ℕ) (s : St) : Prop :=
  ∀ C, Ctx.of prog adv = .ok C → ∃ a, Keeps (2 ^ κ) a s ∧ TRun prog img C (n - s.steps) s.pc s.fp a

/-- The hints of a tracked step meet their needs and keep the track; the instruction is left to
`k` at the state they reach. -/
theorem stepOk_of_hints {C : Ctx} {M : ℕ → E} {U : ℕ} {Inv : St → Prop} {op : Op} :
    ∀ (l : List Hint) (s : St) (a a1 : Track), Fine M s → Keeps U a s →
      HintsAt C M U s.fp a l a1 →
      (∀ s1, Moves M s s1 → Keeps U a1 s1 → StepOk C M Inv op [] s1) → StepOk C M Inv op l s
  | [], s, a, a1, hs, hk, hh, k => by
    cases hh
    exact k s ⟨hs, Mem.le_refl _, rfl, rfl, rfl⟩ hk
  | h :: l, s, a, a1, hs, hk, ⟨a', hh, hl⟩, k =>
    ⟨hintOk_of_at hs hk hh, fun s' e m ↦ stepOk_of_hints l s' a' a1 m.fine (runHint_keeps hs hk hh e)
      (by rw [m.fp]; exact hl) fun s1 m1 hk1 ↦ k s1 (m.trans m1) hk1⟩

theorem trackInv_rule (hκ : κ ≤ 28) {C : Ctx} (hC : Ctx.of prog adv = .ok C) :
    InvRule prog img n C (refMem img) (TrackInv prog img adv n) := by
  obtain ⟨hsize, hdecC⟩ := ctx_of_spec hC
  have hsz : C.ops.size ≤ 2 ^ 30 := hsize ▸ Nat.pow_le_pow_right (by norm_num) prog.logSize_le
  intro s op hinv hs hon hop
  obtain ⟨a, hk, ht⟩ := hinv C hC
  obtain ⟨hlt, hrun⟩ := hon
  obtain ⟨j, hj⟩ : ∃ j, n - s.steps = j + 1 := ⟨n - s.steps - 1, by omega⟩
  rw [hj] at ht hrun
  cases ht with
  | step hop' hh ho hnext =>
  rename_i a1 a2 op'
  rw [hop] at hop'
  cases hop'
  have hpc : s.pc < C.ops.size := by
    obtain ⟨h, -⟩ := Array.getElem?_eq_some_iff.mp hop
    exact h
  have hpc2 : s.pc < 2 ^ prog.logSize := hsize ▸ hpc
  have hne : (⟨g ^ s.pc, g ^ s.fp⟩ : Registers K) ≠ Registers.final prog := fun h ↦ by
    rw [run_succ, ite_eq_left h] at hrun; cases hrun
  rw [run_succ_of_ne_final hne, Option.bind_eq_bind, Option.bind_eq_some_iff] at hrun
  obtain ⟨r1, hstep, hrun1⟩ := hrun
  have hstep' := hstep
  rw [step_of_fetch_eq_some (prog.fetch_gpow ⟨s.pc, hpc2⟩), LeanVM.Semantics.execute] at hstep
  have hOp : OpOf (prog.instructions ⟨s.pc, hpc2⟩) op := by
    have := hdecC s.pc hpc2 hpc
    rwa [show C.ops[s.pc] = op from (Array.getElem?_eq_some_iff.mp hop).2] at this
  refine stepOk_of_hints _ s a a1 hs hk hh fun s1 m1 hk1 ↦ ⟨?_, fun s' e hf' hle' ↦ ?_⟩
  · exact opModed_of_at m1.fine hk1 (by rw [m1.fp]; exact ho)
  · have hex : executeWith img.read ⟨g ^ s1.pc, g ^ s1.fp⟩ (prog.instructions ⟨s.pc, hpc2⟩) =
        some r1 := by rw [m1.pc, m1.fp]; exact hstep
    obtain ⟨s2, e2, d2⟩ := runOp_complete m1.fine (refRd_img hκ img) hOp
      (by rw [← (Array.getElem?_eq_some_iff.mp hop).2]; exact ctx_small hC s.pc hpc)
      (by rw [m1.pc]; exact hpc) hsz (nextOk_of_run hsize hrun1) hex
      (opModed_of_at m1.fine hk1 (by rw [m1.fp]; exact ho))
    rw [e] at e2
    cases e2
    have hk2 := runOp_keeps (C := C) hκ m1.fine hk1 hOp (by rw [m1.fp]; exact ho) hex e
    intro C' hC'
    rw [hC] at hC'
    cases hC'
    refine ⟨a2, ⟨hk2.w, hk2.next, hk2.cur, hk2.used⟩, ?_⟩
    have hsteps : (s'.steps + 1 : ℕ) = s.steps + 1 := by rw [d2.steps, m1.steps]
    dsimp only
    rw [show n - (s'.steps + 1) = j by omega]
    refine hnext s'.pc s'.fp ?_ d2.pc hf'.fp
    rw [hstep', ← d2.regs]

/-- **The executor follows a tracked reference run**: on a valid execution of `n ≤ maxSteps` steps
over `2^κ ≤ 2^28` words whose instructions decode, with `main`'s frame within the reference's
words, a run tracked from the public input's two cells, the bump pointer at `main`'s frame and
every stream at its first entry gives the executor's execution: `n` steps, the reference's
opcode counts, and memory of at most `2^κ` words. -/
theorem execute_of_track {input : PublicInput} (hκ : κ ≤ 28) (hn : n ≤ maxSteps)
    (hval : ValidExecution prog input ⟨κ, img, n⟩) (hdec : ∀ i, Decodable (prog.instructions i))
    (hmain : adv.mainFrame < 2 ^ κ) (h2 : 2 ≤ 2 ^ κ)
    (ht : ∀ C, Ctx.of prog adv = .ok C → TRun prog img C n 0 0 ⟨(· < 2), adv.mainFrame, fun _ ↦ 0⟩) :
    ∃ t, execute prog input adv = .ok t ∧ t.stepCount = n ∧
      (∀ op, t.opcodeCount op = (⟨κ, img, n⟩ : Execution prog).opcodeCount op) ∧ t.logMemorySize ≤ κ := by
  have hmc : adv.mainFrame < maxCells := by
    have : 2 ^ κ ≤ 2 ^ 28 := Nat.pow_le_pow_right (by norm_num) hκ
    rw [maxCells_eq]; omega
  have hinit : ∀ C m, Ctx.of prog adv = .ok C → initMem adv input = .ok m →
      TrackInv prog img adv n (initSt C adv m) := by
    intro C m hC hm C' hC'
    rw [hC] at hC'
    cases hC'
    unfold initMem at hm
    obtain ⟨m1, e1, e2⟩ : ∃ m1, (⟨#[], #[], #[], #[], max adv.mainFrame 2⟩ : Mem).put 0 input.word0 =
        .ok m1 ∧ m1.put 1 input.word1 = .ok m := by
      revert hm
      cases (⟨#[], #[], #[], #[], max adv.mainFrame 2⟩ : Mem).put 0 input.word0 with
      | error e => intro hm; cases hm
      | ok m1 => intro hm; exact ⟨m1, rfl, hm⟩
    obtain ⟨hle1, hwf1, hg1⟩ := Mem.put_ok ⟨fun c k h ↦ by simp [Mem.cellOf] at h,
      fun c h ↦ by simp [Mem.cellOf] at h⟩ e1
    obtain ⟨hle2, -, hg2⟩ := Mem.put_ok hwf1 e2
    refine ⟨_, ⟨fun c hc ↦ ?_, rfl, fun _ ↦ by simp [initSt], ?_⟩, ht C hC⟩
    · show m.written c = true
      have hc' : c < 2 := hc
      interval_cases c
      · exact Mem.written_mono hle2 (Mem.written_of_get hg1)
      · exact Mem.written_of_get hg2
    · show m.used ≤ 2 ^ κ
      rw [Mem.put_used e2, Mem.put_used e1]
      dsimp only
      omega
  obtain ⟨t, he, hn', -, hops, s, hinv, hlog⟩ := execute_complete_inv (Inv := TrackInv prog img adv n)
    hκ hn hval hdec hmc hinit (fun C hC ↦ trackInv_rule hκ hC)
  obtain ⟨C, hC⟩ := ctx_of_complete (adv := adv) hdec
  obtain ⟨a, hk, -⟩ := hinv C hC
  exact ⟨t, he, hn', hops, hlog ▸ log2_nextPowerOfTwo_le hk.used⟩

end Run

end

end LeanVM.Prover.Exec

/-- info: 'LeanVM.Prover.Exec.execute_of_track' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Prover.Exec.execute_of_track
