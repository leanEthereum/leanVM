module

public import LeanVM.Prover.ExecuteCompleteMem
public import LeanVM.Prover.ExecuteHint
public import LeanVM.Prover.ExecuteOp
import LeanVM.Prover.ExecuteKeccak

/-!
# The executor's links agree, and its memory stays within `maxCells`

`Mem.Sound m`: `m` agrees with its own reads (`Agree m m.peek`): its classes are recorded, every
link's two cells are in one class, and `used ≤ maxCells`. A successful hint or instruction keeps it
(`runHint_sound`, `runOp_sound`): every cell they touch is checked below `maxCells`, and a link only
joins or merges classes. So the executor needs no check at the end of a run.
-/

namespace LeanVM.Prover.Exec

open LeanVM.Parameters LeanVM.Semantics

@[expose] public section

/-- The memory agrees with its own reads. -/
abbrev Mem.Sound (m : Mem) : Prop := Agree m m.peek

/-- An agreement with any reference gives one with the memory's own reads. -/
theorem Agree.self {m : Mem} {M : ℕ → E} (h : Agree m M) : m.Sound :=
  ⟨⟨h.wf, fun _ _ hv ↦ Mem.peek_of_get hv,
    fun c d k hc hd ↦ by unfold Mem.peek; rw [SameCls.get_eq ⟨k, hc, hd⟩],
    h.mem, h.size, h.tsize, h.tagged, h.used⟩,
    fun p hp ↦ ⟨by unfold Mem.peek; rw [(h.links p hp).2.get_eq], (h.links p hp).2⟩⟩

/-- A sound memory agrees with the reads of an extension keeping its classes. -/
theorem Mem.Sound.transfer {m m' : Mem} (h : m.Sound) (hle : m ≤ m')
    (hcls : ∀ d k, m.cellOf d = .cls k → m'.cellOf d = .cls k) : Agree m m'.peek :=
  ⟨⟨h.wf, fun c v hv ↦ Mem.peek_of_get (hle.get c v hv),
    fun c d k hc hd ↦ by unfold Mem.peek; rw [SameCls.get_eq ⟨k, hcls c k hc, hcls d k hd⟩],
    h.mem, h.size, h.tsize, h.tagged, h.used⟩,
    fun p hp ↦ by
      obtain ⟨k, h1, h2⟩ := (h.links p hp).2
      exact ⟨by unfold Mem.peek; rw [SameCls.get_eq ⟨k, hcls _ k h1, hcls _ k h2⟩], k, h1, h2⟩⟩

/-- `put` keeps every class. -/
theorem Mem.put_cls {m m' : Mem} {c d k : ℕ} {v : E} (e : m.put c v = .ok m')
    (h : m.cellOf d = .cls k) : m'.cellOf d = .cls k := by
  simp only [Mem.put] at e
  have h1 : (m.ensure c).cellOf d = .cls k := h
  generalize m.ensure c = m1 at h1 e
  obtain ⟨cells, vals, members, links, used, tags⟩ := m1
  simp only at e
  split at e
  · split_ifs at e
    simp only [pure_ok] at e; subst e; exact h1
  · split at e
    · split_ifs at e
      simp only [pure_ok] at e; subst e; exact h1
    · split_ifs at e
      simp only [pure_ok] at e; subst e; exact h1
  · rename_i hx1 hx2
    simp only [pure_ok] at e; subst e
    rw [Mem.cellOf_setCell]
    split_ifs with hdc
    · subst hdc
      rw [Mem.cellOf_mk] at h1
      cases hcd : cells[d]? with
      | none => rw [hcd] at h1; cases h1
      | some x =>
        rw [hcd] at h1
        cases h1
        exact absurd hcd (hx2 k)
    · exact h1

theorem Mem.Sound.ensure {m : Mem} (h : m.Sound) {c : ℕ} (hc : c < maxCells) :
    (m.ensure c).Sound :=
  (Agree.ensure h hc).self

theorem Mem.Sound.foldl_ensure {m : Mem} (h : m.Sound) (l : List ℕ) (hl : ∀ c ∈ l, c < maxCells) :
    (l.foldl Mem.ensure m).Sound :=
  (Agree.foldl_ensure l m h hl).self

theorem Mem.Sound.put {m m' : Mem} {c : ℕ} {v : E} (h : m.Sound) (hc : c < maxCells)
    (e : m.put c v = .ok m') : m'.Sound := by
  obtain ⟨hle, -, hget⟩ := Mem.put_ok h.wf e
  obtain ⟨m'', e', h', -, -⟩ :=
    (h.transfer hle fun _ _ hd ↦ Mem.put_cls e hd).put (Mem.peek_of_get hget) hc
      (Mem.put_tokenOf_of_ok e)
  obtain rfl : m' = m'' := Except.ok.inj (e.symm.trans e')
  exact h'.self

theorem Mem.Sound.putToken {m m' : Mem} {c j : ℕ} (h : m.Sound) (hc : c < maxCells)
    (e : m.putToken c j = .ok m') : m'.Sound := by
  obtain ⟨hg, ht⟩ := Mem.putToken_pre e
  obtain ⟨m'', e', h', -, -⟩ := Agree.putToken h hc hg ht (j := j)
  obtain rfl : m' = m'' := Except.ok.inj (e.symm.trans e')
  exact h'.self

theorem Mem.Sound.link {m : Mem} (h : m.Sound) {a b : ℕ} (ha : m.get a = none)
    (hb : m.get b = none) (hau : a < maxCells) (hbu : b < maxCells) : (m.link a b).Sound :=
  (Agree.link h ha hb (by simp only [Mem.peek, ha, hb]) hau hbu).self

/-- A fold whose every step keeps soundness. -/
theorem Mem.Sound.foldlM {α : Type} (f : Mem → α → Except Fault Mem) (P : α → Prop)
    (hf : ∀ m x m', m.Sound → P x → f m x = .ok m' → m'.Sound) :
    ∀ (l : List α) (m m' : Mem), m.Sound → (∀ x ∈ l, P x) → l.foldlM f m = .ok m' → m'.Sound
  | [], m, m', h, _, e => by
    simp only [List.foldlM_nil, pure_ok] at e; subst e; exact h
  | x :: l, m, m', h, hl, e => by
    rw [List.foldlM_cons, bind_ok] at e
    obtain ⟨m1, e1, e⟩ := e
    exact Mem.Sound.foldlM f P hf l m1 m' (hf m x m1 h (hl x (List.mem_cons_self ..)) e1)
      (fun y hy ↦ hl y (List.mem_cons_of_mem _ hy)) e

theorem Mem.Sound.putRun {m m' : Mem} {b : ℕ} {vs : List E} (h : m.Sound)
    (hb : b + vs.length ≤ maxCells) (e : putRun b vs m = .ok m') : m'.Sound := by
  unfold Exec.putRun at e
  refine Mem.Sound.foldlM _ (fun x : E × ℕ ↦ x.2 < vs.length) (fun m x m' hm hx e ↦ ?_) _ m m' h
    (fun x hx ↦ ?_) e
  · obtain ⟨v, k⟩ := x
    exact hm.put (by dsimp only at hx; omega) e
  · obtain ⟨v, k⟩ := x
    exact (List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp hx)).1

/-! ## Copies and operands -/

/-- Links agree in `M`: what a final memory's links give. -/
def LinksAgree (M : Mem) : Prop := ∀ p ∈ M.links, M.peek p.1 = M.peek p.2

theorem Mem.peek_eq_of_le {m M : Mem} (hM : m ≤ M) {c : ℕ} {v : E} (h : m.get c = some v) :
    M.peek c = v := by
  rw [Mem.peek, hM.get c v h]; rfl

/-- **A copy** extends the memory, keeps it sound, covers both cells, and makes them read alike in
every extension whose links agree. -/
theorem Mem.copy_spec {m m' : Mem} {src dst : ℕ} (h : m.Sound) (hs : src < maxCells)
    (hd : dst < maxCells) (e : m.copy src dst = .ok m') :
    m ≤ m' ∧ m'.Sound ∧ src < m'.used ∧ dst < m'.used ∧
      ∀ M, m' ≤ M → LinksAgree M → M.peek dst = M.peek src := by
  unfold Mem.copy at e
  cases hg : m.get src with
  | some v =>
    rw [hg] at e
    obtain ⟨hle, hwf, hput⟩ := Mem.put_ok h.wf e
    exact ⟨hle, h.put hd e, lt_of_lt_of_le (h.wf.get_lt hg) hle.used, hwf.get_lt hput,
      fun M hM _ ↦ by
        rw [Mem.peek_eq_of_le hM hput, Mem.peek_eq_of_le (Mem.le_trans hle hM) hg]⟩
  | none =>
    rw [hg] at e
    dsimp only at e
    split_ifs at e with hc
    simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at hc
    simp only [pure_ok] at e; subst e
    have hgd : m.get dst = none := Mem.get_of_not_written hc.1
    obtain ⟨h1, -, h3, h4, h5⟩ := Mem.link_ok h.wf hg hgd hc.2 ⟨h.mem, h.tsize⟩
    exact ⟨h1, h.link hg hgd hs hd, h4, h5, fun M hM hL ↦ (hL _ (hM.links _ h3)).symm⟩

theorem Mem.operand_ok {m : Mem} {c : ℕ} {x : Option E} (e : m.operand c = .ok x) :
    m.get c = x ∧ m.held c = true := by
  unfold Mem.operand at e
  split at e
  · rename_i v hv
    simp only [pure_ok] at e; subst e
    exact ⟨hv, by simp [Mem.held, Mem.written, hv]⟩
  · rename_i hv
    split_ifs at e with ht
    simp only [pure_ok] at e; subst e
    exact ⟨hv, by simp [Mem.held, ht]⟩

/-- What a binary instruction's operand step gives: the result cell's value combines the
operands'. -/
structure BinOut (m0 : Mem) (ca cb cc : ℕ) (op : E → E → E) (m1 : Mem) : Prop where
  le : m0 ≤ m1
  sound : m1.Sound
  ua : ca < m1.used
  ub : cb < m1.used
  uc : cc < m1.used
  val : ∀ M, m1 ≤ M → LinksAgree M → M.peek cc = op (M.peek ca) (M.peek cb)

/-- **The operand step of a `XOR` or a `MUL`** (`Mem.combine`): a value combined, or a token
copied across the identity. -/
theorem combine_spec {m0 m1 : Mem} {ca cb cc : ℕ} {op : E → E → E} {one : E}
    (hone : ∀ x, op x one = x ∧ op one x = x) (h : m0.Sound) (hA : ca < maxCells)
    (hB : cb < maxCells) (hC : cc < maxCells) (e : m0.combine op one ca cb cc = .ok m1) :
    BinOut m0 ca cb cc op m1 := by
  unfold Mem.combine at e
  simp only [bind_ok] at e
  obtain ⟨x, hx, y, hy, e⟩ := e
  obtain ⟨hgx, -⟩ := Mem.operand_ok hx
  obtain ⟨hgy, -⟩ := Mem.operand_ok hy
  rcases x with _ | va <;> rcases y with _ | vb <;> dsimp only at e
  · cases e
  · split_ifs at e with h1
    subst h1
    obtain ⟨l1, s1, u1, u2, v⟩ := Mem.copy_spec h hA hC e
    exact ⟨l1, s1, u1, lt_of_lt_of_le (h.wf.get_lt hgy) l1.used, u2,
      fun M hM hL ↦ by rw [v M hM hL, Mem.peek_eq_of_le (Mem.le_trans l1 hM) hgy, (hone _).1]⟩
  · split_ifs at e with h1
    subst h1
    obtain ⟨l1, s1, u1, u2, v⟩ := Mem.copy_spec h hB hC e
    exact ⟨l1, s1, lt_of_lt_of_le (h.wf.get_lt hgx) l1.used, u1, u2,
      fun M hM hL ↦ by rw [v M hM hL, Mem.peek_eq_of_le (Mem.le_trans l1 hM) hgx, (hone _).2]⟩
  · obtain ⟨l1, w1, hput⟩ := Mem.put_ok h.wf e
    exact ⟨l1, h.put hC e, lt_of_lt_of_le (h.wf.get_lt hgx) l1.used,
      lt_of_lt_of_le (h.wf.get_lt hgy) l1.used, w1.get_lt hput, fun M hM _ ↦ by
        rw [Mem.peek_eq_of_le hM hput, Mem.peek_eq_of_le (Mem.le_trans l1 hM) hgx,
          Mem.peek_eq_of_le (Mem.le_trans l1 hM) hgy]⟩

/-- **A successful `XOR`**: its result cell holds the sum in every extension whose links agree. -/
theorem xor_run {C : Ctx} {s s' : St} {a b c : ℕ} (h : s.mem.Sound)
    (e : runOp C s (.xor a b c) = .ok s') :
    ∃ m1, BinOut s.mem (s.fp + a) (s.fp + b) (s.fp + c) (· + ·) m1 ∧
      s' = { s with mem := (m1.ensure (s.fp + a)).ensure (s.fp + b), pc := s.pc + 1 } ∧
      s.fp + a < maxCells ∧ s.fp + b < maxCells := by
  simp only [runOp, bind_ok] at e
  obtain ⟨ca, hca, cb, hcb, cc, hcc, s1, hs1, e⟩ := e
  simp only [pure_ok] at e; subst e
  obtain ⟨m, hm, rfl⟩ := St.withMem_ok hs1
  obtain ⟨rfl, hA⟩ := cellAt_ok hca
  obtain ⟨rfl, hB⟩ := cellAt_ok hcb
  obtain ⟨rfl, hC⟩ := cellAt_ok hcc
  simp only [bind_ok, pure_ok] at hm
  obtain ⟨m1, hm1, rfl⟩ := hm
  exact ⟨m1, combine_spec (fun x ↦ ⟨add_zero x, zero_add x⟩) h hA hB hC hm1, rfl, hA, hB⟩

/-- The back-solve of a `MUL` keeps the memory sound. -/
theorem backSolve_sound {m m1 : Mem} {ca cb cc : ℕ} (h : m.Sound) (hA : ca < maxCells)
    (hB : cb < maxCells) (hC : cc < maxCells) (e : m.backSolve ca cb cc = .ok m1) :
    m ≤ m1 ∧ m1.Sound := by
  unfold Mem.backSolve at e
  by_cases hc : (m.held cc && m.held ca != m.held cb) = true
  · simp only [hc, ↓reduceIte] at e
    have hU : (if m.held ca = true then (ca, cb) else (cb, ca)).2 < maxCells := by
      split_ifs <;> assumption
    generalize (if m.held ca = true then (ca, cb) else (cb, ca)) = ku at e hU
    obtain ⟨known, unknown⟩ := ku
    dsimp only at e hU
    split at e
    · split_ifs at e
      exact ⟨(Mem.put_ok h.wf e).1, h.put hU e⟩
    · cases e
    · split_ifs at e
      obtain ⟨l1, s1, -⟩ := Mem.copy_spec h hC hU e
      exact ⟨l1, s1⟩
    · split_ifs at e
      exact ⟨(Mem.put_ok h.wf e).1, h.put hU e⟩
  · simp only [hc, Bool.false_eq_true, ↓reduceIte, pure_ok] at e; subst e
    exact ⟨Mem.le_refl _, h⟩

/-- **A successful `MUL`**: its result cell holds the product in every extension whose links
agree. -/
theorem mul_run {C : Ctx} {s s' : St} {a b c : ℕ} (h : s.mem.Sound)
    (e : runOp C s (.mul a b c) = .ok s') :
    ∃ m0 m1, s.mem ≤ m0 ∧ BinOut m0 (s.fp + a) (s.fp + b) (s.fp + c) (· * ·) m1 ∧
      s' = { s with mem := (m1.ensure (s.fp + a)).ensure (s.fp + b), pc := s.pc + 1 } ∧
      s.fp + a < maxCells ∧ s.fp + b < maxCells := by
  simp only [runOp, bind_ok] at e
  obtain ⟨ca, hca, cb, hcb, cc, hcc, s1, hs1, e⟩ := e
  simp only [pure_ok] at e; subst e
  obtain ⟨m, hm, rfl⟩ := St.withMem_ok hs1
  obtain ⟨rfl, hA⟩ := cellAt_ok hca
  obtain ⟨rfl, hB⟩ := cellAt_ok hcb
  obtain ⟨rfl, hC⟩ := cellAt_ok hcc
  simp only [bind_ok, pure_ok] at hm
  obtain ⟨m0, hm0, m1, hm1, rfl⟩ := hm
  obtain ⟨l0, h0⟩ := backSolve_sound h hA hB hC hm0
  exact ⟨m0, m1, l0, combine_spec (fun x ↦ ⟨mul_one x, one_mul x⟩) h0 hA hB hC hm1, rfl, hA, hB⟩

/-- **A `DEREF` store in cell mode** (`Mem.store`): the two cells read alike in every extension
whose links agree. -/
theorem store_spec {m m' : Mem} {a2 a3 : ℕ} (h : m.Sound) (h2 : a2 < maxCells)
    (h3 : a3 < maxCells) (e : m.store a2 a3 = .ok m') :
    m ≤ m' ∧ m'.Sound ∧ a2 < m'.used ∧ a3 < m'.used ∧
      ∀ M, m' ≤ M → LinksAgree M → M.peek a2 = M.peek a3 := by
  unfold Mem.store at e
  split_ifs at e with hw2 hw3
  · obtain ⟨l, s, u1, u2, v⟩ := Mem.copy_spec h h2 h3 e
    exact ⟨l, s, u1, u2, fun M hM hL ↦ (v M hM hL).symm⟩
  · obtain ⟨l, s, u1, u2, v⟩ := Mem.copy_spec h h3 h2 e
    exact ⟨l, s, u2, u1, v⟩
  · simp only [pure_ok] at e; subst e
    simp only [Mem.held, Bool.or_eq_true, not_or, Option.isSome_iff_ne_none, ne_eq,
      not_not] at hw2 hw3
    have g2 := Mem.get_of_not_written hw2.1
    have g3 := Mem.get_of_not_written hw3.1
    obtain ⟨l1, -, l3, l4, l5⟩ := Mem.link_ok h.wf g2 g3 (by simp [Mem.linkOk, hw2.2])
      ⟨h.mem, h.tsize⟩
    exact ⟨l1, h.link g2 g3 h2 h3, l4, l5, fun M hM hL ↦ hL _ (hM.links _ l3)⟩

/-! ## Instructions' specifications -/

theorem xor_spec {C : Ctx} {s s' : St} {a b c : ℕ} (hs : s.Good) (hS : s.mem.Sound)
    (hfp : s.fp < maxCells) (hpc : s.pc < C.ops.size) (e : runOp C s (.xor a b c) = .ok s') :
    OpSpec (.xor (g ^ a) (g ^ b) (g ^ c)) C.ops.size s s' := by
  obtain ⟨m1, o, rfl, -, -⟩ := xor_run hS e
  have hle2 : m1 ≤ (m1.ensure (s.fp + a)).ensure (s.fp + b) :=
    Mem.le_trans (Mem.le_ensure _ _) (Mem.le_ensure _ _)
  refine ⟨⟨(o.sound.wf.ensure _).ensure _, hs.dl⟩, Mem.le_trans o.le hle2, rfl, hpc, hfp, ?_⟩
  intro M rd hM hF
  have hM1 := Mem.le_trans hle2 hM
  have hra := hF.read _ (lt_of_lt_of_le o.ua hM1.used)
  have hrb := hF.read _ (lt_of_lt_of_le o.ub hM1.used)
  have hrc := hF.read _ (lt_of_lt_of_le o.uc hM1.used)
  rw [o.val M hM1 hF.links] at hrc
  simp only [executeWith, ← pow_add, hra, hrb, hrc, guard, Option.pure_def, Option.failure_eq_none,
    next_gpow, Option.bind_eq_bind, Option.bind_some, ↓reduceIte]

theorem mul_spec {C : Ctx} {s s' : St} {a b c : ℕ} (hs : s.Good) (hS : s.mem.Sound)
    (hfp : s.fp < maxCells) (hpc : s.pc < C.ops.size) (e : runOp C s (.mul a b c) = .ok s') :
    OpSpec (.mulNative (g ^ a) (g ^ b) (g ^ c)) C.ops.size s s' := by
  obtain ⟨m0, m1, l0, o, rfl, -, -⟩ := mul_run hS e
  have hle2 : m1 ≤ (m1.ensure (s.fp + a)).ensure (s.fp + b) :=
    Mem.le_trans (Mem.le_ensure _ _) (Mem.le_ensure _ _)
  refine ⟨⟨(o.sound.wf.ensure _).ensure _, hs.dl⟩, Mem.le_trans l0 (Mem.le_trans o.le hle2), rfl,
    hpc, hfp, ?_⟩
  intro M rd hM hF
  have hM1 := Mem.le_trans hle2 hM
  have hra := hF.read _ (lt_of_lt_of_le o.ua hM1.used)
  have hrb := hF.read _ (lt_of_lt_of_le o.ub hM1.used)
  have hrc := hF.read _ (lt_of_lt_of_le o.uc hM1.used)
  rw [o.val M hM1 hF.links] at hrc
  simp only [executeWith, ← pow_add, hra, hrb, hrc, guard, Option.pure_def, Option.failure_eq_none,
    next_gpow, Option.bind_eq_bind, Option.bind_some, ↓reduceIte]

theorem deref_spec {C : Ctx} {s s' : St} {a b c : ℕ} {mode : DerefMode} (hs : s.Good)
    (hS : s.mem.Sound) (hfp : s.fp < maxCells) (hpc : s.pc < C.ops.size)
    (e : runOp C s (.deref a b c mode) = .ok s') :
    OpSpec (.deref (g ^ a) (g ^ b) (g ^ c) mode) C.ops.size s s' := by
  simp only [runOp, bind_ok] at e
  obtain ⟨a1, ha1, p, hp, e⟩ := e
  split_ifs at e with hpk
  · simp [bind_ok] at e
  simp only [bind_ok] at e
  obtain ⟨⟨a2, s2⟩, hlog, a3, ha3, s3, hs3, e⟩ := e
  simp only [pure_ok] at e; subst e
  obtain ⟨f2, hgb, ha2⟩ := St.derefCell_ok hs hlog
  obtain ⟨m', hm', rfl⟩ := St.withMem_ok hs3
  obtain ⟨rfl, -⟩ := cellAt_ok ha1
  obtain ⟨rfl, hc3⟩ := cellAt_ok ha3
  have hpK : p.limb 1 = 0 := not_not.mp hpk
  have hp' := Mem.read_ok hp
  have hpc2 := f2.pc
  have hfp2 := f2.fp
  have hwf2 := f2.good.wf
  have key : ∃ m0, s2.mem ≤ m0 ∧ m0.WF ∧
      m' = ((m0.ensure (s.fp + a)).ensure a2).ensure (s2.fp + c) ∧
      ∀ M rd, m0 ≤ M → Final M rd → (s2.fp + c < M.used → a2 < M.used →
        ∃ v2 v3, rd (g ^ (s2.fp + c)) = some v3 ∧ rd (g ^ a2) = some v2 ∧
          v2 = derefSource mode ⟨g ^ s2.pc, g ^ s2.fp⟩ v3) := by
    cases mode with
    | cell =>
      simp only [bind_ok, pure_ok] at hm'
      obtain ⟨m0, hm0, rfl⟩ := hm'
      have hS2 : s2.mem.Sound := by obtain ⟨D, rfl⟩ := St.derefCell_dl hlog; exact hS
      obtain ⟨h1, h2, -, -, h5⟩ := store_spec hS2 ha2 hc3 hm0
      exact ⟨m0, h1, h2.wf, rfl, fun M rd hM hF hu3 hu2 ↦
        ⟨M.peek a2, M.peek (s2.fp + c), hF.read _ hu3, hF.read _ hu2, h5 M hM hF.links⟩⟩
    | pc =>
      simp only [bind_ok, pure_ok] at hm'
      obtain ⟨m0, hm0, rfl⟩ := hm'
      obtain ⟨h1, h2, h3⟩ := Mem.put_ok hwf2 hm0
      refine ⟨m0, h1, h2, rfl, fun M rd hM hF hu3 _ ↦ ⟨_, _, hF.read _ hu3, hF.get hM h3, ?_⟩⟩
      simp only [derefSource, pow_add, mul_comm]
    | fp =>
      simp only [bind_ok, pure_ok] at hm'
      obtain ⟨m0, hm0, rfl⟩ := hm'
      obtain ⟨h1, h2, h3⟩ := Mem.put_ok hwf2 hm0
      exact ⟨m0, h1, h2, rfl, fun M rd hM hF hu3 _ ↦ ⟨_, _, hF.read _ hu3, hF.get hM h3, rfl⟩⟩
  obtain ⟨m0, hle0, hwf0, rfl, hval⟩ := key
  have hle1 : m0 ≤ ((m0.ensure (s.fp + a)).ensure a2).ensure (s2.fp + c) :=
    Mem.le_trans (Mem.le_trans (Mem.le_ensure _ _) (Mem.le_ensure _ _)) (Mem.le_ensure _ _)
  refine ⟨⟨((hwf0.ensure _).ensure _).ensure _, f2.good.dl⟩,
    Mem.le_trans f2.le (Mem.le_trans hle0 hle1),
    f2.steps, by rw [hpc2]; exact hpc, by rw [hfp2]; exact hfp, ?_⟩
  intro M rd hM hF
  obtain ⟨v2, v3, h3, h2, hv⟩ := hval M rd (Mem.le_trans hle1 hM) hF
    (lt_of_lt_of_le (by simp only [Mem.ensure_used]; omega) hM.used)
    (lt_of_lt_of_le (by simp only [Mem.ensure_used]; omega) hM.used)
  rw [hfp2] at h3
  simp only [hpc2, hfp2] at hv ⊢
  exact deref_exec (hF.get (Mem.le_trans f2.le (Mem.le_trans hle0 (Mem.le_trans hle1 hM))) hp')
    hpK hgb h3 h2 hv

/-! ## The state -/

theorem St.logOr_mem {s s' : St} {x : K} {b k : ℕ} {f : Fault} (h : s.logOr x b f = .ok (k, s')) :
    s'.mem = s.mem := by
  obtain ⟨D, rfl⟩ := St.logOr_dl h
  rfl

theorem heapBase_memEq {s s' : St} {c b : ℕ} {what : String} (h : heapBase s c what = .ok (b, s')) :
    s'.mem = s.mem := by
  unfold heapBase at h
  rw [bind_ok] at h
  obtain ⟨p, -, h⟩ := h
  exact St.logOr_mem h

theorem bitsBase_memEq {s s' : St} {d : BitsDest} {len : ℕ} {what : String} {b : ℕ}
    (h : bitsBase s d len what = .ok (b, s')) : s'.mem = s.mem ∧ b + len ≤ maxCells := by
  unfold bitsBase at h
  split at h
  · simp only [bind_ok, pure_ok, Prod.mk.injEq] at h
    obtain ⟨c, hc, rfl, rfl⟩ := h
    exact ⟨rfl, (runAt_ok hc).2⟩
  · simp only [bind_ok, pure_ok, Prod.mk.injEq] at h
    obtain ⟨c, -, ⟨b', s1⟩, h1, c2, hc2, rfl, rfl⟩ := h
    exact ⟨heapBase_memEq h1, (runAt_ok hc2).2⟩

theorem pop_memEq {C : Ctx} {s s' : St} {name : String} {len : ℕ} {v : List E}
    (h : pop C s name len = .ok (v, s')) : s'.mem = s.mem ∧ v.length = len := by
  unfold pop at h
  split at h
  · dsimp only at h
    split at h
    · split_ifs at h with hl
      · cases h
      · simp only [pure_ok, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨rfl, not_not.mp hl⟩
    · simp at h
  · simp at h

theorem withPut_sound {s s' : St} {c : ℕ} {v : E} (h : s.mem.Sound) (hc : c < maxCells)
    (e : s.withMem (·.put c v) = .ok s') : s'.mem.Sound := by
  obtain ⟨m, hm, rfl⟩ := St.withMem_ok e
  exact h.put hc hm

theorem withRun_sound {s s' : St} {b : ℕ} {vs : List E} (h : s.mem.Sound)
    (hb : b + vs.length ≤ maxCells) (e : s.withMem (putRun b vs) = .ok s') : s'.mem.Sound := by
  obtain ⟨m, hm, rfl⟩ := St.withMem_ok e
  exact h.putRun hb hm

theorem allocate_sound {s s' : St} {ptr size : ℕ} (h : s.mem.Sound)
    (e : allocate s ptr size = .ok s') : s'.mem.Sound := by
  unfold allocate at e
  rw [bind_ok] at e
  obtain ⟨cell, hcell, e⟩ := e
  dsimp only at e
  split at e
  · cases e
  · rename_i hn
    rw [bind_ok] at e
    obtain ⟨s1, h1, e⟩ := e
    simp only [pure_ok] at e
    subst e
    obtain ⟨m, hm, rfl⟩ := St.withMem_ok h1
    have hc := (cellAt_ok hcell).2
    split_ifs at hm with hb
    · exact (h.ensure (by omega)).put hc hm
    · exact h.put hc hm

/-- **A hint keeps the memory sound.** -/
theorem runHint_sound {C : Ctx} {s s' : St} {hint : Hint} (h : s.mem.Sound)
    (e : runHint C s hint = .ok s') : s'.mem.Sound := by
  cases hint with
  | frameAddress offset =>
    simp only [runHint, bind_ok, pure_ok] at e
    obtain ⟨c, -, rfl⟩ := e
    exact h
  | alloc ptr size => exact allocate_sound h e
  | allocDyn ptr size =>
    simp only [runHint, bind_ok] at e
    obtain ⟨c, -, sz, -, ⟨n, s1⟩, h1, e⟩ := e
    exact allocate_sound (by rw [St.logOr_mem h1]; exact h) e
  | allocArm ptr sel sizes =>
    simp only [runHint, bind_ok] at e
    obtain ⟨c, -, x, -, ⟨k, s1⟩, h1, e⟩ := e
    split at e
    · exact allocate_sound (by rw [St.logOr_mem h1]; exact h) e
    · simp at e
  | cellAddress ptr cell =>
    simp only [runHint, bind_ok] at e
    obtain ⟨c, -, p, hp, e⟩ := e
    exact withPut_sound h (cellAt_ok hp).2 e
  | allocFrames ptr size stop startInverse tail =>
    simp only [runHint, bind_ok] at e
    obtain ⟨c, -, sp, -, e⟩ := e
    split_ifs at e
    · simp [bind_ok] at e
    · rw [bind_ok] at e
      obtain ⟨⟨n, s1⟩, h1, e⟩ := e
      exact allocate_sound (by rw [St.logOr_mem h1]; exact h) e
  | witnessStack name base len =>
    simp only [runHint, bind_ok] at e
    obtain ⟨b, hb, ⟨v, s1⟩, h1, e⟩ := e
    obtain ⟨hm1, hv⟩ := pop_memEq h1
    exact withRun_sound (by rw [hm1]; exact h) (by rw [hv]; exact (runAt_ok hb).2) e
  | witnessHeap name ptr lo len =>
    simp only [runHint, bind_ok] at e
    obtain ⟨c, -, ⟨hb, s1⟩, h1, b, hb', ⟨v, s2⟩, h2, e⟩ := e
    obtain ⟨hm2, hv⟩ := pop_memEq h2
    exact withRun_sound (by rw [hm2, heapBase_memEq h1]; exact h)
      (by rw [hv]; exact (runAt_ok hb').2) e
  | log2Ceil bits dst nbits floor =>
    simp only [runHint, bind_ok] at e
    obtain ⟨⟨b, s1⟩, h1, d, hd, e⟩ := e
    exact withPut_sound (by rw [(bitsBase_memEq h1).1]; exact h) (cellAt_ok hd).2 e
  | bitDecompose value bits nbits =>
    simp only [runHint, bind_ok] at e
    obtain ⟨c, -, ⟨b, s1⟩, h1, e⟩ := e
    exact withRun_sound (by rw [(bitsBase_memEq h1).1]; exact h)
      (by rw [List.length_map, List.length_range]; exact (bitsBase_memEq h1).2) e
  | bitDecomposeExp value bits nbits =>
    simp only [runHint, bind_ok] at e
    obtain ⟨c, -, n, -, ⟨b, s1⟩, h1, e⟩ := e
    exact withRun_sound (by rw [(bitsBase_memEq h1).1]; exact h)
      (by rw [List.length_map, List.length_range]; exact (bitsBase_memEq h1).2) e
  | windowsExp value dest pos start width count =>
    simp only [runHint, bind_ok] at e
    obtain ⟨c, -, ⟨b, s1⟩, h1, e⟩ := e
    have := (bitsBase_memEq h1).2
    exact withRun_sound (by rw [(bitsBase_memEq h1).1]; exact h)
      (by rw [List.length_map, List.length_range]; omega) e
  | digitDecomposeExp value dst nbits ndigits digitBits start startCell =>
    simp only [runHint, bind_ok] at e
    obtain ⟨c, -, n, -, e⟩ := e
    split at e
    · simp only [bind_ok] at e
      obtain ⟨st, -, ⟨b, s1⟩, h1, e⟩ := e
      exact withRun_sound (by rw [(bitsBase_memEq h1).1]; exact h)
        (by rw [List.length_map, List.length_range]; exact (bitsBase_memEq h1).2) e
    · simp only [bind_ok] at e
      obtain ⟨c', -, st, -, ⟨b, s1⟩, h1, e⟩ := e
      exact withRun_sound (by rw [(bitsBase_memEq h1).1]; exact h)
        (by rw [List.length_map, List.length_range]; exact (bitsBase_memEq h1).2) e
  | fieldLimbs value base len =>
    simp only [runHint, bind_ok] at e
    obtain ⟨c, -, b, hb, e⟩ := e
    exact withRun_sound h (by rw [List.length_map, List.length_range]; exact (runAt_ok hb).2) e
  | inverse value dst =>
    simp only [runHint, bind_ok] at e
    obtain ⟨c, -, d, hd, e⟩ := e
    exact withPut_sound h (cellAt_ok hd).2 e
  | keccakFree name =>
    simp only [runHint, bind_ok, pure_ok] at e
    obtain ⟨⟨v, s1⟩, h1, rfl⟩ := e
    show s1.mem.Sound
    rw [(pop_memEq h1).1]; exact h

/-- The hints at a `pc`, in order. -/
theorem hints_sound {C : Ctx} :
    ∀ (l : List Hint) (s s' : St), s.mem.Sound → l.foldlM (runHint C) s = .ok s' → s'.mem.Sound
  | [], s, s', h, e => by
    simp only [List.foldlM_nil, pure_ok] at e; subst e; exact h
  | x :: l, s, s', h, e => by
    rw [List.foldlM_cons, bind_ok] at e
    obtain ⟨s1, e1, e⟩ := e
    exact hints_sound l s1 s' (runHint_sound h e1) e

/-- The cells a `mapM` of checked cells gives lie below `maxCells`. -/
theorem mapM_cells_lt {α : Type} (f : α → Except Fault ℕ) (hf : ∀ a c, f a = .ok c → c < maxCells) :
    ∀ (l : List α) (l' : List ℕ), l.mapM f = .ok l' → ∀ c ∈ l', c < maxCells
  | [], l', h, c, hc => by
    simp only [List.mapM_nil, pure_ok] at h; subst h; simp at hc
  | a :: l, l', h, c, hc => by
    simp only [List.mapM_cons, bind_ok, pure_ok] at h
    obtain ⟨b, hb, bs, hbs, rfl⟩ := h
    rcases List.mem_cons.mp hc with rfl | hc
    · exact hf a _ hb
    · exact mapM_cells_lt f hf l bs hbs c hc

/-- **An instruction keeps the memory sound.** -/
theorem runOp_sound {C : Ctx} {s s' : St} {op : Op} (hs : s.Good) (h : s.mem.Sound)
    (e : runOp C s op = .ok s') : s'.mem.Sound := by
  cases op with
  | xor a b c =>
    obtain ⟨m1, o, rfl, hA, hB⟩ := xor_run h e
    exact (o.sound.ensure hA).ensure hB
  | mul a b c =>
    obtain ⟨m0, m1, -, o, rfl, hA, hB⟩ := mul_run h e
    exact (o.sound.ensure hA).ensure hB
  | set o k =>
    simp only [runOp, bind_ok] at e
    obtain ⟨ca, hca, s1, hs1, e⟩ := e
    simp only [pure_ok] at e; subst e
    exact (withPut_sound h (cellAt_ok hca).2 hs1 : s1.mem.Sound)
  | deref o1 o2 o3 mode =>
    simp only [runOp, bind_ok] at e
    obtain ⟨a1, ha1, p, -, e⟩ := e
    split_ifs at e with hpk
    · simp [bind_ok] at e
    simp only [bind_ok] at e
    obtain ⟨⟨a2, s2⟩, hlog, a3, ha3, s3, hs3, e⟩ := e
    simp only [pure_ok] at e; subst e
    obtain ⟨-, -, h2⟩ := St.derefCell_ok hs hlog
    obtain ⟨D, rfl⟩ := St.derefCell_dl hlog
    obtain ⟨m', hm', rfl⟩ := St.withMem_ok hs3
    have h1 := (cellAt_ok ha1).2
    have h3 := (cellAt_ok ha3).2
    have key : ∃ m0 : Mem, m0.Sound ∧ m' = ((m0.ensure a1).ensure a2).ensure a3 := by
      cases mode with
      | cell =>
        simp only [bind_ok, pure_ok] at hm'
        obtain ⟨m0, hm0, rfl⟩ := hm'
        exact ⟨m0, (store_spec h h2 h3 hm0).2.1, rfl⟩
      | pc =>
        simp only [bind_ok, pure_ok] at hm'
        obtain ⟨m0, hm0, rfl⟩ := hm'
        exact ⟨m0, h.put h2 hm0, rfl⟩
      | fp =>
        simp only [bind_ok, pure_ok] at hm'
        obtain ⟨m0, hm0, rfl⟩ := hm'
        exact ⟨m0, h.put h2 hm0, rfl⟩
    obtain ⟨m0, h0, rfl⟩ := key
    exact ((h0.ensure h1).ensure h2).ensure h3
  | jump c d f =>
    simp only [runOp, bind_ok] at e
    obtain ⟨ca, hca, cb, hcb, cc, hcc, wc, -, vc, -, wd, -, vd, -, wf, -, vf, -, s1, hs1, e⟩ := e
    obtain ⟨m, hm, rfl⟩ := St.withMem_ok hs1
    simp only [pure_ok] at hm; subst hm
    have h1 := ((h.ensure (cellAt_ok hca).2).ensure (cellAt_ok hcb).2).ensure (cellAt_ok hcc).2
    split_ifs at e
    · simp only [pure_ok] at e; subst e; exact h1
    · simp only [bind_ok, pure_ok] at e
      obtain ⟨⟨pc', s2⟩, e2, ⟨fp', s3⟩, e3, rfl⟩ := e
      show s3.mem.Sound
      rw [St.logOr_mem e3, St.logOr_mem e2]
      exact h1
  | keccak ins tok out imm f =>
    obtain ⟨-, prev, continues, tokCells, output, m1, m2, hcu, -, -, -, hprev, -, -, hcap, -, hm1,
      hm2, rfl⟩ := keccak_ok e
    have h1 : m1.Sound := by
      refine Mem.Sound.foldlM _ (fun x : ℕ × E ↦ x.1 < maxCells) (fun m x m' hm hx e ↦ ?_) _ s.mem
        m1 h (fun x hx ↦ hcap _ (List.mem_append_left _ (List.mem_map_of_mem hx))) hm1
      exact hm.put hx e
    have h2 : m2.Sound := by
      refine Mem.Sound.foldlM _ (fun c : ℕ ↦ c < maxCells) (fun m c m' hm hx e ↦ ?_) _ m1
        m2 h1 (fun c hc ↦ hcap _ (List.mem_append_right _ hc)) hm2
      exact hm.putToken hx e
    refine h2.foldl_ensure _ fun c hc' ↦ ?_
    simp only [List.mem_append] at hc'
    rcases hc' with ((hc' | hc') | hc') | hc'
    · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc'
      exact hcu d (by simpa using (List.mem_filter.mp hd).2)
    · rcases hprev with ⟨-, ht, -, -, -, -, rfl⟩ | ⟨-, -, -, rfl⟩
      · simp at hc'; omega
      · simp at hc'
    · exact hcap _ (List.mem_append_left _ hc')
    · exact hcap _ (List.mem_append_right _ hc')

/-- An instruction other than `KECCAK` keeps the `KECCAK` steps and the live states. -/
theorem runOp_keep {C : Ctx} {s s' : St} {op : Op} (hk : ∀ i t o m f, op ≠ .keccak i t o m f)
    (e : runOp C s op = .ok s') : s'.keccak = s.keccak ∧ s'.live = s.live := by
  cases op with
  | xor a b c =>
    simp only [runOp, bind_ok] at e
    obtain ⟨_, _, _, _, _, _, s1, hs1, e⟩ := e
    simp only [pure_ok] at e; subst e
    obtain ⟨m, _, rfl⟩ := St.withMem_ok hs1
    exact ⟨rfl, rfl⟩
  | mul a b c =>
    simp only [runOp, bind_ok] at e
    obtain ⟨_, _, _, _, _, _, s1, hs1, e⟩ := e
    simp only [pure_ok] at e; subst e
    obtain ⟨m, _, rfl⟩ := St.withMem_ok hs1
    exact ⟨rfl, rfl⟩
  | set o k =>
    simp only [runOp, bind_ok] at e
    obtain ⟨_, _, s1, hs1, e⟩ := e
    simp only [pure_ok] at e; subst e
    obtain ⟨m, _, rfl⟩ := St.withMem_ok hs1
    exact ⟨rfl, rfl⟩
  | deref o1 o2 o3 mode =>
    simp only [runOp, bind_ok] at e
    obtain ⟨_, _, p, _, e⟩ := e
    split_ifs at e
    · simp [bind_ok] at e
    simp only [bind_ok] at e
    obtain ⟨⟨a2, s2⟩, hlog, _, _, s3, hs3, e⟩ := e
    simp only [pure_ok] at e; subst e
    obtain ⟨D, rfl⟩ := St.derefCell_dl hlog
    obtain ⟨m, _, rfl⟩ := St.withMem_ok hs3
    exact ⟨rfl, rfl⟩
  | jump c d f =>
    simp only [runOp, bind_ok] at e
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, s1, hs1, e⟩ := e
    obtain ⟨m, _, rfl⟩ := St.withMem_ok hs1
    split_ifs at e
    · simp only [pure_ok] at e; subst e; exact ⟨rfl, rfl⟩
    · simp only [bind_ok, pure_ok] at e
      obtain ⟨⟨pc', s2⟩, e2, ⟨fp', s3⟩, e3, rfl⟩ := e
      obtain ⟨D2, rfl⟩ := St.logOr_dl e2
      obtain ⟨D3, rfl⟩ := St.logOr_dl e3
      exact ⟨rfl, rfl⟩
  | keccak i t o m f => exact absurd rfl (hk i t o m f)

/-- **A step keeps the memory sound.** -/
theorem step_sound {C : Ctx} {s s' : St} (hs : s.Good) (h : s.mem.Sound) (e : step C s = .ok s') :
    s'.mem.Sound := by
  simp only [step, bind_ok] at e
  obtain ⟨s1, h1, e⟩ := e
  rw [mapError_ok] at h1
  have f1 := hints_follows _ s s1 hs h1
  have g1 := hints_sound _ s s1 h h1
  split at e
  · rename_i op hop
    rw [bind_ok] at e
    obtain ⟨s2, h2, e⟩ := e
    rw [mapError_ok] at h2
    simp only [pure_ok] at e; subst e
    exact (runOp_sound f1.good g1 h2 : s2.mem.Sound)
  · simp at e

end

end LeanVM.Prover.Exec
