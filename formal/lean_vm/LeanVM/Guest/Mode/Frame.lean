module

import LeanVM.Prover.ExecuteSound
public import LeanVM.Prover.ExecuteCompleteOp
public import LeanVM.Prover.ExecuteHint
public import LeanVM.Prover.ExecuteKeccak
import Mathlib.Tactic.IntervalCases

/-!
# What one executor step writes

`Reads s op`: the cells instruction `op` reads at state `s` are written (a `MUL` either forward or
back-solved, its product nonzero where its known operand is zero, `ZNz`), the written part of
`OpModed`; with the reference's part (`RefOk`) and, for a `KECCAK`, its placed write's cells
(`KeccakPlacedOk`, which the frame walk gives) it gives `OpModed` (`opModed_of`). A step that is neither a `JUMP` nor a `KECCAK` moves to
the next `pc` in the same frame and extends the memory (`runOp_next`); an `XOR`, a `MUL` or a `SET`
writes its target (`runOp_writes`); a `KECCAK` writes its output run (`keccak_writes`).
-/

namespace LeanVM.Guest.Mode

open LeanVM.Parameters LeanVM.Semantics LeanVM.Prover.Exec

@[expose] public section

/-- Frame cell `o` holds a nonzero word. -/
def NzAt (s : St) (o : ℕ) : Prop := ∃ u, s.mem.get (s.fp + o) = some u ∧ u ≠ 0

/-- Frame cell `b` zero makes frame cell `c` nonzero, both written. -/
def ZNz (s : St) (b c : ℕ) : Prop :=
  ∃ u v, s.mem.get (s.fp + b) = some u ∧ s.mem.get (s.fp + c) = some v ∧ (u = 0 → v ≠ 0)

theorem ZNz.of_nzAt {s : St} {b c : ℕ} (h : NzAt s b) (hc : s.mem.written (s.fp + c) = true) : ZNz s b c := by
  obtain ⟨u, hu, hne⟩ := h
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hc
  exact ⟨u, v, hu, hv, fun h ↦ absurd h hne⟩

/-- The cells an instruction reads, written: the `written` conjuncts of `OpModed`, a back-solved
`MUL`'s product nonzero where its known operand is zero (on the reference, where `MUL` holds, the
known operand is then nonzero), a `KECCAK`'s seventeen cells. -/
def Reads (s : St) : Op → Prop
  | .xor a b _ => s.mem.written (s.fp + a) = true ∧ s.mem.written (s.fp + b) = true
  | .mul a b c => (s.mem.written (s.fp + a) = true ∧ s.mem.written (s.fp + b) = true) ∨
    (s.mem.written (s.fp + c) = true ∧ s.mem.written (s.fp + a) = true ∧ ZNz s a c) ∨
    (s.mem.written (s.fp + c) = true ∧ s.mem.written (s.fp + b) = true ∧ ZNz s b c)
  | .set _ _ => True
  | .deref a _ _ _ => s.mem.written (s.fp + a) = true
  | .jump c d f => s.mem.written (s.fp + c) = true ∧ s.mem.written (s.fp + d) = true ∧
    s.mem.written (s.fp + f) = true
  | .keccak ins _ _ => ∀ c : Fin 17, s.mem.written (kCell s.fp ins c) = true

/-- The reference's part of `OpModed`: a `MUL` holds, and a `DEREF`'s pointer times `g^o` and a
taken `JUMP`'s frame are powers below `maxCells`. -/
def RefOk (M : ℕ → E) (s : St) : Op → Prop
  | .mul a b c => M (s.fp + a) * M (s.fp + b) = M (s.fp + c)
  | .deref a o _ _ => ∃ b < maxCells, (M (s.fp + a)).limb 0 * g ^ o = g ^ b
  | .jump c _ f => M (s.fp + c) ≠ 0 → ∃ k < maxCells, (M (s.fp + f)).limb 0 = g ^ k
  | _ => True

/-- The reads written, the reference's part and a placed write's cells give `OpModed`, the memory
agreeing with `M`. -/
theorem opModed_of {M : ℕ → E} {s : St} {op : Op} (hag : Agree s.mem M) (h1 : Reads s op)
    (h2 : RefOk M s op) (hk : ∀ ins out f, op = .keccak ins out f → KeccakPlacedOk M s out f) :
    OpModed M s op := by
  have hnz : ∀ o c, ZNz s o c → (M (s.fp + o) = 0 → M (s.fp + c) = 0) → M (s.fp + o) ≠ 0 :=
    fun o c ⟨u, v, hu, hv, huv⟩ h0 hz ↦ by
      rw [hag.get _ _ hu] at hz h0
      rw [hag.get _ _ hv] at h0
      exact huv hz (h0 hz)
  cases op with
  | xor => exact h1
  | mul a b c =>
    change M (s.fp + a) * M (s.fp + b) = M (s.fp + c) at h2
    rcases h1 with h | ⟨h1, h1', h3⟩ | ⟨h1, h1', h3⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨h1, h1', hnz _ _ h3 fun h ↦ by rw [← h2, h, zero_mul]⟩)
    · exact Or.inr (Or.inr ⟨h1, h1', hnz _ _ h3 fun h ↦ by rw [← h2, h, mul_zero]⟩)
  | set => trivial
  | deref => exact ⟨h1, h2⟩
  | jump => exact ⟨h1.1, h1.2.1, h1.2.2, h2⟩
  | keccak ins out f => exact ⟨h1, hk ins out f rfl⟩

/-! ## Monotonicity -/

theorem written_mono {m m' : Mem} (h : m ≤ m') {c : ℕ} (hw : m.written c = true) :
    m'.written c = true := by
  obtain ⟨v, hv⟩ := Mem.get_of_written hw
  simp [Mem.written, h.get c v hv]

theorem written_of_get {m : Mem} {c : ℕ} {v : E} (h : m.get c = some v) : m.written c = true := by
  simp [Mem.written, h]

/-! ## What a step does to the frame -/

/-- A `SET` moves to the next `pc` in the same frame. -/
theorem runOp_set {C : Ctx} {s s' : St} {o : ℕ} {k : E} (e : runOp C s (.set o k) = .ok s') :
    s'.pc = s.pc + 1 ∧ s'.fp = s.fp := by
  simp only [runOp, bind_ok] at e
  obtain ⟨_, _, s1, hs1, e⟩ := e
  simp only [pure_ok] at e; subst e
  obtain ⟨m, -, rfl⟩ := St.withMem_ok hs1
  exact ⟨rfl, rfl⟩

/-- A step that is neither a `JUMP` nor a `KECCAK` moves to the next `pc`, keeps the frame and
extends the memory. -/
theorem runOp_next {C : Ctx} {s s' : St} {op : Op} (hs : s.Good) (hfp : s.fp < maxCells)
    (hpc : s.pc < C.ops.size) (e : runOp C s op = .ok s') (hj : ∀ c d f, op ≠ .jump c d f)
    (hk : ∀ i o f, op ≠ .keccak i o f) :
    s'.pc = s.pc + 1 ∧ s'.fp = s.fp ∧ s.mem ≤ s'.mem := by
  cases op with
  | xor a b c =>
    refine ⟨?_, ?_, (runOp_spec (ins := .xor (g ^ a) (g ^ b) (g ^ c)) hs hfp hpc
      (by simp [OpOf]) e).le⟩ <;>
    · simp only [runOp, bind_ok] at e
      obtain ⟨_, _, _, _, _, _, _, _, _, _, s1, hs1, e⟩ := e
      simp only [pure_ok] at e; subst e
      obtain ⟨m, -, rfl⟩ := St.withMem_ok hs1
      rfl
  | mul a b c =>
    refine ⟨?_, ?_, (runOp_spec (ins := .mulNative (g ^ a) (g ^ b) (g ^ c)) hs hfp hpc
      (by simp [OpOf]) e).le⟩ <;>
    · simp only [runOp, bind_ok] at e
      obtain ⟨_, _, _, _, _, _, s1, hs1, e⟩ := e
      simp only [pure_ok] at e; subst e
      obtain ⟨m, -, rfl⟩ := St.withMem_ok hs1
      rfl
  | set o k =>
    exact ⟨(runOp_set e).1, (runOp_set e).2,
      (runOp_spec (ins := .setConstant (g ^ o) k) hs hfp hpc (by simp [OpOf]) e).le⟩
  | deref a o c mode =>
    have hle := (runOp_spec (ins := .deref (g ^ a) (g ^ o) (g ^ c) mode) hs hfp hpc
      (by simp [OpOf]) e).le
    simp only [runOp, bind_ok] at e
    obtain ⟨a1, -, p, -, e⟩ := e
    by_cases hpK : IsInK p
    swap
    · simp [hpK, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at e
    simp only [hpK, not_true_eq_false, ↓reduceIte, bind_ok] at e
    obtain ⟨⟨a2, s2⟩, hlog, a3, -, s3, hs3, e⟩ := e
    simp only [pure_ok] at e; subst e
    obtain ⟨f2, -, -⟩ := St.derefCell_ok hs hlog
    obtain ⟨m', -, rfl⟩ := St.withMem_ok hs3
    exact ⟨congrArg (· + 1) f2.pc, f2.fp, hle⟩
  | jump c d f => exact absurd rfl (hj c d f)
  | keccak i o f => exact absurd rfl (hk i o f)

theorem put_written {m m' : Mem} {c : ℕ} {v : E} (hm : m.WF) (e : m.put c v = .ok m') :
    m'.written c = true :=
  written_of_get (Mem.put_ok hm e).2.2

/-- An `XOR`, a `MUL` or a `SET` writes its target. -/
theorem runOp_writes {C : Ctx} {s s' : St} {op : Op} {a b c : ℕ} {k : E} (hs : s.Good)
    (hc : op = .xor a b c ∨ op = .mul a b c ∨ op = .set c k) (e : runOp C s op = .ok s') :
    s'.mem.written (s.fp + c) = true := by
  rcases hc with rfl | rfl | rfl
  · simp only [runOp, bind_ok] at e
    obtain ⟨ca, -, cb, -, cc, hcc, va, -, vb, -, s1, hs1, e⟩ := e
    simp only [pure_ok] at e; subst e
    obtain ⟨m, hm, rfl⟩ := St.withMem_ok hs1
    rw [bind_ok] at hm
    obtain ⟨m1, hm1, hm⟩ := hm
    simp only [pure_ok] at hm; subst hm
    obtain ⟨rfl, -⟩ := cellAt_ok hcc
    exact written_mono (Mem.le_trans (Mem.le_ensure _ _) (Mem.le_ensure _ _))
      (put_written hs.wf hm1)
  · simp only [runOp, bind_ok] at e
    obtain ⟨ca, -, cb, -, cc, hcc, s1, hs1, e⟩ := e
    simp only [pure_ok] at e; subst e
    obtain ⟨m, hm, rfl⟩ := St.withMem_ok hs1
    obtain ⟨rfl, -⟩ := cellAt_ok hcc
    have key : ∃ (m1 m2 : Mem) (v : E), m1.WF ∧ m1.put (s.fp + c) v = .ok m2 ∧ m = (m2.ensure ca).ensure cb := by
      split_ifs at hm <;> simp only [bind_ok, pure_ok, throw_ok, false_and, exists_false] at hm
      all_goals first
        | (obtain ⟨m1, rfl, va, -, vb, -, m2, hm2, rfl⟩ := hm
           exact ⟨_, m2, _, hs.wf, hm2, rfl⟩)
        | (obtain ⟨m1, hm1, va, -, vb, -, m2, hm2, rfl⟩ := hm
           exact ⟨m1, m2, _, (put_le hs.wf hm1).2, hm2, rfl⟩)
    obtain ⟨m1, m2, v, hwf, hput, rfl⟩ := key
    exact written_mono (Mem.le_trans (Mem.le_ensure _ _) (Mem.le_ensure _ _)) (put_written hwf hput)
  · simp only [runOp, bind_ok] at e
    obtain ⟨cc, hcc, s1, hs1, e⟩ := e
    simp only [pure_ok] at e; subst e
    obtain ⟨m, hm, rfl⟩ := St.withMem_ok hs1
    obtain ⟨rfl, -⟩ := cellAt_ok hcc
    exact put_written hs.wf hm


/-- **A `KECCAK` writes its output run**, its first `written` cells (a placed write's two among
them); it moves to the next `pc` in the same frame and extends the memory. -/
theorem keccak_writes {C : Ctx} {s s' : St} {ins : Array ℕ} {out : ℕ} {flags : KeccakFlags}
    (hs : s.Good) (e : runOp C s (.keccak ins out flags) = .ok s') :
    s.mem ≤ s'.mem ∧ s'.fp = s.fp ∧ s'.pc = s.pc + 1 ∧
      ∀ j < flags.written, s'.mem.written (s.fp + (out + j)) = true := by
  obtain ⟨cells, output, hle, -, -, -, hw, hpc, hfp, -⟩ := keccak_mem hs e
  refine ⟨hle, hfp, hpc, fun j hj ↦ ?_⟩
  have hx : ∃ v, (s.fp + (out + j), v) ∈ kWrites s.mem s.fp out flags output := by
    unfold kWrites
    rcases hp : flags.place with _ | c
    · exact ⟨_, List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩⟩
    · have h2 : flags.written = 2 := by
        have hv := flags.valid
        unfold KeccakFlagBits.valid at hv
        unfold KeccakFlagBits.written
        rw [hp] at hv
        cases h1 : flags.outAll <;> cases h2 : flags.outTwo <;> simp_all
      rw [h2] at hj
      interval_cases j
      · exact ⟨_, List.mem_cons_self ..⟩
      · exact ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _)⟩
  obtain ⟨v, hv⟩ := hx
  exact written_of_get (hw _ hv)

end

end LeanVM.Guest.Mode
