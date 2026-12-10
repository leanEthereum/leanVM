module

import LeanVM.Prover.ExecuteSound
public import LeanVM.Prover.ExecuteCompleteOp
public import LeanVM.Prover.ExecuteHint
public import LeanVM.Prover.ExecuteKeccak

/-!
# What one executor step writes

`Reads s op`: the cells instruction `op` reads at state `s` are written (a `MUL` either forward or
back-solved, its product nonzero where its known operand is zero, `ZNz`), the written part of
`OpModed`; with the reference's part
(`RefOk`) it gives `OpModed` (`opModed_of`). A step that is neither a `JUMP` nor a `KECCAK` moves to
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
known operand is then nonzero), a `KECCAK`'s cells its flags read and the cells its stream write
merges into. -/
def Reads (s : St) : Op → Prop
  | .xor a b _ => s.mem.written (s.fp + a) = true ∧ s.mem.written (s.fp + b) = true
  | .mul a b c => (s.mem.written (s.fp + a) = true ∧ s.mem.written (s.fp + b) = true) ∨
    (s.mem.written (s.fp + c) = true ∧ s.mem.written (s.fp + a) = true ∧ ZNz s a c) ∨
    (s.mem.written (s.fp + c) = true ∧ s.mem.written (s.fp + b) = true ∧ ZNz s b c)
  | .set _ _ => True
  | .deref a _ _ _ => s.mem.written (s.fp + a) = true
  | .jump c d f => s.mem.written (s.fp + c) = true ∧ s.mem.written (s.fp + d) = true ∧
    s.mem.written (s.fp + f) = true
  | .keccak ins _ _ flags => ∀ c, flags.unread c = false → s.mem.written (kCell s.fp ins c) = true

/-- **A `KECCAK`'s stream-write cells written**, which its step merges its value into: the reference's part of its
modedness (`RefOk`'s writes) reads their words there. -/
def SwW (s : St) : Op → Prop
  | .keccak _ out _ f => f.sw.isSome = true →
      s.mem.written (s.fp + out) = true ∧ s.mem.written (s.fp + (out + 1)) = true
  | _ => True

/-- The reference's part of `OpModed`: a `MUL` holds, a `DEREF`'s pointer times `g^o` and a taken
`JUMP`'s frame are powers below `maxCells`, and a `KECCAK` has its hinted value if it takes one, its
output run below `maxCells`, its input formed on the reference's words and its writes the
reference's (`KeccakModed` but its reads). -/
def RefOk (M : ℕ → E) (s : St) : Op → Prop
  | .mul a b c => M (s.fp + a) * M (s.fp + b) = M (s.fp + c)
  | .deref a o _ _ => ∃ b < maxCells, (M (s.fp + a)).limb 0 * g ^ o = g ^ b
  | .jump c _ f => M (s.fp + c) ≠ 0 → ∃ k < maxCells, (M (s.fp + f)).limb 0 = g ^ k
  | .keccak ins out imm f => (f.free = true → (kHint f s.free).isSome = true) ∧ s.fp + out < maxCells ∧
    ∃ output, kOutput (kCells M s.fp ins f) imm f (kFree f s.free) = some output ∧
      ∀ x ∈ kWrites s.mem s.fp out f output, x.1 < maxCells ∧ M x.1 = x.2
  | _ => True

/-- The reads written and the reference's part give `OpModed`, the memory agreeing with `M`. -/
theorem opModed_of {M : ℕ → E} {s : St} {op : Op} (hag : Agree s.mem M) (h1 : Reads s op)
    (h2 : RefOk M s op) : OpModed M s op := by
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
  | keccak => exact ⟨h1, h2⟩

/-! ## Monotonicity -/

theorem written_mono {m m' : Mem} (h : m ≤ m') {c : ℕ} (hw : m.written c = true) :
    m'.written c = true := by
  obtain ⟨v, hv⟩ := Mem.get_of_written hw
  simp [Mem.written, h.get c v hv]

theorem written_of_get {m : Mem} {c : ℕ} {v : E} (h : m.get c = some v) : m.written c = true := by
  simp [Mem.written, h]

/-! ## What a step does to the frame -/

/-- A step that is neither a `JUMP` nor a `KECCAK` moves to the next `pc`, keeps the frame and
extends the memory. -/
theorem runOp_next {C : Ctx} {s s' : St} {op : Op} (hs : s.Good) (hfp : s.fp < maxCells)
    (hpc : s.pc < C.ops.size) (e : runOp C s op = .ok s') (hj : ∀ c d f, op ≠ .jump c d f)
    (hk : ∀ i o m f, op ≠ .keccak i o m f) :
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
    refine ⟨?_, ?_, (runOp_spec (ins := .setConstant (g ^ o) k) hs hfp hpc (by simp [OpOf]) e).le⟩ <;>
    · simp only [runOp, bind_ok] at e
      obtain ⟨_, _, s1, hs1, e⟩ := e
      simp only [pure_ok] at e; subst e
      obtain ⟨m, -, rfl⟩ := St.withMem_ok hs1
      rfl
  | deref a o c mode =>
    have hle := (runOp_spec (ins := .deref (g ^ a) (g ^ o) (g ^ c) mode) hs hfp hpc
      (by simp [OpOf]) e).le
    simp only [runOp, bind_ok] at e
    obtain ⟨a1, -, p, -, e⟩ := e
    split_ifs at e
    · simp [bind_ok] at e
    simp only [bind_ok] at e
    obtain ⟨⟨a2, s2⟩, hlog, a3, -, s3, hs3, e⟩ := e
    simp only [pure_ok] at e; subst e
    obtain ⟨f2, -, -⟩ := St.derefCell_ok hs hlog
    obtain ⟨m', -, rfl⟩ := St.withMem_ok hs3
    exact ⟨congrArg (· + 1) f2.pc, f2.fp, hle⟩
  | jump c d f => exact absurd rfl (hj c d f)
  | keccak i o m f => exact absurd rfl (hk i o m f)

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


/-- **A `KECCAK` writes its output run**: thirteen cells under `st`, the first under a stream write
or `w0`, the second under a stream write or `w1`; it moves to the next `pc` in the same frame and
extends the memory. -/
theorem keccak_writes {C : Ctx} {s s' : St} {ins : Array ℕ} {out : ℕ} {imm : K} {flags : KeccakFlags}
    (hs : s.Good) (e : runOp C s (.keccak ins out imm flags) = .ok s') :
    s.mem ≤ s'.mem ∧ s'.fp = s.fp ∧ s'.pc = s.pc + 1 ∧
      (flags.st = true → ∀ j < 13, s'.mem.written (s.fp + (out + j)) = true) ∧
      ((flags.sw.isSome || flags.w0) = true → s'.mem.written (s.fp + out) = true) ∧
      ((flags.sw.isSome || flags.w1) = true → s'.mem.written (s.fp + (out + 1)) = true) := by
  obtain ⟨cells, output, hle, -, -, -, -, hw, hpc, hfp, -, -⟩ := keccak_mem hs e
  have hin : ∀ x v, (x, v) ∈ kWrites s.mem s.fp out flags output → s'.mem.written x = true :=
    fun x v hx ↦ written_of_get (hw _ hx)
  have hst13 : flags.st = true → ∀ (j : ℕ) (hj : j < 13),
      (s.fp + (out + j), cellsOfState output flags.outOdd ⟨j, hj⟩) ∈
        kWrites s.mem s.fp out flags output := fun hst j hj ↦ by
    simp only [kWrites, hst, ↓reduceIte]
    exact List.mem_map.mpr ⟨⟨j, hj⟩, List.mem_finRange _, rfl⟩
  refine ⟨hle, hfp, hpc, fun hst j hj ↦ hin _ _ (hst13 hst j hj), fun h ↦ ?_, fun h ↦ ?_⟩
  · by_cases hst : flags.st = true
    · simpa using hin _ _ (hst13 hst 0 (by omega))
    · rw [Bool.not_eq_true] at hst
      rcases hsw : flags.sw with _ | c
      · have hw0 : flags.w0 = true := by simpa [hsw] using h
        exact hin _ (firstOutputCell output) (by simp [kWrites, hst, hsw, hw0])
      · exact hin _ (streamCells c (s.mem.peek (s.fp + out)) (s.mem.peek (s.fp + (out + 1)))
          (outputValue output)).1 (by simp [kWrites, hst, hsw])
  · by_cases hst : flags.st = true
    · exact hin _ _ (hst13 hst 1 (by omega))
    · rw [Bool.not_eq_true] at hst
      rcases hsw : flags.sw with _ | c
      · have hw1 : flags.w1 = true := by simpa [hsw] using h
        exact hin _ (secondOutputCell flags.trunc output) (by simp [kWrites, hst, hsw, hw1])
      · exact hin _ (streamCells c (s.mem.peek (s.fp + out)) (s.mem.peek (s.fp + (out + 1)))
          (outputValue output)).2 (by simp [kWrites, hst, hsw])

end

end LeanVM.Guest.Mode
