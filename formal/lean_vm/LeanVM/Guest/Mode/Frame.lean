module

import LeanVM.Prover.ExecuteSound
public import LeanVM.Prover.ExecuteLinked
public import LeanVM.Prover.ExecuteCompleteOp
public import LeanVM.Prover.ExecuteHint

/-!
# What one executor step writes

`Reads s op`: the cells instruction `op` reads at state `s` are written (a `MUL` either forward or
back-solved, its product nonzero where its known operand is zero, `ZNz`), the written part of
`OpModed`; with the reference's part
(`RefOk`) and the token part (`TokOk`: no token in a cell the instruction writes, a `KECCAK`'s
`KeccakModed`) it gives `OpModed` (`opModed_of`). A step that is neither a `JUMP` nor a `KECCAK` moves to
the next `pc` in the same frame and extends the memory (`runOp_next`); an `XOR` or a `SET`
writes its target (`runOp_writes`).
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
known operand is then nonzero), a `MUL` copying a token its other operand `1`, a continued `KECCAK`'s token
cell holding a token; a `KECCAK`'s message cells, those its flags skip apart, and the cells its stream write merges
into. -/
def Reads (s : St) : Op → Prop
  | .xor a b _ => s.mem.written (s.fp + a) = true ∧ s.mem.written (s.fp + b) = true
  | .mul a b c => (s.mem.written (s.fp + a) = true ∧ s.mem.written (s.fp + b) = true) ∨
    (s.mem.written (s.fp + c) = true ∧ s.mem.written (s.fp + a) = true ∧ ZNz s a c) ∨
    (s.mem.written (s.fp + c) = true ∧ s.mem.written (s.fp + b) = true ∧ ZNz s b c) ∨
    ((s.mem.tokenOf (s.fp + a)).isSome = true ∧ s.mem.get (s.fp + b) = some 1) ∨
    (s.mem.get (s.fp + a) = some 1 ∧ (s.mem.tokenOf (s.fp + b)).isSome = true)
  | .set _ _ => True
  | .deref a _ _ _ => s.mem.written (s.fp + a) = true
  | .jump c d f => s.mem.written (s.fp + c) = true ∧ s.mem.written (s.fp + d) = true ∧
    s.mem.written (s.fp + f) = true
  | .keccak ins tok out _ flags =>
    (∀ c, flags.skips c = false → s.mem.written (kCell s.fp ins c) = true) ∧
    (flags.sw.isSome = true → s.mem.written (s.fp + out) = true ∧ s.mem.written (s.fp + (out + 1)) = true) ∧
    (flags.linked = true → (s.mem.tokenOf (s.fp + tok)).isSome = true)

/-- The reference's part of `OpModed`: a `MUL` holds, and a `DEREF`'s pointer times `g^o` and a
taken `JUMP`'s frame are powers below `maxCells`. -/
def RefOk (M : ℕ → E) (s : St) : Op → Prop
  | .mul a b c => M (s.fp + a) * M (s.fp + b) = M (s.fp + c)
  | .deref a o _ _ => ∃ b < maxCells, (M (s.fp + a)).limb 0 * g ^ o = g ^ b
  | .jump c _ f => M (s.fp + c) ≠ 0 → ∃ k < maxCells, (M (s.fp + f)).limb 0 = g ^ k
  | _ => True

/-- The token part of `OpModed`: no cell an instruction may write holds a token (a `MUL`'s three,
whichever it solves for, or, for a copy of a token, its target unwritten and in no other token's class; a
`DEREF`'s two sides as
`DerefTok` says), and a `KECCAK`'s whole `KeccakModed`. -/
def TokOk (M : ℕ → E) (s : St) : Op → Prop
  | .xor _ _ c => s.mem.tokenOf (s.fp + c) = none
  | .mul a b c => (s.mem.tokenOf (s.fp + a) = none ∧ s.mem.tokenOf (s.fp + b) = none ∧
    s.mem.tokenOf (s.fp + c) = none) ∨
    ((s.mem.tokenOf (s.fp + a)).isSome = true ∧ s.mem.written (s.fp + c) = false ∧
      s.mem.linkOk (s.fp + a) (s.fp + c) = true) ∨
    ((s.mem.tokenOf (s.fp + b)).isSome = true ∧ s.mem.written (s.fp + c) = false ∧
      s.mem.linkOk (s.fp + b) (s.fp + c) = true)
  | .set o _ => s.mem.tokenOf (s.fp + o) = none
  | .deref a o o3 mode => ∀ b, (M (s.fp + a)).limb 0 * g ^ o = g ^ b →
    DerefTok s.mem mode b (s.fp + o3)
  | .keccak ins tok out imm flags => KeccakModed M s ins tok out imm flags
  | _ => True

theorem written_of_get' {m : Mem} {c : ℕ} {v : E} (h : m.get c = some v) : m.written c = true := by
  simp [Mem.written, h]

/-- The reads written, the reference's part and the token part give `OpModed`, the memory agreeing
with `M`. -/
theorem opModed_of {M : ℕ → E} {s : St} {op : Op} (hag : Agree s.mem M) (h1 : Reads s op)
    (h2 : RefOk M s op) (h3 : TokOk M s op) : OpModed M s op := by
  have hnz : ∀ o c, ZNz s o c → (M (s.fp + o) = 0 → M (s.fp + c) = 0) → M (s.fp + o) ≠ 0 :=
    fun o c ⟨u, v, hu, hv, huv⟩ h0 hz ↦ by
      rw [hag.get _ _ hu] at hz h0
      rw [hag.get _ _ hv] at h0
      exact huv hz (h0 hz)
  cases op with
  | xor => exact ⟨h1.1, h1.2, h3⟩
  | mul a b c =>
    change M (s.fp + a) * M (s.fp + b) = M (s.fp + c) at h2
    have nt : ∀ x, s.mem.written x = true → (s.mem.tokenOf x).isSome = true → False := fun x hw ht ↦ by
      simp [Mem.noTok_of_written hw (hag.get_tok ht)] at ht
    rcases h1 with h | ⟨h1, h1', h4⟩ | ⟨h1, h1', h4⟩ | ⟨ta, hb⟩ | ⟨ha, tb⟩
    · rcases h3 with ⟨-, -, tc⟩ | ⟨t, -⟩ | ⟨t, -⟩
      · exact Or.inl ⟨h.1, h.2, tc⟩
      · exact (nt _ h.1 t).elim
      · exact (nt _ h.2 t).elim
    · rcases h3 with ⟨-, tb, -⟩ | ⟨t, -⟩ | ⟨-, hw, -⟩
      · exact Or.inr (Or.inl ⟨h1, h1', hnz _ _ h4 fun h ↦ by rw [← h2, h, zero_mul], tb⟩)
      · exact (nt _ h1' t).elim
      · rw [hw] at h1; cases h1
    · rcases h3 with ⟨ta, -, -⟩ | ⟨-, hw, -⟩ | ⟨t, -⟩
      · exact Or.inr (Or.inr (Or.inl ⟨h1, h1', hnz _ _ h4 fun h ↦ by rw [← h2, h, mul_zero], ta⟩))
      · rw [hw] at h1; cases h1
      · exact (nt _ h1' t).elim
    · rcases h3 with ⟨ta', -, -⟩ | ⟨-, hw, hl⟩ | ⟨t, -⟩
      · rw [ta'] at ta; cases ta
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨ta, written_of_get' hb, hag.get _ _ hb, hw, hl⟩)))
      · exact (nt _ (written_of_get' hb) t).elim
    · rcases h3 with ⟨-, tb', -⟩ | ⟨t, -⟩ | ⟨-, hw, hl⟩
      · rw [tb'] at tb; cases tb
      · exact (nt _ (written_of_get' ha) t).elim
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨written_of_get' ha, hag.get _ _ ha, tb, hw, hl⟩)))
  | set => exact h3
  | deref =>
    obtain ⟨b, hb, he⟩ := h2
    exact ⟨h1, b, hb, he, h3 b he⟩
  | jump => exact ⟨h1.1, h1.2.1, h1.2.2, h2⟩
  | keccak => exact h3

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
theorem runOp_next {C : Ctx} {s s' : St} {op : Op} (hs : s.Good) (hS : s.mem.Sound)
    (hfp : s.fp < maxCells)
    (hpc : s.pc < C.ops.size) (e : runOp C s op = .ok s') (hj : ∀ c d f, op ≠ .jump c d f)
    (hk : ∀ i t o m f, op ≠ .keccak i t o m f) :
    s'.pc = s.pc + 1 ∧ s'.fp = s.fp ∧ s.mem ≤ s'.mem := by
  cases op with
  | xor a b c =>
    have hle := (xor_spec hs hS hfp hpc e).le
    obtain ⟨m1, -, rfl, -, -⟩ := xor_run hS e
    exact ⟨rfl, rfl, hle⟩
  | mul a b c =>
    have hle := (mul_spec hs hS hfp hpc e).le
    obtain ⟨m0, m1, -, -, rfl, -, -⟩ := mul_run hS e
    exact ⟨rfl, rfl, hle⟩
  | set o k => exact ⟨(runOp_set e).1, (runOp_set e).2, (set_spec hs hfp hpc e).le⟩
  | deref a o c mode =>
    have hle := (deref_spec hs hS hfp hpc e).le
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
  | keccak i t o m f => exact absurd rfl (hk i t o m f)

theorem put_written {m m' : Mem} {c : ℕ} {v : E} (hm : m.WF) (e : m.put c v = .ok m') :
    m'.written c = true :=
  written_of_get (Mem.put_ok hm e).2.2

theorem operand_of_written {m : Mem} {c : ℕ} (hw : m.written c = true) :
    ∃ v, m.operand c = .ok (some v) := by
  obtain ⟨v, hv⟩ := Mem.get_of_written hw
  exact ⟨v, by unfold Mem.operand; rw [hv]; rfl⟩

/-- An `XOR` or a `MUL` whose operands are written writes its target with their combination. -/
theorem combine_writes {m m' : Mem} {op : E → E → E} {one : E} {ca cb cc : ℕ} (hm : m.WF)
    (ha : m.written ca = true) (hb : m.written cb = true)
    (e : m.combine op one ca cb cc = .ok m') : m'.written cc = true := by
  obtain ⟨va, hva⟩ := operand_of_written ha
  obtain ⟨vb, hvb⟩ := operand_of_written hb
  rw [combine_data hva hvb] at e
  exact put_written hm e

/-- An `XOR` or a `SET` whose reads are written (`Reads`) writes its target. -/
theorem runOp_writes {C : Ctx} {s s' : St} {op : Op} {a b c : ℕ} {k : E} (hs : s.Good)
    (hc : op = .xor a b c ∨ op = .set c k) (hr : Reads s op)
    (e : runOp C s op = .ok s') : s'.mem.written (s.fp + c) = true := by
  have hens : ∀ (m : Mem) (x y : ℕ), m.written (s.fp + c) = true →
      ((m.ensure x).ensure y).written (s.fp + c) = true := fun m x y h ↦
    written_mono (Mem.le_trans (Mem.le_ensure _ _) (Mem.le_ensure _ _)) h
  rcases hc with rfl | rfl
  · obtain ⟨ha, hb⟩ := hr
    have e' := e
    simp only [runOp, bind_ok] at e'
    obtain ⟨ca, hca, cb, hcb, cc, hcc, s1, hs1, e'⟩ := e'
    simp only [pure_ok] at e'; subst e'
    obtain ⟨m, hm, rfl⟩ := St.withMem_ok hs1
    obtain ⟨rfl, -⟩ := cellAt_ok hca
    obtain ⟨rfl, -⟩ := cellAt_ok hcb
    obtain ⟨rfl, -⟩ := cellAt_ok hcc
    simp only [bind_ok, pure_ok] at hm
    obtain ⟨m1, hm1, rfl⟩ := hm
    exact hens _ _ _ (combine_writes hs.wf ha hb hm1)
  · simp only [runOp, bind_ok] at e
    obtain ⟨cc, hcc, s1, hs1, e⟩ := e
    simp only [pure_ok] at e; subst e
    obtain ⟨m, hm, rfl⟩ := St.withMem_ok hs1
    obtain ⟨rfl, -⟩ := cellAt_ok hcc
    exact put_written hs.wf hm

end

end LeanVM.Guest.Mode
