module

public import LeanVM.Prover.ExecuteCompleteHint
public import LeanVM.Prover.ExecuteKeccak
import LeanVM.Parameters.Field
import Mathlib.Tactic.NormNum

/-!
# The executor's instructions are complete

`RefRd rd M`: the reference reader reads `M` at every power below `2^62` it reads, those cells
lying below `maxCells`. `OpModed M s op`: the cells instruction `op` reads at state `s` are written
(for a `MUL`, both operands, or the result and one operand, nonzero in `M`, or a token and a
one, the token copied to an unwritten result whose class holds no other token), the cells it writes hold no token, a `DEREF`'s pointer times `g^o` is a power below `maxCells`, and so is a taken
`JUMP`'s frame. Then, if the reference executes the instruction at the state's registers on `M` to
registers whose `pc` is in the program, the executor's instruction succeeds, keeps `Fine`, extends
the memory and moves to those registers (`runOp_complete`). A `KECCAK`'s obligations are in
`ExecuteCompleteKeccak.lean`.
-/

namespace LeanVM.Prover.Exec

open LeanVM.Parameters LeanVM.Semantics

@[expose] public section

/-- The reference reader `rd` reads `M` on cells below `maxCells`, and nothing above. -/
def RefRd (rd : K → Option E) (M : ℕ → E) : Prop :=
  ∀ c v, c < 2 ^ 62 → rd (g ^ c) = some v → c < maxCells ∧ M c = v

/-- Registers whose `pc` is in the program. -/
def NextOk (C : Ctx) (r : Registers K) : Prop := ∃ k < C.ops.size, r.pc = g ^ k

/-- What a `DEREF` of mode `mode` needs to store between cells `b` and `c`: no token where it
writes a value, and a token copied only to a cell without a value or another token. -/
def DerefTok (m : Mem) : DerefMode → ℕ → ℕ → Prop
  | .cell, b, c => (m.written b = true → m.tokenOf c = none) ∧
    ((m.tokenOf b).isSome → m.written c = false ∧ m.linkOk b c = true)
  | _, b, _ => m.tokenOf b = none

/-- What a `KECCAK` needs from the state it runs at: the message cells it reads written, a hinted
value if it takes one (`kHint`: the entry hinted sets no bit past the value), its previous state found as `KPrev` says, its
input formed (on `M`'s words), a stream write's cell `0` without a low limb, its writes `M`'s and
on cells holding no token, its token cell unwritten, without a token, and in no class with an
output cell. -/
def KeccakModed (M : ℕ → E) (s : St) (ins : Array ℕ) (tok out : ℕ) (imm : K) (f : KeccakFlags) :
    Prop :=
  (∀ c, f.skips c = false → s.mem.written (kCell s.fp ins c) = true) ∧
    (f.free = true → (kHint f s.free).isSome = true) ∧ s.fp + out < maxCells ∧
    ∃ prev continues tokCells output, KPrev s tok f.linked prev continues tokCells ∧
      kOutput (kCells M s.fp ins f) imm f prev (kFree f s.free) = some output ∧
      (f.sw.isSome = true → (kCells M s.fp ins f 0).limb 0 = 0) ∧
      (∀ x ∈ kWrites s.mem s.fp out f output, x.1 < maxCells ∧ M x.1 = x.2 ∧
        s.mem.tokenOf x.1 = none) ∧
      ∀ d ∈ kMore s.fp out f, d < maxCells ∧ s.mem.get d = none ∧ s.mem.tokenOf d = none ∧
        ∀ x ∈ kWrites s.mem s.fp out f output, ¬ SameCls s.mem x.1 d

/-- What an instruction needs from the state it runs at. -/
def OpModed (M : ℕ → E) (s : St) : Op → Prop
  | .xor a b c => s.mem.written (s.fp + a) = true ∧ s.mem.written (s.fp + b) = true ∧
    s.mem.tokenOf (s.fp + c) = none
  | .mul a b c =>
    (s.mem.written (s.fp + a) = true ∧ s.mem.written (s.fp + b) = true ∧
      s.mem.tokenOf (s.fp + c) = none) ∨
    (s.mem.written (s.fp + c) = true ∧ s.mem.written (s.fp + a) = true ∧ M (s.fp + a) ≠ 0 ∧
      s.mem.tokenOf (s.fp + b) = none) ∨
    (s.mem.written (s.fp + c) = true ∧ s.mem.written (s.fp + b) = true ∧ M (s.fp + b) ≠ 0 ∧
      s.mem.tokenOf (s.fp + a) = none) ∨
    ((s.mem.tokenOf (s.fp + a)).isSome = true ∧ s.mem.written (s.fp + b) = true ∧ M (s.fp + b) = 1 ∧
      s.mem.written (s.fp + c) = false ∧ s.mem.linkOk (s.fp + a) (s.fp + c) = true) ∨
    (s.mem.written (s.fp + a) = true ∧ M (s.fp + a) = 1 ∧ (s.mem.tokenOf (s.fp + b)).isSome = true ∧
      s.mem.written (s.fp + c) = false ∧ s.mem.linkOk (s.fp + b) (s.fp + c) = true)
  | .set o _ => s.mem.tokenOf (s.fp + o) = none
  | .deref a o o3 mode => s.mem.written (s.fp + a) = true ∧
    ∃ b < maxCells, (M (s.fp + a)).limb 0 * g ^ o = g ^ b ∧ DerefTok s.mem mode b (s.fp + o3)
  | .jump c d f => s.mem.written (s.fp + c) = true ∧ s.mem.written (s.fp + d) = true ∧
    s.mem.written (s.fp + f) = true ∧
    (M (s.fp + c) ≠ 0 → ∃ k < maxCells, (M (s.fp + f)).limb 0 = g ^ k)
  | .keccak ins tok out imm flags => KeccakModed M s ins tok out imm flags

/-- What a completed instruction gives. -/
structure OpDone (C : Ctx) (M : ℕ → E) (s s' : St) (r' : Registers K) : Prop where
  fine : Fine M s'
  le : s.mem ≤ s'.mem
  steps : s'.steps = s.steps
  regs : (⟨g ^ s'.pc, g ^ s'.fp⟩ : Registers K) = r'
  pc : s'.pc < C.ops.size

theorem Mem.noTok_of_written {m : Mem} {c : ℕ} (h : m.written c = true) :
    m.get c = none → m.tokenOf c = none := fun hg ↦ by
  obtain ⟨v, hv⟩ := Mem.get_of_written h
  rw [hv] at hg; cases hg

theorem Agree.operand {m : Mem} {M : ℕ → E} (h : Agree m M) {c : ℕ} (hw : m.written c = true) :
    m.operand c = .ok (some (M c)) := by
  obtain ⟨v, hv⟩ := Mem.get_of_written hw
  unfold Mem.operand
  rw [hv, h.get c v hv]
  rfl

theorem combine_data {m : Mem} {op : E → E → E} {one va vb : E} {ca cb cc : ℕ}
    (ha : m.operand ca = .ok (some va)) (hb : m.operand cb = .ok (some vb)) :
    m.combine op one ca cb cc = m.put cc (op va vb) := by
  unfold Mem.combine
  rw [ha, ok_bind, hb, ok_bind]

theorem Mem.held_of_written {m : Mem} {c : ℕ} (h : m.written c = true) : m.held c = true := by
  simp [Mem.held, h]

theorem Mem.held_false {m : Mem} {c : ℕ} (hw : ¬ m.written c = true) (ht : m.tokenOf c = none) :
    m.held c = false := by
  simp [Mem.held, ht, Bool.eq_false_iff.mpr hw]

theorem backSolve_none {m : Mem} {ca cb cc : ℕ} (h : ¬ (m.held cc && m.held ca != m.held cb) = true) :
    m.backSolve ca cb cc = pure m := by
  unfold Mem.backSolve; exact ite_eq_right h

theorem backSolve_a {m : Mem} {ca cb cc : ℕ} {vc va : E} (hc : m.get cc = some vc)
    (ha : m.get ca = some va) (hb : m.held cb = false) (hva : va ≠ 0) :
    m.backSolve ca cb cc = m.put cb (vc * va⁻¹) := by
  have hhc : m.held cc = true := Mem.held_of_written (by simp [Mem.written, hc])
  have hha : m.held ca = true := Mem.held_of_written (by simp [Mem.written, ha])
  unfold Mem.backSolve
  rw [ite_eq_left (by simp [hhc, hha, hb])]
  simp only [hha, ↓reduceIte, hc, ha, hva]

theorem backSolve_b {m : Mem} {ca cb cc : ℕ} {vc vb : E} (hc : m.get cc = some vc)
    (hb : m.get cb = some vb) (ha : m.held ca = false) (hvb : vb ≠ 0) :
    m.backSolve ca cb cc = m.put ca (vc * vb⁻¹) := by
  have hhc : m.held cc = true := Mem.held_of_written (by simp [Mem.written, hc])
  have hhb : m.held cb = true := Mem.held_of_written (by simp [Mem.written, hb])
  unfold Mem.backSolve
  rw [ite_eq_left (by simp [hhc, hhb, ha])]
  simp only [ha, Bool.false_eq_true, ↓reduceIte, hc, hb, hvb]

theorem store_held2 {m : Mem} {a2 a3 : ℕ} {v : E} (h : m.get a2 = some v) :
    m.store a2 a3 = m.put a3 v := by
  have hh : m.held a2 = true := Mem.held_of_written (by simp [Mem.written, h])
  unfold Mem.store Mem.copy
  rw [ite_eq_left hh, h]

theorem store_tok2 {m : Mem} {a2 a3 : ℕ} (hg : m.get a2 = none) (ht : (m.tokenOf a2).isSome = true)
    (hw : m.written a3 = false) (hlk : m.linkOk a2 a3 = true) :
    m.store a2 a3 = .ok (m.link a2 a3) := by
  have hh : m.held a2 = true := by simp [Mem.held, ht]
  unfold Mem.store Mem.copy
  rw [ite_eq_left hh, hg]
  simp [hw, hlk]

theorem store_held3 {m : Mem} {a2 a3 : ℕ} {v : E} (h2 : m.held a2 = false)
    (h : m.get a3 = some v) : m.store a2 a3 = m.put a2 v := by
  have hh : m.held a3 = true := Mem.held_of_written (by simp [Mem.written, h])
  unfold Mem.store Mem.copy
  rw [ite_eq_right (by simp [h2]), ite_eq_left hh, h]

theorem store_tok3 {m : Mem} {a2 a3 : ℕ} (h2 : m.held a2 = false) (hg : m.get a3 = none)
    (ht : (m.tokenOf a3).isSome = true) (hw : m.written a2 = false)
    (hlk : m.linkOk a3 a2 = true) : m.store a2 a3 = .ok (m.link a3 a2) := by
  have hh : m.held a3 = true := by simp [Mem.held, ht]
  unfold Mem.store Mem.copy
  rw [ite_eq_right (by simp [h2]), ite_eq_left hh, hg]
  simp [hw, hlk]

theorem store_none {m : Mem} {a2 a3 : ℕ} (h2 : m.held a2 = false) (h3 : m.held a3 = false) :
    m.store a2 a3 = .ok (m.link a2 a3) := by
  unfold Mem.store
  rw [ite_eq_right (by simp [h2]), ite_eq_right (by simp [h3])]
  rfl

theorem Agree.read {m : Mem} {M : ℕ → E} (h : Agree m M) {c : ℕ} (hw : m.written c = true) :
    m.read c = .ok (M c) := by
  obtain ⟨v, hv⟩ := Mem.get_of_written hw
  unfold Mem.read
  rw [hv, h.get c v hv]
  rfl

theorem Agree.get_written {m : Mem} {M : ℕ → E} (h : Agree m M) {c : ℕ} (hw : m.written c = true) :
    m.get c = some (M c) := by
  obtain ⟨v, hv⟩ := Mem.get_of_written hw
  rw [hv, h.get c v hv]

theorem Agree.peek {m : Mem} {M : ℕ → E} (h : Agree m M) {c : ℕ} (hw : m.written c = true) :
    m.peek c = M c := by
  obtain ⟨v, hv⟩ := Mem.get_of_written hw
  rw [Mem.peek_of_get hv, h.get c v hv]

theorem RefRd.at {rd : K → Option E} {M : ℕ → E} (h : RefRd rd M) {fp o : ℕ} {v : E}
    (hfp : fp < maxCells) (ho : o < 2 ^ 28) (hr : rd (g ^ fp * g ^ o) = some v) :
    fp + o < maxCells ∧ M (fp + o) = v := by
  rw [← pow_add] at hr
  exact h _ _ (by unfold maxCells at hfp; omega) hr

theorem next_done {C : Ctx} {M : ℕ → E} {s s' : St} {r' : Registers K} (hs' : Fine M s')
    (hle : s.mem ≤ s'.mem) (hst : s'.steps = s.steps) (hpc : s'.pc = s.pc + 1) (hfp : s'.fp = s.fp)
    (hr : r' = (⟨g ^ s.pc, g ^ s.fp⟩ : Registers K).next) (hnext : NextOk C r')
    (hpc0 : s.pc < C.ops.size) (hsz : C.ops.size ≤ 2 ^ 30) : OpDone C M s s' r' := by
  have hr' : r' = ⟨g ^ s'.pc, g ^ s'.fp⟩ := by rw [hr, next_gpow, hpc, hfp]
  refine ⟨hs', hle, hst, hr'.symm, ?_⟩
  obtain ⟨k, hk, hk'⟩ := hnext
  rw [hr'] at hk'
  have := gpow_inj (by omega) (by omega) hk'
  omega

theorem xor_complete {C : Ctx} {M : ℕ → E} {s : St} {rd : K → Option E} {r' : Registers K}
    {a b c : ℕ} (hs : Fine M s) (hrd : RefRd rd M) (hsm : a < 2 ^ 28 ∧ b < 2 ^ 28 ∧ c < 2 ^ 28)
    (hpc : s.pc < C.ops.size) (hsz : C.ops.size ≤ 2 ^ 30) (hnext : NextOk C r')
    (hex : executeWith rd ⟨g ^ s.pc, g ^ s.fp⟩ (.xor (g ^ a) (g ^ b) (g ^ c)) = some r')
    (hmo : OpModed M s (.xor a b c)) :
    ∃ s', runOp C s (.xor a b c) = .ok s' ∧ OpDone C M s s' r' := by
  simp only [executeWith, Option.bind_eq_bind, Option.bind_eq_some_iff] at hex
  obtain ⟨vA, hA, vB, hB, vC, hC, hg⟩ := hex
  simp [guard] at hg
  obtain ⟨rfl, rfl⟩ := hg
  obtain ⟨ha, hb, hc⟩ := hsm
  obtain ⟨hau, hMa⟩ := hrd.at hs.fp ha hA
  obtain ⟨hbu, hMb⟩ := hrd.at hs.fp hb hB
  obtain ⟨hcu, hMc⟩ := hrd.at hs.fp hc hC
  obtain ⟨m1, e1, h1, le1, -⟩ := hs.agree.put (v := vA + vB) (by rw [hMc]) hcu fun _ ↦ hmo.2.2
  have h2 := (h1.ensure hau).ensure hbu
  refine ⟨{ s with mem := (m1.ensure (s.fp + a)).ensure (s.fp + b), pc := s.pc + 1 }, ?_,
    next_done ⟨h2, hs.dl, hs.small, hs.fp⟩
      (Mem.le_trans le1 (Mem.le_trans (Mem.le_ensure _ _) (Mem.le_ensure _ _))) rfl rfl rfl rfl
      hnext hpc hsz⟩
  simp only [runOp]
  rw [cellAt_eq hau, ok_bind, cellAt_eq hbu, ok_bind, cellAt_eq hcu, ok_bind,
    St.withMem_eq (m := (m1.ensure (s.fp + a)).ensure (s.fp + b)) (by
      rw [combine_data (hs.agree.operand hmo.1) (hs.agree.operand hmo.2.1), hMa, hMb, e1]; rfl),
    ok_bind]
  rfl

theorem mul_tail {m0 : Mem} {M : ℕ → E} (h : Agree m0 M) {ca cb cc : ℕ} (wa : m0.written ca = true)
    (wb : m0.written cb = true) (hMc : M cc = M ca * M cb) (hau : ca < maxCells)
    (hbu : cb < maxCells) (hcu : cc < maxCells) (ht : m0.get cc = none → m0.tokenOf cc = none) :
    ∃ X, (do return ((← m0.combine (· * ·) 1 ca cb cc).ensure ca).ensure cb :
      Except Fault Mem) = .ok X ∧ Agree X M ∧ m0 ≤ X := by
  obtain ⟨m1, e1, h1, le1, -⟩ := h.put hMc hcu ht
  refine ⟨(m1.ensure ca).ensure cb, ?_, (h1.ensure hau).ensure hbu,
    Mem.le_trans le1 (Mem.le_trans (Mem.le_ensure _ _) (Mem.le_ensure _ _))⟩
  rw [combine_data (h.operand wa) (h.operand wb), e1]
  rfl

/-- A token's cell holds no value. -/
theorem Agree.get_tok {m : Mem} {M : ℕ → E} (h : Agree m M) {c : ℕ} (ht : (m.tokenOf c).isSome = true) :
    m.get c = none := by
  unfold Mem.tokenOf at ht
  unfold Mem.get
  split at ht
  · rename_i k hk
    simp only [hk]
    obtain ⟨t, htt⟩ := Option.isSome_iff_exists.mp ht
    exact h.tagged k t htt
  · simp at ht

theorem operand_tok {m : Mem} {c : ℕ} (hg : m.get c = none) (ht : (m.tokenOf c).isSome = true) :
    m.operand c = .ok none := by
  unfold Mem.operand
  rw [hg]
  simp [ht]

theorem copy_tok {m : Mem} {src dst : ℕ} (hg : m.get src = none) (hw : m.written dst = false)
    (hlk : m.linkOk src dst = true) : m.copy src dst = .ok (m.link src dst) := by
  unfold Mem.copy
  rw [hg]
  simp [hw, hlk]

theorem combine_copy_a {m : Mem} {op : E → E → E} {one : E} {ca cb cc : ℕ}
    (ha : m.operand ca = .ok none) (hb : m.operand cb = .ok (some one)) :
    m.combine op one ca cb cc = m.copy ca cc := by
  unfold Mem.combine
  rw [ha, ok_bind, hb, ok_bind]
  simp

theorem combine_copy_b {m : Mem} {op : E → E → E} {one : E} {ca cb cc : ℕ}
    (ha : m.operand ca = .ok (some one)) (hb : m.operand cb = .ok none) :
    m.combine op one ca cb cc = m.copy cb cc := by
  unfold Mem.combine
  rw [ha, ok_bind, hb, ok_bind]
  simp

/-- **A token copied across a `MUL` by one**: the token in `src`, the result `cc` unwritten and in no class
holding another token. -/
theorem mul_copy {m0 : Mem} {M : ℕ → E} (h : Agree m0 M) {src cc : ℕ} (ht : (m0.tokenOf src).isSome = true)
    (hcw : m0.written cc = false) (hlk : m0.linkOk src cc = true) (hM : M src = M cc) (hsu : src < maxCells)
    (hcu : cc < maxCells) :
    m0.copy src cc = .ok (m0.link src cc) ∧ Agree (m0.link src cc) M ∧ m0 ≤ m0.link src cc := by
  have gs := h.get_tok ht
  have gc := Mem.get_of_not_written (by rw [hcw]; decide)
  exact ⟨copy_tok gs hcw hlk, h.link gs gc hM hsu hcu,
    (Mem.link_ok h.wf gs gc hlk ⟨h.mem, h.tsize⟩).1⟩

theorem mul_complete {C : Ctx} {M : ℕ → E} {s : St} {rd : K → Option E} {r' : Registers K}
    {a b c : ℕ} (hs : Fine M s) (hrd : RefRd rd M) (hsm : a < 2 ^ 28 ∧ b < 2 ^ 28 ∧ c < 2 ^ 28)
    (hpc : s.pc < C.ops.size) (hsz : C.ops.size ≤ 2 ^ 30) (hnext : NextOk C r')
    (hex : executeWith rd ⟨g ^ s.pc, g ^ s.fp⟩ (.mulNative (g ^ a) (g ^ b) (g ^ c)) = some r')
    (hmo : OpModed M s (.mul a b c)) :
    ∃ s', runOp C s (.mul a b c) = .ok s' ∧ OpDone C M s s' r' := by
  simp only [executeWith, Option.bind_eq_bind, Option.bind_eq_some_iff] at hex
  obtain ⟨vA, hA, vB, hB, vC, hC, hg⟩ := hex
  simp [guard] at hg
  obtain ⟨rfl, hr⟩ := hg
  obtain ⟨ha, hb, hc⟩ := hsm
  obtain ⟨hau, hMa⟩ := hrd.at hs.fp ha hA
  obtain ⟨hbu, hMb⟩ := hrd.at hs.fp hb hB
  obtain ⟨hcu, hMc⟩ := hrd.at hs.fp hc hC
  have hMc' : M (s.fp + c) = M (s.fp + a) * M (s.fp + b) := by rw [hMa, hMb, hMc]
  have fin : ∀ X, s.mem ≤ X → Agree X M →
      runOp C s (.mul a b c) = .ok { s with mem := X, pc := s.pc + 1 } →
      ∃ s', runOp C s (.mul a b c) = .ok s' ∧ OpDone C M s s' r' := fun X le h e ↦
    ⟨_, e, next_done ⟨h, hs.dl, hs.small, hs.fp⟩ le rfl rfl rfl hr.symm hnext hpc hsz⟩
  by_cases wa : s.mem.written (s.fp + a) = true <;> by_cases wb : s.mem.written (s.fp + b) = true
  · have htc : s.mem.get (s.fp + c) = none → s.mem.tokenOf (s.fp + c) = none := by
      rcases hmo with h | h | h | h | h
      · exact fun _ ↦ h.2.2
      · exact Mem.noTok_of_written h.1
      · exact Mem.noTok_of_written h.1
      · exact absurd (hs.agree.get_tok h.1) (Option.isSome_iff_ne_none.mp wa)
      · exact absurd (hs.agree.get_tok h.2.2.1) (Option.isSome_iff_ne_none.mp wb)
    obtain ⟨X, eX, hX, leX⟩ := mul_tail hs.agree wa wb hMc' hau hbu hcu htc
    refine fin X leX hX ?_
    simp only [runOp]
    rw [cellAt_eq hau, ok_bind, cellAt_eq hbu, ok_bind, cellAt_eq hcu, ok_bind,
      St.withMem_eq (m := X) (by
        rw [backSolve_none (by simp [Mem.held_of_written wa, Mem.held_of_written wb]), pure_bind']
        exact eX), ok_bind]
    rfl
  · by_cases hcp : (s.mem.tokenOf (s.fp + b)).isSome = true
    · obtain ⟨ha1, hcw, hlk⟩ : M (s.fp + a) = 1 ∧ s.mem.written (s.fp + c) = false ∧
          s.mem.linkOk (s.fp + b) (s.fp + c) = true := by
        rcases hmo with h | h | h | h | h
        · exact absurd h.2.1 wb
        · exact absurd (h.2.2.2 ▸ hcp) (by decide)
        · exact absurd h.2.1 wb
        · exact absurd h.2.1 wb
        · exact ⟨h.2.1, h.2.2.2⟩
      have hc0 : ¬ (s.mem.held (s.fp + c) && s.mem.held (s.fp + a) != s.mem.held (s.fp + b)) = true := by
        have hb : s.mem.held (s.fp + b) = true := by simp [Mem.held, hcp]
        rw [Mem.held_of_written wa, hb]; simp
      obtain ⟨e1, h1, le1⟩ := mul_copy hs.agree hcp hcw hlk (by rw [hMc', ha1, one_mul]) hbu hcu
      refine fin _ (Mem.le_trans le1 (Mem.le_trans (Mem.le_ensure _ _) (Mem.le_ensure _ _)))
        ((h1.ensure hau).ensure hbu) ?_
      simp only [runOp]
      rw [cellAt_eq hau, ok_bind, cellAt_eq hbu, ok_bind, cellAt_eq hcu, ok_bind,
        St.withMem_eq (m := ((s.mem.link (s.fp + b) (s.fp + c)).ensure (s.fp + a)).ensure (s.fp + b)) (by
          rw [backSolve_none hc0, pure_bind',
            combine_copy_b (by rw [hs.agree.operand wa, ha1]) (operand_tok (hs.agree.get_tok hcp) hcp), e1]
          rfl), ok_bind]
      rfl
    obtain ⟨wc, hna, htb⟩ : s.mem.written (s.fp + c) = true ∧ M (s.fp + a) ≠ 0 ∧
        s.mem.tokenOf (s.fp + b) = none := by
      rcases hmo with h | h | h | h | h
      · exact absurd h.2.1 wb
      · exact ⟨h.1, h.2.2⟩
      · exact absurd h.2.1 wb
      · exact absurd h.2.1 wb
      · exact absurd h.2.2.1 hcp
    have hv : s.mem.peek (s.fp + c) * (M (s.fp + a))⁻¹ = M (s.fp + b) := by
      rw [hs.agree.peek wc, hMc', mul_comm (M (s.fp + a)), mul_assoc, mul_inv_cancel₀ hna, mul_one]
    obtain ⟨m0, e0, h0, le0, g0⟩ := hs.agree.put hv.symm hbu fun _ ↦ htb
    obtain ⟨X, eX, hX, leX⟩ := mul_tail h0
      (Option.isSome_iff_exists.mpr ⟨_, le0.get _ _ (Mem.get_of_written wa).choose_spec⟩)
      (Option.isSome_iff_exists.mpr ⟨_, g0⟩) hMc' hau hbu hcu (Mem.noTok_of_written
        (Option.isSome_iff_exists.mpr ⟨_, le0.get _ _ (Mem.get_of_written wc).choose_spec⟩))
    refine fin X (Mem.le_trans le0 leX) hX ?_
    simp only [runOp]
    rw [cellAt_eq hau, ok_bind, cellAt_eq hbu, ok_bind, cellAt_eq hcu, ok_bind,
      St.withMem_eq (m := X) (by
        rw [backSolve_a (hs.agree.get_written wc) (hs.agree.get_written wa)
          (Mem.held_false wb htb) hna, ← hs.agree.peek wc, e0, ok_bind]
        exact eX), ok_bind]
    rfl
  · by_cases hcp : (s.mem.tokenOf (s.fp + a)).isSome = true
    · obtain ⟨hb1, hcw, hlk⟩ : M (s.fp + b) = 1 ∧ s.mem.written (s.fp + c) = false ∧
          s.mem.linkOk (s.fp + a) (s.fp + c) = true := by
        rcases hmo with h | h | h | h | h
        · exact absurd h.1 wa
        · exact absurd h.2.1 wa
        · exact absurd (h.2.2.2 ▸ hcp) (by decide)
        · exact ⟨h.2.2.1, h.2.2.2⟩
        · exact absurd h.1 wa
      have hc0 : ¬ (s.mem.held (s.fp + c) && s.mem.held (s.fp + a) != s.mem.held (s.fp + b)) = true := by
        have ha : s.mem.held (s.fp + a) = true := by simp [Mem.held, hcp]
        rw [Mem.held_of_written wb, ha]; simp
      obtain ⟨e1, h1, le1⟩ := mul_copy hs.agree hcp hcw hlk (by rw [hMc', hb1, mul_one]) hau hcu
      refine fin _ (Mem.le_trans le1 (Mem.le_trans (Mem.le_ensure _ _) (Mem.le_ensure _ _)))
        ((h1.ensure hau).ensure hbu) ?_
      simp only [runOp]
      rw [cellAt_eq hau, ok_bind, cellAt_eq hbu, ok_bind, cellAt_eq hcu, ok_bind,
        St.withMem_eq (m := ((s.mem.link (s.fp + a) (s.fp + c)).ensure (s.fp + a)).ensure (s.fp + b)) (by
          rw [backSolve_none hc0, pure_bind',
            combine_copy_a (operand_tok (hs.agree.get_tok hcp) hcp) (by rw [hs.agree.operand wb, hb1]), e1]
          rfl), ok_bind]
      rfl
    obtain ⟨wc, hnb, hta⟩ : s.mem.written (s.fp + c) = true ∧ M (s.fp + b) ≠ 0 ∧
        s.mem.tokenOf (s.fp + a) = none := by
      rcases hmo with h | h | h | h | h
      · exact absurd h.1 wa
      · exact absurd h.2.1 wa
      · exact ⟨h.1, h.2.2⟩
      · exact absurd h.1 hcp
      · exact absurd h.1 wa
    have hv : s.mem.peek (s.fp + c) * (M (s.fp + b))⁻¹ = M (s.fp + a) := by
      rw [hs.agree.peek wc, hMc', mul_assoc, mul_inv_cancel₀ hnb, mul_one]
    obtain ⟨m0, e0, h0, le0, g0⟩ := hs.agree.put hv.symm hau fun _ ↦ hta
    obtain ⟨X, eX, hX, leX⟩ := mul_tail h0 (Option.isSome_iff_exists.mpr ⟨_, g0⟩)
      (Option.isSome_iff_exists.mpr ⟨_, le0.get _ _ (Mem.get_of_written wb).choose_spec⟩)
      hMc' hau hbu hcu (Mem.noTok_of_written
        (Option.isSome_iff_exists.mpr ⟨_, le0.get _ _ (Mem.get_of_written wc).choose_spec⟩))
    refine fin X (Mem.le_trans le0 leX) hX ?_
    simp only [runOp]
    rw [cellAt_eq hau, ok_bind, cellAt_eq hbu, ok_bind, cellAt_eq hcu, ok_bind,
      St.withMem_eq (m := X) (by
        rw [backSolve_b (hs.agree.get_written wc) (hs.agree.get_written wb)
          (Mem.held_false wa hta) hnb, ← hs.agree.peek wc, e0, ok_bind]
        exact eX), ok_bind]
    rfl
  · exfalso
    rcases hmo with h | h | h | h | h
    · exact wa h.1
    · exact wa h.2.1
    · exact wb h.2.1
    · exact wb h.2.1
    · exact wa h.1

theorem set_complete {C : Ctx} {M : ℕ → E} {s : St} {rd : K → Option E} {r' : Registers K}
    {o : ℕ} {k : E} (hs : Fine M s) (hrd : RefRd rd M) (hsm : o < 2 ^ 28)
    (hpc : s.pc < C.ops.size) (hsz : C.ops.size ≤ 2 ^ 30) (hnext : NextOk C r')
    (hex : executeWith rd ⟨g ^ s.pc, g ^ s.fp⟩ (.setConstant (g ^ o) k) = some r')
    (hmo : OpModed M s (.set o k)) :
    ∃ s', runOp C s (.set o k) = .ok s' ∧ OpDone C M s s' r' := by
  simp only [executeWith, Option.bind_eq_bind, Option.bind_eq_some_iff] at hex
  obtain ⟨v, hv, hg⟩ := hex
  simp [guard] at hg
  obtain ⟨rfl, rfl⟩ := hg
  obtain ⟨hou, hMo⟩ := hrd.at hs.fp hsm hv
  obtain ⟨m1, e1, h1, le1, -⟩ := hs.agree.put hMo hou fun _ ↦ hmo
  refine ⟨{ s with mem := m1, pc := s.pc + 1 }, ?_,
    next_done ⟨h1, hs.dl, hs.small, hs.fp⟩ le1 rfl rfl rfl rfl hnext hpc hsz⟩
  simp only [runOp]
  rw [cellAt_eq hou, ok_bind, St.withMem_eq (m := m1) e1, ok_bind]
  rfl

theorem deref_complete {C : Ctx} {M : ℕ → E} {s : St} {rd : K → Option E} {r' : Registers K}
    {o1 o2 o3 : ℕ} {mode : DerefMode} (hs : Fine M s) (hrd : RefRd rd M)
    (hsm : o1 < 2 ^ 28 ∧ o2 < 2 ^ 28 ∧ o3 < 2 ^ 28)
    (hpc : s.pc < C.ops.size) (hsz : C.ops.size ≤ 2 ^ 30) (hnext : NextOk C r')
    (hex : executeWith rd ⟨g ^ s.pc, g ^ s.fp⟩ (.deref (g ^ o1) (g ^ o2) (g ^ o3) mode) = some r')
    (hmo : OpModed M s (.deref o1 o2 o3 mode)) :
    ∃ s', runOp C s (.deref o1 o2 o3 mode) = .ok s' ∧ OpDone C M s s' r' := by
  simp only [executeWith, Option.bind_eq_bind, Option.bind_eq_some_iff] at hex
  obtain ⟨p, hp, u, hu, v3, h3, v2, h2, hg⟩ := hex
  simp [guard] at hu hg
  obtain ⟨hv, hr⟩ := hg
  obtain ⟨ho1, -, ho3⟩ := hsm
  obtain ⟨w1, b, hb, hpb, htk⟩ := hmo
  obtain ⟨a1u, hM1⟩ := hrd.at hs.fp ho1 hp
  obtain ⟨a3u, hM3⟩ := hrd.at hs.fp ho3 h3
  rw [hM1] at hpb
  rw [hpb] at h2
  obtain ⟨a2u, hM2⟩ := hrd b v2 (by unfold maxCells at hb; omega) h2
  have hpK : p.limb 1 = 0 := hu
  obtain ⟨D', eD, hD1, hD2⟩ := St.derefCell_complete hs.dl hs.small (f := .wildPointer p) hb hpb
  have fin : ∀ m0, s.mem ≤ m0 → Agree m0 M →
      runOp C s (.deref o1 o2 o3 mode) = .ok { s with
        mem := ((m0.ensure (s.fp + o1)).ensure b).ensure (s.fp + o3), dl := D',
        pc := s.pc + 1 } →
      ∃ s', runOp C s (.deref o1 o2 o3 mode) = .ok s' ∧ OpDone C M s s' r' := fun m0 le h e ↦
    ⟨_, e, next_done ⟨((h.ensure a1u).ensure a2u).ensure a3u, hD1, hD2, hs.fp⟩
      (Mem.le_trans le (Mem.le_trans (Mem.le_trans (Mem.le_ensure _ _) (Mem.le_ensure _ _))
        (Mem.le_ensure _ _))) rfl rfl rfl hr.symm hnext hpc hsz⟩
  have hpre : ∀ X (F : Mem → Except Fault Mem), F s.mem = .ok X →
      (do
        let s' ← ({ s with dl := D' } : St).withMem F
        pure { s' with pc := s.pc + 1 } : Except Fault St) =
        .ok { s with mem := X, dl := D', pc := s.pc + 1 } := fun X F hF ↦ by
    rw [St.withMem_eq (s := { s with dl := D' }) (m := X) hF, ok_bind]; rfl
  cases mode with
  | cell =>
    have hM23 : M b = M (s.fp + o3) := by rw [hM2, hM3]; exact hv
    have ht0 : s.mem.Tidy := ⟨hs.agree.mem, hs.agree.tsize⟩
    have hst : ∀ m0, s.mem.store b (s.fp + o3) = .ok m0 → s.mem ≤ m0 → Agree m0 M →
        ∃ s', runOp C s (.deref o1 o2 o3 .cell) = .ok s' ∧ OpDone C M s s' r' := fun m0 e le h ↦ by
      refine fin m0 le h ?_
      simp only [runOp]
      rw [cellAt_eq a1u, ok_bind, hs.agree.read w1, hM1, ok_bind]
      simp only [ne_eq, hpK, not_true_eq_false, ↓reduceIte]
      rw [eD, ok_bind]
      dsimp only
      rw [cellAt_eq a3u, ok_bind]
      refine hpre _ _ ?_
      rw [e, ok_bind]; rfl
    by_cases w2 : s.mem.written b = true
    · obtain ⟨m0, e0, h0, le0, -⟩ := hs.agree.put (v := M b) hM23.symm a3u fun _ ↦ htk.1 w2
      exact hst m0 (by rw [store_held2 (hs.agree.get_written w2)]; exact e0) le0 h0
    have g2 := Mem.get_of_not_written w2
    by_cases t2 : (s.mem.tokenOf b).isSome = true
    · obtain ⟨w3, hlk⟩ := htk.2 t2
      have g3 := Mem.get_of_not_written (by rw [w3]; decide)
      exact hst _ (store_tok2 g2 t2 w3 hlk) (Mem.link_ok hs.agree.wf g2 g3 hlk ht0).1
        (hs.agree.link g2 g3 hM23 a2u a3u)
    have t2' : s.mem.tokenOf b = none := Option.not_isSome_iff_eq_none.mp t2
    have hb0 := Mem.held_false w2 t2'
    by_cases w3 : s.mem.written (s.fp + o3) = true
    · obtain ⟨m0, e0, h0, le0, -⟩ := hs.agree.put (v := M (s.fp + o3)) hM23 a2u fun _ ↦ t2'
      exact hst m0 (by rw [store_held3 hb0 (hs.agree.get_written w3)]; exact e0) le0 h0
    have g3 := Mem.get_of_not_written w3
    have hlk3 : s.mem.linkOk (s.fp + o3) b = true := by simp [Mem.linkOk, t2']
    have hlk2 : s.mem.linkOk b (s.fp + o3) = true := by simp [Mem.linkOk, t2']
    by_cases t3 : (s.mem.tokenOf (s.fp + o3)).isSome = true
    · exact hst _ (store_tok3 hb0 g3 t3 (by simpa using w2) hlk3)
        (Mem.link_ok hs.agree.wf g3 g2 hlk3 ht0).1 (hs.agree.link g3 g2 hM23.symm a3u a2u)
    · exact hst _ (store_none hb0 (Mem.held_false w3 (Option.not_isSome_iff_eq_none.mp t3)))
        (Mem.link_ok hs.agree.wf g2 g3 hlk2 ht0).1 (hs.agree.link g2 g3 hM23 a2u a3u)
  | pc =>
    obtain ⟨m0, e0, h0, le0, -⟩ := hs.agree.put (v := ofK (g ^ (s.pc + 2)))
      (by rw [hM2, hv]; simp only [derefSource, pow_add, mul_comm]) a2u fun _ ↦ htk
    refine fin m0 le0 h0 ?_
    simp only [runOp]
    rw [cellAt_eq a1u, ok_bind, hs.agree.read w1, hM1, ok_bind]
    simp only [ne_eq, hpK, not_true_eq_false, ↓reduceIte]
    rw [eD, ok_bind]
    dsimp only
    rw [cellAt_eq a3u, ok_bind]
    refine hpre _ _ ?_
    rw [e0, ok_bind]; rfl
  | fp =>
    obtain ⟨m0, e0, h0, le0, -⟩ := hs.agree.put (v := ofK (g ^ s.fp)) (by rw [hM2, hv]; rfl) a2u
      fun _ ↦ htk
    refine fin m0 le0 h0 ?_
    simp only [runOp]
    rw [cellAt_eq a1u, ok_bind, hs.agree.read w1, hM1, ok_bind]
    simp only [ne_eq, hpK, not_true_eq_false, ↓reduceIte]
    rw [eD, ok_bind]
    dsimp only
    rw [cellAt_eq a3u, ok_bind]
    refine hpre _ _ ?_
    rw [e0, ok_bind]; rfl

theorem inK_of {what : String} {v : E} (h : v.limb 1 = 0) : inK what v = .ok (v.limb 0) := by
  unfold inK; rw [ite_eq_left h]; rfl

theorem jump_complete {C : Ctx} {M : ℕ → E} {s : St} {rd : K → Option E} {r' : Registers K}
    {c d f : ℕ} (hs : Fine M s) (hrd : RefRd rd M) (hsm : c < 2 ^ 28 ∧ d < 2 ^ 28 ∧ f < 2 ^ 28)
    (hpc : s.pc < C.ops.size) (hsz : C.ops.size ≤ 2 ^ 30) (hnext : NextOk C r')
    (hex : executeWith rd ⟨g ^ s.pc, g ^ s.fp⟩ (.jump (g ^ c) (g ^ d) (g ^ f)) = some r')
    (hmo : OpModed M s (.jump c d f)) :
    ∃ s', runOp C s (.jump c d f) = .ok s' ∧ OpDone C M s s' r' := by
  simp only [executeWith, Option.bind_eq_bind, Option.bind_eq_some_iff] at hex
  obtain ⟨vc, hc, vd, hd, vf, hf, u, hu, hg⟩ := hex
  simp [guard] at hu hg
  obtain ⟨hcK, hdK, hfK⟩ := hu
  obtain ⟨hoc, hod, hof⟩ := hsm
  obtain ⟨wc, wd, wf, hjf⟩ := hmo
  obtain ⟨cu, hMc⟩ := hrd.at hs.fp hoc hc
  obtain ⟨du, hMd⟩ := hrd.at hs.fp hod hd
  obtain ⟨fu, hMf⟩ := hrd.at hs.fp hof hf
  have hX := ((hs.agree.ensure cu).ensure du).ensure fu
  have hle : s.mem ≤ ((s.mem.ensure (s.fp + c)).ensure (s.fp + d)).ensure (s.fp + f) :=
    Mem.le_trans (Mem.le_trans (Mem.le_ensure _ _) (Mem.le_ensure _ _)) (Mem.le_ensure _ _)
  have hpre : runOp C s (.jump c d f) = (if vc.limb 0 = 0 then
      pure { s with
        mem := ((s.mem.ensure (s.fp + c)).ensure (s.fp + d)).ensure (s.fp + f), pc := s.pc + 1 }
      else do
        let (pc, s1) ← ({ s with
          mem := ((s.mem.ensure (s.fp + c)).ensure (s.fp + d)).ensure (s.fp + f) } : St).logOr
          (vd.limb 0) C.ops.size (.notAGPower "JUMP target" (vd.limb 0))
        let (fp, s2) ← s1.logOr (vf.limb 0) maxCells (.notAGPower "JUMP fp" (vf.limb 0))
        pure { s2 with pc, fp }) := by
    simp only [runOp]
    rw [cellAt_eq cu, ok_bind, cellAt_eq du, ok_bind, cellAt_eq fu, ok_bind,
      hs.agree.read wc, hMc, ok_bind, inK_of hcK, ok_bind, hs.agree.read wd, hMd, ok_bind,
      inK_of hdK, ok_bind, hs.agree.read wf, hMf, ok_bind, inK_of hfK, ok_bind,
      St.withMem_eq (m := ((s.mem.ensure (s.fp + c)).ensure (s.fp + d)).ensure (s.fp + f)) rfl,
      ok_bind]
  by_cases h0 : vc = 0
  · rw [ite_eq_left h0] at hg
    refine ⟨{ s with
      mem := ((s.mem.ensure (s.fp + c)).ensure (s.fp + d)).ensure (s.fp + f), pc := s.pc + 1 },
      by rw [hpre, ite_eq_left (by rw [h0, limb_zero])]; rfl,
      next_done ⟨hX, hs.dl, hs.small, hs.fp⟩ hle rfl rfl rfl hg.symm hnext hpc hsz⟩
  · rw [ite_eq_right h0] at hg
    have h0' : vc.limb 0 ≠ 0 := fun h ↦ h0 (eq_zero_of_limbs h hcK)
    obtain ⟨k, hk, hkpc⟩ := hnext
    rw [← hg] at hkpc
    obtain ⟨k', hk', hkf⟩ := hjf (by rw [hMc]; exact h0)
    rw [hMf] at hkf
    dsimp only at hkpc
    set s1 : St := { s with mem := ((s.mem.ensure (s.fp + c)).ensure (s.fp + d)).ensure (s.fp + f) }
    have f1 : Fine M s1 := ⟨hX, hs.dl, hs.small, hs.fp⟩
    obtain ⟨D1, e1, d11, d12⟩ := St.logOr_complete (s := s1) f1.dl f1.small
      (f := .notAGPower "JUMP target" (g ^ k)) hk hsz
    obtain ⟨D2, e2, d21, d22⟩ := St.logOr_complete (s := { s1 with dl := D1 }) d11 d12
      (f := .notAGPower "JUMP fp" (g ^ k')) hk' (by unfold maxCells; norm_num)
    refine ⟨{ s1 with dl := D2, pc := k, fp := k' }, ?_, ⟨hX, d21, d22, hk'⟩, hle, rfl, ?_, hk⟩
    · rw [hpre, ite_eq_right h0', hkpc, e1, ok_bind]
      dsimp only
      rw [hkf, e2, ok_bind]
      rfl
    · rw [← hg, ← hkpc, ← hkf]

end

end LeanVM.Prover.Exec
