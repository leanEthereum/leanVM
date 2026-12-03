/-
  Rv64mcFaithful.ProofF.Whir.LanesOf.Defs

  What the parts of `lanes_of`' proof (`verify_whir`'s closure 0, `Rv64mc.GenF.Verifier.Whir.
  VerifyWhirVerifyStackedOpeningClosure1.Closure0`, 92 instructions) share: the entry's facts (`Ent`), the words the
  prologue saves (`Sv`), what every part keeps (`Kp`), and the exit at label 79 (`FinS`), where the three paths (an
  empty result, level `0`'s copy, a deeper level's `ext_row`) store the header into the slot. The Model's lanes as
  limbs (`lanes`) and their elements by index (`lanes_ext`, `lanes_zero`).

  ## Main definitions

  * `lanes`, `Ent`, `Cs`, `Sv`, `Kp`, `FinS`

  ## Main results

  * `extRow_length`, `extRow_get`, `lanes_ext_length`, `lanes_ext_get`, `lanes_zero_length`, `lanes_zero_get`
  * `Kp.row`: the row's words kept
-/

import Rv64mcFaithful.ProofF.Whir.Contracts
import Rv64mcFaithful.ProofF.Heap.Step
import Rv64mcFaithful.ProofF.Alloc.AllocateFirstFitDefs
import Rv64mc.TacticH.SymTH
import Rv64mc.Model.Extra.Transcript
import Rv64mc.GenF.Tmpl.Verifier.Whir.VerifyWhirVerifyStackedOpeningClosure1.Closure0

namespace Rv64mc.ProofF.Whir.LanesOf

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Alloc.AllocateFirstFit (AffSpecT)
open Rv64mc.GenF.Verifier.Whir.VerifyWhirVerifyStackedOpeningClosure1.Closure0 (Link tmpl)

/-! ## The Model's lanes -/

/-- The lanes of `lanes_of(level, row)` as limbs, `level` in `a1`. -/
def lanes (row : List Word) (regs : Reg → Word) : List (Word × Word) :=
  (Model.lanesOfRust (regs .x11).toNat row).map Model.limbs

theorem extRow_length : ∀ row : List Word, (Model.extRowRust row).length = row.length / 2
  | _ :: _ :: rest => by
    rw [Model.extRowRust, List.length_cons, extRow_length rest]; simp only [List.length_cons]; omega
  | [] => rfl
  | [_] => by simp [Model.extRowRust]

theorem extRow_get : ∀ (row : List Word) (k : Nat) (h : k < (Model.extRowRust row).length),
    Model.limbs (Model.extRowRust row)[k] =
      (row[2 * k]'(by rw [extRow_length] at h; omega), row[2 * k + 1]'(by rw [extRow_length] at h; omega))
  | c0 :: c1 :: rest, 0, _ => by simp [Model.extRowRust, Model.limbs_ofLimbsW]
  | c0 :: c1 :: rest, k + 1, h => by
    simp only [Model.extRowRust, List.getElem_cons_succ]
    rw [extRow_get rest k (by simpa [Model.extRowRust] using h)]
    simp only [show 2 * (k + 1) = 2 * k + 2 by omega, List.getElem_cons_succ]
  | [], _, h => absurd h (by simp [Model.extRowRust])
  | [_], _, h => absurd h (by simp [Model.extRowRust])

theorem lanes_ext_length {row : List Word} {regs : Reg → Word} (h : regs .x11 ≠ 0#64) :
    (lanes row regs).length = row.length / 2 := by
  have : (regs .x11).toNat ≠ 0 := fun e => h (BitVec.eq_of_toNat_eq (by simpa using e))
  simp [lanes, Model.lanesOfRust, this, extRow_length]

theorem lanes_ext_get {row : List Word} {regs : Reg → Word} (h : regs .x11 ≠ 0#64) {k : Nat}
    (hk : k < (lanes row regs).length) :
    (lanes row regs)[k] = (row[2 * k]'(by rw [lanes_ext_length h] at hk; omega),
      row[2 * k + 1]'(by rw [lanes_ext_length h] at hk; omega)) := by
  have h0 : (regs .x11).toNat ≠ 0 := fun e => h (BitVec.eq_of_toNat_eq (by simpa using e))
  simp only [lanes, Model.lanesOfRust, h0, ↓reduceIte, List.getElem_map]
  exact extRow_get row k _

theorem lanes_zero_length {row : List Word} {regs : Reg → Word} (h : regs .x11 = 0#64) :
    (lanes row regs).length = row.length := by
  simp [lanes, Model.lanesOfRust, h]

theorem lanes_zero_get {row : List Word} {regs : Reg → Word} (h : regs .x11 = 0#64) {k : Nat}
    (hk : k < (lanes row regs).length) :
    (lanes row regs)[k] = (row[row.length - 1 - k]'(by rw [lanes_zero_length h] at hk; omega), 0#64) := by
  simp only [lanes, Model.lanesOfRust, h, BitVec.toNat_zero, ↓reduceIte, List.getElem_map, List.getElem_reverse,
    Model.limbs_ofK, BF64.toBitVec_ofBitVec]

/-! ## The entry -/

/-- **The entry's facts**: the template and its callees, the image's allocator at both of the template's references,
the contract's precondition (`own = []`), its stopping hypothesis and its continuation. -/
structure Ent (env : EnvH) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (row : List Word) (live : List Hole)
    (τ : Nat) (Q : State rvIsa → Prop) (ret top : Word) (rest : List Frame) (regs : Reg → Word)
    (m : MachineState) : Prop where
  hp : p[i]? = some (tmpl L)
  hL : L.WF p
  hae : env.alloc = AllocEnv.image
  hD : L.d_ALLOCATOR.addr = 0xa0002008#64
  hD1 : L.d_ALLOCATOR_1.addr = 0xa0002008#64
  haff : AffSpecT env p L.allocateFirstFit.idx
  hhalt : HaltH env p L.halt.idx
  ra : regs .x1 = ret
  sp : regs .x2 = top
  stk : env.stackLimit.toNat + 80 ≤ top.toNat
  st : env.Static m
  pre : LanesPre env row live [] τ regs m
  heap : HeapPre env.alloc live [] τ m
  al : top.toNat % 16 = 0
  win : WindowsH env top m
  hstop : ∀ fr st r' m', HeapStop env.alloc τ (lanesP row regs m) regs m r' m' →
    rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩
  hk : ∀ r' m', HoldsTH.post env
    (fun regs m r' m' => HeapPost env.alloc live [] τ (lanesP row regs m) (LanesPost row live [] τ regs m r' m') m')
    (HeapW env live [] (SretOut GenF.Layouts.Vec.byteSize)) ret top regs m r' m' →
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩

/-! ## What the parts keep -/

/-- The callee-saved registers the function never writes. -/
def Cs (regs R : Reg → Word) : Prop :=
  R .x21 = regs .x21 ∧ R .x22 = regs .x22 ∧ R .x23 = regs .x23 ∧ R .x24 = regs .x24 ∧ R .x25 = regs .x25 ∧
    R .x26 = regs .x26 ∧ R .x27 = regs .x27

/-- The six words the prologue saves. -/
def Sv (top ret : Word) (regs : Reg → Word) (M : MachineState) : Prop :=
  M.getMem (top + 18446744073709551608#64) = ret ∧ M.getMem (top + 18446744073709551600#64) = regs .x8 ∧
    M.getMem (top + 18446744073709551592#64) = regs .x9 ∧ M.getMem (top + 18446744073709551584#64) = regs .x18 ∧
    M.getMem (top + 18446744073709551576#64) = regs .x19 ∧ M.getMem (top + 18446744073709551568#64) = regs .x20

/-- **What every part keeps**: the saved words, the contract's frame from the entry, the static data, the code. -/
def Kp (env : EnvH) (live : List Hole) (top ret : Word) (regs : Reg → Word) (m M : MachineState) : Prop :=
  Sv top ret regs M ∧ FrameW (HeapW env live [] (SretOut GenF.Layouts.Vec.byteSize) regs m) m M ∧ env.Static M ∧
    M.code = m.code

/-- **The exit** (label 79): the header's three words in `s1`, `a0`, `a1` (`cap`, `ptr`, the lanes' count), the
buffer holding the lanes and owning `bufs`, each new and ending below `τ` plus the peak, the allocator in memory. -/
def FinS (env : EnvH) (row : List Word) (live : List Hole) (τ : Nat) (top ret : Word) (regs : Reg → Word)
    (m : MachineState) (R : Reg → Word) (M : MachineState) : Prop :=
  R .x2 = top + 18446744073709551536#64 ∧ R .x8 = regs .x10 ∧ Cs regs R ∧ Kp env live top ret regs m M ∧
    ∃ (cap : Nat) (bufs : List Hole) (h' : LHeap), R .x9 = BitVec.ofNat 64 cap ∧
      R .x11 = BitVec.ofNat 64 (lanes row regs).length ∧ (lanes row regs).length ≤ cap ∧
      (R .x10).toNat + 16 * cap < 2 ^ 64 ∧ BufH (R .x10) (16 * cap) bufs ∧
      (∀ k (h : k < (lanes row regs).length), EAtH M (R .x10 + BitVec.ofNat 64 (16 * k)) (lanes row regs)[k]) ∧
      AllocAt env.alloc M h' (bufs ++ live) ∧ ∀ b ∈ bufs, b ∉ live ∧ b.stop ≤ τ + lanesP row regs m

/-- **After the prologue** (labels 11 and 41): the frame's `sp`, the slot in `s0`, the length in `s1`, the row in `s2`,
the level in `a1`, the heap as at the entry. -/
def ProS (env : EnvH) (live : List Hole) (τ : Nat) (top ret : Word) (regs : Reg → Word) (m : MachineState)
    (R : Reg → Word) (M : MachineState) : Prop :=
  R .x2 = top + 18446744073709551536#64 ∧ R .x8 = regs .x10 ∧ R .x9 = regs .x13 ∧ R .x18 = regs .x12 ∧
    R .x11 = regs .x11 ∧ Cs regs R ∧ Kp env live top ret regs m M ∧ HeapPre env.alloc live [] τ M

/-- **`ext_row`'s copy loop's head** (label 32) with `k` lanes copied, `k` below the `n = len / 2` lanes: the buffer
`P` in `a0`, its block new and in use, the cursors `a1 = P + 8 + 16 k` and `s2 = row + 8 + 16 k`, the end
`s3 = P + 8 + 16 n`, the lanes `j < k` at `P + 16 j`. -/
def ExtI (env : EnvH) (row : List Word) (live : List Hole) (τ : Nat) (top ret : Word) (regs : Reg → Word)
    (m : MachineState) (k : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  R .x2 = top + 18446744073709551536#64 ∧ R .x8 = regs .x10 ∧ Cs regs R ∧ Kp env live top ret regs m M ∧
    R .x9 = BitVec.ofNat 64 (row.length / 2) ∧ R .x18 = regs .x12 + BitVec.ofNat 64 (8 + 16 * k) ∧
    ∃ (P : Word) (h' : LHeap), R .x10 = P ∧ R .x11 = P + BitVec.ofNat 64 (8 + 16 * k) ∧
      R .x19 = P + BitVec.ofNat 64 (8 + 16 * (row.length / 2)) ∧ k < row.length / 2 ∧
      AllocAt env.alloc M h' (⟨P.toNat, alignSize (16 * (row.length / 2))⟩ :: live) ∧
      (⟨P.toNat, alignSize (16 * (row.length / 2))⟩ : Hole) ∉ live ∧
      P.toNat + alignSize (16 * (row.length / 2)) ≤ τ + lanesP row regs m ∧
      ∀ j (h : 2 * j + 1 < row.length), j < k → EAtH M (P + BitVec.ofNat 64 (16 * j)) (row[2 * j], row[2 * j + 1])

/-- **Level `0`'s copy loop's head** (label 70) with `k` lanes copied, `k` below the length `n`: the buffer `P` in
`a0`, its block new and in use, the cursors `a2 = P + 8 + 16 k` and `s2 = row + 8 (n - 1 - k)` (the words from the
last), the end `a3 = P + 16 n + 8`, `s1 = a1 = n`, lane `j < k` the word `n - 1 - j` with high word `0`. -/
def ZeroI (env : EnvH) (row : List Word) (live : List Hole) (τ : Nat) (top ret : Word) (regs : Reg → Word)
    (m : MachineState) (k : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  R .x2 = top + 18446744073709551536#64 ∧ R .x8 = regs .x10 ∧ Cs regs R ∧ Kp env live top ret regs m M ∧
    R .x9 = BitVec.ofNat 64 row.length ∧ R .x11 = BitVec.ofNat 64 row.length ∧
    R .x18 = regs .x12 + BitVec.ofNat 64 (8 * (row.length - 1 - k)) ∧
    ∃ (P : Word) (h' : LHeap), R .x10 = P ∧ R .x12 = P + BitVec.ofNat 64 (8 + 16 * k) ∧
      R .x13 = P + BitVec.ofNat 64 (16 * row.length + 8) ∧ k < row.length ∧
      AllocAt env.alloc M h' (⟨P.toNat, alignSize (16 * row.length)⟩ :: live) ∧
      (⟨P.toNat, alignSize (16 * row.length)⟩ : Hole) ∉ live ∧
      P.toNat + alignSize (16 * row.length) ≤ τ + lanesP row regs m ∧
      ∀ j (h : j < row.length), j < k →
        EAtH M (P + BitVec.ofNat 64 (16 * j)) (row[row.length - 1 - j], 0#64)

theorem toNat_shr {w : Word} {k : Nat} : (w >>> k).toNat = w.toNat / 2 ^ k := by
  simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

theorem toNat_shl {w : Word} {k : Nat} (h : w.toNat * 2 ^ k < 2 ^ 64) : (w <<< k).toNat = w.toNat * 2 ^ k := by
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; exact Nat.mod_eq_of_lt h

/-- **The row's words are kept** by any memory in the contract's frame: they are protected (`ProtH`) and apart
from the slot. -/
theorem row_kept {env : EnvH} {row : List Word} {live : List Hole} {τ : Nat} {regs : Reg → Word}
    {m M : MachineState} (hP : LanesPre env row live [] τ regs m)
    (hF : FrameW (HeapW env live [] (SretOut GenF.Layouts.Vec.byteSize) regs m) m M) :
    ∀ k (h : k < row.length), M.getMem (regs .x12 + BitVec.ofNat 64 (8 * k)) = row[k] := by
  intro k hk
  obtain ⟨-, -, -, h0 | ⟨⟨-, -, ⟨hlt, hpr⟩, hw⟩, hap⟩⟩ := hP
  · subst h0; simp at hk
  have e : (regs .x12 + BitVec.ofNat 64 (8 * k)).toNat = (regs .x12).toNat + 8 * k := toNat_add_ofNat (by omega)
  rw [hF _ fun hW => ?_, hw k hk]
  obtain ⟨h1, h2, h3⟩ := hpr (regs .x12 + BitVec.ofNat 64 (8 * k)) (by omega) (by omega)
  rcases hW with h | h | h | ⟨hb, ht, hp⟩
  · exact h1 h
  · unfold SretOut Rv64mc.Spec.Transcript.Apart at *; simp only [GenF.Layouts.Vec.byteSize] at *; omega
  · exact h2 h
  · obtain ⟨b, hb', hm⟩ := h3 hb ht
    exact hp ⟨b, hb', List.not_mem_nil, hm⟩

/-- **The row is aligned** where it is not empty. -/
theorem row_al {env : EnvH} {row : List Word} {live : List Hole} {τ : Nat} {regs : Reg → Word}
    {m : MachineState} (hP : LanesPre env row live [] τ regs m) : row.length = 0 ∨ (regs .x12).toNat % 8 = 0 := by
  obtain ⟨-, -, -, h0 | ⟨⟨h8, -⟩, -⟩⟩ := hP
  · exact .inl (by simp [h0])
  · exact .inr h8

/-- **The row lies in a window**, where it is not empty. -/
theorem row_win {env : EnvH} {row : List Word} {live : List Hole} {τ : Nat} {regs : Reg → Word}
    {m : MachineState} (hP : LanesPre env row live [] τ regs m) (hn : row.length ≠ 0) :
    (0x10000000 ≤ (regs .x12).toNat ∧ (regs .x12).toNat + 8 * row.length ≤ 0x78000000) ∨
      (0xa0000000 ≤ (regs .x12).toNat ∧ (regs .x12).toNat + 8 * row.length ≤ 0xc0000000) := by
  obtain ⟨-, -, -, h0 | ⟨⟨h8, hr | ⟨hw, -⟩, -, -⟩, -⟩⟩ := hP
  · subst h0; simp at hn
  · omega
  · have e1 : (regs .x12).toNat / 8 * 8 = (regs .x12).toNat := by omega
    have e2 : ((regs .x12).toNat + 8 * row.length + 7) / 8 * 8 = (regs .x12).toNat + 8 * row.length := by omega
    rw [e1, e2, Nat.add_sub_cancel_left] at hw
    have := inWindow_iff.1 hw
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (regs .x12).isLt] at this
    exact this

end Rv64mc.ProofF.Whir.LanesOf
