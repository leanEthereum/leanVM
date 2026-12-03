/-
  Rv64mcFaithful.ProofF.Field.ESumChainParts

  **The states of `<E>::sum::<Chain<IntoIter<E>, IntoIter<E>>>` and its parts after half `a`** (the template
  `GenF.Verifier.Field.E.SumChainIntoIterEIntoIterE`, 77 instructions, two calls of `HoleList::deallocate` with
  `__rust_dealloc`'s `used -= size` inlined).

  The `Chain` lies at `a0`: half `a`'s `IntoIter` (`buf`, `ptr`, `cap`, `end`) at offset 0, half `b`'s at 32, `None`
  a `buf` word of zero. Each half xors its elements left into `(s2, s0)` and frees its buffer where its capacity is
  not zero. Every state carries `St` (the frame's words as after the prologue, `pro`), the heap's state `HS` of the
  drop (`Shared/Lemmas/Free.lean`) with the buffers still to free, and the registers the next part reads. The
  free sites close with `Shared/Lemmas/Free.lean`'s `free_site`.

  ## Main definitions

  * `Fx`, `pro`, `St`, `Post`, `HB`, `It`, `fold`, `L2`

  ## Main results

  * `epi` (label 65), `free2` (label 53), `free1` (label 35), `loop2_step`, `loop2` (label 47), `mid` (label 45)
  * `It.read`, `It.al`, `It.zero`, `dec`, `dec32`, `step_exit`, `start_exit`, `fold_succ1`, `fold_succ2`, `fold_length`
-/

import Rv64mcFaithful.ProofF.Drop.DropGlueVecVecForm
import Rv64mcFaithful.ProofF.Shared.Contracts.Field
import Rv64mcFaithful.ProofF.Shared.Lemmas.Exec
import Rv64mcFaithful.ProofF.Shared.Lemmas.Free
import Rv64mc.GenF.Tmpl.Verifier.Field.E.SumChainIntoIterEIntoIterE
import Rv64mc.TacticH.SymTH

namespace Rv64mc.ProofF.Field.ESumChain

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Alloc.Hyps Rv64mc.ProofF.Alloc.Deallocate Rv64mc.ProofF.Shared.Contracts
open Rv64mc.ProofF.Drop.VecVecForm (At)
open Rv64mc.GenF.Verifier.Field.E.SumChainIntoIterEIntoIterE (Link tmpl)

/-- The fixed facts: the template, its links, `deallocate`'s contract, the image's allocator, the stack. -/
structure Fx (env : EnvH) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (needD : Nat) (top : Word)
    (m0 : MachineState) : Prop where
  hp : p[i]? = some (tmpl L)
  hL : L.WF p
  hA : L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo = 0xa0002008#64
  hA1 : L.d_ALLOCATOR_1.hi + L.d_ALLOCATOR_1.lo = 0xa0002008#64
  hD : DeallocSpecTC env p L.deallocate.idx needD
  hae : env.alloc = AllocEnv.image
  room : env.stackLimit.toNat + 64 + needD ≤ top.toNat
  al : top.toNat % 16 = 0
  win : WindowsH env top m0

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {needD : Nat} {top : Word}
  {m0 : MachineState} {live own : List Hole} {Q : State rvIsa → Prop} {ret : Word} {rest : List Frame}

/-- The memory after the prologue: the eight saved registers. -/
def pro (m : MachineState) (top : Word) (regs : Reg → Word) : MachineState :=
  (((((((m.setMem (top + 0xfffffffffffffff8#64) (regs .x1)).setMem (top + 0xfffffffffffffff0#64)
    (regs .x8)).setMem (top + 0xffffffffffffffe8#64) (regs .x9)).setMem (top + 0xffffffffffffffe0#64)
    (regs .x18)).setMem (top + 0xffffffffffffffd8#64) (regs .x19)).setMem (top + 0xffffffffffffffd0#64)
    (regs .x20)).setMem (top + 0xffffffffffffffc8#64) (regs .x21)).setMem (top + 0xffffffffffffffc0#64) (regs .x22)

/-- Every state's facts: `sp`, the saved registers the function never touches, the words at and above `sp` as after
the prologue, the frame, the static data, the code. -/
def St (env : EnvH) (top : Word) (live own : List Hole) (m0 : MachineState) (regs r : Reg → Word)
    (M : MachineState) : Prop :=
  r .x2 = top + 0xffffffffffffffc0#64 ∧ r .x23 = regs .x23 ∧ r .x24 = regs .x24 ∧ r .x25 = regs .x25 ∧
    r .x26 = regs .x26 ∧ r .x27 = regs .x27 ∧
    (∀ a, top + 0xffffffffffffffc0#64 ≤ a → M.getMem a = (pro m0 top regs).getMem a) ∧
    FrameW (Wr env top live own) m0 M ∧ env.Static M ∧ M.code = m0.code

/-- The contract's post, for the result `acc` and the freed blocks `B`. -/
def Post (env : EnvH) (live own : List Hole) (τ : Nat) (acc : Model.Limbs) (B : List Hole) :
    (Reg → Word) → MachineState → (Reg → Word) → MachineState → Prop :=
  fun _ _ r' m' => r' .x10 = acc.1 ∧ r' .x11 = acc.2 ∧
    HeapPost env.alloc live own τ 0 (fun live' => live' = live.diff B ∧ ∀ b ∈ B, b ∉ live') m'

set_option rv_sym.heap true in
/-- **The epilogue** (label 65): the result in `a0`, `a1`, the saved registers back, the return. -/
theorem epi (F : Fx env p i L needD top m0) {regs : Reg → Word} {τ : Nat} {acc : Model.Limbs} {B : List Hole}
    (hlive : live.Nodup) (h1 : regs .x1 = ret) (h2 : regs .x2 = top)
    (hk : ∀ r' m', HoldsTH.post env (Post env live own τ acc B) (HeapW env live own fun _ _ _ => False) ret top
      regs m0 r' m' → rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    {r : Reg → Word} {M : MachineState} (hX : St env top live own m0 regs r M) (h18 : r .x18 = acc.1)
    (h8 : r .x8 = acc.2) (hH : HS env live own m0 M [] (live.diff B)) :
    At p i Q ret top rest 130 r M := by
  have hp := F.hp
  have hW := F.win
  have hroom := F.room
  obtain ⟨hsp, k23, k24, k25, k26, k27, hkeep, hF, hS, hcode⟩ := hX
  unfold pro at hkeep
  have hR := And.intro hsp (And.intro h18 h8)
  unfold At
  rv_introT hR
  rv_symTH hp
  · exact fun a ha => hF a (by unfold HeapW at ha; rw [h2] at ha; exact ha)
  · exact hs_post hlive hH

set_option rv_sym.heap true in
/-- **Half `b`'s buffer freed** (label 53) where its capacity is not zero, then label 65. -/
theorem free2 (F : Fx env p i L needD top m0) {regs : Reg → Word} {acc : Model.Limbs} {bb fin : List Hole}
    {buf cap : Nat} (hbuf : BufH (BitVec.ofNat 64 buf) (16 * cap) bb) (hlt : buf + 16 * cap < 2 ^ 64)
    (hx : ∀ r' M', St env top live own m0 regs r' M' → r' .x18 = acc.1 → r' .x8 = acc.2 →
      HS env live own m0 M' [] fin → At p i Q ret top rest 130 r' M')
    {r : Reg → Word} {M : MachineState} (hX : St env top live own m0 regs r M) (h9 : r .x9 = BitVec.ofNat 64 buf)
    (h19 : r .x19 = BitVec.ofNat 64 cap) (h18 : r .x18 = acc.1) (h8 : r .x8 = acc.2)
    (hH : HS env live own m0 M bb fin) :
    At p i Q ret top rest 106 r M := by
  have hp := F.hp
  have hL := F.hL
  have hA1 := F.hA1
  have hW := F.win
  have hroom := F.room
  obtain ⟨h, lv, hat, hn, hin, hd, hlo, hkp⟩ := id hH
  obtain ⟨hsp, k23, k24, k25, k26, k27, hkeep, hF, hS, hcode⟩ := hX
  have hR := And.intro hsp (And.intro h9 (And.intro h19 (And.intro h18 h8)))
  unfold At
  rv_introT hR
  rv_symTH hp stop [130] with [hL, hA1] using [free_contract F.hae F.hD h lv ⟨buf, alignSize (16 * cap)⟩]
  · -- no buffer
    have h0 : cap = 0 := by
      have := congrArg BitVec.toNat hc
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
      exact this
    subst h0
    rw [BufH.zero hbuf] at hH
    exact hx _ _ ⟨rfl, k23, k24, k25, k26, k27, hkeep, hF, hS, hcode⟩ rfl rfl hH
  all_goals
    have hc0 : cap ≠ 0 := fun h0 => hc (by rw [h0])
    have hbb : bb = [⟨buf, alignSize (16 * cap)⟩] := by
      rcases hbuf with ⟨h0, -⟩ | ⟨-, b, rfl, hba, hbs⟩
      · omega
      · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hba
        cases b; simp only at hba hbs; rw [hba, hbs]
    subst hbb
    have h11 : (BitVec.ofNat 64 buf).toNat = buf := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have h13 : alignSize (BitVec.ofNat 64 cap <<< 4).toNat = alignSize (16 * cap) := by
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]
      ring_nf
  · exact freePre_intro hat (hin _ (List.mem_cons_self ..)).1
      (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x10, hA1]; rfl) h11 rfl h13
  · have hsp' : (top + 18446744073709551552#64).toNat = top.toNat - 64 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    obtain ⟨hHS', hWr', hab, hS', hc'⟩ := free_site F.hae (sp := top + 18446744073709551552#64) (top := top)
      (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x2]) (by rw [hsp']; omega) (by rw [hsp']; omega) hat hn hin hd
      hlo hkp (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x10, hA1]; rfl)
      (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x11]; exact h11)
      (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x13]; exact h13) hret1_14 hret1_16 hret1_15 hret1_17
    rw [hA1]
    exact hx _ _ ⟨rfl, k23, k24, k25, k26, k27, fun a ha => (hab a ha).trans (hkeep a ha),
      FrameW.trans hF hWr' fun _ h => h, hS', hc'.trans hcode⟩ rfl rfl hHS'

/-- Half `b`'s header words, read at the entry into `s1`, `s4`, `s3`, `s5`. -/
def HB (m0 : MachineState) (a : Word) (r : Reg → Word) : Prop :=
  r .x9 = m0.getMem (a + 32#64) ∧ r .x20 = m0.getMem (a + 40#64) ∧ r .x19 = m0.getMem (a + 48#64) ∧
    r .x21 = m0.getMem (a + 56#64)

set_option rv_sym.heap true in
/-- **Half `a`'s buffer freed** (label 35, its capacity not zero), then label 45. -/
theorem free1 (F : Fx env p i L needD top m0) {regs : Reg → Word} {acc : Model.Limbs} {bb fin : List Hole}
    {buf cap : Nat} (hlt : buf + 16 * cap < 2 ^ 64)
    (hx : ∀ r' M', St env top live own m0 regs r' M' → HB m0 (regs .x10) r' → r' .x18 = acc.1 → r' .x8 = acc.2 →
      HS env live own m0 M' bb fin → At p i Q ret top rest 90 r' M')
    {r : Reg → Word} {M : MachineState} (hX : St env top live own m0 regs r M) (hB : HB m0 (regs .x10) r)
    (h11 : r .x11 = BitVec.ofNat 64 buf) (h13 : r .x13 = BitVec.ofNat 64 cap) (h18 : r .x18 = acc.1)
    (h8 : r .x8 = acc.2) (hH : HS env live own m0 M (⟨buf, alignSize (16 * cap)⟩ :: bb) fin) :
    At p i Q ret top rest 70 r M := by
  have hp := F.hp
  have hL := F.hL
  have hA := F.hA
  have hW := F.win
  have hroom := F.room
  obtain ⟨h, lv, hat, hn, hin, hd, hlo, hkp⟩ := id hH
  obtain ⟨hsp, k23, k24, k25, k26, k27, hkeep, hF, hS, hcode⟩ := hX
  obtain ⟨b9, b20, b19, b21⟩ := hB
  have e11 : (BitVec.ofNat 64 buf).toNat = buf := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have e13 : alignSize (BitVec.ofNat 64 cap <<< 4).toNat = alignSize (16 * cap) := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
    ring_nf
  have hR := And.intro hsp (And.intro h11 (And.intro h13 (And.intro h18 h8)))
  unfold At
  rv_introT hR
  rv_symTH hp stop [90] with [hL, hA] using [free_contract F.hae F.hD h lv ⟨buf, alignSize (16 * cap)⟩]
  · exact freePre_intro hat (hin _ (List.mem_cons_self ..)).1
      (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x10, hA]; rfl) e11 rfl e13
  · have hsp' : (top + 18446744073709551552#64).toNat = top.toNat - 64 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    obtain ⟨hHS', hWr', hab, hS', hc'⟩ := free_site F.hae (sp := top + 18446744073709551552#64) (top := top)
      (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x2]) (by rw [hsp']; omega) (by rw [hsp']; omega) hat hn hin hd
      hlo hkp (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x10, hA]; rfl)
      (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x11]; exact e11)
      (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x13]; exact e13) hret1_14 hret1_16 hret1_15 hret1_17
    rw [hA]
    exact hx _ _ ⟨rfl, k23, k24, k25, k26, k27, fun a ha => (hab a ha).trans (hkeep a ha),
      FrameW.trans hF hWr' fun _ h => h, hS', hc'.trans hcode⟩ ⟨b9, b20, b19, b21⟩ rfl rfl hHS'

/-- An `IntoIter`'s facts once its header is read: `IntoIterEAtH` but the header's words. -/
def It (m0 : MachineState) (es : List (Word × Word)) (bs : List Hole) (buf cap : Nat) (ptr : Word) : Prop :=
  BufH (BitVec.ofNat 64 buf) (16 * cap) bs ∧ buf ≤ ptr.toNat ∧ ptr.toNat + 16 * es.length ≤ buf + 16 * cap ∧
    buf + 16 * cap < 2 ^ 64 ∧ (es = [] ∨ ptr.toNat % 8 = 0) ∧
    ∀ k (h : k < es.length), EAtH m0 (ptr + BitVec.ofNat 64 (16 * k)) es[k]

/-- The sum of the first `j` elements of `es` after `acc`. -/
def fold (acc : Model.Limbs) (es : List (Word × Word)) (j : Nat) : Model.Limbs := (es.take j).foldl Model.eAdd acc

theorem fold_succ (acc : Model.Limbs) {es : List (Word × Word)} {j : Nat} (hj : j < es.length) :
    fold acc es (j + 1) = ((fold acc es j).1 ^^^ es[j].1, (fold acc es j).2 ^^^ es[j].2) := by
  unfold fold
  rw [List.take_succ_eq_append_getElem hj, List.foldl_append]
  rfl

theorem fold_succ1 (acc : Model.Limbs) {es : List (Word × Word)} {j : Nat} (hj : j < es.length) :
    (fold acc es (j + 1)).1 = es[j].1 ^^^ (fold acc es j).1 := by
  rw [fold_succ acc hj]; exact BitVec.xor_comm _ _

theorem fold_succ2 (acc : Model.Limbs) {es : List (Word × Word)} {j : Nat} (hj : j < es.length) :
    (fold acc es (j + 1)).2 = es[j].2 ^^^ (fold acc es j).2 := by
  rw [fold_succ acc hj]; exact BitVec.xor_comm _ _

/-- The cursor one element on. -/
theorem fold_length (acc : Model.Limbs) (es : List (Word × Word)) :
    fold acc es es.length = es.foldl Model.eAdd acc := by
  rw [fold, List.take_length]

theorem step_next (q : Word) (j : Nat) :
    q + BitVec.ofNat 64 (16 * j) + 16#64 = q + BitVec.ofNat 64 (16 * (j + 1)) := by
  rw [show 16 * (j + 1) = 16 * j + 16 by omega, BitVec.ofNat_add, BitVec.add_assoc]

/-- The loop's exit test: the cursor one past element `j` is the end exactly after the last element. -/
theorem step_exit {q : Word} {j n : Nat} (hn : q.toNat + 16 * n < 2 ^ 64) (hj : j < n) :
    q + BitVec.ofNat 64 (16 * j) + 16#64 = q + BitVec.ofNat 64 (16 * n) ↔ j + 1 = n := by
  rw [step_next, BitVec.add_right_inj, ← BitVec.toNat_inj, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

/-- The entry's test: the start is the end exactly when nothing is left. -/
theorem start_exit {q : Word} {n : Nat} (hn : q.toNat + 16 * n < 2 ^ 64) :
    q = q + BitVec.ofNat 64 (16 * n) ↔ n = 0 := by
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
    omega
  · rintro rfl
    simp

/-- A nonempty `IntoIter`'s buffer: its one block. -/
theorem It.blk {es : List (Word × Word)} {bs : List Hole} {buf cap : Nat} {ptr : Word}
    (hI : It m0 es bs buf cap ptr) (hn : 0 < es.length) : cap ≠ 0 ∧ bs = [⟨buf, alignSize (16 * cap)⟩] := by
  obtain ⟨hbuf, hlo, hhi, hlt, -⟩ := hI
  have hc : cap ≠ 0 := by omega
  refine ⟨hc, ?_⟩
  rcases hbuf with ⟨h0, -⟩ | ⟨-, b, rfl, hba, hbs⟩
  · omega
  · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hba
    cases b; simp only at hba hbs; rw [hba, hbs]

/-- **Element `k` of an `IntoIter`** whose block is still to free: its address, the bounds of the elements left,
and its limbs as at the entry. -/
theorem It.read (hae : env.alloc = AllocEnv.image) {es : List (Word × Word)} {bs : List Hole} {buf cap : Nat}
    {ptr : Word} (hI : It m0 es bs buf cap ptr) {M : MachineState} {rem fin : List Hole}
    (hH : HS env live own m0 M rem fin) (hsub : ∀ b ∈ bs, b ∈ rem) {k : Nat} (hk : k < es.length) :
    (ptr + BitVec.ofNat 64 (16 * k)).toNat = ptr.toNat + 16 * k ∧ 0x20000000 ≤ ptr.toNat ∧
      ptr.toNat + 16 * es.length ≤ 0x78000000 ∧ M.getMem (ptr + BitVec.ofNat 64 (16 * k)) = es[k].1 ∧
      M.getMem (ptr + BitVec.ofNat 64 (16 * k) + 8#64) = es[k].2 := by
  obtain ⟨hc, hbs⟩ := hI.blk (by omega)
  obtain ⟨-, hlo, hhi, hlt, -, hel⟩ := hI
  have hb := hsub _ (by rw [hbs]; exact List.mem_singleton_self _)
  obtain ⟨h1, h2, -⟩ := hs_block hae hH hb
  have hal := le_alignSize (16 * cap)
  simp only at h1 h2
  have hv : (ptr + BitVec.ofNat 64 (16 * k)).toNat = ptr.toNat + 16 * k := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hv8 : (ptr + BitVec.ofNat 64 (16 * k) + 8#64).toNat = ptr.toNat + 16 * k + 8 := by
    rw [BitVec.toNat_add, hv, BitVec.toNat_ofNat]; omega
  obtain ⟨e0, e8⟩ := hel k hk
  simp only [GenF.Layouts.E.c0, GenF.Layouts.E.c1, BitVec.add_zero] at e0 e8
  refine ⟨hv, by omega, by omega, ?_, ?_⟩
  · rw [hs_read hH hb (by simp only [Hole.Mem, Hole.stop]; omega), e0]
  · rw [hs_read hH hb (by simp only [Hole.Mem, Hole.stop]; omega)]; exact e8

/-- A cursor at an element is 8-aligned. -/
theorem It.al {es : List (Word × Word)} {bs : List Hole} {buf cap : Nat} {ptr : Word}
    (hI : It m0 es bs buf cap ptr) {j : Nat} (hj : j < es.length) : ptr.toNat % 8 = 0 :=
  hI.2.2.2.2.1.resolve_left fun h => by simp [h] at hj

/-- **A `buf` word of zero owns no block**: a block in use is never at address `0`. -/
theorem It.zero (hae : env.alloc = AllocEnv.image) {es : List (Word × Word)} {bs : List Hole} {cap : Nat}
    {ptr : Word} (hI : It m0 es bs 0 cap ptr) {M : MachineState} {rem fin : List Hole}
    (hH : HS env live own m0 M rem fin) (hsub : ∀ b ∈ bs, b ∈ rem) : bs = [] := by
  rcases hI.1 with ⟨-, h⟩ | ⟨-, b, rfl, hba, -⟩
  · exact h
  · have := (hs_block hae hH (hsub b (List.mem_singleton_self b))).1
    simp only [BitVec.toNat_ofNat, Nat.zero_mod] at hba
    omega

/-- Half `b`'s loop head (label 47): element `j` of `es` next. -/
def L2 (env : EnvH) (top : Word) (live own : List Hole) (m0 : MachineState) (regs : Reg → Word)
    (es : List (Word × Word)) (buf cap : Nat) (ptr : Word) (acc : Model.Limbs) (bb fin : List Hole) (j : Nat)
    (r : Reg → Word) (M : MachineState) : Prop :=
  St env top live own m0 regs r M ∧ j < es.length ∧ r .x20 = ptr + BitVec.ofNat 64 (16 * j) ∧
    r .x21 = ptr + BitVec.ofNat 64 (16 * es.length) ∧ r .x9 = BitVec.ofNat 64 buf ∧
    r .x19 = BitVec.ofNat 64 cap ∧ r .x18 = (fold acc es j).1 ∧ r .x8 = (fold acc es j).2 ∧
    HS env live own m0 M bb fin

set_option rv_sym.heap true in
/-- **One pass of half `b`'s loop** (label 47): back to its head or out to label 53. -/
theorem loop2_step (F : Fx env p i L needD top m0) {regs : Reg → Word} {es : List (Word × Word)} {bb fin : List Hole}
    {buf cap : Nat} {ptr : Word} {acc : Model.Limbs} (hI : It m0 es bb buf cap ptr)
    (hx : ∀ r' M', St env top live own m0 regs r' M' → r' .x9 = BitVec.ofNat 64 buf →
      r' .x19 = BitVec.ofNat 64 cap → r' .x18 = (fold acc es es.length).1 → r' .x8 = (fold acc es es.length).2 →
      HS env live own m0 M' bb fin → At p i Q ret top rest 106 r' M')
    {j : Nat} (ih : ∀ r' M', L2 env top live own m0 regs es buf cap ptr acc bb fin (j + 1) r' M' →
      At p i Q ret top rest 94 r' M')
    {r : Reg → Word} {M : MachineState} (hL2 : L2 env top live own m0 regs es buf cap ptr acc bb fin j r M) :
    At p i Q ret top rest 94 r M := by
  have hp := F.hp
  have hW := F.win
  obtain ⟨⟨hsp, k23, k24, k25, k26, k27, hkeep, hF, hS, hcode⟩, hj, h20, h21, h9, h19, h18, h8, hH⟩ := hL2
  obtain ⟨hv, hlo, hhi, e0, e8⟩ := hI.read F.hae hH (fun _ h => h) hj
  have hlt := hI.2.2.2.1
  have hle := hI.2.2.1
  have hal := hI.al hj
  have wx0 : inWindow (ptr + BitVec.ofNat 64 (16 * j)) 8 = true := by rw [inWindow_iff, hv]; omega
  have ax0 : (ptr + BitVec.ofNat 64 (16 * j)).toNat % 8 = 0 := by rw [hv]; omega
  have hv8 : (ptr + BitVec.ofNat 64 (16 * j) + 8#64).toNat = ptr.toNat + 16 * j + 8 := by
    rw [BitVec.toNat_add, hv, BitVec.toNat_ofNat]; omega
  have wx8 : inWindow (ptr + BitVec.ofNat 64 (16 * j) + 8#64) 8 = true := by rw [inWindow_iff, hv8]; omega
  have ax8 : (ptr + BitVec.ofNat 64 (16 * j) + 8#64).toNat % 8 = 0 := by rw [hv8]; omega
  have hR := And.intro hsp (And.intro h20 (And.intro h21 (And.intro h9 (And.intro h19 (And.intro h18 h8)))))
  unfold At
  rv_introT hR
  rv_symTH hp stop [106]
  · -- the back edge
    have hj1 : j + 1 < es.length := by
      have := mt (step_exit (q := ptr) (by omega) hj).2 hc
      omega
    refine ih _ _ ⟨⟨rfl, k23, k24, k25, k26, k27, hkeep, hF, hS, hcode⟩, hj1, step_next _ _, rfl, rfl, rfl, ?_, ?_,
      hH⟩
    · rw [fold_succ1 acc hj, ← e0]; rfl
    · rw [fold_succ2 acc hj, ← e8]; rfl
  · -- out
    have hj1 : j + 1 = es.length := (step_exit (q := ptr) (by omega) hj).1 hc
    refine hx _ _ ⟨rfl, k23, k24, k25, k26, k27, hkeep, hF, hS, hcode⟩ rfl rfl ?_ ?_ hH
    · rw [← hj1, fold_succ1 acc hj, ← e0]; rfl
    · rw [← hj1, fold_succ2 acc hj, ← e8]; rfl

/-- **Half `b`'s loop**: from its head with `k + 1` elements left, out to label 53 with the sum of them all. -/
theorem loop2 (F : Fx env p i L needD top m0) {regs : Reg → Word} {es : List (Word × Word)} {bb fin : List Hole}
    {buf cap : Nat} {ptr : Word} {acc : Model.Limbs} (hI : It m0 es bb buf cap ptr)
    (hx : ∀ r' M', St env top live own m0 regs r' M' → r' .x9 = BitVec.ofNat 64 buf →
      r' .x19 = BitVec.ofNat 64 cap → r' .x18 = (fold acc es es.length).1 → r' .x8 = (fold acc es es.length).2 →
      HS env live own m0 M' bb fin → At p i Q ret top rest 106 r' M') :
    ∀ k j r M, j + k + 1 = es.length → L2 env top live own m0 regs es buf cap ptr acc bb fin j r M →
      At p i Q ret top rest 94 r M
  | 0, _, _, _, _, hL2 => loop2_step F hI hx (fun _ _ h => absurd h.2.1 (by omega)) hL2
  | k + 1, j, _, _, hk, hL2 => loop2_step F hI hx (fun r' M' h => loop2 F hI hx k (j + 1) r' M' (by omega) h) hL2

theorem It.buf_lt {es : List (Word × Word)} {bs : List Hole} {buf cap : Nat} {ptr : Word}
    (hI : It m0 es bs buf cap ptr) : buf < 2 ^ 64 := by
  have := hI.2.2.2.1; omega

theorem It.end_lt {es : List (Word × Word)} {bs : List Hole} {buf cap : Nat} {ptr : Word}
    (hI : It m0 es bs buf cap ptr) : ptr.toNat + 16 * es.length < 2 ^ 64 := by
  have := hI.2.2.1; have := hI.2.2.2.1; omega

/-- **An `IntoIter` at `a`, decoded**: its header's words and `It`. -/
theorem dec {M : MachineState} {a : Word} {es : List (Word × Word)} {bs : List Hole}
    (h : IntoIterEAtH M a es bs) : ∃ buf cap ptr, M.getMem a = BitVec.ofNat 64 buf ∧ (es = [] ∨ buf ≠ 0) ∧
      M.getMem (a + 8#64) = ptr ∧ M.getMem (a + 16#64) = BitVec.ofNat 64 cap ∧
      M.getMem (a + 24#64) = ptr + BitVec.ofNat 64 (16 * es.length) ∧ It M es bs buf cap ptr := by
  obtain ⟨buf, cap, ptr, e0, e8, e16, e24, hbuf, hlo, hhi, hlt, hne, hel⟩ := h
  exact ⟨buf, cap, ptr, e0, hne.imp_right (·.1), e8, e16, e24, hbuf, hlo, hhi, hlt, hne.imp_right (·.2), hel⟩

/-- **Half `b` at `a + 32`, decoded**, its header's words at `a + 32` to `a + 56` as the entry loads them. -/
theorem dec32 {M : MachineState} {a : Word} {es : List (Word × Word)} {bs : List Hole}
    (h : IntoIterEAtH M (a + 32#64) es bs) : ∃ buf cap ptr, M.getMem (a + 32#64) = BitVec.ofNat 64 buf ∧
      (es = [] ∨ buf ≠ 0) ∧ M.getMem (a + 40#64) = ptr ∧ M.getMem (a + 48#64) = BitVec.ofNat 64 cap ∧
      M.getMem (a + 56#64) = ptr + BitVec.ofNat 64 (16 * es.length) ∧ It M es bs buf cap ptr := by
  obtain ⟨buf, cap, ptr, e0, hb0, e8, e16, e24, hI⟩ := dec h
  rw [BitVec.add_assoc] at e8 e16 e24
  exact ⟨buf, cap, ptr, e0, hb0, e8, e16, e24, hI⟩

set_option rv_sym.heap true in
/-- **Half `b`** (label 45): `None` straight to label 65, else its loop (label 47) or, empty, label 53. -/
theorem mid (F : Fx env p i L needD top m0) {regs : Reg → Word} {ys : Option (List (Word × Word))}
    {bb fin : List Hole} {acc : Model.Limbs} (hY : OptIntoIterEAtH m0 (regs .x10 + 32#64) ys bb)
    (hx : ∀ r' M', St env top live own m0 regs r' M' → r' .x18 = ((ys.getD []).foldl Model.eAdd acc).1 →
      r' .x8 = ((ys.getD []).foldl Model.eAdd acc).2 → HS env live own m0 M' [] fin →
      At p i Q ret top rest 130 r' M')
    {r : Reg → Word} {M : MachineState} (hX : St env top live own m0 regs r M) (hB : HB m0 (regs .x10) r)
    (h18 : r .x18 = acc.1) (h8 : r .x8 = acc.2) (hH : HS env live own m0 M bb fin) :
    At p i Q ret top rest 90 r M := by
  have hp := F.hp
  obtain ⟨hsp, k23, k24, k25, k26, k27, hkeep, hF, hS, hcode⟩ := hX
  obtain ⟨b9, b20, b19, b21⟩ := hB
  have hR := And.intro hsp (And.intro b9 (And.intro b20 (And.intro b19 (And.intro b21 (And.intro h18 h8)))))
  unfold At
  rv_introT hR
  rv_symTH hp stop [94, 106, 130]
  · cases ys with
    | none => exact hx _ _ ⟨rfl, k23, k24, k25, k26, k27, hkeep, hF, hS, hcode⟩ rfl rfl (hY.2 ▸ hH)
    | some es =>
      obtain ⟨buf, cap, ptr, e32, hb0, -, -, -, hI⟩ := dec32 hY
      have h0 : buf = 0 := by
        have := congrArg BitVec.toNat (e32.symm.trans hc)
        rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hI.buf_lt] at this
      subst h0
      obtain rfl : es = [] := hb0.resolve_right (· rfl)
      obtain rfl := hI.zero F.hae hH fun _ h => h
      exact hx _ _ ⟨rfl, k23, k24, k25, k26, k27, hkeep, hF, hS, hcode⟩ rfl rfl hH
  · cases ys with
    | none => exact absurd hY.1 hc_1
    | some es =>
      obtain ⟨buf, cap, ptr, e32, -, e40, e48, e56, hI⟩ := dec32 hY
      have hn : es.length = 0 := (start_exit (q := ptr) hI.end_lt).1 (by rw [← e56, ← hc, e40])
      obtain rfl := List.eq_nil_of_length_eq_zero hn
      exact free2 F hI.1 hI.2.2.2.1 hx ⟨rfl, k23, k24, k25, k26, k27, hkeep, hF, hS, hcode⟩ e32 e48 rfl rfl hH
  · cases ys with
    | none => exact absurd hY.1 hc_1
    | some es =>
      obtain ⟨buf, cap, ptr, e32, -, e40, e48, e56, hI⟩ := dec32 hY
      have hn : es.length ≠ 0 := fun hn => hc (by rw [e40, e56, hn]; simp)
      refine loop2 F hI (fun r' M' hX' h9' h19' h18' h8' hH' => free2 F hI.1 hI.2.2.2.1
          (fun r'' M'' hX'' h18'' h8'' hH'' =>
            hx r'' M'' hX'' (by rw [h18'', fold_length]; rfl) (by rw [h8'', fold_length]; rfl) hH'')
          hX' h9' h19' h18' h8' hH') (es.length - 1) 0 _ _ (by omega)
        ⟨⟨rfl, k23, k24, k25, k26, k27, hkeep, hF, hS, hcode⟩, by omega, ?_, e56, e32, e48, rfl, rfl, hH⟩
      show m0.getMem _ = _
      rw [e40]; simp

end Rv64mc.ProofF.Field.ESumChain
