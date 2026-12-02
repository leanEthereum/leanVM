/-
  Rv64mcFaithful.ProofF.Keccak.ZipNew

  **`Zip<Chunks<E>, Iter<E>>::new` of the faithful image** (`Rv64mc.GenF.Core.Iter.Adapters.Zip.ZipChunksEIterE.
  AsZipImplChunksEIterE.New`, 28 instructions, no stack): `ZipImpl::new(a, b)` for two `TrustedRandomAccess`
  iterators. The result's slot (`sret`) in `a0`, the `Chunks` (slice pointer, slice length, chunk size) at `a1`, the
  `Iter` (pointer, end) in `a2`, `a3`. It writes the `Zip`: the `Chunks`' three words, the `Iter`'s two, `index = 0`
  and `len`, the smaller of the two sizes (`zipLen`: `Chunks::size` is the length divided by the chunk size, rounded
  up; `Iter::size` the byte distance over 16). A chunk size of zero would divide by zero (`panic_const_div_by_zero`)
  where the slice is not empty; `chunks(64)` never makes one, so `ZipNewPre` excludes it and the contract never stops.

  ## Main definitions

  * `zipLen`, `ZipNewPre`, `ZipNewPost`, `ZipNewOut`, `ZipNewC`

  ## Main results

  * `total`, `total_image`
-/

import Rv64mc.CoreH.HoldsT
import Rv64mc.TacticH.SymTH
import Rv64mc.GenF.Link.Core
import Rv64mcFaithful.ProofF.BytecodeNew.Cut

namespace Rv64mc.ProofF.Keccak.ZipNew

open RiscvZkvm.Rv64 Lprog Lprog.RiscV MachineChecked.RiscV.Lift
open Rv64mc.ProofF.BytecodeNew (ReadOk DstOk)
open Rv64mc.GenF.Core.Iter.Adapters.Zip.ZipChunksEIterE.AsZipImplChunksEIterE.New (Link tmpl)

/-- The `Zip`'s `len`: `min(len.div_ceil(chunk), (end - ptr) / 16)`. -/
def zipLen (len chunk : Nat) (ptr fin : Word) : Nat :=
  min (len / chunk + if len % chunk = 0 then 0 else 1) ((fin - ptr).toNat / 16)

/-- The slot (56 bytes) writable, the `Chunks` (24 bytes) readable, both 8-aligned, its chunk size not zero. -/
def ZipNewPre (env : EnvH) (regs : Reg → Word) (m : MachineState) : Prop :=
  (regs .x10).toNat % 8 = 0 ∧ DstOk env (regs .x2) (regs .x10) 56 ∧ (regs .x11).toNat % 8 = 0 ∧
    ReadOk env (regs .x2) (regs .x11) 24 ∧ m.getMem (regs .x11 + 16#64) ≠ 0#64

/-- **The `Zip`** at the slot: the `Chunks`' words as at the entry, the `Iter`'s, `index = 0`, `len`. -/
def ZipNewPost (regs : Reg → Word) (m : MachineState) (_r' : Reg → Word) (m' : MachineState) : Prop :=
  m'.getMem (regs .x10) = m.getMem (regs .x11) ∧ m'.getMem (regs .x10 + 8#64) = m.getMem (regs .x11 + 8#64) ∧
    m'.getMem (regs .x10 + 16#64) = m.getMem (regs .x11 + 16#64) ∧ m'.getMem (regs .x10 + 24#64) = regs .x12 ∧
    m'.getMem (regs .x10 + 32#64) = regs .x13 ∧ m'.getMem (regs .x10 + 40#64) = 0#64 ∧
    m'.getMem (regs .x10 + 48#64) = BitVec.ofNat 64 (zipLen (m.getMem (regs .x11 + 8#64)).toNat
      (m.getMem (regs .x11 + 16#64)).toNat (regs .x12) (regs .x13))

/-- What it writes besides its stack: the slot's doublewords. -/
def ZipNewOut (regs : Reg → Word) (_m : MachineState) (a : Word) : Prop :=
  (regs .x10).toNat / 8 * 8 ≤ a.toNat ∧ a.toNat < (regs .x10).toNat + 56

/-- **`Zip<Chunks<E>, Iter<E>>::new`**: the `Zip` at the slot (`ZipNewPost`); it writes its stack and the slot, and
never stops. -/
def ZipNewC (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsTH env p i need (ZipNewPre env) ZipNewPost (fun regs m a => StackW env (regs .x2) (ZipNewOut regs m) a)

/-- **`Chunks::size` as the image computes it**: the quotient plus one where the remainder is not zero. -/
theorem chunks_size (len cs : Word) (hc : cs ≠ 0#64) :
    (BinOp.divu.eval len cs + BinOp.ult.eval 0#64 (len - BinOp.divu.eval len cs * cs)).toNat =
      len.toNat / cs.toNat + if len.toNat % cs.toNat = 0 then 0 else 1 := by
  have hC : 0 < cs.toNat := Nat.pos_of_ne_zero fun h => hc (BitVec.eq_of_toNat_eq (by simpa using h))
  have hL := len.isLt
  have hdm := Nat.div_add_mod len.toNat cs.toNat
  have hml := Nat.mod_lt len.toNat hC
  have hq : (len / cs).toNat = len.toNat / cs.toNat := BitVec.toNat_udiv
  have hle : len.toNat / cs.toNat * cs.toNat ≤ len.toNat := Nat.div_mul_le_self _ _
  have hqc : (len / cs * cs).toNat = len.toNat / cs.toNat * cs.toNat := by
    rw [BitVec.toNat_mul, hq, Nat.mod_eq_of_lt (by omega)]
  have hr : (len - len / cs * cs).toNat = len.toNat % cs.toNat := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hqc]; exact hle), hqc]
    rw [Nat.mul_comm] at hdm; omega
  simp only [BinOp.eval, beq_iff_eq, hc, ite_false]
  by_cases h0 : len.toNat % cs.toNat = 0
  · have : ¬ BitVec.ult 0#64 (len - len / cs * cs) = true := by
      simp [BitVec.ult, hr, h0]
    have h0' : (0 : BitVec 64).toNat = 0 := rfl
    simp only [this, h0, Bool.false_eq_true, ↓reduceIte]
    rw [BitVec.toNat_add, hq, h0']
    omega
  · have : BitVec.ult 0#64 (len - len / cs * cs) = true := by
      simp [BitVec.ult, hr]; omega
    have h2 : 2 ≤ cs.toNat := by
      rcases Nat.lt_or_ge cs.toNat 2 with h | h
      · exact absurd (by have : cs.toNat = 1 := by omega
                         rw [this, Nat.mod_one]) h0
      · exact h
    have hq2 : len.toNat / cs.toNat ≤ len.toNat / 2 := Nat.div_le_div_left h2 (by omega)
    have h1 : (1 : BitVec 64).toNat = 1 := rfl
    simp only [this, h0, ↓reduceIte]
    rw [BitVec.toNat_add, hq, h1]
    omega

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link}

/-- A store at an offset from a base, read at another. -/
theorem getMem_off_off {M : MachineState} {t c d v : Word} (h : c ≠ d) :
    (M.setMem (t + d) v).getMem (t + c) = M.getMem (t + c) :=
  MachineState.getMem_setMem_ne fun he => h ((BitVec.add_right_inj t).1 he)

/-- A store at an offset from a base, read at the base. -/
theorem getMem_off_base {M : MachineState} {t d v : Word} (h : 0#64 ≠ d) :
    (M.setMem (t + d) v).getMem t = M.getMem t := by
  simpa using getMem_off_off (t := t) (v := v) (M := M) h

/-- **`zipLen` at the image's values**: the stored `len` is the smaller of the chunk count `A` (`chunks_size`) and
the `Iter`'s size, whichever branch the comparison took. -/
theorem zipLen_eq {Ln Cs P F A S : Word} (hc : Cs ≠ 0#64)
    (hA : A = BinOp.divu.eval Ln Cs + BinOp.ult.eval 0#64 (Ln - BinOp.divu.eval Ln Cs * Cs))
    (hS : (Ln = 0#64 ∧ ((Ln < (F - P) >>> 4 ∧ S = Ln) ∨ ((F - P) >>> 4 ≤ Ln ∧ S = (F - P) >>> 4))) ∨
      (Ln ≠ 0#64 ∧ ((A < (F - P) >>> 4 ∧ S = A) ∨ ((F - P) >>> 4 ≤ A ∧ S = (F - P) >>> 4)))) :
    S = BitVec.ofNat 64 (zipLen Ln.toNat Cs.toNat P F) := by
  have hC : 0 < Cs.toNat := Nat.pos_of_ne_zero fun h => hc (BitVec.eq_of_toNat_eq (by simpa using h))
  have hAn := chunks_size Ln Cs hc
  rw [← hA] at hAn
  have hI : ((F - P) >>> 4).toNat = (F - P).toNat / 16 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, zipLen]
  have hDl := (F - P).isLt
  have hAl := A.isLt
  rcases hS with ⟨h0, ⟨hl, rfl⟩ | ⟨hl, rfl⟩⟩ | ⟨h0, ⟨hl, rfl⟩ | ⟨hl, rfl⟩⟩
  · subst h0; simp only [BitVec.lt_def, hI] at hl; simp
  · subst h0; simp only [BitVec.le_def, hI] at hl ⊢; simp at hl ⊢; omega
  · simp only [BitVec.lt_def, hI, hAn] at hl ⊢; omega
  · simp only [BitVec.le_def, hI, hAn] at hl ⊢; omega

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link}

/-- **`Zip<Chunks<E>, Iter<E>>::new` meets `ZipNewC`**, with no stack: the division by zero is unreachable
under `ZipNewPre`. -/
theorem total (hp : p[i]? = some (tmpl L)) (need : Nat) : ZipNewC env p i need := by
  rv_autoTH hp
  all_goals try exact absurd ‹MachineState.getMem _ (regs .x11 + 16#64) = 0#64› hpre_9
  all_goals have h11 := (regs .x11).isLt; have h10 := (regs .x10).isLt
  all_goals first
    | (rcases hpre_8 with h | ⟨h, -⟩
       · omega
       rw [inWindow_iff] at h ⊢
       simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at h ⊢
       omega)
    | (intro a ha
       have hO : ¬ ZipNewOut regs m a := fun h => ha (Or.inr h)
       unfold ZipNewOut at hO
       have hwf := hpre_11.winFacts
       unfold WinFacts at hwf
       have hb : (regs .x10).toNat + 56 ≤ 0xc0000000 := by rcases hpre_6 with h | h | h <;> omega
       have hne : ∀ c : Word, c.toNat < 56 → a ≠ regs .x10 + c := fun c hc e => hO (by
         rw [e, BitVec.toNat_add]; constructor <;> omega)
       rw [MachineState.getMem_setMem_ne (hne 48#64 (by decide)),
         MachineState.getMem_setMem_ne (hne 40#64 (by decide)), MachineState.getMem_setMem_ne (hne 32#64 (by decide)),
         MachineState.getMem_setMem_ne (hne 24#64 (by decide)), MachineState.getMem_setMem_ne (hne 16#64 (by decide)),
         MachineState.getMem_setMem_ne (hne 8#64 (by decide)),
         MachineState.getMem_setMem_ne (by simpa using hne 0#64 (by decide))])
    | (simp (disch := decide) only [getMem_off_off, getMem_off_base, MachineState.getMem_setMem_eq]; done)
    | (rw [MachineState.getMem_setMem_eq]
       exact zipLen_eq hpre_9 rfl (by first
         | exact .inl ⟨hc_1, .inl ⟨hc, rfl⟩⟩ | exact .inl ⟨hc_1, .inr ⟨hc, rfl⟩⟩
         | exact .inr ⟨hc_1, .inl ⟨hc, rfl⟩⟩ | exact .inr ⟨hc_1, .inr ⟨hc, rfl⟩⟩))

/-- **`Zip<Chunks<E>, Iter<E>>::new` of the faithful image meets `ZipNewC`**, at every stack. -/
theorem total_image (env : EnvH) (need : Nat) :
    ZipNewC env (liftProg GenF.fns) GenF.Idx.Core.Iter.Adapters.Zip.ZipChunksEIterE.AsZipImplChunksEIterE.New need :=
  total GenF.Core.Iter.Adapters.Zip.ZipChunksEIterE.AsZipImplChunksEIterE.New.tmpl_eq need

end Rv64mc.ProofF.Keccak.ZipNew

/-- info: 'Rv64mc.ProofF.Keccak.ZipNew.total_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Keccak.ZipNew.total_image
