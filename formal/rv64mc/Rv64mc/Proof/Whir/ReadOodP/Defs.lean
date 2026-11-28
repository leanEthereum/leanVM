/-
  Rv64mc.Proof.Whir.ReadOodP.Defs

  What the parts of `read_ood`'s partial proof (`Proof.Whir.ReadOodP`) share: the Model's run of `readOodRust` by
  its cases (`run_none_gc`, `run_some`), the transcript states the callees' contracts are taken at (`st1`, `st2`),
  what each callee keeps of the caller's frame (`keep_gc`, `keep_ns`, `heap_ns`), the memory every part keeps from
  the entry (`BaseQ`: the frame writing at most the slot, the sponge and the stream offset, the static data, the
  saved registers' slots), and the error's path after `grind_check` (`err_ok`, instruction 28).

  ## Main definitions

  * `st1`, `st2`, `BaseR`, `BaseQ`, `EInv`

  ## Main results

  * `run_none_gc`, `run_some`, `gc_ok`, `gc_err`, `keep_gc`, `keep_ns`, `heap_ns`, `err_ok`
-/

import Rv64mc.Spec.Whir.Transcript
import Rv64mc.Spec.Transcript.GrindCheck
import Rv64mc.Spec.Transcript.Samples
import Rv64mc.Model.Extra.Samples
import Rv64mc.Proof.Transcript.Common
import Rv64mc.Gen.Tmpl.Verifier.ReadOod
import Rv64mc.Tactic.Sym

namespace Rv64mc.Proof.Whir.ReadOodP

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Transcript Rv64mc.Spec.Whir.Transcript
open Rv64mc.Proof.Transcript
open Rv64mc.Gen.Verifier.ReadOod (Link tmpl)

variable {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link}

/-! ## The Model's run -/

/-- The transcript after `grind_check`, the Model's where it succeeds. -/
def st1 (t : Model.TState) : Model.TState := (((Model.TM.grindCheck 15).run t).map Prod.snd).getD t

/-- The transcript after `samples`, the Model's where `grind_check` succeeds. -/
def st2 (k : Nat) (t : Model.TState) : Model.TState :=
  (((Model.TM.samples k).run (st1 t)).map Prod.snd).getD (st1 t)

theorem run_none_gc {t : Model.TState} {k : Nat} (h : (Model.TM.grindCheck 15).run t = none) :
    (Model.readOodRust k 15).run t = none := by
  simp only [Model.readOodRust, StateT.run] at h ⊢
  simp [bind, StateT.bind, h]

theorem run_some {t t1 t2 : Model.TState} {k : Nat} {xs : List E}
    (h1 : (Model.TM.grindCheck 15).run t = some ((), t1)) (h2 : (Model.TM.samples k).run t1 = some (xs, t2)) :
    (Model.readOodRust k 15).run t = (Model.TM.nextScalar.run t2).map fun r => ((xs, r.1), r.2) := by
  simp only [Model.readOodRust, StateT.run] at h1 h2 ⊢
  simp [bind, StateT.bind, h1, h2]
  cases Model.TM.nextScalar t2 <;> rfl

theorem st1_eq {t t1 : Model.TState} (h : (Model.TM.grindCheck 15).run t = some ((), t1)) : st1 t = t1 := by
  simp [st1, h]

theorem st2_eq {t t2 : Model.TState} {k : Nat} {xs : List E} (h : (Model.TM.samples k).run (st1 t) = some (xs, t2)) :
    st2 k t = t2 := by
  simp [st2, h]

/-- `grind_check`'s postcondition where it returned `Ok`: the Model succeeds, with the transcript. -/
theorem gc_ok {t : Model.TState} {x : Word} {M : MachineState} {a : Word}
    (h : match (Model.TM.grindCheck (15#64).toNat).run t with
      | some ((), t') => x = BitVec.ofNat 64 Layouts.ResultUnit.Ok.tag ∧ TranscriptAt env M a t'
      | none => x ≠ BitVec.ofNat 64 Layouts.ResultUnit.Ok.tag) (hc : x = 18446744073709551615#64) :
    ∃ t1, (Model.TM.grindCheck 15).run t = some ((), t1) ∧ TranscriptAt env M a t1 := by
  rw [show (15#64).toNat = 15 from rfl] at h
  rcases hg : (Model.TM.grindCheck 15).run t with _ | ⟨⟨⟩, t1⟩ <;> rw [hg] at h
  · exact absurd hc h
  · exact ⟨t1, rfl, h.2⟩

/-- `grind_check`'s postcondition where it returned an error: the Model fails. -/
theorem gc_err {t : Model.TState} {x : Word} {M : MachineState} {a : Word}
    (h : match (Model.TM.grindCheck (15#64).toNat).run t with
      | some ((), t') => x = BitVec.ofNat 64 Layouts.ResultUnit.Ok.tag ∧ TranscriptAt env M a t'
      | none => x ≠ BitVec.ofNat 64 Layouts.ResultUnit.Ok.tag) (hc : ¬ x = 18446744073709551615#64) :
    (Model.TM.grindCheck 15).run t = none := by
  rw [show (15#64).toNat = 15 from rfl] at h
  rcases hg : (Model.TM.grindCheck 15).run t with _ | ⟨⟨⟩, t1⟩ <;> rw [hg] at h
  exact absurd h.1 hc

/-- A word of the frame `top - k`, as the code writes it, as a number. -/
theorem tsub {t c : Word} (k : Nat) (hc : c = BitVec.ofNat 64 (2 ^ 64 - k)) (hk : k ≤ t.toNat) (hk0 : 0 < k) :
    (t + c).toNat + k = t.toNat := by
  rw [hc, toNat_sub_lit hk hk0]; omega

/-! ## What the callees keep -/

/-- A word at or above `grind_check`'s stack top, outside the transcript's sponge and stream offset, is kept. -/
theorem keep_gc {sp a T : Word} {r : Reg → Word} {M M' : MachineState} (hf : env.Frame sp (GrindCheck.Out r M) M M')
    (hlim : env.stackLimit.toNat ≤ sp.toNat) (ha : sp.toNat ≤ a.toNat) (hT : r .x10 = T)
    (haT : a.toNat < T.toNat ∨ T.toNat + 328 ≤ a.toNat ∧ a.toNat ≠ T.toNat + 336) (hTl : T.toNat + 360 < 2 ^ 64) :
    M'.getMem a = M.getMem a := by
  refine hf.getMem_above hlim ha fun h => ?_
  simp only [GrindCheck.Out, InRange, hT, Layouts.Sponge.byteSize] at h
  rcases h with h | h
  · omega
  · have := congrArg BitVec.toNat h
    rw [toNat_add_ofNat (by simp only [Layouts.Transcript.stream_offset]; omega)] at this
    simp only [Layouts.Transcript.stream_offset] at this; omega

/-- A word at or above a transcript method's stack top, outside its slot and the transcript's sponge and stream
    offset, is kept. -/
theorem keep_ns {sp a T : Word} {r : Reg → Word} {M M' : MachineState} {n : Nat}
    (hf : env.Frame sp (NextScalar.Out n r M) M M') (hlim : env.stackLimit.toNat ≤ sp.toNat) (ha : sp.toNat ≤ a.toNat)
    (hs : a.toNat < (r .x10).toNat ∨ (r .x10).toNat + n ≤ a.toNat) (hT : r .x11 = T)
    (haT : a.toNat < T.toNat ∨ T.toNat + 328 ≤ a.toNat ∧ a.toNat ≠ T.toNat + 336) (hTl : T.toNat + 360 < 2 ^ 64) :
    M'.getMem a = M.getMem a := by
  refine hf.getMem_above hlim ha fun h => ?_
  simp only [NextScalar.Out, InRange, hT, Layouts.Sponge.byteSize] at h
  rcases h with h | h | h
  · omega
  · omega
  · have := congrArg BitVec.toNat h
    rw [toNat_add_ofNat (by simp only [Layouts.Transcript.stream_offset]; omega)] at this
    simp only [Layouts.Transcript.stream_offset] at this; omega

/-- A transcript method whose slot and transcript are in the stack keeps the heap below `NEXT`. -/
theorem heap_ns {sp : Word} {r : Reg → Word} {M M' : MachineState} {n : Nat}
    (hf : env.Frame sp (NextScalar.Out n r M) M M') (hnx : (env.next M).toNat ≤ env.heapEnd.toNat)
    (hs : env.stackLimit.toNat ≤ (r .x10).toNat) (hT : env.stackLimit.toNat ≤ (r .x11).toNat)
    (hTl : (r .x11).toNat + 360 < 2 ^ 64) : HeapKept env M M' := by
  have := env.layout
  refine HeapKept.of_frame hf hnx fun b h => ?_
  simp only [NextScalar.Out, InRange, Layouts.Sponge.byteSize] at h
  rcases h with h | h | h
  · omega
  · omega
  · have := congrArg BitVec.toNat h
    rw [toNat_add_ofNat (by simp only [Layouts.Transcript.stream_offset]; omega)] at this; omega

/-! ## The point -/

/-- **A fresh vector's header copied** to `a'`, its elements kept below `NEXT`: a fresh vector at `a'`. -/
theorem freshVecE_move {m M M' : MachineState} {a a' : Word} {xs : List E}
    (h : Spec.Multilinear.FreshVecE env m M a xs) (hh : HeapKept env M M') (h0 : M'.getMem a' = M.getMem a)
    (h8 : M'.getMem (a' + 8#64) = M.getMem (a + 8#64)) (h16 : M'.getMem (a' + 16#64) = M.getMem (a + 16#64)) :
    Spec.Multilinear.FreshVecE env m M' a' xs := by
  obtain ⟨ptr, cap, hv, hc⟩ := h
  have e0 : ∀ b : Word, b + BitVec.ofNat 64 Layouts.Vec.cap = b := fun b => BitVec.add_zero b
  refine ⟨ptr, cap, ⟨?_, ?_, ?_, hv.len_le, hv.cap_lt, hv.elems.keep fun b hb => hh.2 b ?_⟩, ?_⟩
  · simp only [vecPtr, Layouts.Vec.ptr]; rw [h8]; exact hv.ptr_eq
  · simp only [vecCap, e0]; rw [h0]; have := hv.cap_eq; simp only [vecCap, e0] at this; exact this
  · simp only [vecLen, Layouts.Vec.len]; rw [h16]; exact hv.len_eq
  · have hl := hv.len_le
    unfold InRange at hb
    simp only [List.length_map, Layouts.E.byteSize] at hb hl
    rcases hc with hc | hc
    · omega
    · unfold Env.Fresh at hc; simp only [Layouts.E.byteSize] at hc; omega
  · rcases hc with hc | hc
    · exact Or.inl hc
    · exact Or.inr ⟨hc.1, Nat.le_trans hc.2 hh.1⟩

/-- A vector fresh since `m1` is fresh since an earlier `m`. -/
theorem freshVecE_mono {m m1 M : MachineState} {a : Word} {xs : List E} (hn : (env.next m).toNat ≤ (env.next m1).toNat)
    (h : Spec.Multilinear.FreshVecE env m1 M a xs) : Spec.Multilinear.FreshVecE env m M a xs := by
  obtain ⟨ptr, cap, hv, hc⟩ := h
  exact ⟨ptr, cap, hv, hc.imp_right fun hf => ⟨Nat.le_trans hn hf.1, hf.2⟩⟩

/-- A fresh vector's capacity word is not `Err`'s niche. -/
theorem freshVecE_cap {m M : MachineState} {a : Word} {xs : List E} (h : Spec.Multilinear.FreshVecE env m M a xs) :
    M.getMem a ≠ 18446744073709551615#64 := by
  obtain ⟨ptr, cap, hv, -⟩ := h
  have := hv.cap_eq
  simp only [vecCap, Layouts.Vec.cap, BitVec.add_zero] at this
  rw [this]
  intro he
  have := congrArg BitVec.toNat he
  simp only [BitVec.toNat_ofNat] at this
  have := hv.cap_lt
  omega

/-! ## What every part keeps -/

/-- What every part keeps of the registers: the stack pointer, the slot and the transcript, the registers no part
    writes. -/
def BaseR (top : Word) (regs : Reg → Word) (R : Reg → Word) : Prop :=
  R .x2 = top + 18446744073709551536#64 ∧ R .x8 = regs .x10 ∧ R .x9 = regs .x11 ∧
    R .x19 = regs .x19 ∧ R .x20 = regs .x20 ∧ R .x21 = regs .x21 ∧ R .x22 = regs .x22 ∧ R .x23 = regs .x23 ∧
    R .x24 = regs .x24 ∧ R .x25 = regs .x25 ∧ R .x26 = regs .x26 ∧ R .x27 = regs .x27

/-- What every part keeps of the memory: the frame (writing at most `TOut`), the static data, the saved registers'
    slots. -/
def BaseQ (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (M : MachineState) : Prop :=
  env.Frame top (TOut Layouts.ResultVecEE.byteSize regs m) m M ∧ env.Static M ∧
    M.getMem (top + 18446744073709551608#64) = ret ∧ M.getMem (top + 18446744073709551600#64) = regs .x8 ∧
    M.getMem (top + 18446744073709551592#64) = regs .x9 ∧ M.getMem (top + 18446744073709551584#64) = regs .x18

/-- The error's path after `grind_check` (instruction 28): `BaseR`, `BaseQ`, `Err`'s niche in `x12`. -/
def EInv (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word)
    (M : MachineState) : Prop :=
  BaseR top regs R ∧ BaseQ env ret top regs m M ∧ R .x12 = 18446744073709551615#64

set_option rv_sym.heap true in
/-- **`grind_check`'s error**: `Err`'s niche and the error into the slot, the return; the Model fails. -/
theorem err_ok (hp : p[i]? = some (tmpl L)) {need : Nat} {G : State rvIsa → Prop} {n : Nat}
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {t : Model.TState}
    (hk : ∀ r' m', Holds.post env (OodPost env t) (TOut Layouts.ResultVecEE.byteSize) ret top regs m r' m' →
      rvIsa.SafeN p sp1Ctx G n Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 80 ≤ need)
    (hS : top.toNat ≤ (regs .x10).toNat) (hSn : (regs .x10).toNat + 40 < 2 ^ 64)
    (hM : (Model.readOodRust (regs .x12).toNat 15).run t = none) :
    ∀ R M, EInv env ret top regs m R M → rvIsa.SafeN p sp1Ctx G n Q ⟨⟨i, 28, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hinv
  have hF := hinv.2.1.1
  rv_intro hinv
  rv_sym hp with [(by omega : env.stackLimit.toNat + 80 ≤ top.toNat)]
  all_goals
    have hlay := env.layout
    have e8 : (regs .x10 + 8#64).toNat = (regs .x10).toNat + 8 := toNat_add_ofNat (by omega)
    have e16 : (regs .x10 + 16#64).toNat = (regs .x10).toNat + 16 := toNat_add_ofNat (by omega)
  · exact Tactic.frame_out (Tactic.frame_out (Tactic.frame_out hF
      (Or.inl ⟨Nat.le_refl _, by simp only [Layouts.ResultVecEE.byteSize]; omega⟩) (Tactic.ne_of_toNat (by omega)))
      (Or.inl (by simp only [InRange, Layouts.ResultVecEE.byteSize]; rw [e8]; omega)) (Tactic.ne_of_toNat (by omega)))
      (Or.inl (by simp only [InRange, Layouts.ResultVecEE.byteSize]; rw [e16]; omega)) (Tactic.ne_of_toNat (by omega))
  · rw [hM]
    simp only [OodResultAt, Layouts.ResultVecEE.tagOffset, Layouts.ResultVecEE.Err.tag, BitVec.add_zero]
    rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)), MachineState.getMem_setMem_eq]

end Rv64mc.Proof.Whir.ReadOodP
