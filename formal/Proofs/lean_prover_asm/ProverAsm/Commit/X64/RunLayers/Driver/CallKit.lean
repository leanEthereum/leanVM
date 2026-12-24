module

public import ProverAsm.Commit.X64.RunLayers.Driver.Call

/-!
# `run_layers`' driver: what a closure's precondition takes from the driver

At a closure's call RSP is the frame's base `fb` (region `0`, `224` bytes below the entry RSP). The captures and
the words they point to lie in the frame or the stack arguments, above the return address the call pushes
(`top_facts`); the table, the tables, `memcpy`'s slot, the buffer and the source are as at the entry off the stack
and the buffer (`agree_call`, `offStack_224`); a block of the buffer is the closure's block (`blk_facts`).
-/

namespace ProverAsm.Commit.X64.RunLayers.Driver

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverX64V3Clmul.Ntt.AdditiveNttF64RunLayers

set_option Elab.async false

@[expose] public section

/-- The frame's base, region `0`. -/
abbrev fb (m0 : MachineData) : BitVec 64 := rspOf m0 - BitVec.ofNat 64 224

section
variable [Host] {k S Sc : Nat} {a : RunLayersArgs} {m0 : MachineData}

/-- The frame's base, in numbers. -/
theorem fb_toNat (h : RunLayersPre S a m0) (hS : 224 ≤ S) : (fb m0).toNat = (rspOf m0).toNat - 224 := by
  obtain ⟨hS0, -⟩ := stack_facts h
  exact rsp_sub (by omega)

/-- A byte of the frame from offset `16` or of the stack arguments, in numbers. -/
theorem top_toNat (h : RunLayersPre S a m0) (hS : 224 ≤ S) {o : Nat} (ho : o < 280) :
    (fb m0 + BitVec.ofNat 64 o).toNat = (rspOf m0).toNat - 224 + o := by
  obtain ⟨hS0, -⟩ := stack_facts h
  obtain ⟨-, hanw, -⟩ := args_off h
  rw [toNat_add_ofNat _ _ (by rw [fb_toNat h hS]; omega), fb_toNat h hS]

/-- Off the entry's stack is off the stack of a call from the frame's base. -/
theorem offStack_224 (h : RunLayersPre S a m0) {d : MachineData} (hd : rspOf d = fb m0) (hSc : Sc + 224 ≤ S)
    {x : BitVec 64} {n : Nat} (ho : OffStack m0 S x n) : OffStack d Sc x n := by
  obtain ⟨hS0, -⟩ := stack_facts h
  have := fb_toNat h (by omega)
  rw [offStack_iff hS0] at ho
  rw [offStack_iff (by rw [hd]; omega), hd]
  omega

/-- Memory off the stack and apart from the buffer is as at the entry. -/
theorem agree_call (h : RunLayersPre S a m0) {d : MachineData} (hb : Base S a m0 d) {x : BitVec 64} {n : Nat}
    (ho : OffStack m0 S x n) (hap : Apart x n a.bufPtr (bufLen a)) : Agree m0.dmem d.dmem x n :=
  agree_of (stack_facts h).1 (buf_off h).1 hb ho hap

/-- **A range of the frame from offset `16` or of the stack arguments**: data memory, off the callee's stack,
apart from any range of the buffer. -/
theorem top_facts (h : RunLayersPre S a m0) (hS : 224 ≤ S) (hSc : Sc + 224 ≤ S) {d : MachineData}
    (hd : rspOf d = fb m0)
    (hk : Kept m0.dmem d.dmem) {o n : Nat} (h16 : 16 ≤ o) (hn : 0 < n) (hon : o + n ≤ 280) :
    Mapped d.dmem (fb m0 + BitVec.ofNat 64 o) n ∧ OffStack d Sc (fb m0 + BitVec.ofNat 64 o) n ∧
      ∀ {bl : BitVec 64} {len : Nat}, 0 < len → a.bufPtr.toNat ≤ bl.toNat → bl.toNat + len ≤ a.bufPtr.toNat + bufLen a →
        Apart (fb m0 + BitVec.ofNat 64 o) n bl len := by
  obtain ⟨hS0, hS1⟩ := stack_facts h
  obtain ⟨ha, hanw, hap⟩ := args_off h
  obtain ⟨hbnw, hboff⟩ := buf_off h
  obtain ⟨-, -, -, -, hma, -⟩ := pre_mem h
  have hf := fb_toNat h hS
  have ht := top_toNat h hS (o := o) (by omega)
  have e1 := Nat.sub_add_cancel (show 224 ≤ (rspOf m0).toNat by omega)
  have e2 := Nat.sub_add_cancel hS0
  refine ⟨fun i hi => hk _ ?_, ?_, fun h0 h1 h2 => ?_⟩
  · rw [addr_add]
    by_cases hi2 : o + i < 232
    · exact stack_mapped h (b := fb m0) (n := 232) (by rw [hf]; omega) (by rw [hf]; omega) (o + i) hi2
    · have := hma (o + i - 232) (by omega)
      rwa [show (runLayersArgs m0).1 + BitVec.ofNat 64 (o + i - 232) = fb m0 + BitVec.ofNat 64 (o + i) by
        apply BitVec.eq_of_toNat_eq
        rw [toNat_add_ofNat _ _ (by omega), ha, top_toNat h hS (by omega)]; omega] at this
  · generalize fb m0 + BitVec.ofNat 64 o = x at ht ⊢
    rw [offStack_iff (by rw [hd, hf]; omega), hd, hf, ht]
    generalize (rspOf m0).toNat = R at *
    exact ⟨by omega, .inr (by omega)⟩
  · generalize fb m0 + BitVec.ofNat 64 o = x at ht ⊢
    unfold Apart at hap ⊢
    rw [ht]
    rw [ha] at hap
    generalize (rspOf m0).toNat = R at *
    rcases hap with hb | hb
    · left; omega
    · right; omega

/-- A word of the frame a leaf keeps or writes. -/
theorem fword {E : Env} {Sy : SState} {d' : MachineData} (hm : Match E Sy d')
    (h0 : E.regions[0]? = some (fb m0, 232)) {o : Nat} (ho : o + 8 ≤ 232) {s : Sym}
    (hw : ∀ u < 8, findWrite 0 (o + u) (Sy.mem ++ Sy.known) = some (s, u)) :
    wordOf d'.dmem (fb m0 + BitVec.ofNat 64 o) 8 = (s.eval E).toNat :=
  word_known hm h0 ho hw

/-- A pointer into the frame, `.ptr 0 o`. -/
theorem eval_ptr0 {E : Env} (h0 : E.regions[0]? = some (fb m0, 232)) (o : Nat) :
    (Sym.ptr 0 (o : Int)).eval E = fb m0 + BitVec.ofNat 64 o := eval_ptr h0 o

omit [Host] in
/-- The stack arguments are `232` bytes into the frame. -/
theorem args_fb : (runLayersArgs m0).1 = fb m0 + BitVec.ofNat 64 232 := by
  show rspOf m0 + BitVec.ofNat 64 8 = rspOf m0 - BitVec.ofNat 64 224 + BitVec.ofNat 64 232
  exact (shift_eq (rspOf m0) (a := BitVec.ofNat 64 224) (b := BitVec.ofNat 64 232) (c := BitVec.ofNat 64 8)
    (by decide)).symm

/-- **A block of the buffer**: `len` bytes from word `w`, within the buffer. -/
theorem blk_facts (h : RunLayersPre S a m0) (hSc : Sc + 224 ≤ S) {d : MachineData} (hd : rspOf d = fb m0)
    (hk : Kept m0.dmem d.dmem) {w len : Nat} (hl0 : 0 < len) (hw : 8 * w + len ≤ bufLen a) :
    (a.bufPtr + BitVec.ofNat 64 (8 * w)).toNat = a.bufPtr.toNat + 8 * w ∧
      Mapped d.dmem (a.bufPtr + BitVec.ofNat 64 (8 * w)) len ∧
      OffStack d Sc (a.bufPtr + BitVec.ofNat 64 (8 * w)) len := by
  obtain ⟨hbnw, hboff⟩ := buf_off h
  obtain ⟨-, -, hks, hlen, -⟩ := pre_main h
  have ht : (a.bufPtr + BitVec.ofNat 64 (8 * w)).toNat = a.bufPtr.toNat + 8 * w := toNat_add_ofNat _ _ (by omega)
  refine ⟨ht, fun i hi => hk _ ?_, offStack_224 h hd hSc ?_⟩
  · rw [addr_add, hks.2 _ (by rw [length_flatMap_toBytes]; unfold bufLen at hw; omega)]; rfl
  · rw [offStack_iff (stack_facts h).1, ht]
    refine ⟨by omega, ?_⟩
    rcases hboff with hb | hb
    · left; omega
    · right; omega

end

end

end ProverAsm.Commit.X64.RunLayers.Driver
