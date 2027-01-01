module

public import NativeRustcVmX64.Tables.ColumnClaims.Defs
import NativeVm.Equiv.LayoutBuild

/-! # The virtual-column test on x86-64 -/

namespace NativeRustcVmX64.Tables.ColumnClaims

open NativeRustcX64 NativeRustcX64.Sym NativeVm.Model NativeRustcVm.Tables NativeRustcVmX64.Arrays
open NativeRustcVmX64.Field NativeRustcVmX64.Tables
open NativeRustcVm.Layout (claimsBytes columnCountW)

public section

variable [Host] {ev : Array (Array EW × Array EW)} {cs : Array ColumnClaimW} {m0 : MachineData}

private theorem guard_eval {R : Regs} {m : MachineData} {rs : List (BitVec 64 × Nat)} {b j : Nat}
    (hr : reg m R.c = BitVec.ofNat 64 j) (hb : b < 100) (hj : j ≤ lit% widthCap) :
    (overBitmap R b).eval (Env.ofMachine m rs) = decide (lit% columnCountW ≤ b + j) := by
  have hz : lit% (columnCountW - 1) - b < 2 ^ 64 := by omega
  have ht : j < 2 ^ 64 := by omega
  have hbv : ((BitVec.ofNat 64 j) == BitVec.ofNat 64 (lit% (columnCountW - 1) - b)) =
    decide (j = lit% (columnCountW - 1) - b) :=
    ofNat_beq ht hz
  have hui : BitVec.ult (BitVec.ofNat 64 j) (BitVec.ofNat 64 (lit% (columnCountW - 1) - b)) =
    decide (j < lit% (columnCountW - 1) - b) := by
    simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ht, Nat.mod_eq_of_lt hz]
  simp only [overBitmap, SBool.eval, Sym.eval, Env.ofMachine_regs, CmpOp.apply, low_W64]
  change (!BitVec.ult (reg m R.c) (BitVec.ofNat 64 (lit% (columnCountW - 1) - b)) &&
    !((reg m R.c) == BitVec.ofNat 64 (lit% (columnCountW - 1) - b))) = decide (lit% columnCountW ≤ b + j)
  rw [hr, hui, hbv]
  by_cases h : lit% columnCountW ≤ b + j
  · simp [h, show ¬j < lit% (columnCountW - 1) - b by omega, show j ≠ lit% (columnCountW - 1) - b by omega]
  · by_cases he : j = lit% (columnCountW - 1) - b
    · subst j
      simp [show ¬lit% columnCountW ≤ b + (lit% (columnCountW - 1) - b) by omega]
    · simp [h, he, show j < lit% (columnCountW - 1) - b by omega]

/-- Columns beyond the bitmap are real; the guard reaches the push block without dereferencing
 the value pointer. -/
theorem guard_step {R : Regs} {t j : Nat} {pc next : Int64} {lPush : Label}
    (code : PlacedStep regsS (.cond (overBitmap R (base t)) lPush) (NoWrite []) pc next)
    (hpre : TableColumnClaimsPre ev cs m0) (ht : t < 6) (hj : j < cnt ev t)
    {st : MachineState} (hpc : st.pc = pc) (hL : LoopAt ev cs m0 R t j st.data)
    {Q : MachineState → Prop}
    (cont : ∀ st', LoopAt ev cs m0 R t j st'.data →
      st'.pc = (if lit% columnCountW ≤ base t + j then Labels.label lPush else next) →
      Eventually (step1 Host.exe) Q st') : Eventually (step1 Host.exe) Q st := by
  have hcnt := cnt_le hpre ht
  refine code.run (Env.wf_nil _) (fun _ h ↦ by cases h) (match_nil _) hpc
    fun st' _ hm ⟨hk, hmem⟩ hpc' ↦ ?_
  have hd := hm.dmem_eq (Env.wf_nil _) hmem
  have he : ∀ r, reg st'.data r = reg st.data r := fun r ↦ hk.reg_eq hm (by simp)
  refine cont st' (hL.congr (fun r _ ↦ he r) (he .rsp) hd) ?_
  simpa only [PcOk, guard_eval hL.c (@base_lt t) (by omega : j ≤ lit% widthCap),
    decide_eq_true_eq] using hpc'

omit [Host] in
private theorem bitmap_length : NativeRustcVm.Data.Item.keccakVirtual.bytes.length = lit% columnCountW :=
    by decide +kernel

omit [Host] in
theorem outside_real {c : Nat} (hc : lit% columnCountW ≤ c) : isVirtualColumn c = false := by
  unfold isVirtualColumn
  have hs : keccakVirtualTable.size = lit% columnCountW :=
    by rw [keccakVirtualTable, Array.size_map, Array.size_range]; decide +kernel
  rw [Array.getElem?_eq_none (by omega : keccakVirtualTable.size ≤ c)]
  rfl

omit [Host] in
private theorem bitmap_byte {c : Nat} (hc : c < lit% columnCountW) :
    NativeRustcVm.Data.Item.keccakVirtual.bytes[c]'(by rw [bitmap_length]; exact hc) =
      if isVirtualColumn c then 1 else 0 := by
  have hc' : c < columnCount := by rw [NativeVm.Math.Layout.columnCount_eq]; exact hc
  simp only [NativeRustcVm.Data.Item.bytes, NativeRustcVm.Data.keccakVirtual,
    List.getElem_map, List.getElem_range, isVirtualColumn_eq hc']

private theorem bitmap_addr {R : Regs} {t j : Nat} {m : MachineData} {rs : List (BitVec 64 × Nat)}
    (hc : reg m R.c = BitVec.ofNat 64 j) (he : Extra R m) :
    (bitmapExpr R (base t)).eval (Env.ofMachine m rs) =
      rodataAddr .keccakVirtual + BitVec.ofNat 64 (base t + j) := by
  have hb : R.bitmap.eval (Env.ofMachine m rs) = rodataAddr .keccakVirtual := by
    cases R
    · rfl
    · exact he
    · exact he
    · rfl
  rw [bitmapExpr, eval_add, eval_add, eval_reg, Env.ofMachine_regs]
  change reg m R.c + _ + _ = _
  rw [hc, hb, eval_lit, BitVec.add_comm (BitVec.ofNat 64 j), BitVec.add_assoc,
    ← BitVec.ofNat_add, Nat.add_comm j]

/-- The in-range byte has the exact meaning of the model's virtual-column test. -/
theorem bitmap_step {R : Regs} {t j : Nat} {pc next : Int64} {lPush : Label}
    (code : PlacedStep (BitmapS R (base t)) (.cond bitmapZero lPush) (NoWrite [.rax]) pc next)
    (hpre : TableColumnClaimsPre ev cs m0) (hbound : base t + j < lit% columnCountW)
    {st : MachineState} (hpc : st.pc = pc) (hL : LoopAt ev cs m0 R t j st.data)
    {Q : MachineState → Prop}
    (cont : ∀ st', LoopAt ev cs m0 R t j st'.data →
      st'.pc = (if isVirtualColumn (base t + j) then next else Labels.label lPush) →
      Eventually (step1 Host.exe) Q st') : Eventually (step1 Host.exe) Q st := by
  obtain ⟨hS, -, -, hCR, -, -⟩ := pre_parts hpre
  obtain ⟨⟨hbytes, hnw, hoff⟩, hap⟩ := hpre.2.2.2.2.2.2
  let c := base t + j
  let a := rodataAddr .keccakVirtual + BitVec.ofNat 64 c
  let byte : UInt8 := if isVirtualColumn c then 1 else 0
  let env := Env.ofMachine st.data [(a, 1)]
  have hs := same_of_apart hL.frame.body.same hS hnw hoff (apart_symm hap) hCR.2
  have hidx : c < NativeRustcVm.Data.Item.keccakVirtual.bytes.length := by rw [bitmap_length]; exact hbound
  have hbyte : st.data.dmem.get? a = some byte := by
    change st.data.dmem.get? (rodataAddr .keccakVirtual + BitVec.ofNat 64 c) = some byte
    rw [hs c hidx]
    exact (hbytes c hidx).trans (congrArg some (bitmap_byte hbound))
  have hmapped : (env.mem0.get? a).isSome := by change (st.data.dmem.get? a).isSome; rw [hbyte]; rfl
  have hNoWrap : a.toNat + 1 ≤ 2 ^ 64 := Nat.succ_le_of_lt a.isLt
  have hwf : env.WF := Env.wf_of
    ⟨⟨fun i hi ↦ by
        have : i = 0 := by omega
        subst i
        rw [add_ofNat_zero]
        exact hmapped, hNoWrap⟩, trivial⟩ (by simp [env, Env.ofMachine_regions])
  have hm : Match env (BitmapS R (base t)) st.data :=
    match_ofMachine ⟨rfl, trivial⟩ trivial trivial trivial ⟨by
      show (bitmapExpr R (base t)).eval env = _
      rw [bitmap_addr hL.c hL.extra]
      change rodataAddr .keccakVirtual + BitVec.ofNat 64 (base t + j) = a + BitVec.ofInt 64 0
      rw [show (BitVec.ofInt 64 0) = 0#64 from rfl, BitVec.add_zero], trivial⟩
  have hload : env.load 0 0 1 = BitVec.ofNat 64 byte.toNat := by
    have hsingle : NativeRustcX64.BytesAt env.mem0 (env.base 0 + BitVec.ofNat 64 0) [byte] := by
      intro i hi
      have he : i = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hi)
      subst i
      simp only [add_ofNat_zero, List.getElem_cons_zero]
      exact hbyte
    rw [Env.load_of_bytesAt (env := env) (r := 0) (off := 0) (bs := [byte]) (n := 1) rfl hsingle]
    cases h : isVirtualColumn c <;> simp only [byte, h, ↓reduceIte, Bool.false_eq_true] <;> rfl
  have htest : bitmapZero.eval env = !isVirtualColumn c := by
    simp only [bitmapZero, SBool.eval, Sym.eval, hload]
    cases h : isVirtualColumn c <;> simp only [byte, h, ↓reduceIte, Bool.false_eq_true] <;> rfl
  refine code.run hwf (fun _ h ↦ by cases h) hm hpc fun st' _ hm' ⟨hk, hmem⟩ hpc' ↦ ?_
  have hd := hm'.dmem_eq hwf hmem
  have hL' := hL.congr (fun r hr ↦ hk.reg_eq hm' (by
      intro he
      have h := List.mem_singleton.mp he
      subst r
      exact Bool.false_ne_true hr)) (hk.reg_eq hm' (by simp)) hd
  refine cont st' hL' ?_
  simp only [PcOk, htest] at hpc'
  cases h : isVirtualColumn (base t + j) <;> simpa [c, h] using hpc'

end

end NativeRustcVmX64.Tables.ColumnClaims
