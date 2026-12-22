module

public import Bridge.Elf.Arm.Host
public import Bridge.Elf.Arm.Basic
public import Elf.MemMono
import all Kraken.AArch64.Semantics
import all Kraken.AArch64.OmniSemantics

open Kraken.AArch64 (Operation)

/-!
# Data-memory monotonicity and framing for AArch64 `Host`

Lifts `NativeRustc.MemSub` / `NativeRustc.MemFrame` through Kraken's AArch64 operational semantics
(`Operation.interp`, `Directive.interp`, `Directives.interp`, `step1`) and `Eventually`.
Any execution that succeeds in a sub-memory `d₁ ⊆ d₂` succeeds identically in `d₂`, preserving
every byte outside `dom(d₁)`.
-/

namespace NativeRustcArm

open NativeRustc

public section

private theorem require_read_frame (addr : BitVec 64) (bytes : UInt64)
    {ok₁ ok₂ : Unit → Effects} {P Q : MachineState → Prop}
    (hok : (ok₁ ()).All P → (ok₂ ()).All Q)
    (h : (Kraken.require_access require_read_access addr bytes ok₁).All P) :
    (Kraken.require_access require_read_access addr bytes ok₂).All Q := by
  unfold Kraken.require_access at h ⊢
  dsimp only at h ⊢
  by_cases hle : addr.toFin.castSucc.val + bytes.toNat ≤ UInt64.size
  · simp only [hle, ↓reduceDIte, Kraken.Effects.All] at h ⊢
    exact hok h
  · simp only [hle, ↓reduceDIte, Kraken.Effects.All] at h ⊢
    exact hok h

private theorem require_write_frame (addr : BitVec 64) (bytes : UInt64)
    {ok₁ ok₂ : Unit → Effects} {P Q : MachineState → Prop}
    (hok : (ok₁ ()).All P → (ok₂ ()).All Q)
    (h : (Kraken.require_access require_write_access addr bytes ok₁).All P) :
    (Kraken.require_access require_write_access addr bytes ok₂).All Q := by
  unfold Kraken.require_access at h ⊢
  dsimp only at h ⊢
  by_cases hle : addr.toFin.castSucc.val + bytes.toNat ≤ UInt64.size
  · simp only [hle, ↓reduceDIte, Kraken.Effects.All] at h ⊢
    exact hok h
  · simp only [hle, ↓reduceDIte, Kraken.Effects.All] at h ⊢
    exact hok h

private theorem load_frame {d₀ d₂₀ : DataMem} {m : MachineData} {d₂ : DataMem}
    (hf : MemFrame d₀ d₂₀ m.dmem d₂) (addr : BitVec 64) (w : MemWidth)
    {ret₁ ret₂ : w.type → MachineData → Effects} {P Q : MachineState → Prop}
    (hret : ∀ v m₁ d₂', MemFrame d₀ d₂₀ m₁.dmem d₂' →
      (ret₁ v m₁).All P → (ret₂ v { m₁ with dmem := d₂' }).All Q)
    (h : (m.load addr w ret₁).All P) :
    (({ m with dmem := d₂ }).load addr w ret₂).All Q := by
  unfold MachineData.load at h ⊢
  refine require_read_frame addr _ (fun h1 => ?_) h
  cases hl : Mem.loadInt m.dmem addr w.bytes with
  | none =>
    rw [hl] at h1
    exact False.elim h1
  | some v =>
    rw [hl] at h1
    rw [loadInt_mono hf.sub hl]
    exact hret _ m d₂ hf h1

private theorem store_frame {d₀ d₂₀ : DataMem} {m : MachineData} {d₂ : DataMem}
    (hf : MemFrame d₀ d₂₀ m.dmem d₂) (addr : BitVec 64) {w : MemWidth} (v : w.type)
    {ret₁ ret₂ : MachineData → Effects} {P Q : MachineState → Prop}
    (hret : ∀ m₁ d₂', MemFrame d₀ d₂₀ m₁.dmem d₂' →
      (ret₁ m₁).All P → (ret₂ { m₁ with dmem := d₂' }).All Q)
    (h : (m.store addr v ret₁).All P) :
    (({ m with dmem := d₂ }).store addr v ret₂).All Q := by
  unfold MachineData.store at h ⊢
  refine require_write_frame addr _ (fun h1 => ?_) h
  cases hl : Mem.loadInt m.dmem addr w.bytes with
  | none =>
    rw [hl] at h1
    exact False.elim h1
  | some v₀ =>
    rw [hl] at h1
    rw [loadInt_mono hf.sub hl]
    exact hret { m with dmem := Mem.storeInt m.dmem addr w.bytes v.toInt }
      (Mem.storeInt d₂ addr w.bytes v.toInt) (storeInt_frame hf hl v.toInt) h1

private theorem checkSPAlignment_frame {m : MachineData} {d₂ : DataMem}
    (mem : AddrExpr) {ok₁ ok₂ : Unit → Effects} {P Q : MachineState → Prop}
    (hok : (ok₁ ()).All P → (ok₂ ()).All Q)
    (h : (mem.checkSPAlignment m ok₁).All P) :
    (mem.checkSPAlignment { m with dmem := d₂ } ok₂).All Q := by
  unfold AddrExpr.checkSPAlignment at h ⊢
  cases hbase : mem.base with
  | low b _ =>
    rw [hbase] at h
    cases b with
    | reg _ => exact hok h
    | SP =>
      dsimp only at h ⊢
      by_cases hal : (m.regs.getRegOrSp .SP % 16#64 != 0#64) = true
      · simp only [hal, ↓reduceIte, Kraken.Effects.All] at h
      · simp only [hal, Bool.false_eq_true, ↓reduceIte] at h ⊢
        exact hok h

private theorem unscaledCheckSPAlignment_frame {m : MachineData} {d₂ : DataMem}
    (mem : UnscaledAddrExpr) {ok₁ ok₂ : Unit → Effects} {P Q : MachineState → Prop}
    (hok : (ok₁ ()).All P → (ok₂ ()).All Q)
    (h : (mem.checkSPAlignment m ok₁).All P) :
    (mem.checkSPAlignment { m with dmem := d₂ } ok₂).All Q := by
  unfold UnscaledAddrExpr.checkSPAlignment at h ⊢
  cases hbase : mem.base with
  | low b _ =>
    rw [hbase] at h
    cases b with
    | reg _ => exact hok h
    | SP =>
      dsimp only at h ⊢
      by_cases hal : (m.regs.getRegOrSp .SP % 16#64 != 0#64) = true
      · simp only [hal, ↓reduceIte, Kraken.Effects.All] at h
      · simp only [hal, Bool.false_eq_true, ↓reduceIte] at h ⊢
        exact hok h

private theorem addrEval_dmem [Kraken.Labels] (mem : AddrExpr) (m : MachineData) (d₂ : DataMem)
    (p : Std.Rco Int64) :
    mem.eval { m with dmem := d₂ } p = ((mem.eval m p).1, { (mem.eval m p).2 with dmem := d₂ }) := by
  rcases mem with ⟨base, off⟩
  unfold AddrExpr.eval
  cases off with
  | reg _ => rfl
  | imm i =>
    rcases i with ⟨imm, idx⟩
    cases idx <;> rfl

private theorem addrEval_snd_dmem [Kraken.Labels] (mem : AddrExpr) (m : MachineData) (p : Std.Rco Int64) :
    (mem.eval m p).2.dmem = m.dmem := by
  rcases mem with ⟨base, off⟩
  unfold AddrExpr.eval
  cases off with
  | reg _ => rfl
  | imm i =>
    rcases i with ⟨imm, idx⟩
    cases idx <;> rfl

private theorem addrInterpLoad_frame [Kraken.Labels] {d₀ d₂₀ : DataMem} {m : MachineData} {d₂ : DataMem}
    (hf : MemFrame d₀ d₂₀ m.dmem d₂) (mem : AddrExpr) (p : Std.Rco Int64) (w : MemWidth)
    {ret₁ ret₂ : w.type → MachineData → Effects} {P Q : MachineState → Prop}
    (hret : ∀ v m₁ d₂', MemFrame d₀ d₂₀ m₁.dmem d₂' →
      (ret₁ v m₁).All P → (ret₂ v { m₁ with dmem := d₂' }).All Q)
    (h : (mem.interpLoad m p ret₁).All P) :
    (mem.interpLoad { m with dmem := d₂ } p ret₂).All Q := by
  unfold AddrExpr.interpLoad at h ⊢
  refine checkSPAlignment_frame mem (fun h1 => ?_) h
  rw [addrEval_dmem]
  have hfm : MemFrame d₀ d₂₀ (mem.eval m p).2.dmem d₂ := by rwa [addrEval_snd_dmem]
  exact load_frame hfm _ w hret h1

private theorem addrInterpStore_frame [Kraken.Labels] {d₀ d₂₀ : DataMem} {m : MachineData} {d₂ : DataMem}
    (hf : MemFrame d₀ d₂₀ m.dmem d₂) (mem : AddrExpr) (p : Std.Rco Int64) {w : MemWidth}
    (v : w.type) {ret₁ ret₂ : MachineData → Effects} {P Q : MachineState → Prop}
    (hret : ∀ m₁ d₂', MemFrame d₀ d₂₀ m₁.dmem d₂' →
      (ret₁ m₁).All P → (ret₂ { m₁ with dmem := d₂' }).All Q)
    (h : (mem.interpStore m p v ret₁).All P) :
    (mem.interpStore { m with dmem := d₂ } p v ret₂).All Q := by
  unfold AddrExpr.interpStore at h ⊢
  refine checkSPAlignment_frame mem (fun h1 => ?_) h
  rw [addrEval_dmem]
  have hfm : MemFrame d₀ d₂₀ (mem.eval m p).2.dmem d₂ := by rwa [addrEval_snd_dmem]
  exact store_frame hfm _ v hret h1

private theorem unscaledInterpLoad_frame [Kraken.Labels] {d₀ d₂₀ : DataMem} {m : MachineData} {d₂ : DataMem}
    (hf : MemFrame d₀ d₂₀ m.dmem d₂) (mem : UnscaledAddrExpr) (p : Std.Rco Int64) (w : MemWidth)
    {ret₁ ret₂ : w.type → MachineData → Effects} {P Q : MachineState → Prop}
    (hret : ∀ v m₁ d₂', MemFrame d₀ d₂₀ m₁.dmem d₂' →
      (ret₁ v m₁).All P → (ret₂ v { m₁ with dmem := d₂' }).All Q)
    (h : (mem.interpLoad m p ret₁).All P) :
    (mem.interpLoad { m with dmem := d₂ } p ret₂).All Q := by
  unfold UnscaledAddrExpr.interpLoad at h ⊢
  refine unscaledCheckSPAlignment_frame mem (fun h1 => ?_) h
  exact load_frame hf _ w hret h1

private theorem unscaledInterpStore_frame [Kraken.Labels] {d₀ d₂₀ : DataMem} {m : MachineData} {d₂ : DataMem}
    (hf : MemFrame d₀ d₂₀ m.dmem d₂) (mem : UnscaledAddrExpr) (p : Std.Rco Int64) {w : MemWidth}
    (v : w.type) {ret₁ ret₂ : MachineData → Effects} {P Q : MachineState → Prop}
    (hret : ∀ m₁ d₂', MemFrame d₀ d₂₀ m₁.dmem d₂' →
      (ret₁ m₁).All P → (ret₂ { m₁ with dmem := d₂' }).All Q)
    (h : (mem.interpStore m p v ret₁).All P) :
    (mem.interpStore { m with dmem := d₂ } p v ret₂).All Q := by
  unfold UnscaledAddrExpr.interpStore at h ⊢
  refine unscaledCheckSPAlignment_frame mem (fun h1 => ?_) h
  exact store_frame hf _ v hret h1

private theorem addrOrLitInterpLoad_frame [Kraken.Labels] {d₀ d₂₀ : DataMem} {m : MachineData} {d₂ : DataMem}
    (hf : MemFrame d₀ d₂₀ m.dmem d₂) (expr : AddrOrLit) (p : Std.Rco Int64) (w : MemWidth)
    {ret₁ ret₂ : w.type → MachineData → Effects} {P Q : MachineState → Prop}
    (hret : ∀ v m₁ d₂', MemFrame d₀ d₂₀ m₁.dmem d₂' →
      (ret₁ v m₁).All P → (ret₂ v { m₁ with dmem := d₂' }).All Q)
    (h : (expr.interpLoad m p ret₁).All P) :
    (expr.interpLoad { m with dmem := d₂ } p ret₂).All Q := by
  cases expr with
  | addr ae => exact addrInterpLoad_frame hf ae p w hret h
  | lit le =>
    cases le with
    | addr a => exact load_frame hf _ w hret h
    | pool _ => exact hret _ m d₂ hf h

private theorem operation_interp_frame [Kraken.Labels] {d₀ d₂₀ : DataMem} {w : RegWidth}
    (op : Operation w) (p : Std.Rco Int64) {m : MachineData} {d₂ : DataMem}
    (hf : MemFrame d₀ d₂₀ m.dmem d₂)
    {next₁ next₂ : MachineData → Effects} {jmp₁ jmp₂ : Int64 → MachineData → Effects}
    {P Q : MachineState → Prop}
    (hnext : ∀ m₁ d₂', MemFrame d₀ d₂₀ m₁.dmem d₂' →
      (next₁ m₁).All P → (next₂ { m₁ with dmem := d₂' }).All Q)
    (hjmp : ∀ a m₁ d₂', MemFrame d₀ d₂₀ m₁.dmem d₂' →
      (jmp₁ a m₁).All P → (jmp₂ a { m₁ with dmem := d₂' }).All Q)
    (h : (op.interp p m next₁ jmp₁).All P) :
    (op.interp p { m with dmem := d₂ } next₂ jmp₂).All Q := by
  have hsetZr : ∀ {w'} (r : RegOrZr w') (v : w'.type) (m₁ : MachineData) (d₂' : DataMem),
      MemFrame d₀ d₂₀ m₁.dmem d₂' →
      (m₁.setRegOrZr r v next₁).All P →
      (({ m₁ with dmem := d₂' }).setRegOrZr r v next₂).All Q := by
    intro w' r v m₁ d₂' hf' h'
    dsimp only [MachineData.setRegOrZr] at h' ⊢
    refine hnext _ d₂' ?_ h'
    exact hf'
  cases op with
  | LDR dst src =>
    exact addrOrLitInterpLoad_frame hf src p _ (fun v m₁ d₂' hf' h' => hsetZr dst v m₁ d₂' hf' h') h
  | STR src dst =>
    exact addrInterpStore_frame hf dst p _ hnext h
  | LDUR dst src =>
    exact unscaledInterpLoad_frame hf src p _ (fun v m₁ d₂' hf' h' => hsetZr dst v m₁ d₂' hf' h') h
  | STUR src dst =>
    exact unscaledInterpStore_frame hf dst p _ hnext h
  | LDP dst1 dst2 src =>
    unfold Operation.interp at h ⊢
    refine checkSPAlignment_frame src (fun h1 => ?_) h
    rw [addrEval_dmem]
    have hfm : MemFrame d₀ d₂₀ (src.eval m p).2.dmem d₂ := by rwa [addrEval_snd_dmem]
    exact load_frame hfm _ _ (fun v1 _ _ hf1 h2 =>
      load_frame hf1 _ _ (fun v2 _ d₂' hf2 h3 => by
        dsimp only [MachineData.setRegOrZr] at h3 ⊢
        refine hnext _ d₂' ?_ h3
        exact hf2) h2) h1
  | STP src1 src2 dst =>
    unfold Operation.interp at h ⊢
    refine checkSPAlignment_frame dst (fun h1 => ?_) h
    rw [addrEval_dmem]
    have hfm : MemFrame d₀ d₂₀ (dst.eval m p).2.dmem d₂ := by rwa [addrEval_snd_dmem]
    exact store_frame hfm _ _ (fun _ _ hf1 h2 => store_frame hf1 _ _ hnext h2) h1
  | LDRB dst src =>
    exact addrInterpLoad_frame hf src p .W8 (fun v m₁ d₂' hf' h' => hsetZr dst _ m₁ d₂' hf' h') h
  | LDURB dst src =>
    exact unscaledInterpLoad_frame hf src p .W8 (fun v m₁ d₂' hf' h' => hsetZr dst _ m₁ d₂' hf' h') h
  | STRB src dst =>
    exact addrInterpStore_frame hf dst p _ hnext h
  | STURB src dst =>
    exact unscaledInterpStore_frame hf dst p _ hnext h
  | LDRSB dst src =>
    exact addrInterpLoad_frame hf src p .W8 (fun v m₁ d₂' hf' h' => hsetZr dst _ m₁ d₂' hf' h') h
  | LDURSB dst src =>
    exact unscaledInterpLoad_frame hf src p .W8 (fun v m₁ d₂' hf' h' => hsetZr dst _ m₁ d₂' hf' h') h
  | LDRH dst src =>
    exact addrInterpLoad_frame hf src p .W16 (fun v m₁ d₂' hf' h' => hsetZr dst _ m₁ d₂' hf' h') h
  | LDURH dst src =>
    exact unscaledInterpLoad_frame hf src p .W16 (fun v m₁ d₂' hf' h' => hsetZr dst _ m₁ d₂' hf' h') h
  | STRH src dst =>
    exact addrInterpStore_frame hf dst p _ hnext h
  | STURH src dst =>
    exact unscaledInterpStore_frame hf dst p _ hnext h
  | LDRSH dst src =>
    exact addrInterpLoad_frame hf src p .W16 (fun v m₁ d₂' hf' h' => hsetZr dst _ m₁ d₂' hf' h') h
  | LDURSH dst src =>
    exact unscaledInterpLoad_frame hf src p .W16 (fun v m₁ d₂' hf' h' => hsetZr dst _ m₁ d₂' hf' h') h
  | LDRSW dst src =>
    exact addrOrLitInterpLoad_frame hf src p .W32 (fun v m₁ d₂' hf' h' => hsetZr dst _ m₁ d₂' hf' h') h
  | LDURSW dst src =>
    exact unscaledInterpLoad_frame hf src p .W32 (fun v m₁ d₂' hf' h' => hsetZr dst _ m₁ d₂' hf' h') h
  | LDPSW dst1 dst2 src =>
    unfold Operation.interp at h ⊢
    refine checkSPAlignment_frame src (fun h1 => ?_) h
    rw [addrEval_dmem]
    have hfm : MemFrame d₀ d₂₀ (src.eval m p).2.dmem d₂ := by rwa [addrEval_snd_dmem]
    exact load_frame hfm _ .W32 (fun v1 _ _ hf1 h2 =>
      load_frame hf1 _ .W32 (fun v2 _ d₂' hf2 h3 => by
        dsimp only [MachineData.setRegOrZr] at h3 ⊢
        refine hnext _ d₂' ?_ h3
        exact hf2) h2) h1
  | B target =>
    dsimp only [Operation.interp] at h ⊢
    exact hjmp _ _ _ hf h
  | B_cond cond target =>
    dsimp only [Operation.interp] at h ⊢
    by_cases hc : cond.interp m.status = true
    · simp only [hc, ↓reduceIte] at h ⊢; exact hjmp _ _ _ hf h
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h ⊢; exact hnext _ _ hf h
  | BL target =>
    dsimp only [Operation.interp, MachineData.setRegOrZr] at h ⊢
    refine hjmp _ _ d₂ ?_ h
    exact hf
  | BLR target =>
    dsimp only [Operation.interp, MachineData.setRegOrZr] at h ⊢
    refine hjmp _ _ d₂ ?_ h
    exact hf
  | BR target =>
    dsimp only [Operation.interp] at h ⊢
    exact hjmp _ _ _ hf h
  | RET target =>
    dsimp only [Operation.interp] at h ⊢
    exact hjmp _ _ _ hf h
  | CBZ reg target =>
    dsimp only [Operation.interp] at h ⊢
    by_cases hc : (m.regs.getRegOrZr reg == 0) = true
    · simp only [hc, ↓reduceIte] at h ⊢; exact hjmp _ _ _ hf h
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h ⊢; exact hnext _ _ hf h
  | CBNZ reg target =>
    dsimp only [Operation.interp] at h ⊢
    by_cases hc : (m.regs.getRegOrZr reg != 0) = true
    · simp only [hc, ↓reduceIte] at h ⊢; exact hjmp _ _ _ hf h
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h ⊢; exact hnext _ _ hf h
  | TBZ reg bit target =>
    dsimp only [Operation.interp] at h ⊢
    by_cases hc : ((m.regs.getRegOrZr reg).getLsbD bit == false) = true
    · simp only [hc, ↓reduceIte] at h ⊢; exact hjmp _ _ _ hf h
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h ⊢; exact hnext _ _ hf h
  | TBNZ reg bit target =>
    dsimp only [Operation.interp] at h ⊢
    by_cases hc : ((m.regs.getRegOrZr reg).getLsbD bit == true) = true
    · simp only [hc, ↓reduceIte] at h ⊢; exact hjmp _ _ _ hf h
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h ⊢; exact hnext _ _ hf h
  | _ =>
    dsimp only [Operation.interp, MachineData.setRegOrSp, MachineData.setRegOrZr] at h ⊢
    refine hnext _ d₂ ?_ h
    exact hf

private theorem directive_interp_frame [Kraken.Labels] {d₀ d₂₀ : DataMem}
    (d : Directive) (p : Std.Rco Int64) {m : MachineData} {d₂ : DataMem}
    (hf : MemFrame d₀ d₂₀ m.dmem d₂)
    {next₁ next₂ : MachineData → Effects} {jmp₁ jmp₂ : Int64 → MachineData → Effects}
    {P Q : MachineState → Prop}
    (hnext : ∀ m₁ d₂', MemFrame d₀ d₂₀ m₁.dmem d₂' →
      (next₁ m₁).All P → (next₂ { m₁ with dmem := d₂' }).All Q)
    (hjmp : ∀ a m₁ d₂', MemFrame d₀ d₂₀ m₁.dmem d₂' →
      (jmp₁ a m₁).All P → (jmp₂ a { m₁ with dmem := d₂' }).All Q)
    (h : (d.interp m p next₁ jmp₁).All P) :
    (d.interp { m with dmem := d₂ } p next₂ jmp₂).All Q := by
  cases d with
  | label _ => exact hnext _ _ hf h
  | instr i =>
    unfold Directive.interp Instr.interp at h ⊢
    simp only [Kraken.Effects.All] at h ⊢
    exact operation_interp_frame i.operation p hf hnext hjmp h
  | byteArray bs =>
    unfold Directive.interp at h ⊢
    by_cases he : bs.isEmpty = true
    · simp only [he, ↓reduceIte] at h ⊢; exact hnext _ _ hf h
    · simp only [he, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All] at h
  | word n _ =>
    cases n with
    | zero => exact hnext _ _ hf h
    | succ _ => exact False.elim h
  | align a pad =>
    dsimp only [Directive.interp] at h ⊢
    split at h
    · rename_i ha
      simp only [ha, ↓reduceIte]
      exact hnext _ _ hf h
    · rename_i ha
      simp only [ha, Bool.false_eq_true, ↓reduceIte]
      split at h
      · rename_i hp
        simp only [hp, ↓reduceIte]
        exact hnext _ _ hf h
      · cases pad <;> exact False.elim h
  | nop _ =>
    dsimp only [Directive.interp, Kraken.Effects.All] at h ⊢
    exact hnext _ _ hf h
  | nops n =>
    dsimp only [Directive.interp] at h ⊢
    split at h
    · rename_i hn
      simp only [hn, ↓reduceIte]
      exact hnext _ _ hf h
    · rename_i hn
      simp only [hn, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All] at h ⊢
      exact hnext _ _ hf h

private theorem directives_interp_frame [Kraken.Labels] {d₀ d₂₀ : DataMem}
    (ds : List (Kraken.Sized Directive)) (pc : Int64) {m : MachineData} {d₂ : DataMem}
    (hf : MemFrame d₀ d₂₀ m.dmem d₂)
    {ret₁ ret₂ : Int64 → MachineData → Effects} {P Q : MachineState → Prop}
    (hret : ∀ a m₁ d₂', MemFrame d₀ d₂₀ m₁.dmem d₂' →
      (ret₁ a m₁).All P → (ret₂ a { m₁ with dmem := d₂' }).All Q)
    (h : (Directives.interp ds m pc ret₁).All P) :
    (Directives.interp ds { m with dmem := d₂ } pc ret₂).All Q := by
  induction ds generalizing pc m d₂ with
  | nil => exact hret pc m d₂ hf h
  | cons hd tl ih =>
    unfold Directives.interp at h ⊢
    exact directive_interp_frame hd.directive ⟨pc, pc + .ofNat hd.size⟩ hf
      (fun m₁ d₂' hf' h' => ih (pc + .ofNat hd.size) hf' h') hret h

/-- Single-step data-memory framing for AArch64 `step1`. -/
theorem step1_frame_dmem [NativeRustcArm.Host] {d₀ d₂₀ : DataMem} {m : MachineData} {pc : Int64}
    {d₂ : DataMem} {P Q : MachineState → Prop}
    (hf : MemFrame d₀ d₂₀ m.dmem d₂)
    (hstep : step1 NativeRustcArm.Host.exe ⟨m, pc⟩ P)
    (hPQ : ∀ m₁ d₂' pc', MemFrame d₀ d₂₀ m₁.dmem d₂' → P ⟨m₁, pc'⟩ →
      Q ⟨{ m₁ with dmem := d₂' }, pc'⟩) :
    step1 NativeRustcArm.Host.exe ⟨{ m with dmem := d₂ }, pc⟩ Q := by
  unfold step1 Executable.step at hstep ⊢
  exact directives_interp_frame _ pc hf
    (ret₁ := fun pc s => .done ⟨s, pc⟩) (ret₂ := fun pc s => .done ⟨s, pc⟩)
    (fun a m₁ d₂' hf' h' => hPQ m₁ d₂' a hf' h') hstep

/-- **Multi-step data-memory framing for AArch64 `Host`**: any execution that terminates in a
sub-memory `m.dmem ⊆ d₂` terminates identically in `d₂`, preserving every byte outside
`dom(m.dmem)` and the exact mapped domain of `m.dmem`. -/
theorem Eventually.frame_dmem [NativeRustcArm.Host] {m : MachineData} {pc : Int64} {d₂ : DataMem}
    {Q : MachineState → Prop}
    (hsub : MemSub m.dmem d₂)
    (hev : Eventually (step1 NativeRustcArm.Host.exe) Q ⟨m, pc⟩) :
    Eventually (step1 NativeRustcArm.Host.exe)
      (fun st₂ => ∃ d₁',
        MemFrame m.dmem d₂ d₁' st₂.data.dmem ∧
        Q ⟨{ st₂.data with dmem := d₁' }, st₂.pc⟩)
      ⟨{ m with dmem := d₂ }, pc⟩ := by
  have hgen : ∀ (st : MachineState),
      Eventually (step1 NativeRustcArm.Host.exe) Q st →
      ∀ (d₂' : DataMem), MemFrame m.dmem d₂ st.data.dmem d₂' →
      Eventually (step1 NativeRustcArm.Host.exe)
        (fun st₂ => ∃ d₁',
          MemFrame m.dmem d₂ d₁' st₂.data.dmem ∧
          Q ⟨{ st₂.data with dmem := d₁' }, st₂.pc⟩)
        ⟨{ st.data with dmem := d₂' }, st.pc⟩ := by
    intro st h
    induction h with
    | done s hq =>
      intro d₂' hf
      exact Eventually.done _ ⟨s.data.dmem, hf, by simpa using hq⟩
    | step s mid hstep _ ih =>
      intro d₂' hf
      refine Eventually.step _ _ ?_ (fun _ hnext => hnext)
      exact step1_frame_dmem hf hstep (fun m₁ d₂'' pc' hf' hmid => ih ⟨m₁, pc'⟩ hmid d₂'' hf')
  exact hgen ⟨m, pc⟩ hev d₂ (MemFrame.init hsub)

/-- Convenience framing corollary lifting an execution on `restrictMemory d areas` to `d`. -/
theorem Eventually.frame_restrict [NativeRustcArm.Host] {m : MachineData} {pc : Int64}
    {areas : List (BitVec 64 × Nat)} {Q : MachineState → Prop}
    (hev : Eventually (step1 NativeRustcArm.Host.exe) Q ⟨{ m with dmem := restrictMemory m.dmem areas }, pc⟩) :
    Eventually (step1 NativeRustcArm.Host.exe)
      (fun st₂ => ∃ d₁',
        MemFrame (restrictMemory m.dmem areas) m.dmem d₁' st₂.data.dmem ∧
        Q ⟨{ st₂.data with dmem := d₁' }, st₂.pc⟩)
      ⟨m, pc⟩ := by
  have h := Eventually.frame_dmem (m := { m with dmem := restrictMemory m.dmem areas })
    (d₂ := m.dmem) (restrictMemory_sub m.dmem areas) hev
  simpa using h

end

end NativeRustcArm
