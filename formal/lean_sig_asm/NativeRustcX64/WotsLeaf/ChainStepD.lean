module

public import NativeRustcX64.WotsLeaf.ChainKeep

/-!
# A chain's step on x86-64: the end, `b36` and `b37`

The step's invariants (`StepIn`, `RegsS`) and the step's last block: `b36` copies the first 18
bytes of the permuted state to the chain's value, loads the next position and branches to the next
step (`b8`) or, after the fifteenth, through `b37` to `b5`.
-/

namespace NativeRustcX64.WotsLeafProof

open NativeRustc NativeRustc.Sphincs NativeRustcX64.Sym NativeRustcX64.Sphincs.WotsLeaf
open LeanVM.Protocol.KeccakHash

@[expose] public section

namespace Run

variable (r : Run) [Labels]

/-- The call targets and the hasher's buffer the step keeps in registers. -/
def Funcs (m : MachineData) : Prop :=
  RegIs m .rbx (Labels.label "memset").toBitVec ∧ RegIs m .r12 (Labels.label "memcpy").toBitVec ∧
    RegIs m .r14 (r.off 528)

/-- **A step's head** (`b8`): chain `i`'s value `v` (18 bytes) at `136`, the position `pos` in R13,
the chain's spills, the chain's word `BE32(i)` at `200`. -/
def StepIn (x : List UInt8) (i : Nat) (E v : List UInt8) (pos : Nat) (m : MachineData) : Prop :=
  r.Frame m ∧ r.SKeep x i E m ∧ BytesAt m.dmem (r.off 168) (be32 i.toUInt32) ∧
    BytesAt m.dmem (r.off 104) v ∧ v.length = 18 ∧ RegIs m .r13 (BitVec.ofNat 64 pos) ∧ r.Funcs m

/-- The registers from `b32` on: the call targets, the state, the buffer's count, the block. -/
def RegsS (m : MachineData) : Prop :=
  r.Funcs m ∧ RegIs m .r13 (r.off 1144) ∧ RegIs m .r15 (BitVec.ofNat 64 58) ∧
    RegIs m .rbp (r.off 976)

variable {r}

omit [Labels] in
theorem toBitVec_seed (r : Run) : r.seedPtr.toNat.toUInt64.toBitVec = r.seedPtr := by
  show BitVec.ofNat 64 r.seedPtr.toNat = r.seedPtr
  simp

/-- `PK.seed`'s address as the step's blocks load it. -/
theorem seedEval {m : MachineData} {x : List UInt8} (hS : r.ChainKeep x m) {vars : Nat → BitVec 64}
    {ret : BitVec 64} :
    (Sym.load 0 192 8).eval (r.envS m vars ret) = r.seedPtr := by
  rw [loadWordS hS.2.2.2.1, toBitVec_seed]

omit [Labels] in
theorem length_seedR (r : Run) : r.seed.length = 18 := by
  simp [Run.seed, bytesOf]

/-- **`PK.seed`'s bytes** are the entry's, in a state of the frame. -/
theorem seed_at (hpre : r.Pre) {m : MachineData} (hF : r.Frame m) :
    BytesAt m.dmem r.seedPtr r.seed := by
  have h0 : BytesAt r.m0.dmem r.seedPtr r.seed := NativeRustcX64.Hasher.bytesAt_bytesOf hpre.2.2.2.2.1
  have hA : Apart r.seedPtr r.seed.length (stackBelow r.m0 wotsLeafStack) (wotsLeafStack + 8) := by
    rw [length_seedR]
    exact hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hN : NoWrap r.seedPtr r.seed.length := by
    rw [length_seedR]
    exact hpre.2.2.2.2.2.1
  exact r.bytesAt_entry hpre hF.2.2.1 h0 hA hN

/-- A fresh symbolic state of the step. -/
theorem match_step (hpre : r.Pre) {m : MachineData} {x : List UInt8} (hF : r.Frame m)
    (hS : r.ChainKeep x m) {ret : BitVec 64} {k : List (Reg64 × Sym)}
    (hk : Sym.AllOf (fun p ↦ m.regs.get64 p.1 = p.2.eval (r.envS m (fun _ ↦ 0) ret)) k) :
    Match (r.envS m (fun _ ↦ 0) ret) (frameStateS k) m :=
  r.match_frameS hpre hF hk (seedEval hS)

/-- **Bytes kept through a block and a call** that changes `a .. a + n` (and the callee's `N`
bytes of stack): the block's literal state does not write them. -/
theorem bytesBC (hpre : r.Pre) {m m₁ m₂ : MachineData} {S : SState} {vars : Nat → BitVec 64}
    {ret : BitVec 64} (hm1 : Match (r.envS m vars ret) S m₁) (hwf : (r.envS m vars ret).WF)
    (hC : r.AtCall m₁) {a n N : Nat} (hN : N ≤ finalizeStack)
    (hout : SameOutside m₁.dmem m₂.dmem (r.CallOut m₁ a n N)) (ha : a + n ≤ 2072) {o : Nat}
    {bs : List UInt8} (ho : o + bs.length ≤ 2072) (hn : Run.noWriteIn S o bs.length = true)
    (hd : o + bs.length ≤ a ∨ a + n ≤ o) (h : BytesAt m.dmem (r.off o) bs) :
    BytesAt m₂.dmem (r.off o) bs :=
  r.bytesAt_of_call hpre hC ha hN hout ho hd (r.bytesAt_keptS hpre hm1 hwf ho h hn)

/-- **What chain `i` keeps through a block and a call** changing scratch bytes. -/
theorem keepBC (hpre : r.Pre) {x : List UInt8} (hx : x.length = 36) {i : Nat} {E : List UInt8}
    (hE : E.length ≤ 648) {m m₁ m₂ : MachineData} {S : SState} {vars : Nat → BitVec 64}
    {ret : BitVec 64} (hS : r.SKeep x i E m)
    (h200 : BytesAt m.dmem (r.off 168) (be32 i.toUInt32))
    (hm1 : Match (r.envS m vars ret) S m₁) (hwf : (r.envS m vars ret).WF)
    (hok : restOK S = true) (hC : r.AtCall m₁)
    (hSv : Saved m₁ m₂) (hrsp : rspOf m₂ = rspOf m₁ + 8#64) {a n N : Nat} (ha : Scratch a n)
    (hN : N ≤ finalizeStack) (hout : SameOutside m₁.dmem m₂.dmem (r.CallOut m₁ a n N)) :
    r.Frame m₂ ∧ r.SKeep x i E m₂ ∧ BytesAt m₂.dmem (r.off 168) (be32 i.toUInt32) := by
  have hK1 := Run.KeepsRange.of_blockS hpre hm1 hwf (keepOK_of_restOK hok)
  have hK2 := Run.KeepsRange.of_call hpre hC ha hN hout
  exact ⟨r.frame_of_call hpre hC hSv hrsp (by unfold Scratch at ha; omega) hN hout,
    (hS.of_keeps hx hE hK1).of_keeps hx hE hK2,
    r.bytesAt_of_call hpre hC (by unfold Scratch at ha; omega) hN hout (by simp [length_be32_c])
      (by unfold Scratch at ha; simp [length_be32_c]; omega)
      (r.bytesAt_keptS hpre hm1 hwf (by simp [length_be32_c]) h200
        (by simpa [length_be32_c] using n200_of_restOK hok))⟩

/-- The state from `b34` on. -/
theorem match_s36 (hpre : r.Pre) {m : MachineData} {x : List UInt8} (hF : r.Frame m)
    (hS : r.ChainKeep x m) {ret : BitVec 64} (hR : r.RegsS m) (h1384 : r.WordAt m 664 58) :
    Match (r.envS m (fun _ ↦ 0) ret) s35 m :=
  match_withLitS (r.match_step hpre hF hS (k := [(.rbx, .label "memset"), (.r12, .label "memcpy"),
    (.r14, .ptr 0 528), (.r13, .ptr 0 1144), (.r15, .lit 58), (.rbp, .ptr 0 976)])
    ⟨hR.1.1, hR.1.2.1, known_ptrS hR.1.2.2, known_ptrS hR.2.1,
    known_lit hR.2.2.1, known_ptrS hR.2.2.2, trivial⟩) rfl (wordAt_lit h1384)

end Run

theorem beq_ofNat {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (BitVec.ofNat 64 a == BitVec.ofNat 64 b) = decide (a = b) := by
  by_cases h : a = b
  · subst h
    simp
  · have : BitVec.ofNat 64 a ≠ BitVec.ofNat 64 b := fun he ↦ h (by
      have := congrArg BitVec.toNat he
      rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
        at this)
    simp [h, this]

theorem take18_c {Y : List UInt8} :
    Y.take 8 ++ ((Y.drop 8).take 8 ++ ((Y.drop 16).take 8).take 2) = Y.take 18 := by
  rw [show (18 : Nat) = 8 + 10 from rfl, List.take_add, show (10 : Nat) = 8 + 2 from rfl,
    List.take_add, List.drop_drop, List.take_take]
  simp

section
variable [Host] {r : Run}

/-- **`b36` and `b37`**: the first 18 bytes of the permuted state are the chain's value; then the
next step (`b8`) or, after the fifteenth, `b5`. -/
theorem seg_b36 (hp : Placed Sphincs.WotsLeaf.code r.k) (hpre : r.Pre) {x : List UInt8}
    (hx : x.length = 36) {i : Nat} {E : List UInt8} (hE : E.length ≤ 648) {pos : Nat}
    (hpos : pos ≤ 14) {Y : List UInt8} (hY : Y.length = 200) {R : MachineState → Prop}
    {m : MachineData} (hF : r.Frame m) (hS : r.SKeep x i E m)
    (h200 : BytesAt m.dmem (r.off 168) (be32 i.toUInt32)) (hR : r.RegsS m)
    (h1384 : r.WordAt m 664 58) (h120 : r.WordAt m 88 (pos + 1).toUInt64)
    (hY8 : BytesAt m.dmem (r.off 1144) Y)
    (cont : ∀ m', r.StepIn x i E (Y.take 18) (pos + 1) m' →
      Eventually (step1 Host.exe) R ⟨m', if pos + 1 = 15 then r.pcAt b5Offset else r.pcAt b8Offset⟩) :
    Eventually (step1 Host.exe) R ⟨m, r.pcAt b36Offset⟩ := by
  have hwf := r.frame_wfS hpre hF.2.2.2 (fun _ ↦ 0) 0
  have hm := r.match_s36 hpre hF hS.1 hR h1384 (ret := 0)
  refine blk_c r hp b36_in_code (List.cons_ne_nil _ _) run_b36 hwf (fun _ h ↦ nomatch h) hm
    fun st hm1 hpc ↦ ?_
  have hk := Run.KeepsRange.of_blockS hpre hm1 hwf (by decide +kernel)
  have hF1 := Run.Frame.of_matchS r hpre hF hm1 hwf rfl (frameWrites_of_restOK (by decide +kernel))
  have hS1 := hS.of_keeps hx hE hk
  have h2001 : BytesAt st.data.dmem (r.off 168) (be32 i.toUInt32) :=
    r.bytesAt_keptS hpre hm1 hwf (by simp [length_be32_c]) h200 (by simp [length_be32_c]; decide +kernel)
  have hF2 : r.Funcs st.data := ⟨regIs_label_c hm1 rfl, regIs_label_c hm1 rfl, regIs_ptrS hm1 rfl⟩
  have p1 := fwLoad hm1 (o := 104) (o' := 1144) (n := 8) (by decide) (by decide +kernel)
    (bs := Y.take 8) (by simp [hY]) (by decide) (take_of_bytesAt_c hY8 8)
  have p2 := fwLoad hm1 (o := 112) (o' := 1152) (n := 8) (by decide) (by decide +kernel)
    (bs := (Y.drop 8).take 8) (by simp [hY]) (by decide) (by
      have := BytesAt.slice_c hY8 8 8
      rwa [Run.off_add] at this)
  have p3 := fwTrunc16 hm1 (o := 120) (o' := 1160) (by decide) (by decide +kernel)
    (bs := (Y.drop 16).take 8) (by simp [hY]) (by
      have := BytesAt.slice_c hY8 16 8
      rwa [Run.off_add] at this)
  have hV : BytesAt st.data.dmem (r.off 104) (Y.take 18) := by
    rw [← take18_c]
    exact BytesAt.cat_c p1 (BytesAt.cat_c p2 p3 (by simp [hY])) (by simp [hY])
  have h13 : Run.RegIs st.data .r13 (BitVec.ofNat 64 (pos + 1)) := by
    unfold Run.RegIs reg
    rw [hm1.regs .r13 _ rfl, loadWordS h120]
    rfl
  have hl : (Sym.load 0 88 8).eval (r.envS m) = BitVec.ofNat 64 (pos + 1) := by
    rw [loadWordS h120]
    rfl
  have hin : r.StepIn x i E (Y.take 18) (pos + 1) st.data :=
    ⟨hF1, hS1, h2001, hV, by simp [hY], h13, hF2⟩
  by_cases h3 : pos + 1 = 15
  · have hpc' : st.pc = r.pcAt b37Offset := by
      rw [pc_cond_c hpc]
      have : (SBool.not (.cmp .eq .W64 (.load 0 88 8) (.lit 15))).eval (r.envS m) = false := by
        show (!(CmpOp.apply .eq .W64 ((Sym.load 0 88 8).eval (r.envS m)) (BitVec.ofNat 64 15))) = _
        rw [hl]
        simp only [CmpOp.apply, low_W64]
        rw [beq_ofNat (by omega) (by decide)]
        simp [h3]
      rw [this]
      rfl
    refine pc_at_c hpc' ?_
    have hm39 := r.match_step hpre hF1 hS1.1 (m := st.data) (ret := 0) (k := stepRegs)
      ⟨hF2.1, hF2.2.1, known_ptrS hF2.2.2, trivial⟩
    refine blk_c r hp b37_in_code (List.cons_ne_nil _ _) run_b37 (r.frame_wfS hpre hF1.2.2.2 _ _)
      (fun _ h ↦ nomatch h) hm39 fun st2 hm2 hpc2 ↦ ?_
    have hk2 := Run.KeepsRange.of_blockS hpre hm2 (r.frame_wfS hpre hF1.2.2.2 _ _) (by decide +kernel)
    have hF3 := Run.Frame.of_matchS r hpre hF1 hm2 (r.frame_wfS hpre hF1.2.2.2 _ _) rfl
      (frameWrites_of_restOK (by decide +kernel))
    refine pc_at_c (hpc2.trans (labelAt_c r hp b5_in_code rfl)) ?_
    have := cont st2.data ⟨hF3, hS1.of_keeps hx hE hk2,
      r.bytesAt_keptS hpre hm2 (r.frame_wfS hpre hF1.2.2.2 _ _) (by simp [length_be32_c]) h2001
        (by simp [length_be32_c]; decide +kernel),
      r.bytesAt_keptS hpre hm2 (r.frame_wfS hpre hF1.2.2.2 _ _) (by simp [hY]) hV
        (by simp [hY]; decide +kernel),
      by simp [hY], regIs_reg_c hm2 rfl h13,
      ⟨regIs_label_c hm2 rfl, regIs_label_c hm2 rfl, regIs_ptrS hm2 rfl⟩⟩
    simpa [h3] using this
  · have hpc' : st.pc = r.pcAt b8Offset := by
      rw [pc_cond_c hpc]
      have : (SBool.not (.cmp .eq .W64 (.load 0 88 8) (.lit 15))).eval (r.envS m) = true := by
        show (!(CmpOp.apply .eq .W64 ((Sym.load 0 88 8).eval (r.envS m)) (BitVec.ofNat 64 15))) = _
        rw [hl]
        simp only [CmpOp.apply, low_W64]
        rw [beq_ofNat (by omega) (by decide)]
        simp [h3]
      rw [this]
      exact labelAt_c r hp b8_in_code rfl
    refine pc_at_c hpc' ?_
    simpa [h3] using cont st.data hin

end

end

end NativeRustcX64.WotsLeafProof
