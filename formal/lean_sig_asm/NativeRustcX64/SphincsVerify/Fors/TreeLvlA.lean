module

public import NativeRustcX64.SphincsVerify.Fors.TreeLeaf
public import NativeRustcX64.SphincsVerify.Fors.TreePair

/-!
# A level's head (x86-64)

From a level's head (`AtNode r c z`, `b38`): the node's address in the signature's image (the
first four directives), then the children's pair at `6752`, the node's address at `5816`, the
height at `840` and a `memset` of hasher A: `N1` at `b39` (**`node_head`**).
-/

namespace NativeRustcX64.SphincsVerifyProof.Fors.Tree

open NativeRustc NativeRustc.Sphincs NativeRustcX64.Sym LeanVM.Protocol.KeccakHash
open NativeRustcX64.Sphincs.SphincsVerify

@[expose] public section

/-- **The registers a level's hasher keeps**: R12 `memcpy`, R13 hasher A (`2000`), R15 its buffer
(`2200`). -/
structure LR [Labels] (r : Run) (m : MachineData) : Prop where
  r12 : Run.RegIs m .r12 (Labels.label "memcpy").toBitVec
  r13 : Run.RegIs m .r13 (r.off 2000)
  r15 : Run.RegIs m .r15 (r.off 2200)

theorem HR.lr [Labels] {r : Run} {m : MachineData} (h : HR r m) : LR r m := ⟨h.r12, h.r13, h.r15⟩

/-- **At `b39`**: hasher A zero, the level's data, the registers. -/
structure N1 [Labels] (r : Run) (c z : Nat) (m : MachineData) : Prop where
  frame : r.Frame m
  keep : Keep1 r c z m
  hz : z < 10
  regs : LR r m
  z344 : BytesAt m.dmem (r.off 2000) (List.replicate 344 0)

end

public section

variable [Host] {r : Run}

omit [Host] in
theorem b38_infix :
    (b38.take 4).IsInfixAt Sphincs.SphincsVerify.code b38Offset ∧
      (b38.drop 4).IsInfixAt Sphincs.SphincsVerify.code (b38Offset + (b38.take 4).length) := by
  have := b38_in_code
  rw [← List.take_append_drop 4 b38] at this
  exact this.append

omit [Host] in
/-- The node's address from the opening's and the height. -/
theorem eval_nodeAddr [Labels] (hpre : r.Pre) {c z : Nat} (hz : z < 10) (hc : c < 16) :
    BinOp.apply .add .W64 (r.off (8696 + 198 * c)) (BinOp.apply .mul .W64
      (BinOp.apply .add .W64 (BitVec.ofNat 64 z) (BinOp.apply .mul .W64 (BitVec.ofNat 64 z)
        (BitVec.ofNat 64 8))) (BitVec.ofNat 64 2)) = r.off (8696 + 198 * c + 18 * z) := by
  have hb := r.base_toNat hpre
  have h1 := r.off_toNat hpre (a := 8696 + 198 * c) (by omega)
  have h2 := r.off_toNat hpre (a := 8696 + 198 * c + 18 * z) (by omega)
  apply BitVec.eq_of_toNat_eq
  rw [h2]
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, h1]
  omega

omit [Host] in
/-- The signature's image pointer plus the index variable. -/
theorem eval_raxS [Labels] {r : Run} {m : MachineData} {ret : BitVec 64} {k : Nat} :
    raxS.eval (r.env m (fun _ ↦ BitVec.ofNat 64 k) ret) = r.off (8696 + k) := by
  show BinOp.apply .add .W64 (r.base + BitVec.ofInt 64 8696) (BitVec.ofNat 64 k) = _
  simp only [BinOp.apply, low_W64, ext_W64]
  show r.base + BitVec.ofInt 64 8696 + BitVec.ofNat 64 k = r.base + BitVec.ofNat 64 (8696 + k)
  rw [BitVec.add_assoc, BitVec.ofNat_add]
  congr 2

/-- **A level's head**: from `AtNode r c z` at `b38`, `N1 r c z` at `b39`. -/
theorem node_head (hp : Placed Sphincs.SphincsVerify.code r.k) (hc : Callees) (hpre : r.Pre)
    {c z : Nat} {m : MachineData} (h : AtNode r c z m) {R : MachineState → Prop}
    (cont : ∀ m', N1 r c z m' → Eventually (step1 Host.exe) R ⟨m', r.pc b39Offset⟩) :
    Eventually (step1 Host.exe) R ⟨m, r.pc b38Offset⟩ := by
  obtain ⟨hF, hK, hz, hR, h9, hcur⟩ := h
  have hc16 := hK.1.hc
  have hleaf := leafOf_lt r hc16
  have hlw := NativeRustc.length_wordBytes
  -- the node's address
  have hwf₀ := r.frame_wf hpre hF.2.2.2 (fun _ ↦ 0) 0
  refine blk r hp b38_infix.1 (by decide) run_b38a hwf₀ (fun _ h ↦ nomatch h)
    (match_frameS hpre hF (k := []) trivial trivial) fun st₁ hm₁ hpc₁ ↦ ?_
  have hk₁ : KeptBy r _ m st₁.data := keptBy_of_match hpre hm₁ hwf₀
  have hrax : Run.RegIs st₁.data .rax (r.off (8696 + 198 * c + 18 * z)) := by
    unfold Run.RegIs reg
    rw [hm₁.regs .rax _ rfl]
    show BinOp.apply .add .W64 ((r.env m (fun _ ↦ 0) 0).load 0 824 8) _ = _
    have e824 := env_load_word (env := r.env m (fun _ ↦ 0) 0) (r := r) rfl hK.2.p824
    rw [e824]
    show BinOp.apply .add .W64 _ (BinOp.apply .mul .W64 (BinOp.apply .add .W64 (m.regs.get64 .r9)
      (BinOp.apply .mul .W64 (m.regs.get64 .r9) (BitVec.ofNat 64 8))) (BitVec.ofNat 64 2)) = _
    rw [show m.regs.get64 .r9 = BitVec.ofNat 64 z from h9]
    exact eval_nodeAddr hpre hz hc16
  have e₁ : ∀ y, calleeSaved y = true → reg st₁.data y = reg m y :=
    six (P := fun y ↦ reg st₁.data y = reg m y) (regEq hm₁ rfl) (regEq hm₁ rfl) (regEq hm₁ rfl)
      (regEq hm₁ rfl) (regEq hm₁ rfl) (regEq hm₁ rfl)
  have hR₁ : HR r st₁.data := hR.of_eq e₁
  have hr9 := regIs_reg hm₁ rfl h9
  have hK₁ : Keep0 r c st₁.data := hK.of_kept hk₁ (by decide +kernel)
  have hcur₁ := hk₁ (o := 5168) (bs := forsUpTo r c z) (by rw [length_forsUpTo]; omega)
    (by rw [length_forsUpTo]; decide +kernel) hcur
  -- the rest of the first block
  have hF₁ : r.Frame st₁.data :=
    Run.Frame.of_match r hpre hF hm₁ hwf₀ rfl (frameWrites_of (keepOK0_keepOKB (by decide +kernel)))
  have hk : (198 * c + 18 * z) < 2 ^ 64 := by omega
  have hwf₁ := r.frame_wf hpre hF₁.2.2.2 (fun _ ↦ BitVec.ofNat 64 (198 * c + 18 * z))
    (r.pc b39Offset).toBitVec
  have hraxk : st₁.data.regs.get64 .rax = raxS.eval (r.env st₁.data (fun _ ↦ BitVec.ofNat 64 (198 * c + 18 * z))
      (r.pc b39Offset).toBitVec) := by
    rw [eval_raxS, ← Nat.add_assoc]
    exact hrax
  have hm₂ : Match (r.env st₁.data (fun _ ↦ BitVec.ofNat 64 (198 * c + 18 * z)) (r.pc b39Offset).toBitVec)
      (frameS [(.rax, raxS), (.r14, .label "memset")] [(.var 0, 3168), (.reg .r9, 10)]) st₁.data :=
    match_frameS hpre hF₁ ⟨hraxk, known_label hR₁.r14, trivial⟩
      ⟨by
        show (BitVec.ofNat 64 (198 * c + 18 * z)).toNat < 3168
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk]
        omega, by
        show (st₁.data.regs.get64 .r9).toNat < 10
        rw [show st₁.data.regs.get64 .r9 = BitVec.ofNat 64 z from hr9, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by simp [Width.bits]; omega)]
        exact hz, trivial⟩
  refine pc_at hpc₁ (blk r hp b38_infix.2 (by decide) run_b38b hwf₁ (fun _ _ ↦ rfl) hm₂ fun st₂ hm₃ hpc₂ ↦ ?_)
  have hAC : r.AtCall st₂.data := Run.AtCall.of_match r hpre hF₁ hm₃ hwf₁ rfl (by decide +kernel)
  have hk₂ : KeptBy r _ st₁.data st₂.data := keptBy_of_match hpre hm₃ hwf₁
  have hK₂ : Keep0 r c st₂.data := hK₁.of_kept hk₂ (by decide +kernel)
  have e₂ : ∀ y, calleeSaved y = true → reg st₂.data y = reg st₁.data y :=
    six (P := fun y ↦ reg st₂.data y = reg st₁.data y) (regEq hm₃ rfl) (regEq hm₃ rfl)
      ((regIs_label hm₃ rfl).trans hR₁.r14.symm) (regEq hm₃ rfl) (regEq hm₃ rfl) (regEq hm₃ rfl)
  -- the children's pair
  have hbit : bitC.eval (r.env st₁.data (fun _ ↦ BitVec.ofNat 64 (198 * c + 18 * z))
      (r.pc b39Offset).toBitVec) = !decide (leafOf r c >>> z &&& 1 = 0) :=
    bit_eval hz (env_load_word rfl hK₁.2.l832) hr9
  have hl18 := length_forsUpTo r c z
  have hpl := length_pathNode r hc16 hz
  have hYr : BytesAt st₁.data.dmem (r.off (8696 + (198 * c + 18 * z))) (pathNode r c z) := by
    rw [← Nat.add_assoc]; exact Inputs.pathNode hK₁.1.inputs hc16 hz
  have h16 := BytesAt.slice hcur₁ 16 2
  rw [Run.off_add, List.take_of_length_le (by simp [hl18])] at h16
  have hq := fun d n (hd : d + n ≤ 18) (hn : n ≤ 8) ↦ bytes_curLoad (env := r.env st₁.data
    (fun _ ↦ BitVec.ofNat 64 (198 * c + 18 * z)) (r.pc b39Offset).toBitVec) (X := forsUpTo r c z)
    hcur₁ (d := d) (n := n) (by rw [hl18]; exact hd) hn
  have hp := fun d n (hd : d + n ≤ 18) (hn : n ≤ 8) ↦ bytes_pathLoad (env := r.env st₁.data
    (fun _ ↦ BitVec.ofNat 64 (198 * c + 18 * z)) (r.pc b39Offset).toBitVec) (k := 198 * c + 18 * z)
    rfl hk hYr (d := d) (n := n) (by rw [hpl]; exact hd) hn
  have eu3 : (List.range 2).map (byteOf ((Sym.un (.bytes 0 2) .W64 (.un .trunc .W16 (.un (.zext .W16) .W32
      (.load 0 5184 2)))).eval (r.env st₁.data (fun _ ↦ BitVec.ofNat 64 (198 * c + 18 * z))
      (r.pc b39Offset).toBitVec))) = (forsUpTo r c z).drop 16 :=
    bytes_load2b (by simp [hl18]) h16
  have ev3 : (List.range 2).map (byteOf ((Sym.loadx 0 8712 (.var 0) 2).eval (r.env st₁.data
      (fun _ ↦ BitVec.ofNat 64 (198 * c + 18 * z)) (r.pc b39Offset).toBitVec))) = (pathNode r c z).drop 16 := by
    have := hp 16 2 (by omega) (by omega)
    rwa [List.take_of_length_le (by simp [hpl])] at this
  have pA := sel18 hm₃ (b := r.base) (sz := 14400) (o := 6752) rfl (by decide) (c := .not bitC)
    (t := decide (leafOf r c >>> z &&& 1 = 0)) (by simp only [SBool.eval]; rw [hbit]; simp)
    (u1 := .load 0 5168 8) (u2 := .load 0 5176 8)
    (u3 := .un (.bytes 0 2) .W64 (.un .trunc .W16 (.un (.zext .W16) .W32 (.load 0 5184 2))))
    (v1 := .loadx 0 8696 (.var 0) 8) (v2 := .loadx 0 8704 (.var 0) 8) (v3 := .loadx 0 8712 (.var 0) 2)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hl18 hpl
    (hq 0 8 (by omega) (by omega)) (hq 8 8 (by omega) (by omega)) eu3
    (hp 0 8 (by omega) (by omega)) (hp 8 8 (by omega) (by omega)) ev3
  have pB := sel18 hm₃ (b := r.base) (sz := 14400) (o := 6770) rfl (by decide) (c := bitC)
    (t := !decide (leafOf r c >>> z &&& 1 = 0)) hbit
    (u1 := .load 0 5168 8) (u2 := .load 0 5176 8)
    (u3 := .un (.bytes 0 2) .W64 (.un .trunc .W16 (.un (.zext .W16) .W32 (.load 0 5184 2))))
    (v1 := .loadx 0 8696 (.var 0) 8) (v2 := .loadx 0 8704 (.var 0) 8) (v3 := .loadx 0 8712 (.var 0) 2)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hl18 hpl
    (hq 0 8 (by omega) (by omega)) (hq 8 8 (by omega) (by omega)) eu3
    (hp 0 8 (by omega) (by omega)) (hp 8 8 (by omega) (by omega)) ev3
  have pair : BytesAt st₂.data.dmem (r.off 6752) (childrenOf r c z) := by
    unfold childrenOf
    by_cases hb : leafOf r c >>> z &&& 1 = 0
    · simp only [hb, decide_true, ite_true, Bool.not_true, Bool.false_eq_true, ite_false] at pA pB ⊢
      exact BytesAt.cat (r := r) (o := 6752) (o' := 6770) pA pB (by simp [hl18])
    · simp only [hb, decide_false, Bool.not_false, ite_true, ite_false, Bool.false_eq_true] at pA pB ⊢
      exact BytesAt.cat (r := r) (o := 6752) (o' := 6770) pA pB (by simp [hpl])
  -- the node's address and the height
  have w840 : r.WordAt st₂.data 840 z.toUInt64 := by
    have := bytesAt_reg8 hm₃ (o := 840) (y := .r9) (by decide) (by decide +kernel)
    rw [show reg st₁.data .r9 = BitVec.ofNat 64 z from hr9] at this
    exact this
  have hr9' : st₁.data.regs.get64 .r9 = BitVec.ofNat 64 z := hr9
  have hl784 : (r.env st₁.data (fun _ ↦ BitVec.ofNat 64 (198 * c + 18 * z)) (r.pc b39Offset).toBitVec).load 0 784 8
      = BitVec.ofNat 64 c := env_load_word rfl hK₁.2.c784
  have hl832 : (r.env st₁.data (fun _ ↦ BitVec.ofNat 64 (198 * c + 18 * z)) (r.pc b39Offset).toBitVec).load 0 832 8
      = BitVec.ofNat 64 (leafOf r c) := env_load_word rfl hK₁.2.l832
  have adr : BytesAt st₂.data.dmem (r.off 5816) (nodeAdrsOf r c z) := by
    unfold nodeAdrsOf
    rw [nodeAdrs_eq']
    have a0 := bytesAt_lit hm₃ (o := 5816) (n := 1) (v := 0) (by decide) (by decide +kernel) bytes_zero1
    have a1 := bytesAt_reg8 hm₃ (o := 5817) (y := .rbx) (by decide) (by decide +kernel)
    rw [hR₁.rbx] at a1
    have a2 := bytesAt_lit hm₃ (o := 5825) (n := 1) (v := 3) (by decide) (by decide +kernel) bytes_three1
    have a3 := bytesAt_trunc4 hm₃ (o := 5826) (y := .rbp) (by decide) (by decide +kernel) hR₁.rbp rfl
    have a4 := frame_write_val (r := r) hm₃ rfl (o := 5830) (n := 4)
      (v := .un .trunc .W32 (.un .bswap .W32 (.un .trunc .W32 (.bin .add .W64 (.reg .r9) (.lit 1)))))
      (by decide) (by decide +kernel)
    have e4 : Sym.eval (r.env st₁.data (fun _ ↦ BitVec.ofNat 64 (198 * c + 18 * z)) (r.pc b39Offset).toBitVec)
        (.un .trunc .W32 (.un .bswap .W32 (.un .trunc .W32 (.bin .add .W64 (.reg .r9) (.lit 1))))) =
        UnOp.apply .trunc .W32 (UnOp.apply .bswap .W32 (UnOp.apply .trunc .W32
          (BinOp.apply .add .W64 (BitVec.ofNat 64 z) (BitVec.ofNat 64 1)))) := by
      show UnOp.apply .trunc .W32 (UnOp.apply .bswap .W32 (UnOp.apply .trunc .W32
          (BinOp.apply .add .W64 (st₁.data.regs.get64 .r9) (BitVec.ofNat 64 1)))) = _
      rw [hr9']
    rw [e4, bytes_height] at a4
    have a5 := frame_write_val (r := r) hm₃ rfl (o := 5834) (n := 4)
      (v := .un .trunc .W32 (.un .bswap .W32 (.bin .or .W32 (.bin .shl .W32 (.load 0 784 8)
        (.bin .merge .W8 (.bin .merge .W8 (.un .trunc .W32 (.reg .r9)) (.lit 9))
          (.bin .sub .W8 (.bin .merge .W8 (.un .trunc .W32 (.reg .r9)) (.lit 9)) (.reg .r9))))
        (.bin .shr .W64 (.bin .shr .W64 (.load 0 832 8) (.un .trunc .W32 (.reg .r9))) (.lit 1)))))
      (by decide) (by decide +kernel)
    have e5 : Sym.eval (r.env st₁.data (fun _ ↦ BitVec.ofNat 64 (198 * c + 18 * z)) (r.pc b39Offset).toBitVec)
        (.un .trunc .W32 (.un .bswap .W32 (.bin .or .W32 (.bin .shl .W32 (.load 0 784 8)
        (.bin .merge .W8 (.bin .merge .W8 (.un .trunc .W32 (.reg .r9)) (.lit 9))
          (.bin .sub .W8 (.bin .merge .W8 (.un .trunc .W32 (.reg .r9)) (.lit 9)) (.reg .r9))))
        (.bin .shr .W64 (.bin .shr .W64 (.load 0 832 8) (.un .trunc .W32 (.reg .r9))) (.lit 1))))) =
        UnOp.apply .trunc .W32 (UnOp.apply .bswap .W32 (BinOp.apply .or .W32 (BinOp.apply .shl .W32
          (BitVec.ofNat 64 c) (clW (UnOp.apply .trunc .W32 (BitVec.ofNat 64 z)) z))
          (BinOp.apply .shr .W64 (BinOp.apply .shr .W64 (BitVec.ofNat 64 (leafOf r c))
            (UnOp.apply .trunc .W32 (BitVec.ofNat 64 z))) (BitVec.ofNat 64 1)))) := by
      show UnOp.apply .trunc .W32 (UnOp.apply .bswap .W32 (BinOp.apply .or .W32 (BinOp.apply .shl .W32
        ((r.env st₁.data (fun _ ↦ BitVec.ofNat 64 (198 * c + 18 * z)) (r.pc b39Offset).toBitVec).load 0 784 8)
        (BinOp.apply .merge .W8 (BinOp.apply .merge .W8 (UnOp.apply .trunc .W32 (st₁.data.regs.get64 .r9))
          (BitVec.ofNat 64 9)) (BinOp.apply .sub .W8 (BinOp.apply .merge .W8
            (UnOp.apply .trunc .W32 (st₁.data.regs.get64 .r9)) (BitVec.ofNat 64 9)) (st₁.data.regs.get64 .r9))))
        (BinOp.apply .shr .W64 (BinOp.apply .shr .W64 ((r.env st₁.data
          (fun _ ↦ BitVec.ofNat 64 (198 * c + 18 * z)) (r.pc b39Offset).toBitVec).load 0 832 8)
          (UnOp.apply .trunc .W32 (st₁.data.regs.get64 .r9))) (BitVec.ofNat 64 1)))) = _
      rw [hl784, hl832, hr9']
      rfl
    rw [e5, bytes_nodeIndex _ hc16 hz hleaf] at a5
    exact BytesAt.adrs a0 a1 a2 a3 a4 a5
  have hK₂' : Keep1 r c z st₂.data := ⟨hK₂, adr, pair, w840⟩
  refine memset_then hpre hc (Keep1.callClosed c z hz) hpc₂ hAC hK₂' (a := 2000) (n := 344)
    (regIs_via hm₃ rfl hR₁.r13) (toNat_of_lit hm₃ rfl (by decide)) (toNat_of_lit hm₃ rfl (by decide))
    (by decide) fun m₂ hF₂ hK₂'' hS₂ hkc₂ hz₂ ↦ ?_
  have gR := (hR₁.of_eq e₂).of_eq fun y hy ↦ hS₂.1 y hy
  exact cont _ ⟨hF₂, hK₂'', hz, gR.lr, hz₂⟩

end

end NativeRustcX64.SphincsVerifyProof.Fors.Tree
