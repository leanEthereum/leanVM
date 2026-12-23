module

public import NativeRustcX64.SphincsVerify.Fors.TreeLeaf
public import NativeRustcX64.SphincsVerify.Fors.TreePair

/-!
# A level's head (x86-64)

From a level's head (`AtNode r c z`, `b40`): the node's address in the signature's image (the
first four directives), then the children's pair at `14488`, the node's address at `168`, the
height at `160` and a `memset` of hasher A: `N1` at `b41` (**`node_head`**).
-/

namespace NativeRustcX64.SphincsVerifyProof.Fors.Tree

open NativeRustc NativeRustc.Sphincs NativeRustcX64.Sym LeanVM.Protocol.KeccakHash
open NativeRustcX64.Sphincs.SphincsVerify

@[expose] public section

/-- **The registers a level's hasher keeps**: R15 `memcpy`, R12 hasher A (`9944`), RBX its buffer
(`10144`). -/
structure LR [Labels] (r : Run) (m : MachineData) : Prop where
  r15 : Run.RegIs m .r15 (Labels.label "memcpy").toBitVec
  r12 : Run.RegIs m .r12 (r.off 9944)
  rbx : Run.RegIs m .rbx (r.off 10144)

theorem HRx.lr [Labels] {r : Run} {c : Nat} {m : MachineData} (h : HR r c m) : LR r m :=
  ⟨h.r15, h.r12, h.rbx⟩

/-- **At `b41`**: hasher A zero, the level's data, the registers. -/
structure N1 [Labels] (r : Run) (c z : Nat) (m : MachineData) : Prop where
  frame : r.Frame m
  keep : Keep1 r c z m
  hz : z < 10
  regs : LR r m
  z344 : BytesAt m.dmem (r.off 9944) (List.replicate 344 0)

end

public section

variable [Host] {r : Run}

omit [Host] in
theorem b40_infix :
    (b40.take 4).IsInfixAt Sphincs.SphincsVerify.code b40Offset ∧
      (b40.drop 4).IsInfixAt Sphincs.SphincsVerify.code (b40Offset + (b40.take 4).length) := by
  have := b40_in_code
  rw [← List.take_append_drop 4 b40] at this
  exact this.append

omit [Host] in
/-- The node's address from the opening's and the height. -/
theorem eval_nodeAddr [Labels] (hpre : r.Pre) {c z : Nat} (hz : z < 10) (hc : c < 17) :
    BinOp.apply .add .W64 (r.off (2188 + 220 * c)) (BinOp.apply .mul .W64
      (BinOp.apply .add .W64 (BitVec.ofNat 64 z) (BinOp.apply .mul .W64 (BitVec.ofNat 64 z)
        (BitVec.ofNat 64 4))) (BitVec.ofNat 64 4)) = r.off (2188 + 220 * c + 20 * z) := by
  have hb := r.base_toNat hpre
  have h1 := r.off_toNat hpre (a := 2188 + 220 * c) (by omega)
  have h2 := r.off_toNat hpre (a := 2188 + 220 * c + 20 * z) (by omega)
  apply BitVec.eq_of_toNat_eq
  rw [h2]
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, h1]
  omega

omit [Host] in
/-- The signature's image pointer plus the index variable. -/
theorem eval_raxS [Labels] {r : Run} {m : MachineData} {ret : BitVec 64} {k : Nat} :
    raxS.eval (r.env m (fun _ ↦ BitVec.ofNat 64 k) ret) = r.off (2188 + k) := by
  show BinOp.apply .add .W64 (r.base + BitVec.ofInt 64 2188) (BitVec.ofNat 64 k) = _
  simp only [BinOp.apply, low_W64, ext_W64]
  show r.base + BitVec.ofInt 64 2188 + BitVec.ofNat 64 k = r.base + BitVec.ofNat 64 (2188 + k)
  rw [BitVec.add_assoc, BitVec.ofNat_add]
  congr 2

/-- **A level's head**: from `AtNode r c z` at `b40`, `N1 r c z` at `b41`. -/
theorem node_head (hp : Placed Sphincs.SphincsVerify.code r.k) (hc : Callees) (hpre : r.Pre)
    {c z : Nat} {m : MachineData} (h : AtNode r c z m) {R : MachineState → Prop}
    (cont : ∀ m', N1 r c z m' → Eventually (step1 Host.exe) R ⟨m', r.pc b41Offset⟩) :
    Eventually (step1 Host.exe) R ⟨m, r.pc b40Offset⟩ := by
  obtain ⟨hF, hK, hz, hc136, hR, hr10, h9, hcur⟩ := h
  have hc16 := hK.1.hc
  have hleaf := leafOf_lt r hc16
  have hlw := NativeRustc.length_wordBytes
  -- the node's address
  have hwf₀ := r.frame_wf hpre hF.2.2.2 (fun _ ↦ 0) 0
  refine blk r hp b40_infix.1 (by native_decide) run_b40a hwf₀ (fun _ h ↦ nomatch h)
    (match_frameS hpre hF (k := []) trivial trivial) fun st₁ hm₁ hpc₁ ↦ ?_
  have hk₁ : KeptBy r _ m st₁.data := keptBy_of_match hpre hm₁ hwf₀
  have hrax : Run.RegIs st₁.data .rax (r.off (2188 + 220 * c + 20 * z)) := by
    unfold Run.RegIs reg
    rw [hm₁.regs .rax _ rfl]
    show BinOp.apply .add .W64 ((r.env m (fun _ ↦ 0) 0).load 0 144 8) _ = _
    have e168 := env_load_word (env := r.env m (fun _ ↦ 0) 0) (r := r) rfl hK.2.p144
    rw [e168]
    show BinOp.apply .add .W64 _ (BinOp.apply .mul .W64 (BinOp.apply .add .W64 (m.regs.get64 .r9)
      (BinOp.apply .mul .W64 (m.regs.get64 .r9) (BitVec.ofNat 64 4))) (BitVec.ofNat 64 4)) = _
    rw [show m.regs.get64 .r9 = BitVec.ofNat 64 z from h9]
    exact eval_nodeAddr hpre hz hc16
  have e₁ : ∀ y, calleeSaved y = true → reg st₁.data y = reg m y :=
    six (P := fun y ↦ reg st₁.data y = reg m y) (regEq hm₁ rfl) (regEq hm₁ rfl) (regEq hm₁ rfl)
      (regEq hm₁ rfl) (regEq hm₁ rfl) (regEq hm₁ rfl)
  have hR₁ : HR r c st₁.data := hR.of_eq e₁
  have hr9 := regIs_reg hm₁ rfl h9
  have hK₁ : Keep0 r c st₁.data := hK.of_kept hk₁ (by native_decide)
  have hcur₁ := hk₁ (o := 13688) (bs := forsUpTo r c z) (by rw [length_forsUpTo]; omega)
    (by rw [length_forsUpTo]; native_decide) hcur
  -- the rest of the first block
  have hF₁ : r.Frame st₁.data :=
    Run.Frame.of_match r hpre hF hm₁ hwf₀ rfl (frameWrites_of (keepOK0_keepOKB (by native_decide)))
  have hk : (220 * c + 20 * z) < 2 ^ 64 := by omega
  have hwf₁ := r.frame_wf hpre hF₁.2.2.2 (fun _ ↦ BitVec.ofNat 64 (220 * c + 20 * z))
    (r.pc b41Offset).toBitVec
  have hraxk : st₁.data.regs.get64 .rax = raxS.eval (r.env st₁.data (fun _ ↦ BitVec.ofNat 64 (220 * c + 20 * z))
      (r.pc b41Offset).toBitVec) := by
    rw [eval_raxS, ← Nat.add_assoc]
    exact hrax
  have hm₂ : Match (r.env st₁.data (fun _ ↦ BitVec.ofNat 64 (220 * c + 20 * z)) (r.pc b41Offset).toBitVec)
      (frameS [(.rax, raxS), (.rbp, .label "memset")] [(.var 0, 3740), (.reg .r9, 10)]) st₁.data :=
    match_frameS hpre hF₁ ⟨hraxk, known_label hR₁.rbp, trivial⟩
      ⟨by
        show (BitVec.ofNat 64 (220 * c + 20 * z)).toNat < 3740
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk]
        omega, by
        show (st₁.data.regs.get64 .r9).toNat < 10
        rw [show st₁.data.regs.get64 .r9 = BitVec.ofNat 64 z from hr9, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by simp [Width.bits]; omega)]
        exact hz, trivial⟩
  refine pc_at hpc₁ (blk r hp b40_infix.2 (by native_decide) run_b40b hwf₁ (fun _ _ ↦ rfl) hm₂ fun st₂ hm₃ hpc₂ ↦ ?_)
  have hAC : r.AtCall st₂.data := Run.AtCall.of_match r hpre hF₁ hm₃ hwf₁ rfl (by native_decide)
  have hk₂ : KeptBy r _ st₁.data st₂.data := keptBy_of_match hpre hm₃ hwf₁
  have hK₂ : Keep0 r c st₂.data := hK₁.of_kept hk₂ (by native_decide)
  have e₂ : ∀ y, calleeSaved y = true → reg st₂.data y = reg st₁.data y :=
    six (P := fun y ↦ reg st₂.data y = reg st₁.data y) (regEq hm₃ rfl) (regEq hm₃ rfl)
      (regEq hm₃ rfl) (regEq hm₃ rfl) (regEq hm₃ rfl) ((regIs_label hm₃ rfl).trans hR₁.rbp.symm)
  -- the children's pair
  have hbit : bitC.eval (r.env st₁.data (fun _ ↦ BitVec.ofNat 64 (220 * c + 20 * z))
      (r.pc b41Offset).toBitVec) = !decide (leafOf r c >>> z &&& 1 = 0) :=
    bit_eval hz (env_load_word rfl hK₁.2.l152) hr9
  have hl18 := length_forsUpTo r c z
  have hpl := length_pathNode r hc16 hz
  have hYr : BytesAt st₁.data.dmem (r.off (2188 + (220 * c + 20 * z))) (pathNode r c z) := by
    rw [← Nat.add_assoc]; exact Inputs.pathNode hK₁.1.inputs hc16 hz
  have hq := fun d n (hd : d + n ≤ 20) (hn : n ≤ 8) ↦ bytes_curLoad (env := r.env st₁.data
    (fun _ ↦ BitVec.ofNat 64 (220 * c + 20 * z)) (r.pc b41Offset).toBitVec) (X := forsUpTo r c z)
    hcur₁ (d := d) (n := n) (by rw [hl18]; exact hd) hn
  have hp := fun d n (hd : d + n ≤ 20) (hn : n ≤ 8) ↦ bytes_pathLoad (env := r.env st₁.data
    (fun _ ↦ BitVec.ofNat 64 (220 * c + 20 * z)) (r.pc b41Offset).toBitVec) (k := 220 * c + 20 * z)
    rfl hk hYr (d := d) (n := n) (by rw [hpl]; exact hd) hn
  have eu3 : (List.range 4).map (byteOf ((Sym.load 0 13704 4).eval (r.env st₁.data
      (fun _ ↦ BitVec.ofNat 64 (220 * c + 20 * z)) (r.pc b41Offset).toBitVec))) = (forsUpTo r c z).drop 16 := by
    have := hq 16 4 (by omega) (by omega)
    rwa [List.take_of_length_le (by simp [hl18])] at this
  have ev3 : (List.range 4).map (byteOf ((Sym.loadx 0 2204 (.var 0) 4).eval (r.env st₁.data
      (fun _ ↦ BitVec.ofNat 64 (220 * c + 20 * z)) (r.pc b41Offset).toBitVec))) = (pathNode r c z).drop 16 := by
    have := hp 16 4 (by omega) (by omega)
    rwa [List.take_of_length_le (by simp [hpl])] at this
  have pA := sel20 hm₃ (b := r.base) (sz := 16944) (o := 14488) rfl (by native_decide) (c := .not bitC)
    (t := decide (leafOf r c >>> z &&& 1 = 0)) (by simp only [SBool.eval]; rw [hbit]; simp)
    (u1 := .load 0 13688 8) (u2 := .load 0 13696 8)
    (u3 := .load 0 13704 4)
    (v1 := .loadx 0 2188 (.var 0) 8) (v2 := .loadx 0 2196 (.var 0) 8) (v3 := .loadx 0 2204 (.var 0) 4)
    (by native_decide) (by native_decide) (by native_decide) hl18 hpl
    (hq 0 8 (by omega) (by omega)) (hq 8 8 (by omega) (by omega)) eu3
    (hp 0 8 (by omega) (by omega)) (hp 8 8 (by omega) (by omega)) ev3
  have pB := sel20 hm₃ (b := r.base) (sz := 16944) (o := 14508) rfl (by native_decide) (c := bitC)
    (t := !decide (leafOf r c >>> z &&& 1 = 0)) hbit
    (u1 := .load 0 13688 8) (u2 := .load 0 13696 8)
    (u3 := .load 0 13704 4)
    (v1 := .loadx 0 2188 (.var 0) 8) (v2 := .loadx 0 2196 (.var 0) 8) (v3 := .loadx 0 2204 (.var 0) 4)
    (by native_decide) (by native_decide) (by native_decide) hl18 hpl
    (hq 0 8 (by omega) (by omega)) (hq 8 8 (by omega) (by omega)) eu3
    (hp 0 8 (by omega) (by omega)) (hp 8 8 (by omega) (by omega)) ev3
  have pair : BytesAt st₂.data.dmem (r.off 14488) (childrenOf r c z) := by
    unfold childrenOf
    by_cases hb : leafOf r c >>> z &&& 1 = 0
    · simp only [hb, decide_true, ite_true, Bool.not_true, Bool.false_eq_true, ite_false] at pA pB ⊢
      exact BytesAt.cat (r := r) (o := 14488) (o' := 14508) pA pB (by simp [hl18])
    · simp only [hb, decide_false, Bool.not_false, ite_true, ite_false, Bool.false_eq_true] at pA pB ⊢
      exact BytesAt.cat (r := r) (o := 14488) (o' := 14508) pA pB (by simp [hpl])
  -- the node's address and the height
  have w160 : r.WordAt st₂.data 160 z.toUInt64 := by
    have := bytesAt_reg8 hm₃ (o := 160) (y := .r9) (by native_decide) (by native_decide)
    rw [show reg st₁.data .r9 = BitVec.ofNat 64 z from hr9] at this
    exact this
  have hr9' : st₁.data.regs.get64 .r9 = BitVec.ofNat 64 z := hr9
  have hr13 : st₁.data.regs.get64 .r13 = BitVec.ofNat 64 c := hR₁.r13
  have hl832 : (r.env st₁.data (fun _ ↦ BitVec.ofNat 64 (220 * c + 20 * z)) (r.pc b41Offset).toBitVec).load 0 152 8
      = BitVec.ofNat 64 (leafOf r c) := env_load_word rfl hK₁.2.l152
  have adr : BytesAt st₂.data.dmem (r.off 168) (nodeAdrsOf r c z) := by
    unfold nodeAdrsOf
    rw [nodeAdrs_eq']
    have a0 := bytesAt_lit hm₃ (o := 168) (n := 1) (v := 0) (by native_decide) (by native_decide) bytes_zero1
    have a1 := bytesAt_reg8 hm₃ (o := 169) (y := .r14) (by native_decide) (by native_decide)
    rw [hR₁.r14] at a1
    have a2 := bytesAt_lit hm₃ (o := 177) (n := 1) (v := 3) (by native_decide) (by native_decide) bytes_three1
    have a3 := bytesAt_trunc4 hm₃ (o := 178) (y := .r10) (by native_decide) (by native_decide)
      (by rw [regEq hm₁ rfl]; exact hr10) rfl
    have a4 := frame_write_val (r := r) hm₃ rfl (o := 182) (n := 4)
      (v := .un .trunc .W32 (.un .bswap .W32 (.un .trunc .W32 (.bin .add .W64 (.reg .r9) (.lit 1)))))
      (by native_decide) (by native_decide)
    have e4 : Sym.eval (r.env st₁.data (fun _ ↦ BitVec.ofNat 64 (220 * c + 20 * z)) (r.pc b41Offset).toBitVec)
        (.un .trunc .W32 (.un .bswap .W32 (.un .trunc .W32 (.bin .add .W64 (.reg .r9) (.lit 1))))) =
        UnOp.apply .trunc .W32 (UnOp.apply .bswap .W32 (UnOp.apply .trunc .W32
          (BinOp.apply .add .W64 (BitVec.ofNat 64 z) (BitVec.ofNat 64 1)))) := by
      show UnOp.apply .trunc .W32 (UnOp.apply .bswap .W32 (UnOp.apply .trunc .W32
          (BinOp.apply .add .W64 (st₁.data.regs.get64 .r9) (BitVec.ofNat 64 1)))) = _
      rw [hr9']
    rw [e4, bytes_height] at a4
    have a5 := frame_write_val (r := r) hm₃ rfl (o := 186) (n := 4)
      (v := .un .trunc .W32 (.un .bswap .W32 (.bin .or .W32 (.bin .shl .W32 (.un .trunc .W32 (.reg .r13))
        (.bin .merge .W8 (.bin .merge .W8 (.un .trunc .W32 (.reg .r9)) (.lit 9))
          (.bin .sub .W8 (.bin .merge .W8 (.un .trunc .W32 (.reg .r9)) (.lit 9)) (.reg .r9))))
        (.bin .shr .W64 (.bin .shr .W64 (.load 0 152 8) (.un .trunc .W32 (.reg .r9))) (.lit 1)))))
      (by native_decide) (by native_decide)
    have e5 : Sym.eval (r.env st₁.data (fun _ ↦ BitVec.ofNat 64 (220 * c + 20 * z)) (r.pc b41Offset).toBitVec)
        (.un .trunc .W32 (.un .bswap .W32 (.bin .or .W32 (.bin .shl .W32 (.un .trunc .W32 (.reg .r13))
        (.bin .merge .W8 (.bin .merge .W8 (.un .trunc .W32 (.reg .r9)) (.lit 9))
          (.bin .sub .W8 (.bin .merge .W8 (.un .trunc .W32 (.reg .r9)) (.lit 9)) (.reg .r9))))
        (.bin .shr .W64 (.bin .shr .W64 (.load 0 152 8) (.un .trunc .W32 (.reg .r9))) (.lit 1))))) =
        UnOp.apply .trunc .W32 (UnOp.apply .bswap .W32 (BinOp.apply .or .W32 (BinOp.apply .shl .W32
          (UnOp.apply .trunc .W32 (BitVec.ofNat 64 c)) (clW (UnOp.apply .trunc .W32 (BitVec.ofNat 64 z)) z))
          (BinOp.apply .shr .W64 (BinOp.apply .shr .W64 (BitVec.ofNat 64 (leafOf r c))
            (UnOp.apply .trunc .W32 (BitVec.ofNat 64 z))) (BitVec.ofNat 64 1)))) := by
      show UnOp.apply .trunc .W32 (UnOp.apply .bswap .W32 (BinOp.apply .or .W32 (BinOp.apply .shl .W32
        (UnOp.apply .trunc .W32 (st₁.data.regs.get64 .r13))
        (BinOp.apply .merge .W8 (BinOp.apply .merge .W8 (UnOp.apply .trunc .W32 (st₁.data.regs.get64 .r9))
          (BitVec.ofNat 64 9)) (BinOp.apply .sub .W8 (BinOp.apply .merge .W8
            (UnOp.apply .trunc .W32 (st₁.data.regs.get64 .r9)) (BitVec.ofNat 64 9)) (st₁.data.regs.get64 .r9))))
        (BinOp.apply .shr .W64 (BinOp.apply .shr .W64 ((r.env st₁.data
          (fun _ ↦ BitVec.ofNat 64 (220 * c + 20 * z)) (r.pc b41Offset).toBitVec).load 0 152 8)
          (UnOp.apply .trunc .W32 (st₁.data.regs.get64 .r9))) (BitVec.ofNat 64 1)))) = _
      rw [hl832, hr13, hr9']
      rfl
    rw [e5, bytes_nodeIndex _ hc16 hz hleaf] at a5
    exact BytesAt.adrs a0 a1 a2 a3 a4 a5
  have hc136₂ : r.WordAt st₂.data 136 c.toUInt64 :=
    hk₂ (o := 136) (bs := wordBytes c.toUInt64) (by rw [hlw]; omega) (by rw [hlw]; native_decide)
      (hk₁ (by rw [hlw]; omega) (by rw [hlw]; native_decide) hc136)
  have hK₂' : Keep1 r c z st₂.data := ⟨hK₂, hc136₂, adr, pair, w160⟩
  refine memset_then hpre hc (Keep1.callClosed c z hz) hpc₂ hAC hK₂' (a := 9944) (n := 344)
    (regIs_via hm₃ rfl hR₁.r12) (toNat_of_lit hm₃ rfl (by native_decide)) (toNat_of_lit hm₃ rfl (by native_decide))
    (by native_decide) fun m₂ hF₂ hK₂'' hS₂ hkc₂ hz₂ ↦ ?_
  have gR := (hR₁.of_eq e₂).of_eq fun y hy ↦ hS₂.1 y hy
  exact cont _ ⟨hF₂, hK₂'', hz, gR.lr, hz₂⟩

end

end NativeRustcX64.SphincsVerifyProof.Fors.Tree
