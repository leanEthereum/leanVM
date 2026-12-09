module

public import NativeRustcX64.SphincsVerify.Fors.TreeLeaf
public import NativeRustcX64.SphincsVerify.Fors.TreePair

/-!
# A level's head (x86-64)

From a level's head (`AtNode r c z`, `b50`): the node's address in the signature's image (the
first four directives), then the children's pair at `13208`, the node's address at `11912`, the
height at `200` and a `memset` of hasher A: `N1` at `b51` (**`node_head`**).
-/

namespace NativeRustcX64.SphincsVerifyProof.Fors.Tree

open NativeRustc NativeRustc.Sphincs NativeRustcX64.Sym LeanVM.Protocol.KeccakHash
open NativeRustcX64.Sphincs.SphincsVerify

@[expose] public section

/-- **At `b51`**: hasher A zero, the level's data, the registers. -/
structure N1 [Labels] (r : Run) (c z : Nat) (m : MachineData) : Prop where
  frame : r.Frame m
  keep : Keep2 r c z m
  hz : z < 10
  r15 : Run.RegIs m .r15 (r.off 3272)
  rbx : Run.RegIs m .rbx (r.off 3472)
  r14 : Run.RegIs m .r14 (Labels.label "memcpy").toBitVec
  z344 : BytesAt m.dmem (r.off 3272) (List.replicate 344 0)

end

public section

variable [Host] {r : Run}

omit [Host] in
theorem b50_infix :
    (b50.take 4).IsInfixAt Sphincs.SphincsVerify.code b50Offset ∧
      (b50.drop 4).IsInfixAt Sphincs.SphincsVerify.code (b50Offset + (b50.take 4).length) := by
  have := b50_in_code
  rw [← List.take_append_drop 4 b50] at this
  exact this.append

omit [Host] in
/-- The node's address from the opening's and the height. -/
theorem eval_nodeAddr [Labels] (hpre : r.Pre) {c z : Nat} (hz : z < 10) (hc : c < 28) :
    BinOp.apply .add .W64 (r.off (14508 + 198 * c)) (BinOp.apply .mul .W64
      (BinOp.apply .add .W64 (BitVec.ofNat 64 z) (BinOp.apply .mul .W64 (BitVec.ofNat 64 z)
        (BitVec.ofNat 64 8))) (BitVec.ofNat 64 2)) = r.off (14508 + 198 * c + 18 * z) := by
  have hb := r.base_toNat hpre
  have h1 := r.off_toNat hpre (a := 14508 + 198 * c) (by omega)
  have h2 := r.off_toNat hpre (a := 14508 + 198 * c + 18 * z) (by omega)
  apply BitVec.eq_of_toNat_eq
  rw [h2]
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, h1]
  omega

omit [Host] in
/-- The signature's image pointer plus the index variable. -/
theorem eval_raxS [Labels] {r : Run} {m : MachineData} {ret : BitVec 64} {k : Nat} :
    raxS.eval (r.env m (fun _ ↦ BitVec.ofNat 64 k) ret) = r.off (14508 + k) := by
  show BinOp.apply .add .W64 (r.base + BitVec.ofInt 64 14508) (BitVec.ofNat 64 k) = _
  simp only [BinOp.apply, low_W64, ext_W64]
  show r.base + BitVec.ofInt 64 14508 + BitVec.ofNat 64 k = r.base + BitVec.ofNat 64 (14508 + k)
  rw [BitVec.add_assoc, BitVec.ofNat_add]
  congr 2

/-- **A level's head**: from `AtNode r c z` at `b50`, `N1 r c z` at `b51`. -/
theorem node_head (hp : Placed Sphincs.SphincsVerify.code r.k) (hc : Callees) (hpre : r.Pre)
    {c z : Nat} {m : MachineData} (h : AtNode r c z m) {R : MachineState → Prop}
    (cont : ∀ m', N1 r c z m' → Eventually (step1 Host.exe) R ⟨m', r.pc b51Offset⟩) :
    Eventually (step1 Host.exe) R ⟨m, r.pc b50Offset⟩ := by
  obtain ⟨hF, hK, hz, h9, h13, h12, hbp, h15, hbx, h14, hcur⟩ := h
  have hc28 := hK.1.1.hc
  have hleaf := leafOf_lt r hc28
  have hlw := NativeRustc.length_wordBytes
  -- the node's address
  have hwf₀ := r.frame_wf hpre hF.2.2.2 (fun _ ↦ 0) 0
  refine blk r hp b50_infix.1 (by decide) run_b50a hwf₀ (fun _ h ↦ nomatch h)
    (match_frameS hpre hF (k := []) trivial trivial) fun st₁ hm₁ hpc₁ ↦ ?_
  have hk₁ : KeptBy r _ m st₁.data := keptBy_of_match hpre hm₁ hwf₀
  have hrax : Run.RegIs st₁.data .rax (r.off (14508 + 198 * c + 18 * z)) := by
    unfold Run.RegIs reg
    rw [hm₁.regs .rax _ rfl]
    show BinOp.apply .add .W64 ((r.env m (fun _ ↦ 0) 0).load 0 184 8) _ = _
    have e184 := env_load_word (env := r.env m (fun _ ↦ 0) 0) (r := r) rfl hK.1.2.p184
    rw [e184]
    show BinOp.apply .add .W64 _ (BinOp.apply .mul .W64 (BinOp.apply .add .W64 (m.regs.get64 .r9)
      (BinOp.apply .mul .W64 (m.regs.get64 .r9) (BitVec.ofNat 64 8))) (BitVec.ofNat 64 2)) = _
    rw [show m.regs.get64 .r9 = BitVec.ofNat 64 z from h9]
    exact eval_nodeAddr hpre hz hc28
  have hr15 := regIs_reg hm₁ rfl h15
  have hrbx := regIs_reg hm₁ rfl hbx
  have hr14 := regIs_reg hm₁ rfl h14
  have hr9 := regIs_reg hm₁ rfl h9
  have hr13 := regIs_reg hm₁ rfl h13
  have hK₁ : Keep1 r c st₁.data := hK.of_kept hk₁ (by decide +kernel)
  have hcur₁ := hk₁ (o := 8816) (bs := forsUpTo r c z) (by rw [length_forsUpTo]; omega)
    (by rw [length_forsUpTo]; decide +kernel) hcur
  have hk' : st₁.data.regs.get64 .r12 = m.regs.get64 .r12 := regIs_reg hm₁ rfl (v := reg m .r12) rfl
  have hk'' : st₁.data.regs.get64 .rbp = m.regs.get64 .rbp := regIs_reg hm₁ rfl (v := reg m .rbp) rfl
  -- the rest of the first block
  have hF₁ : r.Frame st₁.data :=
    Run.Frame.of_match r hpre hF hm₁ hwf₀ rfl (frameWrites_of (keepOK0_keepOKB (keepOK1_keepOK0 (by decide +kernel))))
  have g12 : wordBytes (UInt64.ofBitVec (reg st₁.data .r12)) = be64 (r.key 0).tree :=
    word_keep (P := fun v ↦ wordBytes (UInt64.ofBitVec v) = be64 (r.key 0).tree)
      (regIs_reg hm₁ rfl (v := reg m .r12) rfl) h12
  have gbp : wordBytes (UInt64.ofBitVec (reg st₁.data .rbp)) = be32 (r.key 0).leaf ++ [0, 0, 0, 0] :=
    word_keep (P := fun v ↦ wordBytes (UInt64.ofBitVec v) = be32 (r.key 0).leaf ++ [0, 0, 0, 0])
      (regIs_reg hm₁ rfl (v := reg m .rbp) rfl) hbp
  have hk : (198 * c + 18 * z) < 2 ^ 64 := by omega
  have hwf₁ := r.frame_wf hpre hF₁.2.2.2 (fun _ ↦ BitVec.ofNat 64 (198 * c + 18 * z))
    (r.pc b51Offset).toBitVec
  have hraxk : st₁.data.regs.get64 .rax = raxS.eval (r.env st₁.data (fun _ ↦ BitVec.ofNat 64 (198 * c + 18 * z))
      (r.pc b51Offset).toBitVec) := by
    rw [eval_raxS, ← Nat.add_assoc]
    exact hrax
  have hm₂ : Match (r.env st₁.data (fun _ ↦ BitVec.ofNat 64 (198 * c + 18 * z)) (r.pc b51Offset).toBitVec)
      (frameS [(.rax, raxS), (.r15, .ptr 0 3272), (.rbx, .ptr 0 3472), (.r14, .label "memcpy")]
        [(.var 0, 5544), (.reg .r9, 10)]) st₁.data :=
    match_frameS hpre hF₁ ⟨hraxk, known_ptr hr15, known_ptr hrbx, known_label hr14, trivial⟩
      ⟨by
        show (BitVec.ofNat 64 (198 * c + 18 * z)).toNat < 5544
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk]
        omega, by
        show (st₁.data.regs.get64 .r9).toNat < 10
        rw [show st₁.data.regs.get64 .r9 = BitVec.ofNat 64 z from hr9, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by simp [Width.bits]; omega)]
        exact hz, trivial⟩
  refine pc_at hpc₁ (blk r hp b50_infix.2 (by decide) run_b50b hwf₁ (fun _ _ ↦ rfl) hm₂ fun st₂ hm₃ hpc₂ ↦ ?_)
  have hAC : r.AtCall st₂.data := Run.AtCall.of_match r hpre hF₁ hm₃ hwf₁ rfl (by decide +kernel)
  have hk₂ : KeptBy r _ st₁.data st₂.data := keptBy_of_match hpre hm₃ hwf₁
  have hK₂ : Keep1 r c st₂.data := hK₁.of_kept hk₂ (by decide +kernel)
  -- the children's pair
  have hbit : bitC.eval (r.env st₁.data (fun _ ↦ BitVec.ofNat 64 (198 * c + 18 * z))
      (r.pc b51Offset).toBitVec) = !decide (leafOf r c >>> z &&& 1 = 0) :=
    bit_eval hz (env_load_word rfl hK₁.1.2.l192) hr9
  have hl18 := length_forsUpTo r c z
  have hpl := length_pathNode r hc28 hz
  have hYr : BytesAt st₁.data.dmem (r.off (14508 + (198 * c + 18 * z))) (pathNode r c z) := by
    rw [← Nat.add_assoc]; exact Inputs.pathNode hK₁.1.1.inputs hc28 hz
  have h16 := BytesAt.slice hcur₁ 16 2
  rw [Run.off_add, List.take_of_length_le (by simp [hl18])] at h16
  have hq := fun d n (hd : d + n ≤ 18) (hn : n ≤ 8) ↦ bytes_curLoad (env := r.env st₁.data
    (fun _ ↦ BitVec.ofNat 64 (198 * c + 18 * z)) (r.pc b51Offset).toBitVec) (X := forsUpTo r c z)
    hcur₁ (d := d) (n := n) (by rw [hl18]; exact hd) hn
  have hp := fun d n (hd : d + n ≤ 18) (hn : n ≤ 8) ↦ bytes_pathLoad (env := r.env st₁.data
    (fun _ ↦ BitVec.ofNat 64 (198 * c + 18 * z)) (r.pc b51Offset).toBitVec) (k := 198 * c + 18 * z)
    rfl hk hYr (d := d) (n := n) (by rw [hpl]; exact hd) hn
  have eu3 : (List.range 2).map (byteOf ((Sym.un (.bytes 0 2) .W64 (.un .trunc .W16 (.un (.zext .W16) .W32
      (.load 0 8832 2)))).eval (r.env st₁.data (fun _ ↦ BitVec.ofNat 64 (198 * c + 18 * z))
      (r.pc b51Offset).toBitVec))) = (forsUpTo r c z).drop 16 :=
    bytes_load2b (by simp [hl18]) h16
  have ev3 : (List.range 2).map (byteOf ((Sym.loadx 0 14524 (.var 0) 2).eval (r.env st₁.data
      (fun _ ↦ BitVec.ofNat 64 (198 * c + 18 * z)) (r.pc b51Offset).toBitVec))) = (pathNode r c z).drop 16 := by
    have := hp 16 2 (by omega) (by omega)
    rwa [List.take_of_length_le (by simp [hpl])] at this
  have pA := sel18 hm₃ (b := r.base) (sz := 25792) (o := 13208) rfl (by decide) (c := .not bitC)
    (t := decide (leafOf r c >>> z &&& 1 = 0)) (by simp only [SBool.eval]; rw [hbit]; simp)
    (u1 := .load 0 8816 8) (u2 := .load 0 8824 8)
    (u3 := .un (.bytes 0 2) .W64 (.un .trunc .W16 (.un (.zext .W16) .W32 (.load 0 8832 2))))
    (v1 := .loadx 0 14508 (.var 0) 8) (v2 := .loadx 0 14516 (.var 0) 8) (v3 := .loadx 0 14524 (.var 0) 2)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hl18 hpl
    (hq 0 8 (by omega) (by omega)) (hq 8 8 (by omega) (by omega)) eu3
    (hp 0 8 (by omega) (by omega)) (hp 8 8 (by omega) (by omega)) ev3
  have pB := sel18 hm₃ (b := r.base) (sz := 25792) (o := 13226) rfl (by decide) (c := bitC)
    (t := !decide (leafOf r c >>> z &&& 1 = 0)) hbit
    (u1 := .load 0 8816 8) (u2 := .load 0 8824 8)
    (u3 := .un (.bytes 0 2) .W64 (.un .trunc .W16 (.un (.zext .W16) .W32 (.load 0 8832 2))))
    (v1 := .loadx 0 14508 (.var 0) 8) (v2 := .loadx 0 14516 (.var 0) 8) (v3 := .loadx 0 14524 (.var 0) 2)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hl18 hpl
    (hq 0 8 (by omega) (by omega)) (hq 8 8 (by omega) (by omega)) eu3
    (hp 0 8 (by omega) (by omega)) (hp 8 8 (by omega) (by omega)) ev3
  have pair : BytesAt st₂.data.dmem (r.off 13208) (childrenOf r c z) := by
    unfold childrenOf
    by_cases hb : leafOf r c >>> z &&& 1 = 0
    · simp only [hb, decide_true, ite_true, Bool.not_true, Bool.false_eq_true, ite_false] at pA pB ⊢
      exact BytesAt.cat (r := r) (o := 13208) (o' := 13226) pA pB (by simp [hl18])
    · simp only [hb, decide_false, Bool.not_false, ite_true, ite_false, Bool.false_eq_true] at pA pB ⊢
      exact BytesAt.cat (r := r) (o := 13208) (o' := 13226) pA pB (by simp [hpl])
  -- the node's address and the height
  have w200 : r.WordAt st₂.data 200 z.toUInt64 := by
    have := bytesAt_reg8 hm₃ (o := 200) (y := .r9) (by decide) (by decide +kernel)
    rw [show reg st₁.data .r9 = BitVec.ofNat 64 z from hr9] at this
    exact this
  have hr13' : st₁.data.regs.get64 .r13 = BitVec.ofNat 64 c := hr13
  have hr9' : st₁.data.regs.get64 .r9 = BitVec.ofNat 64 z := hr9
  have hl192 : (r.env st₁.data (fun _ ↦ BitVec.ofNat 64 (198 * c + 18 * z)) (r.pc b51Offset).toBitVec).load 0 192 8
      = BitVec.ofNat 64 (leafOf r c) := env_load_word rfl hK₁.1.2.l192
  have adr : BytesAt st₂.data.dmem (r.off 11912) (nodeAdrsOf r c z) := by
    unfold nodeAdrsOf
    rw [nodeAdrs_eq']
    have a0 := bytesAt_lit hm₃ (o := 11912) (n := 1) (v := 0) (by decide) (by decide +kernel) bytes_zero1
    have a1 := bytesAt_reg8 hm₃ (o := 11913) (y := .r12) (by decide) (by decide +kernel)
    rw [g12] at a1
    have a2 := bytesAt_lit hm₃ (o := 11921) (n := 1) (v := 3) (by decide) (by decide +kernel) bytes_three1
    have a3 := bytesAt_trunc4 hm₃ (o := 11922) (y := .rbp) (by decide) (by decide +kernel) gbp rfl
    have a4 := frame_write_val (r := r) hm₃ rfl (o := 11926) (n := 4)
      (v := .un .trunc .W32 (.un .bswap .W32 (.un .trunc .W32 (.bin .add .W64 (.reg .r9) (.lit 1)))))
      (by decide) (by decide +kernel)
    have e4 : Sym.eval (r.env st₁.data (fun _ ↦ BitVec.ofNat 64 (198 * c + 18 * z)) (r.pc b51Offset).toBitVec)
        (.un .trunc .W32 (.un .bswap .W32 (.un .trunc .W32 (.bin .add .W64 (.reg .r9) (.lit 1))))) =
        UnOp.apply .trunc .W32 (UnOp.apply .bswap .W32 (UnOp.apply .trunc .W32
          (BinOp.apply .add .W64 (BitVec.ofNat 64 z) (BitVec.ofNat 64 1)))) := by
      show UnOp.apply .trunc .W32 (UnOp.apply .bswap .W32 (UnOp.apply .trunc .W32
          (BinOp.apply .add .W64 (st₁.data.regs.get64 .r9) (BitVec.ofNat 64 1)))) = _
      rw [hr9']
    rw [e4, bytes_height] at a4
    have a5 := frame_write_val (r := r) hm₃ rfl (o := 11930) (n := 4)
      (v := .un .trunc .W32 (.un .bswap .W32 (.bin .or .W32 (.bin .shl .W32 (.un .trunc .W32 (.reg .r13))
        (.bin .merge .W8 (.bin .merge .W8 (.un .trunc .W32 (.reg .r9)) (.lit 9))
          (.bin .sub .W8 (.bin .merge .W8 (.un .trunc .W32 (.reg .r9)) (.lit 9)) (.reg .r9))))
        (.bin .shr .W64 (.bin .shr .W64 (.load 0 192 8) (.un .trunc .W32 (.reg .r9))) (.lit 1)))))
      (by decide) (by decide +kernel)
    have e5 : Sym.eval (r.env st₁.data (fun _ ↦ BitVec.ofNat 64 (198 * c + 18 * z)) (r.pc b51Offset).toBitVec)
        (.un .trunc .W32 (.un .bswap .W32 (.bin .or .W32 (.bin .shl .W32 (.un .trunc .W32 (.reg .r13))
        (.bin .merge .W8 (.bin .merge .W8 (.un .trunc .W32 (.reg .r9)) (.lit 9))
          (.bin .sub .W8 (.bin .merge .W8 (.un .trunc .W32 (.reg .r9)) (.lit 9)) (.reg .r9))))
        (.bin .shr .W64 (.bin .shr .W64 (.load 0 192 8) (.un .trunc .W32 (.reg .r9))) (.lit 1))))) =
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
          (fun _ ↦ BitVec.ofNat 64 (198 * c + 18 * z)) (r.pc b51Offset).toBitVec).load 0 192 8)
          (UnOp.apply .trunc .W32 (st₁.data.regs.get64 .r9))) (BitVec.ofNat 64 1)))) = _
      rw [hl192, hr13', hr9']
      rfl
    rw [e5, bytes_nodeIndex _ hc28 hz hleaf] at a5
    exact BytesAt.adrs a0 a1 a2 a3 a4 a5
  have hK₂' : Keep2 r c z st₂.data := ⟨hK₂, adr, pair, w200⟩
  refine memset_then hpre hc (Keep2.callClosed c z hz) hpc₂ hAC hK₂' (a := 3272) (n := 344)
    (regIs_ptr hm₃ rfl) (toNat_of_lit hm₃ rfl (by decide)) (toNat_of_lit hm₃ rfl (by decide))
    (by decide) fun m₂ hF₂ hK₂'' hS₂ hkc₂ hz₂ ↦ ?_
  exact cont _ ⟨hF₂, hK₂'', hz, RegIs.of_saved hS₂ rfl (regIs_ptr hm₃ rfl),
    RegIs.of_saved hS₂ rfl (regIs_ptr hm₃ rfl), RegIs.of_saved hS₂ rfl (regIs_label hm₃ rfl), hz₂⟩

end

end NativeRustcX64.SphincsVerifyProof.Fors.Tree
