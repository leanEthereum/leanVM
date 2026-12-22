module

public import NativeRustcX64.WotsLeaf.ChainIO
public import NativeRustcX64.WotsLeaf.ChainExec2

/-!
# A chain's head on x86-64

`b7` reads chain `i`'s digit and value (`seg_b7`: the digit above 14 goes straight to `b6`, otherwise
`b8` writes the chain's word `BE32(i)` (`seg_b8`) and the steps follow at `b9`).
-/

namespace NativeRustcX64.WotsLeafProof

open NativeRustc NativeRustc.Sphincs NativeRustcX64.Sym NativeRustcX64.Sphincs.WotsLeaf
open LeanVM.Protocol.KeccakHash

@[expose] public section

namespace Run

variable (r : Run) [Labels]

/-- **At `b7`, chain `i`**: the ends `E` of the chains before it at `1560`, RAX `i`. -/
def LoopIn (x : List UInt8) (i : Nat) (E : List UInt8) (m : MachineData) : Prop :=
  r.Frame m ∧ r.ChainKeep x m ∧ BytesAt m.dmem (r.off 1560) E ∧ E.length = 20 * i ∧
    RegIs m .rax (BitVec.ofNat 64 i) ∧ r.Funcs m

/-- **At `b6`, chain `i`**: its end `e` at `112`. -/
def EndIn (x : List UInt8) (i : Nat) (E e : List UInt8) (m : MachineData) : Prop :=
  r.Frame m ∧ r.SKeep x i E m ∧ BytesAt m.dmem (r.off 112) e ∧ e.length = 20 ∧ r.Funcs m

variable {r}

/-- A literal block's writes miss the kept ranges: the invariants after it, in the step's
environment. -/
theorem KeepsRange.of_block' (hpre : r.Pre) {m m' : MachineData} {vars : Nat → BitVec 64}
    {ret : BitVec 64} {S : SState} (hm : Match (r.envS m vars ret) S m')
    (hwf : (r.envS m vars ret).WF) (hok : keepOK S = true) : r.KeepsRange m m' :=
  KeepsRange.of_blockS hpre hm hwf hok

end Run

theorem bytes_bswap_idx {i : Nat} (hi : i < 2 ^ 32) :
    (List.range 4).map (byteOf (UnOp.apply .trunc .W32 (UnOp.apply .bswap .W32
      (BitVec.ofNat 64 i)))) = be32 i.toUInt32 := by
  have h : (List.range 4).map (byteOf (UnOp.apply .trunc .W32 (UnOp.apply .bswap .W32
      (BitVec.ofNat 64 i)))) = (List.range 4).map (byteOf (UnOp.apply .bswap .W32
      (BitVec.ofNat 64 i))) :=
    List.map_congr_left fun t ht ↦ byteOf_trunc .W32 _ (by
      have := List.mem_range.mp ht
      simp [Width.bytes]; omega)
  rw [h, bytes_bswap32, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

theorem idx5 (i : Nat) :
    BitVec.ofNat 64 i + BitVec.ofNat 64 i * BitVec.ofNat 64 4 = BitVec.ofNat 64 (5 * i) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
  omega

theorem idx20 (i : Nat) :
    (BitVec.ofNat 64 i + BitVec.ofNat 64 i * BitVec.ofNat 64 4) * BitVec.ofNat 64 4 =
      BitVec.ofNat 64 (20 * i) := by
  rw [idx5]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]
  omega

theorem toBitVec_ptr (p : BitVec 64) : p.toNat.toUInt64.toBitVec = p := by
  show BitVec.ofNat 64 p.toNat = p
  simp

theorem zext8 {n : Nat} (hn : n < 256) :
    UnOp.apply (.zext .W8) .W32 (BitVec.ofNat 64 n) = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  have h8 : Width.W8.bits = 8 := rfl
  have h32 : Width.W32.bits = 32 := rfl
  simp only [UnOp.apply, ext, low, BitVec.toNat_setWidth, BitVec.toNat_ofNat, h8, h32]
  omega

theorem digit_cond (d : Nat) : (!decide (d < 14) && !decide (d = 14)) = decide (14 < d) := by
  by_cases h1 : d < 14
  · simp [h1, show ¬14 < d by omega]
  · by_cases h2 : d = 14
    · subst h2
      native_decide
    · simp [h1, h2, show 14 < d by omega]

theorem ult_ofNat {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (BitVec.ofNat 64 a).ult (BitVec.ofNat 64 b) = decide (a < b) := by
  rw [BitVec.ult, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

section
variable [Host] {r : Run}

/-- **`b8`**: the chain's word `BE32(i)` at `168`; then `b9`. -/
theorem seg_b8 (hp : Placed Sphincs.WotsLeaf.code r.k) (hpre : r.Pre) {x : List UInt8}
    (hx : x.length = 40) {i : Nat} (hi : i < 40) {E : List UInt8} (hE : E.length ≤ 800)
    {pos : Nat} {v : List UInt8} (hv : v.length = 20) {R : MachineState → Prop}
    {m : MachineData} (hF : r.Frame m) (hS : r.SKeep x i E m)
    (h112 : BytesAt m.dmem (r.off 112) v) (h13 : Run.RegIs m .r13 (BitVec.ofNat 64 pos))
    (hf : r.Funcs m)
    (cont : ∀ m', r.StepIn x i E v pos m' →
      Eventually (step1 Host.exe) R ⟨m', r.pcAt b9Offset⟩) :
    Eventually (step1 Host.exe) R ⟨m, r.pcAt b8Offset⟩ := by
  have hwf := r.frame_wfS hpre hF.2.2.2 (fun _ ↦ 0) 0
  have hm := r.match_step hpre hF hS.1 (ret := 0) (k := []) trivial
  refine blk_c r hp b8_in_code (List.cons_ne_nil _ _) run_b8S hwf (fun _ h ↦ nomatch h) hm
    fun st hm1 hpc ↦ ?_
  have hF1 := Run.Frame.of_matchS r hpre hF hm1 hwf rfl (frameWrites_of_keepOK (by native_decide))
  have hK := Run.KeepsRange.of_blockS hpre hm1 hwf (by native_decide)
  have hw := fwVal hm1 (o := 168) (n := 4)
    (v := .un .trunc .W32 (.un .bswap .W32 (.load 0 104 8))) (by native_decide) (by native_decide)
  have hl : (Sym.load 0 104 8).eval (r.envS m (fun _ ↦ 0) 0) = BitVec.ofNat 64 i :=
    loadWordS hS.2.2.1
  have e : (Sym.un .trunc .W32 (.un .bswap .W32 (.load 0 104 8))).eval
      (r.envS m (fun _ ↦ 0) 0) =
      UnOp.apply .trunc .W32 (UnOp.apply .bswap .W32 (BitVec.ofNat 64 i)) := by
    show UnOp.apply .trunc .W32 (UnOp.apply .bswap .W32 ((Sym.load 0 104 8).eval _)) = _
    rw [hl]
  rw [e, bytes_bswap_idx (by omega)] at hw
  exact pc_at_c (hpc.trans rfl) (cont _ ⟨hF1, hS.of_keeps hx hE hK, hw,
    r.bytesAt_keptS hpre hm1 hwf (by omega) h112 (by rw [hv]; native_decide), hv,
    regIs_reg_c hm1 rfl h13, ⟨regIs_reg_c hm1 rfl hf.1, regIs_reg_c hm1 rfl hf.2.1,
      regIs_reg_c hm1 rfl hf.2.2⟩⟩)

/-- **`b7`**: chain `i`'s digit and value; the digit above 14 goes straight to `b6`, otherwise
`b8` and the steps at `b9`. -/
theorem seg_b7 (hp : Placed Sphincs.WotsLeaf.code r.k) (hpre : r.Pre) {x : List UInt8}
    (hx : x.length = 40) {i : Nat} (hi : i < 40) {E : List UInt8} (hE : E.length = 20 * i)
    {R : MachineState → Prop} {m : MachineData} (h : r.LoopIn x i E m)
    (cont6 : 14 < (x.getD i 0).toNat → ∀ m', r.EndIn x i E (r.sig.getD i []) m' →
      Eventually (step1 Host.exe) R ⟨m', r.pcAt b6Offset⟩)
    (cont9 : (x.getD i 0).toNat ≤ 14 → ∀ m', r.StepIn x i E (r.sig.getD i []) (x.getD i 0).toNat m' →
      Eventually (step1 Host.exe) R ⟨m', r.pcAt b9Offset⟩) :
    Eventually (step1 Host.exe) R ⟨m, r.pcAt b7Offset⟩ := by
  obtain ⟨hF, hK, hEb, hEl, hrax, hf⟩ := h
  have hv := Run.length_sigGetD r hi
  have hsig := Run.sig_at hpre hF hi
  have hwf := Run.env2_wf hpre hF.2.2.2 (n := 360) (by omega) (Run.sig_mapped hpre hF.2.2.2 hi)
    (Run.sig_nowrap hpre hi) (r.apart_off_ext hpre (a := 0) (n := 360) (by omega)
      (Run.sig_apart hpre hi))
  have hrax' : m.regs.get64 .rax = BitVec.ofNat 64 i := hrax
  have hti : (m.regs.get64 .rax).toNat = i := by
    rw [hrax', BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by show i < 2 ^ 64; omega)
  obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9, k10⟩ := hK
  have hm : Match (r.env2 360 (r.sigPtr + BitVec.ofNat 64 (20 * i)) m) s6 m := by
    refine match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨Run.rsp_env2 hF 360 _, trivial⟩ trivial
      ⟨?_, trivial⟩ ⟨?_, trivial⟩
    · show (m.regs.get64 .rax).toNat < 40
      rw [hti]
      exact hi
    · show BinOp.apply .add .W64 ((r.env2 360 (r.sigPtr + BitVec.ofNat 64 (20 * i)) m).load 0 352 8)
        (BinOp.apply .mul .W64 (BinOp.apply .add .W64 (m.regs.get64 .rax)
          (BinOp.apply .mul .W64 (m.regs.get64 .rax) (BitVec.ofNat 64 4))) (BitVec.ofNat 64 4)) =
          (r.sigPtr + BitVec.ofNat 64 (20 * i)) + BitVec.ofInt 64 0
      rw [load0_word k2, toBitVec_ptr, hrax']
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [idx20]
      simp
  refine blk_c r hp b7_in_code (List.cons_ne_nil _ _) run_b7 hwf (fun _ h ↦ nomatch h) hm
    fun st hm1 hpc ↦ ?_
  have hdig : BytesAt m.dmem (r.off 0 + BitVec.ofNat 64 (8 + i)) [x.getD i 0] := by
    have := BytesAt.slice_c k1 i 1
    rw [drop_take_one_c (by omega), Run.off_add] at this
    rw [Run.off_add, Nat.zero_add]
    exact this
  have hD : (Sym.un (.zext .W8) .W32 (.loadx 0 8 (.reg .rax) 1)).eval
      (r.env2 360 (r.sigPtr + BitVec.ofNat 64 (20 * i)) m) =
        BitVec.ofNat 64 (x.getD i 0).toNat := by
    show UnOp.apply (.zext .W8) .W32 (Env.load _ 0 (8 + (m.regs.get64 .rax).toNat) 1) = _
    rw [hti, load_one_c hdig, zext8 (x.getD i 0).toNat_lt]
  have hout := written_three hm1 hwf hpre (n0 := 360) (Run.env2_region0 _ _ _) (a := 104) (n := 28)
    (a' := 136) (n' := 8) (a'' := 104) (n'' := 28) (by native_decide) (by native_decide) (by native_decide)
    (by native_decide)
  have hsp : rspOf st.data = r.base := by
    rw [rspOf, hm1.regs .rsp _ rfl]
    show r.off 0 + BitVec.ofInt 64 0 = r.base
    rw [off_add_ofInt_c 0 (b := 0) (by simp), off_zero'_c]
  have hF1 : r.Frame st.data :=
    Run.Frame.of_change hF.2.1 hF.2.2.1 hF.2.2.2 hsp hout
      (fun _ hp ↦ hp.elim (r.inRange_off hpre (a := 104) (n := 28) (by native_decide))
        (fun hp ↦ hp.elim (r.inRange_off hpre (a := 136) (n := 8) (by native_decide))
          (r.inRange_off hpre (a := 104) (n := 28) (by native_decide))))
      (hm1.kept hwf)
  have hK1 : r.ChainKeep x st.data :=
    Run.ChainKeep.of_out hx ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9, k10⟩ hout
      (fun o ho hk hp ↦ hp.elim (r.not_inRange_off hpre (by native_decide) ho (by omega))
        (fun hp ↦ hp.elim (r.not_inRange_off hpre (by native_decide) ho (by omega))
          (r.not_inRange_off hpre (by native_decide) ho (by omega))))
  have hE1 : BytesAt st.data.dmem (r.off 1560) E :=
    bytesAt_of_sameOutside hEb hout fun j hj hp ↦ by
      rw [Run.off_add] at hp
      exact hp.elim (r.not_inRange_off hpre (by native_decide) (by omega) (by omega))
        (fun hp ↦ hp.elim (r.not_inRange_off hpre (by native_decide) (by omega) (by omega))
          (r.not_inRange_off hpre (by native_decide) (by omega) (by omega)))
  have h160 : r.WordAt st.data 104 i.toUInt64 := by
    have := bytesAt_write_val_c hm1 (r := 0) (b := r.base) (sz := 360) (Run.env2_region0 _ _ _)
      (o := 104) (n := 8) (v := .reg .rax) (by native_decide) (by native_decide)
    have e : (Sym.reg .rax).eval (r.env2 360 (r.sigPtr + BitVec.ofNat 64 (20 * i)) m) =
        BitVec.ofNat 64 i := hrax
    rw [e, bytes_word] at this
    exact this
  have h168 : r.WordAt st.data 136 (5 * i).toUInt64 := by
    have := bytesAt_write_val_c hm1 (r := 0) (b := r.base) (sz := 360) (Run.env2_region0 _ _ _)
      (o := 136) (n := 8) (v := .bin .add .W64 (.reg .rax) (.bin .mul .W64 (.reg .rax) (.lit 4)))
      (by native_decide) (by native_decide)
    have e : (Sym.bin .add .W64 (.reg .rax) (.bin .mul .W64 (.reg .rax) (.lit 4))).eval
        (r.env2 360 (r.sigPtr + BitVec.ofNat 64 (20 * i)) m) = BitVec.ofNat 64 (5 * i) := by
      show BinOp.apply .add .W64 (m.regs.get64 .rax)
        (BinOp.apply .mul .W64 (m.regs.get64 .rax) (BitVec.ofNat 64 4)) = _
      rw [hrax']
      simp only [BinOp.apply, low_W64, ext_W64]
      exact idx5 i
    rw [e, bytes_word] at this
    exact this
  have hV : BytesAt st.data.dmem (r.off 112) (r.sig.getD i []) :=
    copy20_c hm1 (b := r.base) (sz := 360) (Run.env2_region0 _ _ _) (o := 112) (by omega) (k' := 1)
      (o' := 0) (by native_decide) (by native_decide) (by native_decide) hv
      (bytesAt_add_zero_c hsig)
  have hf1 : r.Funcs st.data :=
    ⟨regIs_reg_c hm1 rfl hf.1, regIs_reg_c hm1 rfl hf.2.1, regIs_reg_c hm1 rfl hf.2.2⟩
  have hS1 : r.SKeep x i E st.data := ⟨hK1, hE1, h160, h168⟩
  have hcond : (SBool.and
      (.not (.cmp .ult .W64 (.un (.zext .W8) .W32 (.loadx 0 8 (.reg .rax) 1)) (.lit 14)))
      (.not (.cmp .eq .W64 (.un (.zext .W8) .W32 (.loadx 0 8 (.reg .rax) 1)) (.lit 14)))).eval
        (r.env2 360 (r.sigPtr + BitVec.ofNat 64 (20 * i)) m) =
      decide (14 < (x.getD i 0).toNat) := by
    show (!(CmpOp.apply .ult .W64 (Sym.eval _ (.un (.zext .W8) .W32 (.loadx 0 8 (.reg .rax) 1)))
      (BitVec.ofNat 64 14)) && !(CmpOp.apply .eq .W64 (Sym.eval _ (.un (.zext .W8) .W32
        (.loadx 0 8 (.reg .rax) 1))) (BitVec.ofNat 64 14))) = _
    have hlt := (x.getD i 0).toNat_lt
    rw [hD]
    simp only [CmpOp.apply, low_W64]
    rw [ult_ofNat (by omega) (by native_decide), beq_ofNat (by omega) (by native_decide)]
    exact digit_cond _
  have hpc' : st.pc = if decide (14 < (x.getD i 0).toNat) = true then Labels.label ".LWotsLeaf_22"
      else r.pcAt b8Offset := by
    rw [← hcond]
    exact pc_cond_c hpc
  by_cases hd : (x.getD i 0).toNat ≤ 14
  · have hp' : st.pc = r.pcAt b8Offset := by
      rw [hpc']
      split
      next h =>
        simp only [decide_eq_true_eq] at h
        omega
      next => rfl
    have h13 : Run.RegIs st.data .r13 (BitVec.ofNat 64 (x.getD i 0).toNat) := by
      unfold Run.RegIs reg
      rw [hm1.regs .r13 _ rfl]
      exact hD
    exact pc_at_c hp' (seg_b8 hp hpre hx hi (by omega) hv hF1 hS1 hV h13 hf1 (cont9 hd))
  · have hp' : st.pc = r.pcAt b6Offset := by
      rw [hpc']
      split
      next => exact labelAt_c r hp b6_in_code rfl
      next h =>
        simp only [decide_eq_true_eq] at h
        omega
    exact pc_at_c hp' (cont6 (by omega) _ ⟨hF1, hS1, hV, hv, hf1⟩)

end

end

end NativeRustcX64.WotsLeafProof
