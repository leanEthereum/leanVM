module

public import NativeRustcArm.XmssVerify.Epilogue
public import NativeRustcArm.XmssVerify.Fold.Hash

/-!
# The fold's loop test and the root's comparison

At `b51` with the node at `6368` (`AtNode`): the node loaded byte by byte into `nodeRegs`, X24 to
the next path node, the level tested. Below level 31 the loop goes back to `b46` at the next level
(`next`); at level 31 it falls into the comparison at `b52` (`next`, to `Cmp 0`).

The comparison: block `k` of `b52` to `b71` (`cmpBlock k`, at `b52 + 3 k`) loads the key's root
byte `k` and branches to `b73` if the node's byte `k` differs (`cmp_step`, each block checked by
`cmpOk`); `b72` returns `1`, `b73` returns `0` (`cmp_from`).
-/

namespace NativeRustcArm.XmssVerifyProof.Fold

open NativeRustc NativeRustc.Keccak NativeRustc.Xmss NativeRustcArm.Sym LeanVM.Protocol.KeccakHash
open NativeRustcArm.Xmss.XmssVerify

public section

/-! ## The comparison's blocks -/

/-- Block `k` of the comparison, `b52` to `b71`. -/
@[expose] def cmpBlock : Nat → List Directive
  | 0 => b52 | 1 => b53 | 2 => b54 | 3 => b55 | 4 => b56 | 5 => b57 | 6 => b58 | 7 => b59
  | 8 => b60 | 9 => b61 | 10 => b62 | 11 => b63 | 12 => b64 | 13 => b65 | 14 => b66
  | 15 => b67 | 16 => b68 | 17 => b69 | 18 => b70 | 19 => b71 | _ => []

/-- Block `k` of the comparison, run from `cmpS`: it compares the node's byte `k` (register `k` of
`nodeRegs`) with the frame's byte `472 + k`, branches to `b73` if they differ, writes nothing, and
keeps SP, X29 and the registers of the node's bytes after `k`. -/
@[expose] def cmpOk (k : Nat) : Bool :=
  match exec (cmpBlock k) cmpS with
  | some (S', .cond c l) =>
    c == (SBool.cmp .eq .W32 (.reg (nodeRegs.getD k .X0)) (.load 0 (472 + k) 1)).not &&
      l == ".LXmssVerify_49" && S'.mem.isEmpty && S'.sp == .ptr 0 0 &&
      S'.reg .X29 == some (.ptr 0 6512) &&
      (List.range 20).all fun i ↦
        decide (i ≤ k) || S'.reg (nodeRegs.getD i .X0) == some (.reg (nodeRegs.getD i .X0))
  | _ => false

theorem cmp_ok : ∀ k < 20, cmpOk k = true := by native_decide

theorem cmp_length : ∀ k < 20, (cmpBlock k).length = 3 := by native_decide

theorem cmp_in_code : ∀ k < 20, (cmpBlock k).IsInfixAt code (b52Offset + 3 * k) := by
  intro k hk
  interval_cases k
  · exact b52_in_code
  · exact b53_in_code
  · exact b54_in_code
  · exact b55_in_code
  · exact b56_in_code
  · exact b57_in_code
  · exact b58_in_code
  · exact b59_in_code
  · exact b60_in_code
  · exact b61_in_code
  · exact b62_in_code
  · exact b63_in_code
  · exact b64_in_code
  · exact b65_in_code
  · exact b66_in_code
  · exact b67_in_code
  · exact b68_in_code
  · exact b69_in_code
  · exact b70_in_code
  · exact b71_in_code

theorem b72Offset_eq : b72Offset = b52Offset + 3 * 20 := by native_decide

/-! ## Bytes -/

/-- Two bytes as words compare as the bytes. -/
theorem low_beq (a b : UInt8) :
    (Sym.low .W32 a.toUInt64.toBitVec == Sym.low .W32 b.toUInt64.toBitVec) = (a == b) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    simp only [Sym.low, BitVec.take, BitVec.extractLsb'_toNat, UInt64.toNat_toBitVec,
      UInt8.toNat_toUInt64, Nat.shiftRight_zero] at this
    have h32 : (2 : Nat) ^ MemWidth.W32.bits = 4294967296 := rfl
    simp only [h32] at this
    apply UInt8.toNat_inj.mp
    have ha := a.toNat_lt
    have hb := b.toNat_lt
    omega
  · rintro rfl
    rfl

/-- The comparison's state before block `k`: the node `v` (20 bytes), the frame and the inputs,
the node's bytes from `k` in their registers. -/
@[expose] def Cmp (r : Run) (k : Nat) (v : List UInt8) (m : MachineData) : Prop :=
  v.length = 20 ∧ r.Frame m ∧ r.Inputs m ∧
    ∀ i, k ≤ i → i < 20 → m.regs.getXReg (nodeRegs.getD i .X0) = (v.getD i 0).toUInt64

theorem cmp_zero {r : Run} {v : List UInt8} {m : MachineData} (hv : v.length = 20)
    (hF : r.Frame m) (hI : r.Inputs m) (h : nodeRegs.map m.regs.getXReg = v.map UInt8.toUInt64) :
    Cmp r 0 v m := by
  refine ⟨hv, hF, hI, fun i _ hi ↦ ?_⟩
  have hi' : i < nodeRegs.length := hi
  have := congrArg (·[i]?) h
  simp only [List.getElem?_map, List.getElem?_eq_getElem hi',
    List.getElem?_eq_getElem (show i < v.length by omega), Option.map_some,
    Option.some.injEq] at this
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show i < v.length by omega),
    Option.getD_some]
  exact this

/-- Lists of 20 bytes are equal when their bytes are. -/
theorem beq_of_getD {v w : List UInt8} (hv : v.length = 20) (hw : w.length = 20)
    (h : ∀ i < 20, v.getD i 0 = w.getD i 0) : (v == w) = true := by
  rw [beq_iff_eq]
  apply List.ext_getElem (by rw [hv, hw])
  intro i h1 h2
  have := h i (by omega)
  rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, Option.getD_some,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some] at this

/-! ## The loop test -/

variable [NativeRustcArm.Host] {r : Run}

/-- **The loop test**: from `b51` at level `z` with the node `v`, back at `b46` at level `z + 1`
below level 31, else at `b52` with the node in its registers. -/
theorem next (hp : Placed code r.k) (hpre : r.Pre) {z : Nat} {v : List UInt8}
    (hv : v.length = 20) {m : MachineData} (h : AtNode r z v m) :
    Eventually (step1 NativeRustcArm.Host.exe)
      (fun st ↦ (z + 1 < 32 ∧ st.pc = r.pc b46Offset ∧ r.AtFold (z + 1) v st.data) ∨
        (z = 31 ∧ st.pc = r.pc (b52Offset + 3 * 0) ∧ Cmp r 0 v st.data)) ⟨m, r.pc b51Offset⟩ := by
  obtain ⟨hz, hK, hV⟩ := h
  have hwf := r.frame_wf hpre hK.frame (fun _ ↦ 0)
  refine blk r hp b51_in_code (List.cons_ne_nil _ _) run_b51 hwf (post_match hpre hK)
    fun st hm hpc ↦ .done _ ?_
  have hd := hm.dmem_eq hwf rfl
  have hF := Run.Frame.of_match r hpre hK.frame hm hwf rfl rfl (by native_decide)
  have hI : r.Inputs st.data := ⟨hd ▸ hK.inputs.1, hd ▸ hK.inputs.2⟩
  have hregs := regs_load hm (o := 6368) (by native_decide) hv hV
  have hc : (SBool.cmp .eq .W64 (.reg .X22) (.lit 32)).not.eval (r.env m) = decide (z + 1 ≠ 32) := by
    simp only [SBool.eval, CmpOp.apply, low_W64, Sym.eval, Env.ofMachine_regs]
    rw [hK.x22]
    by_cases hz' : z + 1 = 32
    · rw [hz']
      rfl
    · simp only [hz', ne_eq, not_false_eq_true, decide_true, Bool.not_eq_eq_eq_not, Bool.not_true,
        beq_eq_false_iff_ne]
      intro he
      have := congrArg BitVec.toNat he
      simp only [BitVec.toNat_ofNat] at this
      omega
  rw [pc_cond hpc, hc]
  by_cases hz' : z + 1 < 32
  · refine .inl ⟨hz', ?_, hz', hF, hI, hregs, regIs_reg hm rfl hK.x22, regIs_reg hm rfl hK.x20,
      ?_, regIs_reg hm rfl hK.x25, regIs_reg hm rfl hK.x19, regIs_ptr hm rfl,
      regIs_reg hm rfl hK.x21, regIs_ptr hm rfl, regIs_reg hm rfl hK.x26⟩
    · rw [decide_eq_true (by omega : z + 1 ≠ 32)]
      simp only [↓reduceIte]
      exact labelAt r hp b46_in_code rfl
    · unfold Run.RegIs
      rw [hm.regs .X24 _ rfl]
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, Env.ofMachine_regs]
      rw [hK.x24, show 512 + 20 * (z + 1) = 512 + 20 * z + 20 by omega]
      exact r.off_add _ 20
  · refine .inr ⟨by omega, ?_, cmp_zero hv hF hI hregs⟩
    rw [decide_eq_false (by omega : ¬(z + 1 ≠ 32))]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [b51_next]
    rfl

/-! ## The comparison -/

/-- **Block `k` of the comparison**: to `b73` if the node's byte `k` is not the root's, else to
block `k + 1`. -/
theorem cmp_step (hp : Placed code r.k) (hpre : r.Pre) {k : Nat} (hk : k < 20) {v : List UInt8}
    {m : MachineData} (h : Cmp r k v m) :
    Eventually (step1 NativeRustcArm.Host.exe)
      (fun st ↦ (v.getD k 0 ≠ r.pk.merkleRoot.getD k 0 ∧ st.pc = r.pc b73Offset ∧
          r.Frame st.data) ∨
        (v.getD k 0 = r.pk.merkleRoot.getD k 0 ∧ st.pc = r.pc (b52Offset + 3 * (k + 1)) ∧
          Cmp r (k + 1) v st.data))
      ⟨m, r.pc (b52Offset + 3 * k)⟩ := by
  obtain ⟨hv, hF, hI, hR⟩ := h
  have hok := cmp_ok k hk
  unfold cmpOk at hok
  split at hok
  case h_2 => exact absurd hok Bool.false_ne_true
  rename_i S' c l hx
  simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, hmem⟩, hsp⟩, h29⟩, hregs⟩ := hok
  have hwf := r.frame_wf hpre hF (fun _ ↦ 0)
  have hm0 : Match (r.env m) cmpS m :=
    r.match_frame hpre hF ⟨known_ptr hF.2.1, trivial⟩ trivial trivial trivial
  have hne : cmpBlock k ≠ [] := by
    intro he
    have := cmp_length k hk
    rw [he] at this
    cases this
  refine blk r hp (cmp_in_code k hk) hne hx hwf hm0 fun st hm hpc ↦ .done _ ?_
  have hd := hm.dmem_eq hwf hmem
  have hF' := Run.Frame.of_match r hpre hF hm hwf hsp h29 (by simp [Run.frameWrites, hmem])
  -- the root's byte `k`
  have hRoot := root_bytes hI
  have hb := BytesAt.slice hRoot k 1
  have hkr : k < r.pk.merkleRoot.length := by rw [length_root]; exact hk
  rw [r.off_add, List.take_one, List.drop_eq_getElem_cons hkr, List.head?_cons,
    Option.toList_some] at hb
  have hload : (r.env m).load 0 (472 + k) 1 = (r.pk.merkleRoot.getD k 0).toUInt64.toBitVec := by
    rw [Env.load_of_bytesAt (env := r.env m) (r := 0) (off := 472 + k) (n := 1)
      (bs := [r.pk.merkleRoot[k]]) rfl hb, ofInt_ofBytes_single, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hkr, Option.getD_some]
  have hc : (SBool.cmp .eq .W32 (.reg (nodeRegs.getD k .X0)) (.load 0 (472 + k) 1)).not.eval
      (r.env m) = !(v.getD k 0 == r.pk.merkleRoot.getD k 0) := by
    simp only [SBool.eval, CmpOp.apply, Sym.eval, Env.ofMachine_regs]
    rw [hR k le_rfl hk, hload, low_beq]
  rw [pc_cond hpc, hc, labelAt r hp b73_in_code rfl, cmp_length k hk]
  by_cases he : v.getD k 0 = r.pk.merkleRoot.getD k 0
  · refine .inr ⟨he, ?_, hv, hF', ⟨hd ▸ hI.1, hd ▸ hI.2⟩, fun i hi1 hi2 ↦ ?_⟩
    · simp only [he, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rw [show b52Offset + 3 * k + 3 = b52Offset + 3 * (k + 1) by omega]
    · have hs := (hregs i hi2).resolve_left (by omega)
      apply UInt64.toBitVec_inj.mp
      rw [hm.regs _ _ hs]
      show (m.regs.getXReg _).toBitVec = _
      rw [hR i (by omega) hi2]
  · refine .inl ⟨he, ?_, hF'⟩
    rw [show (v.getD k 0 == r.pk.merkleRoot.getD k 0) = false from beq_false_of_ne he]
    rfl

/-- **The comparison from block `k`**, the bytes before `k` equal: the comparison of the node
with the key's root returned. -/
theorem cmp_from (hp : Placed code r.k) (hpre : r.Pre) (v : List UInt8) :
    ∀ n k, k + n = 20 → ∀ m, Cmp r k v m →
      (∀ i < k, v.getD i 0 = r.pk.merkleRoot.getD i 0) →
      Eventually (step1 NativeRustcArm.Host.exe) (r.Done (v == r.pk.merkleRoot))
        ⟨m, r.pc (b52Offset + 3 * k)⟩ := by
  intro n
  induction n with
  | zero =>
    intro k hk m h hpre'
    obtain rfl : k = 20 := by omega
    obtain ⟨hv, hF, -, -⟩ := h
    have heq : (v == r.pk.merkleRoot) = true := beq_of_getD hv (length_root r) hpre'
    rw [heq, ← b72Offset_eq]
    have hwf := r.frame_wf hpre hF (fun _ ↦ 0)
    have hm0 : Match (r.env m) cmpS m :=
      r.match_frame hpre hF ⟨known_ptr hF.2.1, trivial⟩ trivial trivial trivial
    refine blk r hp b72_in_code (List.cons_ne_nil _ _) run_b72 hwf hm0 fun st hm hpc ↦
      pc_at ((show st.pc = _ from hpc).trans (labelAt r hp b74_in_code rfl))
        (done_of_epilogue r hp hpre st.data (Run.Frame.of_match r hpre hF hm hwf rfl rfl
          (by native_decide)) ?_)
    exact UInt64.toBitVec_inj.mp (hm.regs .X0 _ rfl)
  | succ n ih =>
    intro k hk m h hpre'
    refine Eventually.bind (cmp_step hp hpre (by omega) h) fun st hst ↦ ?_
    rcases hst with ⟨hne, hpc, hF⟩ | ⟨he, hpc, hC⟩
    · have hf : (v == r.pk.merkleRoot) = false := by
        rw [Bool.eq_false_iff]
        intro hb
        rw [beq_iff_eq] at hb
        exact hne (by rw [hb])
      rw [hf]
      exact pc_at hpc (fail_return r hp hpre st.data hF)
    · exact pc_at hpc (ih (k + 1) (by omega) st.data hC fun i hi ↦ by
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
        · exact hpre' i hi
        · exact he)

end

end NativeRustcArm.XmssVerifyProof.Fold
