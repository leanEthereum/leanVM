module

public import NativeRustcArm.XmssVerify.Epilogue
public import NativeRustcArm.XmssVerify.Fold.Hash

/-!
# The fold's loop test and the root's comparison

At `b54` with the node at `3328` (`AtNode`): the node loaded byte by byte into `nodeRegs`, X22 to
the next path node, the level tested. Below level 31 the loop goes back to `b48` at the next level
(`next`); at level 31 it falls into the comparison at `b55` (`last`, to `Cmp 0`).

The comparison: block `k` of `b55` to `b72` (`cmpBlock k`, at `b55 + 3 k`) loads the key's root
byte `k` and branches to `b74` if the node's byte `k` differs (`cmp_step`, each block checked by
`cmpOk`); `b73` returns `1`, `b74` returns `0` (`cmp_from`).
-/

namespace NativeRustcArm.XmssVerifyProof.Fold

open NativeRustc NativeRustc.Keccak NativeRustc.Xmss NativeRustcArm.Sym LeanVM.Protocol.KeccakHash
open NativeRustcArm.Xmss.XmssVerify

public section

/-! ## The comparison's blocks -/

/-- Block `k` of the comparison, `b55` to `b72`. -/
@[expose] def cmpBlock : Nat → List Directive
  | 0 => b55 | 1 => b56 | 2 => b57 | 3 => b58 | 4 => b59 | 5 => b60 | 6 => b61 | 7 => b62
  | 8 => b63 | 9 => b64 | 10 => b65 | 11 => b66 | 12 => b67 | 13 => b68 | 14 => b69
  | 15 => b70 | 16 => b71 | 17 => b72 | _ => []

/-- Block `k` of the comparison, run from `cmpS`: it compares the node's byte `k` (register `k` of
`nodeRegs`) with the frame's byte `24 + k`, branches to `b74` if they differ, writes nothing, and
keeps SP, X29 and the registers of the node's bytes after `k`. -/
@[expose] def cmpOk (k : Nat) : Bool :=
  match exec (cmpBlock k) cmpS with
  | some (S', .cond c l) =>
    c == (SBool.cmp .eq .W32 (.reg (nodeRegs.getD k .X0)) (.load 0 (24 + k) 1)).not &&
      l == ".LXmssVerify_48" && S'.mem.isEmpty && S'.sp == .ptr 0 0 &&
      S'.reg .X29 == some (.ptr 0 5568) &&
      (List.range 18).all fun i ↦
        decide (i ≤ k) || S'.reg (nodeRegs.getD i .X0) == some (.reg (nodeRegs.getD i .X0))
  | _ => false

theorem cmp_ok : ∀ k < 18, cmpOk k = true := by decide +kernel

theorem cmp_length : ∀ k < 18, (cmpBlock k).length = 3 := by decide +kernel

theorem cmp_in_code : ∀ k < 18, (cmpBlock k).IsInfixAt code (b55Offset + 3 * k) := by
  intro k hk
  interval_cases k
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
  · exact b72_in_code

theorem b73Offset_eq : b73Offset = b55Offset + 3 * 18 := by decide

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

/-- The comparison's state before block `k`: the node `v` (18 bytes), the frame and the inputs,
the node's bytes from `k` in their registers. -/
@[expose] def Cmp (r : Run) (k : Nat) (v : List UInt8) (m : MachineData) : Prop :=
  v.length = 18 ∧ r.Frame m ∧ r.Inputs m ∧
    ∀ i, k ≤ i → i < 18 → m.regs.getXReg (nodeRegs.getD i .X0) = (v.getD i 0).toUInt64

theorem cmp_zero {r : Run} {v : List UInt8} {m : MachineData} (hv : v.length = 18)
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

/-- Lists of 18 bytes are equal when their bytes are. -/
theorem beq_of_getD {v w : List UInt8} (hv : v.length = 18) (hw : w.length = 18)
    (h : ∀ i < 18, v.getD i 0 = w.getD i 0) : (v == w) = true := by
  rw [beq_iff_eq]
  apply List.ext_getElem (by rw [hv, hw])
  intro i h1 h2
  have := h i (by omega)
  rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, Option.getD_some,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some] at this

/-! ## The loop test -/

variable [NativeRustcArm.Host] {r : Run}

/-- **The loop test**: from `b54` at level `z` with the node `v`, back at `b48` at level `z + 1`
below level 31, else at `b55` with the node in its registers. -/
theorem next (hp : Placed code r.k) (hpre : r.Pre) {z : Nat} {v : List UInt8}
    (hv : v.length = 18) {m : MachineData} (h : AtNode r z v m) :
    Eventually (step1 NativeRustcArm.Host.exe)
      (fun st ↦ (z + 1 < 32 ∧ st.pc = r.pc b48Offset ∧ r.AtFold (z + 1) v st.data) ∨
        (z = 31 ∧ st.pc = r.pc (b55Offset + 3 * 0) ∧ Cmp r 0 v st.data)) ⟨m, r.pc b54Offset⟩ := by
  obtain ⟨hz, hK, hV⟩ := h
  have hwf := r.frame_wf hpre hK.frame (fun _ ↦ 0)
  refine blk r hp b54_in_code (List.cons_ne_nil _ _) run_b54 hwf (post_match hpre hK)
    fun st hm hpc ↦ .done _ ?_
  have hd := hm.dmem_eq hwf rfl
  have hF := Run.Frame.of_match r hpre hK.frame hm hwf rfl rfl (by decide)
  have hI : r.Inputs st.data := ⟨hd ▸ hK.inputs.1, hd ▸ hK.inputs.2⟩
  have hregs := regs_load hm (o := 3328) (by decide) hv hV
  have hc : (SBool.cmp .eq .W64 (.reg .X20) (.lit 32)).not.eval (r.env m) = decide (z + 1 ≠ 32) := by
    simp only [SBool.eval, CmpOp.apply, low_W64, Sym.eval, Env.ofMachine_regs]
    rw [hK.x20]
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
  · refine .inl ⟨hz', ?_, hz', hF, hI, hregs, regIs_reg hm rfl hK.x20, regIs_reg hm rfl hK.x27,
      ?_, regIs_reg hm rfl hK.x19, regIs_reg hm rfl hK.x25, regIs_reg hm rfl hK.x21,
      regIs_reg hm rfl hK.x23, regIs_reg hm rfl hK.x24, regIs_ptr hm rfl, regIs_reg hm rfl hK.x28⟩
    · rw [decide_eq_true (by omega : z + 1 ≠ 32)]
      simp only [↓reduceIte]
      exact labelAt r hp b48_in_code rfl
    · unfold Run.RegIs
      rw [hm.regs .X22 _ rfl]
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, Env.ofMachine_regs]
      rw [hK.x22, show 64 + 18 * (z + 1) = 64 + 18 * z + 18 by omega]
      exact r.off_add _ 18
  · refine .inr ⟨by omega, ?_, cmp_zero hv hF hI hregs⟩
    rw [decide_eq_false (by omega : ¬(z + 1 ≠ 32))]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [b54_next]
    rfl

/-! ## The comparison -/

/-- **Block `k` of the comparison**: to `b74` if the node's byte `k` is not the root's, else to
block `k + 1`. -/
theorem cmp_step (hp : Placed code r.k) (hpre : r.Pre) {k : Nat} (hk : k < 18) {v : List UInt8}
    {m : MachineData} (h : Cmp r k v m) :
    Eventually (step1 NativeRustcArm.Host.exe)
      (fun st ↦ (v.getD k 0 ≠ r.pk.merkleRoot.getD k 0 ∧ st.pc = r.pc b74Offset ∧
          r.Frame st.data) ∨
        (v.getD k 0 = r.pk.merkleRoot.getD k 0 ∧ st.pc = r.pc (b55Offset + 3 * (k + 1)) ∧
          Cmp r (k + 1) v st.data))
      ⟨m, r.pc (b55Offset + 3 * k)⟩ := by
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
  have hload : (r.env m).load 0 (24 + k) 1 = (r.pk.merkleRoot.getD k 0).toUInt64.toBitVec := by
    rw [Env.load_of_bytesAt (env := r.env m) (r := 0) (off := 24 + k) (n := 1)
      (bs := [r.pk.merkleRoot[k]]) rfl hb, ofInt_ofBytes_single, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hkr, Option.getD_some]
  have hc : (SBool.cmp .eq .W32 (.reg (nodeRegs.getD k .X0)) (.load 0 (24 + k) 1)).not.eval
      (r.env m) = !(v.getD k 0 == r.pk.merkleRoot.getD k 0) := by
    simp only [SBool.eval, CmpOp.apply, Sym.eval, Env.ofMachine_regs]
    rw [hR k le_rfl hk, hload, low_beq]
  rw [pc_cond hpc, hc, labelAt r hp b74_in_code rfl, cmp_length k hk]
  by_cases he : v.getD k 0 = r.pk.merkleRoot.getD k 0
  · refine .inr ⟨he, ?_, hv, hF', ⟨hd ▸ hI.1, hd ▸ hI.2⟩, fun i hi1 hi2 ↦ ?_⟩
    · simp only [he, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rw [show b55Offset + 3 * k + 3 = b55Offset + 3 * (k + 1) by omega]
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
    ∀ n k, k + n = 18 → ∀ m, Cmp r k v m →
      (∀ i < k, v.getD i 0 = r.pk.merkleRoot.getD i 0) →
      Eventually (step1 NativeRustcArm.Host.exe) (r.Done (v == r.pk.merkleRoot))
        ⟨m, r.pc (b55Offset + 3 * k)⟩ := by
  intro n
  induction n with
  | zero =>
    intro k hk m h hpre'
    obtain rfl : k = 18 := by omega
    obtain ⟨hv, hF, -, -⟩ := h
    have heq : (v == r.pk.merkleRoot) = true := beq_of_getD hv length_root hpre'
    rw [heq, ← b73Offset_eq]
    have hwf := r.frame_wf hpre hF (fun _ ↦ 0)
    have hm0 : Match (r.env m) cmpS m :=
      r.match_frame hpre hF ⟨known_ptr hF.2.1, trivial⟩ trivial trivial trivial
    refine blk r hp b73_in_code (List.cons_ne_nil _ _) run_b73 hwf hm0 fun st hm hpc ↦
      pc_at ((show st.pc = _ from hpc).trans (labelAt r hp b75_in_code rfl))
        (done_of_epilogue r hp hpre st.data (Run.Frame.of_match r hpre hF hm hwf rfl rfl
          (by decide)) ?_)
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
