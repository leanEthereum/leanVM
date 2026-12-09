module

public import NativeRustcArm.SphincsVerify.Parse.Call
public meta import NativeRustcArm.Code.Sphincs.SphincsVerify.Part0
public meta import NativeRustcArm.Code.Sphincs.SphincsVerify.Part1

/-!
# The parse, part 1: the prologue and initial copies (`b0` to `b2`)

`b0` saves X29, X30, X28 ... X19 at `SP₀ - 96` and points X29 there; the probe loop `b1` lowers SP
a page at a time (5 turns, region 0 the 16 bytes at the new SP); `b2` allocates the last 1104
bytes, copies `pk` (32 bytes from X0) to `448` (`b2a`) and `R` (16 bytes from X2) to `20048`
(`b2b`), and initializes the openings' loop registers (`AtOpen 0` at `b3`).
-/

namespace NativeRustcArm.SphincsVerifyProof.Parse

open NativeRustc NativeRustc.Sphincs NativeRustcArm.Sym NativeRustcArm.Sphincs.SphincsVerify
  LeanVM.Protocol.KeccakHash

@[expose] public section

/-- At the entry: region 0 the frame, SP its top. -/
def entryS : SState := init [(25776, true)] (.ptr 0 25776)

/-- In the probe loop: region 0 the 16 bytes at the next page, SP a page above them. -/
def probeS : SState := init [(16, true)] (.ptr 0 4096)

/-- In the probe loop after `t` turns. -/
def Probe (r : Run) (t : Nat) (m : MachineData) : Prop :=
  t ≤ 6 ∧ m.regs.SP.toBitVec = r.off (25680 - 4096 * t) ∧ Run.RegIs m .X9 (r.off 1104) ∧
    Run.RegIs m .X29 (r.off 25680) ∧ m.regs.getXReg .X0 = r.m0.regs.getXReg .X0 ∧
    m.regs.getXReg .X1 = r.m0.regs.getXReg .X1 ∧ m.regs.getXReg .X2 = r.m0.regs.getXReg .X2 ∧
    BytesAt m.dmem (r.off 25680) (savedBytes r.m0) ∧
    SameOutside r.m0.dmem m.dmem (InRange (r.off 25680) 96) ∧ Kept r.m0.dmem m.dmem

end

-- One declaration at a time, to bound the memory of this module's kernel checks, as the generated modules do (`RustcIngest.Core.sequential`).
set_option Elab.async false

sym_block run_b0 := exec b0 entryS
sym_block run_b1 := exec b1 probeS

public section

theorem ofInt_ofNat (n : Nat) : BitVec.ofInt 64 (n : Int) = BitVec.ofNat 64 n := by
  simp

variable (r : Run)

theorem base_add (a : Nat) : r.base + BitVec.ofInt 64 (a : Int) = r.off a := by
  rw [ofInt_ofNat]; rfl

theorem off_add_int (a b : Nat) : r.off a + BitVec.ofInt 64 (b : Int) = r.off (a + b) := by
  rw [ofInt_ofNat, off_add]

theorem off_inj [Labels] (hpre : r.Pre) {a b : Nat} (ha : a ≤ 25776) (hb : b ≤ 25776) :
    r.off a = r.off b ↔ a = b := by
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    rwa [r.off_toNat hpre ha, r.off_toNat hpre hb, Nat.add_left_cancel_iff] at this
  · rintro rfl; rfl

theorem infix_take {α : Type} {l m : List α} {k n : Nat} (h : l.IsInfixAt m k) :
    (l.take n).IsInfixAt m k := by
  obtain ⟨t, ht⟩ := h
  refine ⟨l.drop n ++ t, ?_⟩
  rw [← List.append_assoc, List.take_append_drop, ht]

theorem infix_drop {α : Type} {l m : List α} {k n : Nat} (h : l.IsInfixAt m k) (hn : n ≤ l.length) :
    (l.drop n).IsInfixAt m (k + n) := by
  obtain ⟨t, ht⟩ := h
  refine ⟨t, ?_⟩
  rw [← List.drop_drop, ← ht, List.drop_append_of_le_length hn]

variable [NativeRustcArm.Host]

/-- **`b0`**: the saved registers, X29 and SP at `25680`, X9 `1104`. -/
theorem b0_spec (hp : Placed code r.k) (hpre : r.Pre) :
    Eventually (step1 NativeRustcArm.Host.exe) (fun st ↦ st.pc = r.pc NativeRustcArm.Sphincs.SphincsVerify.b1Offset ∧ Probe r 0 st.data)
      ⟨r.m0, r.pc NativeRustcArm.Sphincs.SphincsVerify.b0Offset⟩ := by
  have hk : b0.IsInfixAt NativeRustcArm.Host.prog (r.k + NativeRustcArm.Sphincs.SphincsVerify.b0Offset) := b0_in_code.trans hp.1 (List.cons_ne_nil _ _)
  have hfm := frame_mapped0 r hpre (Kept.refl _) (a := 0) (n := 25776) (by decide)
  rw [Run.off_zero] at hfm
  have hwf : (Env.ofMachine r.m0 [(r.base, 25776)]).WF :=
    Env.wf_of ⟨hfm, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match (Env.ofMachine r.m0 [(r.base, 25776)]) entryS r.m0 :=
    match_ofMachine ⟨rfl, fun _ ↦ r.base_aligned hpre, trivial⟩
      (by
        show _ = r.base + BitVec.ofInt 64 (25776 : Nat)
        rw [ofInt_ofNat]
        simp [Run.base, frameSize])
      trivial trivial trivial trivial
  refine exec_then hk run_b0 hwf hm fun st hm' hpc ↦ .done _ ⟨hpc, by decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hm'.sp.trans (base_add r 25680)
  · exact (hm'.regs .X9 _ rfl).trans (base_add r 1104)
  · exact (hm'.regs .X29 _ rfl).trans (base_add r 25680)
  · exact UInt64.toBitVec_inj.mp (hm'.regs .X0 _ rfl)
  · exact UInt64.toBitVec_inj.mp (hm'.regs .X1 _ rfl)
  · exact UInt64.toBitVec_inj.mp (hm'.regs .X2 _ rfl)
  · have hb : (Env.ofMachine r.m0 [(r.base, 25776)]).regions[0]? = some (r.base, 25776) := rfl
    refine bytesAt_words _ fun i hi ↦ ?_
    simp only [List.length_map, List.length_cons, List.length_nil] at hi
    rw [off_add]
    interval_cases i
    · exact bytesAt_reg (x := .X29) hm' hb (by decide) rfl
    · exact bytesAt_reg (x := .X30) hm' hb (by decide) rfl
    · exact bytesAt_reg (x := .X28) hm' hb (by decide) rfl
    · exact bytesAt_reg (x := .X27) hm' hb (by decide) rfl
    · exact bytesAt_reg (x := .X26) hm' hb (by decide) rfl
    · exact bytesAt_reg (x := .X25) hm' hb (by decide) rfl
    · exact bytesAt_reg (x := .X24) hm' hb (by decide) rfl
    · exact bytesAt_reg (x := .X23) hm' hb (by decide) rfl
    · exact bytesAt_reg (x := .X22) hm' hb (by decide) rfl
    · exact bytesAt_reg (x := .X21) hm' hb (by decide) rfl
    · exact bytesAt_reg (x := .X20) hm' hb (by decide) rfl
    · exact bytesAt_reg (x := .X19) hm' hb (by decide) rfl
  · exact sameOutside_hull hm' hwf (lo := 25680) (hi := 25776) rfl le_rfl rfl
  · exact hm'.kept hwf

/-- **The probe loop**: from `t ≤ 4` turns, the next turn; after the fifth, `b2`. -/
theorem b1_spec (hp : Placed code r.k) (hpre : r.Pre) {t : Nat} (ht : t ≤ 5) {m : MachineData}
    (h : Probe r t m) :
    Eventually (step1 NativeRustcArm.Host.exe) (fun st ↦ (st.pc = r.pc NativeRustcArm.Sphincs.SphincsVerify.b2Offset ∧ Probe r 6 st.data) ∨
      ∃ n' < 5 - t, ∃ t', t' ≤ 5 ∧ n' = 5 - t' ∧ st.pc = r.pc NativeRustcArm.Sphincs.SphincsVerify.b1Offset ∧ Probe r t' st.data)
      ⟨m, r.pc NativeRustcArm.Sphincs.SphincsVerify.b1Offset⟩ := by
  obtain ⟨-, hsp, h9, h29, h0, h1, h2, hsv, hso, hkp⟩ := h
  obtain ⟨a, ha⟩ : ∃ a, 25680 - 4096 * (t + 1) = a := ⟨_, rfl⟩
  have ha' : a + 4096 = 25680 - 4096 * t := by omega
  have ha16 : a % 16 = 0 := by omega
  have hk : b1.IsInfixAt NativeRustcArm.Host.prog (r.k + NativeRustcArm.Sphincs.SphincsVerify.b1Offset) := b1_in_code.trans hp.1 (List.cons_ne_nil _ _)
  have hfm := frame_mapped0 r hpre hkp (a := a) (n := 16) (by omega)
  have hwf : (Env.ofMachine m [(r.off a, 16)]).WF :=
    Env.wf_of ⟨hfm, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match (Env.ofMachine m [(r.off a, 16)]) probeS m :=
    match_ofMachine ⟨rfl, fun _ ↦ off_aligned r hpre (by omega) (by omega), trivial⟩
      (by
        show _ = r.off a + BitVec.ofInt 64 (4096 : Nat)
        rw [off_add_int, hsp, ha'])
      trivial trivial trivial trivial
  refine exec_then hk run_b1 hwf hm fun st hm' hpc ↦ ?_
  have hd : st.data.dmem = m.dmem := hm'.dmem_eq hwf rfl
  have hP : Probe r (t + 1) st.data := by
    rw [Probe, ha]
    refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_, hd ▸ hsv, hd ▸ hso, hd ▸ hkp⟩
    · exact hm'.sp.trans (eval_ptr_off r (i := 0) rfl 0)
    · exact (hm'.regs .X9 _ rfl).trans h9
    · exact (hm'.regs .X29 _ rfl).trans h29
    · rw [← h0]; exact UInt64.toBitVec_inj.mp (hm'.regs .X0 _ rfl)
    · rw [← h1]; exact UInt64.toBitVec_inj.mp (hm'.regs .X1 _ rfl)
    · rw [← h2]; exact UInt64.toBitVec_inj.mp (hm'.regs .X2 _ rfl)
  have hc : ∀ env : Env, env = Env.ofMachine m [(r.off a, 16)] →
      (SBool.not (SBool.cmp CmpOp.eq RegWidth.W64 (ptr 0 0)
        (un (UnOp.extend { type := ExtendType.UXTX, amount := ExtendAmount.E0 }) RegWidth.W64
          (reg XReg.X9)))).eval env = !decide (t = 5) := by
    rintro env rfl
    have e1 : (ptr 0 0 : Sym).eval (Env.ofMachine m [(r.off a, 16)]) =
        r.off a := eval_ptr_off r (i := 0) rfl 0
    have e2 : (un (UnOp.extend { type := ExtendType.UXTX, amount := ExtendAmount.E0 }) RegWidth.W64
        (reg XReg.X9)).eval (Env.ofMachine m [(r.off a, 16)]) = r.off 1104 := by
      show BitVec.ofInt 64 (BitVec.apply_extend (m.regs.getXReg .X9).toBitVec
        { type := ExtendType.UXTX, amount := ExtendAmount.E0 }) = _
      simp only [BitVec.apply_extend, BitVec.unsigned, BitVec.ofInt_natCast, BitVec.ofNat_toNat,
        BitVec.setWidth_eq]
      exact h9
    have e3 : (r.off a == r.off 1104) = decide (t = 5) := by
      rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, off_inj r hpre (by omega) (by decide)]
      omega
    simp only [SBool.eval, CmpOp.apply, Sym.low_W64, e1, e2, e3]
  simp only [PcOk] at hpc
  rw [hc _ rfl] at hpc
  by_cases h4 : t = 5
  · subst h4
    simp only [decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpc
    exact .done _ (Or.inl ⟨hpc, hP⟩)
  · have h4' : (!decide (t = 5)) = true := by simpa using h4
    simp only [h4', ↓reduceIte] at hpc
    rw [hp.label NativeRustcArm.Sphincs.SphincsVerify.label_1_at] at hpc
    exact .done _ (Or.inr ⟨5 - (t + 1), by omega, t + 1, by omega, rfl, hpc, hP⟩)

end

end NativeRustcArm.SphincsVerifyProof.Parse
