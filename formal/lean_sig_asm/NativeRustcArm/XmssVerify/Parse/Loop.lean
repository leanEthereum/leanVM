module

public import NativeRustcArm.XmssVerify.Parse.Head

/-!
# The parse, part 2: the chain values' copy loop (`b1`)

Turn `i < 64` copies the raw signature's 16 bytes at `20 + 16 i` (chain value `i`) to the frame's
`2704 + 16 i`, with region 0 those 16 bytes of the frame and region 1 those of the raw signature
(`turn_spec`); from `Copy r 0` at `b1` the loop reaches `Copy r 64` at `b2`, X9 the last chain
value's address (`copy_loop`).
-/

namespace NativeRustcArm.XmssVerifyProof.Parse

open NativeRustc NativeRustc.Xmss NativeRustcArm.Sym NativeRustcArm.Xmss.XmssVerify
  LeanVM.Protocol.KeccakHash

public section

variable (r : Run) [NativeRustcArm.Host]

/-- After the loop: `Copy r 64` at `b2`, X9 the last chain value's address. -/
@[expose] def CopyDone (st : MachineState) : Prop :=
  st.pc = r.pc b2Offset ∧ Copy r 64 st.data ∧ Run.RegIs st.data .X9 (r.sigPtr + BitVec.ofNat 64 1028)

omit [NativeRustcArm.Host] in
theorem off_add20 (i : Nat) :
    r.off 2704 + BitVec.ofNat 64 (20 + 16 * i) = r.off (2704 + 16 * i) + BitVec.ofInt 64 20 := by
  rw [show BitVec.ofInt 64 20 = BitVec.ofNat 64 20 from rfl, Run.off_add, Run.off_add]
  congr 1
  omega

omit [NativeRustcArm.Host] in
theorem ofNat_add16 (a : BitVec 64) (i : Nat) :
    a + BitVec.ofNat 64 (20 + 16 * i) + BitVec.ofInt 64 16 = a + BitVec.ofNat 64 (20 + 16 * (i + 1)) := by
  rw [show BitVec.ofInt 64 16 = BitVec.ofNat 64 16 from rfl, BitVec.add_assoc, ← BitVec.ofNat_add]
  congr 2

/-- **Turn `i` of the chain values' copy.** -/
theorem turn_spec (hp : Placed code r.k) (hpre : r.Pre) {i : Nat} (hi : i < 64)
    {m : MachineData} (h : Copy r i m) :
    Eventually (step1 NativeRustcArm.Host.exe)
      (fun st ↦ CopyDone r st ∨ (i + 1 < 64 ∧ st.pc = r.pc b1Offset ∧ Copy r (i + 1) st.data))
      ⟨m, r.pc b1Offset⟩ := by
  obtain ⟨hF, hpk, hch, h10, h11, h12, h2, h8, h19, h21, h25, h26⟩ := h
  obtain ⟨hfm, hfw⟩ := r.frame_mapped hpre hF (a := 2704 + 16 * i) (n := 16) (by omega)
  obtain ⟨hsm, hsw⟩ := sig_sub r hpre hF (s := 20 + 16 * i) (k := 16) (by omega) (by decide)
  have hA : Apart (r.off (2704 + 16 * i)) 16 (r.sigPtr + BitVec.ofNat 64 (20 + 16 * i)) 16 :=
    r.apart_off_ext hpre (by omega) (apart_sig r hpre (by omega) (by decide))
  have hwf : (Env.ofMachine m [(r.off (2704 + 16 * i), 16),
      (r.sigPtr + BitVec.ofNat 64 (20 + 16 * i), 16)]).WF :=
    Env.wf_of ⟨⟨hfm, hfw⟩, ⟨hsm, hsw⟩, trivial⟩ (List.pairwise_pair.mpr hA)
  have hd0 : [(r.off (2704 + 16 * i), 16), (r.sigPtr + BitVec.ofNat 64 (20 + 16 * i), 16)][0]? =
      some (r.off (2704 + 16 * i), 16) := rfl
  have hd1 : [(r.off (2704 + 16 * i), 16), (r.sigPtr + BitVec.ofNat 64 (20 + 16 * i), 16)][1]? =
      some (r.sigPtr + BitVec.ofNat 64 (20 + 16 * i), 16) := rfl
  have hm : Match (Env.ofMachine m [(r.off (2704 + 16 * i), 16),
      (r.sigPtr + BitVec.ofNat 64 (20 + 16 * i), 16)]) turnS m :=
    match_ofMachine ⟨rfl, fun h ↦ absurd h (by decide), rfl, fun h ↦ absurd h (by decide), trivial⟩
      rfl ⟨h12.trans ((eval_ptrN hd1 0).trans (add_ofNat_zero _)).symm, trivial⟩ trivial trivial
      ⟨by
        dsimp only
        sym_simp
        rw [Env.ofMachine_regs, Env.ofMachine_regs, h11, h10, Env.base_ofMachine _ _ _ hd0]
        exact off_add20 r i, trivial⟩
  refine blk r hp b1_in_code (List.cons_ne_nil _ _) run_b1 hwf hm fun st hm' hpc ↦ ?_
  have hF' : r.Frame st.data :=
    hF.of_block (hm'.sp.trans hF.1) ((hm'.regs .X29 _ rfl).trans hF.2.1)
      (sameOutside_hull hm' hwf hd0 (lo := 0) (hi := 16) le_rfl (by decide))
      (fun _ hp ↦ r.inRange_off hpre (a := 2704 + 16 * i) (n := 16) (by omega)
        (by rwa [add_ofNat_zero] at hp)) (hm'.kept hwf)
  have hout : SameOutside m.dmem st.data.dmem (InRange (r.off (2704 + 16 * i)) 16) := by
    have := sameOutside_hull hm' hwf hd0 (lo := 0) (hi := 16) le_rfl (by decide)
    rwa [add_ofNat_zero] at this
  have hlen := Run.length_sl r (a := 20) (n := 16 * i) (by omega)
  have hnew : BytesAt st.data.dmem (r.off (2704 + 16 * i)) (slice r.sigB (20 + 16 * i) 16) := by
    have := copy hm' hd0 (o := 0) (r' := 1) (o' := 0) (n := 16) le_rfl (by decide)
      (Run.length_sl r (a := 20 + 16 * i) (n := 16) (by omega))
      (by
        rw [add_ofNat_zero, Env.base_ofMachine _ _ _ hd1]
        exact bytesAt_slice (r.sig_bytesAt hpre hF) (20 + 16 * i) 16 (by rw [r.hsig]; omega))
    rwa [add_ofNat_zero] at this
  have hch' : BytesAt st.data.dmem (r.off 2704) (slice r.sigB 20 (16 * (i + 1))) := by
    rw [Nat.mul_succ, slice_add]
    exact BytesAt.cat (keep r hpre hch hout (by left; omega) (by omega) (by omega)) hnew
      (by rw [hlen])
  have h10' : Run.RegIs st.data .X10 (BitVec.ofNat 64 (20 + 16 * (i + 1))) := by
    unfold Run.RegIs
    rw [hm'.regs .X10 _ rfl]
    sym_simp
    rw [Env.ofMachine_regs, h10, ← BitVec.ofNat_add]
    congr 1
  have h12' : Run.RegIs st.data .X12 (r.sigPtr + BitVec.ofNat 64 (20 + 16 * (i + 1))) := by
    unfold Run.RegIs
    rw [hm'.regs .X12 _ rfl]
    show Env.base _ 1 + _ = _
    rw [Env.base_ofMachine _ _ _ hd1]
    exact ofNat_add16 _ i
  have hC : Copy r (i + 1) st.data :=
    ⟨hF', keep r hpre hpk hout (by rw [r.hpk]; left; omega) (by rw [r.hpk]; omega) (by omega), hch', h10',
      regIs_keep hm' rfl h11, h12', regIs_keep hm' rfl h2, regIs_keep hm' rfl h8,
      regIs_keep hm' rfl h19, regIs_keep hm' rfl h21, regIs_keep hm' rfl h25,
      regIs_keep hm' rfl h26⟩
  have hcond := pc_cond hpc
  sym_simp at hcond
  rw [Env.ofMachine_regs, h10, ← BitVec.ofNat_add] at hcond
  by_cases hl : i + 1 < 64
  · have hne : (BitVec.ofNat 64 (20 + 16 * i + 16) == BitVec.ofNat 64 1044) = false := by
      rw [beq_eq_false_iff_ne]
      intro he
      have := congrArg BitVec.toNat he
      simp only [BitVec.toNat_ofNat] at this
      omega
    simp only [hne, Bool.not_false, ↓reduceIte] at hcond
    rw [labelAt r hp b1_in_code rfl] at hcond
    exact .done _ (Or.inr ⟨hl, hcond, hC⟩)
  · obtain rfl : i = 63 := by omega
    simp only [show (BitVec.ofNat 64 (20 + 16 * 63 + 16) == BitVec.ofNat 64 1044) = true from rfl,
      Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcond
    refine .done _ (Or.inl ⟨hcond, hC, ?_⟩)
    unfold Run.RegIs
    rw [hm'.regs .X9 _ rfl]
    exact (eval_ptrN hd1 0).trans (add_ofNat_zero _)

/-- **The chain values' copy loop**: from `Copy r 0` at `b1`, `CopyDone` at `b2`. -/
theorem copy_loop (hp : Placed code r.k) (hpre : r.Pre) {st : MachineState}
    (h : st.pc = r.pc b1Offset ∧ Copy r 0 st.data) :
    Eventually (step1 NativeRustcArm.Host.exe) (CopyDone r) st :=
  count_loop (P := fun i st ↦ st.pc = r.pc b1Offset ∧ Copy r i st.data) 64
    (fun i st hi ⟨hpc, h⟩ ↦ by
      obtain ⟨m, pc⟩ := st
      simp only at hpc
      subst hpc
      exact turn_spec r hp hpre hi h) (by decide) h

end

end NativeRustcArm.XmssVerifyProof.Parse
