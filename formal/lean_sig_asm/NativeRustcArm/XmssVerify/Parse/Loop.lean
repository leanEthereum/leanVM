module

public import NativeRustcArm.XmssVerify.Parse.Head

/-!
# The parse, part 2: the chain values' copy loop (`b1`)

Turn `i < 80` copies the raw signature's 20 bytes at `20 + 20 i` (chain value `i`) to the frame's
`4456 + 20 i`, with region 0 those 20 bytes of the frame and region 1 those of the raw signature
(`turn_spec`); from `Copy r 0` at `b1` the loop reaches `Copy r 80` at `b2` (`copy_loop`).
-/

namespace NativeRustcArm.XmssVerifyProof.Parse

open NativeRustc NativeRustc.Xmss NativeRustcArm.Sym NativeRustcArm.Xmss.XmssVerify
  LeanVM.Protocol.KeccakHash

public section

variable (r : Run) [NativeRustcArm.Host]

/-- After the loop: `Copy r 80` at `b2`. -/
@[expose] def CopyDone (st : MachineState) : Prop :=
  st.pc = r.pc b2Offset ∧ Copy r 80 st.data

omit [NativeRustcArm.Host] in
theorem off_add (i : Nat) :
    r.off 4456 + BitVec.ofNat 64 (20 * i) = r.off (4456 + 20 * i) := by
  rw [Run.off_add]

omit [NativeRustcArm.Host] in
theorem sig_add (a : BitVec 64) (i : Nat) :
    a + BitVec.ofNat 64 (20 * i) = a + BitVec.ofNat 64 (20 + 20 * i) + BitVec.ofInt 64 (-20) := by
  rw [BitVec.ofNat_add, show BitVec.ofInt 64 (-20) = -BitVec.ofNat 64 20 from by decide]
  bv_omega

omit [NativeRustcArm.Host] in
theorem ofNat_add20 (a : BitVec 64) (i : Nat) :
    a + BitVec.ofNat 64 (20 + 20 * i) + BitVec.ofInt 64 20 = a + BitVec.ofNat 64 (20 + 20 * (i + 1)) := by
  rw [show BitVec.ofInt 64 20 = BitVec.ofNat 64 20 from rfl, BitVec.add_assoc, ← BitVec.ofNat_add]
  congr 2

/-- **Turn `i` of the chain values' copy.** -/
theorem turn_spec (hp : Placed code r.k) (hpre : r.Pre) {i : Nat} (hi : i < 80)
    {m : MachineData} (h : Copy r i m) :
    Eventually (step1 NativeRustcArm.Host.exe)
      (fun st ↦ CopyDone r st ∨ (i + 1 < 80 ∧ st.pc = r.pc b1Offset ∧ Copy r (i + 1) st.data))
      ⟨m, r.pc b1Offset⟩ := by
  obtain ⟨hF, hpk, hch, h8, h9, h22, h19, h20, h21, h24, h25, h27, h14⟩ := h
  obtain ⟨hfm, hfw⟩ := r.frame_mapped hpre hF (a := 4456 + 20 * i) (n := 20) (by omega)
  obtain ⟨hsm, hsw⟩ := sig_sub r hpre hF (s := 20 + 20 * i) (k := 20) (by omega) (by decide)
  have hA : Apart (r.off (4456 + 20 * i)) 20 (r.sigPtr + BitVec.ofNat 64 (20 + 20 * i)) 20 :=
    r.apart_off_ext hpre (by omega) (apart_sig r hpre (by omega) (by decide))
  have hwf : (Env.ofMachine m [(r.off (4456 + 20 * i), 20),
      (r.sigPtr + BitVec.ofNat 64 (20 + 20 * i), 20)]).WF :=
    Env.wf_of ⟨⟨hfm, hfw⟩, ⟨hsm, hsw⟩, trivial⟩ (List.pairwise_pair.mpr hA)
  have hd0 : [(r.off (4456 + 20 * i), 20), (r.sigPtr + BitVec.ofNat 64 (20 + 20 * i), 20)][0]? =
      some (r.off (4456 + 20 * i), 20) := rfl
  have hd1 : [(r.off (4456 + 20 * i), 20), (r.sigPtr + BitVec.ofNat 64 (20 + 20 * i), 20)][1]? =
      some (r.sigPtr + BitVec.ofNat 64 (20 + 20 * i), 20) := rfl
  have hm : Match (Env.ofMachine m [(r.off (4456 + 20 * i), 20),
      (r.sigPtr + BitVec.ofNat 64 (20 + 20 * i), 20)]) turnS m :=
    match_ofMachine ⟨rfl, fun h ↦ absurd h (by decide), rfl, fun h ↦ absurd h (by decide), trivial⟩
      rfl trivial trivial trivial
      ⟨by
        dsimp only
        sym_simp
        rw [Env.ofMachine_regs, Env.ofMachine_regs, h8, h9, Env.base_ofMachine _ _ _ hd0]
        rw [add_ofInt_zero]
        exact off_add r i, by
        dsimp only
        sym_simp
        rw [Env.ofMachine_regs, Env.ofMachine_regs, h8, h22, Env.base_ofMachine _ _ _ hd1]
        exact sig_add _ _, trivial⟩
  refine blk r hp b1_in_code (List.cons_ne_nil _ _) run_b1 hwf hm fun st hm' hpc ↦ ?_
  have hout : SameOutside m.dmem st.data.dmem (InRange (r.off (4456 + 20 * i)) 20) := by
    have := sameOutside_hull hm' hwf hd0 (lo := 0) (hi := 20) le_rfl (by decide)
    rwa [add_ofNat_zero] at this
  have hF' : r.Frame st.data :=
    hF.of_block (hm'.sp.trans hF.1) ((hm'.regs .X29 _ rfl).trans hF.2.1) hout
      (fun _ hp ↦ r.inRange_off hpre (a := 4456 + 20 * i) (n := 20) (by omega) hp) (hm'.kept hwf)
  have hlen := Run.length_sl r (a := 20) (n := 20 * i) (by omega)
  have hnew : BytesAt st.data.dmem (r.off (4456 + 20 * i)) (slice r.sigB (20 + 20 * i) 20) := by
    have := copy hm' hd0 (o := 0) (r' := 1) (o' := 0) (n := 20) le_rfl (by decide)
      (Run.length_sl r (a := 20 + 20 * i) (n := 20) (by omega))
      (by
        rw [add_ofNat_zero, Env.base_ofMachine _ _ _ hd1]
        exact bytesAt_slice (r.sig_bytesAt hpre hF) (20 + 20 * i) 20 (by rw [r.hsig]; omega))
    rwa [add_ofNat_zero] at this
  have hch' : BytesAt st.data.dmem (r.off 4456) (slice r.sigB 20 (20 * (i + 1))) := by
    rw [Nat.mul_succ, slice_add]
    exact BytesAt.cat (keep r hpre hch hout (by left; omega) (by omega) (by omega)) hnew
      (by rw [hlen])
  have h8' : Run.RegIs st.data .X8 (BitVec.ofNat 64 (20 * (i + 1))) := by
    unfold Run.RegIs
    rw [hm'.regs .X8 _ rfl]
    sym_simp
    rw [Env.ofMachine_regs, h8, ← BitVec.ofNat_add]
    congr 1
  have hC : Copy r (i + 1) st.data :=
    ⟨hF', keep r hpre hpk hout (by rw [r.hpk]; left; omega) (by rw [r.hpk]; omega) (by omega), hch',
      h8', regIs_keep hm' rfl h9, regIs_keep hm' rfl h22, regIs_keep hm' rfl h19,
      regIs_keep hm' rfl h20, regIs_keep hm' rfl h21, regIs_keep hm' rfl h24,
      regIs_keep hm' rfl h25, regIs_keep hm' rfl h27, regIs_keep hm' rfl h14⟩
  have hcond := pc_cond hpc
  sym_simp at hcond
  rw [Env.ofMachine_regs, h8, ← BitVec.ofNat_add] at hcond
  by_cases hl : i + 1 < 80
  · have hne : (BitVec.ofNat 64 (20 * i + 20) == BitVec.ofNat 64 1600) = false := by
      rw [beq_eq_false_iff_ne]
      intro he
      have := congrArg BitVec.toNat he
      simp only [BitVec.toNat_ofNat] at this
      omega
    simp only [hne, Bool.not_false, ↓reduceIte] at hcond
    rw [labelAt r hp b1_in_code rfl] at hcond
    exact .done _ (Or.inr ⟨hl, hcond, hC⟩)
  · obtain rfl : i = 79 := by omega
    simp only [show (BitVec.ofNat 64 (20 * 79 + 20) == BitVec.ofNat 64 1600) = true from rfl,
      Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcond
    exact .done _ (Or.inl ⟨hcond, hC⟩)

/-- **The chain values' copy loop**: from `Copy r 0` at `b1`, `CopyDone` at `b2`. -/
theorem copy_loop (hp : Placed code r.k) (hpre : r.Pre) {st : MachineState}
    (h : st.pc = r.pc b1Offset ∧ Copy r 0 st.data) :
    Eventually (step1 NativeRustcArm.Host.exe) (CopyDone r) st :=
  count_loop (P := fun i st ↦ st.pc = r.pc b1Offset ∧ Copy r i st.data) 80
    (fun i st hi ⟨hpc, h⟩ ↦ by
      obtain ⟨m, pc⟩ := st
      simp only at hpc
      subst hpc
      exact turn_spec r hp hpre hi h) (by decide) h

end

end NativeRustcArm.XmssVerifyProof.Parse
