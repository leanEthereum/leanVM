module

public import NativeRustcArm.XmssVerify.Parse.Exec

/-!
# The parse, part 1: the prologue and the key (`b0`)

`b0a` saves X29, X30, X28 ... X19 at `4688`, sets X29 there, probes and allocates the frame, and
loads the key's first 16 bytes; `b0b` loads the leaf index and points X12 at the raw signature's
byte 20; `b0c` stores the key at `16` and sets the registers of the chain values' copy loop:
`Copy r 0` at `b1` (`head_spec`).
-/

namespace NativeRustcArm.XmssVerifyProof.Parse

open NativeRustc NativeRustc.Xmss NativeRustcArm.Sym NativeRustcArm.Xmss.XmssVerify
  LeanVM.Protocol.KeccakHash Native.Keccak

@[expose] public section

/-- **The chain values' copy loop at turn `i`**: the frame, the key at `16`, the first `i` chain
values' raw bytes at `2704`; X10 the next chain value's offset in the raw signature `20 + 16 i`,
X11 the frame's `2704`, X12 the next chain value's address, X2 the raw signature, X8 the frame's
`60`, X19 the message, X21 the leaf index, X25 the frame's `4528`, X26 the key. -/
def Copy (r : Run) (i : Nat) (m : MachineData) : Prop :=
  r.Frame m ∧ BytesAt m.dmem (r.off 16) r.pkB ∧ BytesAt m.dmem (r.off 2704) (slice r.sigB 20 (16 * i)) ∧
    Run.RegIs m .X10 (BitVec.ofNat 64 (20 + 16 * i)) ∧ Run.RegIs m .X11 (r.off 2704) ∧
    Run.RegIs m .X12 (r.sigPtr + BitVec.ofNat 64 (20 + 16 * i)) ∧ Run.RegIs m .X2 r.sigPtr ∧
    Run.RegIs m .X8 (r.off 60) ∧ Run.RegIs m .X19 r.msgPtr ∧
    Run.RegIs m .X21 r.e.toUInt64.toBitVec ∧ Run.RegIs m .X25 (r.off 4528) ∧
    Run.RegIs m .X26 (r.off 16)

end

public section

variable (r : Run) [NativeRustcArm.Host]

/-- **`b0`**: from the entry, `Copy r 0` at `b1`. -/
theorem head_spec (hp : Placed code r.k) (hpre : r.Pre) :
    Eventually (step1 NativeRustcArm.Host.exe) (fun st ↦ st.pc = r.pc b1Offset ∧ Copy r 0 st.data)
      ⟨r.m0, r.pc b0Offset⟩ := by
  -- `b0a`: the prologue, the probe, the key's first 16 bytes
  obtain ⟨hpkB, hpkw, hpkA⟩ := r.pre_pk hpre
  have hpkm : Mapped r.m0.dmem r.pkPtr 32 := fun i hi ↦ by
    rw [hpkB i (by rw [r.hpk]; exact hi)]; rfl
  have hwfA := wf_frame_ext r hpre (fun _ h ↦ h) hpkm hpkw hpkA (fun _ ↦ 0)
  have hmA : Match (Env.ofMachine r.m0 [(r.base, 4784), (r.pkPtr, 32)]) aS r.m0 :=
    match_ofMachine ⟨rfl, fun _ ↦ r.base_aligned hpre, rfl, fun h ↦ absurd h (by decide), trivial⟩
      (r.base_add_frame hpre).symm
      ⟨by show _ = r.pkPtr + BitVec.ofInt 64 0; rw [add_ofInt_zero]; rfl, trivial⟩
      trivial trivial trivial
  have eqA : ∀ o, o + 8 ≤ 32 → (Env.ofMachine r.m0 [(r.base, 4784), (r.pkPtr, 32)]).load 1 o 8 =
      BitVec.ofInt 64 (Int.ofBytes ((r.pkB.drop o).take 8)) := fun o ho ↦ Run.load_pk r hpkB ho
  refine blk r hp (infix_take b0_in_code) (by decide) run_b0a hwfA hmA fun st1 hm1 hpc1 ↦ ?_
  have hd1 : [(r.base, 4784), (r.pkPtr, 32)][0]? = some (r.base, 4784) := rfl
  have hF1 : r.Frame st1.data := by
    refine ⟨(hm1.sp.trans (eval_ptrN hd1 0)).trans (add_ofNat_zero _),
      (hm1.regs .X29 _ rfl).trans (eval_ptrN hd1 4688), ?_,
      SameOutside.mono (sameOutside_hull hm1 hwfA hd1 (lo := 4688) (hi := 4784) le_rfl (by decide))
        fun _ hp ↦ area_of_inRange r hpre (a := 4688) (n := 96) le_rfl hp,
      hm1.kept hwfA⟩
    unfold savedBytes
    refine bytesAt_words _ fun i hi ↦ ?_
    simp only [List.length_map, List.length_cons, List.length_nil] at hi
    rw [Run.off_add]
    interval_cases i
    · exact bytesAt_regW hm1 hd1 (x := .X29) (by decide) (by decide)
    · exact bytesAt_regW hm1 hd1 (x := .X30) (by decide) (by decide)
    · exact bytesAt_regW hm1 hd1 (x := .X28) (by decide) (by decide)
    · exact bytesAt_regW hm1 hd1 (x := .X27) (by decide) (by decide)
    · exact bytesAt_regW hm1 hd1 (x := .X26) (by decide) (by decide)
    · exact bytesAt_regW hm1 hd1 (x := .X25) (by decide) (by decide)
    · exact bytesAt_regW hm1 hd1 (x := .X24) (by decide) (by decide)
    · exact bytesAt_regW hm1 hd1 (x := .X23) (by decide) (by decide)
    · exact bytesAt_regW hm1 hd1 (x := .X22) (by decide) (by decide)
    · exact bytesAt_regW hm1 hd1 (x := .X21) (by decide) (by decide)
    · exact bytesAt_regW hm1 hd1 (x := .X20) (by decide) (by decide)
    · exact bytesAt_regW hm1 hd1 (x := .X19) (by decide) (by decide)
  -- `b0b`: the leaf index
  obtain ⟨hsm, hsw⟩ := r.sig_mapped hpre hF1
  have hwfB : (Env.ofMachine st1.data [(r.sigPtr, 1556)]).WF :=
    Env.wf_of ⟨⟨hsm, hsw⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hmB : Match (Env.ofMachine st1.data [(r.sigPtr, 1556)]) bS st1.data :=
    match_ofMachine ⟨rfl, fun h ↦ absurd h (by decide), trivial⟩ rfl
      ⟨(hm1.regs .X2 _ rfl).trans
        (by show _ = r.sigPtr + BitVec.ofInt 64 0; rw [add_ofInt_zero]; rfl), trivial⟩
      trivial trivial trivial
  refine pc_at hpc1 (blk r hp (j := b0Offset + 12) (infix_take (infix_drop b0_in_code (by decide)))
    (by decide) run_b0b hwfB hmB fun st2 hm2 hpc2 ↦ ?_)
  have hF2 : r.Frame st2.data := frame_of_same r hF1 (hm2.dmem_eq hwfB rfl)
    (Match.sp_eq hmB hm2 rfl) (Match.reg_eq hmB hm2 rfl rfl)
  -- `b0c`: the key stored, the registers
  have hpk2 := r.pk_bytesAt hpre hF2
  have hpkm2 : Mapped st2.data.dmem r.pkPtr 32 := fun i hi ↦ by
    rw [hpk2 i (by rw [r.hpk]; exact hi)]; rfl
  have hwfC := wf_frame_ext r hpre hF2.2.2.2.2 hpkm2 hpkw hpkA (fun _ ↦ 0)
  have eqC : ∀ o, o + 8 ≤ 32 → (Env.ofMachine st2.data [(r.base, 4784), (r.pkPtr, 32)]).load 1 o 8 =
      BitVec.ofInt 64 (Int.ofBytes ((r.pkB.drop o).take 8)) := fun o ho ↦ Run.load_pk r hpk2 ho
  have hmC : Match (Env.ofMachine st2.data [(r.base, 4784), (r.pkPtr, 32)]) cS st2.data :=
    match_ofMachine ⟨rfl, fun _ ↦ r.base_aligned hpre, rfl, fun h ↦ absurd h (by decide), trivial⟩
      (by rw [hF2.1]; exact ((eval_ptrN hd1 0).trans (add_ofNat_zero _)).symm)
      ⟨by dsimp only; rw [Match.reg_eq hmB hm2 (r := .X0) rfl rfl]; exact hm1.regs .X0 _ rfl,
        by
          dsimp only
          rw [Match.reg_eq hmB hm2 (r := .X29) rfl rfl]
          exact (hm1.regs .X29 _ rfl).trans ((eval_ptrN hd1 4688).trans (eval_ptrN hd1 4688).symm),
        by
          dsimp only
          rw [Match.reg_eq hmB hm2 (r := .X9) rfl rfl]
          exact (hm1.regs .X9 _ rfl).trans ((eqA 0 (by decide)).trans (eqC 0 (by decide)).symm),
        by
          dsimp only
          rw [Match.reg_eq hmB hm2 (r := .X10) rfl rfl]
          exact (hm1.regs .X10 _ rfl).trans ((eqA 8 (by decide)).trans (eqC 8 (by decide)).symm),
        trivial⟩
      trivial trivial trivial
  refine pc_at hpc2 (blk r hp (j := b0Offset + 14) (infix_drop b0_in_code (by decide))
    (by decide) run_b0c hwfC hmC fun st3 hm3 hpc3 ↦ ?_)
  have hF3 : r.Frame st3.data :=
    hF2.of_block ((hm3.sp.trans (eval_ptrN hd1 0)).trans (add_ofNat_zero _))
      ((hm3.regs .X29 _ rfl).trans (eval_ptrN hd1 4688))
      (sameOutside_hull hm3 hwfC hd1 (lo := 16) (hi := 48) (by decide) (by decide))
      (fun _ hp ↦ r.inRange_off hpre (a := 16) (n := 32) (by decide) hp) (hm3.kept hwfC)
  have hpk3 : BytesAt st3.data.dmem (r.off 16) r.pkB :=
    copy hm3 hd1 (o := 16) (r' := 1) (o' := 0) (n := 32) (by decide) (by decide) r.hpk
      (by rw [add_ofNat_zero]; exact hpk2)
  refine .done _ ⟨hpc3, hF3, hpk3, fun i hi ↦ by simp [slice] at hi,
    hm3.regs .X10 _ rfl, (hm3.regs .X11 _ rfl).trans (eval_ptrN hd1 2704),
    (hm3.regs .X12 _ rfl).trans ((hm2.regs .X12 _ rfl).trans (eval_ptrN rfl 20)),
    (hm3.regs .X2 _ rfl).trans
      ((congrArg UInt64.toBitVec (Match.reg_eq hmB hm2 rfl rfl)).trans (hm1.regs .X2 _ rfl)),
    (hm3.regs .X8 _ rfl).trans (eval_ptrN hd1 60),
    (hm3.regs .X19 _ rfl).trans
      ((congrArg UInt64.toBitVec (Match.reg_eq hmB hm2 rfl rfl)).trans (hm1.regs .X1 _ rfl)),
    (hm3.regs .X21 _ rfl).trans ((hm2.regs .X21 _ rfl).trans (Run.load_e r (r.sig_bytesAt hpre hF1))),
    (hm3.regs .X25 _ rfl).trans (eval_ptrN hd1 4528),
    (hm3.regs .X26 _ rfl).trans (eval_ptrN hd1 16)⟩

end

end NativeRustcArm.XmssVerifyProof.Parse
