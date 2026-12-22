module

public import NativeRustcArm.XmssVerify.Parse.Glue

/-!
# The parse, part 1: the prologue and the key (`b0`)

`b0a` saves X29, X30, X28 ... X19 at `6512`, sets X29 there, probes and allocates the frame, loads
the key and stores it in rustc's layout at `472` (the root from its byte `20`, then `P`) but for
`P`'s last four bytes, and sets the registers; `b0b` loads the raw signature's first four bytes and
points X9 at its byte `24`; `b0c` stores `P`'s last four bytes at `508` and the signature's first
four, `BE32(e)`, at `468`: `Copy r 0` at `b1` (`head_spec`).
-/

namespace NativeRustcArm.XmssVerifyProof.Parse

open NativeRustc NativeRustc.Xmss NativeRustcArm.Sym NativeRustcArm.Xmss.XmssVerify
  LeanVM.Protocol.KeccakHash Native.Keccak

@[expose] public section

/-- **The chain values' copy loop at turn `i`**: the frame, the key at `472`, `BE32(e)` at `468`,
the first `i` chain values' raw bytes at `4456`; X9 the next chain value's address in the raw
signature, X10 its offset `24 + 20 i`, X11 the frame's `4456`, X19 the message, X20 the key, X21 the
raw signature, X22 the key's root, X23 the frame's `6144`, X26 its `2856`, X15 its `2776`. -/
def Copy (r : Run) (i : Nat) (m : MachineData) : Prop :=
  r.Frame m ∧ BytesAt m.dmem (r.off 472) r.keyMem ∧ BytesAt m.dmem (r.off 468) (be32 r.e) ∧
    BytesAt m.dmem (r.off 4456) (slice r.sigB 24 (20 * i)) ∧
    Run.RegIs m .X9 (r.sigPtr + BitVec.ofNat 64 (24 + 20 * i)) ∧
    Run.RegIs m .X10 (BitVec.ofNat 64 (24 + 20 * i)) ∧ Run.RegIs m .X11 (r.off 4456) ∧
    Run.RegIs m .X19 r.msgPtr ∧ Run.RegIs m .X20 r.pkPtr ∧ Run.RegIs m .X21 r.sigPtr ∧
    Run.RegIs m .X22 (r.pkPtr + 20) ∧ Run.RegIs m .X23 (r.off 6144) ∧
    Run.RegIs m .X26 (r.off 2856) ∧ Run.RegIs m .X15 (r.off 2776)

end

public section

variable (r : Run) [NativeRustcArm.Host]

/-- **`b0`**: from the entry, `Copy r 0` at `b1`. -/
theorem head_spec (hp : Placed code r.k) (hpre : r.Pre) :
    Eventually (step1 NativeRustcArm.Host.exe) (fun st ↦ st.pc = r.pc b1Offset ∧ Copy r 0 st.data)
      ⟨r.m0, r.pc b0Offset⟩ := by
  -- `b0a`: the prologue, the probes, the key loaded, its first 36 bytes stored
  obtain ⟨hpkB, hpkw, hpkA⟩ := r.pre_pk hpre
  have hpkm : Mapped r.m0.dmem r.pkPtr 40 := fun i hi ↦ by
    rw [hpkB i (by rw [r.hpk]; exact hi)]; rfl
  have hwfA := wf_frame_ext r hpre (fun _ h ↦ h) hpkm hpkw hpkA (fun _ ↦ 0)
  have hmA : Match (Env.ofMachine r.m0 [(r.base, 6608), (r.pkPtr, 40)]) aS r.m0 :=
    match_ofMachine ⟨rfl, fun _ ↦ r.base_aligned hpre, rfl, fun h ↦ absurd h (by native_decide), trivial⟩
      (r.base_add_frame hpre).symm
      ⟨by show _ = r.pkPtr + BitVec.ofInt 64 0; rw [add_ofInt_zero]; rfl, trivial⟩
      trivial trivial trivial
  have eqA : ∀ o n, o + n ≤ 40 → (Env.ofMachine r.m0 [(r.base, 6608), (r.pkPtr, 40)]).load 1 o n =
      BitVec.ofInt 64 (Int.ofBytes ((r.pkB.drop o).take n)) := fun o n ho ↦ Run.load_pk r hpkB ho
  refine blk r hp (infix_take b0_in_code) (by native_decide) run_b0a hwfA hmA fun st1 hm1 hpc1 ↦ ?_
  have hd0 : [(r.base, 6608), (r.pkPtr, 40)][0]? = some (r.base, 6608) := rfl
  have hd1 : [(r.base, 6608), (r.pkPtr, 40)][1]? = some (r.pkPtr, 40) := rfl
  have hF1 : r.Frame st1.data := by
    refine ⟨(hm1.sp.trans (eval_ptrN hd0 0)).trans (add_ofNat_zero _),
      (hm1.regs .X29 _ rfl).trans (eval_ptrN hd0 6512), ?_,
      SameOutside.mono (sameOutside_hull hm1 hwfA hd0 (lo := 472) (hi := 6608) le_rfl (by native_decide))
        fun _ hp ↦ area_of_inRange r hpre (a := 472) (n := 6136) le_rfl hp,
      hm1.kept hwfA⟩
    unfold savedBytes
    refine bytesAt_words _ fun i hi ↦ ?_
    simp only [List.length_map, List.length_cons, List.length_nil] at hi
    rw [Run.off_add]
    interval_cases i
    · exact bytesAt_regW hm1 hd0 (x := .X29) (by native_decide) (by native_decide)
    · exact bytesAt_regW hm1 hd0 (x := .X30) (by native_decide) (by native_decide)
    · exact bytesAt_regW hm1 hd0 (x := .X28) (by native_decide) (by native_decide)
    · exact bytesAt_regW hm1 hd0 (x := .X27) (by native_decide) (by native_decide)
    · exact bytesAt_regW hm1 hd0 (x := .X26) (by native_decide) (by native_decide)
    · exact bytesAt_regW hm1 hd0 (x := .X25) (by native_decide) (by native_decide)
    · exact bytesAt_regW hm1 hd0 (x := .X24) (by native_decide) (by native_decide)
    · exact bytesAt_regW hm1 hd0 (x := .X23) (by native_decide) (by native_decide)
    · exact bytesAt_regW hm1 hd0 (x := .X22) (by native_decide) (by native_decide)
    · exact bytesAt_regW hm1 hd0 (x := .X21) (by native_decide) (by native_decide)
    · exact bytesAt_regW hm1 hd0 (x := .X20) (by native_decide) (by native_decide)
    · exact bytesAt_regW hm1 hd0 (x := .X19) (by native_decide) (by native_decide)
  have hK1 : BytesAt st1.data.dmem (r.off 472) (slice r.pkB 20 20) :=
    copy hm1 hd0 (o := 472) (r' := 1) (o' := 20) (n := 20) (by native_decide) (by native_decide)
      (length_slice (by rw [r.hpk])) (bytesAt_slice hpkB 20 20 (by rw [r.hpk]))
  have hK2 : BytesAt st1.data.dmem (r.off 492) (slice r.pkB 0 16) :=
    copy hm1 hd0 (o := 492) (r' := 1) (o' := 0) (n := 16) (by native_decide) (by native_decide)
      (length_slice (by rw [r.hpk]; native_decide))
      (by
        have := bytesAt_slice hpkB 0 16 (by rw [r.hpk]; native_decide)
        rw [add_ofNat_zero] at this ⊢
        exact this)
  -- `b0b`: the signature's first four bytes, X9 its byte 24
  obtain ⟨hsm, hsw⟩ := r.sig_mapped hpre hF1
  have hwfB : (Env.ofMachine st1.data [(r.sigPtr, 2264)]).WF :=
    Env.wf_of ⟨⟨hsm, hsw⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hmB : Match (Env.ofMachine st1.data [(r.sigPtr, 2264)]) bS st1.data :=
    match_ofMachine ⟨rfl, fun h ↦ absurd h (by native_decide), trivial⟩ rfl
      ⟨(hm1.regs .X9 _ rfl).trans
        (by show _ = r.sigPtr + BitVec.ofInt 64 0; rw [add_ofInt_zero]; rfl), trivial⟩
      trivial trivial trivial
  refine pc_at hpc1 (blk r hp (j := b0Offset + 31) (infix_take (infix_drop b0_in_code (by native_decide)))
    (by native_decide) run_b0b hwfB hmB fun st2 hm2 hpc2 ↦ ?_)
  have hF2 : r.Frame st2.data := frame_of_same r hF1 (hm2.dmem_eq hwfB rfl)
    (Match.sp_eq hmB hm2 rfl) (Match.reg_eq hmB hm2 rfl rfl)
  -- `b0c`: `P`'s last four bytes and the signature's first four stored
  have hpk2 := r.pk_bytesAt hpre hF2
  have hpkm2 : Mapped st2.data.dmem r.pkPtr 40 := fun i hi ↦ by
    rw [hpk2 i (by rw [r.hpk]; exact hi)]; rfl
  have hwfC := wf_frame_ext r hpre hF2.2.2.2.2 hpkm2 hpkw hpkA (fun _ ↦ 0)
  have eqC : ∀ o n, o + n ≤ 40 → (Env.ofMachine st2.data [(r.base, 6608), (r.pkPtr, 40)]).load 1 o n =
      BitVec.ofInt 64 (Int.ofBytes ((r.pkB.drop o).take n)) := fun o n ho ↦ Run.load_pk r hpk2 ho
  have hmC : Match (Env.ofMachine st2.data [(r.base, 6608), (r.pkPtr, 40)]) cS st2.data :=
    match_ofMachine ⟨rfl, fun _ ↦ r.base_aligned hpre, rfl, fun h ↦ absurd h (by native_decide), trivial⟩
      (by rw [hF2.1]; exact ((eval_ptrN hd0 0).trans (add_ofNat_zero _)).symm)
      ⟨by
          dsimp only
          rw [Match.reg_eq hmB hm2 (r := .X29) rfl rfl]
          exact (hm1.regs .X29 _ rfl).trans ((eval_ptrN hd0 6512).trans (eval_ptrN hd0 6512).symm),
        by
          dsimp only
          rw [Match.reg_eq hmB hm2 (r := .X8) rfl rfl]
          exact (hm1.regs .X8 _ rfl).trans ((eqA 16 4 (by native_decide)).trans (eqC 16 4 (by native_decide)).symm),
        trivial⟩
      trivial trivial trivial
  refine pc_at hpc2 (blk r hp (j := b0Offset + 32) (infix_drop b0_in_code (by native_decide))
    (by native_decide) run_b0c hwfC hmC fun st3 hm3 hpc3 ↦ ?_)
  have hF3 : r.Frame st3.data :=
    hF2.of_block ((hm3.sp.trans (eval_ptrN hd0 0)).trans (add_ofNat_zero _))
      ((hm3.regs .X29 _ rfl).trans (eval_ptrN hd0 6512))
      (sameOutside_hull hm3 hwfC hd0 (lo := 468) (hi := 512) (by native_decide) (by native_decide))
      (fun _ hp ↦ r.inRange_off hpre (a := 468) (n := 44) (by native_decide) hp) (hm3.kept hwfC)
  have hd2 : st2.data.dmem = st1.data.dmem := hm2.dmem_eq hwfB rfl
  have hK3 : BytesAt st3.data.dmem (r.off 508) (slice r.pkB 16 4) :=
    copy hm3 hd0 (o := 508) (r' := 1) (o' := 16) (n := 4) (by native_decide) (by native_decide)
      (length_slice (by simp [r.hpk])) (bytesAt_slice hpk2 16 4 (by simp [r.hpk]))
  have hpk3 : BytesAt st3.data.dmem (r.off 472) r.keyMem := by
    have hk1 : BytesAt st3.data.dmem (r.off 472) (slice r.pkB 20 20) :=
      kept_unwritten hm3 hd0 (by rw [length_slice (by rw [r.hpk])]; native_decide)
        (by rw [length_slice (by rw [r.hpk])]; native_decide) (by rw [Env.ofMachine_mem0, hd2]; exact hK1)
    have hk2 : BytesAt st3.data.dmem (r.off 492) (slice r.pkB 0 16) :=
      kept_unwritten hm3 hd0 (by rw [length_slice (by rw [r.hpk]; native_decide)]; native_decide)
        (by rw [length_slice (by rw [r.hpk]; native_decide)]; native_decide)
        (by rw [Env.ofMachine_mem0, hd2]; exact hK2)
    rw [Run.keyMem_eq r]
    exact BytesAt.cat hk1 (BytesAt.cat hk2 hK3 (by rw [length_slice (by rw [r.hpk]; native_decide)]))
      (by rw [length_slice (by rw [r.hpk])])
  have hX10 : (List.range 4).map (byteOf (st2.data.regs.getXReg .X10).toBitVec) = r.sigB.take 4 :=
    carry hm2 (x := .X10) (r := 0) (o := 0) (n := 4) rfl
      (by
        have := bytesAt_slice (r.sig_bytesAt hpre hF1) 0 4 (by rw [r.hsig]; omega)
        rw [List.drop_zero] at this
        exact this)
      (by simp [r.hsig]) (by native_decide)
  have hE3 : BytesAt st3.data.dmem (r.off 468) (be32 r.e) := by
    have := bytesAt_write_val hm3 hd0 (o := 468) (n := 4) (by native_decide) (v := .reg .X10) (by native_decide)
    rwa [show (Sym.reg .X10).eval (Env.ofMachine st2.data [(r.base, 6608), (r.pkPtr, 40)]) =
      (st2.data.regs.getXReg .X10).toBitVec from rfl, hX10, ← Run.be32_e r] at this
  refine .done _ ⟨hpc3, hF3, hpk3, hE3, fun i hi ↦ by simp [slice] at hi,
    (hm3.regs .X9 _ rfl).trans ((hm2.regs .X9 _ rfl).trans (eval_ptrN (regions := [(r.sigPtr, 2264)]) rfl 24)),
    regIs_lit hm3 rfl, (hm3.regs .X11 _ rfl).trans (eval_ptrN hd0 4456),
    (hm3.regs .X19 _ rfl).trans
      ((congrArg UInt64.toBitVec (Match.reg_eq hmB hm2 rfl rfl)).trans (hm1.regs .X19 _ rfl)),
    (hm3.regs .X20 _ rfl).trans
      ((congrArg UInt64.toBitVec (Match.reg_eq hmB hm2 rfl rfl)).trans
        ((hm1.regs .X20 _ rfl).trans ((eval_ptrN hd1 0).trans (add_ofNat_zero _)))),
    (hm3.regs .X21 _ rfl).trans
      ((congrArg UInt64.toBitVec (Match.reg_eq hmB hm2 rfl rfl)).trans (hm1.regs .X21 _ rfl)),
    (hm3.regs .X22 _ rfl).trans
      ((congrArg UInt64.toBitVec (Match.reg_eq hmB hm2 rfl rfl)).trans
        ((hm1.regs .X22 _ rfl).trans (eval_ptrN hd1 20))),
    (hm3.regs .X23 _ rfl).trans
      ((congrArg UInt64.toBitVec (Match.reg_eq hmB hm2 rfl rfl)).trans
        ((hm1.regs .X23 _ rfl).trans (eval_ptrN hd0 6144))),
    (hm3.regs .X26 _ rfl).trans
      ((congrArg UInt64.toBitVec (Match.reg_eq hmB hm2 rfl rfl)).trans
        ((hm1.regs .X26 _ rfl).trans (eval_ptrN hd0 2856))),
    (hm3.regs .X15 _ rfl).trans (eval_ptrN hd0 2776)⟩

end

end NativeRustcArm.XmssVerifyProof.Parse
