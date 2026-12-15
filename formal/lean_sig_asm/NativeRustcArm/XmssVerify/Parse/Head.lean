module

public import NativeRustcArm.XmssVerify.Parse.Glue

/-!
# The parse, part 1: the prologue and the key (`b0`)

`b0` saves X29, X30, X28 ... X19 at `6512`, sets X29 there, probes and allocates the frame, loads
the key (the only input it reads) and stores it at `472`, and sets the registers of the chain
values' copy loop: `Copy r 0` at `b1` (`head_spec`).
-/

namespace NativeRustcArm.XmssVerifyProof.Parse

open NativeRustc NativeRustc.Xmss NativeRustcArm.Sym NativeRustcArm.Xmss.XmssVerify
  LeanVM.Protocol.KeccakHash Native.Keccak

@[expose] public section

/-- **The chain values' copy loop at turn `i`**: the frame, the key at `472`, the first `i` chain
values' raw bytes at `4456`; X8 the next chain value's offset in the raw signature minus `20`
(`20 i`), X9 the frame's `4456`, X22 the raw signature, X19 the key's parameter, X20 the message,
X21 the key, X24 the frame's `6144`, X25 the leaf index, X27 the frame's `2856`, X14 its `2776`. -/
def Copy (r : Run) (i : Nat) (m : MachineData) : Prop :=
  r.Frame m ∧ BytesAt m.dmem (r.off 472) r.pkB ∧ BytesAt m.dmem (r.off 4456) (slice r.sigB 20 (20 * i)) ∧
    Run.RegIs m .X8 (BitVec.ofNat 64 (20 * i)) ∧ Run.RegIs m .X9 (r.off 4456) ∧
    Run.RegIs m .X22 r.sigPtr ∧ Run.RegIs m .X19 (r.pkPtr + 20) ∧ Run.RegIs m .X20 r.msgPtr ∧
    Run.RegIs m .X21 r.pkPtr ∧ Run.RegIs m .X24 (r.off 6144) ∧
    Run.RegIs m .X25 r.e.toUInt64.toBitVec ∧ Run.RegIs m .X27 (r.off 2856) ∧
    Run.RegIs m .X14 (r.off 2776)

end

public section

variable (r : Run) [NativeRustcArm.Host]

/-- **`b0`**: from the entry, `Copy r 0` at `b1`. -/
theorem head_spec (hp : Placed code r.k) (hpre : r.Pre) :
    Eventually (step1 NativeRustcArm.Host.exe) (fun st ↦ st.pc = r.pc b1Offset ∧ Copy r 0 st.data)
      ⟨r.m0, r.pc b0Offset⟩ := by
  obtain ⟨hpkB, hpkw, hpkA⟩ := r.pre_pk hpre
  have hpkm : Mapped r.m0.dmem r.pkPtr 40 := fun i hi ↦ by
    rw [hpkB i (by rw [r.hpk]; exact hi)]; rfl
  have hwfA := wf_frame_ext r hpre (fun _ h ↦ h) hpkm hpkw hpkA (fun _ ↦ 0)
  have hmA : Match (Env.ofMachine r.m0 [(r.base, 6608), (r.pkPtr, 40)]) aS r.m0 :=
    match_ofMachine ⟨rfl, fun _ ↦ r.base_aligned hpre, rfl, fun h ↦ absurd h (by decide), trivial⟩
      (r.base_add_frame hpre).symm
      ⟨by show _ = r.pkPtr + BitVec.ofInt 64 0; rw [add_ofInt_zero]; rfl, trivial⟩
      trivial trivial trivial
  have eqA : ∀ o n, o + n ≤ 40 → (Env.ofMachine r.m0 [(r.base, 6608), (r.pkPtr, 40)]).load 1 o n =
      BitVec.ofInt 64 (Int.ofBytes ((r.pkB.drop o).take n)) := fun o n ho ↦ Run.load_pk r hpkB ho
  refine blk r hp b0_in_code (by decide) run_b0 hwfA hmA fun st1 hm1 hpc1 ↦ ?_
  have hd0 : [(r.base, 6608), (r.pkPtr, 40)][0]? = some (r.base, 6608) := rfl
  have hd1 : [(r.base, 6608), (r.pkPtr, 40)][1]? = some (r.pkPtr, 40) := rfl
  have hF1 : r.Frame st1.data := by
    refine ⟨(hm1.sp.trans (eval_ptrN hd0 0)).trans (add_ofNat_zero _),
      (hm1.regs .X29 _ rfl).trans (eval_ptrN hd0 6512), ?_,
      SameOutside.mono (sameOutside_hull hm1 hwfA hd0 (lo := 472) (hi := 6608) le_rfl (by decide))
        fun _ hp ↦ area_of_inRange r hpre (a := 472) (n := 6136) le_rfl hp,
      hm1.kept hwfA⟩
    unfold savedBytes
    refine bytesAt_words _ fun i hi ↦ ?_
    simp only [List.length_map, List.length_cons, List.length_nil] at hi
    rw [Run.off_add]
    interval_cases i
    · exact bytesAt_regW hm1 hd0 (x := .X29) (by decide) (by decide)
    · exact bytesAt_regW hm1 hd0 (x := .X30) (by decide) (by decide)
    · exact bytesAt_regW hm1 hd0 (x := .X28) (by decide) (by decide)
    · exact bytesAt_regW hm1 hd0 (x := .X27) (by decide) (by decide)
    · exact bytesAt_regW hm1 hd0 (x := .X26) (by decide) (by decide)
    · exact bytesAt_regW hm1 hd0 (x := .X25) (by decide) (by decide)
    · exact bytesAt_regW hm1 hd0 (x := .X24) (by decide) (by decide)
    · exact bytesAt_regW hm1 hd0 (x := .X23) (by decide) (by decide)
    · exact bytesAt_regW hm1 hd0 (x := .X22) (by decide) (by decide)
    · exact bytesAt_regW hm1 hd0 (x := .X21) (by decide) (by decide)
    · exact bytesAt_regW hm1 hd0 (x := .X20) (by decide) (by decide)
    · exact bytesAt_regW hm1 hd0 (x := .X19) (by decide) (by decide)
  have hpk1 : BytesAt st1.data.dmem (r.off 472) r.pkB :=
    copy hm1 hd0 (o := 472) (r' := 1) (o' := 0) (n := 40) (by decide) (by decide) r.hpk
      (by rw [add_ofNat_zero]; exact hpkB)
  refine .done _ ⟨hpc1, hF1, hpk1, fun i hi ↦ by simp [slice] at hi,
    regIs_lit hm1 rfl, (hm1.regs .X9 _ rfl).trans (eval_ptrN hd0 4456), hm1.regs .X22 _ rfl,
    (hm1.regs .X19 _ rfl).trans (eval_ptrN hd1 20), hm1.regs .X20 _ rfl,
    (hm1.regs .X21 _ rfl).trans ((eval_ptrN hd1 0).trans (add_ofNat_zero _)),
    (hm1.regs .X24 _ rfl).trans (eval_ptrN hd0 6144),
    (hm1.regs .X25 _ rfl).trans (Run.eval_e r.m0.regs.X3),
    (hm1.regs .X27 _ rfl).trans (eval_ptrN hd0 2856),
    (hm1.regs .X14 _ rfl).trans (eval_ptrN hd0 2776)⟩

end

end NativeRustcArm.XmssVerifyProof.Parse
