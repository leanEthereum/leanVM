module

public import NativeRustcVmArm.Sumcheck.Leaf.Base

/-! Calling the Keccak permutation on the frame's lanes and returning its first four words. -/

namespace NativeRustcVmArm.Sumcheck.Leaf

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Transcript NativeRustcVm.Transcript
open NativeRustcVmArm.Vm.Keccak256WordsOfQueryOpenings NativeVm.Model LeanVM.Semantics

public section

variable [Host] {c : Nat} {m : MachineData} {a : NativeRustcVm.Region} {q : BitVec 64} {rows : RowsW}

/-- The state permutation leaves the other bytes in the frame and the callee-saved registers. -/
theorem callKf (h : StackOk m keccak256WordsLeafStack) (hc : RcAt m keccak256WordsLeafStack)
    (hkf : Spec (Labels.label NativeRustcVmArm.Vm.KeccakF.entryLabel) KeccakFPre KeccakFPost)
    {st : MachineState} {e : Env} {next : Int64}
    (hpc : PcOk e (.call NativeRustcVmArm.Vm.KeccakF.entryLabel) next st) (hb : Body m st.data)
    (h0 : st.data.regs.X0.toBitVec = lb m) {f : Nat → UInt64} (hL : LanesAt st.data.dmem m f)
    {R : MachineState → Prop}
    (cont : ∀ st', st'.pc = next → Body m st'.data →
      LanesAt st'.data.dmem m (Keccak.lane (keccakF1600 (Vector.ofFn fun i : Fin 25 ↦ f i))) →
      Saved st.data st'.data →
      (∀ j, (j < 56 ∨ 256 ≤ j) → j < 352 → st'.data.dmem.get? (off (fb m) j) =
        st.data.dmem.get? (off (fb m) j)) → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hn := h.2.1
  have hfnw : (fb m).toNat + 352 ≤ 2 ^ 64 := frame_nw h
  have hs := toNat_stackBelow (m := m) hn
  have hf := frameBase_toNat (m0 := m) hn (F := 352) (by native_decide)
  have h52 : (lb m).toNat = (fb m).toNat + 56 := toNat_off (by omega)
  have hsp : st.data.regs.SP.toNat = m.regs.SP.toNat - 352 := by
    rw [← UInt64.toNat_toBitVec, hb.frame.sp, hf]
  have hks : stackBelow st.data keccakFStack = stackBelow m keccak256WordsLeafStack :=
    stackBelow_frame (n := keccak256WordsLeafStack) (F := 352) hb.frame.sp hn (by native_decide)
  have hL_nw : NativeRustcVm.NoWrap (lb m) 200 := by
    show (lb m).toNat + 200 ≤ 2 ^ 64
    omega
  have hrBytes := rc_keep hb.same (fun p hp hr ↦
    not_inRange_of_apart hc.2.2 hc.2.1 (stack_nw h) hr hp)
  have hr := RcAt.call (m := m) (m' := st.data) (n := keccak256WordsLeafStack) (F := 352)
    hc hrBytes hn (by native_decide) hsp
  have hpre : KeccakFPre st.data := by
    unfold KeccakFPre
    rw [h0]
    refine ⟨stackOk_callee h hb.frame.kept hb.frame.sp (by native_decide) (by native_decide) (by native_decide),
      hr, mapped_off (frame_map h hb.frame.kept) (by native_decide), hL_nw, ?_, ?_⟩
    · rw [hks]
      right
      rw [hs, h52, hf, show keccakFStack = 400 from rfl, stackSize]
      rw [stackSize] at hn
      omega
    · exact Apart.symm' (Apart.sub hc.2.2 (by rw [h52, hf, hs, stackSize]; omega)
        (by rw [h52, hf, hs, stackSize]; omega))
  refine call_then hpc hkf hpre fun st' hp' ⟨hw, hso, hsv⟩ ↦ ?_
  rw [h0] at hw hso
  rw [hks] at hso
  have hdis : ∀ j, (j < 56 ∨ 256 ≤ j) → j < 352 →
      ¬ (NativeRustcVm.InRange (lb m) 200 (off (fb m) j) ∨
        NativeRustcVm.InRange (stackBelow m keccak256WordsLeafStack) keccakFStack (off (fb m) j)) := by
    rintro j hj hj' (hmem | hstk)
    · rw [inRange_off_iff (by omega) (by decide : 56 + 200 ≤ 2 ^ 64)] at hmem
      omega
    · exact not_frame_of_callee hn (F := 352) (by native_decide) hstk
        (inRange_off_self hj' (by omega))
  have hf' := hb.frame.call_slots hsv hso fun p hp i hi ↦
    hdis (p.1 + i) (Or.inr (by have := slots_hi p hp; omega)) (by have := slots_le p hp; omega)
  refine cont st' hp' ⟨hf', fun p hp ↦ ?_⟩ (lanes_of_words (hw _ (lanes_words hL))) hsv
    (fun j hj hj' ↦ hso _ (hdis j hj hj'))
  refine (hso p (fun hq ↦ hp (hq.elim (stk_lanes h) fun hk ↦ inRange_mono hk (by native_decide)))).trans
    (hb.same p hp)

/-- The epilogue stores the first four state words and restores the frame. -/
theorem finish (hp : Placed code c) (h : Keccak256WordsLeafPre a q rows m)
    {st : MachineState} (hpc : st.pc = Host.addrOf (c + b155Offset)) (hb : Body m st.data)
    (h20 : st.data.regs.X20.toBitVec = out m) {f : Nat → UInt64} (hL : LanesAt st.data.dmem m f)
    (he : (hashWords (rows.leafAt m.regs.X4.toNat)).toList = [f 0, f 1, f 2, f 3]) :
    Eventually (step1 Host.exe) (fun s ↦ s.pc = retOf m ∧ Keccak256WordsLeafPost rows m s.data) st := by
  let e := frameEnv m st.data 352 [(out m, 32)]
  obtain ⟨hst, -, -, -, -, -, -, -, -, -, hmO, hnO, haO, -⟩ := h
  have hf : e.WF := Env.wf_of
    ⟨⟨frame_map hst hb.frame.kept, frame_nw hst⟩, ⟨Mapped.keeps hmO hb.frame.kept, hnO⟩, trivial⟩
    (List.pairwise_pair.mpr (Apart.symm' (apart_frame haO hst.2.1 (by native_decide))))
  have hm : Match e outS st.data := match_ofMachine
    ⟨rfl, fun _ ↦ frame_al hst, rfl, nofun, trivial⟩
    (by rw [hb.frame.sp]; exact (eval_ptr00 (F := 352) e rfl).symm)
    ⟨known_ptr rfl h20, trivial⟩ trivial trivial trivial
  refine exec_at (infix_of b155_in_code (by simp [b155]) hp) exit_b155 hf hpc hm fun st' hm' hpc' ↦ ?_
  obtain ⟨hok, hW, hwrite, -⟩ := ok_b155
  have hs := sameOutside_region hf hm' (r := 1) rfl fun w hw ↦
    ⟨(hW w hw).1, Nat.zero_le _, (hW w hw).2⟩
  obtain ⟨hsv, hsl⟩ := hb.frame.epilogue hf hm' hok
  have hret : st'.data.regs.X30 = m.regs.X30 := hsl (264, .X30) (by simp [slots])
  have hWords : NativeRustcVm.WordsAt st'.data.dmem (out m) [f 0, f 1, f 2, f 3] := by
    apply wordsAt_iff.mpr
    intro i hi
    have hi' : i < 4 := hi
    have ht := wordAt_write hm' (r := 1) (o := 8 * i)
      (show e.regions[1]? = some (out m, 32) from rfl) (by omega) (hwrite i hi')
    have heval : (Sym.load 0 (56 + 8 * i) 8).eval e = (f i).toBitVec := by
      apply load_ofMachine (m := st.data) (rs := [(fb m, 352), (out m, 32)]) rfl
      rw [← off_off]
      exact hL i (by omega)
    rw [heval, UInt64.ofBitVec_toBitVec] at ht
    have eq : ([f 0, f 1, f 2, f 3] : List UInt64)[i] = f i := by
      interval_cases i <;> rfl
    simpa only [eq] using ht
  refine .done _ ⟨?_, ?_, ?_, hsv⟩
  · simp only [PcOk] at hpc'
    rw [hpc', retOf, retOf, hret]
  · rw [he]
    exact hWords
  · intro p hp'
    exact (hs p (fun hq ↦ hp' (Or.inl hq))).trans (hb.same p (fun hq ↦ hp' (Or.inr hq)))

end
end NativeRustcVmArm.Sumcheck.Leaf
