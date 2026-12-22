module

public import NativeRustcVmArm.Whir.FoldRounds.Call

/-! Read the plain sumcheck option, write back its claim on success, and restore the caller. -/

namespace NativeRustcVmArm.Whir.FoldRounds

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.FoldRounds
open NativeVm.Model NativeRustcVm.Whir NativeRustcVm.Transcript
open NativeRustcVm (Region WordAt EWAt InAny)

public section

variable [Host] {k : Nat} {m : MachineData} {a : Region} {s : TState} {w : WhirStateW}

private abbrev resultEnv (m st : MachineData) : Env :=
  Env.ofMachine st [(frameBase m, 96), (wptr m, stateBytes)]

private theorem resultWf (pre : FoldRoundsPre a s w m) {st : MachineData}
    (hf : Frame m 96 foldRoundsStack slots (outputs m) st) : (resultEnv m st).WF := by
  have hwf := entryWf pre
  refine ⟨hwf.noWrap, ?_, hwf.disjoint⟩
  intro r b n hb i hi
  exact hf.kept _ (hwf.mapped r b n hb i hi)

private theorem resultMatch (pre : FoldRoundsPre a s w m) {st : MachineData}
    (hf : Frame m 96 foldRoundsStack slots (outputs m) st) (hx : st.regs.X19.toBitVec = wptr m) :
    Match (resultEnv m st) resultS st := by
  refine match_ofMachine ⟨rfl, fun _ ↦ frame_aligned pre.1.1 (show 96 ≤ foldRoundsStack by
    unfold foldRoundsStack; omega) rfl, rfl, by simp, trivial⟩ ?_ ?_ trivial trivial trivial
  · change st.regs.SP.toBitVec = frameBase m + BitVec.ofInt 64 0
    have hs : st.regs.SP.toBitVec = frameBase m := hf.sp
    rw [hs, BitVec.ofInt_ofNat, BitVec.add_zero]
  · refine ⟨?_, trivial⟩
    change st.regs.X19.toBitVec = wptr m + BitVec.ofInt 64 0
    simpa only [BitVec.ofInt_ofNat, BitVec.add_zero] using hx

omit [Host] in
private theorem b5Writes : ∀ wr ∈ (after b5 (after b4 resultS)).mem,
    (wr.r = 0 ∧ wr.off + wr.n ≤ 80) ∨ (wr.r = 1 ∧ wr.off + wr.n ≤ 24) := by
  native_decide

/-- The epilogue writes only the claim, and only on a successful sumcheck. -/
theorem finish (hp : Placed code k) (pre : FoldRoundsPre a s w m) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + b4Offset))
    (hf : Frame m 96 foldRoundsStack slots (outputs m) st.data)
    (hx : st.data.regs.X19.toBitVec = wptr m) {res : Option EW}
    (hout : OptEWAt st.data.dmem (frameBase m) res) :
    Eventually (step1 Host.exe) (fun u ↦ u.pc = retOf m ∧ Saved m u.data ∧
      u.data.regs.X0 = okWord res.isSome ∧
      (∀ c, res = some c → EWAt u.data.dmem (wptr m) c) ∧
      Kept st.data.dmem u.data.dmem ∧
      SameOutside st.data.dmem u.data.dmem (fun p ↦
        InRange (wptr m) 24 p ∨ InRange (frameBase m) 96 p)) st := by
  have hwf := resultWf pre hf
  have hm := resultMatch pre hf hx
  have inf : ∀ {ds : List Directive} {i : Nat}, ds.IsInfixAt code i → ds ≠ [] →
      ds.IsInfixAt Host.prog (k + i) := fun h hn ↦ h.trans hp.1 hn
  refine exec_at (inf b4_in_code (by simp [b4])) run_b4 hwf hpc hm fun u hu hpu ↦ ?_
  have getTag {tag : UInt64} (h : WordAt st.data.dmem (frameBase m) tag) :
      (resultEnv m st.data).load 0 0 8 = tag.toBitVec :=
    load_word (env := resultEnv m st.data) (r := 0) (off := 0) (by simpa using h)
  cases res with
  | none =>
    have ht := getTag (tag := 0) hout
    simp only [PcOk] at hpu
    sym_simp at hpu
    rw [ht] at hpu
    have hb6 : u.pc = Host.addrOf (k + b6Offset) := by simpa [hp.label (j := b6Offset) label_5_at] using hpu
    refine exec_at (inf b6_in_code (by simp [b6])) (exec_after run_b4 run_b6) hwf hb6 hu
      fun ret hr hpr ↦ ?_
    obtain ⟨hsv, h30⟩ := hf.ret hr hwf (by simp [slots]) (by native_decide)
    have hd := hr.dmem_eq hwf rfl
    have hret : ret.pc = retOf m := by simpa only [PcOk, retOf, h30] using hpr
    exact .done _ ⟨hret, hsv, UInt64.toBitVec_inj.mp (hr.regs .X0 (.lit 0) rfl),
      (fun _ h ↦ by cases h), hr.kept hwf, fun p _ ↦ by rw [hd]; rfl⟩
  | some c =>
    have ht := getTag (tag := 1) hout.1
    have e4 : k + b4Offset + b4.length = k + b5Offset := by rw [Nat.add_assoc, b4_next]
    simp only [PcOk] at hpu
    sym_simp at hpu
    rw [ht, e4] at hpu
    have hb5 : u.pc = Host.addrOf (k + b5Offset) := by simpa using hpu
    refine exec_at (inf b5_in_code (by simp [b5])) (exec_after run_b4 run_b5) hwf hb5 hu
      fun ret hr hpr ↦ ?_
    obtain ⟨hsv, h30⟩ := hf.ret hr hwf (by simp [slots]) (by native_decide)
    have hret : ret.pc = retOf m := by simpa only [PcOk, retOf, h30] using hpr
    have hc : EWAt ret.data.dmem (wptr m) c := by
      obtain ⟨h0, h1, h2⟩ := NativeRustcVm.ewAt_iff.mp hout.2
      have hl0 := load_word (env := resultEnv m st.data) (r := 0) (off := 8) h0
      have hl1 := load_word (env := resultEnv m st.data) (r := 0) (off := 16) (by
        rwa [show (off (frameBase m) 8) + 8#64 = off (frameBase m) 16 from off_off _ 8 8] at h1)
      have hl2 := load_word (env := resultEnv m st.data) (r := 0) (off := 24) (by
        rwa [show (off (frameBase m) 8) + 16#64 = off (frameBase m) 24 from off_off _ 8 16] at h2)
      apply NativeRustcVm.ewAt_iff.mpr
      refine ⟨?_, ?_, ?_⟩
      · have hv := Match.wordAt_write hr (r := 1) (o := 0) rfl (by native_decide) (v := .load 0 8 8) (by native_decide)
        simpa only [Sym.eval, hl0, UInt64.ofBitVec_toBitVec, BitVec.add_zero] using hv
      · have hv := Match.wordAt_write hr (r := 1) (o := 8) rfl (by native_decide) (v := .load 0 16 8) (by native_decide)
        simpa only [Sym.eval, hl1, UInt64.ofBitVec_toBitVec] using hv
      · have hv := Match.wordAt_write hr (r := 1) (o := 16) rfl (by native_decide) (v := .load 0 24 8) (by native_decide)
        simpa only [Sym.eval, hl2, UInt64.ofBitVec_toBitVec] using hv
    refine .done _ ⟨hret, hsv, UInt64.toBitVec_inj.mp (hr.regs .X0 (.lit 1) rfl),
      (fun _ he ↦ Option.some.inj he ▸ hc), hr.kept hwf, ?_⟩
    refine NativeRustcVm.SameOutside.mono (hr.sameOutside hwf) fun p h ↦ ?_
    obtain ⟨wr, hwr, b, sz, hb, h1, h2⟩ := h
    rcases b5Writes wr hwr with ⟨hr, hle⟩ | ⟨hr, hle⟩
    · rw [hr] at hb
      have he : (resultEnv m st.data).regions[0]? = some (frameBase m, 96) := rfl
      rw [he] at hb
      obtain ⟨rfl, rfl⟩ := Option.some.inj hb |> Prod.mk.inj
      exact .inr ((Sym.inRange_iff (hwf.noWrap 0 _ _ rfl)).mpr ⟨by omega, by omega⟩)
    · rw [hr] at hb
      have he : (resultEnv m st.data).regions[1]? = some (wptr m, stateBytes) := rfl
      rw [he] at hb
      obtain ⟨rfl, rfl⟩ := Option.some.inj hb |> Prod.mk.inj
      exact .inl ((Sym.inRange_iff (NativeRustcVm.NoWrap.mono (hwf.noWrap 1 _ _ rfl)
        (by decide : 24 ≤ stateBytes))).mpr ⟨by omega, by omega⟩)

end

end NativeRustcVmArm.Whir.FoldRounds
