module

public import NativeRustcX64.WotsLeaf.TailEnv
public import NativeRustcX64.WotsLeaf.LeafBasic

/-!
# `wots_leaf` returning 0: `b39` (x86-64)

`none_exit`: from a state of the frame at `b39`, whose word at `184` is the output's address, the
machine writes the tag byte 0 at the output and returns (`Run.NoneDone`).
-/

namespace NativeRustcX64.WotsLeafProof

open NativeRustc NativeRustcX64.Sym NativeRustcX64.Sphincs.WotsLeaf LeanVM.Protocol.KeccakHash

public section

namespace Run

variable (r : Run) [Labels]

/-- The stack area is apart from the output. -/
theorem not_out_of_area (hpre : r.Pre) {p : BitVec 64} (h : r.StackArea p) :
    ¬InRange r.outPtr 61 p := by
  have hbl := r.below_toNat hpre
  have hb := r.base_toNat hpre
  have hpre' := hpre
  unfold Run.Pre WotsLeafPre at hpre'
  obtain ⟨-, -, -, wo, -, -, -, -, -, -, -, -, ao, -⟩ := hpre'
  change Apart r.outPtr 61 (stackBelow r.m0 wotsLeafStack) (wotsLeafStack + 8) at ao
  change NoWrap r.outPtr 61 at wo
  unfold Apart at ao
  unfold NoWrap at wo
  simp only [wotsLeafStack_eq] at ao hbl
  rw [r.stackArea_iff hpre] at h
  rw [Sym.inRange_iff wo]
  omega

end Run

/-- `b39`'s writes. -/
theorem b39_mem : ∀ w ∈ (Hasher.Finalize.after b39 noneS).mem, w.r = 2 ∧ w.off + w.n ≤ 61 := by
  native_decide

theorem b39_cov : covers (Hasher.Finalize.after b39 noneS).mem 2 0 1 (.lit 0) = true := by
  native_decide

theorem b39_rsp : (Hasher.Finalize.after b39 noneS).reg .rsp = some (.ptr 0 0) := by
  native_decide

namespace Run

variable (r : Run) [Labels]

/-- **A block writing only the output** changes only the output's bytes. -/
theorem written_out (hpre : r.Pre) {m : MachineData} {vars : Nat → BitVec 64} {ret : BitVec 64}
    {S : SState} (hmem : ∀ w ∈ S.mem, w.r = 2 ∧ w.off + w.n ≤ 61) :
    ∀ p, Sym.Written (r.noneEnv m vars ret) S p → InRange r.outPtr 61 p := by
  have hpre' := hpre
  unfold Run.Pre WotsLeafPre at hpre'
  obtain ⟨-, -, -, wo, -⟩ := hpre'
  change NoWrap r.outPtr 61 at wo
  rintro p ⟨w, hw, b, sz, hb, h1, h2⟩
  obtain ⟨hr, hn⟩ := hmem w hw
  rw [hr] at hb
  cases hb
  rw [Sym.inRange_iff wo]
  unfold NoWrap at wo
  omega

end Run

variable [Host]

/-- **The return of 0**: from `b39` in a state of the frame whose word at `184` is the output's
address. -/
theorem none_exit (r : Run) (hp : Placed Sphincs.WotsLeaf.code r.k) (hpre : r.Pre)
    {m : MachineData} (hF : r.Frame m) (h216 : r.WordAt m 184 (UInt64.ofBitVec r.outPtr)) :
    Eventually (step1 Host.exe) (r.Done [0]) ⟨m, r.pc b39Offset⟩ := by
  have hwf := r.none_wf hpre hF.2.2.2 (fun _ ↦ 0) 0
  have hm : Sym.Match (r.noneEnv m (fun _ ↦ 0) 0) noneS m := by
    apply Sym.match_ofMachine
    · exact ⟨rfl, rfl, rfl, trivial⟩
    · exact ⟨by
        show rspOf m = r.base + BitVec.ofInt 64 0
        simpa only [BitVec.ofInt_ofNat, BitVec.add_zero] using hF.1, trivial⟩
    · trivial
    · trivial
    · refine ⟨Run.alias8 r, ?_, ?_, trivial⟩
      · change r.base + BitVec.ofInt 64 (-16) = (r.base - 16#64) + BitVec.ofInt 64 0
        rw [show BitVec.ofInt 64 (-16) = -16#64 by native_decide,
          show BitVec.ofInt 64 0 = 0#64 by native_decide]
        bv_omega
      · have := load_word (env := r.noneEnv m (fun _ ↦ 0) 0) (r := r) (o := 184)
          (w := UInt64.ofBitVec r.outPtr) (n := frameRegion) rfl (by exact h216)
        show Sym.eval (r.noneEnv m (fun _ ↦ 0) 0) (.load 0 184 8) =
          (r.noneEnv m (fun _ ↦ 0) 0).base 2 + BitVec.ofInt 64 0
        rw [this]
        show r.outPtr = r.outPtr + BitVec.ofInt 64 0
        simp
  refine blk r hp b39_in_code (List.cons_ne_nil _ _) run_b39 hwf (fun _ h ↦ by cases h) hm
    fun st hm1 hpc ↦ ?_
  have e := Hasher.Finalize.after_eq run_b39
  have hmem := b39_mem
  have hcov := b39_cov
  have hrsp := b39_rsp
  rw [e] at hmem hcov hrsp
  have hwr := r.written_out hpre (m := m) (vars := fun _ ↦ 0) (ret := 0) hmem
  have hFO : r.FrameO st.data := by
    refine ⟨?_, ?_, ?_, fun p h ↦ hm1.kept hwf p (hF.2.2.2 p h)⟩
    · rw [rspOf, hm1.regs .rsp _ hrsp]
      show r.base + BitVec.ofInt 64 0 = r.base
      simp
    · refine bytesAt_of_sameOutside hF.2.1 (SameOutside.mono (hm1.sameOutside hwf) hwr)
        fun i hi hp ↦ ?_
      rw [Run.length_savedBytes] at hi
      refine r.not_out_of_area hpre ?_ hp
      have hb := r.base_toNat hpre
      have h1 := r.off_toNat hpre (a := 2360) (by omega)
      rw [r.stackArea_iff hpre, Sym.toNat_add_ofNat _ _ (by omega)]
      omega
    · intro p hp
      exact (hm1.sameOutside hwf p fun h ↦ hp (Or.inl (hwr p h))).trans
        (hF.2.2.1 p fun h ↦ hp (Or.inr h))
  have hb := bytesAt_write_val hm1 (r := 2) (o := 0) (n := 1) (b := r.outPtr) (sz := 61) rfl
    (by native_decide) hcov
  have hb' : BytesAt st.data.dmem r.outPtr [0] := by
    simpa [byteOf, Sym.eval] using hb
  exact pc_at (by rw [hpc, b39_next]; rfl) (epilogueO r hp hpre st.data hFO hb')

end

end NativeRustcX64.WotsLeafProof
