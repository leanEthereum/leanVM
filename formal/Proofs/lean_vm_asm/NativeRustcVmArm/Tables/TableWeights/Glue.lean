module

public import NativeRustcVmArm.Tables.TableWeights.Inv
public import Mathlib.Tactic.FinCases
public meta import NativeRustcVmArm.Tables.TableWeights.Exec

/-! Frame geometry and the projection of symbolic block effects to frame words. -/

namespace NativeRustcVmArm.Tables.TableWeights

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Transcript
open NativeRustcVm (EWAt)
open NativeRustcVm.Transcript
open NativeVm.Model

@[expose] public section

abbrev EnvAt (m0 d : MachineData) (rs : List (BitVec 64 × Nat) := []) := frameEnv m0 d F rs

def wload (S : SState) (o : Nat) : Sym := loadSym S.mem 0 o 8

def FrameOnly (S : SState) : Prop := ∀ w ∈ S.mem, w.r = 0 ∧ w.off + w.n ≤ F

instance (S : SState) : Decidable (FrameOnly S) := by unfold FrameOnly; infer_instance

end

public section

variable {m0 d d' : MachineData} {rs : List (BitVec 64 × Nat)} {S : SState}

@[simp] theorem slots_le : ∀ p ∈ slots, p.1 + 8 ≤ F := by native_decide

theorem frame_le : F ≤ tableWeightsStack := by native_decide

theorem frame_nw (h : StackOk m0 tableWeightsStack) : NoWrap (fb m0) F :=
  frame_noWrap (frame_le.trans h.2.1)

theorem frame_stack (h : StackOk m0 tableWeightsStack) {q : BitVec 64}
    (hq : InRange (fb m0) F q) : InRange (stackBelow m0 tableWeightsStack) tableWeightsStack q :=
  inRange_frame_stack h.2.1 frame_le hq

theorem fmap (h : StackOk m0 tableWeightsStack) (hk : Kept m0.dmem d.dmem) : Mapped d.dmem (fb m0) F :=
  fun i hi ↦ hk _ (frame_mapped h frame_le i hi)

theorem wfFrame (h : StackOk m0 tableWeightsStack) (hk : Kept m0.dmem d.dmem) : (EnvAt m0 d).WF :=
  Env.wf_of ⟨⟨fmap h hk, frame_nw h⟩, trivial⟩ (List.pairwise_singleton _ _)

theorem wfRead (h : StackOk m0 tableWeightsStack) (hk : Kept m0.dmem d.dmem)
    {p : BitVec 64} {len : Nat} (hr : Readable d p len) (ha : OffStack m0 p len tableWeightsStack) :
    (EnvAt m0 d [(p, len)]).WF :=
  Env.wf_of ⟨⟨fmap h hk, frame_nw h⟩, hr, trivial⟩
    (List.pairwise_pair.mpr (Apart.symm' (apart_frame ha h.2.1 frame_le)))

theorem frameSP [Labels] (hf : Frame m0 F slots d) :
    d.regs.SP.toBitVec = (Sym.ptr 0 0).eval (EnvAt m0 d rs) :=
  hf.sp.trans (eval_ptr00 (EnvAt m0 d rs) rfl).symm

theorem wordAt_fw (h : Mapped d.dmem (fb m0) F) {o : Nat} (ho : o + 8 ≤ F)
    {v : UInt64} (hv : fw m0 d o = v.toBitVec) : NativeRustcVm.WordAt d.dmem (off (fb m0) o) v := by
  have hw := NativeRustcVm.wordAt_of_mapped (mapped_off h ho)
  rwa [UInt64.toBitVec_inj.mp hv] at hw

theorem ewAt_fw (h : Mapped d.dmem (fb m0) F) {o : Nat} (ho : o + 24 ≤ F) {v : EW}
    (hv : ∀ l : Fin 3, fw m0 d (o + 8 * l.val) = (limb v l).toBitVec) :
    EWAt d.dmem (off (fb m0) o) v := by
  refine NativeRustcVm.ewAt_iff.mpr ⟨wordAt_fw h (by omega) (hv 0), ?_, ?_⟩
  · rw [show off (fb m0) o + BitVec.ofNat 64 8 = off (fb m0) (o + 8) from off_off ..]
    exact wordAt_fw h (by omega) (hv 1)
  · rw [show off (fb m0) o + BitVec.ofNat 64 16 = off (fb m0) (o + 16) from off_off ..]
    exact wordAt_fw h (by omega) (hv 2)

theorem fw_ewAt {o : Nat} {v : EW} (h : EWAt d.dmem (off (fb m0) o) v) (l : Fin 3) :
    fw m0 d (o + 8 * l.val) = (limb v l).toBitVec := by
  have h0 := NativeRustcVm.wordOf_of_wordAt h.limb0
  have h1 := NativeRustcVm.wordOf_of_wordAt h.limb1
  have h2 := NativeRustcVm.wordOf_of_wordAt h.limb2
  have hh1 : fw m0 d (o + 8) = v.c1.toBitVec := by
    change (NativeRustcVm.wordOf d.dmem (off (fb m0) (o + 8))).toBitVec = _
    rw [← off_off]; exact congrArg UInt64.toBitVec h1
  have hh2 : fw m0 d (o + 16) = v.c2.toBitVec := by
    change (NativeRustcVm.wordOf d.dmem (off (fb m0) (o + 16))).toBitVec = _
    rw [← off_off]; exact congrArg UInt64.toBitVec h2
  fin_cases l
  · exact congrArg UInt64.toBitVec h0
  · exact hh1
  · exact hh2

variable [Labels]

omit [Labels] in
theorem load_fw (o : Nat) : (EnvAt m0 d rs).load 0 o 8 = fw m0 d o := by
  rw [load8]; rfl

theorem wordAfter (hm : Match (EnvAt m0 d rs) S d') (hwf : (EnvAt m0 d rs).WF)
    {o : Nat} (ho : o + 8 ≤ F) : fw m0 d' o = (wload S o).eval (EnvAt m0 d rs) :=
  match_wordOf hm hwf rfl ho

theorem keepWord (hm : Match (EnvAt m0 d rs) S d') (hwf : (EnvAt m0 d rs).WF)
    {o : Nat} (ho : o + 8 ≤ F) (hk : wload S o = .load 0 o 8) : fw m0 d' o = fw m0 d o := by
  rw [wordAfter hm hwf ho, hk, Sym.eval, load_fw]

theorem blockSame (h : StackOk m0 tableWeightsStack) (hm : Match (EnvAt m0 d rs) S d')
    (hwf : (EnvAt m0 d rs).WF) (hw : FrameOnly S) :
    SameOutside d.dmem d'.dmem (InRange (stackBelow m0 tableWeightsStack) tableWeightsStack) :=
  NativeRustcVm.SameOutside.mono
    (sameOutside_region hwf hm (r := 0) rfl fun w hw' ↦ ⟨(hw w hw').1, Nat.zero_le _, (hw w hw').2⟩)
    (fun _ ↦ frame_stack h)

theorem Live.block (h : StackOk m0 tableWeightsStack) (hf : Live m0 d)
    (hm : Match (EnvAt m0 d rs) S d') (hwf : (EnvAt m0 d rs).WF)
    (hmk : MidOk slots S = true) (hw : FrameOnly S)
    (h16 : wload S 16 = .load 0 16 8) (h72 : wload S 72 = .load 0 72 8) : Live m0 d' := by
  refine ⟨hf.frame.of_block hwf hm hmk slots_le,
    NativeRustcVm.SameOutside.trans' hf.same (blockSame h hm hwf hw), ?_⟩
  intro p hp
  simp only [fixed, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact (keepWord hm hwf (by native_decide) h16).trans (hf.fields (16, out m0) (by left))
  · exact (keepWord hm hwf (by native_decide) h72).trans (hf.fields (72, rg m0 .X3) (by right; left))

theorem Cfg.block (h : Cfg m0 d) (hm : Match (EnvAt m0 d rs) S d') (hwf : (EnvAt m0 d rs).WF)
    (hkeep : ∀ i : Fin 6, wload S (24 + 8 * i.val) = .load 0 (24 + 8 * i.val) 8)
    (x19 : rg d' .X19 = rg d .X19) (x29 : S.reg .X29 = some (.reg .X29)) : Cfg m0 d' := by
  refine ⟨?_, x19.trans h.x19, (hm.regs _ _ x29).trans h.x29⟩
  intro p hp
  have hh : ∃ i : Fin 6, p.1 = 24 + 8 * i.val := by
    simp only [setup, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩
    · exact ⟨4, rfl⟩
    · exact ⟨5, rfl⟩
  obtain ⟨i, hi⟩ := hh
  exact (keepWord hm hwf (by change p.1 + 8 ≤ 368; rw [hi]; have := i.isLt; omega)
    (hi.symm ▸ hkeep i)).trans (h.fields p hp)

omit [Labels] in
/-- Updated weight cells are assembled from the three word writes certified by the executor. -/
theorem weightsBlock (map : Mapped d'.dmem (fb m0) F) {c j' : Nat}
    (hw : ∀ i : Fin 6, ∀ l : Fin 3, fw m0 d' (weightOff i + 8 * l.val) =
      (limb ((W m0 (if i.val < j' then c + 1 else c)).getD i 0) l).toBitVec) :
    Weights m0 c j' d' := fun i ↦
  ewAt_fw map (o := weightOff i) (by change 80 + 24 * i.val + 24 ≤ 368; have := i.isLt; omega) (hw i)

end
end NativeRustcVmArm.Tables.TableWeights
