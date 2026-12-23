module

public import NativeRustcX64.WotsLeaf.Leaf5
public import NativeRustcX64.WotsLeaf.TailEnv
public import NativeRustcX64.WotsLeaf.Tail
public import NativeRustcX64.WotsLeaf.ByteW

/-!
# The leaf: the output and the return (x86-64)

`stage7` (`b48`, then the epilogue): the digits and the leaf's first 20 bytes are assembled at
`1560` and copied to the output after the tag byte 1, which the output's first byte is set to:
`Run.Done (1 :: (x ++ leaf))`. The executor's region 2 is the output (`outS`); each byte it
writes there is a byte of the digits (at `8`) or of the leaf's hash (at `1528`), by `wsym`
(`outOK`).
-/

namespace NativeRustcX64.WotsLeafProof

open NativeRustc NativeRustc.Keccak LeanVM.Protocol.KeccakHash NativeRustcX64.Sym
  NativeRustc.Sphincs NativeRustcX64.InlineTh NativeRustcX64.Sphincs.WotsLeaf
open NativeRustcX64.Hasher.Finalize (after after_eq)

public section

/-- Output byte `1 + t` is the frame's byte `outSrc t`: digit `t`, then the leaf's hash. -/
def outSrc (t : Nat) : Nat := if t < 40 then 8 + t else 1528 + (t - 40)

/-- A symbolic state writes the tag byte 1 at the output and, for each other byte, a byte of the
frame at `outSrc`. -/
def outOK (S : SState) : Bool :=
  covers S.mem 2 0 1 (.lit 1) &&
    (List.range 60).all fun t ↦
      match findWrite 2 (1 + t) S.mem with
      | some (v, i) => wsym 40 v i == some (0, outSrc t)
      | none => false

/-- The writes of a symbolic state are in the frame below the saved registers or in the output. -/
def outBound (S : SState) : Bool :=
  S.mem.all fun w ↦ (w.r == 0 && decide (w.off + w.n ≤ 2360)) || (w.r == 2 && decide (w.off + w.n ≤ 61))

/-- **`b48`'s result**: the jump to the epilogue, RSP kept, the writes bounded, the output's
bytes (`outOK`). -/
theorem b48_facts : ∃ S : SState, exec b48 outS = some (S, .jump label_25) ∧ outOK S = true ∧
    outBound S = true ∧ S.reg .rsp = some (.ptr 0 0) :=
  ⟨_, run_b48, by native_decide, by native_decide, by native_decide⟩

section
variable (r : Run) [Labels]

/-- **The changes of a block of the output's environment** are in the frame below the saved
registers or in the output. -/
theorem Run.written_none (hpre : r.Pre) {m : MachineData} {vars : Nat → BitVec 64}
    {ret : BitVec 64} {S : SState} (hw : outBound S = true) :
    ∀ p, Sym.Written (r.noneEnv m vars ret) S p →
      (r.StackArea p ∧ ¬InRange (r.off 2360) 48 p) ∨ InRange r.outPtr 61 p := by
  have hb := r.base_toNat hpre
  obtain ⟨-, wo, -⟩ := r.pre_out hpre
  rintro p ⟨w, hwm, b, sz, hr, h1, h2⟩
  simp only [outBound, List.all_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq] at hw
  rcases hw w hwm with ⟨hw0, hwn⟩ | ⟨hw2, hwn⟩
  · rw [hw0] at hr
    cases hr
    left
    exact r.inRange_off hpre (a := 0) (n := 2360) (by native_decide) (by
      rw [show r.off 0 = r.base by simp [off], Sym.inRange_iff (by omega)]
      omega)
  · rw [hw2] at hr
    cases hr
    right
    rw [Sym.inRange_iff wo]
    unfold NoWrap at wo
    omega

/-- **The invariant with the output after a block of the output's environment.** -/
theorem Run.FrameO.of_none (hpre : r.Pre) {m m' : MachineData} (hF : r.Frame m)
    {vars : Nat → BitVec 64} {ret : BitVec 64} {S : SState}
    (hm : Match (r.noneEnv m vars ret) S m') (hwf : (r.noneEnv m vars ret).WF)
    (hsp : S.reg .rsp = some (.ptr 0 0)) (hw : outBound S = true) : r.FrameO m' := by
  have hwr := r.written_none hpre (m := m) (vars := vars) (ret := ret) hw
  have hs := hm.sameOutside hwf
  refine ⟨?_, ?_, ?_, fun p h ↦ hm.kept hwf p (hF.2.2.2 p h)⟩
  · rw [rspOf, hm.regs .rsp _ hsp]
    show r.base + BitVec.ofInt 64 0 = r.base
    simp
  · refine bytesAt_of_sameOutside hF.2.1 (SameOutside.mono hs hwr) fun i hi hp ↦ ?_
    rw [length_savedBytes] at hi
    have hb := r.base_toNat hpre
    have h1 := r.off_toNat hpre (a := 2360) (by omega)
    rcases hp with ⟨-, hn⟩ | hp
    · exact hn (inRange_self_add (by omega) (by native_decide))
    · refine r.not_out_of_area hpre ?_ hp
      rw [r.stackArea_iff hpre, Sym.toNat_add_ofNat _ _ (by omega)]
      omega
  · intro p hp
    exact (hs p fun h ↦ hp (by
      rcases hwr p h with ⟨ha, -⟩ | ho
      · exact Or.inr ha
      · exact Or.inl ho)).trans (hF.2.2.1 p fun h ↦ hp (Or.inr h))

end

section
variable [Host] {r : Run}

/-- **`b48` and the epilogue**: the digits and the leaf's first 20 bytes at the output after the
tag byte 1, then the return. -/
theorem stage7 (hp : Placed Sphincs.WotsLeaf.code r.k) (hpre : r.Pre) {x D : List UInt8}
    {m : MachineData} (hF : r.Frame m) (hK : r.LeafK x m)
    (hD : BytesAt m.dmem (r.off 1528) D) (hDl : D.length = 32) :
    Eventually (step1 Host.exe) (r.Done (1 :: (x ++ D.take 20)))
      ⟨m, Host.addrOf (r.k + NativeRustcX64.Sphincs.WotsLeaf.b48Offset)⟩ := by
  have hwf := r.none_wf hpre hF.2.2.2 (fun _ ↦ 0) 0
  have hm : Match (r.noneEnv m (fun _ ↦ 0) 0) outS m := by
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
          (w := r.outPtr.toNat.toUInt64) (n := frameRegion) rfl (by exact hK.out)
        show Sym.eval (r.noneEnv m (fun _ ↦ 0) 0) (.load 0 184 8) =
          (r.noneEnv m (fun _ ↦ 0) 0).base 2 + BitVec.ofInt 64 0
        rw [this, ptrWord]
        show r.outPtr = r.outPtr + BitVec.ofInt 64 0
        simp
  obtain ⟨S, hx, hok, hbd, hrsp⟩ := b48_facts
  refine blk r hp Sphincs.WotsLeaf.b48_in_code (List.cons_ne_nil _ _) hx hwf
    (fun _ h ↦ nomatch h) hm fun st hm1 hpc ↦ ?_
  have hFO := Run.FrameO.of_none r hpre hF hm1 hwf hrsp hbd
  simp only [outOK, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hok
  obtain ⟨hcov, hall⟩ := hok
  have hbytes : BytesAt st.data.dmem r.outPtr (1 :: (x ++ D.take 20)) := by
    have hlen : (1 :: (x ++ D.take 20)).length = 61 := by
      simp [hK.len, hDl]
    intro i hi
    have hi' : i < 61 := by rwa [hlen] at hi
    cases i with
    | zero =>
      have hf := findWrite_of_covers hcov 0 (by native_decide)
      rw [Nat.add_zero] at hf
      rw [hm1.mem 2 r.outPtr 61 rfl 0 hi']
      simp only [Sym.memByte, hf]
      simp [Sym.eval, byteOf]
    | succ t =>
      have ht : t < 60 := by omega
      have h1 := hall t ht
      rcases hfw : findWrite 2 (1 + t) S.mem with _ | ⟨v, j⟩
      · simp [hfw] at h1
      · rw [hfw] at h1
        have hw : wsym 40 v j = some (0, outSrc t) := by simpa using h1
        have hfw' : findWrite 2 (t + 1) S.mem = some (v, j) := by rwa [Nat.add_comm] at hfw
        rw [hm1.mem 2 r.outPtr 61 rfl (t + 1) hi']
        simp only [Sym.memByte, hfw']
        rw [byteOf_eval_of_wsym 40 v j 0 (outSrc t) hw]
        simp only [List.getElem_cons_succ]
        congr 1
        unfold outSrc
        split
        · rename_i hlt
          have hx : t < x.length := by rw [hK.len]; exact hlt
          have h' := hK.digits t hx
          rw [Run.off_add] at h'
          show (m.dmem.get? (r.base + BitVec.ofNat 64 (8 + t))).getD 0 = _
          have h'' : m.dmem.get? (r.base + BitVec.ofNat 64 (8 + t)) = some x[t] := h'
          rw [h'']
          simp [List.getElem_append_left hx]
        · rename_i hge
          have hx : ¬ t < x.length := by rw [hK.len]; exact hge
          have hd : t - 40 < D.length := by rw [hDl]; omega
          have h' := hD (t - 40) hd
          rw [Run.off_add] at h'
          show (m.dmem.get? (r.base + BitVec.ofNat 64 (1528 + (t - 40)))).getD 0 = _
          have h'' : m.dmem.get? (r.base + BitVec.ofNat 64 (1528 + (t - 40))) = some D[t - 40] := h'
          rw [h'']
          rw [List.getElem_append_right (by omega)]
          simp [List.getElem_take, hK.len]
  have hpc' : st.pc = Host.addrOf (r.k + NativeRustcX64.Sphincs.WotsLeaf.b40Offset) :=
    hpc.trans (labelAt' hp Sphincs.WotsLeaf.b40_in_code rfl)
  exact pc_at hpc' (epilogueO r hp hpre st.data hFO hbytes)

end

end

end NativeRustcX64.WotsLeafProof
