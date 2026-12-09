module

public import NativeRustcX64.WotsLeaf.Leaf6

/-!
# The leaf: the tag byte and the return (x86-64)

`stage9` (`b50`, then `b40`): the output's first byte set to 1 (the executor's region 4 is the
output), then the epilogue: `Run.Done (1 :: bs)`.
-/

namespace NativeRustcX64.WotsLeafProof

open NativeRustc NativeRustc.Keccak LeanVM.Protocol.KeccakHash NativeRustcX64.Sym
  NativeRustc.Sphincs

public section

section
variable (r : Run) [Labels]

/-- The frame is apart from the output. -/
theorem Run.apart_frame_out (hpre : r.Pre) : Apart r.base frameRegion r.outPtr 91 := by
  have hA := (r.pre_out hpre).2.2
  have hw := r.below_toNat hpre
  have hb := r.base_toNat hpre
  simp only [Apart, wotsLeafStack_eq] at hA hw ⊢
  rw [Run.frameRegion_eq]
  omega

/-- The 16 bytes below the frame are apart from the output. -/
theorem Run.apart_below_out (hpre : r.Pre) : Apart (r.base - 16#64) 16 r.outPtr 91 := by
  have hA := (r.pre_out hpre).2.2
  have hw := r.below_toNat hpre
  have hb := r.base_toNat hpre
  have hlo : (r.base - 16#64).toNat = r.base.toNat - 16 := toNat_sub_ofNat (by omega)
  simp only [Apart, wotsLeafStack_eq] at hA hw ⊢
  rw [hlo]
  omega

/-- **The environment with the output as region 4 is well formed.** -/
theorem Run.env5_wf (hpre : r.Pre) {m : MachineData} (hk : Kept r.m0.dmem m.dmem) :
    (Sym.Env.ofMachine m (r.frameRegs ++ [(r.outPtr, 91)]) (fun _ ↦ 0) 0).WF := by
  have hb := r.base_toNat hpre
  have hlo : (r.base - 16#64).toNat = r.base.toNat - 16 := toNat_sub_ofNat (by omega)
  obtain ⟨om, onw, -⟩ := r.pre_out hpre
  have h0 := r.frame0_ok hpre hk
  have h1 : Mapped m.dmem (r.base - 16#64) 16 ∧ NoWrap (r.base - 16#64) 16 := by
    refine ⟨fun i hi ↦ r.area_mapped hpre hk ?_ ?_, ?_⟩
    · rw [Sym.toNat_add_ofNat _ _ (by omega), hlo]
      omega
    · rw [Sym.toNat_add_ofNat _ _ (by omega), hlo]
      omega
    · unfold NoWrap
      omega
  have hgm := (r.got hpre).1 "memcpy" (by simp)
  have hgs := (r.got hpre).1 "memset" (by simp)
  refine Sym.Env.wf_of ⟨h0, h1,
    ⟨fun i hi => hk _ ((r.got hpre).mapped (by simp : "memcpy" ∈ _) i hi), hgm.2.1⟩,
    ⟨fun i hi => hk _ ((r.got hpre).mapped (by simp : "memset" ∈ _) i hi), hgs.2.1⟩,
    ⟨fun i hi => hk _ (om i hi), onw⟩, trivial⟩ ?_
  have gout : ∀ l, l ∈ ["memcpy", "memset"] → Apart (gotAddr l) 8 r.outPtr 91 := fun l hl ↦
    ((r.got hpre).1 l hl).2.2.2 (r.outPtr, 91) (by simp)
  show List.Pairwise (fun e e' : BitVec 64 × Nat ↦ Apart e.1 e.2 e'.1 e'.2)
    [(r.base, frameRegion), (r.base - 16#64, 16), (gotAddr "memcpy", 8), (gotAddr "memset", 8),
      (r.outPtr, 91)]
  refine List.Pairwise.cons ?_ (List.Pairwise.cons ?_ (List.Pairwise.cons ?_
    (List.Pairwise.cons ?_ (List.Pairwise.cons (by simp) List.Pairwise.nil))))
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl
    · change Apart r.base frameRegion (r.base - 16#64) 16
      unfold Apart
      omega
    · exact (r.got_apart_frame hpre (by simp)).symm
    · exact (r.got_apart_frame hpre (by simp)).symm
    · exact r.apart_frame_out hpre
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    · exact (r.got_apart_below hpre (by simp)).symm
    · exact (r.got_apart_below hpre (by simp)).symm
    · exact r.apart_below_out hpre
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · simpa using (r.got hpre).2
    · exact (gout _ (by simp)).symm.symm
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl
    exact gout _ (by simp)

end

section
variable [Host] {r : Run}

theorem written_out1 {env : Sym.Env} {S : SState} {p : BitVec 64} (hpre : r.Pre)
    (hr : env.regions[4]? = some (r.outPtr, 91))
    (hall : ∀ w ∈ S.mem, w.r = 4 ∧ w.off + w.n ≤ 1) (h : Sym.Written env S p) :
    InRange r.outPtr 1 p := by
  obtain ⟨w, hw, b, sz, hbw, h1, h2⟩ := h
  obtain ⟨hr4, hn⟩ := hall w hw
  rw [hr4, hr] at hbw
  cases hbw
  obtain ⟨-, hnw, -⟩ := r.pre_out hpre
  rw [Sym.inRange_iff (by unfold NoWrap at hnw; omega)]
  omega

/-- **`b50` and the epilogue**: the output's first byte set to 1, then the return. -/
theorem stage9 (hp : Placed Sphincs.WotsLeaf.code r.k) (hpre : r.Pre) {m : MachineData}
    (hF : r.FrameO m) (hr14 : Run.RegIs m .r14 r.outPtr) {B : List UInt8}
    (hBl : B.length = 90) (hB : BytesAt m.dmem r.out1 B) :
    Eventually (step1 Host.exe) (r.Done (1 :: B))
      ⟨m, Host.addrOf (r.k + NativeRustcX64.Sphincs.WotsLeaf.b50Offset)⟩ := by
  have hk := Sphincs.WotsLeaf.b50_in_code.trans hp.1 (List.cons_ne_nil _ _)
  have hwf := r.env5_wf hpre hF.2.2.2 (m := m)
  have hm : Sym.Match (Sym.Env.ofMachine m (r.frameRegs ++ [(r.outPtr, 91)]) (fun _ ↦ 0) 0) outS m :=
    Sym.match_ofMachine ⟨rfl, rfl, rfl, rfl, rfl, trivial⟩
      ⟨by
        show rspOf m = r.base + BitVec.ofInt 64 0
        simpa only [BitVec.ofInt_ofNat, BitVec.add_zero] using hF.1,
        by
          show reg m .r14 = r.outPtr + BitVec.ofInt 64 0
          simpa only [BitVec.ofInt_ofNat, BitVec.add_zero] using (show reg m .r14 = r.outPtr from hr14),
        trivial⟩ trivial trivial
      ⟨Run.alias8 r, by
        change r.base + BitVec.ofInt 64 (-16) = (r.base - 16#64) + BitVec.ofInt 64 0
        rw [show BitVec.ofInt 64 (-16) = -16#64 by decide, show BitVec.ofInt 64 0 = 0#64 by decide]
        bv_omega, trivial⟩
  refine Sym.exec_then hk run_b50 hwf (fun _ h ↦ nomatch h) hm fun st hm' hpc ↦ ?_
  have hsame := hm'.sameOutside hwf
  have hsame' : SameOutside m.dmem st.data.dmem (InRange r.outPtr 1) :=
    SameOutside.mono hsame (fun p hp ↦ written_out1 hpre rfl (by decide +kernel) hp)
  have hmono : ∀ {p}, InRange r.outPtr 1 p → InRange r.outPtr 91 p := fun {p} h ↦ by
    unfold InRange at h ⊢
    omega
  have hFO : r.FrameO st.data := by
    unfold Run.FrameO
    refine ⟨?_, ?_, ?_, fun p h ↦ hm'.kept hwf p (hF.2.2.2 p h)⟩
    · rw [rspOf, hm'.regs .rsp _ rfl]
      show r.base + BitVec.ofInt 64 0 = r.base
      simp
    · refine bytesAt_of_sameOutside hF.2.1 hsame' fun i hi h ↦ ?_
      rw [Run.length_savedBytes] at hi
      exact Apart.not_inRange (r.apart_off_ext hpre (a := 3640) (n := 48) (by decide)
        (r.pre_out hpre).2.2)
        (by unfold NoWrap; have := r.base_toNat hpre; have := r.off_toNat hpre (a := 3640) (by decide); omega)
        (r.pre_out hpre).2.1 hi (hmono h)
    · intro p hp
      rw [hsame' p fun h ↦ hp (Or.inl (hmono h))]
      exact hF.2.2.1 p hp
  have hbytes : BytesAt st.data.dmem r.outPtr (1 :: B) := by
    have h1 : BytesAt st.data.dmem r.outPtr [1] := by
      have := hm'.bytesAt_write (r := 4) (o := 0) (n := 1) (b := r.outPtr) (sz := 91)
        rfl (by decide) (v := .lit 1) (by decide +kernel)
      simpa [Sym.eval, byteOf] using this
    have h2 : BytesAt st.data.dmem r.out1 B := by
      refine bytesAt_of_sameOutside hB hsame' fun i hi h ↦ ?_
      have := r.out1_toNat hpre
      obtain ⟨-, hnw, -⟩ := r.pre_out hpre
      unfold NoWrap at hnw
      rw [Sym.inRange_iff (by omega), Sym.toNat_add_ofNat _ _ (by omega)] at h
      omega
    exact bytesAt_append' (p := [1]) h1 h2
  have hpc' : st.pc = Host.addrOf (r.k + NativeRustcX64.Sphincs.WotsLeaf.b40Offset) :=
    hpc.trans (labelAt' hp Sphincs.WotsLeaf.b40_in_code rfl)
  exact pc_at hpc' (epilogueO r hp hpre st.data hFO hbytes)

end

end

end NativeRustcX64.WotsLeafProof
