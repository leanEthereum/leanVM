module

public import X86.Pilot.RoundSample
public meta import X86.Code.F.Round_2cec2052
public meta import X86.Sym

/-!
# `Sumcheck::round`: the call to `sample`

The walk to the call (`wD`), `sample`'s precondition, and back with the challenge and `Mid m (t2 m)` (`smpStep`).
-/

namespace X86.Pilot.Round

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.ProverTr
  X86.Model.Keccak X86.Pilot.RoundWalks X86.Code.F.Round_2cec2052
open X86.Pilot.KeccakF (rcL rcBytes rcBytes_length tbl)
open X86.Pilot.AddScalar (keep_of)

@[expose] public section

variable [AllocModel] [XHostV]

/-- A part of the stack window: data memory past `add_round_poly`, not wrapping. -/
theorem winM {m : MachineData} (hpre : Pre m) {d : DataMem} (hko : KeptOut m.dmem d (InRange (ptrS m) (blkS m)))
    {b : BitVec 64} {n : Nat} (h1 : (W 760 m).toNat ≤ b.toNat) (h2 : b.toNat + n ≤ (W 760 m).toNat + (stack + 792)) :
    Mapped d b n ∧ NoWrap b n := by
  have w0 := hpre.fN
  unfold NoWrap at w0
  have hn : NoWrap b n := by unfold NoWrap; omega_only [w0, h2]
  refine ⟨keptM hko (mapped_sub hpre.fM hpre.fN h1 h2) (sOut hpre hn fun hc => ?_), hn⟩
  have := hpre.sW hc
  unfold Apart at this ⊢
  omega_only [this, h1, h2]

/-- The round constants through `Mid`'s frame and a write to the stack window. -/
theorem rcKeep {m : MachineData} (hpre : Pre m) {d d' : DataMem} (hf : SameOutside m.dmem d (FrA m))
    {X : BitVec 64 → Prop} (hf' : SameOutside d d' X) (hX : ∀ q, X q → InRange (W 760 m) (stack + 760) q) :
    BytesAt d' (tbl rcL) rcBytes := by
  refine hpre.rcAt.of_sameOutside (hf.trans hf') fun i hi h => ?_
  rw [rcBytes_length] at hi
  have hw : ¬InRange (W 760 m) (stack + 760) (tbl rcL + BitVec.ofNat 64 i) := out_W hpre.rcW hpre.rcNw hpre.fN i hi
  rcases h with (h | h | h | h | h) | h
  · exact not_inRange_of_apart hpre.rcP hpre.rcNw hpre.pN hi h
  · exact sOut hpre hpre.rcNw (fun hc => (hpre.rcS hc).symm) i hi h
  · exact not_inRange_of_apart hpre.rcG hpre.rcNw base_nw hi h
  · exact hw h
  · have := Mapped.of_bytesAt hpre.rcAt i (by rw [rcBytes_length]; exact hi)
    rw [h] at this; cases this
  · exact hw (hX _ h)

/-- The frame within the stack window and the stack arguments, apart from the stream's block. -/
theorem frameS {m : MachineData} (hpre : Pre m) : Mapped m.dmem (B m) 144 ∧ NoWrap (B m) 144 ∧
    (capS m ≠ 0 → Apart (ptrS m) (capS m * 16) (B m) 144) := by
  obtain ⟨hB, hW, h0, w0, -, -, -, -, -, -, -, -, -, -⟩ := geo hpre
  refine ⟨(frame_ok hpre).1, (frame_ok hpre).2, fun hc => ?_⟩
  have := hpre.sW hc
  unfold Apart at this ⊢
  omega_only [this, hB, hW, h0]

/-- **The call to `sample`**: back with the challenge in RAX:RDX and `Mid m (t2 m)`. -/
theorem smpStep {k : Nat} (hp : Placed code k) (hsmp : Spec (Labels.label smpL) Sample.Pre Sample.Post)
    {m : MachineData} (hpre : Pre m) {st : MachineState} (hpc : st.pc = Host.addrOf (k + 52))
    (h14 : reg st.data .r14 = psOf m) (hM : Mid m (t1 m) st) :
    Eventually (stepX) (fun st' => st'.pc = Host.addrOf (k + 54) ∧ reg st'.data .rax = ch0 m ∧
      reg st'.data .rdx = ch1 m ∧ reg st'.data .r14 = psOf m ∧ Mid m (t2 m) st') st := by
  obtain ⟨hB, hW, h0, w0, wG, b0, p0, pW, pG, -, -, -, -, hv⟩ := geo hpre
  obtain ⟨hBm0, hBn, hBs⟩ := frameS hpre
  have hBm := keptM hM.ko hBm0 (sOut hpre hBn hBs)
  have hwf : (EB k 54 m st).WF := by env_with [⟨hBm, hBn⟩] []
  have hrsp := hM.rsp
  have hm : Match (EB k 54 m st) SB st.data := by match_with using [SB] [hrsp] []
  ok_split wD_ok with hk hdi hsp hw0 hww hr
  refine walk_then hp wD hwf (by walk_ret) hpc hm ⟨fun st2 ⟨hm2, _, hpc2⟩ => ?_, trivial⟩
  have hf2 := walk_fr hm2 hwf rfl hBn (n := 8) (by decide) hww
  have hk2 : Kept st.data.dmem st2.data.dmem := hm2.kept hwf
  have hsp2 : rspOf st2.data = B m := (reg_of hm2 hsp).trans (ptr0 rfl)
  have hs2 : Sample.selfOf st2.data = psOf m := (reg_of hm2 hdi).trans h14
  have hF : Sample.F st2.data = B m - BitVec.ofNat 64 304 := by unfold Sample.F; rw [hsp2]
  have hFn : (B m - BitVec.ofNat 64 304).toNat = (B m).toNat - 304 := toNat_below (by omega_only [hB, h0])
  have hB8 : ∀ i < 232, ¬InRange (B m) 8 (psOf m + BitVec.ofNat 64 i) := fun i hi h => by
    rw [inRange_iff (by omega_only [hB, h0, w0]), toNat_add_ofNat _ _ (by omega_only [p0, hi])] at h
    omega_only [h, hB, hW, h0, pW, hi]
  have htr2 : TAt st2.data.dmem (psOf m) (t1 m) :=
    ⟨fun j hj => (hf2.word (a := psOf m + BitVec.ofNat 64 (24 + 8 * j)) fun i hi h =>
      hB8 (24 + 8 * j + i) (by omega_only [hj, hi]) (by rw [BitVec.add_assoc, ← BitVec.ofNat_add] at h; exact h)).trans
        (hM.tr.1 j hj),
     (hf2.word (a := psOf m + BitVec.ofNat 64 224) fun i hi h => hB8 (224 + i) (by omega_only [hi])
      (by rw [BitVec.add_assoc, ← BitVec.ofNat_add] at h; exact h)).trans hM.tr.2⟩
  have hgr2 : word st2.data.dmem (psOf m) = 0 :=
    (hf2.word fun i hi => hB8 i (by omega_only [hi])).trans hM.gr
  have hpM : Mapped st2.data.dmem (psOf m) 232 :=
    (keptM hM.ko (hpre.pM.mono (by decide)) (sOut hpre (hpre.pN.mono (by decide))
      fun hc => (hpre.sP hc).mono (Nat.le_refl _) (by decide))).of_kept hk2
  obtain ⟨hFM, hFN⟩ := winM hpre hM.ko (b := B m - BitVec.ofNat 64 304) (n := 312)
    (by rw [hFn]; omega_only [hB, hW, h0]) (by rw [hFn]; omega_only [hB, hW, h0])
  have hpre2 : Sample.Pre st2.data := by
    refine ⟨by rw [hs2]; exact hpM, by rw [hs2]; exact hpre.pN.mono (by decide), by rw [hsp2]; omega_only [hB, h0],
      by rw [hF]; exact hFM.of_kept hk2, by rw [hF]; exact hFN, ?_,
      rcKeep hpre hM.fr hf2 fun q h => B_in hpre (o := 0) (n := 8) (by decide) (by rw [BitVec.add_zero]; exact h),
      hpre.rcNw, by rw [hs2]; exact hpre.rcP.mono (Nat.le_refl _) (by decide), ?_⟩
    · rw [hs2, hF]; unfold Apart; rw [hFn]; omega_only [hB, hW, h0, pW]
    · rw [hF]; have := hpre.rcW; unfold Apart at this ⊢; rw [hFn]; omega_only [this, hB, hW, h0]
  refine call_leaf hpc2 hsmp hpre2 fun st3 hpc3 hsp3 hq => .done _ ⟨hpc3, ?_⟩
  obtain ⟨hg3, -, h0b, hcs, hk3, hdf3⟩ := hq
  have htag : Sample.tagOf st2.data % 2 = 0 := by
    unfold Sample.tagOf
    rw [hs2]
    have := byteOf_word (hpM.mono (by decide)) hgr2 (i := 0) (by decide)
    rw [BitVec.add_zero] at this
    rw [this]
    rfl
  obtain ⟨hax, hdx, hz, hl, hn, hfs⟩ := h0b htag
  have hlanes : KeccakF.lanesAt st2.data.dmem (psOf m + BitVec.ofNat 64 24) = stT (t1 m) := by
    unfold KeccakF.lanesAt stT
    refine congrArg Vector.ofFn (funext fun j => congrArg UInt64.ofBitVec ?_)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact htr2.1 j.val j.isLt
  have hL : Sample.L st2.data = L1 m := by
    unfold Sample.L L1 Sample.stOf
    rw [hs2, hlanes]
  rw [hs2, hF] at hfs
  rw [hs2] at hg3 hn
  unfold Sample.stOf at hz hl
  rw [hs2] at hz hl
  rw [hL] at hax hdx hl
  have hXw : ∀ q, (InRange (B m) 8 q ∨ InRange (psOf m) 232 q ∨ InRange (B m - BitVec.ofNat 64 304) 304 q) →
      InRange (psOf m) 232 q ∨ InRange (W 760 m) (stack + 656) q := by
    rintro q (h | h | h)
    · refine .inr ?_
      unfold InRange at h ⊢
      rw [BitVec.toNat_sub] at h ⊢
      have := q.isLt
      omega_only [h, this, hB, hW, h0]
    · exact .inl h
    · refine .inr ?_
      unfold InRange at h ⊢
      rw [BitVec.toNat_sub, hFn] at h
      rw [BitVec.toNat_sub]
      have := q.isLt
      omega_only [h, this, hB, hW, h0]
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8⟩ := hM.mem hpre (hf2.trans hfs) hXw (hk2.trans hk3)
  refine ⟨hax, hdx, (hcs _ rfl).trans ((keep_of hm2 hk (by simp)).trans h14),
    ⟨(hcs _ rfl).trans ((keep_of hm2 hk (by simp)).trans hM.rbx),
    (hcs _ rfl).trans ((keep_of hm2 hk (by simp)).trans hM.r12), by rw [hsp3, hsp2], m1,
    hdf3.trans (hm2.df.trans hM.df), ⟨fun j hj => ?_, by rw [hn]; rfl⟩, hg3, m2, m3, m4, m5, m6, m7, m8⟩⟩
  show word st3.data.dmem (psOf m + BitVec.ofNat 64 (24 + 8 * j)) = (if j < 16 then 0 else (lane (L1 m) j).toBitVec)
  rw [BitVec.ofNat_add, ← BitVec.add_assoc]
  split
  · next h => exact hz j h
  · next h => exact hl j (by omega_only [h]) hj

end

end X86.Pilot.Round
