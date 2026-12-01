module

public import X86.Pilot.GrindNEntry
public import X86.Pilot.AddScalarCall
public meta import X86.Code.F.Grind_ce796b59
public meta import X86.Sym

/-!
# `ProverState::grind`: the stream across `grind_from`, and `grow_one`

What `grind_from`'s frame keeps of the stream (`hdr_keep`, `blk_outH`); the store's point when the stream has room
(`noGrow`); `grow_one`'s precondition at the call (`callPre`) and the store's point it returns to (`afterCall`).
-/

namespace X86.Pilot.GrindN

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.GrindNWalks
  X86.Code.F.Grind_ce796b59 X86.Pilot.ProverTr
open X86.Pilot.AddScalar (selfOf vOf lenM capM ptrM blkM xsOf mapped_in out_grow if_neg')

@[expose] public section

/-- A byte outside `Y` missing data memory after a frame `X ∨ Y`, `X` data memory, missed it before. -/
theorem none_back2 {d d' : DataMem} {X Y : BitVec 64 → Prop} (hX : ∀ q, X q → (d.get? q).isSome)
    (hf : SameOutside d d' (fun q => X q ∨ Y q)) (hk : Kept d d') {q : BitVec 64} (hy : ¬Y q)
    (hq : d'.get? q = none) : d.get? q = none := by
  by_cases h : X q
  · have := hk _ (hX q h)
    rw [hq] at this
    cases this
  · rw [← hf q fun h' => h'.elim h hy]
    exact hq

variable [AllocModel] [XHostV]

theorem hdr_outH {K : Nat} {m : MachineData} (hpre : Pre K m) : ∀ i < 24, ¬XH K m (vOf m + BitVec.ofNat 64 i) := by
  obtain ⟨-, hW, h0, w0, s0, sW, -, sG, b0, hv, -⟩ := geo hpre
  intro i hi h
  have e : (vOf m + BitVec.ofNat 64 i).toNat = (selfOf m).toNat + 232 + i := by
    rw [toNat_add_ofNat _ _ (by omega_only [hv, s0, hi]), hv]
  rcases h with h | h | h
  · rw [inRange_iff (by omega_only [s0]), e] at h
    omega_only [h, hi]
  · rw [inRange_iff (by omega_only [b0]), e] at h
    omega_only [h, sG, hi]
  · rw [inRange_iff (by omega_only [w0]), e] at h
    omega_only [h, sW, hi]

theorem blk_outH {K : Nat} {m : MachineData} (hpre : Pre K m) (hc : capM m ≠ 0) :
    ∀ i < capM m * 16, ¬XH K m (ptrM m + BitVec.ofNat 64 i) := by
  obtain ⟨-, hW, h0, w0, s0, sW, -, sG, b0, hv, -⟩ := geo hpre
  obtain ⟨-, -, -, o4, o5, -⟩ := hpre.vec.own hc
  have bW := hpre.bW hc
  have bS := hpre.bS hc
  unfold NoWrap at o4
  unfold Apart at bW bS o5
  unfold capM ptrM at *
  intro i hi h
  have e : (ptrAt m.dmem (vOf m) + BitVec.ofNat 64 i).toNat = (ptrAt m.dmem (vOf m)).toNat + i :=
    toNat_add_ofNat _ _ (by omega_only [o4, hi])
  rcases h with h | h | h
  · rw [inRange_iff (by omega_only [s0]), e] at h
    omega_only [h, bS, hi]
  · rw [inRange_iff (by omega_only [b0]), e] at h
    omega_only [h, o5, hi]
  · rw [inRange_iff (by omega_only [w0]), e] at h
    omega_only [h, bW, hi]

/-- The header, kept since the entry. -/
theorem hdr_keep {K : Nat} {m : MachineData} (hpre : Pre K m) {d : DataMem} (hfr : SameOutside m.dmem d (XH K m))
    (hk : Kept m.dmem d) (hl : ∀ q, live d q = live m.dmem q) :
    VecAt d (vOf m) 16 ∧ word d (vOf m) = word m.dmem (vOf m) ∧ ptrAt d (vOf m) = ptrM m ∧
      lenAt d (vOf m) = lenM m := by
  have ho := hdr_outH hpre
  have hv0 : word d (vOf m) = word m.dmem (vOf m) := hfr.word fun i hi => ho i (by omega)
  have hw : ∀ o, o + 8 ≤ 24 → word d (vOf m + BitVec.ofNat 64 o) = word m.dmem (vOf m + BitVec.ofNat 64 o) :=
    fun o ho' => hfr.word fun i hi => by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact ho _ (by omega)
  have hv8 : ptrAt d (vOf m) = ptrM m := hw 8 (by decide)
  have hv16 : lenAt d (vOf m) = lenM m := by unfold lenAt lenM lenAt; rw [hw 16 (by decide)]
  exact ⟨hpre.vec.keep hv0 hv8 hv16 hl hk, hv0, hv8, hv16⟩

omit [XHostV] in
theorem Hd.move {K n : Nat} {m : MachineData} {st st' : MachineState} (h : Hd K m n st)
    (hr : ∀ q ∈ [Reg64.r12, .r13, .rbp, .rax, .rdx], reg st'.data q = reg st.data q)
    (hbx : reg st'.data .rbx = selfOf m) (hsp : rspOf st'.data = rspOf st.data) (hd : st'.data.dmem = st.data.dmem)
    (hdf : st'.data.df = st.data.df) : Hd K m n st' :=
  ⟨hbx, (hr _ (by simp)).trans h.rax, (hr _ (by simp)).trans h.rdx, (hr _ (by simp)).trans h.rbp,
    (hr _ (by simp)).trans h.r12, (hr _ (by simp)).trans h.r13, hsp.trans h.rsp,
    ⟨by rw [hd]; exact h.cf.words, hdf.trans h.cf.df, by rw [hd]; exact h.cf.kept⟩, by rw [hd]; exact h.fr,
    by rw [hd]; exact h.live, by rw [hd]; exact h.gr⟩

/-- **Room in the stream**: the store's point, nothing moved. -/
theorem noGrow {K n : Nat} {m : MachineData} (hpre : Pre K m) {st : MachineState} (hH : Hd K m n st)
    (h14 : reg st.data .r14 = BitVec.ofNat 64 n) (h15 : reg st.data .r15 = BitVec.ofNat 64 (lenM m))
    (hne : lenM m ≠ capM m) : St K m n st := by
  obtain ⟨hV, hv0, hv8, hv16⟩ := hdr_keep hpre hH.fr hH.cf.kept hH.live
  have hle := hpre.vec.le
  have hc : capM m ≠ 0 := by unfold lenM capM at *; omega
  have hcap : capAt st.data.dmem (vOf m) = capM m := by unfold capAt capM capAt; rw [hv0]
  obtain ⟨-, -, -, o4, -, -⟩ := hpre.vec.own hc
  have hblk : blkM m = capM m * 16 := by unfold blkM blkAt; exact if_neg' hc
  have hout := blk_outH hpre hc
  refine ⟨hH.rbx, h14, h15, hH.rbp, hH.r12, hH.r13, hH.rsp, hV, hv16, by rw [hcap]; unfold lenM capM at *; omega,
    ?_, ?_, ?_, ?_, hH.cf.words, hH.cf.df, KeptOut.of_kept hH.cf.kept _, hH.gr, hH.fr.mono fun q h => ?_⟩
  · rw [hv8]
    exact elems_keep hH.fr fun i hi => hout i (by unfold lenM capM at *; omega)
  · rw [hv8, hcap, hblk]
    exact Realloc.refl (by unfold capM ptrM at *; exact o4) fun q => hH.live q
  · rw [hv8, hcap]; exact hpre.bS hc
  · rw [hv8, hcap]; exact hpre.bW hc
  · rcases h with h | h | h
    · exact .inl h
    · exact .inr (.inr (.inr (.inr (.inl h))))
    · exact .inr (.inr (.inr (.inr (.inr h))))

/-- `grow_one`'s window as a number. -/
theorem gw {K : Nat} {m d : MachineData} (hpre : Pre K m) (hsp : rspOf d = B m) :
    (GrowOne.W d).toNat = (rspOf m).toNat - (stack + 248) := by
  obtain ⟨hB, hW, h0, -, -, -, -, -, -, -, kG⟩ := geo hpre
  unfold GrowOne.W
  rw [hsp, toNat_below (by omega_only [hB, h0, kG]), hB]
  omega_only [h0, kG]

/-- The old block misses a range apart from it. -/
theorem oldOut {K : Nat} {m : MachineData} (hpre : Pre K m) {a : BitVec 64} {n : Nat} (hn : NoWrap a n)
    (h : capM m ≠ 0 → Apart (ptrM m) (capM m * 16) a n) :
    ∀ i < n, ¬InRange (ptrM m) (blkM m) (a + BitVec.ofNat 64 i) := by
  intro i hi
  unfold blkM blkAt
  split
  · intro hin
    rw [inRange_iff (by have := (ptrAt m.dmem (vOf m)).isLt; omega)] at hin
    omega
  · next hc =>
    obtain ⟨-, -, -, o4, -, -⟩ := hpre.vec.own hc
    exact not_inRange_of_apart (h hc).symm hn o4 hi

theorem oldS {K : Nat} {m : MachineData} (hpre : Pre K m) :
    ∀ i < 232, ¬InRange (ptrM m) (blkM m) (selfOf m + BitVec.ofNat 64 i) :=
  oldOut hpre (hpre.sN.mono (by decide)) hpre.bS

theorem oldW {K : Nat} {m : MachineData} (hpre : Pre K m) :
    ∀ i < stack + K + 40, ¬InRange (ptrM m) (blkM m) (W (K + 32) m + BitVec.ofNat 64 i) :=
  oldOut hpre (by have := hpre.stk.wNw; unfold NoWrap at this ⊢; omega_only [this]) hpre.bW

theorem oldB {K : Nat} {m : MachineData} (hpre : Pre K m) :
    ∀ i < 40, ¬InRange (ptrM m) (blkM m) (B m + BitVec.ofNat 64 i) :=
  oldOut hpre (frame_ok hpre).2 fun hc => by
    obtain ⟨hB, hW, h0, w0, -, -, -, -, -, -, -⟩ := geo hpre
    have := hpre.bW hc
    unfold Apart at this ⊢
    unfold capM ptrM at *
    omega_only [this, hB, hW, h0, w0]

/-- **`grow_one`'s precondition** at the call, the header kept since the entry. -/
theorem callPre {K : Nat} {m d : MachineData} (hpre : Pre K m) (hrdi : reg d .rdi = vOf m) (hsp : rspOf d = B m)
    (hfr : SameOutside m.dmem d.dmem (XH K m)) (hk : Kept m.dmem d.dmem) (hl : ∀ q, live d.dmem q = live m.dmem q)
    (hdf : d.df = m.df) (hfull : lenM m = capM m) : GrowOne.PreNN 8 16 d := by
  obtain ⟨hV, hv0, hv8, hv16⟩ := hdr_keep hpre hfr hk hl
  have hcap : capAt d.dmem (vOf m) = capM m := by unfold capAt capM capAt; rw [hv0]
  have hg := gw hpre hsp
  obtain ⟨hB, hW, h0, w0, s0, sW, wG, sG, b0, hv, kG⟩ := geo hpre
  have al := hpre.al
  obtain ⟨hvM, hvN⟩ := hdr_ok hpre
  refine growPre hrdi hV (by rw [hcap]; exact hpre.fit hfull) (by rw [hsp, hB]; omega_only [h0, kG])
    (by rw [hsp, hB]; omega_only [h0, al]) ?_ ?_ ?_ (hvM.of_kept hk) hvN ?_ ?_ (fun hc => ?_)
    (hdf.trans hpre.stk.df)
  · exact (part_ok hpre.stk.wMap hpre.stk.wNw hk (b := GrowOne.W d) (n := stack + 224)
      (by omega_only [hg, hW, h0, kG]) (by omega_only [hg, hW, h0, kG])).1
  · unfold NoWrap; omega_only [hg, hW, h0, w0, kG]
  · unfold Apart; omega_only [hg, hW, h0, w0, wG, kG]
  · unfold Apart; rw [hv]; omega_only [sG]
  · unfold Apart; rw [hv]; omega_only [hg, hW, h0, w0, sW, kG]
  · rw [hv8]
    rw [hcap] at hc ⊢
    have := hpre.bW hc
    unfold Apart at this ⊢
    omega_only [this, hg, hW, h0, kG]

end

end X86.Pilot.GrindN
