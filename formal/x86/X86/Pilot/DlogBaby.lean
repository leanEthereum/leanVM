module

public import X86.Pilot.DlogEntry

/-!
# `GPow::dlog`: a baby step

`goiStep`: from the head (`At22`, turn `j`), `w22` to `get_or_insert(g^j, j)` on the map at `H`, its contract
(`PostNz`), the map the model's `babyIt (j + 1)` (`MapOk.post`, `MapIs.step`), back at 27 (`At27`).
-/

namespace X86.Pilot.Dlog

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.GetOrInsert X86.Pilot.GPowX X86.Cfg X86.Code.F.Dlog_53c7eb9e
  X86.Pilot.DlogWalks X86.Pilot.RustAllocKit

@[expose] public section

def goiL : Label := "_RNvMNtNtCs6aX68PUoJQI_19stable_lean_vm_core3cpu5hintsNtB2_7WordMap13get_or_insert"

theorem trunc_lt {n : Nat} (h : n < 2 ^ 32) : UnOp.apply .trunc .W32 (BitVec.ofNat 64 n) = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  simp only [UnOp.apply, ext, low, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

theorem add1 (j : Nat) : BinOp.apply .add .W64 (BitVec.ofNat 64 j) (BitVec.ofNat 64 1) = BitVec.ofNat 64 (j + 1) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [← BitVec.ofNat_add]

section
variable [AllocModel]

/-- A table that is not data memory at the entry misses a range of the window. -/
theorem new_out {m : MachineData} (hw : Mapped m.dmem (WD m) (stack + 296))
    {P : BitVec 64} {n : Nat} (hN : NewIn m.dmem P n) {q : BitVec 64} (hq : InRange (WD m) (stack + 296) q) :
    ¬InRange P n q := fun hx => by
  obtain ⟨e, hlt⟩ := inRange_at hx
  obtain ⟨e2, hlt2⟩ := inRange_at hq
  have h1 := hN _ hlt
  rw [← e] at h1
  have h2 := hw _ hlt2
  rw [← e2, h1] at h2
  exact absurd h2 (by simp)

section
variable [XHostV]

/-- **The baby steps' memory kept** by a change inside the window that misses the header. -/
theorem Mem22.win {m : MachineData} (hpre : Pre m) {j : Nat} {d d' : DataMem} (hM : Mem22 m j d) {a : BitVec 64}
    {n : Nat} (hf : SameOutside d d' (InRange a n)) (hk : Kept d d') (ha : NoWrap a n)
    (h1 : (WD m).toNat ≤ a.toNat) (h2 : a.toNat + n ≤ (WD m).toNat + (stack + 288)) (hH : Apart a n (H m) 32) :
    Mem22 m j d' ∧ mP d' (H m) = mP d (H m) ∧ mN d' (H m) = mN d (H m) := by
  have w296 : NoWrap (WD m) (stack + 296) := hpre.wNw
  have w288 : NoWrap (WD m) (stack + 288) := hpre.wNw.mono (by omega)
  have hN0 := hM.ok.hNw
  have wn := hpre.wNw
  have ha' := ha
  unfold NoWrap at wn ha' hN0
  have hsub : ∀ q, InRange a n q → InRange (WD m) (stack + 296) q := fun q hq => by
    rw [inRange_iff ha] at hq
    rw [inRange_iff w296]
    omega
  have hX : ∀ q, InRange a n q → ¬InRange (H m) 32 q ∧
      (mN d (H m) ≠ 0 → ¬InRange (mP d (H m)) (24 * mN d (H m)) q) := fun q hq =>
    ⟨fun hx => by
      unfold Apart at hH
      rw [inRange_iff ha] at hq
      rw [inRange_iff hM.ok.hNw] at hx
      omega,
    fun hn => new_out hpre.wMap (hM.tN hn) (hsub q hq)⟩
  have hfw : SameOutside d d' (InRange (WD m) (stack + 288)) := hf.mono fun q hq => by
    rw [inRange_iff ha] at hq
    rw [inRange_iff w288]
    omega
  obtain ⟨hok, his, hP⟩ := hM.ok.keep hf hX fun _ => by rw [hpre.live hfw]
  have hN : mN d' (H m) = mN d (H m) := his.1
  exact ⟨⟨Gl.inWin hpre hM.gl hfw hk, hok, his.of_st hM.is, fun hn => by rw [hP, hN]; rw [hN] at hn; exact hM.tN hn,
    hM.box0⟩, hP, hN⟩

/-- The call to `get_or_insert`: RSP at the frame, the map at `H`, key `g^j`, value `j`. -/
structure Call22 (m : MachineData) (j : Nat) (mc : MachineData) : Prop where
  rsp : rspOf mc = F m
  self : GetOrInsert.selfOf mc = H m
  key : GetOrInsert.keyOf mc = babyPow j
  val : GetOrInsert.valOf mc = BitVec.ofNat 64 j
  df : mc.df = false
  mem : Mem22 m j mc.dmem
  lt : j < nBaby

theorem wr160 {m mc : MachineData} (hpre : Pre m) (hsp : rspOf mc = F m) : WR 160 mc = WD m := by
  have g := hpre.geo
  have gf := g.f
  have gw := g.w
  have glo := g.lo
  unfold WR
  apply BitVec.eq_of_toNat_eq
  rw [hsp, toNat_below (by omega), gf, gw]
  omega

/-- **`get_or_insert`'s precondition** at the call. -/
theorem goiPre {m : MachineData} (hpre : Pre m) {j : Nat} {mc : MachineData} (hC : Call22 m j mc) :
    GetOrInsert.Pre mc := by
  have g := hpre.geo
  have gf := g.f
  have gw := g.w
  have gh := g.h
  have glo := g.lo
  have gtop := g.top
  have wn := hpre.wNw
  have wG := hpre.wG
  have hW := wr160 hpre hC.rsp
  have hk := hC.mem.gl.kp
  unfold NoWrap at wn
  unfold Apart at wG
  have hstk : RStk 160 mc := by
    refine ⟨by rw [hC.rsp, gf]; omega, ?_, ?_, ?_, hC.df⟩
    · rw [hW]; exact (hpre.wMap.mono (by omega)).of_kept hk
    · rw [hW]; unfold NoWrap; omega
    · rw [hW]; unfold Apart; omega
  refine MapOk.pre (by rw [hC.self]; exact hC.mem.ok) ?_ ?_ hstk ?_
  · rw [hC.self, hW]
    unfold Apart
    omega
  · intro hn
    rw [hC.self] at hn ⊢
    rw [hW]
    have hT := hC.mem.ok.tbl hn
    exact (apart_none hpre.wMap hpre.wNw (by omega) (by omega) (hC.mem.tN hn)).mono (Nat.le_refl _) (by omega)
  · rw [hC.rsp, gf]
    have := hpre.al
    omega

omit [AllocModel] [XHostV] in
/-- Bytes the entry did not hold, a call machine kept from it does not either. -/
theorem none_back {d0 d : DataMem} (hk : Kept d0 d) {q : BitVec 64} (h : d.get? q = none) : d0.get? q = none := by
  cases hq : d0.get? q with
  | none => rfl
  | some y =>
    have := hk q (by rw [hq]; rfl)
    rw [h] at this
    exact absurd this (by simp)

/-- **The map after `get_or_insert`**: the model's next state, the table new, `Gl`. -/
theorem goiPost {m : MachineData} (hpre : Pre m) {j : Nat} {mc d' : MachineData} (hC : Call22 m j mc)
    (hq : GetOrInsert.PostNz mc d') : Mem22 m (j + 1) d'.dmem ∧ Kept m.dmem d'.dmem := by
  have hP := goiPre hpre hC
  have hM := hC.mem
  have hl : mL mc.dmem (GetOrInsert.selfOf mc) < 2 ^ 37 := by
    rw [hC.self, hM.is.2.1]
    have := babyIt_len j
    have : j < 131072 := hC.lt
    omega
  obtain ⟨hok', his'⟩ := MapOk.post hP hq (by rw [hC.self]; exact hM.ok) hl
  rw [hC.self] at hok' his'
  have hst := MapIs.step hM.is (fun hn => by rw [← hM.is.1] at hn ⊢; exact hM.ok.pow hn)
    (by rw [← hM.is.1]; have := hM.ok.big; omega) his'
  rw [hC.key, hC.val] at hst
  obtain ⟨⟨-, -, -, -, -, -, -, -, hblk, hfr, hsv⟩, -⟩ := hq
  have eP : GetOrInsert.ptrW mc = mP mc.dmem (H m) := by unfold GetOrInsert.ptrW mP; rw [hC.self]
  have eN : GetOrInsert.nOf mc = mN mc.dmem (H m) := by
    unfold GetOrInsert.nOf GetOrInsert.nW mN; rw [hC.self]
  have eQ : GetOrInsert.qOut mc d' = mP d'.dmem (H m) := by unfold GetOrInsert.qOut mP; rw [hC.self]
  have eNN : GetOrInsert.nnOf mc = mN d'.dmem (H m) := by
    rw [his'.1]
    have eL : GetOrInsert.lenOf mc = mL mc.dmem (H m) := by
      unfold GetOrInsert.lenOf GetOrInsert.lenW mL; rw [hC.self]
    show GetOrInsert.n1 (GetOrInsert.nOf mc) (GetOrInsert.lenOf mc) =
      GetOrInsert.n1 (mN mc.dmem (H m)) (mL mc.dmem (H m))
    rw [eN, eL]
  have hk0 := hM.gl.kp
  -- an old table's byte was not data memory at the entry
  have hOld : ∀ q, InRange (GetOrInsert.ptrW mc) (24 * GetOrInsert.nOf mc) q → m.dmem.get? q = none := by
    intro q hx
    rw [eP, eN] at hx
    by_cases hn : mN mc.dmem (H m) = 0
    · rw [hn] at hx
      unfold InRange at hx
      omega
    · obtain ⟨e, hlt⟩ := inRange_at hx
      rw [e]
      exact hM.tN hn _ hlt
  have hNew : NewIn m.dmem (GetOrInsert.qOut mc d') (24 * GetOrInsert.nnOf mc) := by
    by_cases hg : GetOrInsert.grOf mc
    · exact fun i hi => none_back hk0 ((hblk.1 hg).1.2.1 i hi)
    · obtain ⟨hQ, -⟩ := hblk.2 hg
      have e : GetOrInsert.nnOf mc = GetOrInsert.nOf mc := by
        have hg' : ¬GetOrInsert.grows (GetOrInsert.nOf mc) (GetOrInsert.lenOf mc) := hg
        unfold GetOrInsert.nnOf GetOrInsert.n1
        simp only [hg', ↓reduceIte]
      rw [hQ, e]
      intro i hi
      by_cases hn : GetOrInsert.nOf mc = 0
      · omega
      · exact hOld _ (inRange_add (by rw [eP, eN]; rw [eN] at hn; exact (hM.ok.tbl hn).2.1) hi)
  have hkd : Kept m.dmem d'.dmem := fun q hq => hsv.2.1 q (fun hx => by rw [hOld q hx] at hq; exact absurd hq (by simp))
    (hk0 q hq)
  have w288 : NoWrap (WD m) (stack + 288) := hpre.wNw.mono (by omega)
  have hW := wr160 hpre hC.rsp
  have g := hpre.geo
  have gf := g.f
  have gh := g.h
  have gw := g.w
  have glo := g.lo
  have gtop := g.top
  have wn := hpre.wNw
  unfold NoWrap at wn
  refine ⟨⟨⟨(hM.gl.so.trans hfr).mono fun q hq => ?_, hkd, fun q hq => ?_⟩, hok', hst, fun hn => ?_, hM.box0⟩, hkd⟩
  · rcases hq with hq | hx
    · exact hq
    rcases hx with hx | hx | hx | hx | hx
    · rw [hC.self, inRange_iff hM.ok.hNw] at hx
      refine .inr (.inr (.inl ?_))
      rw [inRange_iff w288]
      omega
    · exact .inr (.inr (.inr (.inr (hOld q hx))))
    · obtain ⟨e, hlt⟩ := inRange_at hx
      rw [e]
      exact .inr (.inr (.inr (.inr (hNew _ hlt))))
    · exact .inr (.inr (.inr (.inl hx)))
    · rw [hW, inRange_iff (nwOf (by omega))] at hx
      refine .inr (.inr (.inl ?_))
      rw [inRange_iff w288]
      omega
  · have hq' := hk0 q hq
    refine Eq.trans ?_ (hM.gl.lv q hq)
    by_cases hg : GetOrInsert.grOf mc
    · obtain ⟨hF, -, -, ho⟩ := hblk.1 hg
      refine ho q (fun h => ?_) ?_
      · have h0 := hF.2.1 0 (by have := (nnOf_ok hP).1; omega)
        rw [BitVec.add_zero, ← h] at h0
        rw [h0] at hq'
        exact absurd hq' (by simp)
      · by_cases hn : GetOrInsert.nOf mc = 0
        · exact .inl hn
        · refine .inr fun h => ?_
          have := hOld q (by
            rw [h]
            have hnw := (hM.ok.tbl (by rw [← eN]; exact hn)).2.1
            rw [← eP, ← eN] at hnw
            have := inRange_add hnw (i := 0) (by omega)
            rwa [BitVec.add_zero] at this)
          rw [this] at hq
          exact absurd hq (by simp)
    · exact (hblk.2 hg).2 q
  · rw [← eQ, ← eNN]
    exact hNew

/-- **What `get_or_insert` writes**: the header, the window below the frame, the registry, bytes the entry did not
hold. -/
theorem goiWr {m : MachineData} (hpre : Pre m) {j : Nat} {mc d' : MachineData} (hC : Call22 m j mc)
    (hq : GetOrInsert.PostNz mc d') {q : BitVec 64} (hx : GetOrInsert.Wr mc (GetOrInsert.qOut mc d') q) :
    InRange (H m) 32 q ∨ InRange (WD m) (stack + 192) q ∨ InRange base size q ∨ m.dmem.get? q = none := by
  have hP := goiPre hpre hC
  have hM := hC.mem
  have hk0 := hM.gl.kp
  obtain ⟨⟨-, -, -, -, -, -, -, -, hblk, -, -⟩, -⟩ := hq
  have eP : GetOrInsert.ptrW mc = mP mc.dmem (H m) := by unfold GetOrInsert.ptrW mP; rw [hC.self]
  have eN : GetOrInsert.nOf mc = mN mc.dmem (H m) := by
    unfold GetOrInsert.nOf GetOrInsert.nW mN; rw [hC.self]
  have hOld : ∀ q, InRange (GetOrInsert.ptrW mc) (24 * GetOrInsert.nOf mc) q → m.dmem.get? q = none := by
    intro q hx
    rw [eP, eN] at hx
    by_cases hn : mN mc.dmem (H m) = 0
    · rw [hn] at hx
      unfold InRange at hx
      omega
    · obtain ⟨e, hlt⟩ := inRange_at hx
      rw [e]
      exact hM.tN hn _ hlt
  rcases hx with hx | hx | hx | hx | hx
  · rw [hC.self] at hx
    exact .inl hx
  · exact .inr (.inr (.inr (hOld q hx)))
  · obtain ⟨e, hlt⟩ := inRange_at hx
    refine .inr (.inr (.inr ?_))
    rw [e]
    by_cases hg : GetOrInsert.grOf mc
    · exact none_back hk0 ((hblk.1 hg).1.2.1 _ hlt)
    · obtain ⟨hQ, -⟩ := hblk.2 hg
      have e2 : GetOrInsert.nnOf mc = GetOrInsert.nOf mc := by
        have hg' : ¬GetOrInsert.grows (GetOrInsert.nOf mc) (GetOrInsert.lenOf mc) := hg
        unfold GetOrInsert.nnOf GetOrInsert.n1
        simp only [hg', ↓reduceIte]
      rw [hQ] at hlt ⊢
      rw [e2] at hlt
      by_cases hn : GetOrInsert.nOf mc = 0
      · omega
      · exact hOld _ (inRange_add (by rw [eP, eN]; rw [eN] at hn; exact (hM.ok.tbl hn).2.1) hlt)
  · exact .inr (.inr (.inl hx))
  · rw [wr160 hpre hC.rsp] at hx
    exact .inr (.inl hx)

end

end

end

end X86.Pilot.Dlog
