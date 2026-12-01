module

public import X86.Pilot.LogBelowAt

/-!
# `GPow::log_below`: `get` on a `GPow`'s map, and the entry

`getPre`, `getPost`: `WordMap::get`'s contract on a map `MapIs` a state, its result `getS`. `entry`: `w0` (the pushes,
`bound`, `x` and `self` kept), then `index.get(x)`, to `At15`.
-/

namespace X86.Pilot.LogBelow

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.GPowX X86.Pilot.ExtKit X86.Cfg X86.Code.F.Log_below_bcb8c248
  X86.Pilot.LogBelowWalks

@[expose] public section

/-- The label of `WordMap::get`. -/
def getL : Label := "_RNvMNtNtCs6aX68PUoJQI_19stable_lean_vm_core3cpu5hintsNtB2_7WordMap3get"

section
variable [AllocModel]

/-- **`get`'s precondition** on a map at `h` that is `c`. -/
theorem getPre {m1 : MachineData} {h : BitVec 64} {c : St} (hk : MapOk m1.dmem h) (hs : MapIs m1.dmem h c)
    (hsl : WordMapSlot.slotsOf m1 = mP m1.dmem h) (hln : WordMapSlot.lenOf m1 = c.2.1)
    (h2 : c.2.1 ≠ 0 → 2 ≤ c.2.1 ∧ GetOrInsert.cntT c.1 c.2.1 < c.2.1)
    (kLo : 32 ≤ (rspOf m1).toNat) (kM : Mapped m1.dmem (WordMapGet.F m1) 40) (kN : NoWrap (WordMapGet.F m1) 40)
    (hap : c.2.1 ≠ 0 → Apart (mP m1.dmem h) (24 * c.2.1) (WordMapGet.F m1) 40) : WordMapGet.Pre m1 := by
  refine ⟨kLo, kM, kN, fun hn => ?_⟩
  rw [hln] at hn
  have hT := tblIs_of hk hs hn
  obtain ⟨h2', hc⟩ := h2 hn
  refine ⟨by rw [hln]; exact h2', by rw [hln]; exact hT.pow, by rw [hln, hsl]; exact hT.map,
    by rw [hln, hsl]; exact hT.nw, by rw [hln, hsl]; exact hap hn, ?_⟩
  rw [hln, hsl]
  exact hT.found hc _

/-- **`get`'s result** on a map at `h` that is `c`: the tag in RAX, the value in RDX. -/
theorem getPost {m1 m2 : MachineData} {h : BitVec 64} {c : St} {key : BitVec 64} (hk : MapOk m1.dmem h)
    (hs : MapIs m1.dmem h c) (hsl : WordMapSlot.slotsOf m1 = mP m1.dmem h) (hln : WordMapSlot.lenOf m1 = c.2.1)
    (hky : WordMapSlot.keyOf m1 = key) (hq : WordMapGet.Post m1 m2) :
    reg m2 .rax = (if (getS c key).isSome then 1 else 0) ∧
      ∀ v, getS c key = some v → reg m2 .rdx = v ∧ v.toNat < 2 ^ 32 := by
  obtain ⟨hz, hnz, -, -⟩ := hq
  by_cases hn : c.2.1 = 0
  · have e : getS c key = none := by simp only [getS, hn, ↓reduceIte]
    rw [e]
    exact ⟨hz (by rw [hln]; exact hn), fun v hv => by cases hv⟩
  · have e : getS c key = Dlog.getM c key := by simp only [getS, hn, ↓reduceIte]
    have hT := tblIs_of hk hs hn
    have hlt := GetOrInsert.slotT_lt (t := c.1) (key := key) hT.pow hT.pos hT.lt
    obtain ⟨ha, hd⟩ := hnz (by rw [hln]; exact hn)
    have hi : WordMapGet.idxOf m1 = GetOrInsert.slotT c.1 c.2.1 key := by
      unfold WordMapGet.idxOf
      rw [hsl, hky, hln]
      exact hT.probe key
    unfold WordMapGet.slotA at ha hd
    rw [hsl, hi] at ha hd
    rw [e]
    refine ⟨by simp only [reg]; rw [ha, hT.tag hlt, Dlog.getM_isSome], fun v hv => ?_⟩
    obtain ⟨k', hs'⟩ := Dlog.getM_some hv
    obtain ⟨e1, e2⟩ := hT.val hlt hs'
    exact ⟨by simp only [reg]; rw [hd, e1], e2⟩

omit [AllocModel] in
/-- A narrowed apartness. -/
theorem apart_in {a W b : BitVec 64} {n nW k : Nat} (h : Apart a n W nW) (h1 : W.toNat ≤ b.toNat)
    (h2 : b.toNat + k ≤ W.toNat + nW) : Apart a n b k := by
  unfold Apart at h ⊢
  omega

section
variable [XHostV]

/-- The index's or the coarse map's table apart from the window. -/
theorem Pre.tblW {m : MachineData} (hpre : Pre m) {o : Nat} (ho : o = 24 ∨ o = 56)
    (hn : mN m.dmem (selfOf m + BitVec.ofNat 64 o) ≠ 0) :
    Apart (mP m.dmem (selfOf m + BitVec.ofNat 64 o)) (24 * mN m.dmem (selfOf m + BitVec.ofNat 64 o)) (WL m)
      (stack + 432) := by
  rcases ho with rfl | rfl
  · exact hpre.aw.hi hn
  · exact hpre.aw.hc hn

/-- The cnt bound of a map of the `GPow`. -/
theorem Pre.half {m : MachineData} (hpre : Pre m) {o : Nat} (ho : o = 24 ∨ o = 56) :
    (stOf m.dmem (selfOf m + BitVec.ofNat 64 o)).2.1 ≠ 0 →
      2 ≤ (stOf m.dmem (selfOf m + BitVec.ofNat 64 o)).2.1 ∧
      GetOrInsert.cntT (stOf m.dmem (selfOf m + BitVec.ofNat 64 o)).1
        (stOf m.dmem (selfOf m + BitVec.ofNat 64 o)).2.1 < (stOf m.dmem (selfOf m + BitVec.ofNat 64 o)).2.1 := by
  intro hn
  rcases ho with rfl | rfl
  · obtain ⟨h1, h2⟩ := hpre.iH hn
    have := hpre.gp.idx.cnt
    exact ⟨h1, Nat.lt_of_le_of_lt this h2⟩
  · obtain ⟨h1, h2⟩ := hpre.cH hn
    have := hpre.gp.crs.cnt
    exact ⟨h1, Nat.lt_of_le_of_lt this h2⟩

/-- **`get` on a map of the `GPow`** from a frame at `FL` (the call's RSP), memory changed only in the window. -/
theorem getStep {m m1 : MachineData} (hpre : Pre m) {o : Nat} (ho : o = 24 ∨ o = 56)
    (hsp : rspOf m1 = FL m) (hfW : SameOutside m.dmem m1.dmem (InRange (WL m) (stack + 424)))
    (hk : Kept m.dmem m1.dmem)
    (hsl : WordMapSlot.slotsOf m1 = mP m.dmem (selfOf m + BitVec.ofNat 64 o))
    (hln : WordMapSlot.lenOf m1 = mN m.dmem (selfOf m + BitVec.ofNat 64 o)) :
    WordMapGet.Pre m1 ∧ ∀ m2, WordMapGet.Post m1 m2 →
      reg m2 .rax = (if (getS (stOf m.dmem (selfOf m + BitVec.ofNat 64 o)) (WordMapSlot.keyOf m1)).isSome then 1
        else 0) ∧ ∀ v, getS (stOf m.dmem (selfOf m + BitVec.ofNat 64 o)) (WordMapSlot.keyOf m1) = some v →
          reg m2 .rdx = v ∧ v.toNat < 2 ^ 32 := by
  have g := hpre.geo
  have gf := g.f
  have gw := g.w
  have glo := g.lo
  have gtop := g.top
  obtain ⟨gp1, -, -, -, -, hiIs, hiP, hcIs, hcP⟩ := (Mid.frame hpre hfW hk).gpow hpre
  have hMI : MapOk m1.dmem (selfOf m + BitVec.ofNat 64 o) ∧
      MapIs m1.dmem (selfOf m + BitVec.ofNat 64 o) (stOf m.dmem (selfOf m + BitVec.ofNat 64 o)) ∧
      mP m1.dmem (selfOf m + BitVec.ofNat 64 o) = mP m.dmem (selfOf m + BitVec.ofNat 64 o) := by
    rcases ho with rfl | rfl
    · exact ⟨gp1.idx, hiIs, hiP⟩
    · exact ⟨gp1.crs, hcIs, hcP⟩
  obtain ⟨hMk, hMs, hMP⟩ := hMI
  have hsl' : WordMapSlot.slotsOf m1 = mP m1.dmem (selfOf m + BitVec.ofNat 64 o) := hsl.trans hMP.symm
  have hFk : (WordMapGet.F m1).toNat = (rspOf m).toNat - 144 := by
    unfold WordMapGet.F
    rw [hsp, toNat_below (by omega), gf]
    omega
  obtain ⟨kM, kN⟩ := hpre.win hk (b := WordMapGet.F m1) (n := 40) (by omega) (by omega)
  refine ⟨getPre hMk hMs hsl' hln (hpre.half ho) (by rw [hsp, gf]; omega) kM kN fun hn => ?_,
    fun m2 hq => getPost hMk hMs hsl' hln rfl hq⟩
  rw [hMP]
  exact apart_in (hpre.tblW ho hn) (by omega) (by omega)

end

end

end

end X86.Pilot.LogBelow
