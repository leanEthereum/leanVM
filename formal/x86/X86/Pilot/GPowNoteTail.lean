module

public import X86.Pilot.GPowNoteStep

/-!
# `GPow::note`: the tail jump to `get_or_insert`

`tail`: at `get_or_insert`'s label with RSP at the entry's, RDI the index map, RSI `pow[K]`, EDX `K`, the
callee-saved registers the caller's and the return address kept, the return with `TailOut`: `goiStep`'s facts on the
memory `d` at the jump.
-/

namespace X86.Pilot.GPowN

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.ExtKit X86.Pilot.RustAllocKit X86.Pilot.GPowX

@[expose] public section

section
variable [AllocModel]

/-- The frame: the three pushes, the return address. -/
def B (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 32

/-- The places as numbers. -/
structure Geo (m : MachineData) : Prop where
  b : (B m).toNat = (rspOf m).toNat - 32
  w : (WN m).toNat = (rspOf m).toNat - (stack + 312)
  lo : stack + 312 ≤ (rspOf m).toNat
  top : (rspOf m).toNat + 8 ≤ 2 ^ 64
  al : (rspOf m).toNat % 16 = 8

theorem Pre.geo {m : MachineData} (hpre : Pre m) : Geo m := by
  have h0 := hpre.sp
  have h1 := hpre.wNw
  unfold NoWrap at h1
  have e1 : (WN m).toNat = (rspOf m).toNat - (stack + 312) := toNat_below h0
  exact ⟨toNat_below (by omega), e1, h0, by omega, hpre.al⟩

omit [AllocModel] in
/-- A part of a window apart from a range. -/
theorem awaySub {d : DataMem} {s W x : BitVec 64} {nW n : Nat} (aw : Away d s W nW) (h1 : W.toNat ≤ x.toNat)
    (h2 : x.toNat + n ≤ W.toNat + nW) : Away d s x n := by
  have sub : ∀ {b : BitVec 64} {k : Nat}, Apart b k W nW → Apart b k x n := fun h => by
    unfold Apart at h ⊢
    omega
  exact ⟨sub aw.hs, sub aw.hp, fun hn => sub (aw.hi hn), fun hn => sub (aw.hc hn)⟩

/-- A part of the window: data memory, not wrapping. -/
theorem win_part {m : MachineData} (hpre : Pre m) {d : DataMem} (wM : Mapped d (WN m) (stack + 320)) {x : BitVec 64}
    {n : Nat} (h1 : (WN m).toNat ≤ x.toNat) (h2 : x.toNat + n ≤ (WN m).toNat + (stack + 320)) :
    Mapped d x n ∧ NoWrap x n := by
  have wn := hpre.wNw
  unfold NoWrap at wn
  have e : x = WN m + BitVec.ofNat 64 (x.toNat - (WN m).toNat) := by
    apply BitVec.eq_of_toNat_eq
    rw [toNat_add_ofNat _ _ (by omega_only [h1, h2, wn])]
    omega_only [h1]
  refine ⟨fun i hi => ?_, by unfold NoWrap; omega_only [h2, wn]⟩
  have hM := wM (x.toNat - (WN m).toNat + i) (by omega_only [h1, h2, hi])
  rwa [BitVec.ofNat_add, ← BitVec.add_assoc, ← e] at hM

/-- What the tail leaves, from the memory `d` at the jump: `goiStep`'s facts, the callee-saved registers and DF. -/
def TailOut (m : MachineData) (d : DataMem) (K : Nat) (m' : MachineData) : Prop :=
  GPowOk m'.dmem (selfOf m) ∧
    MapIs m'.dmem (selfOf m + BitVec.ofNat 64 24) (stepM (stOf d (selfOf m + BitVec.ofNat 64 24))
      (pw d (selfOf m) K) (BitVec.ofNat 64 K)) ∧
    GlN d (selfOf m) (WN m) (stack + 312) m'.dmem ∧
    NewInN d (selfOf m) (mP m'.dmem (selfOf m + BitVec.ofNat 64 24))
      (24 * mN m'.dmem (selfOf m + BitVec.ofNat 64 24)) ∧
    ptrW m'.dmem (selfOf m) = ptrW d (selfOf m) ∧ capW m'.dmem (selfOf m) = capW d (selfOf m) ∧
    lenW m'.dmem (selfOf m) = lenW d (selfOf m) ∧
    (∀ j < capW d (selfOf m), pw m'.dmem (selfOf m) j = pw d (selfOf m) j) ∧
    MapIs m'.dmem (selfOf m + BitVec.ofNat 64 56) (stOf d (selfOf m + BitVec.ofNat 64 56)) ∧
    mP m'.dmem (selfOf m + BitVec.ofNat 64 56) = mP d (selfOf m + BitVec.ofNat 64 56) ∧
    (∀ r, calleeSaved r = true → reg m' r = reg m r) ∧ m'.df = m.df

variable [Host]

/-- **The tail jump**: `get_or_insert(pow[K], K)` on the index map, returning to the entry's caller. -/
theorem tail (hgoi : Spec (Labels.label goiL) GetOrInsert.Pre GetOrInsert.PostNz) {m : MachineData} (hpre : Pre m)
    {d : DataMem} {K : Nat} (gp : GPowOk d (selfOf m)) (aw : Away d (selfOf m) (WN m) (stack + 320))
    (wM : Mapped d (WN m) (stack + 320)) (hl : mL d (selfOf m + BitVec.ofNat 64 24) < 2 ^ 37)
    {st : MachineState} (hpc : st.pc = Labels.label goiL) (hd : st.data.dmem = d) (hsp : rspOf st.data = rspOf m)
    (hdi : reg st.data .rdi = selfOf m + BitVec.ofNat 64 24) (hsi : reg st.data .rsi = pw d (selfOf m) K)
    (hdx : UnOp.apply .trunc .W32 (reg st.data .rdx) = BitVec.ofNat 64 K)
    (hcs : ∀ r, calleeSaved r = true → reg st.data r = reg m r) (hdf : st.data.df = false)
    (hret : word d (rspOf m) = word m.dmem (rspOf m)) :
    Eventually (step1 Host.exe) (fun st' => st'.pc = retOf m ∧ rspOf st'.data = rspOf m + 8#64 ∧
      TailOut m d K st'.data) st := by
  obtain ⟨d0, pc0⟩ := st
  dsimp only at hpc hd hsp hdi hsi hdx hcs hdf
  subst hpc hd
  have g := hpre.geo
  have gw := g.w
  have glo := g.lo
  have gtop := g.top
  have sn := gp.sNw
  have hs : GetOrInsert.selfOf d0 = selfOf m + BitVec.ofNat 64 24 := hdi
  have hWR : (WR 160 d0).toNat = (rspOf m).toNat - (stack + 192) := by
    unfold WR
    rw [hsp]
    exact toNat_below (by omega)
  have s1 : (WN m).toNat ≤ (WR 160 d0).toNat := by omega_only [hWR, gw, glo]
  have s2 : (WR 160 d0).toNat + (stack + 200) ≤ (WN m).toNat + (stack + 320) := by omega_only [hWR, gw, glo]
  obtain ⟨rM, rN⟩ := win_part hpre wM s1 s2
  have aw' := awaySub aw s1 s2
  have wG := hpre.wG
  unfold Apart at wG
  have stk : RStk 160 d0 := ⟨by unfold WR at hWR; rw [hsp]; omega_only [glo], rM, rN,
    by unfold Apart; omega_only [wG, hWR, gw, glo], hdf⟩
  have hP : GetOrInsert.Pre d0 := MapOk.pre (by rw [hs]; exact gp.idx)
    (by rw [hs]; exact apart_part aw'.hs sn (o := 24) (k := 32) (by decide) (by decide))
    (fun hn => by rw [hs] at hn ⊢; exact aw'.hi hn) stk (by rw [hsp]; exact hpre.al)
  refine X86.Eventually.mono (hgoi d0 hP) fun st' ⟨h1, h2, hq⟩ => ?_
  have hsv := hq.1.2.2.2.2.2.2.2.2.2.2
  obtain ⟨gp', hIs, hgl, hnew, e8, ec, e16, hpw, hcIs, hcP⟩ :=
    goiStep gp hs hP hq (awaySub aw s1 (by omega_only [hWR, gw, glo])) hl
  rw [show GetOrInsert.keyOf d0 = _ from hsi, show GetOrInsert.valOf d0 = _ from hdx] at hIs
  refine ⟨h1.trans ?_, h2.trans (by rw [hsp]), gp', hIs, hgl.widen fun q hq => ?_, hnew, e8, ec, e16, hpw, hcIs,
    hcP, fun r hr => (hsv.1 r hr).trans (hcs r hr), hsv.2.2.trans (hdf.trans hpre.df.symm)⟩
  · show Int64.ofBitVec (word d0.dmem (rspOf d0)) = Int64.ofBitVec (word m.dmem (rspOf m))
    rw [hsp, hret]
  · rw [inRange_iff (rN.mono (by omega))] at hq
    rw [inRange_iff (hpre.wNw.mono (by omega))]
    omega_only [hq, hWR, gw, glo]

end

end

end X86.Pilot.GPowN
