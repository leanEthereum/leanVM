module

public import X86.Pilot.ExecClosureCall

/-!
# `execute_scalars`' error closures: back from `ExecError::new`, then `free`

`ExecError::new` returns with `out` written (`ExecErrorNew.Post`); the closure restores RBX and RSP and jumps to `free`
with the box. `fin` composes the two contracts into the closure's `Post`, from the facts at the call (`At1`, `Frame1`)
and at `free`'s entry (`AtF`).
-/

namespace X86.Pilot.ExecClosure

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.RustAllocKit
open X86.Pilot.ExecErrorNew (outOf progOf ctxOf pcOf nameP nameL lineOf Name SrcOk Zc anonB)

@[expose] public section

theorem notIn {a x : BitVec 64} {n : Nat} (hnw : NoWrap a n) (h : x.toNat < a.toNat ∨ a.toNat + n ≤ x.toNat) :
    ¬InRange a n x := by
  rw [inRange_iff hnw]; omega

theorem notIn0 {a x : BitVec 64} : ¬InRange a (0#64).toNat x := by unfold InRange; simp

theorem inPt {b x : BitVec 64} {n : Nat} (hb : NoWrap b n) (h : InRange b n x) :
    b.toNat ≤ x.toNat ∧ x.toNat < b.toNat + n := (inRange_iff hb).mp h

variable [Host] [AllocModel]

/-- At the call, besides `At1`: the pushed RBX, the other callee-saved registers, the fault's copy. -/
structure Frame1 (box : BitVec 64) (m m1 : MachineData) : Prop where
  bx : word m1.dmem (rspOf m - BitVec.ofNat 64 8) = reg m .rbx
  cs : ∀ r, calleeSaved r = true → r ≠ .rbx → reg m1 r = reg m r
  fault : ∀ j < 7, word m1.dmem (rspOf m - BitVec.ofNat 64 64 + BitVec.ofNat 64 (8 * j)) =
    word m.dmem (box + BitVec.ofNat 64 (8 * j))

/-- At `free`'s entry: the box in RDI, RSP the entry's, RBX popped, memory and DF as `ExecError::new` left them. -/
structure AtF (box : BitVec 64) (m m2 d : MachineData) : Prop where
  di : reg d .rdi = box
  sp : rspOf d = rspOf m
  mem : d.dmem = m2.dmem
  df : d.df = m2.df
  cs : ∀ r, calleeSaved r = true → r ≠ .rbx → reg d r = reg m2 r
  bx : reg d .rbx = word m2.dmem (rspOf m - BitVec.ofNat 64 8)

/-- `ExecError::new`'s frame. -/
def X2 (m1 m2 : MachineData) (L : BitVec 64) (a : BitVec 64) : Prop :=
  InRange (outOf m1) 88 a ∨ InRange (word m2.dmem (outOf m1 + BitVec.ofNat 64 8)) L.toNat a ∨ InRange base size a ∨
    InRange (WR 64 m1) (stack + 96) a ∨ InRange (Zc m1) 40 a

section
variable {pc box : BitVec 64} {m m1 : MachineData} (hpre : Pre pc box m) (h1 : At1 pc m m1)
include hpre h1

theorem mapped1 {x : BitVec 64} (hx1 : (WR 144 m).toNat ≤ x.toNat) (hx2 : x.toNat < (rspOf m).toNat + 8) :
    (m1.dmem.get? x).isSome := by
  obtain ⟨hW, hs, hs8, hZ⟩ := nums hpre
  have hk := hpre.stk
  have h := mapped_sub (hk.wMap.of_kept h1.kept) hk.wNw (b := x) (n' := 1) hx1 (by omega) 0 (by decide)
  rwa [BitVec.add_zero] at h

theorem live1 : ∀ q, live m1.dmem q = live m.dmem q := by
  obtain ⟨hW, hs, hs8, hZ⟩ := nums hpre
  have wG := hpre.stk.wG
  have bN := base_nw
  unfold Apart at wG
  unfold NoWrap at bN
  have h80 : (rspOf m - BitVec.ofNat 64 80).toNat = (rspOf m).toNat - 80 := toNat_below (by omega)
  refine live_eq h1.fr fun i hi => notIn (by unfold NoWrap; omega) ?_
  rw [h80, toNat_add_ofNat _ _ (by omega)]
  omega

/-- The name's source is a source. -/
theorem nameSrc {src L : BitVec 64} (hN : Name m1 src L) : Src m src L.toNat := by
  have hA := agree1 hpre h1
  rcases (hA.name.mp hN) with ⟨J, hJ, -, -, hs, hL⟩ | ⟨-, hs, hL⟩
  · rw [hs, hL]; exact hpre.names J hJ
  · rw [hs, hL]; exact hpre.anon

variable {m2 : MachineData} {L : BitVec 64} (hfr : SameOutside m1.dmem m2.dmem (X2 m1 m2 L))
  (hF : L ≠ 0 → Fresh m1.dmem m2.dmem (word m2.dmem (outOf m1 + BitVec.ofNat 64 8)) L.toNat)
include hfr hF

omit hfr in
/-- The block apart from the window and the box. -/
theorem blockApart (hL : L ≠ 0) :
    Apart (word m2.dmem (outOf m1 + BitVec.ofNat 64 8)) L.toNat (WR 144 m) (stack + 184) ∧
      Apart (word m2.dmem (outOf m1 + BitVec.ofNat 64 8)) L.toNat box 56 := by
  have hk := hpre.stk
  have hLn : 0 < L.toNat := by
    rcases Nat.eq_zero_or_pos L.toNat with h | h
    · exact absurd (BitVec.eq_of_toNat_eq h) hL
    · exact h
  exact ⟨AllocZeroed.fresh_apart (hF hL) hLn (hk.wMap.of_kept h1.kept) (by omega) hk.wNw,
    AllocZeroed.fresh_apart (hF hL) hLn (hpre.bx.map.of_kept h1.kept) (by decide) hpre.bx.nw⟩

/-- The frame and the return address, kept by `ExecError::new`. -/
theorem keep12 {x : BitVec 64} (hx1 : (rspOf m).toNat - 80 ≤ x.toNat) (hx2 : x.toNat < (rspOf m).toNat + 8) :
    m2.dmem.get? x = m1.dmem.get? x := by
  obtain ⟨hW, hs, hs8, hZ⟩ := nums hpre
  have hk := hpre.stk
  have wG := hk.wG
  have oW := hpre.out.w
  have bN := base_nw
  unfold Apart at wG oW
  unfold NoWrap at bN
  refine hfr x ?_
  rintro (h | h | h | h | h)
  · rw [show outOf m1 = outOf m from h1.di] at h; exact notIn hpre.out.nw (by omega) h
  · by_cases hL : L = 0
    · subst hL; exact notIn0 h
    · exact RustAlloc.not_fresh (hF hL) (mapped1 hpre h1 (by omega) hx2) h
  · exact notIn base_nw (by omega) h
  · rw [wr64 h1] at h; exact notIn (hk.wNw.mono (by omega)) (by omega) h
  · rw [zc1 h1] at h; exact notIn (hpre.zNw.mono (by omega)) (by omega) h

omit hfr in
/-- The box's entry, kept by `ExecError::new`. -/
theorem liveBox (hS : L = 0 → Same m1.dmem m2.dmem)
    (hA : L ≠ 0 → Adds m1.dmem m2.dmem (word m2.dmem (outOf m1 + BitVec.ofNat 64 8)) L.toNat) :
    live m2.dmem box = some 56 := by
  rw [← hpre.own, ← live1 hpre h1 box]
  by_cases hL : L = 0
  · exact hS hL box
  · refine (hA hL).2 box fun he => ?_
    have := (blockApart hpre h1 hF hL).2
    have hLn : 0 < L.toNat := by
      rcases Nat.eq_zero_or_pos L.toNat with h | h
      · exact absurd (BitVec.eq_of_toNat_eq h) hL
      · exact h
    rw [he] at this
    unfold Apart at this
    omega

omit hfr hF in
/-- **`free`'s precondition** at its entry. -/
theorem freePre {d : MachineData} (hd : AtF box m m2 d) (hsv : Saved m1 m2) (hlb : live m2.dmem box = some 56) :
    FreePre d := by
  obtain ⟨hW, hs, hs8, hZ⟩ := nums hpre
  have hk := hpre.stk
  have wN := hk.wNw
  have bW := hpre.bx.w
  unfold Apart at bW
  have hwin : (win d).toNat = (rspOf m).toNat - stack := by unfold win; rw [hd.sp, toNat_below (by omega)]
  have hk2 : Kept m.dmem d.dmem := hd.mem ▸ h1.kept.trans hsv.2.1
  refine ⟨⟨by rw [hd.sp]; omega, ?_, ?_, ?_, ?_⟩, .inr ⟨56, ?_⟩⟩
  · exact mapped_sub (hk.wMap.of_kept hk2) hk.wNw (by omega) (by omega)
  · unfold NoWrap; omega
  · have wG := hk.wG; unfold Apart at wG ⊢; omega
  · rw [hd.df, hsv.2.2, h1.df]; exact hk.df
  · rw [hd.di]
    exact ⟨by rw [hd.mem]; exact hlb, hpre.bx.map.of_kept hk2, hpre.bx.nw, hpre.bx.g, by unfold Apart; omega⟩

/-- What `free` keeps: every byte outside the box, the registry and its window. -/
def Keeps3 (box : BitVec 64) (s : Nat) (m2 m' : MachineData) : Prop :=
  ∀ x : BitVec 64, x.toNat < box.toNat ∨ box.toNat + 56 ≤ x.toNat → x.toNat < base.toNat ∨
    base.toNat + size ≤ x.toNat → x.toNat < s - stack ∨ s ≤ x.toNat → m'.dmem.get? x = m2.dmem.get? x

omit [Host] hpre h1 hfr hF in
theorem keeps3 {d m' : MachineData} (hd : AtF box m m2 d) (hs : stack ≤ (rspOf m).toNat)
    (hAF : AFrame d m' (InRange box 56)) (bN : NoWrap box 56) : Keeps3 box (rspOf m).toNat m2 m' := by
  intro x x1 x2 x3
  have hwin : (win d).toNat = (rspOf m).toNat - stack := by unfold win; rw [hd.sp, toNat_below hs]
  rw [← hd.mem]
  refine hAF x ?_
  rintro (h | h | h)
  · exact notIn bN x1 h
  · exact notIn base_nw x2 h
  · exact notIn (by unfold NoWrap; have := (rspOf m).isLt; omega) (by omega) h

omit hfr in
/-- The name's block, when nonempty: fresh, its bytes the name's, live. -/
theorem blockPart (hL : L ≠ 0) {src : BitVec 64} (hN : Name m1 src L)
    (hL1 : Fresh m1.dmem m2.dmem (word m2.dmem (outOf m1 + BitVec.ofNat 64 8)) L.toNat ∧
      bytesOf m2.dmem (word m2.dmem (outOf m1 + BitVec.ofNat 64 8)) L.toNat = bytesOf m1.dmem src L.toNat ∧
      Adds m1.dmem m2.dmem (word m2.dmem (outOf m1 + BitVec.ofNat 64 8)) L.toNat)
    {m' : MachineData} (k3 : Keeps3 box (rspOf m).toNat m2 m')
    (hlq : ∀ q, q ≠ box → live m'.dmem q = live m2.dmem q) :
    Fresh m.dmem m'.dmem (word m2.dmem (outOf m1 + BitVec.ofNat 64 8)) L.toNat ∧
      bytesOf m'.dmem (word m2.dmem (outOf m1 + BitVec.ofNat 64 8)) L.toNat = bytesOf m.dmem src L.toNat ∧
      live m'.dmem (word m2.dmem (outOf m1 + BitVec.ofNat 64 8)) = some L.toNat ∧
      ∀ q, q ≠ box → q ≠ word m2.dmem (outOf m1 + BitVec.ofNat 64 8) → live m'.dmem q = live m.dmem q := by
  obtain ⟨hW, hs, hs8, hZ⟩ := nums hpre
  obtain ⟨hFr, hby, hadd⟩ := hL1
  obtain ⟨aW, aB⟩ := blockApart hpre h1 hF hL
  have h80 : (rspOf m - BitVec.ofNat 64 80).toNat = (rspOf m).toNat - 80 := toNat_below (by omega)
  have pN := hFr.1
  have pG := hFr.2.2.2
  unfold Apart at aW aB pG
  unfold NoWrap at pN
  have kP : ∀ i < L.toNat, m'.dmem.get? (word m2.dmem (outOf m1 + BitVec.ofNat 64 8) + BitVec.ofNat 64 i) =
      m2.dmem.get? (word m2.dmem (outOf m1 + BitVec.ofNat 64 8) + BitVec.ofNat 64 i) := fun i hi => by
    have e := toNat_add_ofNat (word m2.dmem (outOf m1 + BitVec.ofNat 64 8)) i (by omega)
    exact k3 _ (by rw [e]; omega) (by rw [e]; omega) (by rw [e]; omega)
  have hLn : 0 < L.toNat := by
    rcases Nat.eq_zero_or_pos L.toNat with h | h
    · exact absurd (BitVec.eq_of_toNat_eq h) hL
    · exact h
  have hPb : word m2.dmem (outOf m1 + BitVec.ofNat 64 8) ≠ box := fun he => by rw [he] at aB; omega
  refine ⟨⟨hFr.1, fun i hi => ?_, fun i hi => (kP i hi).symm ▸ hFr.2.2.1 i hi, hFr.2.2.2⟩, ?_,
    by rw [hlq _ hPb]; exact hadd.1, fun q hq hq' => by rw [hlq q hq, hadd.2 q hq', live1 hpre h1]⟩
  · have e := toNat_add_ofNat (word m2.dmem (outOf m1 + BitVec.ofNat 64 8)) i (by omega)
    refine (h1.fr _ (notIn (by unfold NoWrap; omega) ?_)).symm.trans (hFr.2.1 i hi)
    rw [h80, e]
    omega
  · unfold bytesOf
    rw [List.map_congr_left fun i hi => by rw [kP i (List.mem_range.mp hi)]]
    refine (show _ = bytesOf m1.dmem src L.toNat from hby).trans (h1.fr.bytesOf fun i hi => ?_)
    have hS := nameSrc hpre h1 hN
    exact Src.out hpre hS (by have := hS.nw; unfold NoWrap at this; range_omega)

omit hF in
/-- The frame of the whole closure. -/
theorem framePart {m' : MachineData} (k3 : Keeps3 box (rspOf m).toNat m2 m') :
    SameOutside m.dmem m'.dmem (fun a => InRange (outOf m) 88 a ∨
      InRange (word m2.dmem (outOf m1 + BitVec.ofNat 64 8)) L.toNat a ∨ InRange box 56 a ∨ InRange base size a ∨
      InRange (WR 144 m) (stack + 176) a ∨ InRange (Zw m) 40 a) := by
  obtain ⟨hW, hs, hs8, hZ⟩ := nums hpre
  have h80 : (rspOf m - BitVec.ofNat 64 80).toNat = (rspOf m).toNat - 80 := toNat_below (by omega)
  have oN := hpre.out.nw
  have bN := hpre.bx.nw
  have baN := base_nw
  have zN := hpre.zNw
  unfold NoWrap at oN bN baN zN
  have wwN : NoWrap (WR 144 m) (stack + 176) := by unfold NoWrap; omega
  intro x hx
  simp only [not_or] at hx
  obtain ⟨xo, xp, xb, xg, xw, xz⟩ := hx
  rw [inRange_iff wwN] at xw
  rw [inRange_iff oN] at xo
  rw [inRange_iff bN] at xb
  rw [inRange_iff baN] at xg
  rw [inRange_iff (by omega)] at xz
  rw [k3 x (by omega) (by omega) (by omega)]
  refine (hfr x ?_).trans (h1.fr x (notIn (by unfold NoWrap; omega) (by rw [h80]; omega)))
  unfold X2
  rw [show outOf m1 = outOf m from h1.di, wr64 h1, zc1 h1]
  rintro (h | h | h | h | h)
  · have := inPt hpre.out.nw h; omega
  · rw [show outOf m1 = outOf m from h1.di] at xp; exact xp h
  · have := inPt baN h; omega
  · have := inPt (by unfold NoWrap; omega) h; omega
  · have := inPt (hpre.zNw.mono (by decide)) h; omega

omit h1 hfr hF in
/-- `out`'s bytes, kept by `free`. -/
theorem outKeep {m' : MachineData} (k3 : Keeps3 box (rspOf m).toNat m2 m') {o w : Nat} (hw : o + w ≤ 88) :
    ∀ i < w, m'.dmem.get? (outOf m + BitVec.ofNat 64 o + BitVec.ofNat 64 i) =
      m2.dmem.get? (outOf m + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := fun i hi => by
  obtain ⟨hW, hs, hs8, hZ⟩ := nums hpre
  have oN := hpre.out.nw
  have oW := hpre.out.w
  have oG := hpre.out.g
  have bo := hpre.bo
  unfold Apart at oW oG bo
  unfold NoWrap at oN
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have e := toNat_add_ofNat (outOf m) (o + i) (by omega)
  exact k3 _ (by rw [e]; omega) (by rw [e]; omega) (by rw [e]; omega)

/-- **The postcondition**, from `ExecError::new`'s and `free`'s. -/
theorem post {src : BitVec 64} (hN : Name m1 src L) (hw0 : word m2.dmem (outOf m1) = L)
    (hw16 : word m2.dmem (outOf m1 + BitVec.ofNat 64 16) = L)
    (hL0 : L = 0 → word m2.dmem (outOf m1 + BitVec.ofNat 64 8) = 1 ∧ Same m1.dmem m2.dmem)
    (hL1 : L ≠ 0 → Fresh m1.dmem m2.dmem (word m2.dmem (outOf m1 + BitVec.ofNat 64 8)) L.toNat ∧
      bytesOf m2.dmem (word m2.dmem (outOf m1 + BitVec.ofNat 64 8)) L.toNat = bytesOf m1.dmem src L.toNat ∧
      Adds m1.dmem m2.dmem (word m2.dmem (outOf m1 + BitVec.ofNat 64 8)) L.toNat)
    (hfault : ∀ j < 7, word m2.dmem (outOf m1 + BitVec.ofNat 64 (24 + 8 * j)) =
      word m1.dmem (ctxOf m1 + BitVec.ofNat 64 (8 * j)))
    (hpcw : wordN m2.dmem (outOf m1 + BitVec.ofNat 64 80) 4 = BitVec.ofNat 64 (pcOf m1))
    (hline : wordN m2.dmem (outOf m1 + BitVec.ofNat 64 84) 4 = lineOf m1)
    (hsv : Saved m1 m2) (hF1 : Frame1 box m m1) {d m' : MachineData} (hd : AtF box m m2 d)
    (hfp : FreePost d m') : Post pc box m m' := by
  obtain ⟨hW, hs, hs8, hZ⟩ := nums hpre
  have hA := agree1 hpre h1
  have ho : outOf m1 = outOf m := h1.di
  have hlb := liveBox hpre h1 hF (fun h => (hL0 h).2) (fun h => (hL1 h).2.2)
  have hfp2 := hfp.2
  rw [hd.di] at hfp2
  obtain ⟨hnone, hlive, hlq, hAF, hSO⟩ := hfp2 56 (by rw [hd.mem]; exact hlb) hpre.nz
  have k3 := keeps3 hd (by omega) hAF hpre.bx.nw
  have hlq' : ∀ q, q ≠ box → live m'.dmem q = live m2.dmem q := fun q hq => by rw [hlq q hq, hd.mem]
  have wO : ∀ o, o + 8 ≤ 88 →
      word m'.dmem (outOf m + BitVec.ofNat 64 o) = word m2.dmem (outOf m + BitVec.ofNat 64 o) :=
    fun o ho => word_congr (outKeep hpre k3 ho)
  have w00 := wO 0 (by decide)
  rw [BitVec.add_zero] at w00
  have w8 : word m'.dmem (outOf m + BitVec.ofNat 64 8) = word m2.dmem (outOf m1 + BitVec.ofNat 64 8) := by
    rw [wO 8 (by decide), ho]
  have hm8 : word m2.dmem (rspOf m - BitVec.ofNat 64 8) = word m1.dmem (rspOf m - BitVec.ofNat 64 8) :=
    word_congr fun i hi => by
      have e : (rspOf m - BitVec.ofNat 64 8 + BitVec.ofNat 64 i).toNat = (rspOf m).toNat - 8 + i := by
        rw [toNat_add_ofNat _ _ (by rw [toNat_below (by omega)]; omega), toNat_below (by omega)]
      exact keep12 hpre h1 hfr hF (by rw [e]; omega) (by rw [e]; omega)
  refine ⟨⟨src, L, hA.name.mp hN, by rw [w00, ← ho]; exact hw0, by rw [wO 16 (by decide), ← ho]; exact hw16,
    fun h => ⟨w8.trans (hL0 h).1, fun q hq => by rw [hlq' q hq, (hL0 h).2 q, live1 hpre h1]⟩,
    fun h => by rw [w8]; exact blockPart hpre h1 hF h hN (hL1 h) k3 hlq',
    by rw [w8]; exact framePart hpre h1 hfr k3⟩,
    fun j hj => ?_, (wordN_congr (outKeep hpre k3 (by decide))).trans (by rw [← ho, hpcw, hA.pc]),
    (wordN_congr (outKeep hpre k3 (by decide))).trans (by rw [← ho, hline, hA.line]), hlive,
    hnone, ⟨fun r hr => ?_, fun q hq hq' => ?_, ?_⟩⟩
  · rw [wO (24 + 8 * j) (by omega), ← ho, hfault j hj]
    unfold ctxOf
    rw [h1.cx]
    exact hF1.fault j hj
  · rw [hSO.1 r hr]
    by_cases hb : r = .rbx
    · subst hb; rw [hd.bx, hm8, hF1.bx]
    · exact (hd.cs r hr hb).trans ((hsv.1 r hr).trans (hF1.cs r hr hb))
  · exact hSO.2.1 q hq (by rw [hd.mem]; exact hsv.2.1 _ (h1.kept _ hq'))
  · rw [hSO.2.2, hd.df, hsv.2.2, h1.df]

end

/-- **From `free`'s entry** to the closure's return, with its postcondition. -/
theorem fin (hfree : Spec (Labels.label "free") FreePre FreePost) {pc box : BitVec 64} {m m1 m2 d : MachineData}
    (hpre : Pre pc box m) (h1 : At1 pc m m1) (hF1 : Frame1 box m m1) (hq : ExecErrorNew.Post m1 m2)
    (hd : AtF box m m2 d) :
    Eventually (step1 Host.exe) (fun st => st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post pc box m st.data)
      ⟨d, Labels.label "free"⟩ := by
  obtain ⟨⟨src, L, hN, hw0, hw16, hL0, hL1, hfr⟩, hfault, hpcw, hline, hsv⟩ := hq
  have hF : L ≠ 0 → Fresh m1.dmem m2.dmem (word m2.dmem (outOf m1 + BitVec.ofNat 64 8)) L.toNat :=
    fun h => (hL1 h).1
  have hlb := liveBox hpre h1 hF (fun h => (hL0 h).2) (fun h => (hL1 h).2.2)
  obtain ⟨hW, hs, hs8, hZ⟩ := nums hpre
  have h80 : (rspOf m - BitVec.ofNat 64 80).toNat = (rspOf m).toNat - 80 := toNat_below (by omega)
  have hr : word m2.dmem (rspOf m) = word m.dmem (rspOf m) := word_congr fun i hi => by
    have e := toNat_add_ofNat (rspOf m) i (by omega)
    rw [keep12 hpre h1 hfr hF (by rw [e]; omega) (by rw [e]; omega)]
    exact h1.fr _ (notIn (by unfold NoWrap; omega) (by rw [e, h80]; omega))
  refine Eventually.bind (hfree d (freePre hpre h1 hd hsv hlb)) fun st ⟨hpc, hsp, hfp⟩ => .done _ ⟨?_, ?_,
    post hpre h1 hfr hF hN hw0 hw16 hL0 hL1 hfault hpcw hline hsv hF1 hd hfp⟩
  · rw [hpc]
    show Int64.ofBitVec (word d.dmem (rspOf d)) = Int64.ofBitVec (word m.dmem (rspOf m))
    rw [hd.sp, hd.mem, hr]
  · rw [hsp, hd.sp]

end

end X86.Pilot.ExecClosure
