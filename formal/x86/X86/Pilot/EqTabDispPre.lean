module

public import X86.Pilot.EqTabDispDefs

/-!
# `multilinear::eq_table`: the task family's view and `dispatch`'s precondition at the call
-/

namespace X86.Pilot.EqTab

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.EqTabWalks
open X86.Pilot.EqTableSerial (El mulEl eqT TblAt outOf rP nOf rV lenOf szOf blk)
open X86.End (stackWin)

@[expose] public section

section
variable [XHostV] [AllocModel] {D : Nat} {m d : MachineData} {q h o : BitVec 64}

theorem bo (hpre : Pre D m) {c : Nat} (hc : c < 120) : (B m + BitVec.ofNat 64 c).toNat = (B m).toNat + c := by
  obtain ⟨-, -, hBn, -⟩ := frame hpre
  unfold NoWrap at hBn
  exact toNat_add_ofNat _ _ (by omega)

/-- **The task family's view** at the call. -/
theorem atFam (hpre : Pre D m) (h16 : 15 < nOf m) (hD : AtD D m q h o d) : EqTabFam.At d := by
  obtain ⟨hBN, hBm, hBn, -⟩ := frame hpre
  have hM := hD.mid
  have hk := hM.cf.kept
  have hv := vals hpre hD
  have hn := dn hpre h16 hD
  obtain ⟨bN, zR, r8, kN, zB, oN, oK, hN, hK, qN, qK, oq, oh, tN, tK, oT, hp, e2, n62⟩ := hn
  have b8 := bo hpre (c := 8) (by decide)
  have b32 := bo hpre (c := 32) (by decide)
  have b56 := bo hpre (c := 56) (by decide)
  have fp : ∀ c, c + 24 ≤ 120 → Mapped d.dmem (B m + BitVec.ofNat 64 c) 24 ∧ NoWrap (B m + BitVec.ofNat 64 c) 24 :=
    fun c hc => frame_part hBm hBn hk (o := c) (n := 24) hc (by decide)
  have tw := keepWO hpre hM.frame hpre.t3.map hpre.t3.nw hpre.t3.g hpre.t3.win hpre.t3.o (o := 0) (by decide)
  have tw8 := keepWO hpre hM.frame hpre.t3.map hpre.t3.nw hpre.t3.g hpre.t3.win hpre.t3.o (o := 8) (by decide)
  rw [BitVec.add_zero] at tw
  refine ⟨?_, ?_, hpre.t3.map.of_kept hk, hpre.t3.nw, tw.trans hpre.t3.w0, tw8.trans hpre.t3.w1, hpre.t3.al, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hv.data]; exact (fp 32 (by decide)).1
  · rw [hv.data]; exact (fp 32 (by decide)).2
  · rw [hv.data, show NC38.T = T3 from rfl]; unfold Apart; rw [b32]; omega_only [tK, kN, zR, bN, zB]
  · rw [hv.aH]; exact (fp 56 (by decide)).1
  · rw [hv.aH]; exact (fp 56 (by decide)).2
  · rw [hv.bH]; exact (fp 8 (by decide)).1
  · rw [hv.bH]; exact (fp 8 (by decide)).2
  · rw [hv.aH, hv.bH]; unfold Apart; rw [b56, b8]; omega_only []
  · rw [hv.aP, hv.aLen]; exact hM.hF.2.2.1
  · rw [hv.aP, hv.aLen]; exact hM.hF.1
  · rw [hv.aP, hv.aLen, hv.aH]; unfold Apart; rw [b56]; omega_only [hK, kN, zR, bN, zB]
  · rw [hv.aP, hv.aLen, hv.bH]; unfold Apart; rw [b8]; omega_only [hK, kN, zR, bN, zB]
  · rw [hv.bP, hv.bLen]; exact hM.qF.2.2.1
  · rw [hv.bP, hv.bLen]; exact hM.qF.1
  · rw [hv.outP, hv.n]; exact hD.oF.2.2.1
  · rw [hv.outP, hv.n]; exact hD.oF.1
  · rw [hv.outP, hv.n, hv.data]; unfold Apart lenOf; rw [b32]; omega_only [oK, kN, zR, bN, zB]
  · rw [hv.outP, hv.n, hv.aH]; unfold Apart lenOf; rw [b56]; omega_only [oK, kN, zR, bN, zB]
  · rw [hv.outP, hv.n, hv.bH]; unfold Apart lenOf; rw [b8]; omega_only [oK, kN, zR, bN, zB]
  · rw [hv.outP, hv.n, hv.aP, hv.aLen]; exact hD.oh
  · rw [hv.outP, hv.n, hv.bP, hv.bLen]; exact hD.oq
  · rw [hv.outP, hv.n, show NC38.T = T3 from rfl]; unfold Apart lenOf; omega_only [oT]
  · rw [hv.n]; unfold lenOf; omega_only [n62]
  · rw [hv.aLen]; exact hp
  · intro i hi
    rw [hv.n] at hi
    rw [hv.aLen]
    unfold lenOf at hi
    exact (Nat.div_lt_iff_lt_mul (by decide)).mpr (by omega_only [hi, e2])
  · rw [hv.bLen]; decide

/-- A range's outputs, as numbers. -/
theorem outN (hpre : Pre D m) (h16 : 15 < nOf m) (hD : AtD D m q h o d) {s e : Nat} {p : BitVec 64}
    (hx : EqTabFam.famB.out d s e p) :
    s < e ∧ e ≤ lenOf m ∧ o.toNat + 16 * s ≤ p.toNat ∧ p.toNat < o.toNat + 16 * e := by
  have hv := vals hpre hD
  have oN := (dn hpre h16 hD).oN
  obtain ⟨he, hx⟩ : e ≤ DispatchKit.nOf d ∧ InRange (EqTabFam.rowA d s) (16 * (e - s)) p := hx
  rw [hv.n] at he
  unfold EqTabFam.rowA at hx
  rw [hv.outP] at hx
  have hse : s < e := by
    unfold InRange at hx
    omega
  unfold lenOf at he
  have hs : (o + BitVec.ofNat 64 (16 * s)).toNat = o.toNat + 16 * s :=
    toNat_add_ofNat _ _ (by omega_only [oN, he, hse])
  rw [inRange_iff (by rw [hs]; omega_only [oN, he, hse]), hs] at hx
  exact ⟨hse, he, by omega, by omega⟩

/-- The task's inputs, as numbers. -/
theorem inpN (hpre : Pre D m) (h16 : 15 < nOf m) (hD : AtD D m q h o d) {p : BitVec 64}
    (hx : EqTabFam.inp d p) :
    ((B m).toNat + 8 ≤ p.toNat ∧ p.toNat < (B m).toNat + 80) ∨
      (h.toNat ≤ p.toNat ∧ p.toNat < h.toNat + 16 * 2 ^ (nOf m - 10)) ∨
      (q.toNat ≤ p.toNat ∧ p.toNat < q.toNat + 16384) ∨ (T3.toNat ≤ p.toNat ∧ p.toNat < T3.toNat + 16) := by
  have hv := vals hpre hD
  have hn := dn hpre h16 hD
  obtain ⟨-, -, hBn, -⟩ := frame hpre
  have hBn' := hBn
  unfold NoWrap at hBn'
  have fr : ∀ c, c + 24 ≤ 120 → InRange (B m + BitVec.ofNat 64 c) 24 p →
      (B m).toNat + c ≤ p.toNat ∧ p.toNat < (B m).toNat + c + 24 := fun c hc hx => by
    rw [inRange_iff (by rw [bo hpre (by omega)]; omega), bo hpre (by omega)] at hx
    omega
  unfold EqTabFam.inp at hx
  rw [hv.data, hv.aH, hv.bH, hv.aP, hv.aLen, hv.bP, hv.bLen] at hx
  rcases hx with hx | hx | hx | hx | hx | hx
  · have := fr 32 (by decide) hx
    omega
  · have := fr 56 (by decide) hx
    omega
  · have := fr 8 (by decide) hx
    omega
  · exact .inr (.inl ((inRange_iff hn.hN).mp hx))
  · exact .inr (.inr (.inl ((inRange_iff (show q.toNat + 16 * 1024 ≤ 2 ^ 64 from hn.qN)).mp hx)))
  · exact .inr (.inr (.inr ((inRange_iff hn.tN).mp hx)))

/-- **`dispatch`'s precondition** at the call, over the bounded family. -/
theorem preD (hpre : Pre D m) (h16 : 15 < nOf m) (hD : AtD D m q h o d)
    (h38 : Spec (Labels.label taskL) NC38.Pre NC38.Post) : DispatchKit.Pre D EqTabFam.famB d := by
  have hv := vals hpre hD
  obtain ⟨bN, zR, r8, kN, zB, oN, oK, hN, hK, qN, qK, oq, oh, tN, tK, oT, hp, e2, n62⟩ := dn hpre h16 hD
  have hM := hD.mid
  have hk := hM.cf.kept
  have hW : (stackWin (D + 16) d).toNat = (B m).toNat - (D + 16) := by
    unfold stackWin
    rw [hD.rsp]
    exact toNat_below (by omega_only [bN, zR, zB])
  obtain ⟨wm, -⟩ := sub hpre (b := stackWin (D + 16) d) (n := D + 16 + 8) (by rw [hW, kN]; omega_only [bN, zR, zB])
    (by rw [hW, kN]; omega_only [bN, zR, zB])
  have hstk : StackOk d (D + 16) :=
    ⟨by rw [hD.rsp]; omega_only [bN, zR, zB], by rw [hD.rsp]; omega_only [bN, zR, r8], wm.of_kept hk⟩
  refine ⟨hstk, ?_, hM.cf.df.trans hpre.df, fun p hp hx => ?_, fun s e p _ _ hx => ?_,
    fun s1 e1 s2 e2 p _ hle _ _ hx1 hx2 => ?_, EqTabFam.tasksB h38 hD.call (atFam hpre h16 hD)⟩
  · rw [hD.rsp, bN]
    have := hpre.al
    omega_only [this, zR, zB]
  · have hp' : InRange (stackWin (D + 16) d) (D + 16 + 8) p := hp
    rw [inRange_iff (by rw [hW]; omega_only [bN, zR, zB, r8]), hW] at hp'
    rcases hx with hx | hx
    · rcases inpN hpre h16 hD hx with c | c | c | c <;> omega_only [hp', c, hK, qK, tK, kN, zR, bN, zB, r8]
    · obtain ⟨-, ce, c1, c2⟩ := outN hpre h16 hD hx
      unfold lenOf at ce
      omega_only [hp', ce, c1, c2, oK, kN, zR, bN, zB, r8]
  · obtain ⟨-, ce, c1, c2⟩ := outN hpre h16 hD hx
    unfold lenOf at ce
    refine ⟨⟨Nat.le_refl _, ?_⟩, fun hi => ?_⟩
    · unfold EqTabFam.rowA
      rw [hv.outP, hv.n, Nat.mul_zero, BitVec.add_zero, Nat.sub_zero,
        inRange_iff (by unfold lenOf; omega_only [oN])]
      unfold lenOf
      omega_only [c1, c2, ce]
    · rcases inpN hpre h16 hD hi with c | c | c | c <;>
        omega_only [c, c1, c2, ce, oK, oh, oq, oT, kN, zR, bN, zB, r8]
  · obtain ⟨-, -, c1, c2⟩ := outN hpre h16 hD hx1
    obtain ⟨-, -, c3, c4⟩ := outN hpre h16 hD hx2
    have : 16 * e1 ≤ 16 * s2 := Nat.mul_le_mul_left _ hle
    omega_only [c2, c3, this]

end

end

end X86.Pilot.EqTab
