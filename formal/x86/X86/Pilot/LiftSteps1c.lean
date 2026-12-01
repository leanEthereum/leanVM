module

public import X86.Pilot.LiftSteps1b

/-!
# `stack_open::basis::Terms::lift`'s pool task (`New_call_31`): a claim

Claim `r` of pattern `p` (`cStep`: `wC` from directive 52): the walk's environment holds the claim's index (in the
pattern's claims), its `ClaimBlocks`, `a[c]` and `gamma_c[h]` (`envC`), each a part of an object the precondition maps
(`ldPart` reads one); the index's, `a`'s and `gamma`'s bounds traps are refuted by `Pre.cIx`, `Pre.cA`, `Pre.gam`; a
range missing `h` goes to the next claim or the `g` test, a range holding it calls `field::mul`, whose contract
(`CallFrame.step`) gives `AtF`.
-/

namespace X86.Pilot.LiftSteps1c

open X86.Sym X86.Model X86.Code.F.New_call_95ffed1d X86.Pilot.LiftWalks X86.Pilot.LiftModel X86.Pilot.LiftGeo
  X86.Pilot.LiftLemmas X86.Pilot.LiftSteps1 X86.Pilot.LiftSteps1b

@[expose] public section

section
variable [XHostV]

/-- A word of a part of an input object, read through a walk's environment. -/
theorem ldPart [Labels] {m : MachineData} (hpre : Pre m) {h : Nat} (hh : h ≤ eOf m) {d : MachineData}
    (hf : SameOutside m.dmem d.dmem (Fr m h)) (hk : Kept m.dmem d.dmem) {R : List (BitVec 64 × Nat)}
    {vars : Nat → BitVec 64} {ret : BitVec 64} {r : Nat} {A : BitVec 64} {N o n off : Nat}
    (hr : R[r]? = some (A + BitVec.ofNat 64 o, n)) (hmap : Mapped m.dmem A N) (hn : NoWrap A N)
    (hT : Apart A N (T m) 2920) (hO : Apart A N (outV m (sOf m)) (1024 * (eOf m - sOf m))) (hon : o + n ≤ N)
    (hoff : off + 8 ≤ n) :
    (Sym.load r off 8).eval (Env.ofMachine d R vars ret) = word m.dmem (A + BitVec.ofNat 64 (o + off)) := by
  rw [show (Sym.load r off 8).eval (Env.ofMachine d R vars ret) = word d.dmem (A + BitVec.ofNat 64 o +
    BitVec.ofNat 64 off) from load_eq hr ((hmap.shift hon).of_kept hk) hoff, offA]
  exact keepIn hpre hh hf hn hT hO (by omega)

omit [XHostV] in
/-- A part of a range, as a number. -/
theorem part_nat {A : BitVec 64} {N o n : Nat} (hn : NoWrap A N) (h : o + n ≤ N) (hp : 0 < n) :
    (A + BitVec.ofNat 64 o).toNat = A.toNat + o := by
  unfold NoWrap at hn
  exact toNat_add_ofNat _ _ (by omega)

/-- The parts of objects claim `r`'s walk reads, pairwise apart and apart from the frame. -/
theorem wfC {m : MachineData} (hpre : Pre m) {p r h : Nat} (hp : p < patsN m) (hr : r < pcN m p) (hh : h < eOf m)
    {d : MachineData} (hk : Kept m.dmem d.dmem) (ret : BitVec 64) :
    (Env.ofMachine d [(G m, 2816), (termsP m, 72), (pcP m p + BitVec.ofNat 64 (8 * r), 8),
      (claimsP m + BitVec.ofNat 64 (40 * cIdx m p r), 40), (aP m + BitVec.ofNat 64 (16 * cIdx m p r), 16),
      (gamP m (cIdx m p r) + BitVec.ofNat 64 (16 * h), 16)] (fun _ => 0) ret).WF := by
  have hs := sep hpre
  have hc := hpre.cIx p hp r hr
  have hcA := hpre.cA
  have hgN := hpre.gam _ hc
  have hP := vPc hpre hp
  have hG := vGam hpre hc
  have hL := fxL hpre
  have hA := fxA hpre
  have hR := fxR hpre
  have hK := fxK hpre
  have pcT : Apart (pcP m p) (8 * pcN m p) (T m) 2920 := vSep hpre (pcMem hp) (by simp [fixedObjs])
  have pcR : Apart (pcP m p) (8 * pcN m p) (termsP m) 72 := vSep hpre (pcMem hp) (by simp [fixedObjs])
  have pcL : Apart (pcP m p) (8 * pcN m p) (claimsP m) (40 * claimsN m) := vSep hpre (pcMem hp) (by simp [fixedObjs])
  have pcA : Apart (pcP m p) (8 * pcN m p) (aP m) (16 * aN m) := vSep hpre (pcMem hp) (by simp [fixedObjs])
  have gT : Apart (gamP m (cIdx m p r)) (16 * gamN m (cIdx m p r)) (T m) 2920 :=
    vSep hpre (gamMem hc) (by simp [fixedObjs])
  have gR : Apart (gamP m (cIdx m p r)) (16 * gamN m (cIdx m p r)) (termsP m) 72 :=
    vSep hpre (gamMem hc) (by simp [fixedObjs])
  have gL : Apart (gamP m (cIdx m p r)) (16 * gamN m (cIdx m p r)) (claimsP m) (40 * claimsN m) :=
    vSep hpre (gamMem hc) (by simp [fixedObjs])
  have gA : Apart (gamP m (cIdx m p r)) (16 * gamN m (cIdx m p r)) (aP m) (16 * aN m) :=
    vSep hpre (gamMem hc) (by simp [fixedObjs])
  have pg := hpre.pcGam p hp _ hc
  have o2 : 8 * r + 8 ≤ 8 * pcN m p := by omega
  have o3 : 40 * cIdx m p r + 40 ≤ 40 * claimsN m := by omega
  have o4 : 16 * cIdx m p r + 16 ≤ 16 * aN m := by omega
  have o5 : 16 * h + 16 ≤ 16 * gamN m (cIdx m p r) := by omega
  have m2 := part_ok hP.1 hP.2 hk (b := pcP m p + BitVec.ofNat 64 (8 * r)) (n := 8)
    (by rw [part_nat hP.2 o2 (by decide)]; omega) (by rw [part_nat hP.2 o2 (by decide)]; omega)
  have m3 := part_ok hL.1 hL.2 hk (b := claimsP m + BitVec.ofNat 64 (40 * cIdx m p r)) (n := 40)
    (by rw [part_nat hL.2 o3 (by decide)]; omega) (by rw [part_nat hL.2 o3 (by decide)]; omega)
  have m4 := part_ok hA.1 hA.2 hk (b := aP m + BitVec.ofNat 64 (16 * cIdx m p r)) (n := 16)
    (by rw [part_nat hA.2 o4 (by decide)]; omega) (by rw [part_nat hA.2 o4 (by decide)]; omega)
  have m5 := part_ok hG.1 hG.2 hk (b := gamP m (cIdx m p r) + BitVec.ofNat 64 (16 * h)) (n := 16)
    (by rw [part_nat hG.2 o5 (by decide)]; omega) (by rw [part_nat hG.2 o5 (by decide)]; omega)
  have a01 := g_apart hpre hs.kR.symm
  have a02 := Apart.part (g_apart hpre pcT) (mapG0 hpre hk).2 hP.2 o2 (by decide) (by decide)
  have a03 := Apart.part (g_apart hpre hs.kL.symm) (mapG0 hpre hk).2 hL.2 o3 (by decide) (by decide)
  have a04 := Apart.part (g_apart hpre hs.kA.symm) (mapG0 hpre hk).2 hA.2 o4 (by decide) (by decide)
  have a05 := Apart.part (g_apart hpre gT) (mapG0 hpre hk).2 hG.2 o5 (by decide) (by decide)
  have a12 := Apart.part pcR.symm hR.2 hP.2 o2 (by decide) (by decide)
  have a13 := Apart.part hs.rL hR.2 hL.2 o3 (by decide) (by decide)
  have a14 := Apart.part hs.rA hR.2 hA.2 o4 (by decide) (by decide)
  have a15 := Apart.part gR.symm hR.2 hG.2 o5 (by decide) (by decide)
  have a23 := Apart.shift pcL hP.2 hL.2 o2 o3 (by decide) (by decide)
  have a24 := Apart.shift pcA hP.2 hA.2 o2 o4 (by decide) (by decide)
  have a25 := Apart.shift pg hP.2 hG.2 o2 o5 (by decide) (by decide)
  have a34 := Apart.shift hs.lA hL.2 hA.2 o3 o4 (by decide) (by decide)
  have a35 := Apart.shift gL.symm hL.2 hG.2 o3 o5 (by decide) (by decide)
  have a45 := Apart.shift gA.symm hA.2 hG.2 o4 o5 (by decide) (by decide)
  refine Env.wf_of ⟨mapG0 hpre hk, ⟨hR.1.of_kept hk, hR.2⟩, m2, m3, m4, m5, trivial⟩ ?_
  simp only [Env.ofMachine_regions, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true, false_implies, implies_true]
  exact ⟨⟨a01, a02, a03, a04, a05⟩, ⟨a12, a13, a14, a15⟩, ⟨a23, a24, a25⟩, ⟨a34, a35⟩, a45⟩


end

end

end X86.Pilot.LiftSteps1c
