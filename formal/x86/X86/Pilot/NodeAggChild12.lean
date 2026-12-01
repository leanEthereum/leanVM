module

public import X86.Pilot.NodeAggChild11

/-!
# `Node::__aggregate_with`: the children's loop, what 595 to 647's walks change

`X631`: the frame words 72, 208, 272 and the return address's slot, the statements' slot `i` (`stP`), the deferred
claims' slots `2 i` and `2 i + 1` (`cSlot i 0`, 80 bytes). `x631_out`: a byte not entry data and outside the
statements' and claims' blocks is not changed. `outMK631`: the change is `OutMK` (`B631`).
-/

namespace X86.Pilot.NodeAggChild

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.ADCallees
open X86.Pilot.NodeAggModel X86.Pilot.NodeAggCallees X86.Pilot.NodeAggDefs X86.Pilot.NodeAggCuts
open X86.Pilot.NodeAggKit X86.Pilot.NodeAggStepDa X86.Pilot.NodeAggStepLists X86.Pilot.NodeAggSortEnd
open X86.Pilot.NodeAggRaw X86.Pilot.NodeAggPlan

@[expose] public section

/-- The statements' slot `i`. -/
def stP (m : MachineData) (d : DataMem) (i : Nat) : BitVec 64 := ptrAt d (fa m 192) + BitVec.ofNat 64 (32 * i)

/-- The frame words 595 to 647's walks write: the return address's slot, 72, 208, 272. -/
def lim631 : List (Nat × Nat × Nat) := [(0, 24, 32), (0, 104, 112), (0, 240, 248), (0, 304, 312)]

/-- Their offsets. -/
def B631 (o : Nat) : Prop := (72 ≤ o ∧ o < 80) ∨ (208 ≤ o ∧ o < 216) ∨ (272 ≤ o ∧ o < 280)

theorem b631_free : ∀ o, B631 o → MKFree o := fun o h => by unfold B631 at h; unfold MKFree; omega

/-- **What 595 to 647's walks change**: the frame words, the statements' slot `i`, the claims' slots `2 i` and
`2 i + 1`. -/
def X631 [XHostV] (m : MachineData) (d : DataMem) (i : Nat) (q : BitVec 64) : Prop :=
  InLim m lim631 q ∨ InRange (stP m d i) 32 q ∨ InRange (cSlot m d i 0) 80 q

/-- Two ranges of a `Sep` list, by position. -/
theorem sepI {l : List (BitVec 64 × Nat)} (h : Sep l) {a b : Nat} (hab : a < b) (hb : b < l.length) :
    l[a].2 ≠ 0 → l[b].2 ≠ 0 → Apart l[a].1 l[a].2 l[b].1 l[b].2 :=
  List.pairwise_iff_getElem.mp h a b (by omega) hb hab

/-- A byte in a part of a range that does not wrap. -/
theorem inR_nat {p q : BitVec 64} {N a s : Nat} (hnw : NoWrap p N) (h : a + s ≤ N)
    (hq : InRange (p + BitVec.ofNat 64 a) s q) : p.toNat + a ≤ q.toNat ∧ q.toNat < p.toNat + a + s := by
  have hs : 0 < s := by unfold InRange at hq; omega
  unfold NoWrap at hnw
  have e : (p + BitVec.ofNat 64 a).toNat = p.toNat + a := toNat_add_ofNat _ _ (by omega)
  rw [inRange_iff (by rw [e]; omega), e] at hq
  omega

variable [XHostV] [AllocModel] {F : Fns} {K Kc : Nat} {m : MachineData}

/-- A frame byte the walks write is entry data. -/
theorem lim_some (hpre : Pre K Kc F m) {lim : List (Nat × Nat × Nat)}
    (hl : lim.all (fun p => decide (24 ≤ p.2.1) && decide (p.2.2 ≤ 1408)) = true) {q : BitVec 64}
    (h : InLim m lim q) : (m.dmem.get? q).isSome := by
  obtain ⟨h1, h2, h3, hw, hg, hs, hr, h8⟩ := geo hpre
  have := inLim_le (lo := 24) (hi := 1408) hl h
  exact win_some hpre (by omega) (by omega)

/-- **A byte not entry data, outside the statements' and claims' blocks**, is not one the walks change. -/
theorem x631_out (hpre : Pre K Kc F m) {d : DataMem} {i : Nat} (hi : i < nCh m) (hV : VP F m d i) {q : BitVec 64}
    (hq : m.dmem.get? q = none) (hp : ¬InRange (ptrAt d (fa m 192)) (32 * nCh m) q)
    (hc : ¬InRange (ptrAt d (fa m 256)) (80 * nCh m) q) : ¬X631 m d i q := by
  have pb := hV.pblk (by omega)
  have cb := hV.cblk (by omega)
  have pn := pb.nw
  have cn := cb.nw
  rintro (h | h | h)
  · have := lim_some hpre (by decide) h; rw [hq] at this; exact absurd this (by decide)
  · have := inR_nat pn (a := 32 * i) (s := 32) (by omega) h
    exact hp ((inRange_iff pn).mpr (by omega))
  · have := inR_nat cn (a := 80 * i) (s := 80) (by omega) (by unfold cSlot at h; rwa [Nat.add_zero] at h)
    exact hc ((inRange_iff cn).mpr (by omega))

/-- **The walks' change is outside `MK`**: the frame words in `B631`, the slots in the children's blocks. -/
theorem outMK631 (hpre : Pre K Kc F m) {d : DataMem} {L P S : BitVec 64} (hM : MK F m d L P S)
    (hk0 : Kept m.dmem d) {i : Nat} (hi : i < nCh m) (hV : VP F m d i) {ex : List (BitVec 64 × Nat)}
    (hs : VSepX m d L P S i ex) : OutMK B631 m d L P S (X631 m d i) := by
  have pb := hV.pblk (by omega)
  have cb := hV.cblk (by omega)
  have pn := pb.nw
  have cn := cb.nw
  have hpm : (ptrAt d (fa m 192), 32 * nCh m) ∈ ex ++ vsBlks m d i := by simp [vsBlks]
  have hcm : (ptrAt d (fa m 256), 80 * nCh m) ∈ ex ++ vsBlks m d i := by simp [vsBlks]
  have blk : ∀ {p : BitVec 64} {N a s : Nat}, Blk m d p N → (p, N) ∈ ex ++ vsBlks m d i → a + s ≤ N → ∀ q,
      InRange (p + BitVec.ofNat 64 a) s q → ((m.dmem.get? q).isSome ∧ OkG B631 m q) ∨ InRange base size q ∨
        (m.dmem.get? q = none ∧ ∀ r ∈ mkBlks m d L P S, r.2 ≠ 0 → ¬InRange r.1 r.2 q) :=
    fun {p N a s} hb hm has q hq => by
      have hn := inR_nat hb.nw has hq
      have hin : InRange p N q := (inRange_iff hb.nw).mpr (by omega)
      refine .inr (.inr ⟨in_blk (P := fun q => m.dmem.get? q = none) hb.fr hin, fun r hr h0 hr' => ?_⟩)
      have hN : N ≠ 0 := by omega
      exact ap_out (hs.2 r hr _ hm hN h0) hb.nw (mk_fr hM r hr h0).2.2 hin hr'
  intro q hx
  rcases hx with h | h | h
  · have hS := lim_safeG (B := B631) (d := d) hpre (lim := lim631) (fun p hp => by
      simp only [lim631, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl <;>
        exact ⟨by decide, by decide, fun x a b => by dsimp only at a b; unfold B631; omega⟩)
    exact outMK_of_safeG hM hk0 hS q h
  · exact blk pb hpm (a := 32 * i) (s := 32) (by omega) q h
  · exact blk cb hcm (a := 80 * i) (s := 80) (by omega) q (by unfold cSlot at h; rwa [Nat.add_zero] at h)

end

end X86.Pilot.NodeAggChild
