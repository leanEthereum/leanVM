module

public import X86.Pilot.NodeAggStepLists6
import all X86.Pilot.NodeAggWalks
public meta import X86.Code.F.Node_aggregate_with_457a6d33
public meta import X86.Sym

/-!
# `Node::__aggregate_with`: walk `w146`, the next child

Walk `w146`'s environment (`E146`: the frame, the lists' block at `48 i`), its copy (`cpy146`), its writes in the
lists' block (`r1_facts`: none at the entry, outside the registry, the window, the earlier lists and every list's
block); its first leaf, back to 141 with child `i + 1` next (`leaf0`).
-/

namespace X86.Pilot.NodeAggStepLists

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.ADCallees
open X86.Pilot.NodeAggModel X86.Pilot.NodeAggCallees X86.Pilot.NodeAggDefs X86.Pilot.NodeAggCuts
open X86.Pilot.NodeAggKit X86.Pilot.NodeAggStepDa X86.Pilot.NodeAggWalks X86.Code.F.Node_aggregate_with_457a6d33

@[expose] public section

variable [XHostV] [AllocModel] {F : Fns} {k K Kc D : Nat} {m : MachineData}

/-- `w146`'s environment. -/
abbrev E146 (k : Nat) (m : MachineData) (st : MachineState) (B : BitVec 64) (i : Nat) : Env :=
  Env.ofMachine st.data [(R0 m, 1424), (B + BitVec.ofNat 64 (48 * i), 48)] (fun _ => 0) (Host.addrOf (k + 146)).toBitVec

omit [XHostV] [AllocModel] in
theorem ws141_le (m : MachineData) (B : BitVec 64) : ∀ p ∈ ws141 m B, p.1 + 8 ≤ 704 := by
  intro p hp
  simp only [ws141, ws66, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

omit [XHostV] in
theorem base_in {j : Nat} (hj : j < size) : InRange base size (base + BitVec.ofNat 64 j) := by
  have bnw := AllocModel.base_nw
  unfold NoWrap at bnw
  unfold InRange
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact hj

/-- A byte of the window is data memory at the entry. -/
theorem win_some (hpre : Pre K Kc F m) {q : BitVec 64} (a : (W K m).toNat ≤ q.toNat)
    (b : q.toNat < (rspOf m).toNat + 8) : (m.dmem.get? q).isSome := by
  obtain ⟨h1, -, -, hw, -⟩ := geo hpre
  have hn := hpre.stk.wNw
  unfold NoWrap at hn
  have e : q = W K m + BitVec.ofNat 64 (q.toNat - (W K m).toNat) := by
    apply BitVec.eq_of_toNat_eq; rw [toNat_add_ofNat _ _ (by omega)]; omega
  rw [e]
  exact hpre.stk.wMap _ (by omega)

/-- A word `w146` copies from the frame at 704. -/
theorem cpy146 (hpre : Pre K Kc F m) {i : Nat} {B : BitVec 64} {st : MachineState} (hA : At146 k K m i B st)
    (hwf : (E146 k m st B i).WF) {S : SState} {d' : MachineData} (hm : Match (E146 k m st B i) S d')
    (hrg : S.regions = [1424, 48]) {o : Nat} (ho : o + 8 ≤ 48) (hl : loadSym S.mem 1 o 8 = .load 0 (736 + o) 8) :
    word d'.dmem (B + BitVec.ofNat 64 (48 * i) + BitVec.ofNat 64 o) =
      word st.data.dmem (fa m 704 + BitVec.ofNat 64 o) := by
  rw [hm.word hwf (r := 1) (sz := 48) (by rw [hrg]; rfl) rfl ho, hl]
  show (E146 k m st B i).load 0 (736 + o) 8 = _
  rw [load_eq (r := 0) rfl (r0_map hpre hA.bd.ko).1 (by omega), add_ofNat_add (R0 m) 736 o,
    show R0 m + BitVec.ofNat 64 736 = fa m 704 from r0_fa m 704]

/-- **A byte `w146` writes in the lists' block**: none at the entry, outside the registry and the window, the
earlier lists' headers and every list's block. -/
theorem r1_facts (hpre : Pre K Kc F m) {i : Nat} {B : BitVec 64} {st : MachineState} (hA : At146 k K m i B st)
    {q : BitVec 64} (a : (B + BitVec.ofNat 64 (48 * i)).toNat ≤ q.toNat)
    (b : q.toNat < (B + BitVec.ofNat 64 (48 * i)).toNat + 48) :
    m.dmem.get? q = none ∧ ¬InRange base size q ∧
      ((W K m).toNat ≤ q.toNat → q.toNat < (rspOf m).toNat + 8 → False) ∧ ¬InRange B (48 * i) q ∧
      ¬InAny (lBlks st.data.dmem B i ++ [blkR st.data.dmem (fa m 704) 64, blkR st.data.dmem (fa m 728) 64]) q := by
  have hi := hA.lt
  have hb := hA.blk
  have hbn := hb.nw
  unfold NoWrap at hbn
  have hBi : (B + BitVec.ofNat 64 (48 * i)).toNat = B.toNat + 48 * i :=
    toNat_add_ofNat _ _ (by omega_only [hbn, hi])
  rw [hBi] at a b
  have hm : m.dmem.get? q = none := by
    have := hb.fr (q.toNat - B.toNat) (by omega_only [a, b, hi])
    rwa [show B + BitVec.ofNat 64 (q.toNat - B.toNat) = q by
      apply BitVec.eq_of_toNat_eq; rw [toNat_add_ofNat _ _ (by omega_only [a, b, hbn, hi])]; omega_only [a]] at this
  refine ⟨hm, fun hq => ?_, fun c d => ?_, fun hq => ?_, inB_notIn hA.ls hA.nw (by omega_only [hi])
    (by omega_only [a]) (by omega_only [a, b, hi])⟩
  · have ag := hb.ag
    have bnw := AllocModel.base_nw
    unfold Apart at ag
    unfold NoWrap at bnw
    rw [inRange_iff bnw] at hq
    omega_only [ag, hq, a, b, hi]
  · have := win_some hpre c d
    rw [hm] at this
    exact absurd this (by decide)
  · rw [inRange_iff (by omega_only [hbn, hi])] at hq
    omega_only [hq, a]

end

end X86.Pilot.NodeAggStepLists
