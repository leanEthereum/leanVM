module

public import X86.Pilot.NodeAggStepLists8
import all X86.Pilot.NodeAggWalks
public meta import X86.Code.F.Node_aggregate_with
public meta import X86.Sym

/-!
# `Node::__aggregate_with`: `ListsOk`

From 141: `claim_lists` (`toCall`), then walk `w146` (`fromCall`): the vectors copied, to 141 (`leaf0`) or past the
last child to 174 (`leaf1`).
-/

namespace X86.Pilot.NodeAggStepLists

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.ADCallees
open X86.Pilot.NodeAggModel X86.Pilot.NodeAggCallees X86.Pilot.NodeAggDefs X86.Pilot.NodeAggCuts
open X86.Pilot.NodeAggKit X86.Pilot.NodeAggWalks X86.Code.F.Node_aggregate_with

@[expose] public section

variable [XHost] [AllocModel] {F : Fns} {k K Kc D : Nat} {m : MachineData}

/-- **From `claim_lists`' return** (146) to 141 or 174. -/
theorem fromCall (hp : Placed code k) (hpre : Pre K Kc F m) {i : Nat} {B : BitVec 64} {st : MachineState}
    (hA : At146 k K m i B st) :
    Eventually stepX (fun st' => At k K m 141 (ILists m (i + 1)) st' ∨ At k K m 174 (ISort m 0) st') st := by
  have hB := hA.bd
  have hi := hA.lt
  have hb := hA.blk
  obtain ⟨h1, h2, h3, hw, hg, hs, hr, h8⟩ := geo hpre
  have hn16 := nch_le hpre
  have hR := r0_map hpre hB.ko
  have hal := hpre.al
  have hbn := hb.nw
  unfold NoWrap at hbn
  have hBi : (B + BitVec.ofNat 64 (48 * i)).toNat = B.toNat + 48 * i :=
    toNat_add_ofNat _ _ (by omega_only [hbn, hi])
  have hL1 := part_ok hb.map hb.nw (Kept.refl _) (b := B + BitVec.ofNat 64 (48 * i)) (n := 48)
    (by omega_only [hBi]) (by omega_only [hBi, hi])
  have aB := apart_fresh hb.fr (r0_map hpre (Kept.refl m.dmem)).1 hb.nw (by omega_only [hi]) (by decide : 0 < 1424)
  unfold Apart at aB
  let E := E146 k m st B i
  have hwf : E.WF := by env_with [hR, hL1] [h1, h2, h3, hr, aB, hbn, hBi, hi]
  have hrsp : st.data.regs.get64 .rsp = R0 m + BitVec.ofNat 64 32 := hB.rsp.trans (r0_g m).symm
  have hrbp : st.data.regs.get64 .rbp = R0 m + BitVec.ofNat 64 736 := hA.rbp.trans (r0_fa m 704).symm
  have h13 := hA.r13
  have hbx := hA.rbx
  have hm : Match E S146 st.data := by match_with using [S146] [hrsp, hrbp, h13, hbx] [hr, hal, h1, h2]
  have hcx : E.regs .r14 = BitVec.ofNat 64 (48 * nCh m) := hA.r14
  have hbxE : E.regs .rbx = BitVec.ofNat 64 (48 * i) := hA.rbx
  walk_open hp w146 hwf hA.pc hm [] [] as st1 hm1 hc1 hpc1
  · have hnx : i + 1 < nCh m := by
      have h := hc1.1
      simp only [SBool.eval, Sym.eval, hcx, hbxE, addN, eqN, BitVec.toNat_ofNat, Bool.not_eq_true',
        decide_eq_false_iff_not] at h
      have h' : ¬48 * nCh m = 48 + 48 * i := fun e => h (by rw [e])
      omega_only [h', hi]
    exact .done _ (.inl (leaf0 hpre hA hwf hm1 hpc1 hnx))
  · have hnl : i + 1 = nCh m := by
      have h := hc1.1
      simp only [SBool.eval, Sym.eval, hcx, hbxE, addN, eqN, BitVec.toNat_ofNat, Bool.not_eq_false',
        decide_eq_true_eq] at h
      have h' : 48 * nCh m = 48 + 48 * i :=
        (Nat.mod_eq_of_lt (by omega_only [hn16] : 48 * nCh m < 2 ^ 64)).symm.trans
          (h.trans (Nat.mod_eq_of_lt (by omega_only [hi, hn16] : 48 + 48 * i < 2 ^ 64)))
      omega_only [h', hi]
    exact .done _ (.inr (leaf1 hpre hA hwf hm1 hpc1 hnl))

/-- **A child's claim lists** (141 to 141 or 174). -/
theorem listsOk : ListsOk F k K Kc D := by
  intro hp hc m hpre i st hA
  exact Eventually.bind (toCall hp hc hpre hA) fun _ h => fromCall hp hpre h

end

end X86.Pilot.NodeAggStepLists
