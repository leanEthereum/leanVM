module

public import X86.Auto.PfFInv
public import X86.Auto.PfFW
public meta import X86.Auto.PfFCuts
public meta import X86.Sym

/-!
# `Keccak256_path_fold_ec9af614`: the loop's cells with the stack split

`ownS m`: the owned cells with the stack cell cut at the return slot of a call from the frame: the callees' window
with the return slot below, the frame above (`Hints::push`'s window and its entry's header are then two cells).
`InvH'` is `InvH` over them; `entry'` is the entry's head at it.
-/

namespace X86.Auto.PfF

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Auto.V X86.Pilot
open X86.Pilot.ADCallees (Strm)
open X86.Pilot.MallocKit (W)
open X86.Auto.Pfx (Dg dgAt)
open X86.Auto.PfFC (cE cH named vE)
open X86.Code.F.Keccak256_path_fold_ec9af614

@[expose] public section

section
variable [XHost] [AllocModel] {k : Nat} {hs : List Strm} {m : MachineData}

/-- The callees' window with the return slot. -/
def wnd (m : MachineData) : Rng := (W FR m, stack + 1096)

/-- The frame above the return slot. -/
def frm (m : MachineData) : Rng := (rspOf m - BitVec.ofNat 64 216, 224)

/-- The owned cells, the stack cut. -/
def ownS (m : MachineData) : List Rng := wnd m :: frm m :: (own m).tail

theorem wnd_end (hp : PreV hs m) : W FR m + BitVec.ofNat 64 (stack + 1096) = rspOf m - BitVec.ofNat 64 216 := by
  have h' : stack + 1312 ≤ (rspOf m).toNat := hp.sp
  unfold W
  apply BitVec.eq_of_toNat_eq
  rw [toNat_below_add h' (by omega), toNat_below (by omega_only [h'])]
  omega_only [h']

/-- **The views over the cut stack**. -/
theorem HintsV.toS (hp : PreV hs m) {d : DataMem} {hs' : List Strm} (hV : HintsV d (own m) (ro m) (hOf m) hs') :
    HintsV d (ownS m) (ro m) (hOf m) hs' := by
  have hS := hV.sep
  have e : own m ++ hintsCells d (hOf m) hs' = [] ++ (W FR m, stack + FR + 8) :: ((own m).tail ++
      hintsCells d (hOf m) hs') := rfl
  rw [e] at hS
  have hc := Sep.cut (o := stack + 1096) hS (by show stack + 1096 < stack + 1312 + 8; omega)
  rw [wnd_end hp, show stack + FR + 8 - (stack + 1096) = 224 by show stack + 1312 + 8 - (stack + 1096) = 224; omega]
    at hc
  exact ⟨by simpa [ownS, wnd, frm] using hc, hV.hat⟩

/-- **The head over the cut stack**, the path's entry `z` carved. -/
def InvH' (hs : List Strm) (m : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  (g 18).toNat < 10 ∧ g 19 = pathOf m + BitVec.ofNat 64 (16 * (g 18).toNat) ∧
    g 21 = pkP m ∧ g 22 = idxP m ∧ g 23 = cP m ∧
    HintsV d.dmem (ownS m) (ro m) (hOf m) (hsZ hs m (g 18).toNat) ∧
    HintsMov m.dmem d.dmem (hOf m) hs (base, 0) (Fw m) (hsZ hs m (g 18).toNat) ∧
    dgAt d.dmem (curOf m) = foldZ m (g 18).toNat ∧ Kp m d.dmem ∧ g 32 = BitVec.ofNat 64 (9 - (g 18).toNat)

/-- **The entry**: the loop's head at `z = 0` over the cut stack. -/
theorem entry' (hpl : Placed X86.Code.F.Keccak256_path_fold_ec9af614.code k) (hp : PreV hs m) :
    Eventually (stepX) (fun st => ∃ J, J1 (E0 hs m) J ∧ ∃ g,
      At2H k (E0 hs m) 232 (allocO m 232 cW ++ J) cH (InvH' hs m) g st) ⟨m, Host.addrOf k⟩ := by
  have hE := entryX (k := k) hp
  have e0 := ev_env (k := k) hp (o := 0) (by decide)
  have e8 := ev_env (k := k) hp (o := 8) (by decide)
  have e16 := ev_env (k := k) hp (o := 16) (by decide)
  rw [BitVec.add_zero] at e0
  have hal : (rspOf (E0 hs m) - BitVec.ofNat 64 232).toNat % 2 ^ 4 = 0 := halF (m := m) hp
  have h19 : (E0 hs m).regs.get64 .rcx = pathOf m + BitVec.ofNat 64 (16 * (0#64).toNat) := by
    show m.regs.get64 .rcx = _
    simp [pathOf]
  refine At2H.walkA hpl hE rfl hal vE (by walk_ret) ?_
  auto_leaves cut (auto_toHD hE cH (InvH' hs m) [InvH', pkP, idxP, cP, e0, e8, e16, hsZ, foldZ, hintsF, foldF, h19]
    with named
    pre (obtain ⟨hV, hM, hc, hK⟩ := viewsE hp (At2H.leafFr hE rfl hm (by decide +kernel)) (hm.kept hE.wf)
         have hV := HintsV.toS hp hV))
  case' cont => exact ⟨_, J1.xJ, _, hB⟩
  case' el =>
    intro q hq b n hb
    have hH : (cE : Cut2H).H k (entryG m 232 []) m = heapE m := heapE_eq hp
    have hr : (cH : Cut2H).hregs = [(4, 0), (5, 2), (6, 3)] := rfl
    rw [hr] at hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> rw [Cut.regions_get] at hb <;>
      simp only [show (cH : Cut2H).rs = [(17, 240), (4, 16), (5, 16), (9, 24), (19, 16), (22, 8), (23, 8)] from rfl,
        List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb <;>
      obtain ⟨rfl, rfl⟩ := hb <;> refine ⟨_, by rw [hH]; rfl, ?_⟩
    all_goals (unfold Within; auto_vc [pathOf, idxP, cP, e8, e16])

end

end

end X86.Auto.PfF
