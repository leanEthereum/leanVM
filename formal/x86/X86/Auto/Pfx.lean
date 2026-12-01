module

public import X86.Auto.PfxFacts
public import X86.Auto.StdCall
public import X86.Auto.Align
public import X86.Auto.MlFMacros
public import X86.Auto.PfxCall
public meta import X86.Auto.PfxCuts
public meta import X86.Sym

/-!
# `path_fold`: the steps
-/

namespace X86.Auto.Pfx

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Auto.V X86.Pilot
open X86.Pilot.KeccakF (rcL rcBytes tbl)
open X86.Code.F.Keccak256_path_fold_f50d39a1

@[expose] public section

/-- The turn born at the head. -/
def σE : List (Nat × Sym) := [(18, .lit 0)]

theorem cH_heap : cH.heap = [(.var 2, .lit 256)] := rfl

section
variable [XHost] [AllocModel] {k : Nat} {m : MachineData}

theorem halF (hpre : PreV m) : (rspOf m - BitVec.ofNat 64 168).toNat % 2 ^ 4 = 0 := by
  have := hpre.sp
  have := hpre.al
  rw [toNat_below (by omega)]
  omega

theorem entryHE (hpre : PreV m) :
    At2H k m 168 [(Wb m, 1288)] cE (fun _ _ => True) (entryG m 168 []) ⟨m, Host.addrOf k⟩ :=
  At2H.entryV (rest := [(4, 16), (5, 16)]) (sepE hpre) (by decide) (fun c hc o ho => by
    rw [List.mem_singleton.mp ho]
    have hs := sepE hpre
    simp only [entryCells, List.map, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    all_goals
      refine (hs.ro _ (by simp [entryCells]) (Wb m, 1288) (List.mem_cons_self ..)).apart ?_ ?_ <;>
        exact Nat.succ_pos _)
    (fun o ho => by
      rw [List.mem_singleton.mp ho]
      exact (sepE hpre).nw _ (List.mem_append_right _ (List.mem_cons_self ..)))

omit [XHost] [AllocModel] in
/-- The words of a block unchanged. -/
theorem dgAt_sameOn {d d' : DataMem} {a : BitVec 64} (h : SameOn d d' (a, 16)) (hn : NoWrap a 16) :
    dgAt d' a = dgAt d a := by
  have e := h.word hn (o := 0) (by dsimp only; omega)
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at e
  exact Prod.ext e (h.word hn (o := 8) (by dsimp only; omega))

/-- The regions of the head are apart from the path. -/
theorem regsH {g' : Nat → BitVec 64} (hpre : PreV m) (h17 : g' 17 = b0 m) (h4 : g' 4 = curOf m)
    (h5 : g' 5 = outOf m) :
    ∀ (r : Nat) (b : BitVec 64) (n : Nat), (cH.regions g')[r]? = some (b, n) → SepH b n (pathOf m) 256 := by
  intro r b n hb
  rw [Cut.regions_get, show cH.rs = [(17, 176), (4, 16), (5, 16)] from rfl] at hb
  have mp : (pathOf m, 256) ∈ roP m := by simp [roP]
  obtain _ | _ | _ | r := r
  · simp only [List.getElem?_cons_zero, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    rw [h17]
    exact apFr hpre
  · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some, Option.some.injEq,
      Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    rw [h4]
    exact hpre.sep.ro (curOf m, 16) (by simp [ownP]) _ mp
  · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some, Option.some.injEq,
      Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    rw [h5]
    exact hpre.sep.ro (outOf m, 16) (by simp [ownP]) _ mp
  · simp at hb

/-- **The entry**: the loop's head at `z = 0`. -/
theorem entry (hp : Placed code k) (hpre : PreV m) :
    Eventually (stepX) (fun st => ∃ g, At2H k m 168 [(Wb m, 1288)] cH (Inv m) g st) ⟨m, Host.addrOf k⟩ := by
  have hE := entryHE (k := k) hpre
  have cP := hpre.sep.cell (c := (pathOf m, 256)) (List.mem_append_right _ (by simp [roP]))
  refine At2H.walkA hp hE rfl (halF hpre) wE (by walk_ret) ?_
  auto_leaves
    (fail "no ret")
    (auto_addH hE cH (Inv m) [Inv, VP] with σE
     pre (simp only [Cut2H.H, heapOf, cH_heap, List.map_cons, List.map_nil, List.getLast?_singleton,
         Option.some.injEq, Prod.mk.injEq] at hxl
          obtain ⟨rfl, rfl⟩ := hxl
          obtain ⟨hV, hk⟩ := At2H.leafV hE rfl hm (L := [(0, 40, 48), (0, 120, 128), (0, 128, 136), (0, 136, 144),
            (0, 144, 152), (0, 152, 160), (0, 160, 168)]) (by decide +kernel) (by decide) (Views.init hpre.sep)
            (I := [0, 0, 0, 0, 0, 0, 0])
            (by cells; all_goals exact wiW hpre (by dsimp only; omega) (by dsimp only; omega)))
     · exact cP.2.1
     · exact cP.1.of_kept (hm.kept hE.wf)
     · intro _ o ho
       rw [List.mem_singleton.mp ho]
       exact apO hpre
     · exact regsH hpre (by auto_vc [b0]) (by auto_vc [curOf]) (by auto_vc [outOf])
     · rw [dgAt_sameOn (hk 1 (curOf m, 16) rfl (by decide))
         (hpre.sep.nw (curOf m, 16) (List.mem_append_left _ (by simp [ownP])))]
       rfl)
    (fail "no call")

omit [XHost] [AllocModel] in
theorem path_val (x y : BitVec 64) : x + y * 16#64 = x + BitVec.ofNat 64 (16 * y.toNat) :=
  congrArg (x + ·) (by bv_omega)

/-- **The carve**: path entry `z` an element of the path. -/
theorem carveStep (hpre : PreV m) {g : Nat → BitVec 64} {st : MachineState}
    (hH : At2H k m 168 [(Wb m, 1288)] cH (Inv m) g st) :
    At2H k m 168 [(Wb m, 1288)] cS (InvS m) (carveG cH cS 19 pathX (cH.envAt k g st.data)) st := by
  obtain ⟨hz, hV, hc⟩ := id hH.p
  have cP := hpre.sep.cell (c := (pathOf m, 256)) (List.mem_append_right _ (by simp [roP]))
  refine At2H.carveH hH 19 16 0 pathX (P' := InvS m) (B := cS) (y := (g 2, 256)) (by decide +kernel)
    (by simp only [Cut2H.H, heapOf, cH_heap, List.map_cons, List.map_nil, ev_var, ev_lit, vars_envAt]; rfl) ?_ ?_
  · auto_vc [pathX]
    have hn := cP.2.1
    unfold NoWrap pathOf at hn
    unfold Within
    constructor <;> auto_bv
  · auto_vc [InvS, Inv, pathX]
    exact path_val _ _

end

end

end X86.Auto.Pfx
