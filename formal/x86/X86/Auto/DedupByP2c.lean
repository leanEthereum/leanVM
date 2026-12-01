module

public import X86.Auto.DedupByP2b
public meta import X86.Auto.DedupByWalks
public meta import X86.Sym

/-!
# `dedup_by_key`: the store

`carve8`: `v[w]` carved. `step8`: `v[R]` stored there, `w` and `R` stepped: the next head, or the return with the
length `w + 1`.
-/

namespace X86.Auto.DedupBy

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.PushKit X86.Auto.V
  X86.Code.F.Dedup_by_afb84cc7

@[expose] public section

section
variable [XHost] [AllocModel] {k : Nat} {m : MachineData}

/-- **`v[w]` carved** for the store. -/
theorem carve8 (hpre : PreV m) {g : Nat → BitVec 64} {st : MachineState} (hA : At2H k m 24 [] c7 (Inv7 m) g st) :
    ∃ g', At2H k m 24 [] c8 (Inv8 m) g' st ∧ iR g' = iR g := by
  obtain ⟨⟨hK, hC, hWR, hRl⟩, h37, hne⟩ := id hA.p
  have hx : (at8 (.var 30)).eval (c7.envAt k g st.data) = vp m + BitVec.ofNat 64 (8 * iW g) := by
    simp only [at8, ev_bin, ev_var, ev_lit, vars_envAt, BinOp.apply, low_W64, ext_W64]
    rw [hK.2.2.2, rec_addr]
  have hv : carveG c7 c8 39 (at8 (.var 30)) (c7.envAt k g st.data) 39 = vp m + BitVec.ofNat 64 (8 * iW g) :=
    (At2H.g'_eq (v := at8 (.var 30)) (by decide +kernel)).trans hx
  have hw := recs_wi (nwL hpre) (i := iW g) (c := 1) (by omega) (by omega) (by omega)
  exact ⟨_, At2H.carveH hA 39 8 0 (at8 (.var 30)) (B := c8) (P' := Inv8 m) ok78 (y := (vp m, 8 * vlen m))
    (by rw [H_heap hpre rfl hK]; rfl) (by rw [hv]; exact hw) (by auto_vc [Inv8, Inv7, Inv4, Keep, iR, iW, hx]),
    by auto_vc [iR]⟩

omit [XHost] [AllocModel] in
/-- The store's cells: the pushes' slots, `v[w]` (and the length word). -/
theorem cells8 {g : Nat → BitVec 64} {w : Nat} (h5 : g 5 = hdrOf m) (h39 : g 39 = vp m + BitVec.ofNat 64 (8 * w)) :
    (∀ c ∈ (fb m 24, 24) :: cellsOf c8 g [(2, 0, 8)], c ∈ [(W m, 24), recs (vp m) 8 w 1]) ∧
    ∀ c ∈ (fb m 24, 24) :: cellsOf c8 g [(1, 16, 24), (2, 0, 8)],
      c ∈ [(W m, 24), recs (vp m) 8 w 1, (hdrOf m + 16#64, 8)] := by
  have e1 : c8.rs[1]? = some (5, 24) := rfl
  have e2 : c8.rs[2]? = some (39, 8) := rfl
  simp only [cellsOf, List.filterMap_cons, List.filterMap_nil, e1, e2, Option.map_some, List.mem_cons,
    List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, h5, h39, BitVec.add_zero]
  simp [recs, fb, W]

/-- **`v[R]` stored at `v[w]`**, `w` and `R` stepped. -/
theorem step8 (hp : Placed code k) (hpre : PreV m) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2H k m 24 [] c8 (Inv8 m) g st) : Eventually (stepX) (Q2 k m (iR g)) st := by
  obtain ⟨⟨⟨hK, hC, hWR, hRl⟩, h37, hne⟩, h39⟩ := id hA.p
  have hw1 := hC.w1
  have hv := vlen_lt hpre
  have := hpre.le
  have e1 : (g 29 + 1#64).toNat = iR g + 1 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; unfold iR at hRl ⊢; omega
  have e30 : (g 30 + 1#64).toNat = iW g + 1 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; unfold iW iR at *; omega
  have hne' : eqK m (cur m st.data (iW g - 1)).toNat (idx m (iR g)) = false := by rw [idx_eq]; exact hne
  have hc8 := cells8 (hA.fixed.regs .rdi) h39
  refine hA.walk hp w8 (by walk_ret) ?_
  auto_leaves
    ret (auto_retW hA [1]
         have hs := SameOutside.sub (At2H.leafCells hA rfl hm (R := [(1, 16, 24), (2, 0, 8)]) (by decide +kernel))
           hc8.2
         have hst : cur m st'.data (iW g) = cur m m (iR g) := by
           have h := At2H.leafWord hA hm (r := 2) (j := 39) rfl (o := 0) (by decide) (t := .var 37) (by decide +kernel)
           rw [h39, BitVec.add_zero, ev_var, vars_envAt, h37] at h
           exact h
         have hle : vlen m = iR g + 1 := by have h := hc.1; auto_vc [Keep, iR]
         have hk : ∀ j < iW g, cur m st'.data j = cur m st.data j := fun j hj => cur_keep hpre (by omega) hs (by
           simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
           exact ⟨⟨apF hpre (by omega), nwW hpre⟩, ⟨recs_ap (nwB hpre) (a := 1) (b := 1) (by omega) (by omega)
             (by omega), nwI hpre (by omega)⟩, apH hpre (by omega), (nwH hpre).1⟩)
         have ho := Kp_store hC hRl hne' hk hst
         rw [show iR g + 1 = vlen m by omega, L, lst_drop_self, show CovModel.dedupFrom (eqK m) _ [] = [] from rfl,
           List.append_nil] at ho
         refine .inl ⟨h1, h2, retW hpre (SameOutside.cells (hC.wr.mono fun _ ⟨c, hc, h⟩ =>
           ⟨c, List.mem_append_left _ hc, h⟩) hs ?_) ?_ ho.symm (by omega) h3⟩
         · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, wrC, List.cons_append,
             List.nil_append, exists_eq_or_imp, exists_eq_left]
           exact ⟨.inl ⟨wi_refl _, nwW hpre⟩, .inr (.inl ⟨recs_wi (nwL hpre) (c := 1) (by omega) (by omega)
             (by omega), nwL hpre⟩), .inr (.inr ⟨wi_refl _, (nwH hpre).1⟩)⟩
         · have h := At2H.leafWord hA hm (r := 1) (j := 5) rfl (o := 16) (by decide)
             (t := .bin .add .W64 (.var 30) (.lit 1)) (by decide +kernel)
           have h5 : g 5 = hdrOf m := hA.fixed.regs .rdi
           rw [h5, ev_bin, ev_var, ev_lit, vars_envAt, ap_add] at h
           refine h.trans (BitVec.eq_of_toNat_eq ?_)
           rw [e30, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
    cut (auto_toH hA c4 (Inv4 m) [Inv4, Keep, iR, iW]
           pre (have hs := SameOutside.sub (At2H.leafCells hA rfl hm (R := [(2, 0, 8)]) (by decide +kernel)) hc8.1
                have hst : cur m st'.data (iW g) = cur m m (iR g) := by
                  have h := At2H.leafWord hA hm (r := 2) (j := 39) rfl (o := 0) (by decide) (t := .var 37)
                    (by decide +kernel)
                  rw [h39, BitVec.add_zero, ev_var, vars_envAt, h37] at h
                  exact h
                have hgt : iR g + 1 < vlen m := by have h := hc.1; auto_vc [Keep, iR])
         · rw [e1, e30]; exact hC.store hpre hWR hRl hne' hs hst
         case el => exact fun _ h => absurd h List.not_mem_nil)

end

end

end X86.Auto.DedupBy
