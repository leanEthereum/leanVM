module

public import X86.Auto.DedupByEntry
public meta import X86.Auto.DedupByWalks
public meta import X86.Sym

/-!
# `dedup_by_key`: the first phase's pair and its claims

At the head, the pair `v[w - 1], v[w]` carved as one 16-byte element (`carveA`), both items loaded and checked against
the claims' count (the traps refuted), the two claims placed as the byte loop's elements (`cutB`: records of the
claims' slice, apart since the indices differ: `place2`, `apart2`, shared with the second phase's head).
-/

namespace X86.Auto.DedupBy

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.PushKit X86.Auto.V
  X86.Code.F.Dedup_by_afb84cc7

@[expose] public section

section
variable [XHostV] [AllocModel] {k : Nat} {m : MachineData}

omit [XHostV] [AllocModel] in
theorem cl_eq {g : Nat → BitVec 64} (hK : Keep m g) (x : BitVec 64) : g 18 + x * 64#64 = clA m x.toNat := by
  rw [hK.1]; exact rec_addr _ _ 64

omit [XHostV] in
/-- Two claims placed as a byte loop's elements (regions 2 and 3), inside the claims (heap range 1). -/
theorem place2 (hpre : PreV m) {B : Cut2H} {g' : Nat → BitVec 64} {H : List (BitVec 64 × Nat)} {j1 j2 a b : Nat}
    (hh : B.hregs = [(2, 1), (3, 1)]) (h2 : B.rs[2]? = some (j1, 64)) (h3 : B.rs[3]? = some (j2, 64))
    (hH : H[1]? = some (clOf m, 64 * nOf m)) (e1 : g' j1 = clA m a) (e2 : g' j2 = clA m b) (ha : a < nOf m)
    (hb : b < nOf m) :
    ∀ q ∈ B.hregs, ∀ b n, (B.regions g')[q.1]? = some (b, n) → ∃ x, H[q.2]? = some x ∧ Within b n x.1 x.2 :=
  hregs_two hh h2 h3 hH (by rw [e1]; exact recs_wi (nwC hpre) (c := 1) (by omega) (by omega) (by omega))
    (by rw [e2]; exact recs_wi (nwC hpre) (c := 1) (by omega) (by omega) (by omega))

omit [XHostV] in
/-- The two claims apart. -/
theorem apart2 (hpre : PreV m) {B : Cut2H} {g' : Nat → BitVec 64} {j1 j2 a b : Nat} (h2 : B.rs[2]? = some (j1, 64))
    (h3 : B.rs[3]? = some (j2, 64)) (hl : B.rs.length = 4) (e1 : g' j1 = clA m a) (e2 : g' j2 = clA m b)
    (ha : a < nOf m) (hb : b < nOf m) (hne : a ≠ b) :
    ∀ b1 n1 b2 n2, (B.regions g')[B.rs.length - 2]? = some (b1, n1) →
      (B.regions g')[B.rs.length - 1]? = some (b2, n2) → Apart b1 n1 b2 n2 :=
  ap_two (by rw [hl]; exact h2) (by rw [hl]; exact h3) (by
    rw [e1, e2]; exact recs_apart (nwC hpre) (a := 1) (b := 1) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega))

/-- **The pair `v[w - 1], v[w]` carved** at the head, one 16-byte element. -/
theorem carveA (hpre : PreV m) {g : Nat → BitVec 64} {st : MachineState} (hA : At2H k m 24 [] c1 (Inv1 m) g st) :
    ∃ g', At2H k m 24 [] c2 (Inv2 m) g' st ∧ iN g' = iN g := by
  obtain ⟨hK, hC, hph, hlt⟩ := id hA.p
  have hw1 := hC.w1
  have hx : (at8m (.var 22)).eval (c1.envAt k g st.data) = vp m + BitVec.ofNat 64 (8 * (iN g - 1)) := by
    simp only [at8m, at8, ev_bin, ev_var, ev_lit, vars_envAt, BinOp.apply, low_W64, ext_W64]
    have hw1' : 1 ≤ (g 22).toNat := hw1
    rw [hK.2.2.2, rec_addr, show 8 * (g 22).toNat = 8 * (iN g - 1) + 8 by unfold iN; omega, BitVec.ofNat_add,
      ← BitVec.add_assoc, BitVec.add_sub_cancel]
  have hv : carveG c1 c2 23 (at8m (.var 22)) (c1.envAt k g st.data) 23 =
      vp m + BitVec.ofNat 64 (8 * (iN g - 1)) := (At2H.g'_eq (v := at8m (.var 22)) (by decide +kernel)).trans hx
  have hw : Within (vp m + BitVec.ofNat 64 (8 * (iN g - 1))) 16 (vp m) (8 * vlen m) :=
    recs_wi (nwL hpre) (i := iN g - 1) (c := 2) (by omega) (by omega) (by omega)
  refine ⟨_, At2H.carveH hA 23 16 0 (at8m (.var 22)) (B := c2) (P' := Inv2 m) ok12 (y := (vp m, 8 * vlen m))
    (by rw [H_heap hpre rfl hK]; rfl) (by rw [hv]; exact hw) (by auto_vc [Inv2, Inv1, Keep, iN, hx]), by auto_vc [iN]⟩

/-- The pair's items and the claims' addresses at `c2`. -/
structure Facts2 (m : MachineData) (g : Nat → BitVec 64) (st : MachineState) : Prop where
  l8 : (Sym.load 2 8 8).eval (c2.envAt k g st.data) = cur m st.data (iN g)
  l0 : (Sym.load 2 0 8).eval (c2.envAt k g st.data) = cur m st.data (iN g - 1)
  a : (cur m m (iN g)).toNat < nOf m
  b : (cur m m (iN g - 1)).toNat < nOf m
  e27 : edgeG [] c2 c3 w2.S2 (c2.envAt k g st.data) 27 = clA m (cur m m (iN g)).toNat
  e28 : edgeG [] c2 c3 w2.S2 (c2.envAt k g st.data) 28 = clA m (cur m m (iN g - 1)).toNat

theorem facts2 (hpre : PreV m) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2H k m 24 [] c2 (Inv2 m) g st) : Facts2 (k := k) m g st := by
  obtain ⟨⟨hK, hC, hph, hlt⟩, hv⟩ := id hA.p
  have hw1 := hC.w1
  have hM : Mapped st.data.dmem (g 23) 16 := hA.wf.mapped 2 _ _ rfl
  have hl8 : (Sym.load 2 8 8).eval (c2.envAt k g st.data) = cur m st.data (iN g) := by
    rw [ev_load (b := g 23) rfl hM (by decide), hv, BitVec.add_assoc, ← BitVec.ofNat_add,
      show 8 * (iN g - 1) + 8 = 8 * iN g by omega]
    rfl
  have hl0 : (Sym.load 2 0 8).eval (c2.envAt k g st.data) = cur m st.data (iN g - 1) := by
    rw [ev_load (b := g 23) rfl hM (by decide), hv, BitVec.add_zero]
    rfl
  refine ⟨hl8, hl0, by rw [← idx_eq]; exact hpre.lt _ hlt, by rw [← idx_eq]; exact hpre.lt _ (by omega), ?_, ?_⟩
  · auto_vc [hl8]
    rw [cl_eq hK, hph _ hlt]
  · auto_vc [hl0]
    rw [cl_eq hK, hph _ (by omega)]

/-- `stepB`'s cut leaf: the claims placed. -/
theorem cutB (hpre : PreV m) {g : Nat → BitVec 64} {st : MachineState} (hA : At2H k m 24 [] c2 (Inv2 m) g st)
    {cs : List (SBool × Bool)} :
    ∀ st', Leaf.Holds (c2.envAt k g st.data) k ⟨cs, w2.S2, .at c3.i⟩ st' →
      Eventually (stepX) (fun st' => ∃ g', At2H k m 24 [] c3 (Inv3 m) g' st' ∧ iN g' = iN g) st' := by
  obtain ⟨⟨hK, hC, hph, hlt⟩, -⟩ := id hA.p
  have hw1 := hC.w1
  have hF := facts2 hpre hA
  auto_toH2 hA c3 (Inv3 m) [Inv3, Inv1, Keep, iN, clA, hF.l8, hF.l0]
    pre (have hs := At2H.leafFr hA rfl hm (by decide +kernel))
  · exact hC.frame hpre hs
  · exact fun j hj => (cur_fr hpre hs hj).trans (hph j hj)
  · rw [cl_eq hK, hph _ hlt]; rfl
  · rw [cl_eq hK, hph _ (by omega)]; rfl
  · exact place2 hpre rfl rfl rfl (by rw [H_heap hpre rfl hK]; rfl) hF.e27 hF.e28 hF.a hF.b
  · exact apart2 hpre rfl rfl rfl hF.e27 hF.e28 hF.a hF.b (idx_ne hpre hlt (j := iN g - 1) (by omega) (by omega))

/-- **The pair's items checked, their claims placed** as the byte loop's elements. -/
theorem stepB (hp : Placed code k) (hpre : PreV m) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2H k m 24 [] c2 (Inv2 m) g st) :
    Eventually (stepX) (fun st' => ∃ g', At2H k m 24 [] c3 (Inv3 m) g' st' ∧ iN g' = iN g) st := by
  obtain ⟨⟨hK, hC, hph, hlt⟩, -⟩ := id hA.p
  have hw1 := hC.w1
  have hF := facts2 hpre hA
  refine hA.walk hp w2 (by walk_ret) ?_
  auto_leaves
    cut (exact cutB hpre hA)
    trap (auto_no [hF.l8, hF.l0]
          all_goals first
            | exact hc (by rw [hph _ hlt, hK.2.1]; exact hpre.lt _ hlt)
            | exact hc.1 (by rw [hph _ (by omega), hK.2.1]; exact hpre.lt _ (by omega)))

end

end

end X86.Auto.DedupBy
