module

public import X86.Auto.DedupBySteps1
public meta import X86.Auto.DedupByWalks
public meta import X86.Sym

/-!
# `dedup_by_key`: the first phase's pair and its claims

`stepA`: at the head, the pair `v[w - 1], v[w]` carved as one 16-byte element (`.carve … 16`), both items loaded and
checked against the claims' count (the traps refuted), the two claims placed as the byte loop's elements
(`leafToH2`: inside the claims, apart since the indices differ).
-/

namespace X86.Auto.DedupBy

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.PushKit X86.Auto.V
  X86.Code.F.Dedup_by_afb84cc7

@[expose] public section

section
variable [XHost] [AllocModel] {k : Nat} {m : MachineData}

omit [XHost] [AllocModel] in
theorem slot_val (x y : BitVec 64) : x + y * 8#64 = x + BitVec.ofNat 64 (8 * y.toNat) :=
  congrArg (x + ·) (by bv_omega)

/-- The heap ranges at a cut with the entry's named values. -/
theorem H_heap {c : Cut2H} (hc : c.heap = heapN) {g : Nat → BitVec 64} {d : MachineData} (hK : Keep m g)
    (hpre : PreV m) :
    c.H k g d = [(vp m, 8 * vlen m), (clOf m, 64 * nOf m)] := by
  have hl := vlen_lt hpre
  have hn := hpre.n58
  unfold Cut2H.H heapOf
  rw [hc]
  simp only [heapN, List.map_cons, List.map_nil, ev_var, vars_envAt]
  rw [ev_shl _ _ (by decide)
      (by rw [ev_var, vars_envAt, hK.2.2.1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega),
    ev_shl _ _ (by decide) (by rw [ev_var, vars_envAt, hK.2.1]; show (reg m .rdx).toNat * 2 ^ 6 < 2 ^ 64
                               unfold nOf at hn; omega)]
  rw [ev_var, vars_envAt, ev_var, vars_envAt, hK.2.2.1, hK.2.1, hK.2.2.2, hK.1, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega)]
  unfold nOf
  rw [Nat.mul_comm (vlen m), Nat.mul_comm (reg m Reg64.rdx).toNat]

omit [XHost] in
theorem vp_nw (hpre : PreV m) : (vp m).toNat + 8 * vlen m ≤ 2 ^ 64 := by
  have h : (vp m).toNat + 8 * vcap m ≤ 2 ^ 64 := hpre.sep.nw (vp m, 8 * vcap m) (by simp [own])
  have := hpre.le
  omega

/-- Claim `a`'s address. -/
def clA (m : MachineData) (a : Nat) : BitVec 64 := clOf m + BitVec.ofNat 64 (64 * a)

omit [XHost] [AllocModel] in
theorem cl_eq {g : Nat → BitVec 64} (hK : Keep m g) (x : BitVec 64) : g 18 + x * 64#64 = clA m x.toNat := by
  rw [hK.1, clA]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]
  omega

omit [XHost] in
/-- Two items at different places are different indices (`L m` has no duplicates). -/
theorem idx_ne (hpre : PreV m) {i j : Nat} (hi : i < vlen m) (hj : j < vlen m) (h : i ≠ j) : idx m i ≠ idx m j := by
  have hp := List.pairwise_iff_getElem.mp hpre.nd
  have e : ∀ t (ht : t < (L m).length), (L m)[t] = idx m t := fun t ht => by simp [L]
  rcases Nat.lt_or_gt_of_ne h with hl | hl
  · have := hp i j (by rw [L_length]; exact hi) (by rw [L_length]; exact hj) hl
    rwa [e, e] at this
  · have := hp j i (by rw [L_length]; exact hj) (by rw [L_length]; exact hi) hl
    rw [e, e] at this
    exact fun h' => this h'.symm

omit [XHost] in
/-- Claims of different indices below the count are apart, each inside the claims. -/
theorem cl_ap (hpre : PreV m) {a b : Nat} (ha : a < nOf m) (hb : b < nOf m) (h : a ≠ b) :
    Apart (clA m a) 64 (clA m b) 64 := by
  have hn : (clOf m).toNat + 64 * nOf m ≤ 2 ^ 64 := hpre.sep.nw (clOf m, 64 * nOf m) (by simp [ro])
  unfold Apart clA
  rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]
  omega

omit [XHost] in
theorem cl_wi (hpre : PreV m) {a : Nat} (ha : a < nOf m) : Within (clA m a) 64 (clOf m) (64 * nOf m) := by
  have hn : (clOf m).toNat + 64 * nOf m ≤ 2 ^ 64 := hpre.sep.nw (clOf m, 64 * nOf m) (by simp [ro])
  unfold Within clA
  rw [toNat_add_ofNat _ _ (by omega)]
  omega

/-- The pair carved. -/
def Inv2 (m : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Inv1 m g d ∧ g 23 = vp m + BitVec.ofNat 64 (8 * (iN g - 1))

/-- The first byte loop: the claims of `v[w]` (27) and `v[w - 1]` (28), their first `j` (40) bytes equal. -/
def Inv3 (m : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Inv1 m g d ∧ g 27 = clA m (cur m m (iN g)).toNat ∧ g 28 = clA m (cur m m (iN g - 1)).toNat ∧
    (g 40).toNat < 64 ∧ bytesOf d.dmem (g 27) (g 40).toNat = bytesOf d.dmem (g 28) (g 40).toNat

/-- **The pair `v[w - 1], v[w]` carved** at the head, one 16-byte element. -/
theorem carveA (hpre : PreV m) {g : Nat → BitVec 64} {st : MachineState} (hA : At2H k m 24 [] c1 (Inv1 m) g st) :
    ∃ g', At2H k m 24 [] c2 (Inv2 m) g' st ∧ iN g' = iN g := by
  obtain ⟨hK, hC, hph, hlt⟩ := id hA.p
  have hw1 := hC.w1
  have hx : (at8m (.var 22)).eval (c1.envAt k g st.data) = vp m + BitVec.ofNat 64 (8 * (iN g - 1)) := by
    simp only [at8m, at8, ev_bin, ev_var, ev_lit, vars_envAt, BinOp.apply, low_W64, ext_W64]
    have hw1' : 1 ≤ (g 22).toNat := hw1
    rw [hK.2.2.2, slot_val, show 8 * (g 22).toNat = 8 * (iN g - 1) + 8 by unfold iN; omega, BitVec.ofNat_add,
      ← BitVec.add_assoc, BitVec.add_sub_cancel]
  have hv : carveG c1 c2 23 (at8m (.var 22)) (c1.envAt k g st.data) 23 =
      vp m + BitVec.ofNat 64 (8 * (iN g - 1)) := (At2H.g'_eq (v := at8m (.var 22)) (by decide +kernel)).trans hx
  refine ⟨_, At2H.carveH hA 23 16 0 (at8m (.var 22)) (B := c2) (P' := Inv2 m) ok12 (y := (vp m, 8 * vlen m))
    (by rw [H_heap rfl hK hpre]; rfl) (by
      rw [hv]
      have := vp_nw hpre
      unfold Within
      dsimp only
      rw [toNat_add_ofNat _ _ (by omega)]
      omega) (by auto_vc [Inv2, Inv1, Keep, iN, hx]), by auto_vc [iN]⟩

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
    pre (have hs := At2H.leafFrame hA rfl hm (by decide +kernel))
  · exact hC.frame hpre hs
  · exact fun j hj => (cur_frame' hpre hs hj).trans (hph j hj)
  · rw [cl_eq hK, hph _ hlt]; rfl
  · rw [cl_eq hK, hph _ (by omega)]; rfl
  · exact hregs_two rfl rfl rfl (by rw [H_heap rfl hK hpre]; rfl) (by rw [hF.e27]; exact cl_wi hpre hF.a)
      (by rw [hF.e28]; exact cl_wi hpre hF.b)
  · exact ap_two rfl rfl (by
      rw [hF.e27, hF.e28]
      exact cl_ap hpre hF.a hF.b fun e =>
        idx_ne hpre hlt (j := iN g - 1) (by omega) (by omega) (by rw [idx_eq, idx_eq]; exact e))

/-- **The pair's items checked, their claims placed** as the byte loop's elements. -/
theorem stepB (hp : Placed code k) (hpre : PreV m) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2H k m 24 [] c2 (Inv2 m) g st) :
    Eventually (stepX) (fun st' => ∃ g', At2H k m 24 [] c3 (Inv3 m) g' st' ∧ iN g' = iN g) st := by
  obtain ⟨⟨hK, hC, hph, hlt⟩, -⟩ := id hA.p
  have hw1 := hC.w1
  have hF := facts2 hpre hA
  refine hA.walk hp w2 (by walk_ret) ?_
  auto_leaves
    ret (fail "no return")
    cut (exact cutB hpre hA)
    call (fail "no call")
    trap (auto_no [hF.l8, hF.l0]
          all_goals first
            | exact hc (by rw [hph _ hlt, hK.2.1]; exact hpre.lt _ hlt)
            | exact hc.1 (by rw [hph _ (by omega), hK.2.1]; exact hpre.lt _ (by omega)))

end

end

end X86.Auto.DedupBy
