module

public import X86.Pilot.CovDStep197

/-!
# `coverage::sorted_firsts`: phase two's reads

`step210`: `order[c]` and the last kept `order[a - 1]` read, each below `n` and distinct (the kept ones come from
`order[..c]`, `getD_notin_take`); their claims' comparison starts (228), `order[a]` the slot a move writes.
-/

namespace X86.Pilot.CovPass

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.Cov X86.Pilot.CovFill X86.Pilot.CovDedup
open X86.Code.F.Coverage_sorted_firsts (code jumps)

@[expose] public section

/-- Phase two's new regions. -/
def σ210 : List (Nat × Sym) := [(47, .bin .add .W64 (claS 1) (.lit 0)), (48, .bin .add .W64 (claS 2) (.lit 0)),
  (55, ordAt (.var 54))]

theorem getD_notin_take {l : List Nat} (h : l.Nodup) {c : Nat} (hc : c < l.length) : l.getD c 0 ∉ l.take c := by
  intro hm
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc, Option.getD_some] at hm
  obtain ⟨i, hi, he⟩ := List.getElem_of_mem hm
  rw [List.getElem_take] at he
  rw [List.length_take] at hi
  exact absurd ((h.getElem_inj).mp he) (by omega)

/-- **Three new element regions** inside their heap ranges. -/
theorem hel_three {B : Cut2H} {g' : Nat → BitVec 64} {L : List (BitVec 64 × Nat)} {h1 h2 h3 : Nat}
    (hB : B.hregs = [(1, h1), (2, h2), (3, h3)]) {b1 b2 b3 : BitVec 64} {n1 n2 n3 : Nat}
    (hr1 : (B.regions g')[1]? = some (b1, n1)) (hr2 : (B.regions g')[2]? = some (b2, n2))
    (hr3 : (B.regions g')[3]? = some (b3, n3))
    (hw1 : ∃ x, L[h1]? = some x ∧ Within b1 n1 x.1 x.2) (hw2 : ∃ x, L[h2]? = some x ∧ Within b2 n2 x.1 x.2)
    (hw3 : ∃ x, L[h3]? = some x ∧ Within b3 n3 x.1 x.2) :
    ∀ q ∈ B.hregs, ∀ (b : BitVec 64) (n : Nat), (B.regions g')[q.1]? = some (b, n) →
      ∃ x, L[q.2]? = some x ∧ Within b n x.1 x.2 := by
  intro q hq b n hb
  rw [hB] at hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · rw [hr1, Option.some.injEq, Prod.mk.injEq] at hb; obtain ⟨rfl, rfl⟩ := hb; exact hw1
  · rw [hr2, Option.some.injEq, Prod.mk.injEq] at hb; obtain ⟨rfl, rfl⟩ := hb; exact hw2
  · rw [hr3, Option.some.injEq, Prod.mk.injEq] at hb; obtain ⟨rfl, rfl⟩ := hb; exact hw3

/-- **Three new element regions apart**. -/
theorem pw_three {B : Cut2H} {g' : Nat → BitVec 64} (hlen : B.rs.length = 4) {b1 b2 b3 : BitVec 64} {n1 n2 n3 : Nat}
    (hr1 : (B.regions g')[1]? = some (b1, n1)) (hr2 : (B.regions g')[2]? = some (b2, n2))
    (hr3 : (B.regions g')[3]? = some (b3, n3)) (h12 : Apart b1 n1 b2 n2) (h13 : Apart b1 n1 b3 n3)
    (h23 : Apart b2 n2 b3 n3) :
    ∀ r1 r2 b1' b2' n1' n2', 1 ≤ r1 → 1 ≤ r2 → r1 ≠ r2 → (B.regions g')[r1]? = some (b1', n1') →
      (B.regions g')[r2]? = some (b2', n2') → Apart b1' n1' b2' n2' := by
  intro r1 r2 b1' b2' n1' n2' h1 h2 hne hb1 hb2
  have l1 := lt_of_region hb1
  have l2 := lt_of_region hb2
  rw [hlen] at l1 l2
  have get : ∀ r, 1 ≤ r → r < 4 → ∀ b n, (B.regions g')[r]? = some (b, n) →
      (r = 1 ∧ b = b1 ∧ n = n1) ∨ (r = 2 ∧ b = b2 ∧ n = n2) ∨ (r = 3 ∧ b = b3 ∧ n = n3) := by
    intro r h1 h2 b n hb
    have : r = 1 ∨ r = 2 ∨ r = 3 := by omega
    rcases this with rfl | rfl | rfl
    · rw [hr1, Option.some.injEq, Prod.mk.injEq] at hb; exact .inl ⟨rfl, hb.1.symm, hb.2.symm⟩
    · rw [hr2, Option.some.injEq, Prod.mk.injEq] at hb; exact .inr (.inl ⟨rfl, hb.1.symm, hb.2.symm⟩)
    · rw [hr3, Option.some.injEq, Prod.mk.injEq] at hb; exact .inr (.inr ⟨rfl, hb.1.symm, hb.2.symm⟩)
  unfold Apart at h12 h13 h23 ⊢
  rcases get r1 h1 l1 _ _ hb1 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
  rcases get r2 h2 l2 _ _ hb2 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> omega

section
variable [XHost] [AllocModel] {k : Nat} {m0 : MachineData} {g : Nat → BitVec 64} {st : MachineState}

/-- **Phase two's reads**. -/
theorem step210 (hp : Placed code k) (hA : At2H k m0 176 (allocO m0 176 120) c210 (P210 m0) g st) :
    Eventually stepX (fun st' => ∃ g', At2H k m0 176 (allocO m0 176 120) c228 (P228 m0) g' st' ∧ g' 54 = g 54 ∧
      g' 60 = g 60) st := by
  obtain ⟨hdb, K, hk⟩ := hA.p
  have hG := geoD hA rfl rfl rfl (by have := hdb.n2; omega) hdb.nlt
  have hH := H_D (k := k) (d := st.data) (c := c210) rfl hA.fixed hdb.nlt
  obtain ⟨hsl, hslt, hsne⟩ := sorted_facts m0
  have hnd := CovModel.orderByKey_nodup (leK m0) (nOf m0)
  have hnlt := hdb.nlt
  have hs := hG.ns
  have hnc := hG.nc
  have hsc := hG.sc
  have ha1 := hk.a1
  have hac := hk.ac
  have hcn := hk.cn
  have hN : (g Reg64.rdx.idx).toNat = nOf m0 := by rw [hA.fixed.regs .rdx]; rfl
  have hcl : g Reg64.rsi.idx = clOf m0 := hA.fixed.regs .rsi
  let E := c210.envAt k g st.data
  have hb1 : (c210.regions g)[1]? = some (g 55, 8) := rfl
  have hb2 : (c210.regions g)[2]? = some (g 56, 8) := rfl
  have a55 : g 55 = g 18 + BitVec.ofNat 64 (8 * (g 60).toNat) := by
    have := hA.m.aliases (ordAt (.var 60)) 1 0 rfl
    rw [Env.base_eq (env := E) hb1, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero] at this
    exact this.symm.trans (ordAt_eq hs hcn rfl)
  have a56 : g 56 = g 18 + BitVec.ofNat 64 (8 * ((g 54).toNat - 1)) := by
    have := hA.m.aliases ordPrev 2 0 rfl
    rw [Env.base_eq (env := E) hb2, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero] at this
    rw [← this]
    show BinOp.apply .add .W64 ((ordAt (.var 54)).eval E) _ = _
    rw [show (ordAt (.var 54)).eval E = g 18 + BitVec.ofNat 64 (8 * (g 54).toNat) from ordAt_eq hs (by omega) rfl]
    exact prev_eq ha1 (by omega)
  have hld : ∀ (r : Nat) (b : BitVec 64), (c210.regions g)[r]? = some (b, 8) → E.load r 0 8 = word st.data.dmem b :=
    fun r b hb => by
      have := load_eq (m := st.data) (R := c210.regions g) (vars := g)
        (ret := (Host.addrOf (k + c210.ret)).toBitVec) (r := r) (off := 0) hb (hA.wf.mapped r _ _ hb) (by decide)
      rw [BitVec.add_zero] at this
      exact this
  have hv1 : E.load 1 0 8 = BitVec.ofNat 64 ((sorted m0).getD (g 60).toNat 0) := by
    rw [hld 1 _ hb1, a55]; exact hk.wo _ (Nat.le_refl _) hcn
  have hv2 : E.load 2 0 8 = BitVec.ofNat 64 (K.getD ((g 54).toNat - 1) 0) := by
    rw [hld 2 _ hb2, a56]; exact hk.wk _ (by omega)
  have hlast : K.getD ((g 54).toNat - 1) 0 ∈ (sorted m0).take (g 60).toNat := by
    apply hk.sub
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hk.len]; omega), Option.getD_some]
    exact List.getElem_mem _
  have hx := hslt _ hcn
  have hy : K.getD ((g 54).toNat - 1) 0 < nOf m0 := CovModel.orderByKey_lt _ _ (List.mem_of_mem_take hlast)
  have hxy : (sorted m0).getD (g 60).toNat 0 ≠ K.getD ((g 54).toNat - 1) 0 := fun he =>
    getD_notin_take hnd (by unfold sorted at hsl; omega) (he ▸ hlast)
  have hlit : ∀ x, x < nOf m0 → (BitVec.ofNat 64 x).toNat = x := fun x hx => lit_toNat (by omega)
  refine hA.walk hp w210 (by walk_ret) ⟨fun st' ⟨_, hc, _⟩ => ?_, fun st' ⟨_, hc, _⟩ => ?_,
    fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  · have h1 := cnd_nult (x := E.load 1 0 8) (y := g Reg64.rdx.idx) hc.1
    rw [hv1, hlit _ hx, hN] at h1
    simp only [Bool.true_eq_false, iff_false] at h1
    omega
  · have h1 := cnd_nult (x := E.load 2 0 8) (y := g Reg64.rdx.idx) hc.1
    rw [hv2, hlit _ hy, hN] at h1
    simp only [Bool.true_eq_false, iff_false] at h1
    omega
  · have he : ∀ j, 18 ≤ j → j ≤ 20 → At2H.g' σ210 c210 c228 w210.S2 E j = g j :=
      g'_keeps (by unfold σ210 claS; rw [id210]; decide)
    have e54 : At2H.g' σ210 c210 c228 w210.S2 E 54 = g 54 :=
      g'_keeps (lo := 54) (hi := 54) (by unfold σ210 claS; rw [id210]; decide) 54 (by decide) (by decide)
    have e60 : At2H.g' σ210 c210 c228 w210.S2 E 60 = g 60 :=
      g'_keeps (lo := 60) (hi := 60) (by unfold σ210 claS; rw [id210]; decide) 60 (by decide) (by decide)
    have hca : (claS 1).eval E = BinOp.apply .add .W64 (clOf m0) (BinOp.apply .shl .W64
        (BitVec.ofNat 64 ((sorted m0).getD (g 60).toNat 0)) (BitVec.ofNat 64 6)) := by
      show BinOp.apply .add .W64 (g Reg64.rsi.idx) (BinOp.apply .shl .W64 (E.load 1 0 8) (BitVec.ofNat 64 6)) = _
      rw [hcl, hv1]
    have hcb : (claS 2).eval E = BinOp.apply .add .W64 (clOf m0) (BinOp.apply .shl .W64
        (BitVec.ofNat 64 (K.getD ((g 54).toNat - 1) 0)) (BitVec.ofNat 64 6)) := by
      show BinOp.apply .add .W64 (g Reg64.rsi.idx) (BinOp.apply .shl .W64 (E.load 2 0 8) (BitVec.ofNat 64 6)) = _
      rw [hcl, hv2]
    have t47 : (At2H.g' σ210 c210 c228 w210.S2 E 47).toNat = (clOf m0).toNat + 64 * (sorted m0).getD (g
      60).toNat 0 := by
      rw [show At2H.g' σ210 c210 c228 w210.S2 E 47 = Sym.eval E (.bin .add .W64 (claS 1) (.lit 0)) from g'_lit id210
        rfl,
        ev_bin, ev_lit, add0_eq, hca, cla_toNat hnc hx]
    have t48 : (At2H.g' σ210 c210 c228 w210.S2 E 48).toNat = (clOf m0).toNat + 64 * K.getD ((g 54).toNat - 1) 0 := by
      rw [show At2H.g' σ210 c210 c228 w210.S2 E 48 = Sym.eval E (.bin .add .W64 (claS 2) (.lit 0)) from g'_lit id210
        rfl,
        ev_bin, ev_lit, add0_eq, hcb, cla_toNat hnc hy]
    have h55 : (ordAt (.var 54)).eval E = g 18 + BitVec.ofNat 64 (8 * (g 54).toNat) := ordAt_eq hs (by omega) rfl
    have t55 : (At2H.g' σ210 c210 c228 w210.S2 E 55).toNat = (g 18).toNat + 8 * (g 54).toNat := by
      rw [show At2H.g' σ210 c210 c228 w210.S2 E 55 = (ordAt (.var 54)).eval E from g'_lit id210 rfl, h55,
        toNat_add_ofNat _ _ (by omega)]
    have hkw : ∀ y, word st1.data.dmem y = word st.data.dmem y := fun y =>
      (hm.sameOutside_within hA.wf limd210).word fun i _ ⟨q, hq, _⟩ => by cases hq
    have hdb' := db_keep hA hm limd210 fitd210 hnc (fun q hq => by cases hq) hdb (he 18 (by decide) (by decide))
      (he 19 (by decide) (by decide)) (he 20 (by decide) (by decide))
    have hwk := words_keep hA hm limd210 (by omega) (fun q hq => by cases hq) hk.wk
    refine .done _ ⟨_, hA.next (B := c228) (P' := P228 m0) (σ0 := σ210) (p := 1) hm hpc okd210
      (hel_three (B := c228) rfl rfl rfl rfl ⟨_, by rw [hH]; rfl, by unfold Within; dsimp only; rw [t47]; omega⟩
        ⟨_, by rw [hH]; rfl, by unfold Within; dsimp only; rw [t48]; omega⟩
        ⟨_, by rw [hH]; rfl, by unfold Within; dsimp only; rw [t55]; omega⟩)
      (pw_three (B := c228) rfl rfl rfl rfl (by unfold Apart; rw [t47, t48]; omega)
        (by unfold Apart; rw [t47, t55]; omega) (by unfold Apart; rw [t48, t55]; omega)) (At2H.aliases_of ald210)
      ⟨hdb', K, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩, e54, e60⟩
    · rw [e54]; exact hk.len
    · rw [e54]; exact ha1
    · rw [e54, e60]; exact hac
    · rw [e60]; exact hcn
    · rw [e54, he 18 (by decide) (by decide)]; exact hwk
    · intro s h1 h2
      rw [e60] at h1
      rw [he 18 (by decide) (by decide), hkw]
      exact hk.wo s h1 h2
    · rw [e60]; exact hk.sub
    · rw [e54, e60]; exact hk.inv
    · rw [show At2H.g' σ210 c210 c228 w210.S2 E 64 = BitVec.ofNat 64 0 from g'_lit (v := .lit 0) id210 rfl]; decide
    · rw [show At2H.g' σ210 c210 c228 w210.S2 E 61 = E.load 1 0 8 from g'_lit (v := .load 1 0 8) id210 rfl, hv1,
      hlit _ hx,
        e60]
    · rw [show At2H.g' σ210 c210 c228 w210.S2 E 62 = (claS 1).eval E from g'_lit id210 rfl, hca, cla_toNat hnc hx, e60]
    · rw [show At2H.g' σ210 c210 c228 w210.S2 E 63 = (claS 2).eval E from g'_lit id210 rfl, hcb, cla_toNat hnc hy, e54]
    · rw [show At2H.g' σ210 c210 c228 w210.S2 E 64 = BitVec.ofNat 64 0 from g'_lit (v := .lit 0) id210 rfl]
      intro s hs'
      exact absurd hs' (Nat.not_lt_zero _)

end

end

end X86.Pilot.CovPass
