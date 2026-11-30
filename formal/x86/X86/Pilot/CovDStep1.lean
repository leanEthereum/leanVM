module

public import X86.Pilot.CovDedupKit
public import X86.Pilot.CovSlotKit
public import X86.Pilot.CovStep101

/-!
# `coverage::sorted_firsts`: the dedup's first steps

`db_keep`: a walk's writes missing the claims keep `DB`. `step171`: back from `free` (`n >= 2`) phase one starts at
`r = 1` (`dedup_start`). `step180`: `order[r]` and `order[r - 1]` read, each below `n`; the claims' comparison starts
(197).
-/

namespace X86.Pilot.CovPass

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.Cov X86.Pilot.CovFill X86.Pilot.CovDedup
open X86.Code.F.Coverage_sorted_firsts (code jumps)

@[expose] public section

/-- `order[x]`'s address. -/
theorem ordAt_eq {b y : BitVec 64} {x n : Nat} (hb : b.toNat + n * 8 ≤ 2 ^ 64) (hx : x < n) (hy : y.toNat = x) :
    BinOp.apply .add .W64 b (BinOp.apply .mul .W64 y (BitVec.ofNat 64 8)) = b + BitVec.ofNat 64 (8 * x) := by
  apply BitVec.eq_of_toNat_eq
  rw [add_toNat (by rw [mul8_toNat (by omega)]; omega), mul8_toNat (by omega), hy, toNat_add_ofNat _ _ (by omega)]
  omega

/-- The word before. -/
theorem prev_eq {b : BitVec 64} {r : Nat} (hr : 1 ≤ r) (hb : b.toNat + 8 * r < 2 ^ 64) :
    BinOp.apply .add .W64 (b + BitVec.ofNat 64 (8 * r)) (BitVec.ofNat 64 18446744073709551608) =
      b + BitVec.ofNat 64 (8 * (r - 1)) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [BitVec.toNat_add, toNat_add_ofNat _ _ hb, toNat_add_ofNat _ _ (by omega), lit_toNat (by decide)]
  rw [show b.toNat + 8 * r + 18446744073709551608 = (b.toNat + 8 * (r - 1)) + 2 ^ 64 by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt (by omega)]

section
variable [XHost] [AllocModel] {k : Nat} {m0 : MachineData} {P : (Nat → BitVec 64) → MachineData → Prop}
  {g : Nat → BitVec 64} {st st' : MachineState}

/-- **A walk keeps `DB`**: its writes miss the claims. -/
theorem db_keep {A : Cut2H} (hA : At2H k m0 176 (allocO m0 176 120) A P g st) {S : SState}
    (hm : Match (A.envAt k g st.data) S st'.data) {lim : List (Nat × Nat × Nat)} (hlim : writesWithin S lim = true)
    (hfit : fits A.toCut lim = true) (hnc : (clOf m0).toNat + 64 * nOf m0 ≤ 2 ^ 64)
    (hap : ∀ q ∈ lim, ∀ (b : BitVec 64) (nr : Nat), (A.regions g)[q.1]? = some (b, nr) →
      Apart b nr (clOf m0) (64 * nOf m0)) (hdb : DB m0 g st.data) {g' : Nat → BitVec 64} (e18 : g' 18 = g 18)
    (e19 : g' 19 = g 19) (e20 : g' 20 = g 20) : DB m0 g' st'.data := by
  obtain ⟨hk, hb, hc⟩ := pb_keep hA hm hlim hfit hnc hap hdb.b hdb.keep hdb.cl
  exact ⟨hk, by rw [e18]; exact hb, hc, hdb.n2, hdb.nlt, by rw [e19]; exact hdb.e19, by rw [e20]; exact hdb.e20⟩

/-- **Back from `free`**: phase one at `r = 1`. -/
theorem step171 (hp : Placed code k) (hA : At2H k m0 176 (allocO m0 176 120) c171 (P171 m0) g st) :
    Eventually stepX (fun st' => ∃ g', At2H k m0 176 (allocO m0 176 120) c180 (P180 m0) g' st') st := by
  obtain ⟨hdb, hw⟩ := hA.p
  have hG := geoD hA rfl rfl rfl (by have := hdb.n2; omega) hdb.nlt
  have hH := H_D (k := k) (d := st.data) (c := c171) rfl hA.fixed hdb.nlt
  have h20 : (g 20).toNat = nOf m0 := by rw [hdb.e20]; rfl
  have hn2 := hdb.n2
  have hnlt := hdb.nlt
  have hs := hG.ns
  refine hA.walk hp w171 (by walk_ret) ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨_, hc, _⟩ => ?_, trivial⟩
  · let E := c171.envAt k g st.data
    have he : ∀ j, 18 ≤ j → j ≤ 20 → At2H.g' [(55, ordAt (.lit 1)), (56, .bin .add .W64 (ordAt (.lit 1))
        (.lit 18446744073709551608))] c171 c180 w171.S0 E j = g j := g'_keeps (by rw [id171]; decide)
    have e54 : At2H.g' [(55, ordAt (.lit 1)), (56, .bin .add .W64 (ordAt (.lit 1)) (.lit 18446744073709551608))]
        c171 c180 w171.S0 E 54 = BitVec.ofNat 64 1 := g'_lit (v := .lit 1) id171 rfl
    have h55 : At2H.g' [(55, ordAt (.lit 1)), (56, .bin .add .W64 (ordAt (.lit 1)) (.lit 18446744073709551608))]
        c171 c180 w171.S0 E 55 = g 18 + BitVec.ofNat 64 (8 * 1) := by
      rw [show At2H.g' [(55, ordAt (.lit 1)), (56, .bin .add .W64 (ordAt (.lit 1)) (.lit 18446744073709551608))]
        c171 c180 w171.S0 E 55 = (ordAt (.lit 1)).eval E from g'_lit id171 rfl]
      exact ordAt_eq hs (by omega) (lit_toNat (by decide))
    have h56 : At2H.g' [(55, ordAt (.lit 1)), (56, .bin .add .W64 (ordAt (.lit 1)) (.lit 18446744073709551608))]
        c171 c180 w171.S0 E 56 = g 18 + BitVec.ofNat 64 (8 * (1 - 1)) := by
      rw [show At2H.g' [(55, ordAt (.lit 1)), (56, .bin .add .W64 (ordAt (.lit 1)) (.lit 18446744073709551608))]
        c171 c180 w171.S0 E 56 = (Sym.bin .add .W64 (ordAt (.lit 1)) (.lit 18446744073709551608)).eval E from
        g'_lit id171 rfl, ev_bin, ev_lit]
      have h55' : (ordAt (.lit 1)).eval E = g 18 + BitVec.ofNat 64 (8 * 1) :=
        ordAt_eq hs (by omega) (lit_toNat (by decide))
      rw [h55']
      exact prev_eq (r := 1) (by decide) (by omega)
    have t55 : (At2H.g' [(55, ordAt (.lit 1)), (56, .bin .add .W64 (ordAt (.lit 1)) (.lit 18446744073709551608))]
        c171 c180 w171.S0 E 55).toNat = (g 18).toNat + 8 := by rw [h55, toNat_add_ofNat _ _ (by omega)]
    have t56 : (At2H.g' [(55, ordAt (.lit 1)), (56, .bin .add .W64 (ordAt (.lit 1)) (.lit 18446744073709551608))]
        c171 c180 w171.S0 E 56).toNat = (g 18).toNat := by rw [h56, toNat_add_ofNat _ _ (by omega)]; rfl
    have hdb' := db_keep hA hm limd171 fitd171 hG.nc (fun q hq => by cases hq) hdb (he 18 (by decide) (by decide))
      (he 19 (by decide) (by decide)) (he 20 (by decide) (by decide))
    have hw' := words_keep hA hm limd171 (by omega) (fun q hq => by cases hq) hw
    have hsl := (sorted_facts m0).1
    refine .done _ ⟨_, hA.next (B := c180) (P' := P180 m0) (p := 1) hm hpc okd171
      (hel_two (B := c180) rfl rfl rfl ⟨_, by rw [hH]; rfl, by unfold Within; dsimp only; rw [t55]; omega⟩
        ⟨_, by rw [hH]; rfl, by unfold Within; dsimp only; rw [t56]; omega⟩)
      (pw_two (B := c180) rfl rfl rfl (by unfold Apart; rw [t55, t56]; omega)) (At2H.aliases_of ald171)
      ⟨hdb', ⟨?_, ?_, ?_, ?_⟩⟩⟩
    · rw [he 18 (by decide) (by decide)]; exact hw'
    · rw [e54]; decide
    · rw [e54, lit_toNat (by decide)]; omega
    · rw [e54, lit_toNat (by decide)]
      exact CovModel.dedup_start _ (by omega)
  · have h1 := cnd_nult (x := g 20) (y := BitVec.ofNat 64 2) hc.1
    simp only [iff_true, lit_toNat (show 2 < 2 ^ 64 by decide)] at h1
    omega

/-- **Phase one's reads**: `order[r]`, `order[r - 1]`, then their claims' comparison. -/
theorem step180 (hp : Placed code k) (hA : At2H k m0 176 (allocO m0 176 120) c180 (P180 m0) g st) :
    Eventually stepX (fun st' => ∃ g', At2H k m0 176 (allocO m0 176 120) c197 (P197 m0) g' st' ∧ g' 54 = g 54) st := by
  obtain ⟨hdb, hp1⟩ := hA.p
  have hG := geoD hA rfl rfl rfl (by have := hdb.n2; omega) hdb.nlt
  have hH := H_D (k := k) (d := st.data) (c := c180) rfl hA.fixed hdb.nlt
  obtain ⟨hsl, hslt, hsne⟩ := sorted_facts m0
  have hn2 := hdb.n2
  have hnlt := hdb.nlt
  have hs := hG.ns
  have hnc := hG.nc
  have hr1 := hp1.r1
  have hrn := hp1.rn
  have hN : (g Reg64.rdx.idx).toNat = nOf m0 := by rw [hA.fixed.regs .rdx]; rfl
  have hcl : g Reg64.rsi.idx = clOf m0 := hA.fixed.regs .rsi
  let E := c180.envAt k g st.data
  have hb1 : (c180.regions g)[1]? = some (g 55, 8) := rfl
  have hb2 : (c180.regions g)[2]? = some (g 56, 8) := rfl
  have a55 : g 55 = g 18 + BitVec.ofNat 64 (8 * (g 54).toNat) := by
    have := hA.m.aliases (ordAt (.var 54)) 1 0 rfl
    rw [Env.base_eq (env := E) hb1, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero] at this
    exact this.symm.trans (ordAt_eq hs hrn rfl)
  have a56 : g 56 = g 18 + BitVec.ofNat 64 (8 * ((g 54).toNat - 1)) := by
    have := hA.m.aliases ordPrev 2 0 rfl
    rw [Env.base_eq (env := E) hb2, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero] at this
    rw [← this]
    show BinOp.apply .add .W64 ((ordAt (.var 54)).eval E) _ = _
    rw [show (ordAt (.var 54)).eval E = g 18 + BitVec.ofNat 64 (8 * (g 54).toNat) from ordAt_eq hs hrn rfl]
    exact prev_eq hr1 (by omega)
  have hval : ∀ (r x : Nat) (b : BitVec 64), (c180.regions g)[r]? = some (b, 8) →
      b = g 18 + BitVec.ofNat 64 (8 * x) → x < nOf m0 → E.load r 0 8 = BitVec.ofNat 64 ((sorted m0).getD x 0) := by
    intro r x b hb hbx hx
    have hl := load_eq (m := st.data) (R := c180.regions g) (vars := g)
      (ret := (Host.addrOf (k + c180.ret)).toBitVec) (r := r) (off := 0) hb (hA.wf.mapped r _ _ hb) (by decide)
    rw [BitVec.add_zero, hbx] at hl
    exact hl.trans (hp1.w _ hx)
  have hv1 := hval 1 _ _ hb1 a55 hrn
  have hv2 := hval 2 _ _ hb2 a56 (by omega)
  have ha := hslt _ hrn
  have hb := hslt ((g 54).toNat - 1) (by omega)
  have hab := hsne _ _ hrn (show (g 54).toNat - 1 < nOf m0 by omega) (by omega)
  have hlit : ∀ x, x < nOf m0 → (BitVec.ofNat 64 x).toNat = x := fun x hx => lit_toNat (by omega)
  refine hA.walk hp w180 (by walk_ret) ⟨fun st' ⟨_, hc, _⟩ => ?_, fun st' ⟨_, hc, _⟩ => ?_,
    fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  · have h1 := cnd_nult (x := E.load 1 0 8) (y := g Reg64.rdx.idx) hc.1
    rw [hv1, hlit _ ha, hN] at h1
    simp only [Bool.true_eq_false, iff_false] at h1
    omega
  · have h1 := cnd_nult (x := E.load 2 0 8) (y := g Reg64.rdx.idx) hc.1
    rw [hv2, hlit _ hb, hN] at h1
    simp only [Bool.true_eq_false, iff_false] at h1
    omega
  · have he : ∀ j, 18 ≤ j → j ≤ 20 → At2H.g' σ101 c180 c197 w180.S2 E j = g j :=
      g'_keeps (by unfold σ101 claS; rw [id180]; decide)
    have e54 : At2H.g' σ101 c180 c197 w180.S2 E 54 = g 54 :=
      g'_keeps (lo := 54) (hi := 54) (by unfold σ101 claS; rw [id180]; decide) 54 (by decide) (by decide)
    have hca : (claS 1).eval E = BinOp.apply .add .W64 (clOf m0) (BinOp.apply .shl .W64
        (BitVec.ofNat 64 ((sorted m0).getD (g 54).toNat 0)) (BitVec.ofNat 64 6)) := by
      show BinOp.apply .add .W64 (g Reg64.rsi.idx) (BinOp.apply .shl .W64 (E.load 1 0 8) (BitVec.ofNat 64 6)) = _
      rw [hcl, hv1]
    have hcb : (claS 2).eval E = BinOp.apply .add .W64 (clOf m0) (BinOp.apply .shl .W64
        (BitVec.ofNat 64 ((sorted m0).getD ((g 54).toNat - 1) 0)) (BitVec.ofNat 64 6)) := by
      show BinOp.apply .add .W64 (g Reg64.rsi.idx) (BinOp.apply .shl .W64 (E.load 2 0 8) (BitVec.ofNat 64 6)) = _
      rw [hcl, hv2]
    have e47 : At2H.g' σ101 c180 c197 w180.S2 E 47 = Sym.eval E (.bin .add .W64 (claS 1) (.lit 0)) := g'_lit id180 rfl
    have e48 : At2H.g' σ101 c180 c197 w180.S2 E 48 = Sym.eval E (.bin .add .W64 (claS 2) (.lit 0)) := g'_lit id180 rfl
    have e57 : At2H.g' σ101 c180 c197 w180.S2 E 57 = Sym.eval E (claS 1) := g'_lit id180 rfl
    have e58 : At2H.g' σ101 c180 c197 w180.S2 E 58 = Sym.eval E (claS 2) := g'_lit id180 rfl
    have e59 : At2H.g' σ101 c180 c197 w180.S2 E 59 = BitVec.ofNat 64 0 := g'_lit (v := .lit 0) id180 rfl
    have t47 : (At2H.g' σ101 c180 c197 w180.S2 E 47).toNat =
        (clOf m0).toNat + 64 * (sorted m0).getD (g 54).toNat 0 := by
      rw [e47, ev_bin, ev_lit, add0_eq, hca, cla_toNat hnc ha]
    have t48 : (At2H.g' σ101 c180 c197 w180.S2 E 48).toNat =
        (clOf m0).toNat + 64 * (sorted m0).getD ((g 54).toNat - 1) 0 := by
      rw [e48, ev_bin, ev_lit, add0_eq, hcb, cla_toNat hnc hb]
    have hdb' := db_keep hA hm limd180 fitd180 hnc (fun q hq => by cases hq) hdb (he 18 (by decide) (by decide))
      (he 19 (by decide) (by decide)) (he 20 (by decide) (by decide))
    have hw' := words_keep hA hm limd180 (by omega) (fun q hq => by cases hq) hp1.w
    refine .done _ ⟨_, hA.next (B := c197) (P' := P197 m0) (σ0 := σ101) (p := 1) hm hpc okd180
      (hel_two (B := c197) rfl rfl rfl ⟨_, by rw [hH]; rfl, by unfold Within; dsimp only; rw [t47]; omega⟩
        ⟨_, by rw [hH]; rfl, by unfold Within; dsimp only; rw [t48]; omega⟩)
      (pw_two (B := c197) rfl rfl rfl (by unfold Apart; rw [t47, t48]; omega)) (At2H.aliases_of ald180)
      ⟨hdb', ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩, e54⟩
    · rw [he 18 (by decide) (by decide)]; exact hw'
    · rw [e54]; exact hr1
    · rw [e54]; exact hrn
    · rw [e54]; exact hp1.inv
    · rw [e59]; decide
    · rw [e57, hca, cla_toNat hnc ha, e54]
    · rw [e58, hcb, cla_toNat hnc hb, e54]
    · rw [e59]
      intro s hs'
      exact absurd hs' (Nat.not_lt_zero _)

end

end

end X86.Pilot.CovPass
