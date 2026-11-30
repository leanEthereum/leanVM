module

public import X86.Pilot.CovDStep210

/-!
# `coverage::sorted_firsts`: phase two's comparison

`step228`: byte `t` of claims `order[c]` and the last kept. Equal: the next byte; after all 64 (`eq_all`)
`order[c]` dropped, the next `c` (210) or at `c + 1 = n` the kept list the result (238). Differing (`eq_diff`):
`order[a] := order[c]` kept, then the next `c` (210) or the result (238).
-/

namespace X86.Pilot.CovPass

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.Cov X86.Pilot.CovFill X86.Pilot.CovDedup
open X86.Code.F.Coverage_sorted_firsts (code jumps)

@[expose] public section

def σ228a : List (Nat × Sym) := [(55, ordAt (.bin .add .W64 (.var 60) (.lit 1))), (56, ordPrev)]
def σ228c : List (Nat × Sym) := [(47, .bin .add .W64 (.var 62) (.bin .add .W64 (.var 64) (.lit 1))),
  (48, .bin .add .W64 (.var 63) (.bin .add .W64 (.var 64) (.lit 1))), (55, ordAt (.var 54))]
def σ228d : List (Nat × Sym) := [(55, ordAt (.bin .add .W64 (.var 60) (.lit 1))),
  (56, .bin .add .W64 (ordAt (.bin .add .W64 (.var 54) (.lit 1))) (.lit 18446744073709551608))]

theorem getD_app_left {l1 l2 : List Nat} {i : Nat} (h : i < l1.length) : (l1 ++ l2).getD i 0 = l1.getD i 0 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_app_single {l : List Nat} {x : Nat} : (l ++ [x]).getD l.length 0 = x := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
  rfl

section
variable [XHost] [AllocModel] {k : Nat} {m0 : MachineData} {P : (Nat → BitVec 64) → MachineData → Prop}
  {g : Nat → BitVec 64} {st : MachineState}

/-- The facts of phase two's comparison. -/
structure F228 (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) (K : List Nat) : Prop where
  db : DB m0 g d
  p2 : Ph2 m0 g d K
  t : (g 64).toNat < 64
  x : (g 61).toNat = (sorted m0).getD (g 60).toNat 0

omit [XHost] [AllocModel] in
/-- The last kept one is below `n`, and differs from `order[c]`. -/
theorem last_facts {d : MachineData} {K : List Nat} (hk : Ph2 m0 g d K) :
    K.getD ((g 54).toNat - 1) 0 < nOf m0 ∧ (sorted m0).getD (g 60).toNat 0 ≠ K.getD ((g 54).toNat - 1) 0 := by
  obtain ⟨hsl, -, -⟩ := sorted_facts m0
  have hlast : K.getD ((g 54).toNat - 1) 0 ∈ (sorted m0).take (g 60).toNat := by
    apply hk.sub
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hk.len]; have := hk.a1; omega), Option.getD_some]
    exact List.getElem_mem _
  refine ⟨CovModel.orderByKey_lt _ _ (List.mem_of_mem_take hlast), fun he => ?_⟩
  exact getD_notin_take (CovModel.orderByKey_nodup (leK m0) (nOf m0)) (by have := hk.cn; unfold sorted at hsl; omega)
    (he ▸ hlast)

/-- **The claims agree, `c + 1 < n`**: `order[c]` dropped. -/
theorem d228a (hA : At2H k m0 176 (allocO m0 176 120) c228 P g st) {K : List Nat} (hf : F228 m0 g st.data K)
    (hc1 : (g 60).toNat + 1 < nOf m0)
    (heq : eqK m0 (K.getD ((g 54).toNat - 1) 0) ((sorted m0).getD (g 60).toNat 0) = true)
    {st1 : MachineState} (hm : Match (c228.envAt k g st.data) w228.S0 st1.data) (hpc : st1.pc = Host.addrOf (k + 210)) :
    ∃ g', At2H k m0 176 (allocO m0 176 120) c210 (P210 m0) g' st1 ∧ g' 54 = g 54 ∧
      (g' 60).toNat = (g 60).toNat + 1 := by
  have hG := geoD hA rfl rfl rfl (by have := hf.db.n2; omega) hf.db.nlt
  have hH := H_D (k := k) (d := st.data) (c := c228) rfl hA.fixed hf.db.nlt
  have hs := hG.ns
  have hnlt := hf.db.nlt
  have ha1 := hf.p2.a1
  have hac := hf.p2.ac
  let E := c228.envAt k g st.data
  have e : ∀ j, 18 ≤ j → j ≤ 20 → At2H.g' σ228a c228 c210 w228.S0 E j = g j :=
    g'_keeps (by unfold σ228a; rw [id228a]; decide)
  have e54 : At2H.g' σ228a c228 c210 w228.S0 E 54 = g 54 :=
    g'_keeps (lo := 54) (hi := 54) (by unfold σ228a; rw [id228a]; decide) 54 (by decide) (by decide)
  have t60 : (At2H.g' σ228a c228 c210 w228.S0 E 60).toNat = (g 60).toNat + 1 := by
    rw [show At2H.g' σ228a c228 c210 w228.S0 E 60 = BinOp.apply .add .W64 (g 60) (BitVec.ofNat 64 1) from
      g'_lit (v := .bin .add .W64 (.var 60) (.lit 1)) id228a rfl]
    exact one_add (g 60) (by omega)
  have t55 : (At2H.g' σ228a c228 c210 w228.S0 E 55).toNat = (g 18).toNat + 8 * ((g 60).toNat + 1) := by
    rw [show At2H.g' σ228a c228 c210 w228.S0 E 55 = (ordAt (.bin .add .W64 (.var 60) (.lit 1))).eval E from
      g'_lit id228a rfl, show (ordAt (.bin .add .W64 (.var 60) (.lit 1))).eval E =
        g 18 + BitVec.ofNat 64 (8 * ((g 60).toNat + 1)) from ordAt_eq hs hc1 (one_add (g 60) (by omega)),
      toNat_add_ofNat _ _ (by omega)]
  have t56 : (At2H.g' σ228a c228 c210 w228.S0 E 56).toNat = (g 18).toNat + 8 * ((g 54).toNat - 1) := by
    rw [show At2H.g' σ228a c228 c210 w228.S0 E 56 = ordPrev.eval E from g'_lit id228a rfl]
    show (BinOp.apply .add .W64 ((ordAt (.var 54)).eval E) (BitVec.ofNat 64 18446744073709551608)).toNat = _
    rw [show (ordAt (.var 54)).eval E = g 18 + BitVec.ofNat 64 (8 * (g 54).toNat) from ordAt_eq hs (by omega) rfl,
      prev_eq ha1 (by omega), toNat_add_ofNat _ _ (by omega)]
  have hdb := db_keep hA hm limd228a fitd228a hG.nc (fun q hq => by cases hq) hf.db (e 18 (by decide) (by decide))
    (e 19 (by decide) (by decide)) (e 20 (by decide) (by decide))
  have hkw : ∀ y, word st1.data.dmem y = word st.data.dmem y := fun y =>
    (hm.sameOutside_within hA.wf limd228a).word fun i _ ⟨q, hq, _⟩ => by cases hq
  refine ⟨_, hA.next (B := c210) (P' := P210 m0) (σ0 := σ228a) (p := 1) hm hpc okd228a
    (hel_two (B := c210) rfl rfl rfl ⟨_, by rw [hH]; rfl, by unfold Within; dsimp only; rw [t55]; omega⟩
      ⟨_, by rw [hH]; rfl, by unfold Within; dsimp only; rw [t56]; omega⟩)
    (pw_two (B := c210) rfl rfl rfl (by unfold Apart; rw [t55, t56]; omega)) (At2H.aliases_of ald228a)
    ⟨hdb, K, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩, e54, t60⟩
  · rw [e54]; exact hf.p2.len
  · rw [e54]; exact ha1
  · rw [e54, t60]; omega
  · rw [t60]; exact hc1
  · intro s hs'
    rw [e54] at hs'
    rw [e 18 (by decide) (by decide), hkw]
    exact hf.p2.wk s hs'
  · intro s h1 h2
    rw [t60] at h1
    rw [e 18 (by decide) (by decide), hkw]
    exact hf.p2.wo s (by omega) h2
  · intro x hx
    rw [t60, ← take_succ (by have := hf.p2.cn; have := (sorted_facts m0).1; omega)]
    exact List.mem_append_left _ (hf.p2.sub x hx)
  · rw [e54, t60, hf.p2.inv, CovModel.dedupFrom_step _ _ (by have := hf.p2.cn; have := (sorted_facts m0).1; omega),
      heq, CovModel.iteT rfl]

/-- **The claims agree, `c + 1 = n`**: the kept list is the result. -/
theorem d228b (hA : At2H k m0 176 (allocO m0 176 120) c228 P g st) {K : List Nat} (hf : F228 m0 g st.data K)
    (hc1 : (g 60).toNat + 1 = nOf m0)
    (heq : eqK m0 (K.getD ((g 54).toNat - 1) 0) ((sorted m0).getD (g 60).toNat 0) = true)
    {st1 : MachineState} (hm : Match (c228.envAt k g st.data) w228.S0 st1.data) (hpc : st1.pc = Host.addrOf (k + 238)) :
    ∃ g', At2H k m0 176 (allocO m0 176 120) c238 (P238 m0) g' st1 := by
  have hG := geoD hA rfl rfl rfl (by have := hf.db.n2; omega) hf.db.nlt
  obtain ⟨hsl, -, -⟩ := sorted_facts m0
  have hfr : firsts m0 = K := by
    rw [firsts_eq, hf.p2.inv, CovModel.dedupFrom_step _ _ (by omega), heq, CovModel.iteT rfl,
      CovModel.dedupFrom_nil _ _ (by omega), List.append_nil]
  let E := c228.envAt k g st.data
  have e : ∀ j, 18 ≤ j → j ≤ 19 → At2H.g' σX c228 c238 w228.S0 E j = g j := g'_keeps (by rw [id228b]; decide)
  have e20 : At2H.g' σX c228 c238 w228.S0 E 20 = g 54 := g'_lit (v := .var 54) id228b rfl
  have hdb := db_keep hA hm limd228b fitd228b hG.nc (fun q hq => by cases hq) hf.db (g' := g) rfl rfl rfl
  have hw := words_keep hA hm limd228b (by have := hG.ns; have := hf.p2.ac; omega) (fun q hq => by cases hq) hf.p2.wk
  refine ⟨_, toExit hA rfl hf.db.nlt hm hpc okd228b ald228b (by rw [id228b]; rfl) ⟨⟨hdb.keep, ?_, hdb.cl, hdb.n2, ?_⟩,
    ?_, ?_⟩⟩
  · rw [e 18 (by decide) (by decide)]; exact hdb.b
  · rw [e 19 (by decide) (by decide)]; exact hdb.e19
  · rw [e20, hfr, hf.p2.len]
  · rw [e 18 (by decide) (by decide), hfr, hf.p2.len]; exact hw

/-- **A byte equal**: the next byte. -/
theorem d228c (hA : At2H k m0 176 (allocO m0 176 120) c228 P g st) {K : List Nat} (hf : F228 m0 g st.data K)
    (hc62 : (g 62).toNat = (clOf m0).toNat + 64 * (sorted m0).getD (g 60).toNat 0)
    (hc63 : (g 63).toNat = (clOf m0).toNat + 64 * K.getD ((g 54).toNat - 1) 0)
    (hag : ∀ s < (g 64).toNat, keyB m0 ((sorted m0).getD (g 60).toNat 0) s = keyB m0 (K.getD ((g 54).toNat - 1) 0) s)
    (h4 : keyB m0 ((sorted m0).getD (g 60).toNat 0) (g 64).toNat = keyB m0 (K.getD ((g 54).toNat - 1) 0) (g 64).toNat)
    (ht1 : (g 64).toNat + 1 ≠ 64)
    {st1 : MachineState} (hm : Match (c228.envAt k g st.data) w228.S1 st1.data) (hpc : st1.pc = Host.addrOf (k + 228)) :
    ∃ g', At2H k m0 176 (allocO m0 176 120) c228 (P228 m0) g' st1 ∧ g' 54 = g 54 ∧ g' 60 = g 60 ∧
      (g' 64).toNat = (g 64).toNat + 1 := by
  have hG := geoD hA rfl rfl rfl (by have := hf.db.n2; omega) hf.db.nlt
  have hH := H_D (k := k) (d := st.data) (c := c228) rfl hA.fixed hf.db.nlt
  obtain ⟨hsl, hslt, -⟩ := sorted_facts m0
  obtain ⟨hy, hxy⟩ := last_facts hf.p2
  have hcn := hf.p2.cn
  have hac := hf.p2.ac
  have ha1 := hf.p2.a1
  have ht := hf.t
  have hnc := hG.nc
  have hs := hG.ns
  have hsc := hG.sc
  have hx := hslt _ hcn
  let E := c228.envAt k g st.data
  have e : ∀ j, 18 ≤ j → j ≤ 20 → At2H.g' σ228c c228 c228 w228.S1 E j = g j :=
    g'_keeps (by unfold σ228c; rw [id228c]; decide)
  have e54 : ∀ j, 54 ≤ j → j ≤ 54 → At2H.g' σ228c c228 c228 w228.S1 E j = g j :=
    g'_keeps (by unfold σ228c; rw [id228c]; decide)
  have e60 : ∀ j, 60 ≤ j → j ≤ 63 → At2H.g' σ228c c228 c228 w228.S1 E j = g j :=
    g'_keeps (by unfold σ228c; rw [id228c]; decide)
  have t64 : (At2H.g' σ228c c228 c228 w228.S1 E 64).toNat = (g 64).toNat + 1 := by
    rw [show At2H.g' σ228c c228 c228 w228.S1 E 64 = BinOp.apply .add .W64 (g 64) (BitVec.ofNat 64 1) from
      g'_lit (v := .bin .add .W64 (.var 64) (.lit 1)) id228c rfl]
    exact one_add (g 64) (by omega)
  have t47 : (At2H.g' σ228c c228 c228 w228.S1 E 47).toNat = (g 62).toNat + ((g 64).toNat + 1) := by
    rw [show At2H.g' σ228c c228 c228 w228.S1 E 47 = BinOp.apply .add .W64 (g 62) (BinOp.apply .add .W64 (g 64)
      (BitVec.ofNat 64 1)) from g'_lit (v := .bin .add .W64 (.var 62) (.bin .add .W64 (.var 64) (.lit 1))) id228c rfl,
      add_toNat (by rw [one_add (g 64) (by omega)]; omega), one_add (g 64) (by omega)]
  have t48 : (At2H.g' σ228c c228 c228 w228.S1 E 48).toNat = (g 63).toNat + ((g 64).toNat + 1) := by
    rw [show At2H.g' σ228c c228 c228 w228.S1 E 48 = BinOp.apply .add .W64 (g 63) (BinOp.apply .add .W64 (g 64)
      (BitVec.ofNat 64 1)) from g'_lit (v := .bin .add .W64 (.var 63) (.bin .add .W64 (.var 64) (.lit 1))) id228c rfl,
      add_toNat (by rw [one_add (g 64) (by omega)]; omega), one_add (g 64) (by omega)]
  have t55 : (At2H.g' σ228c c228 c228 w228.S1 E 55).toNat = (g 18).toNat + 8 * (g 54).toNat := by
    rw [show At2H.g' σ228c c228 c228 w228.S1 E 55 = (ordAt (.var 54)).eval E from g'_lit id228c rfl,
      show (ordAt (.var 54)).eval E = g 18 + BitVec.ofNat 64 (8 * (g 54).toNat) from ordAt_eq hs (by omega) rfl,
      toNat_add_ofNat _ _ (by omega)]
  have hdb := db_keep hA hm limd228c fitd228c hnc (fun q hq => by cases hq) hf.db (e 18 (by decide) (by decide))
    (e 19 (by decide) (by decide)) (e 20 (by decide) (by decide))
  have hkw : ∀ y, word st1.data.dmem y = word st.data.dmem y := fun y =>
    (hm.sameOutside_within hA.wf limd228c).word fun i _ ⟨q, hq, _⟩ => by cases hq
  refine ⟨_, hA.next (B := c228) (P' := P228 m0) (σ0 := σ228c) (p := 1) hm hpc okd228c
    (hel_three (B := c228) rfl rfl rfl rfl ⟨_, by rw [hH]; rfl, by unfold Within; dsimp only; rw [t47]; omega⟩
      ⟨_, by rw [hH]; rfl, by unfold Within; dsimp only; rw [t48]; omega⟩
      ⟨_, by rw [hH]; rfl, by unfold Within; dsimp only; rw [t55]; omega⟩)
    (pw_three (B := c228) rfl rfl rfl rfl (by unfold Apart; rw [t47, t48]; omega)
      (by unfold Apart; rw [t47, t55]; omega) (by unfold Apart; rw [t48, t55]; omega)) (At2H.aliases_of ald228c)
    ⟨hdb, K, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩, e54 54 (by decide) (by decide),
    e60 60 (by decide) (by decide), t64⟩
  · rw [e54 54 (by decide) (by decide)]; exact hf.p2.len
  · rw [e54 54 (by decide) (by decide)]; exact ha1
  · rw [e54 54 (by decide) (by decide), e60 60 (by decide) (by decide)]; exact hac
  · rw [e60 60 (by decide) (by decide)]; exact hcn
  · intro s hs'
    rw [e54 54 (by decide) (by decide)] at hs'
    rw [e 18 (by decide) (by decide), hkw]
    exact hf.p2.wk s hs'
  · intro s h1 h2
    rw [e60 60 (by decide) (by decide)] at h1
    rw [e 18 (by decide) (by decide), hkw]
    exact hf.p2.wo s h1 h2
  · rw [e60 60 (by decide) (by decide)]; exact hf.p2.sub
  · rw [e54 54 (by decide) (by decide), e60 60 (by decide) (by decide)]; exact hf.p2.inv
  · rw [t64]; omega
  · rw [e60 61 (by decide) (by decide), e60 60 (by decide) (by decide)]; exact hf.x
  · rw [e60 62 (by decide) (by decide), e60 60 (by decide) (by decide)]; exact hc62
  · rw [e60 63 (by decide) (by decide), e54 54 (by decide) (by decide)]; exact hc63
  · intro s hs'
    rw [t64] at hs'
    rw [e60 60 (by decide) (by decide), e54 54 (by decide) (by decide)]
    rcases Nat.lt_or_ge s (g 64).toNat with h | h
    · exact hag s h
    · obtain rfl : s = (g 64).toNat := by omega
      exact h4
/-- What a move writes: `order[a] := order[c]`, the kept list one longer. -/
theorem move_words (hA : At2H k m0 176 (allocO m0 176 120) c228 P g st) {K : List Nat} (hf : F228 m0 g st.data K)
    {S : SState} {st1 : MachineState} (hm : Match (c228.envAt k g st.data) S st1.data)
    (hlim : writesWithin S [(3, 0, 8)] = true) (hfit : fits c228.toCut [(3, 0, 8)] = true)
    (hld : loadSym S.mem 3 0 8 = .var 61) :
    DB m0 g st1.data ∧ Words st1.data (g 18) (K ++ [(sorted m0).getD (g 60).toNat 0]) ((g 54).toNat + 1) ∧
      ∀ s, (g 60).toNat + 1 ≤ s → s < nOf m0 →
        word st1.data.dmem (g 18 + BitVec.ofNat 64 (8 * s)) = BitVec.ofNat 64 ((sorted m0).getD s 0) := by
  have hG := geoD hA rfl rfl rfl (by have := hf.db.n2; omega) hf.db.nlt
  obtain ⟨hsl, hslt, -⟩ := sorted_facts m0
  have hs := hG.ns
  have hsc := hG.sc
  have hac := hf.p2.ac
  have hcn := hf.p2.cn
  have hnlt := hf.db.nlt
  have hb3 : (c228.regions g)[3]? = some (g 55, 8) := rfl
  have a55 : g 55 = g 18 + BitVec.ofNat 64 (8 * (g 54).toNat) := by
    have := hA.m.aliases (ordAt (.var 54)) 3 0 rfl
    rw [Env.base_eq (env := c228.envAt k g st.data) hb3, show BitVec.ofInt 64 0 = 0#64 from rfl,
      BitVec.add_zero] at this
    exact this.symm.trans (ordAt_eq hs (by omega) rfl)
  have t55 : (g 55).toNat = (g 18).toNat + 8 * (g 54).toNat := by rw [a55, toNat_add_ofNat _ _ (by omega)]
  have hreg : ∀ q ∈ [((3 : Nat), (0 : Nat), (8 : Nat))], ∀ (b : BitVec 64) (nr : Nat),
      (c228.regions g)[q.1]? = some (b, nr) → b = g 55 ∧ nr = 8 ∧ q = (3, 0, 8) := by
    intro q hq b nr hb
    obtain rfl := List.mem_singleton.mp hq
    rw [hb3, Option.some.injEq, Prod.mk.injEq] at hb
    exact ⟨hb.1.symm, hb.2.symm, rfl⟩
  have hx : g 61 = BitVec.ofNat 64 ((sorted m0).getD (g 60).toNat 0) :=
    BitVec.eq_of_toNat_eq (by rw [hf.x, lit_toNat (by have := hslt _ hcn; omega)])
  have hwr : word st1.data.dmem (g 55) = g 61 := by rw [leaf_word hm hA.wf hb3 (Nat.le_refl 8), hld]; rfl
  refine ⟨db_keep hA hm hlim hfit hG.nc (fun q hq b nr hb => by
    obtain ⟨rfl, rfl, -⟩ := hreg q hq b nr hb
    unfold Apart
    rw [t55]
    omega) hf.db rfl rfl rfl, fun t ht => ?_, fun t h1 h2 => ?_⟩
  · rcases Nat.lt_or_ge t (g 54).toNat with h | h
    · rw [getD_app_left (by rw [hf.p2.len]; exact h)]
      refine words_keep hA hm hlim (by omega) (fun q hq b nr hb s hs' => ?_) hf.p2.wk t h
      obtain ⟨rfl, rfl, rfl⟩ := hreg q hq b nr hb
      dsimp only
      omega
    · obtain rfl : t = (g 54).toNat := by omega
      rw [← a55, hwr, hx, ← hf.p2.len, getD_app_single]
  · have hy : (g 18 + BitVec.ofNat 64 (8 * t)).toNat = (g 18).toNat + 8 * t := toNat_add_ofNat _ _ (by omega)
    rw [hA.keep_word hm hlim (by unfold NoWrap; omega) fun q hq b nr hb => by
      obtain ⟨rfl, rfl, rfl⟩ := hreg q hq b nr hb
      rw [hy]
      dsimp only
      omega]
    exact hf.p2.wo t (by omega) h2
omit [XHost] [AllocModel] in
theorem dd_move {m0 : MachineData} {K : List Nat} {a c : Nat} (hlen : K.length = a) (hc : c < (sorted m0).length)
    (hinv : CovModel.dedup (eqK m0) (sorted m0) = K ++ CovModel.dedupFrom (eqK m0) (K.getD (a - 1) 0)
      ((sorted m0).drop c)) (heq : eqK m0 (K.getD (a - 1) 0) ((sorted m0).getD c 0) = false) :
    CovModel.dedup (eqK m0) (sorted m0) = (K ++ [(sorted m0).getD c 0]) ++ CovModel.dedupFrom (eqK m0)
      ((K ++ [(sorted m0).getD c 0]).getD (a + 1 - 1) 0) ((sorted m0).drop (c + 1)) := by
  rw [hinv, CovModel.dedupFrom_step _ _ hc, heq, CovModel.iteF (by simp), Nat.add_sub_cancel, ← hlen, getD_app_single,
    List.append_assoc, List.singleton_append]

/-- **The claims differ, `c + 1 < n`**: `order[a] := order[c]`, the next `c`. -/
theorem d228d (hA : At2H k m0 176 (allocO m0 176 120) c228 P g st) {K : List Nat} (hf : F228 m0 g st.data K)
    (hc1 : (g 60).toNat + 1 < nOf m0)
    (heq : eqK m0 (K.getD ((g 54).toNat - 1) 0) ((sorted m0).getD (g 60).toNat 0) = false)
    {st1 : MachineState} (hm : Match (c228.envAt k g st.data) w228.S2 st1.data) (hpc : st1.pc = Host.addrOf (k + 210)) :
    ∃ g', At2H k m0 176 (allocO m0 176 120) c210 (P210 m0) g' st1 ∧ (g' 60).toNat = (g 60).toNat + 1 := by
  have hG := geoD hA rfl rfl rfl (by have := hf.db.n2; omega) hf.db.nlt
  have hH := H_D (k := k) (d := st.data) (c := c228) rfl hA.fixed hf.db.nlt
  obtain ⟨hsl, -, -⟩ := sorted_facts m0
  obtain ⟨hdb', hwk', hwo'⟩ := move_words hA hf hm limd228d fitd228d ld228
  have hs := hG.ns
  have hnlt := hf.db.nlt
  have ha1 := hf.p2.a1
  have hac := hf.p2.ac
  let E := c228.envAt k g st.data
  have e : ∀ j, 18 ≤ j → j ≤ 20 → At2H.g' σ228d c228 c210 w228.S2 E j = g j :=
    g'_keeps (by unfold σ228d; rw [id228d]; decide)
  have t54 : (At2H.g' σ228d c228 c210 w228.S2 E 54).toNat = (g 54).toNat + 1 := by
    rw [show At2H.g' σ228d c228 c210 w228.S2 E 54 = BinOp.apply .add .W64 (g 54) (BitVec.ofNat 64 1) from
      g'_lit (v := .bin .add .W64 (.var 54) (.lit 1)) id228d rfl]
    exact one_add (g 54) (by omega)
  have t60 : (At2H.g' σ228d c228 c210 w228.S2 E 60).toNat = (g 60).toNat + 1 := by
    rw [show At2H.g' σ228d c228 c210 w228.S2 E 60 = BinOp.apply .add .W64 (g 60) (BitVec.ofNat 64 1) from
      g'_lit (v := .bin .add .W64 (.var 60) (.lit 1)) id228d rfl]
    exact one_add (g 60) (by omega)
  have h541 : (ordAt (.bin .add .W64 (.var 54) (.lit 1))).eval E = g 18 + BitVec.ofNat 64 (8 * ((g 54).toNat + 1)) :=
    ordAt_eq hs (by omega) (one_add (g 54) (by omega))
  have t55 : (At2H.g' σ228d c228 c210 w228.S2 E 55).toNat = (g 18).toNat + 8 * ((g 60).toNat + 1) := by
    rw [show At2H.g' σ228d c228 c210 w228.S2 E 55 = (ordAt (.bin .add .W64 (.var 60) (.lit 1))).eval E from
      g'_lit id228d rfl, show (ordAt (.bin .add .W64 (.var 60) (.lit 1))).eval E =
        g 18 + BitVec.ofNat 64 (8 * ((g 60).toNat + 1)) from ordAt_eq hs hc1 (one_add (g 60) (by omega)),
      toNat_add_ofNat _ _ (by omega)]
  have t56 : (At2H.g' σ228d c228 c210 w228.S2 E 56).toNat = (g 18).toNat + 8 * (g 54).toNat := by
    rw [show At2H.g' σ228d c228 c210 w228.S2 E 56 = (Sym.bin .add .W64 (ordAt (.bin .add .W64 (.var 54) (.lit 1)))
      (.lit 18446744073709551608)).eval E from g'_lit id228d rfl, ev_bin, ev_lit, h541,
      prev_eq (by omega) (by omega), toNat_add_ofNat _ _ (by omega)]
    omega
  refine ⟨_, hA.next (B := c210) (P' := P210 m0) (σ0 := σ228d) (p := 1) hm hpc okd228d
    (hel_two (B := c210) rfl rfl rfl ⟨_, by rw [hH]; rfl, by unfold Within; dsimp only; rw [t55]; omega⟩
      ⟨_, by rw [hH]; rfl, by unfold Within; dsimp only; rw [t56]; omega⟩)
    (pw_two (B := c210) rfl rfl rfl (by unfold Apart; rw [t55, t56]; omega)) (At2H.aliases_of ald228d)
    ⟨by have := hdb'; exact ⟨this.keep, by rw [e 18 (by decide) (by decide)]; exact this.b, this.cl, this.n2, this.nlt,
      by rw [e 19 (by decide) (by decide)]; exact this.e19, by rw [e 20 (by decide) (by decide)]; exact this.e20⟩,
      K ++ [(sorted m0).getD (g 60).toNat 0], ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩, t60⟩
  · rw [t54, List.length_append, hf.p2.len]; rfl
  · rw [t54]; omega
  · rw [t54, t60]; omega
  · rw [t60]; exact hc1
  · rw [t54, e 18 (by decide) (by decide)]; exact hwk'
  · intro s h1 h2
    rw [t60] at h1
    rw [e 18 (by decide) (by decide)]
    exact hwo' s h1 h2
  · intro y hy
    rw [t60, ← take_succ (by omega)]
    rcases List.mem_append.mp hy with hy | hy
    · exact List.mem_append_left _ (hf.p2.sub y hy)
    · exact List.mem_append_right _ hy
  · rw [t54, t60]
    exact dd_move hf.p2.len (by omega) hf.p2.inv heq

/-- **The claims differ, `c + 1 = n`**: `order[a] := order[c]`, the kept list the result. -/
theorem d228e (hA : At2H k m0 176 (allocO m0 176 120) c228 P g st) {K : List Nat} (hf : F228 m0 g st.data K)
    (hc1 : (g 60).toNat + 1 = nOf m0)
    (heq : eqK m0 (K.getD ((g 54).toNat - 1) 0) ((sorted m0).getD (g 60).toNat 0) = false)
    {st1 : MachineState} (hm : Match (c228.envAt k g st.data) w228.S2 st1.data) (hpc : st1.pc = Host.addrOf (k + 238)) :
    ∃ g', At2H k m0 176 (allocO m0 176 120) c238 (P238 m0) g' st1 := by
  obtain ⟨hsl, -, -⟩ := sorted_facts m0
  obtain ⟨hdb', hwk', -⟩ := move_words hA hf hm limd228e fitd228e ld228
  have hnlt := hf.db.nlt
  have hfr : firsts m0 = K ++ [(sorted m0).getD (g 60).toNat 0] := by
    rw [firsts_eq, dd_move hf.p2.len (by omega) hf.p2.inv heq, CovModel.dedupFrom_nil _ _ (by omega), List.append_nil]
  let E := c228.envAt k g st.data
  have e : ∀ j, 18 ≤ j → j ≤ 19 → At2H.g' σX c228 c238 w228.S2 E j = g j := g'_keeps (by rw [id228e]; decide)
  have t20 : (At2H.g' σX c228 c238 w228.S2 E 20).toNat = (g 54).toNat + 1 := by
    rw [show At2H.g' σX c228 c238 w228.S2 E 20 = BinOp.apply .add .W64 (g 54) (BitVec.ofNat 64 1) from
      g'_lit (v := .bin .add .W64 (.var 54) (.lit 1)) id228e rfl]
    exact one_add (g 54) (by have := hf.p2.ac; have := hf.p2.cn; omega)
  have hlen : (firsts m0).length = (g 54).toNat + 1 := by rw [hfr, List.length_append, hf.p2.len]; rfl
  refine ⟨_, toExit hA rfl hf.db.nlt hm hpc okd228e ald228e (by rw [id228e]; rfl) ⟨⟨hdb'.keep, ?_, hdb'.cl, hdb'.n2,
    ?_⟩,
    ?_, ?_⟩⟩
  · rw [e 18 (by decide) (by decide)]; exact hdb'.b
  · rw [e 19 (by decide) (by decide)]; exact hdb'.e19
  · rw [t20, hlen]
  · rw [e 18 (by decide) (by decide), hlen, hfr]; exact hwk'

/-- **Phase two's comparison**. -/
theorem step228 (hp : Placed code k) (hA : At2H k m0 176 (allocO m0 176 120) c228 (P228 m0) g st) :
    Eventually stepX (fun st' => ∃ g', (At2H k m0 176 (allocO m0 176 120) c228 (P228 m0) g' st' ∧ g' 60 = g 60 ∧
      64 - (g' 64).toNat < 64 - (g 64).toNat) ∨ (At2H k m0 176 (allocO m0 176 120) c210 (P210 m0) g' st' ∧
      (g' 60).toNat = (g 60).toNat + 1) ∨ At2H k m0 176 (allocO m0 176 120) c238 (P238 m0) g' st') st := by
  obtain ⟨hdb, K, hk, ht, hx61, hc62, hc63, hag⟩ := hA.p
  have hf : F228 m0 g st.data K := ⟨hdb, hk, ht, hx61⟩
  have hG := geoD hA rfl rfl rfl (by have := hdb.n2; omega) hdb.nlt
  obtain ⟨hsl, hslt, -⟩ := sorted_facts m0
  obtain ⟨hy, hxy⟩ := last_facts hk
  have hcn := hk.cn
  have hnlt := hdb.nlt
  have hnc := hG.nc
  have hx := hslt _ hcn
  have h20 : (g 20).toNat = nOf m0 := by rw [hdb.e20]; rfl
  let E := c228.envAt k g st.data
  have hb1 : (c228.regions g)[1]? = some (g 47, 1) := rfl
  have hb2 : (c228.regions g)[2]? = some (g 48, 1) := rfl
  have a47 : (g 47).toNat = (clOf m0).toNat + (64 * (sorted m0).getD (g 60).toNat 0 + (g 64).toNat) := by
    have := hA.m.aliases (.bin .add .W64 (.var 62) (.var 64)) 1 0 rfl
    rw [Env.base_eq (env := E) hb1, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero] at this
    rw [← this]
    show (BinOp.apply .add .W64 (g 62) (g 64)).toNat = _
    rw [add_toNat (by omega), hc62]
    omega
  have a48 : (g 48).toNat = (clOf m0).toNat + (64 * K.getD ((g 54).toNat - 1) 0 + (g 64).toNat) := by
    have := hA.m.aliases (.bin .add .W64 (.var 63) (.var 64)) 2 0 rfl
    rw [Env.base_eq (env := E) hb2, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero] at this
    rw [← this]
    show (BinOp.apply .add .W64 (g 63) (g 64)).toNat = _
    rw [add_toNat (by omega), hc63]
    omega
  have hbA : E.load 1 0 1 = BitVec.ofNat 64 (keyB m0 ((sorted m0).getD (g 60).toNat 0) (g 64).toNat).toNat :=
    load_byte (d := st.data) (R := c228.regions g) (vars := g) (ret := (Host.addrOf (k + c228.ret)).toBitVec)
      hb1 a47 ht hx hdb.cl
  have hbB : E.load 2 0 1 = BitVec.ofNat 64 (keyB m0 (K.getD ((g 54).toNat - 1) 0) (g 64).toNat).toNat :=
    load_byte (d := st.data) (R := c228.regions g) (vars := g) (ret := (Host.addrOf (k + c228.ret)).toBitVec)
      hb2 a48 ht hy hdb.cl
  have beq : ∀ {v : Bool}, CmpOp.apply .eq .W8 (BinOp.apply .merge .W8 ((Sym.reg .r9).eval E)
      (UnOp.apply .trunc .W8 (E.load 1 0 1))) (E.load 2 0 1) = v →
      decide (keyB m0 ((sorted m0).getD (g 60).toNat 0) (g 64).toNat =
        keyB m0 (K.getD ((g 54).toNat - 1) 0) (g 64).toNat) = v := by
    intro v h
    rw [hbA, hbB, beq8'] at h
    exact h
  have h64 : ∀ {v : Bool}, CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (g 64) (BitVec.ofNat 64 1))
      (BitVec.ofNat 64 64) = v → ((g 64).toNat + 1 = 64 ↔ v = true) := by
    intro v h
    rw [← eq_of h, decide_eq_true_iff]
    constructor
    · intro h1
      exact BitVec.eq_of_toNat_eq (by rw [one_add (g 64) (by omega), h1]; rfl)
    · intro h1
      have := congrArg BitVec.toNat h1
      rw [one_add (g 64) (by omega)] at this
      exact this
  have hcc : ∀ {v : Bool}, (!CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (g 60) (BitVec.ofNat 64 1)) (g 20)) = v →
      ((g 60).toNat + 1 = nOf m0 ↔ v = false) := by
    intro v h
    rw [← cnd_neq h]
    constructor
    · intro h1
      exact BitVec.eq_of_toNat_eq (by rw [one_add (g 60) (by omega), h20]; exact h1)
    · intro h1
      have := congrArg BitVec.toNat h1
      rw [one_add (g 60) (by omega), h20] at this
      exact this
  have hall : ∀ (h4 : keyB m0 ((sorted m0).getD (g 60).toNat 0) (g 64).toNat =
      keyB m0 (K.getD ((g 54).toNat - 1) 0) (g 64).toNat), (g 64).toNat + 1 = 64 →
      eqK m0 (K.getD ((g 54).toNat - 1) 0) ((sorted m0).getD (g 60).toNat 0) = true :=
    fun h4 h1 => eq_all fun s hs' => by
      rcases Nat.lt_or_ge s (g 64).toNat with h | h
      · exact (hag s h).symm
      · obtain rfl : s = (g 64).toNat := by omega
        exact h4.symm
  refine hA.walk hp w228 (by walk_ret) ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, fun st1 ⟨hm, hc, hpc⟩ => ?_,
    fun st1 ⟨hm, hc, hpc⟩ => ?_, fun st1 ⟨hm, hc, hpc⟩ => ?_, fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · have h1 := hcc hc.1
    simp only [Bool.true_eq_false, iff_false] at h1
    have h2 := (h64 hc.2.1).mpr rfl
    have h4 := beq hc.2.2.1
    simp only [decide_eq_true_eq] at h4
    obtain ⟨g', h, e54, t60⟩ := d228a hA hf (by omega) (hall h4 h2) hm hpc
    exact .done _ ⟨g', .inr (.inl ⟨h, t60⟩)⟩
  · have h1 := (hcc hc.1).mpr rfl
    have h2 := (h64 hc.2.1).mpr rfl
    have h4 := beq hc.2.2.1
    simp only [decide_eq_true_eq] at h4
    obtain ⟨g', h⟩ := d228b hA hf h1 (hall h4 h2) hm hpc
    exact .done _ ⟨g', .inr (.inr h)⟩
  · have h1 := h64 hc.1
    simp only [Bool.false_eq_true, iff_false] at h1
    have h4 := beq hc.2.1
    simp only [decide_eq_true_eq] at h4
    obtain ⟨g', h, -, e60, t64⟩ := d228c hA hf hc62 hc63 hag h4 h1 hm hpc
    exact .done _ ⟨g', .inl ⟨h, e60, by rw [t64]; omega⟩⟩
  · have h1 := hcc hc.1
    simp only [Bool.true_eq_false, iff_false] at h1
    have h4 := beq hc.2.1
    simp only [decide_eq_false_iff_not] at h4
    obtain ⟨g', h, t60⟩ := d228d hA hf (by omega) (eq_diff ht fun he => h4 he.symm) hm hpc
    exact .done _ ⟨g', .inr (.inl ⟨h, t60⟩)⟩
  · have h1 := (hcc hc.1).mpr rfl
    have h4 := beq hc.2.1
    simp only [decide_eq_false_iff_not] at h4
    obtain ⟨g', h⟩ := d228e hA hf h1 (eq_diff ht fun he => h4 he.symm) hm hpc
    exact .done _ ⟨g', .inr (.inr h)⟩

end

end

end X86.Pilot.CovPass
