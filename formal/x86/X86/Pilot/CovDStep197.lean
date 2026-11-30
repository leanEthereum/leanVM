module

public import X86.Pilot.CovDKit2

/-!
# `coverage::sorted_firsts`: phase one's comparison

`step197`: byte `t` of claims `order[r]` and `order[r - 1]`. Equal: the next byte; after all 64 the claims agree
(`eq_all`): `order[r]` dropped, phase two from `a = r`, `c = r + 1` (210), or at `r + 1 = n` the result `order[..r]`
(238). Differing (`eq_diff`): `order[r]` kept, phase one at `r + 1` (180), or at `r + 1 = n` the whole order (238).
-/

namespace X86.Pilot.CovPass

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.Cov X86.Pilot.CovFill X86.Pilot.CovDedup
open X86.Code.F.Coverage_sorted_firsts (code jumps)

@[expose] public section

/-- Phase two's start. -/
def σ197b : List (Nat × Sym) := [(55, ordAt (.bin .add .W64 (.var 54) (.lit 1))), (56, ordPrev)]

/-- The next byte. -/
def σ197c : List (Nat × Sym) := [(47, .bin .add .W64 (.var 57) (.bin .add .W64 (.var 59) (.lit 1))),
  (48, .bin .add .W64 (.var 58) (.bin .add .W64 (.var 59) (.lit 1)))]

/-- Phase one's next read. -/
def σ197e : List (Nat × Sym) := [(55, ordAt (.bin .add .W64 (.var 54) (.lit 1))),
  (56, .bin .add .W64 (ordAt (.bin .add .W64 (.var 54) (.lit 1))) (.lit 18446744073709551608))]

theorem firsts_eq (m0 : MachineData) : firsts m0 = CovModel.dedup (eqK m0) (sorted m0) := rfl

section
variable [XHost] [AllocModel] {k : Nat} {m0 : MachineData} {P : (Nat → BitVec 64) → MachineData → Prop}
  {g : Nat → BitVec 64} {st : MachineState}

/-- The facts of phase one's comparison. -/
structure F197 (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  db : DB m0 g d
  p1 : Ph1 m0 g d
  t : (g 59).toNat < 64

omit [XHost] [AllocModel] in
theorem one_add (x : BitVec 64) (h : x.toNat + 1 < 2 ^ 64) : (BinOp.apply .add .W64 x (BitVec.ofNat 64 1)).toNat =
    x.toNat + 1 := by
  rw [add_toNat (by rw [lit_toNat (by decide)]; omega), lit_toNat (by decide)]

/-- **The claims agree, `r + 1 = n`**: the result is the order's first `r`. -/
theorem d197a (hA : At2H k m0 176 (allocO m0 176 120) c197 P g st) (hf : F197 m0 g st.data)
    (hr : (g 54).toNat + 1 = nOf m0)
    (heq : eqK m0 ((sorted m0).getD ((g 54).toNat - 1) 0) ((sorted m0).getD (g 54).toNat 0) = true)
    {st1 : MachineState} (hm : Match (c197.envAt k g st.data) w197.S0 st1.data) (hpc : st1.pc = Host.addrOf (k + 238)) :
    ∃ g', At2H k m0 176 (allocO m0 176 120) c238 (P238 m0) g' st1 := by
  have hG := geoD hA rfl rfl rfl (by have := hf.db.n2; omega) hf.db.nlt
  obtain ⟨hsl, -, -⟩ := sorted_facts m0
  have hfr : firsts m0 = (sorted m0).take (g 54).toNat := by
    rw [firsts_eq, hf.p1.inv, CovModel.dedupFrom_step _ _ (by omega), heq, CovModel.iteT rfl,
      CovModel.dedupFrom_nil _ _ (by omega), List.append_nil]
  let E := c197.envAt k g st.data
  have e : ∀ j, 18 ≤ j → j ≤ 19 → At2H.g' σX c197 c238 w197.S0 E j = g j := g'_keeps (by rw [id197a]; decide)
  have e20 : At2H.g' σX c197 c238 w197.S0 E 20 = g 54 := g'_lit (v := .var 54) id197a rfl
  have hdb := db_keep hA hm limd197a fitd197a hG.nc (fun q hq => by cases hq) hf.db (g' := g) rfl rfl rfl
  have hw := words_keep hA hm limd197a (by have := hG.ns; omega) (fun q hq => by cases hq) hf.p1.w
  refine ⟨_, toExit hA rfl hf.db.nlt hm hpc okd197a ald197a (by rw [id197a]; rfl) ⟨⟨hdb.keep, ?_, hdb.cl, hdb.n2, ?_⟩,
    ?_, ?_⟩⟩
  · rw [e 18 (by decide) (by decide)]; exact hdb.b
  · rw [e 19 (by decide) (by decide)]; exact hdb.e19
  · rw [e20, hfr, take_len (by omega)]
  · rw [e 18 (by decide) (by decide), hfr, take_len (by omega)]
    exact take_words (Nat.le_refl _) (fun s hs => hw s (by omega))

/-- **The claims differ, `r + 1 = n`**: the result is the whole order. -/
theorem d197d (hA : At2H k m0 176 (allocO m0 176 120) c197 P g st) (hf : F197 m0 g st.data)
    (hr : (g 54).toNat + 1 = nOf m0)
    (heq : eqK m0 ((sorted m0).getD ((g 54).toNat - 1) 0) ((sorted m0).getD (g 54).toNat 0) = false)
    {st1 : MachineState} (hm : Match (c197.envAt k g st.data) w197.S2 st1.data) (hpc : st1.pc = Host.addrOf (k + 238)) :
    ∃ g', At2H k m0 176 (allocO m0 176 120) c238 (P238 m0) g' st1 := by
  have hG := geoD hA rfl rfl rfl (by have := hf.db.n2; omega) hf.db.nlt
  obtain ⟨hsl, -, -⟩ := sorted_facts m0
  have hfr : firsts m0 = sorted m0 := by
    rw [firsts_eq, hf.p1.inv, CovModel.dedupFrom_step _ _ (by omega), heq, CovModel.iteF (by simp),
      CovModel.dedupFrom_nil _ _ (by omega), ← List.singleton_append, ← List.append_assoc, List.append_nil,
      take_succ (by omega), List.take_of_length_le (by omega)]
  let E := c197.envAt k g st.data
  have e : ∀ j, 18 ≤ j → j ≤ 20 → At2H.g' σX c197 c238 w197.S2 E j = g j := g'_keeps (by rw [id197d]; decide)
  have hdb := db_keep hA hm limd197d fitd197d hG.nc (fun q hq => by cases hq) hf.db (g' := g) rfl rfl rfl
  have hw := words_keep hA hm limd197d (by have := hG.ns; omega) (fun q hq => by cases hq) hf.p1.w
  refine ⟨_, toExit hA rfl hf.db.nlt hm hpc okd197d ald197d (by rw [id197d]; rfl) ⟨⟨hdb.keep, ?_, hdb.cl, hdb.n2, ?_⟩,
    ?_, ?_⟩⟩
  · rw [e 18 (by decide) (by decide)]; exact hdb.b
  · rw [e 19 (by decide) (by decide)]; exact hdb.e19
  · rw [e 20 (by decide) (by decide), hfr, hsl, hdb.e20]; rfl
  · rw [e 18 (by decide) (by decide), hfr, hsl]
    exact hw

/-- **The claims agree, `r + 1 < n`**: phase two from `a = r`, `c = r + 1`. -/
theorem d197b (hA : At2H k m0 176 (allocO m0 176 120) c197 P g st) (hf : F197 m0 g st.data)
    (hr : (g 54).toNat + 1 < nOf m0)
    (heq : eqK m0 ((sorted m0).getD ((g 54).toNat - 1) 0) ((sorted m0).getD (g 54).toNat 0) = true)
    {st1 : MachineState} (hm : Match (c197.envAt k g st.data) w197.S0 st1.data) (hpc : st1.pc = Host.addrOf (k + 210)) :
    ∃ g', At2H k m0 176 (allocO m0 176 120) c210 (P210 m0) g' st1 := by
  have hG := geoD hA rfl rfl rfl (by have := hf.db.n2; omega) hf.db.nlt
  have hH := H_D (k := k) (d := st.data) (c := c197) rfl hA.fixed hf.db.nlt
  obtain ⟨hsl, -, -⟩ := sorted_facts m0
  have hs := hG.ns
  have hr1 := hf.p1.r1
  have hnlt := hf.db.nlt
  let E := c197.envAt k g st.data
  have e : ∀ j, 18 ≤ j → j ≤ 20 → At2H.g' σ197b c197 c210 w197.S0 E j = g j :=
    g'_keeps (by unfold σ197b; rw [id197b]; decide)
  have e54 : At2H.g' σ197b c197 c210 w197.S0 E 54 = g 54 :=
    g'_keeps (lo := 54) (hi := 54) (by unfold σ197b; rw [id197b]; decide) 54 (by decide) (by decide)
  have t60 : (At2H.g' σ197b c197 c210 w197.S0 E 60).toNat = (g 54).toNat + 1 := by
    rw [show At2H.g' σ197b c197 c210 w197.S0 E 60 = BinOp.apply .add .W64 (g 54) (BitVec.ofNat 64 1) from
      g'_lit (v := .bin .add .W64 (.var 54) (.lit 1)) id197b rfl]
    exact one_add _ (by omega)
  have h55 : At2H.g' σ197b c197 c210 w197.S0 E 55 = g 18 + BitVec.ofNat 64 (8 * ((g 54).toNat + 1)) := by
    rw [show At2H.g' σ197b c197 c210 w197.S0 E 55 = (ordAt (.bin .add .W64 (.var 54) (.lit 1))).eval E from
      g'_lit id197b rfl]
    exact ordAt_eq hs hr (one_add (g 54) (by omega))
  have h56 : At2H.g' σ197b c197 c210 w197.S0 E 56 = g 18 + BitVec.ofNat 64 (8 * ((g 54).toNat - 1)) := by
    rw [show At2H.g' σ197b c197 c210 w197.S0 E 56 = ordPrev.eval E from g'_lit id197b rfl]
    show BinOp.apply .add .W64 ((ordAt (.var 54)).eval E) _ = _
    rw [show (ordAt (.var 54)).eval E = g 18 + BitVec.ofNat 64 (8 * (g 54).toNat) from ordAt_eq hs (by omega) rfl]
    exact prev_eq hr1 (by omega)
  have t55 : (At2H.g' σ197b c197 c210 w197.S0 E 55).toNat = (g 18).toNat + 8 * ((g 54).toNat + 1) := by
    rw [h55, toNat_add_ofNat _ _ (by omega)]
  have t56 : (At2H.g' σ197b c197 c210 w197.S0 E 56).toNat = (g 18).toNat + 8 * ((g 54).toNat - 1) := by
    rw [h56, toNat_add_ofNat _ _ (by omega)]
  have hdb := db_keep hA hm limd197b fitd197b hG.nc (fun q hq => by cases hq) hf.db (e 18 (by decide) (by decide))
    (e 19 (by decide) (by decide)) (e 20 (by decide) (by decide))
  have hw := words_keep hA hm limd197b (by omega) (fun q hq => by cases hq) hf.p1.w
  refine ⟨_, hA.next (B := c210) (P' := P210 m0) (σ0 := σ197b) (p := 1) hm hpc okd197b
    (hel_two (B := c210) rfl rfl rfl ⟨_, by rw [hH]; rfl, by unfold Within; dsimp only; rw [t55]; omega⟩
      ⟨_, by rw [hH]; rfl, by unfold Within; dsimp only; rw [t56]; omega⟩)
    (pw_two (B := c210) rfl rfl rfl (by unfold Apart; rw [t55, t56]; omega)) (At2H.aliases_of ald197b)
    ⟨hdb, (sorted m0).take (g 54).toNat, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩⟩
  · rw [e54, take_len (by omega)]
  · rw [e54]; exact hr1
  · rw [e54, t60]; omega
  · rw [t60]; exact hr
  · rw [e54, e 18 (by decide) (by decide)]
    exact take_words (Nat.le_refl _) (fun s hs' => hw s (by omega))
  · intro s h1 h2
    rw [e 18 (by decide) (by decide)]
    exact hw s h2
  · intro x hx
    rw [t60, ← take_succ (by omega)]
    exact List.mem_append_left _ hx
  · rw [e54, t60, take_getD (by omega), hf.p1.inv, CovModel.dedupFrom_step _ _ (by omega), heq, CovModel.iteT rfl]

/-- **The claims differ, `r + 1 < n`**: phase one at `r + 1`. -/
theorem d197e (hA : At2H k m0 176 (allocO m0 176 120) c197 P g st) (hf : F197 m0 g st.data)
    (hr : (g 54).toNat + 1 < nOf m0)
    (heq : eqK m0 ((sorted m0).getD ((g 54).toNat - 1) 0) ((sorted m0).getD (g 54).toNat 0) = false)
    {st1 : MachineState} (hm : Match (c197.envAt k g st.data) w197.S3 st1.data) (hpc : st1.pc = Host.addrOf (k + 180)) :
    ∃ g', At2H k m0 176 (allocO m0 176 120) c180 (P180 m0) g' st1 ∧ (g' 54).toNat = (g 54).toNat + 1 := by
  have hG := geoD hA rfl rfl rfl (by have := hf.db.n2; omega) hf.db.nlt
  have hH := H_D (k := k) (d := st.data) (c := c197) rfl hA.fixed hf.db.nlt
  obtain ⟨hsl, -, -⟩ := sorted_facts m0
  have hs := hG.ns
  have hr1 := hf.p1.r1
  have hnlt := hf.db.nlt
  let E := c197.envAt k g st.data
  have e : ∀ j, 18 ≤ j → j ≤ 20 → At2H.g' σ197e c197 c180 w197.S3 E j = g j :=
    g'_keeps (by unfold σ197e; rw [id197e]; decide)
  have t54 : (At2H.g' σ197e c197 c180 w197.S3 E 54).toNat = (g 54).toNat + 1 := by
    rw [show At2H.g' σ197e c197 c180 w197.S3 E 54 = BinOp.apply .add .W64 (g 54) (BitVec.ofNat 64 1) from
      g'_lit (v := .bin .add .W64 (.var 54) (.lit 1)) id197e rfl]
    exact one_add _ (by omega)
  have h55' : (ordAt (.bin .add .W64 (.var 54) (.lit 1))).eval E = g 18 + BitVec.ofNat 64 (8 * ((g 54).toNat + 1)) :=
    ordAt_eq hs hr (one_add (g 54) (by omega))
  have h55 : At2H.g' σ197e c197 c180 w197.S3 E 55 = g 18 + BitVec.ofNat 64 (8 * ((g 54).toNat + 1)) := by
    rw [show At2H.g' σ197e c197 c180 w197.S3 E 55 = (ordAt (.bin .add .W64 (.var 54) (.lit 1))).eval E from
      g'_lit id197e rfl, h55']
  have h56 : At2H.g' σ197e c197 c180 w197.S3 E 56 = g 18 + BitVec.ofNat 64 (8 * ((g 54).toNat + 1 - 1)) := by
    rw [show At2H.g' σ197e c197 c180 w197.S3 E 56 = (Sym.bin .add .W64 (ordAt (.bin .add .W64 (.var 54) (.lit 1)))
      (.lit 18446744073709551608)).eval E from g'_lit id197e rfl, ev_bin, ev_lit, h55']
    exact prev_eq (by omega) (by omega)
  have t55 : (At2H.g' σ197e c197 c180 w197.S3 E 55).toNat = (g 18).toNat + 8 * ((g 54).toNat + 1) := by
    rw [h55, toNat_add_ofNat _ _ (by omega)]
  have t56 : (At2H.g' σ197e c197 c180 w197.S3 E 56).toNat = (g 18).toNat + 8 * (g 54).toNat := by
    rw [h56, toNat_add_ofNat _ _ (by omega)]
    omega
  have hdb := db_keep hA hm limd197e fitd197e hG.nc (fun q hq => by cases hq) hf.db (e 18 (by decide) (by decide))
    (e 19 (by decide) (by decide)) (e 20 (by decide) (by decide))
  have hw := words_keep hA hm limd197e (by omega) (fun q hq => by cases hq) hf.p1.w
  refine ⟨_, hA.next (B := c180) (P' := P180 m0) (σ0 := σ197e) (p := 1) hm hpc okd197e
    (hel_two (B := c180) rfl rfl rfl ⟨_, by rw [hH]; rfl, by unfold Within; dsimp only; rw [t55]; omega⟩
      ⟨_, by rw [hH]; rfl, by unfold Within; dsimp only; rw [t56]; omega⟩)
    (pw_two (B := c180) rfl rfl rfl (by unfold Apart; rw [t55, t56]; omega)) (At2H.aliases_of ald197e)
    ⟨hdb, ⟨?_, ?_, ?_, ?_⟩⟩, t54⟩
  · rw [e 18 (by decide) (by decide)]; exact hw
  · rw [t54]; omega
  · rw [t54]; exact hr
  · rw [t54, Nat.add_sub_cancel, hf.p1.inv, CovModel.dedupFrom_step _ _ (by omega), heq, CovModel.iteF (by simp),
      ← List.singleton_append, ← List.append_assoc, take_succ (by omega)]

/-- **A byte equal**: the next byte. -/
theorem d197c (hA : At2H k m0 176 (allocO m0 176 120) c197 P g st) (hf : F197 m0 g st.data)
    (hc57 : (g 57).toNat = (clOf m0).toNat + 64 * (sorted m0).getD (g 54).toNat 0)
    (hc58 : (g 58).toNat = (clOf m0).toNat + 64 * (sorted m0).getD ((g 54).toNat - 1) 0)
    (hag : ∀ s < (g 59).toNat, keyB m0 ((sorted m0).getD (g 54).toNat 0) s =
      keyB m0 ((sorted m0).getD ((g 54).toNat - 1) 0) s)
    (h4 : keyB m0 ((sorted m0).getD (g 54).toNat 0) (g 59).toNat =
      keyB m0 ((sorted m0).getD ((g 54).toNat - 1) 0) (g 59).toNat) (ht1 : (g 59).toNat + 1 ≠ 64)
    {st1 : MachineState} (hm : Match (c197.envAt k g st.data) w197.S1 st1.data) (hpc : st1.pc = Host.addrOf (k + 197)) :
    ∃ g', At2H k m0 176 (allocO m0 176 120) c197 (P197 m0) g' st1 ∧ g' 54 = g 54 ∧
      (g' 59).toNat = (g 59).toNat + 1 := by
  have hG := geoD hA rfl rfl rfl (by have := hf.db.n2; omega) hf.db.nlt
  have hH := H_D (k := k) (d := st.data) (c := c197) rfl hA.fixed hf.db.nlt
  obtain ⟨hsl, hslt, hsne⟩ := sorted_facts m0
  have hr1 := hf.p1.r1
  have hrn := hf.p1.rn
  have ht := hf.t
  have hnc := hG.nc
  have ha := hslt _ hrn
  have hb := hslt ((g 54).toNat - 1) (by omega)
  have hab := hsne _ _ hrn (show (g 54).toNat - 1 < nOf m0 by omega) (by omega)
  let E := c197.envAt k g st.data
  have e : ∀ j, 18 ≤ j → j ≤ 20 → At2H.g' σ197c c197 c197 w197.S1 E j = g j :=
    g'_keeps (by unfold σ197c; rw [id197c]; decide)
  have e54 : At2H.g' σ197c c197 c197 w197.S1 E 54 = g 54 :=
    g'_keeps (lo := 54) (hi := 54) (by unfold σ197c; rw [id197c]; decide) 54 (by decide) (by decide)
  have e57 : ∀ j, 57 ≤ j → j ≤ 58 → At2H.g' σ197c c197 c197 w197.S1 E j = g j :=
    g'_keeps (by unfold σ197c; rw [id197c]; decide)
  have e59 : At2H.g' σ197c c197 c197 w197.S1 E 59 = BinOp.apply .add .W64 (g 59) (BitVec.ofNat 64 1) :=
    g'_lit (v := .bin .add .W64 (.var 59) (.lit 1)) id197c rfl
  have t59 : (At2H.g' σ197c c197 c197 w197.S1 E 59).toNat = (g 59).toNat + 1 := by
    rw [e59]; exact one_add (g 59) (by omega)
  have t47 : (At2H.g' σ197c c197 c197 w197.S1 E 47).toNat = (g 57).toNat + ((g 59).toNat + 1) := by
    rw [show At2H.g' σ197c c197 c197 w197.S1 E 47 = BinOp.apply .add .W64 (g 57) (BinOp.apply .add .W64 (g 59)
      (BitVec.ofNat 64 1)) from g'_lit (v := .bin .add .W64 (.var 57) (.bin .add .W64 (.var 59) (.lit 1))) id197c rfl,
      add_toNat (by rw [one_add (g 59) (by omega)]; omega), one_add (g 59) (by omega)]
  have t48 : (At2H.g' σ197c c197 c197 w197.S1 E 48).toNat = (g 58).toNat + ((g 59).toNat + 1) := by
    rw [show At2H.g' σ197c c197 c197 w197.S1 E 48 = BinOp.apply .add .W64 (g 58) (BinOp.apply .add .W64 (g 59)
      (BitVec.ofNat 64 1)) from g'_lit (v := .bin .add .W64 (.var 58) (.bin .add .W64 (.var 59) (.lit 1))) id197c rfl,
      add_toNat (by rw [one_add (g 59) (by omega)]; omega), one_add (g 59) (by omega)]
  have hdb := db_keep hA hm limd197c fitd197c hnc (fun q hq => by cases hq) hf.db (e 18 (by decide) (by decide))
    (e 19 (by decide) (by decide)) (e 20 (by decide) (by decide))
  have hw := words_keep hA hm limd197c (by have := hG.ns; omega) (fun q hq => by cases hq) hf.p1.w
  refine ⟨_, hA.next (B := c197) (P' := P197 m0) (σ0 := σ197c) (p := 1) hm hpc okd197c
    (hel_two (B := c197) rfl rfl rfl ⟨_, by rw [hH]; rfl, by unfold Within; dsimp only; rw [t47]; omega⟩
      ⟨_, by rw [hH]; rfl, by unfold Within; dsimp only; rw [t48]; omega⟩)
    (pw_two (B := c197) rfl rfl rfl (by unfold Apart; rw [t47, t48]; omega)) (At2H.aliases_of ald197c)
    ⟨hdb, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩, e54, t59⟩
  · rw [e 18 (by decide) (by decide)]; exact hw
  · rw [e54]; exact hr1
  · rw [e54]; exact hrn
  · rw [e54]; exact hf.p1.inv
  · rw [t59]; omega
  · rw [e57 57 (by decide) (by decide), e54]; exact hc57
  · rw [e57 58 (by decide) (by decide), e54]; exact hc58
  · intro s hs'
    rw [t59] at hs'
    rw [e54]
    rcases Nat.lt_or_ge s (g 59).toNat with h | h
    · exact hag s h
    · obtain rfl : s = (g 59).toNat := by omega
      exact h4

/-- **Phase one's comparison**. -/
theorem step197 (hp : Placed code k) (hA : At2H k m0 176 (allocO m0 176 120) c197 (P197 m0) g st) :
    Eventually stepX (fun st' => ∃ g', (At2H k m0 176 (allocO m0 176 120) c197 (P197 m0) g' st' ∧ g' 54 = g 54 ∧
      64 - (g' 59).toNat < 64 - (g 59).toNat) ∨ (At2H k m0 176 (allocO m0 176 120) c180 (P180 m0) g' st' ∧
      (g' 54).toNat = (g 54).toNat + 1) ∨ At2H k m0 176 (allocO m0 176 120) c210 (P210 m0) g' st' ∨
      At2H k m0 176 (allocO m0 176 120) c238 (P238 m0) g' st') st := by
  obtain ⟨hdb, hp1, ht, hc57, hc58, hag⟩ := hA.p
  have hf : F197 m0 g st.data := ⟨hdb, hp1, ht⟩
  have hG := geoD hA rfl rfl rfl (by have := hdb.n2; omega) hdb.nlt
  obtain ⟨hsl, hslt, hsne⟩ := sorted_facts m0
  have hr1 := hp1.r1
  have hrn := hp1.rn
  have hnlt := hdb.nlt
  have hnc := hG.nc
  have ha := hslt _ hrn
  have hb := hslt ((g 54).toNat - 1) (by omega)
  have h20 : (g 20).toNat = nOf m0 := by rw [hdb.e20]; rfl
  let E := c197.envAt k g st.data
  have hb1 : (c197.regions g)[1]? = some (g 47, 1) := rfl
  have hb2 : (c197.regions g)[2]? = some (g 48, 1) := rfl
  have a47 : (g 47).toNat = (clOf m0).toNat + (64 * (sorted m0).getD (g 54).toNat 0 + (g 59).toNat) := by
    have := hA.m.aliases (.bin .add .W64 (.var 57) (.var 59)) 1 0 rfl
    rw [Env.base_eq (env := E) hb1, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero] at this
    rw [← this]
    show (BinOp.apply .add .W64 (g 57) (g 59)).toNat = _
    rw [add_toNat (by omega), hc57]
    omega
  have a48 : (g 48).toNat = (clOf m0).toNat + (64 * (sorted m0).getD ((g 54).toNat - 1) 0 + (g 59).toNat) := by
    have := hA.m.aliases (.bin .add .W64 (.var 58) (.var 59)) 2 0 rfl
    rw [Env.base_eq (env := E) hb2, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero] at this
    rw [← this]
    show (BinOp.apply .add .W64 (g 58) (g 59)).toNat = _
    rw [add_toNat (by omega), hc58]
    omega
  have hbA : E.load 1 0 1 = BitVec.ofNat 64 (keyB m0 ((sorted m0).getD (g 54).toNat 0) (g 59).toNat).toNat :=
    load_byte (d := st.data) (R := c197.regions g) (vars := g) (ret := (Host.addrOf (k + c197.ret)).toBitVec)
      hb1 a47 ht ha hdb.cl
  have hbB : E.load 2 0 1 = BitVec.ofNat 64 (keyB m0 ((sorted m0).getD ((g 54).toNat - 1) 0) (g 59).toNat).toNat :=
    load_byte (d := st.data) (R := c197.regions g) (vars := g) (ret := (Host.addrOf (k + c197.ret)).toBitVec)
      hb2 a48 ht hb hdb.cl
  have beq : ∀ {v : Bool}, CmpOp.apply .eq .W8 (BinOp.apply .merge .W8 ((Sym.reg .rdi).eval E)
      (UnOp.apply .trunc .W8 (E.load 1 0 1))) (E.load 2 0 1) = v →
      decide (keyB m0 ((sorted m0).getD (g 54).toNat 0) (g 59).toNat =
        keyB m0 ((sorted m0).getD ((g 54).toNat - 1) 0) (g 59).toNat) = v := by
    intro v h
    rw [hbA, hbB, beq8'] at h
    exact h
  have h64 : ∀ {v : Bool}, CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (g 59) (BitVec.ofNat 64 1))
      (BitVec.ofNat 64 64) = v → ((g 59).toNat + 1 = 64 ↔ v = true) := by
    intro v h
    rw [← eq_of h, decide_eq_true_iff]
    constructor
    · intro h1
      exact BitVec.eq_of_toNat_eq (by rw [one_add (g 59) (by omega), h1]; rfl)
    · intro h1
      have := congrArg BitVec.toNat h1
      rw [one_add (g 59) (by omega)] at this
      exact this
  have hall : ∀ (h4 : keyB m0 ((sorted m0).getD (g 54).toNat 0) (g 59).toNat =
      keyB m0 ((sorted m0).getD ((g 54).toNat - 1) 0) (g 59).toNat), (g 59).toNat + 1 = 64 →
      eqK m0 ((sorted m0).getD ((g 54).toNat - 1) 0) ((sorted m0).getD (g 54).toNat 0) = true :=
    fun h4 h1 => eq_all fun s hs' => by
      rcases Nat.lt_or_ge s (g 59).toNat with h | h
      · exact (hag s h).symm
      · obtain rfl : s = (g 59).toNat := by omega
        exact h4.symm
  have hr' : ∀ {v : Bool}, (CmpOp.apply .ult .W64 (g 20) (BinOp.apply .add .W64 (g 54) (BitVec.ofNat 64 1)) ||
      CmpOp.apply .eq .W64 (g 20) (BinOp.apply .add .W64 (g 54) (BitVec.ofNat 64 1))) = v →
      (nOf m0 ≤ (g 54).toNat + 1 ↔ v = true) := by
    intro v h
    have := cnd_le h
    rw [h20, one_add (g 54) (by omega)] at this
    exact this
  have hr'' : ∀ {v : Bool}, CmpOp.apply .eq .W64 (g 20) (BinOp.apply .add .W64 (g 54) (BitVec.ofNat 64 1)) = v →
      (nOf m0 = (g 54).toNat + 1 ↔ v = true) := by
    intro v h
    rw [← eq_of h, decide_eq_true_iff]
    constructor
    · intro h1
      exact BitVec.eq_of_toNat_eq (by rw [h20, one_add (g 54) (by omega)]; exact h1)
    · intro h1
      have := congrArg BitVec.toNat h1
      rw [h20, one_add (g 54) (by omega)] at this
      exact this
  refine hA.walk hp w197 (by walk_ret) ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, fun st1 ⟨hm, hc, hpc⟩ => ?_,
    fun st1 ⟨hm, hc, hpc⟩ => ?_, fun st1 ⟨hm, hc, hpc⟩ => ?_, fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · have hle := (hr' hc.1).mpr rfl
    have h2 := (h64 hc.2.1).mpr rfl
    have h4 := beq hc.2.2.1
    simp only [decide_eq_true_eq] at h4
    obtain ⟨g', h⟩ := d197a hA hf (by omega) (hall h4 h2) hm hpc
    exact .done _ ⟨g', .inr (.inr (.inr h))⟩
  · have h2 := (h64 hc.2.1).mpr rfl
    have h4 := beq hc.2.2.1
    simp only [decide_eq_true_eq] at h4
    have hlt : (g 54).toNat + 1 < nOf m0 := by
      have := hr' hc.1
      simp only [Bool.false_eq_true, iff_false] at this
      omega
    obtain ⟨g', h⟩ := d197b hA hf hlt (hall h4 h2) hm hpc
    exact .done _ ⟨g', .inr (.inr (.inl h))⟩
  · have h1 := h64 hc.1
    simp only [Bool.false_eq_true, iff_false] at h1
    have h4 := beq hc.2.1
    simp only [decide_eq_true_eq] at h4
    obtain ⟨g', h, e54, t59⟩ := d197c hA hf hc57 hc58 hag h4 h1 hm hpc
    exact .done _ ⟨g', .inl ⟨h, e54, by rw [t59]; omega⟩⟩
  · have h1 := (hr'' hc.1).mpr rfl
    have h4 := beq hc.2.1
    simp only [decide_eq_false_iff_not] at h4
    obtain ⟨g', h⟩ := d197d hA hf h1.symm (eq_diff ht fun he => h4 he.symm) hm hpc
    exact .done _ ⟨g', .inr (.inr (.inr h))⟩
  · have h1 := hr'' hc.1
    simp only [Bool.false_eq_true, iff_false] at h1
    have h4 := beq hc.2.1
    simp only [decide_eq_false_iff_not] at h4
    obtain ⟨g', h, t54⟩ := d197e hA hf (by omega) (eq_diff ht fun he => h4 he.symm) hm hpc
    exact .done _ ⟨g', .inr (.inl ⟨h, t54⟩)⟩

end

end

end X86.Pilot.CovPass
