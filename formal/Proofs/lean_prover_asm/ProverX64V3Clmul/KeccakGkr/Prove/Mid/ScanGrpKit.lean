module

public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.ScanState
public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.ScanReplace
public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.ScanWalksG
public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.Away
public import ProverX64V3Clmul.KeccakGkr.Prove.Callees

/-!
# `Witness::prove`'s groups: the kit (x86-64)

The groups' loops (`c616` to `c673`, `ScanCuts`), table `k`'s slots cut into groups of
`grpSize` (`ScanModel`), each pushed on the groups' `Vec` (`24` bytes an entry: the table, the
slice's pointer and length; region `8` of the push's cut, a block of the run's groups' buffer).

- the code's size: `gsize_eval` (`2^63 >>> clz n` is `2^log2 n`), `grpAt_toNat` (the entry's
  address);
- `grp_edge`: a leaf at a push's cut (`c605`, `c673`), the entry fresh (`Fresh2`) and its alias.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region)
open ProverAsm.Model.KeccakGkr (grpSize shr_clz_eq)

/-! ## The code's arithmetic -/

public section

variable [Kraken.Labels]

omit [Kraken.Labels] in
theorem clz_le63 {x : BitVec 64} (hx : x ≠ 0) : x.clz.toNat ≤ 63 := by
  have h := BitVec.clz_lt_iff_ne_zero.mpr hx
  rw [BitVec.lt_def] at h
  simp only [BitVec.natCast_eq_ofNat, BitVec.toNat_ofNat] at h
  omega

/-- **The code's group size**: `2^63 >>> clz n` is `2^log2 n` for `n ≠ 0` in ghost `71`. -/
theorem gsize_eval {env : Env} {x : BitVec 64} (h : env.vars 71 = x) (hx : x ≠ 0) :
    sizeS.eval env = BitVec.ofNat 64 (2 ^ Nat.log2 x.toNat) := by
  have hc := clz_le63 hx
  have hs : shiftCount .W64 x.clz = x.clz.toNat := by
    unfold shiftCount low shiftMask
    rw [BitVec.toNat_setWidth, show (2 : Nat) ^ Width.W8.bits = 256 from rfl,
      show (0x3f : Nat) = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    omega
  have hx0 : x.toNat ≠ 0 := fun h0 ↦ hx (BitVec.eq_of_toNat_eq (by simpa using h0))
  have hle : 2 ^ Nat.log2 x.toNat ≤ x.toNat := Nat.log2_self_le hx0
  show BinOp.apply .shr .W64 (BitVec.ofNat 64 9223372036854775808)
    (UnOp.apply .clz .W64 (env.vars 71)) = _
  simp only [BinOp.apply, UnOp.apply, low_W64, ext_W64, h, hs]
  apply BitVec.eq_of_toNat_eq
  have hlt : 2 ^ Nat.log2 x.toNat < 2 ^ 64 := by have := x.isLt; omega
  rw [BitVec.toNat_ofNat (2 ^ Nat.log2 x.toNat), Nat.mod_eq_of_lt hlt]
  exact shr_clz_eq hx

omit [Kraken.Labels] in
/-- `grpSize` from the code's two branches: the size below `8`, or `8`. -/
theorem grpSize_lt8 {n : Nat} (h : 2 ^ Nat.log2 n < 8) : grpSize n = 2 ^ Nat.log2 n := by
  unfold grpSize; omega

omit [Kraken.Labels] in
theorem grpSize_ge8 {n : Nat} (h : ¬2 ^ Nat.log2 n < 8) : grpSize n = 8 := by
  unfold grpSize; omega

/-- **The pushed group's address** `101 + 24 · 102`, inside the groups' buffer. -/
theorem grpAt_toNat {env : Env} {cap : Nat} (hn : (env.vars 102).toNat < cap)
    (hw : (env.vars 101).toNat + 24 * cap ≤ 2 ^ 64) :
    (grpAt.eval env).toNat = (env.vars 101).toNat + 24 * (env.vars 102).toNat := by
  have h24 : 24 * (env.vars 102).toNat < 2 ^ 64 := by omega
  have e : (Sym.bin .mul .W64 (.bin .add .W64 (.var 102) (.bin .mul .W64 (.var 102) (.lit 2)))
      (.lit 8)).eval env = BitVec.ofNat 64 (24 * (env.vars 102).toNat) := by
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_ofNat, Width.bits, Nat.reduceMod,
      Nat.reducePow]
    have h1 : (env.vars 102).toNat * 2 < 18446744073709551616 := by omega
    have h2 : (env.vars 102).toNat + (env.vars 102).toNat * 2 < 18446744073709551616 := by omega
    have h3 : ((env.vars 102).toNat + (env.vars 102).toNat * 2) * 8 < 18446744073709551616 := by
      omega
    have h4 : 24 * (env.vars 102).toNat < 18446744073709551616 := by omega
    rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt h3, Nat.mod_eq_of_lt h4]
    omega
  show (BinOp.apply .add .W64 (env.vars 101) (Sym.eval env (.bin .mul .W64
    (.bin .add .W64 (.var 102) (.bin .mul .W64 (.var 102) (.lit 2))) (.lit 8)))).toNat = _
  rw [e]
  simp only [BinOp.apply, low_W64, ext_W64]
  exact toNat_add_ofNat _ _ (by omega)

theorem grpAt_congr {env env' : Env} (h1 : env.vars 101 = env'.vars 101)
    (h2 : env.vars 102 = env'.vars 102) : grpAt.eval env = grpAt.eval env' := by
  simp only [grpAt, Sym.eval, h1, h2]

omit [Kraken.Labels] in
theorem rs0_lt21 : ∀ q ∈ rs0, q.1 < 21 := by decide

end

/-! ## A leaf at a push's cut -/

public section

variable [Host] {k : Nat} {c : Call}

/-- **A leaf at a group's push** (`c605`, `c673`) from a cut over the entry's regions: the entry
(region `8`, `101 + 24 · 102`) in the groups' buffer, a block of the run, with room; `edge_stepX`
with the entry fresh and its alias. -/
theorem grp_edge (he : Entry c) {A B : Cut2} {PA PB : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k c.m0 2008 (Out c) NoH A PA g st (rtRel (RelC c))) (hE : OnEntry A)
    {S : SState} (hm : Match (A.envAt k g st.data) S st'.data)
    (hpc : st'.pc = Host.addrOf (k + B.i)) {σ : List (Nat × Sym)}
    (hW : writesWithin S lim0 = true) (hWm : writesWithin S limMu = true)
    (hok : edgeOkF 18 σ A B 8 S lim0 = true)
    (hcv : (A.dirty ++ lim0).all (covered σ [] A B) = true)
    (hσ : ∀ q ∈ σ, 21 ≤ q.1 ∧ q.1 ≠ 101 ∧ q.1 ≠ 102)
    (h74 : gOf σ (A.envAt k g st.data) 74 = grpAt.eval (A.envAt k g st.data))
    (hBrs : B.rs = rs0 ++ [(74, 24)]) (hBal : B.aliases = [(grpAt, 8, 0)])
    (hBbd : B.bounds = [alignFact 0 16]) (hBborn : B.born = [8])
    {lines : Nat → BitVec 64 × Nat} {bl : List Region} {sp : LeanVM.Protocol.Compile.Sponge}
    {σc : RtState} (hr : RunAt c lines bl sp σc st.data)
    (hblk : (g 101, 24 * (g 100).toNat) ∈ bl) (hroom : (g 102).toNat < (g 100).toNat)
    (hP : Kept st.data.dmem st'.data.dmem →
      SameOutside st.data.dmem st'.data.dmem (InLim (A.envAt k g st.data) limMu) →
      st'.data.df = st.data.df → PB (gOf σ (A.envAt k g st.data)) st'.data) :
    At2 k c.m0 2008 (Out c) NoH B PB (gOf σ (A.envAt k g st.data)) st' (rtRel (RelC c)) := by
  let env := A.envAt k g st.data
  set g' := gOf σ env with hg'
  have hA0 : A.rs[0]? = some (17, 2016) := by rw [hE.rs]; rfl
  have hb0 := region0 hA hA0
  have hg : ∀ j < 21, g' j = g j := fun j hj ↦ gOf_keep fun q hq h ↦ by
    have := (hσ q hq).1; omega
  have h101 : g' 101 = g 101 := gOf_keep fun q hq h ↦ (hσ q hq).2.1 h
  have h102 : g' 102 = g 102 := gOf_keep fun q hq h ↦ (hσ q hq).2.2 h
  -- The entry's address and its bytes, in the groups' buffer.
  have hnw : (g 101).toNat + 24 * (g 100).toNat ≤ 2 ^ 64 := hr.blockNw hblk
  have ha : (g' 74).toNat = (g 101).toNat + 24 * (g 102).toNat := by
    rw [h74]; exact grpAt_toNat (env := env) hroom hnw
  have hbyte : ∀ i < 24, InRange (g 101) (24 * (g 100).toNat) (g' 74 + BitVec.ofNat 64 i) :=
    fun i hi ↦ by
      rw [ProverX64V3Clmul.Runtime.inRange_iff hnw, toNat_add_ofNat _ _ (by omega), ha]
      omega
  have hout : ∀ i < 24, Out c (g' 74 + BitVec.ofNat 64 i) ∨ Unm c.m0 (g' 74 + BitVec.ofNat 64 i) :=
    fun i hi ↦ hr.block_out hblk (hbyte i hi)
  have hreg8 : ∀ r < 8, (B.regions g')[r]? = env.regions[r]? := fun r hr8 ↦ by
    show (B.regions g')[r]? = (A.regions g)[r]?
    rw [Cut.regions_get, Cut.regions_get, hBrs, hE.rs,
      List.getElem?_append_left (by rw [rs0_eq]; simpa using hr8)]
    cases h : rs0[r]? with
    | none => rfl
    | some q => simp only [Option.map_some, hg q.1 (rs0_lt21 q (List.mem_of_getElem? h))]
  have hr8 : (B.regions g')[8]? = some (g' 74, 24) := by
    simp [Cut.regions, hBrs, rs0_eq]
  have hfr : Fresh2 c.m0 st'.data (Out c) B g' 8 := by
    intro r hr8' b n hbn
    have hr8e : r = 8 := by
      by_contra hne
      rw [Cut.regions_get, hBrs, List.getElem?_eq_none (by rw [rs0_eq]; simp; omega)] at hbn
      cases hbn
    subst hr8e
    rw [hr8] at hbn
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbn).symm
    refine ⟨fun i hi ↦ hm.kept_ro hA.wf _ (hr.block_off hblk (hbyte i hi)).2, by unfold NoWrap; omega,
      fun r2 b2 n2 hr2 hb2 _ ↦ ?_, fun hn ↦ absurd (by rw [hBborn]; exact List.mem_singleton_self _) hn,
      fun _ i hi ↦ (hout i hi).imp id fun h ↦ Option.isNone_iff_eq_none.mp h⟩
    have hr2' : r2 < 8 := by
      by_contra hge
      rw [Cut.regions_get, hBrs, List.getElem?_eq_none (by rw [rs0_eq]; simp; omega)] at hb2
      cases hb2
    rw [hreg8 r2 hr2'] at hb2
    have hpos : 0 < n2 := by
      have hmem := List.mem_of_getElem? hb2
      simp only [show env.regions = A.regions g from rfl, Cut.regions, hE.rs, List.mem_map] at hmem
      obtain ⟨q, hq, hqe⟩ := hmem
      rw [← (Prod.mk.inj hqe).2]
      exact rs0_pos q hq
    refine apart_of_bytes (by decide) hpos fun i hi hin ↦ ?_
    obtain ⟨hno, hmap⟩ := regByte he hA hE ⟨r2, b2, n2, hb2, inRange_of_lt _ hi⟩
    obtain ⟨j, hj, hje⟩ := eq_add_of_inRange hin
    rcases hout j hj with h' | h'
    · exact hno (hje ▸ h')
    · exact not_unm_of_isSome hmap (hje ▸ h')
  have hB0 : B.rs[0]? = some (17, 2016) := by rw [hBrs]; rfl
  refine edge_stepX he hA hm hpc hW hok hcv (fun q hq h ↦ by have := (hσ q hq).1; omega) hB0
    hfr (fun q hq ↦ ?_) (bnds := []) hBbd (fun _ h ↦ by cases h) fun hk _ hdf ↦
      hP hk (hm.sameOutside_within hA.wf hWm) hdf
  rw [hBal, List.mem_singleton] at hq
  subst hq
  show grpAt.eval (B.envAt k g' st'.data) = (B.envAt k g' st'.data).base 8 + BitVec.ofInt 64 0
  rw [Env.base_eq (b := g' 74) (n := 24) hr8, show BitVec.ofInt 64 0 = 0#64 from rfl,
    BitVec.add_zero, h74]
  exact grpAt_congr h101 h102

end

/-! ## The groups' facts across a change of memory -/

public section

variable [Kraken.Labels] {c : Call} {g g' : Nat → BitVec 64} {d d' : MachineData}

omit [Kraken.Labels] in
theorem tblBl_sub_grps {t : Nat} (ht : t < 2) : ∀ b ∈ tblBl g t, b ∈ grpsBl g := fun b hb ↦ by
  rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl <;> simp [grpsBl, hb]

omit [Kraken.Labels] in
theorem grpBl_sub_grps : ∀ b ∈ grpBl g, b ∈ grpsBl g := fun b hb ↦ by simp [grpsBl, hb]

omit [Kraken.Labels] in
theorem tblBl_zero : tblBl g 0 = capBl (g 103) (g 104) 8 := rfl

omit [Kraken.Labels] in
theorem tblBl_one : tblBl g 1 = capBl (g 105) (g 106) 8 := rfl

/-- The tables scanned, across a change of memory that keeps the scans' blocks. -/
theorem Prior.keepG (h : Prior c 2 g d) (hag : AgreeBl (grpsBl g) d.dmem d'.dmem) :
    Prior c 2 g d' :=
  h.keep fun _ hj ↦ hag.of_sub (tblBl_sub_grps hj)

/-- **Each table's slots kept**, its block kept. -/
theorem slots_agree (hp : Prior c 2 g d) (hag : AgreeBl (grpsBl g) d.dmem d'.dmem) (t : Nat) :
    AgreeOn d.dmem d'.dmem (slotsBuf g t) (8 * (slotsM c t).length) :=
  slotsAgree (by rw [← tblBl_zero]; exact hag.of_sub (tblBl_sub_grps (by decide)))
    (by rw [← tblBl_one]; exact hag.of_sub (tblBl_sub_grps (by decide)))
    (hp 0 (by decide)).le (hp 1 (by decide)).le t

/-- **The groups done, across a change of memory** that keeps the groups' and the tables' blocks. -/
theorem GrpDone.keep {k j : Nat} {gs : List (Nat × List Nat)} (h : GrpDone c k j gs g d)
    (hp : Prior c 2 g d) (hag : AgreeBl (grpsBl g) d.dmem d'.dmem) : GrpDone c k j gs g d' :=
  ⟨h.le, h.split, groupsAt_keep h.grp h.cap (hag.of_sub grpBl_sub_grps)
    (fun _ _ ↦ slots_agree hp hag _), h.len, h.cap, h.start⟩

/-- **The groups' facts across the function's writes on the call's stack**, missing `mu`. -/
theorem grp_write (he : Entry c) {k j : Nat} {gs : List (Nat × List Nat)}
    (hk : ScanK c (grpsBl g) g d) (hp : Prior c 2 g d) (hgd : GrpDone c k j gs g d)
    (hK : Kept d.dmem d'.dmem) {W : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem W)
    (hW : ∀ p, W p → scratchRet c.m0 c.n p)
    (hmu : AgreeOn d.dmem d'.dmem (BitVec.ofNat 64 (fr c 1560)) (24 * (firstM c).mu.length))
    (hdf : d'.df = false) :
    ScanK c (grpsBl g) g d' ∧ Prior c 2 g d' ∧ GrpDone c k j gs g d' := by
  have hag : AgreeBl (grpsBl g) d.dmem d'.dmem :=
    (hk.run.agree_stack he hs hW).of_sub ex_scanBl
  exact ⟨hk.write he hK hs hW hmu hdf, hp.keepG hag, hgd.keep hp hag⟩

/-- The ghosts the groups' facts read: `ScanK`'s (below `64`), the tables' (`67`, `70`, `103` to
`106`), the groups' (`72`, `100` to `102`). -/
@[expose] def GrpKeep (g g' : Nat → BitVec 64) : Prop :=
  (∀ i < 64, g' i = g i) ∧ ∀ i ∈ [67, 70, 72, 100, 101, 102, 103, 104, 105, 106], g' i = g i

omit [Kraken.Labels] in
theorem grpsBl_congr (e : GrpKeep g g') : grpsBl g' = grpsBl g := by
  have e2 := e.2
  simp only [grpsBl, grpBl, tblBl_congr (fun i hi ↦ e2 i (by simp at hi ⊢; omega)),
    e2 100 (by simp), e2 101 (by simp)]

/-- **The groups' facts with other ghosts**, the same where they read. -/
theorem grp_congr {k j : Nat} {gs : List (Nat × List Nat)} (e : GrpKeep g g')
    (hk : ScanK c (grpsBl g) g d) (hp : Prior c 2 g d) (hgd : GrpDone c k j gs g d) :
    ScanK c (grpsBl g') g' d ∧ Prior c 2 g' d ∧ GrpDone c k j gs g' d := by
  have e2 := e.2
  refine ⟨by rw [grpsBl_congr e]; exact hk.congr e.1,
    hp.congr fun i hi ↦ e2 i (by simp at hi ⊢; omega),
    hgd.congr fun i hi ↦ e2 i (by simp at hi ⊢; omega)⟩

end

end ProverX64V3Clmul.KeccakGkr.Prove
