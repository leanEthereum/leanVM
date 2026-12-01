module

public import X86.Auto.Edge
public import X86.Cfg.Sim2HeapAdd
public import X86.Cfg.Sim2HeapBridge
public import X86.Cfg.Sim2Alloc

/-!
# Autoproof kit: the rules a function's steps use

- `At2H.carve`: at a cut, an element of a heap range becomes a region of its own (the slot a call's result is stored
  to), no instruction run.
- `At2H.foot`, `At2H.footLeaf`: what a cut or a leaf may have changed since the entry, as the function's footprint:
  its stack below the return address, the outer ranges, the heap ranges (`Foot`), every range in the frame or an
  element region (`footIn`, decided).
- `At2H.heapWord`: a heap word a leaf writing only non-element regions keeps (`offHeap`, decided).
- `g'_lin`, `gCH_lin`: a named value after an edge or a call is its transfer term, decided modulo affine forms.
- `leafNext`, `leafExit`: a walk's leaf by its kind of stop; `by_stop` (`X86.Auto.Cmd`) picks the rule.
- `ev_*`, `vars_envAt`, `auto_ev`: a template's value and a leaf's conditions over the cut's ghosts.
-/

namespace X86.Auto

open X86.Sym X86.Cfg

@[expose] public section

/-! ## Evaluation over the ghosts -/

section
variable [Labels]

theorem ev_var (env : Env) (j : Nat) : (Sym.var j).eval env = env.vars j := rfl
theorem ev_lit (env : Env) (n : Nat) : (Sym.lit n).eval env = BitVec.ofNat 64 n := rfl
theorem ev_bin (env : Env) (op : BinOp) (w : Width) (a b : Sym) :
    (Sym.bin op w a b).eval env = op.apply w (a.eval env) (b.eval env) := rfl
theorem ev_un (env : Env) (op : UnOp) (w : Width) (a : Sym) : (Sym.un op w a).eval env = op.apply w (a.eval env) :=
  rfl
theorem sev_not (env : Env) (b : SBool) : (SBool.not b).eval env = !b.eval env := rfl
theorem sev_cmp (env : Env) (op : CmpOp) (w : Width) (a b : Sym) :
    (SBool.cmp op w a b).eval env = op.apply w (a.eval env) (b.eval env) := rfl

end

theorem ap_add (x y : BitVec 64) : BinOp.apply .add .W64 x y = x + y := by simp only [BinOp.apply, low_W64, ext_W64]
theorem ap_sub (x y : BitVec 64) : BinOp.apply .sub .W64 x y = x - y := by simp only [BinOp.apply, low_W64, ext_W64]
theorem ap_mul (x y : BitVec 64) : BinOp.apply .mul .W64 x y = x * y := by simp only [BinOp.apply, low_W64, ext_W64]
theorem ap_udiv (x y : BitVec 64) : BinOp.apply .udiv .W64 x y = x / y := by
  simp only [BinOp.apply, low_W64, ext_W64]
theorem cmp_eq (x y : BitVec 64) : CmpOp.apply .eq .W64 x y = (x == y) := by simp only [CmpOp.apply, low_W64]
theorem cmp_ult (x y : BitVec 64) : CmpOp.apply .ult .W64 x y = decide (x.toNat < y.toNat) := by
  simp only [CmpOp.apply, low_W64, BitVec.ult]



/-! ## Named values across an edge -/

section
variable [XHostV]

/-- **A named value after an edge** is its transfer term `t`, decided modulo affine forms. -/
theorem g'_lin {σ0 : List (Nat × Sym)} {A B : Cut2H} {S : SState} {env : Env} {j : Nat} {t : Sym}
    (h : linEq (sv (infer σ0 [] A.toCut B.toCut S) j) t = true) : At2H.g' σ0 A B S env j = t.eval env :=
  linEq_eval env h

/-- **A named value after a call**, not a result: its transfer term. -/
theorem gC_lin {σ0 : List (Nat × Sym)} {res : List (Reg64 × Nat)} {resM : List (Nat × Nat × Nat)} {A B : Cut2}
    {S : SState} {env : Env} {d2 : MachineData} {j : Nat} {t : Sym} (hr : res.find? (fun q => q.2 == j) = none)
    (hm : resM.find? (fun q => q.2.2 == j) = none)
    (h : linEq (sv (infer σ0 (exOf res resM) A.toCut B.toCut S) j) t = true) :
    gC σ0 res resM A B S env d2 j = t.eval env := by
  unfold gC
  rw [hr, hm]
  exact linEq_eval env h

/-- `gC_lin` for `At2H.call`'s ghosts. -/
theorem gCH_lin {σ0 : List (Nat × Sym)} {res : List (Reg64 × Nat)} {resM : List (Nat × Nat × Nat)} {A B : Cut2H}
    {S : SState} {env : Env} {d2 : MachineData} {j : Nat} {t : Sym} (hr : res.find? (fun q => q.2 == j) = none)
    (hm : resM.find? (fun q => q.2.2 == j) = none)
    (h : linEq (sv (infer σ0 (exOf res resM) A.toCut B.toCut S) j) t = true) :
    gCH σ0 res resM A B S env d2 j = t.eval env :=
  gC_lin hr hm h

/-- A result's ghost after `At2H.call`. -/
theorem gCH_res {σ0 : List (Nat × Sym)} {r : Reg64} {j : Nat} {resM : List (Nat × Nat × Nat)} {A B : Cut2H}
    {S : SState} {env : Env} {d2 : MachineData} : gCH σ0 [(r, j)] resM A B S env d2 j = d2.regs.get64 r := gC_res

end

/-! ## The footprint -/

/-- Every range lies in region 0 below `fsz` or inside an element region of `A`. -/
def footIn (A : Cut2H) (fsz : Nat) (l : List (Nat × Nat × Nat)) : Bool :=
  l.all fun q => (q.1 == 0 && decide (q.2.2 ≤ fsz)) || (isH A q.1 && decide (q.2.2 ≤ sizeAt A.toCut q.1))

/-- The footprint: the `fsz` bytes below the return address, the outer ranges, the heap ranges `H`. -/
def Foot (m0 : MachineData) (fsz : Nat) (O H : List (BitVec 64 × Nat)) (a : BitVec 64) : Prop :=
  InRange (rspOf m0 - BitVec.ofNat 64 fsz) fsz a ∨ InOuter O a ∨ InOuter H a

theorem vars_envAt [XHostV] (c : Cut) (k : Nat) (g : Nat → BitVec 64) (d : MachineData) :
    (c.envAt k g d).vars = g := rfl

theorem toNat_lt (x : BitVec 64) : x.toNat < 2 ^ 64 := x.isLt

/-- The VC simp set: templates and conditions over the ghosts, 64-bit operations as `BitVec` arithmetic. -/
macro "auto_ev" : tactic =>
  `(tactic| simp only [ev_var, ev_lit, ev_bin, ev_un, sev_not, sev_cmp, vars_envAt, ap_add, ap_sub, ap_mul, ap_udiv,
    ap_magic24, ap_shl, Nat.reduceMod, Nat.reducePow, cmp_eq, cmp_ult, BitVec.zero_add, BitVec.add_zero,
    BitVec.mul_zero, Bool.not_eq_true', Bool.not_eq_false', beq_iff_eq, beq_eq_false_iff_ne, decide_eq_true_eq,
    decide_eq_false_iff_not] at *)

section
variable [XHostV] {k : Nat} {m0 : MachineData} {fsz : Nat} {O : List (BitVec 64 × Nat)} {A B : Cut2H}
  {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState} {S : SState}

/-- A byte of a range `footIn` admits is in the footprint. -/
theorem inLim_foot (hA : At2H k m0 fsz O A P g st) (hr : A.rs[0]? = some (17, fsz + 8)) {l : List (Nat × Nat × Nat)}
    (hl : footIn A fsz l = true) {a : BitVec 64} (h : InLim (A.envAt k g st.data) l a) :
    Foot m0 fsz O (A.H k g st.data) a := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  have hq' := List.all_eq_true.mp hl q hq
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hq'
  have hbA : (A.regions g)[q.1]? = some (b, sz) := hb
  have hnw := hA.wf.noWrap q.1 _ _ hb
  rcases hq' with ⟨h0, hle⟩ | ⟨hH, hle⟩
  · rw [h0] at hb
    have hb0 : (A.regions g)[0]? = some (g 17, fsz + 8) := by rw [Cut.regions_get, hr]; rfl
    have hb' : (A.envAt k g st.data).regions[0]? = some (g 17, fsz + 8) := hb0
    rw [hb', Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    rw [hA.fixed.base_eq] at h1 h2 hnw
    refine .inl ?_
    unfold InRange
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega)]
    omega
  · unfold isH at hH
    obtain ⟨e, he, he1⟩ := List.any_eq_true.mp hH
    rw [beq_iff_eq] at he1
    obtain ⟨x, hx, hw⟩ := hA.hin e he b sz (by rw [he1]; exact hbA)
    rw [sizeAt_of hbA] at hle
    unfold Within at hw
    refine .inr (.inr ⟨x, List.mem_of_getElem? hx, ?_⟩)
    unfold InRange
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega)]
    omega

/-- **A cut's frame as the footprint.** -/
theorem At2H.foot (hA : At2H k m0 fsz O A P g st) (hr : A.rs[0]? = some (17, fsz + 8))
    (hl : footIn A fsz A.dirty = true) : SameOutside m0.dmem st.data.dmem (Foot m0 fsz O (A.H k g st.data)) :=
  hA.frame.mono fun _ h => h.elim (fun h => inLim_foot hA hr hl h) .inr

/-- **A leaf's frame as the footprint**, its writes `lim` in the frame or an element region. -/
theorem At2H.footLeaf (hA : At2H k m0 fsz O A P g st) (hr : A.rs[0]? = some (17, fsz + 8))
    (hl : footIn A fsz A.dirty = true) (hm : Match (A.envAt k g st.data) S st'.data) {lim : List (Nat × Nat × Nat)}
    (hw : writesWithin S lim = true) (hlim : footIn A fsz lim = true) :
    SameOutside m0.dmem st'.data.dmem (Foot m0 fsz O (A.H k g st.data)) :=
  ((At2H.foot hA hr hl).trans (hm.sameOutside_within hA.wf hw)).mono fun _ h =>
    h.elim id fun h => inLim_foot hA hr hlim h

/-! ## Carving an element -/

/-- **An element region carved** at a cut: `B` is `A` at the same directive with element regions from `p` on, its
ghosts `σ0`'s (`edgeOk2H` on `A`'s own state), each inside its heap range. -/
theorem At2H.carve (hA : At2H k m0 fsz O A P g st) (hi : B.i = A.i) {σ0 : List (Nat × Sym)} {p : Nat}
    (hok : edgeOk2H σ0 A B p A.toCut2.S [] = true)
    (hel : ∀ q ∈ B.hregs, ∀ b n, (B.regions (At2H.g' σ0 A B A.toCut2.S (A.envAt k g st.data)))[q.1]? = some (b, n) →
      ∃ x, (A.H k g st.data)[q.2]? = some x ∧ Within b n x.1 x.2)
    (hpw : ∀ r1 r2 b1 b2 n1 n2, p ≤ r1 → p ≤ r2 → r1 ≠ r2 →
      (B.regions (At2H.g' σ0 A B A.toCut2.S (A.envAt k g st.data)))[r1]? = some (b1, n1) →
      (B.regions (At2H.g' σ0 A B A.toCut2.S (A.envAt k g st.data)))[r2]? = some (b2, n2) → Apart b1 n1 b2 n2)
    (hal : B.aliases.all (aliasOk (infer σ0 [] A.toCut B.toCut A.toCut2.S) [] A.toCut B.toCut) = true)
    (hP : P' (At2H.g' σ0 A B A.toCut2.S (A.envAt k g st.data)) st.data) :
    At2H k m0 fsz O B P' (At2H.g' σ0 A B A.toCut2.S (A.envAt k g st.data)) st :=
  hA.next hA.m (hA.pc.trans (by rw [hi])) hok hel hpw (At2H.aliases_of hal) hP

/-! ## Heap words -/

/-- Every range of `lim` in a region that is not an element region, inside it. -/
def offHeap (A : Cut2H) (lim : List (Nat × Nat × Nat)) : Bool :=
  lim.all fun q => !isH A q.1 && decide (q.2.2 ≤ sizeAt A.toCut q.1)

/-- **A heap word a leaf kept**: the leaf writes only regions that are not element regions (`offHeap`). -/
theorem At2H.heapWord (hA : At2H k m0 fsz O A P g st) (hm : Match (A.envAt k g st.data) S st'.data)
    {lim : List (Nat × Nat × Nat)} (hw : writesWithin S lim = true) (hl : offHeap A lim = true)
    {x : BitVec 64 × Nat} (hx : x ∈ A.H k g st.data) {y : BitVec 64} (hy : Within y 8 x.1 x.2) :
    word st'.data.dmem y = word st.data.dmem y := by
  have hnw := hA.hnw x hx
  unfold NoWrap at hnw
  unfold Within at hy
  refine (hm.sameOutside_within hA.wf hw).word fun i hi ⟨q, hq, b, sz, hb, h1, h2⟩ => ?_
  have hq' := List.all_eq_true.mp hl q hq
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hq'
  have hbA : (A.regions g)[q.1]? = some (b, sz) := hb
  rw [sizeAt_of hbA] at hq'
  have hs := hA.hout q.1 b sz hbA hq'.1 x hx
  rw [toNat_add_ofNat _ _ (by omega)] at h1 h2
  unfold SepH Apart at hs
  omega

/-! ## Leaf rules: one per kind of stop, applied to every leaf whatever its order -/

/-- **A leaf at cut `B`** with no new region: the decided edge (after `relinE`), then `B`'s facts. -/
theorem leafNext (hA : At2H k m0 fsz O A P g st) {σ0 : List (Nat × Sym)} {p : Nat} {lim : List (Nat × Nat × Nat)}
    {cs : List (SBool × Bool)} (hok : edgeOk2H σ0 A B p (relinE σ0 A.toCut B.toCut S) lim = true)
    (hnew : B.rs.length ≤ p) (hh : B.hregs = []) (hal : B.aliases = []) {Q : MachineState → Prop}
    (hQ : ∀ st', Match (A.envAt k g st.data) S st'.data → CondsOk (A.envAt k g st.data) cs →
      P' (At2H.g' σ0 A B (relinE σ0 A.toCut B.toCut S) (A.envAt k g st.data)) st'.data ∧
      (At2H k m0 fsz O B P' (At2H.g' σ0 A B (relinE σ0 A.toCut B.toCut S) (A.envAt k g st.data)) st' → Q st')) :
    ∀ st', Leaf.Holds (A.envAt k g st.data) k ⟨cs, S, .at B.i⟩ st' → Eventually (stepX) Q st' := by
  intro st' ⟨hm, hc, hpc⟩
  obtain ⟨hP, hq⟩ := hQ st' hm hc
  refine .done _ (hq (hA.next (relinE_match σ0 A.toCut B.toCut hm) hpc hok (fun q hq => by rw [hh] at hq; cases hq)
    (fun r1 _ _ _ _ _ h1 _ _ hb1 _ => ?_) (fun q hq => by rw [hal] at hq; cases hq) hP))
  have := lt_of_region hb1
  omega

/-- **A `ret` leaf**: the contract's return, RSP, `Saved` and the frame, for `Q`. -/
theorem leafExit (hA : At2H k m0 fsz O A P g st) {a : Sym} {lim : List (Nat × Nat × Nat)} {cs : List (SBool × Bool)}
    (hok : exitOk fsz A.toCut S a lim = true) {Q : MachineState → Prop}
    (hQ : ∀ st', Match (A.envAt k g st.data) S st'.data → CondsOk (A.envAt k g st.data) cs →
      st'.pc = retOf m0 → rspOf st'.data = rspOf m0 + 8#64 → Saved m0 st'.data →
      SameOutside m0.dmem st'.data.dmem (fun q => InLim (A.envAt k g st.data) (A.dirty ++ lim) q ∨ InOuter O q ∨
        InOuter (A.H k g st.data) q) → Q st') :
    ∀ st', Leaf.Holds (A.envAt k g st.data) k ⟨cs, S, .ret a⟩ st' → Eventually (stepX) Q st' := by
  intro st' ⟨hm, hc, hpc⟩
  obtain ⟨h1, h2, h3, h4⟩ := hA.exit hm hpc hok
  exact .done _ (hQ st' hm hc h1 h2 h3 h4)

end

end

end X86.Auto
