module

public import X86.Pilot.CovPassDefs
public import X86.Pilot.CovPassWalks
public import X86.Pilot.CovFill2
public import X86.Pilot.CovOne
public import X86.Cfg.Sim2HeapAdd

/-!
# `coverage::sorted_firsts` at `n >= 2`: the cuts' common facts

- `g'_lit`: an edge's ghosts from `infer`'s decided result.
- `H_P`: the passes' heap at a cut; `geo`: its ranges and the frame apart, none wrapping (`Geo`).
- `words_keep`, `cl_keep`: a walk whose writes miss a block (the claims) keeps its words (bytes).
-/

namespace X86.Pilot.CovPass

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.Cov X86.Pilot.CovFill

@[expose] public section

theorem mul64_toNat {x : BitVec 64} (h : x.toNat * 64 < 2 ^ 64) :
    (BinOp.apply .mul .W64 x (BitVec.ofNat 64 64)).toNat = x.toNat * 64 := by
  simp only [Nat.reducePow] at h
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  omega

theorem ev_load [Labels] (env : Env) (r o n : Nat) : (Sym.load r o n).eval env = env.load r o n := rfl

/-- The ranges of the passes' heap and the frame: none wraps, all apart. -/
structure Geo (m0 : MachineData) (g : Nat → BitVec 64) : Prop where
  ns : (g 25).toNat + nOf m0 * 8 ≤ 2 ^ 64
  nt : (g 26).toNat + nOf m0 * 8 ≤ 2 ^ 64
  nc : (clOf m0).toNat + 64 * nOf m0 ≤ 2 ^ 64
  no : (outOf m0).toNat + 24 ≤ 2 ^ 64
  nf : (g 17).toNat + 184 ≤ 2 ^ 64
  st : (g 25).toNat + nOf m0 * 8 ≤ (g 26).toNat ∨ (g 26).toNat + nOf m0 * 8 ≤ (g 25).toNat
  sc : (g 25).toNat + nOf m0 * 8 ≤ (clOf m0).toNat ∨ (clOf m0).toNat + 64 * nOf m0 ≤ (g 25).toNat
  so : (g 25).toNat + nOf m0 * 8 ≤ (outOf m0).toNat ∨ (outOf m0).toNat + 24 ≤ (g 25).toNat
  tc : (g 26).toNat + nOf m0 * 8 ≤ (clOf m0).toNat ∨ (clOf m0).toNat + 64 * nOf m0 ≤ (g 26).toNat
  to : (g 26).toNat + nOf m0 * 8 ≤ (outOf m0).toNat ∨ (outOf m0).toNat + 24 ≤ (g 26).toNat
  co : (clOf m0).toNat + 64 * nOf m0 ≤ (outOf m0).toNat ∨ (outOf m0).toNat + 24 ≤ (clOf m0).toNat
  fs : (g 17).toNat + 184 ≤ (g 25).toNat ∨ (g 25).toNat + nOf m0 * 8 ≤ (g 17).toNat
  ft : (g 17).toNat + 184 ≤ (g 26).toNat ∨ (g 26).toNat + nOf m0 * 8 ≤ (g 17).toNat
  fc : (g 17).toNat + 184 ≤ (clOf m0).toNat ∨ (clOf m0).toNat + 64 * nOf m0 ≤ (g 17).toNat
  fo : (g 17).toNat + 184 ≤ (outOf m0).toNat ∨ (outOf m0).toNat + 24 ≤ (g 17).toNat

theorem sep_apart {a b : BitVec 64} {n m : Nat} (h : SepH a n b m) (hn : 0 < n) (hm : 0 < m) :
    a.toNat + n ≤ b.toNat ∨ b.toNat + m ≤ a.toNat := by
  unfold SepH Apart at h
  omega

section
variable [XHost] [AllocModel] {k : Nat} {m0 : MachineData} {O : List (BitVec 64 × Nat)}
  {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}

omit [AllocModel] in
/-- **An edge's ghost** from `infer`'s result. -/
theorem g'_lit {σ0 : List (Nat × Sym)} {A B : Cut2H} {S : SState} {env : Env} {L : List (Nat × Sym)}
    (hI : infer σ0 [] A.toCut B.toCut S = L) {j : Nat} {v : Sym} (hl : L.lookup j = some v) :
    At2H.g' σ0 A B S env j = v.eval env :=
  At2H.g'_eq (by rw [hI]; exact hl)

omit [AllocModel] in
/-- **The passes' heap** at a cut. -/
theorem H_P {c : Cut2H} (hc : c.heap = hpP) {d : MachineData} (hf : Fixed m0 176 g) (hn : nOf m0 * 64 < 2 ^ 63) :
    c.H k g d = [(g 25, nOf m0 * 8), (g 26, nOf m0 * 8), (clOf m0, 64 * nOf m0), (outOf m0, 24)] := by
  have hN : (g Reg64.rdx.idx).toNat = nOf m0 := by rw [hf.regs .rdx]; rfl
  unfold Cut2H.H
  rw [hc]
  show [((Sym.var 25).eval _, (n8S.eval _).toNat), ((Sym.var 26).eval _, (n8S.eval _).toNat),
    ((Sym.var Reg64.rsi.idx).eval _, (n64S.eval _).toNat),
    ((Sym.var Reg64.rdi.idx).eval _, ((Sym.lit 24).eval _).toNat)]
    = _
  rw [n8S, n64S, ev_bin, ev_bin, ev_var, ev_var, ev_var, ev_var, ev_var, ev_lit, ev_lit, ev_lit, vars_env,
    mul8_toNat (by omega), mul64_toNat (by omega), hN, hf.regs .rsi, hf.regs .rdi]
  rw [Nat.mul_comm (nOf m0) 64]
  rfl

omit [AllocModel] in
/-- **The geometry** at a cut of the passes. -/
theorem geo {c : Cut2H} (hA : At2H k m0 176 O c P g st) (hc : c.heap = hpP) (h0 : c.rs[0]? = some (17, 184))
    (hh0 : isH c 0 = false) (hn : 1 ≤ nOf m0) (hnl : nOf m0 * 64 < 2 ^ 63) : Geo m0 g := by
  have hH := H_P (k := k) (d := st.data) hc hA.fixed hnl
  have hb0 : (c.regions g)[0]? = some (g 17, 184) := by rw [Cut.regions_get, h0]; rfl
  have nw : ∀ x ∈ c.H k g st.data, x.1.toNat + x.2 ≤ 2 ^ 64 := fun x hx => hA.hnw x hx
  have pr := hA.hpair
  have ho : ∀ x ∈ c.H k g st.data, SepH (g 17) 184 x.1 x.2 := fun x hx => hA.hout 0 _ _ hb0 hh0 x hx
  rw [hH] at nw pr ho
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    List.Pairwise.nil, and_true] at pr
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at nw ho
  obtain ⟨⟨p1, p2, p3⟩, ⟨p4, p5⟩, p6⟩ := pr
  have h8 : 0 < nOf m0 * 8 := by omega
  have h64 : 0 < 64 * nOf m0 := by omega
  exact ⟨nw.1, nw.2.1, nw.2.2.1, nw.2.2.2, hA.wf.noWrap 0 _ _ hb0, sep_apart p1 h8 h8, sep_apart p2 h8 h64,
    sep_apart p3 h8 (by decide), sep_apart p4 h8 h64, sep_apart p5 h8 (by decide), sep_apart p6.1 h64 (by decide),
    sep_apart ho.1 (by decide) h8, sep_apart ho.2.1 (by decide) h8, sep_apart ho.2.2.1 (by decide) h64,
    sep_apart ho.2.2.2 (by decide) (by decide)⟩

omit [AllocModel] in
/-- **A block's words kept** by a walk whose writes miss them. -/
theorem words_keep {A : Cut2H} (hA : At2H k m0 176 O A P g st) {S : SState}
    (hm : Match (A.envAt k g st.data) S st'.data) {lim : List (Nat × Nat × Nat)} (hlim : writesWithin S lim = true)
    {p : BitVec 64} {l : List Nat} {t : Nat} (hnw : p.toNat + 8 * t ≤ 2 ^ 64)
    (hap : ∀ q ∈ lim, ∀ (b : BitVec 64) (nr : Nat), (A.regions g)[q.1]? = some (b, nr) → ∀ s < t,
      b.toNat + q.2.2 ≤ p.toNat + 8 * s ∨ p.toNat + 8 * s + 8 ≤ b.toNat + q.2.1)
    (hw : Words st.data p l t) : Words st'.data p l t := by
  intro s hs
  have hy : (p + BitVec.ofNat 64 (8 * s)).toNat = p.toNat + 8 * s := toNat_add_ofNat _ _ (by omega)
  rw [hA.keep_word hm hlim (by unfold NoWrap; omega) fun q hq b nr hb => by rw [hy]; exact hap q hq b nr hb s hs]
  exact hw s hs

omit [AllocModel] in
/-- **The claims kept** by a walk whose writes miss them. -/
theorem cl_keep {A : Cut2H} (hA : At2H k m0 176 O A P g st) {S : SState}
    (hm : Match (A.envAt k g st.data) S st'.data) {lim : List (Nat × Nat × Nat)} (hlim : writesWithin S lim = true)
    (hfit : fits A.toCut lim = true) (hnw : (clOf m0).toNat + 64 * nOf m0 ≤ 2 ^ 64)
    (hap : ∀ q ∈ lim, ∀ (b : BitVec 64) (nr : Nat), (A.regions g)[q.1]? = some (b, nr) →
      Apart b nr (clOf m0) (64 * nOf m0))
    (hc : ClKept m0 st.data) : ClKept m0 st'.data := fun i hi =>
  (hA.keep_apart hm hlim hfit hnw hap i hi).trans (hc i hi)

/-- **What a walk keeps** of `PB`: the registry, the blocks' entries, the claims (the walk's writes missing them). -/
theorem pb_keep {A : Cut2H} (hA : At2H k m0 176 (allocO m0 176 120) A P g st) {S : SState}
    (hm : Match (A.envAt k g st.data) S st'.data) {lim : List (Nat × Nat × Nat)} (hlim : writesWithin S lim = true)
    (hfit : fits A.toCut lim = true) (hnw : (clOf m0).toNat + 64 * nOf m0 ≤ 2 ^ 64)
    (hap : ∀ q ∈ lim, ∀ (b : BitVec 64) (nr : Nat), (A.regions g)[q.1]? = some (b, nr) →
      Apart b nr (clOf m0) (64 * nOf m0)) {x : BitVec 64} {nx : Nat} (hx : HeapBlk m0 x nx st.data)
    (hk : Keep m0 st.data) (hc : ClKept m0 st.data) :
    Keep m0 st'.data ∧ HeapBlk m0 x nx st'.data ∧ ClKept m0 st'.data := by
  have hlv := hA.live_leaf (reg_memO m0 176 120) hm hlim hfit
  exact ⟨fun q hq => (hlv q).trans (hk q hq), ⟨(hlv x).trans hx.lv, hx.nz, hx.born⟩, cl_keep hA hm hlim hfit hnw hap hc⟩

end

end

end X86.Pilot.CovPass

namespace X86.Pilot.CovPass

open X86 X86.Sym

@[expose] public section

theorem ult_of {x y : BitVec 64} {v : Bool} (h : CmpOp.apply .ult .W64 x y = v) : decide (x.toNat < y.toNat) = v := by
  rw [← h]
  simp only [CmpOp.apply, low_W64]
  rfl

theorem eq_of {x y : BitVec 64} {v : Bool} (h : CmpOp.apply .eq .W64 x y = v) : decide (x = y) = v := by
  rw [← h]
  simp only [CmpOp.apply, low_W64]
  by_cases hxy : x = y
  · simp [hxy]
  · simp [hxy]

theorem ofNat_toNat_small {n : Nat} (h : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt h

end

end X86.Pilot.CovPass
