module

public import ProverAsm.Bus.X64.Sort.QsK.Facts
public import ProverAsm.Bus.X64.Sort.QsK.Code
public import ProverAsm.Bus.X64.Sort.Median3K.Steps

/-!
# The 16-byte quicksorts: into the loop's head

`entry_step`: from `33` elements to the loop's head `lp`, else to the small sort `ss`. `to_lp`: a leaf into `lp`, the
median's candidates `v[0]`, `v[4 (n / 8)]`, `v[7 (n / 8)]` (`ev_vB`, `ev_vC`) regions of the slice; `to_ss`: a leaf
into `ss`.
-/

namespace ProverAsm.Bus.X64.Sort.QsK

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Model.Sort
open ProverAsm.Bus.X64.Sort.Qs

set_option Elab.async false

@[expose] public section

/-! ## Conditions and ghosts -/

theorem condsOk_mem [Kraken.Labels] {E : Env} {p : SBool × Bool} :
    ∀ {cs : List (SBool × Bool)}, CondsOk E cs → p ∈ cs → p.1.eval E = p.2
  | [], _, h => absurd h List.not_mem_nil
  | _ :: _, ⟨h1, h2⟩, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact h1
    · exact condsOk_mem h2 h

theorem condB_eval [Kraken.Labels] {E : Env} {lf : Leaf} {c : SBool} {b : Bool} (hc : CondsOk E lf.conds)
    (h : condB c b lf = true) : c.eval E = b := by
  have mem : ∀ p ∈ lf.conds, p.1.eval E = p.2 := fun p hp => condsOk_mem hc hp
  simp only [condB, Bool.or_eq_true, List.contains_iff_mem] at h
  rcases h with h | h
  · exact mem _ h
  · have := mem _ h
    simp only [SBool.eval] at this
    cases hb : c.eval E <;> cases b <;> simp_all

/-- A ghost an edge's check keeps below `18` is the leaf's. -/
theorem sv_low {σ : List (Nat × Sym)} (h : σ.all (fun q => decide (18 ≤ q.1)) = true) {j : Nat} (hj : j < 18) :
    sv σ j = .var j := by
  unfold sv
  suffices σ.lookup j = none by rw [this]; rfl
  induction σ with
  | nil => rfl
  | cons q l ih =>
    obtain ⟨a, x⟩ := q
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [List.lookup, show (j == a) = false by simp; omega, ih h.2]

theorem sv_low2 [Kraken.Labels] {σ : List (Nat × Sym)} {A B : Cut2} {p : Nat} {Sy : SState}
    {lim : List (Nat × Nat × Nat)} (h : edgeOk2 σ A B p Sy lim = true) {j : Nat} (hj : j < 18) :
    sv σ j = .var j := by
  simp only [edgeOk2, Bool.and_eq_true] at h
  exact sv_low h.1.1.1.1.1.1.1.1 hj

theorem σHas_eq {σ : List (Nat × Sym)} {v n l a : Sym} (h : σHas σ v n l a = true) :
    sv σ 20 = v ∧ sv σ 21 = n ∧ sv σ 22 = l ∧ sv σ 23 = a := by
  simp only [σHas, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

theorem σLp_eq {σ : List (Nat × Sym)} {v n l a : Sym} (h : σLp σ v n l a = true) :
    (sv σ 20 = v ∧ sv σ 21 = n ∧ sv σ 22 = l ∧ sv σ 23 = a) ∧ sv σ 25 = vBOf v n ∧ sv σ 26 = vCOf v n := by
  simp only [σLp, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨σHas_eq h.1.1, h.1.2, h.2⟩

/-! ## The code's arithmetic -/

section
variable [Kraken.Labels] {E : Env}

theorem ev_q8 {n : Sym} {N : Nat} (hn : n.eval E = BitVec.ofNat 64 N) (hN : N < 2 ^ 64) :
    (q8Of n).eval E = BitVec.ofNat 64 (N / 8) := by
  show BinOp.apply .shr .W64 (n.eval E) (BitVec.ofNat 64 3) = _
  rw [Median3K.shr3, hn, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hN]

/-- The second candidate's address, `v[4 (n / 8)]`. -/
theorem ev_vB {v n : Sym} {w : BitVec 64} {N : Nat} (hv : v.eval E = w) (hn : n.eval E = BitVec.ofNat 64 N)
    (hN : N < 2 ^ 59) : (vBOf v n).eval E = w + BitVec.ofNat 64 (16 * (4 * (N / 8))) := by
  show BinOp.apply .add .W64 (v.eval E) (BinOp.apply .shl .W64 ((q8Of n).eval E) (BitVec.ofNat 64 6)) = _
  rw [ev_q8 hn (by omega), Median3K.shl_ofNat _ _ 64 (by decide) rfl, ProverAsm.Bus.X64.Coarsen.add64, hv]
  congr 2
  omega

/-- The third candidate's address, `v[7 (n / 8)]`. -/
theorem ev_vC {v n : Sym} {w : BitVec 64} {N : Nat} (hv : v.eval E = w) (hn : n.eval E = BitVec.ofNat 64 N)
    (hN : N < 2 ^ 59) : (vCOf v n).eval E = w + BitVec.ofNat 64 (16 * (7 * (N / 8))) := by
  show BinOp.apply .add .W64 (v.eval E) (BinOp.apply .mul .W64 ((q8Of n).eval E) (BitVec.ofNat 64 112)) = _
  rw [ev_q8 hn (by omega), Median3K.mul_ofNat, ProverAsm.Bus.X64.Coarsen.add64, hv]
  congr 2
  omega

end

/-! ## The small sort's facts -/

section
variable [Kraken.Labels] (Le : T → T → Prop) (rt : Runtime) (S : Nat) (σ : RtState) (xs : List T)
  (m0 : MachineData)

/-- At the small sort: the runtime now, the direction flag clear; the slice holds `pre ++ cur`, a permutation of
`xs`, `pre` done, `cur` at ghost 20 of fewer than `33` elements (ghost 21). -/
def PSs (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  d.df = false ∧ (g 21).toNat < 33 ∧ ∃ σc pre cur, RtNow 16 rt S σ xs m0 σc d ∧
    ElemsAt PairAt 16 d.dmem (reg m0 .rdi) (pre ++ cur) ∧ (pre ++ cur).Perm xs ∧ Model.Sort.Done Le pre cur ∧
    g 20 = off (reg m0 .rdi) (16 * pre.length) ∧ g 21 = BitVec.ofNat 64 cur.length

end

/-! ## Into the loop's head and the small sort -/

section
variable [Host] {Le : T → T → Prop} {rt : Runtime} {S L k : Nat} {σ : RtState} {xs : List T} {m0 : MachineData}
  {s : Shape} {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}

/-- The slice's length bound. -/
theorem len_bound (hpre : Pre Le rt S L σ xs m0) : 16 * xs.length < 2 ^ 63 := hpre.1.1.2.2.2.2.2.1

/-- The copy's alignment at a cut whose region 0 is the frame. -/
theorem bd_at (hs : FrameOk s) (hpre : Pre Le rt S L σ xs m0) (hS : s.F ≤ S) (hA : AtK s k S σ xs m0 A P g st)
    {B : Cut2} (hB : B.bounds = bd0 s) {g' : Nat → BitVec 64} (h17 : g' 17 = g 17)
    (hB0 : B.rs[0]? = some (17, s.F + 8)) {d : MachineData} :
    ∀ q ∈ B.bounds, (q.1.eval (B.envAt k g' d)).toNat < q.2 := by
  obtain ⟨e17, hnw, hal⟩ := frame_bounds hpre hS hA
  have hS0 : S ≤ (rspOf m0).toNat := hpre.1.1.1.1.1
  have := hs.align
  have := hs.copy
  rw [hB]
  refine bd0_ok (b := g 17) ?_ (by omega) (by omega) hs.copy
  show (B.regions g')[0]? = _
  rw [Cut.regions_get, hB0, Option.map_some, h17]

/-- `lp`'s regions beyond the frame: `v[0]`, `v[4 (n / 8)]`, `v[7 (n / 8)]`, parts of the slice. -/
theorem lp_regOk (hpre : Pre Le rt S L σ xs m0) {pre cur : List T} (hlen : (pre ++ cur).length = xs.length)
    (h33 : 33 ≤ cur.length) {g : Nat → BitVec 64} (e20 : g 20 = off (reg m0 .rdi) (16 * pre.length))
    (e25 : g 25 = off (reg m0 .rdi) (16 * pre.length) + BitVec.ofNat 64 (16 * (4 * (cur.length / 8))))
    (e26 : g 26 = off (reg m0 .rdi) (16 * pre.length) + BitVec.ofNat 64 (16 * (7 * (cur.length / 8)))) :
    ∀ r, 1 ≤ r → ∀ b n, ((lp s).regions g)[r]? = some (b, n) → RegOk 16 s.F S σ xs m0 (lp s) r b n := by
  have hl' : pre.length + cur.length = xs.length := by simpa using hlen
  have sl : ∀ j, j < cur.length →
      InSl 16 xs m0 (off (reg m0 .rdi) (16 * pre.length) + BitVec.ofNat 64 (16 * j)) 16 :=
    fun j hj => ⟨16 * pre.length + 16 * j, by omega, by rw [off, addr_add]⟩
  intro r hr b n hb
  have hregs : (lp s).regions g = [(g 17, s.F + 8), (g 20, 16), (g 25, 16), (g 26, 16)] := rfl
  rw [hregs] at hb
  match r, hb with
  | 1, hb =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb).symm
    exact regOk_of_sl hpre (by rw [e20]; have := sl 0 (by omega); simpa using this) (by decide) (by simp [lp])
  | 2, hb =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb).symm
    exact regOk_of_sl hpre (by rw [e25]; exact sl _ (by omega)) (by decide) (by simp [lp])
  | 3, hb =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb).symm
    exact regOk_of_sl hpre (by rw [e26]; exact sl _ (by omega)) (by decide) (by simp [lp])

omit [Host] in
/-- `lp`'s regions beyond the frame are read only. -/
theorem lp_ro {g : Nat → BitVec 64} : ∀ r r2 b n b2 n2, 1 ≤ r → 1 ≤ r2 → r ≠ r2 →
    ((lp s).regions g)[r]? = some (b, n) → ((lp s).regions g)[r2]? = some (b2, n2) →
    (r ∉ (lp s).ro ∨ r2 ∉ (lp s).ro) → Apart b n b2 n2 := by
  intro r r2 b n b2 n2 hr hr2 hne hb hb2 hro
  have hregs : (lp s).regions g = [(g 17, s.F + 8), (g 20, 16), (g 25, 16), (g 26, 16)] := rfl
  rw [hregs] at hb hb2
  have h1 : r < 4 := by
    by_contra h; rw [List.getElem?_eq_none (by simp; omega)] at hb; cases hb
  have h2 : r2 < 4 := by
    by_contra h; rw [List.getElem?_eq_none (by simp; omega)] at hb2; cases hb2
  exfalso
  simp only [lp] at hro
  rcases hro with h | h <;> apply h <;> simp <;> omega

/-- `lp`'s candidates, from its aliases. -/
theorem lp_cand {P : (Nat → BitVec 64) → MachineData → Prop} (hA : AtK s k S σ xs m0 (lp s) P g st) {n : Nat}
    (h21 : g 21 = BitVec.ofNat 64 n) (hn : n < 2 ^ 59) :
    g 25 = g 20 + BitVec.ofNat 64 (16 * (4 * (n / 8))) ∧ g 26 = g 20 + BitVec.ofNat 64 (16 * (7 * (n / 8))) := by
  have hal : (lp s).S.aliases = [(.var 20, 1, 0), (vBOf (.var 20) (.var 21), 2, 0), (vCOf (.var 20) (.var 21), 3, 0)] :=
    rfl
  have h2 := hA.m.aliases (vBOf (.var 20) (.var 21)) 2 0 (by rw [hal]; decide)
  have h3 := hA.m.aliases (vCOf (.var 20) (.var 21)) 3 0 (by rw [hal]; decide)
  have b2 : ((lp s).envAt k g st.data).base 2 = g 25 := rfl
  have b3 : ((lp s).envAt k g st.data).base 3 = g 26 := rfl
  rw [b2, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero] at h2
  rw [b3, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero] at h3
  exact ⟨h2.symm.trans (ev_vB (v := .var 20) rfl h21 hn), h3.symm.trans (ev_vC (v := .var 20) rfl h21 hn)⟩

/-- **A leaf into `lp`**, its ghosts `σLp v n l a`: `cur` at `v`, of `n ≥ 33` elements after `pre`. -/
theorem to_lp (hs : FrameOk s) (hpre : Pre Le rt S L σ xs m0) (hS : s.F ≤ S) (hA : AtK s k S σ xs m0 A P g st)
    (hA0 : A.rs[0]? = some (17, s.F + 8)) (hAd : ∀ q ∈ A.dirty, q = (0, 0, s.F)) {Sy : SState}
    (hm : Match (A.envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + (lp s).i))
    {lim : List (Nat × Nat × Nat)} (hok : edgeOk2 (σOf (lp s) Sy) A (lp s) 1 Sy lim = true)
    (hl : LimOk 16 s.F xs m0 A g lim) {v n l a : Sym} (hσ : σLp (σOf (lp s) Sy) v n l a = true) {pre cur : List T}
    (hlen : (pre ++ cur).length = xs.length)
    (hv : v.eval (A.envAt k g st.data) = off (reg m0 .rdi) (16 * pre.length))
    (hn : n.eval (A.envAt k g st.data) = BitVec.ofNat 64 cur.length) (h33 : 33 ≤ cur.length)
    (hP : PLp PairAt 16 Le rt S L σ xs m0 (gOf (σOf (lp s) Sy) (A.envAt k g st.data)) st'.data) :
    AtK s k S σ xs m0 (lp s) (PLp PairAt 16 Le rt S L σ xs m0) (gOf (σOf (lp s) Sy) (A.envAt k g st.data)) st' := by
  set E := A.envAt k g st.data with hE
  set g' := gOf (σOf (lp s) Sy) E with hg'
  obtain ⟨⟨s20, s21, -, -⟩, s25, s26⟩ := σLp_eq hσ
  have hlb := len_bound hpre
  have hl' : pre.length + cur.length = xs.length := by simpa using hlen
  have hN : cur.length < 2 ^ 59 := by omega
  have e20 : g' 20 = off (reg m0 .rdi) (16 * pre.length) := by show (sv _ 20).eval E = _; rw [s20, hv]
  have e21 : g' 21 = BitVec.ofNat 64 cur.length := by show (sv _ 21).eval E = _; rw [s21, hn]
  have e25 : g' 25 = off (reg m0 .rdi) (16 * pre.length) + BitVec.ofNat 64 (16 * (4 * (cur.length / 8))) := by
    show (sv _ 25).eval E = _; rw [s25]; exact ev_vB hv hn hN
  have e26 : g' 26 = off (reg m0 .rdi) (16 * pre.length) + BitVec.ofNat 64 (16 * (7 * (cur.length / 8))) := by
    show (sv _ 26).eval E = _; rw [s26]; exact ev_vC hv hn hN
  have h17 : g' 17 = g 17 := by show (sv _ 17).eval E = _; rw [sv_low2 hok (by decide)]; rfl
  refine to_cut hpre hS hA hA0 hAd hm hpc hok hl rfl rfl h17 (lp_regOk hpre hlen h33 e20 e25 e26) lp_ro
    (fun q hq => ?_) (bd_at hs hpre hS hA rfl h17 rfl) hP
  simp only [lp, List.mem_cons, List.not_mem_nil, or_false] at hq
  have hb1 : ((lp s).envAt k g' st'.data).base 1 = g' 20 := rfl
  have hb2 : ((lp s).envAt k g' st'.data).base 2 = g' 25 := rfl
  have hb3 : ((lp s).envAt k g' st'.data).base 3 = g' 26 := rfl
  rcases hq with rfl | rfl | rfl
  · show g' 20 = _ + _
    rw [hb1, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  · show (vBOf (.var 20) (.var 21)).eval ((lp s).envAt k g' st'.data) = _
    rw [hb2, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, e25]
    exact ev_vB (v := .var 20) e20 e21 hN
  · show (vCOf (.var 20) (.var 21)).eval ((lp s).envAt k g' st'.data) = _
    rw [hb3, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, e26]
    exact ev_vC (v := .var 20) e20 e21 hN

/-- **A leaf into `ss`**. -/
theorem to_ss (hs : FrameOk s) (hpre : Pre Le rt S L σ xs m0) (hS : s.F ≤ S) (hA : AtK s k S σ xs m0 A P g st)
    (hA0 : A.rs[0]? = some (17, s.F + 8)) (hAd : ∀ q ∈ A.dirty, q = (0, 0, s.F)) {Sy : SState}
    (hm : Match (A.envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + (ss s).i))
    {lim : List (Nat × Nat × Nat)} (hok : edgeOk2 (σOf (ss s) Sy) A (ss s) 1 Sy lim = true)
    (hl : LimOk 16 s.F xs m0 A g lim)
    (hP : PSs Le rt S σ xs m0 (gOf (σOf (ss s) Sy) (A.envAt k g st.data)) st'.data) :
    AtK s k S σ xs m0 (ss s) (PSs Le rt S σ xs m0) (gOf (σOf (ss s) Sy) (A.envAt k g st.data)) st' := by
  have h17 : gOf (σOf (ss s) Sy) (A.envAt k g st.data) 17 = g 17 := by
    show (sv _ 17).eval _ = _; rw [sv_low2 hok (by decide)]; rfl
  refine to_cut hpre hS hA hA0 hAd hm hpc hok hl rfl rfl h17 (fun r hr b nb hb => ?_)
    (fun r r2 b nb b2 n2 hr hr2 hne hb hb2 hro => ?_) (fun q hq => by cases hq) (bd_at hs hpre hS hA rfl h17 rfl) hP
  · rw [Cut.regions_get] at hb
    match r, hr, hb with
    | r + 1, _, hb => cases hb
  · rw [Cut.regions_get] at hb
    match r, hr, hb with
    | r + 1, _, hb => cases hb

omit [Host] in
theorem limOf_entry : limOf (entry s) = [(0, 0, s.F)] := by
  simp [limOf, entry, Cut2.entry, Cut.entry]

/-- **From the entry**: from `33` elements to the loop's head, else to the small sort. -/
theorem entry_step (C : Code s) (hs : FrameOk s) (hpre : Pre C.Le rt S L σ xs m0) (hS : s.F ≤ S)
    (hp : Placed C.code k) :
    Eventually (step1 Host.exe) (fun st =>
      (∃ g, AtK s k S σ xs m0 (lp s) (PLp PairAt 16 C.Le rt S L σ xs m0) g st) ∨
      (∃ g, AtK s k S σ xs m0 (ss s) (PSs C.Le rt S σ xs m0) g st)) ⟨m0, Host.addrOf k⟩ := by
  have hA := entry_at (k := k) hs hpre hS
  obtain ⟨S0, S1, hw, okLp, σlp, okSs, s20, s21⟩ := C.wE
  have hlb := len_bound hpre
  have hn := hpre.1.1.2.2.1
  have hdf := hpre.1.1.2.2.2.2.2.2.2.1
  have hlim := hpre.1.2.2.2
  have e5 : g0 s m0 5 = reg m0 .rdi := g0_reg .rdi
  have e4 : g0 s m0 4 = reg m0 .rsi := g0_reg .rsi
  have e2 : g0 s m0 2 = reg m0 .rcx := g0_reg .rcx
  have e3 : g0 s m0 3 = reg m0 .rdx := g0_reg .rdx
  have hrsi : reg m0 .rsi = BitVec.ofNat 64 xs.length := by
    rw [← hn, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hfr : ∀ q ∈ limOf (entry s), q.1 = 0 ∧ q.2.2 ≤ s.F := fun q hq => by
    rw [limOf_entry, List.mem_singleton] at hq
    subst hq
    exact ⟨rfl, le_rfl⟩
  have hl0 : LimOk 16 s.F xs m0 (entry s) (g0 s m0) (limOf (entry s)) := fun q hq => .inl (hfr q hq)
  have hv0 : ElemsAt PairAt 16 m0.dmem (reg m0 .rdi) ([] ++ xs) := by simpa using hpre.1.1.2.1
  refine At2.walk hp hA (cuts := cuts s) (jt := C.jt) hw ⟨trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- the loop's head
    have h33 : 33 ≤ xs.length := by
      have h : (ge33 (.var 4)).eval ((entry s).envAt k (g0 s m0) m0) = true := hc.1
      unfold ge33 at h
      rw [ev_not, ev_ult, ev_var, ev_lit] at h
      rw [show ((entry s).envAt k (g0 s m0) m0).vars 4 = g0 s m0 4 from rfl, e4, hn] at h
      simp only [Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_lt, BitVec.toNat_ofNat] at h
      omega
    obtain ⟨⟨t20, t21, t22, t23⟩, -, -⟩ := σLp_eq σlp
    obtain ⟨-, -, hrt⟩ := leaf_so hpre hS hA rfl (fun _ h => nomatch h) hm (ww_of_edgeOk2 okLp) hl0
    have hv' := leaf_keep pairAt_local hpre hS hA rfl hm (ww_of_edgeOk2 okLp) hfr (by simp) hv0
    refine .done _ (.inl ⟨_, to_lp hs hpre hS hA rfl (fun _ h => nomatch h) hm hpc okLp hl0 σlp (pre := []) (cur := xs) (by simp)
      (by show g0 s m0 5 = _; rw [e5]; simp [off]) (by show g0 s m0 4 = _; rw [e4, hrsi]) h33 ?_⟩)
    refine ⟨(Coarsen.df_leaf hm).trans hdf, ?_, ?_, σ, [], xs, hrt (rtNow_entry hpre), hv', List.Perm.refl _,
      done_nil xs, ?_, ?_, ?_⟩
    · show 33 ≤ ((sv _ 21).eval _).toNat
      rw [t21]; show 33 ≤ (g0 s m0 4).toNat; rw [e4, hn]; exact h33
    · show ((sv _ 22).eval _).toNat < _ ∧ ((sv _ 22).eval _).toNat ≤ L
      rw [t22, ev_trunc32]
      show (g0 s m0 2).toNat % 2 ^ 32 < 2 ^ 32 ∧ (g0 s m0 2).toNat % 2 ^ 32 ≤ L
      rw [e2]
      exact ⟨Nat.mod_lt _ (by decide), hlim⟩
    · show (sv _ 20).eval _ = _; rw [t20]; show g0 s m0 5 = _; rw [e5]; simp [off]
    · show (sv _ 21).eval _ = _; rw [t21]; show g0 s m0 4 = _; rw [e4, hrsi]
    · show AncOk PairAt 16 C.Le m0 ((sv _ 23).eval _) [] xs
      rw [t23]
      show AncOk PairAt 16 C.Le m0 (g0 s m0 3) [] xs
      rw [e3]
      rcases hpre.1.2.1 with h | ⟨p, hp, hle⟩
      · exact .inl h
      · by_cases h0 : reg m0 .rdx = 0
        · exact .inl h0
        · exact .inr (.inl ⟨rfl, rfl, h0, p, hp, hle⟩)
  · -- the small sort
    have h33 : xs.length < 33 := by
      have h : (ge33 (.var 4)).eval ((entry s).envAt k (g0 s m0) m0) = false := hc.1
      unfold ge33 at h
      rw [ev_not, ev_ult, ev_var, ev_lit] at h
      rw [show ((entry s).envAt k (g0 s m0) m0).vars 4 = g0 s m0 4 from rfl, e4, hn] at h
      simp only [Bool.not_eq_false', decide_eq_true_eq, BitVec.toNat_ofNat] at h
      omega
    obtain ⟨-, -, hrt⟩ := leaf_so hpre hS hA rfl (fun _ h => nomatch h) hm (ww_of_edgeOk2 okSs) hl0
    have hv' := leaf_keep pairAt_local hpre hS hA rfl hm (ww_of_edgeOk2 okSs) hfr (by simp) hv0
    refine .done _ (.inr ⟨_, to_ss hs hpre hS hA rfl (fun _ h => nomatch h) hm hpc okSs hl0 ?_⟩)
    refine ⟨(Coarsen.df_leaf hm).trans hdf, ?_, σ, [], xs, hrt (rtNow_entry hpre), hv', List.Perm.refl _,
      done_nil xs, ?_, ?_⟩
    · show ((sv _ 21).eval _).toNat < 33
      rw [s21]; show (g0 s m0 4).toNat < 33; rw [e4, hn]; exact h33
    · show (sv _ 20).eval _ = _; rw [s20]; show g0 s m0 5 = _; rw [e5]; simp [off]
    · show (sv _ 21).eval _ = _; rw [s21]; show g0 s m0 4 = _; rw [e4, hrsi]

end

end

end ProverAsm.Bus.X64.Sort.QsK
