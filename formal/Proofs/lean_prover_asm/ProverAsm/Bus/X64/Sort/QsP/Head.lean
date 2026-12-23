module

public import ProverAsm.Bus.X64.Sort.QsP.Facts

/-!
# `quicksort<(usize, Placement)>`: the loop's head

`entry_step`: fewer than `33` elements tail-call the small sort, else the loop's head `lp`. `to_lp`: a leaf into `lp`
from the entry, the call's return or the equal partition's end, the median's candidates `v[0]`, `v[4 (n / 8)]`,
`v[7 (n / 8)]` (`ev_vB`, `ev_vC`) regions of the slice.
-/

namespace ProverAsm.Bus.X64.Sort.QsP

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Model.Sort
open ProverAsm.Bus.X64.Sort.Qs
open ProverX64V3Clmul.Witness.SplitStackClosure1Closure05

set_option Elab.async false

@[expose] public section

/-! ## The code's arithmetic -/

section
variable [Kraken.Labels] {E : Env}

theorem ev_q8 {a : Sym} {n : Nat} (ha : a.eval E = BitVec.ofNat 64 n) (hn : n < 2 ^ 64) :
    (q8Of a).eval E = BitVec.ofNat 64 (n / 8) := by
  show BinOp.apply .shr .W64 (a.eval E) (BitVec.ofNat 64 3) = _
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, low, ext, shiftCount, shiftMask, Width.bits, BitVec.setWidth_eq, BitVec.toNat_ofNat]
  rw [ha, show (BitVec.setWidth 8 3#64).toNat &&& 63 = 3 by decide, BitVec.ushiftRight_eq,
    BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hn)]

theorem ev_x3 {a : Sym} {m : Nat} (ha : a.eval E = BitVec.ofNat 64 m) :
    (x3 a).eval E = BitVec.ofNat 64 (3 * m) := by
  show BinOp.apply .add .W64 (a.eval E) (BinOp.apply .mul .W64 (a.eval E) (BitVec.ofNat 64 2)) = _
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [ha, ← BitVec.ofNat_mul, ← BitVec.ofNat_add]
  congr 1
  omega

theorem ev_shl5 {a : Sym} {y : Nat} (ha : a.eval E = BitVec.ofNat 64 y) (hy : 32 * y < 2 ^ 64) :
    (Sym.bin .shl .W64 a (.lit 5)).eval E = BitVec.ofNat 64 (32 * y) := by
  show BinOp.apply .shl .W64 (a.eval E) (BitVec.ofNat 64 5) = _
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, low, ext, shiftCount, shiftMask, Width.bits, BitVec.setWidth_eq, BitVec.toNat_ofNat]
  rw [ha, show (BitVec.setWidth 8 5#64).toNat &&& 63 = 5 by decide, BitVec.toNat_shiftLeft,
    Nat.shiftLeft_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : y < 2 ^ 64)]
  congr 1
  omega

/-- An unsigned comparison with a literal. -/
theorem ult_lit {a : Sym} {n c : Nat} (ha : a.eval E = BitVec.ofNat 64 n) (hn : n < 2 ^ 64) (hc : c < 2 ^ 64) :
    (SBool.cmp .ult .W64 a (.lit c)).eval E = decide (n < c) := by
  rw [ev_ult, ha, ev_lit, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt hc]

theorem ev_sub (a b : Sym) : (Sym.bin .sub .W64 a b).eval E = a.eval E - b.eval E := by
  show BinOp.apply .sub .W64 (a.eval E) (b.eval E) = _
  simp only [BinOp.apply, low_W64, ext_W64]

/-- The limit less one. -/
theorem ev_dec32 (a : Sym) (h1 : 1 ≤ (a.eval E).toNat) (h2 : (a.eval E).toNat < 2 ^ 32) :
    ((Sym.bin .sub .W32 a (.lit 1)).eval E).toNat = (a.eval E).toNat - 1 := by
  show (BinOp.apply .sub .W32 (a.eval E) (BitVec.ofNat 64 1)).toNat = _
  simp only [BinOp.apply, low, ext, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

/-- The limit's test. -/
theorem cond_lim0 (a : Sym) (h2 : (a.eval E).toNat < 2 ^ 32) :
    (SBool.cmp .eq .W32 (.bin .and .W32 a a) (.lit 0)).eval E = decide ((a.eval E).toNat = 0) := by
  show CmpOp.apply .eq .W32 (BinOp.apply .and .W32 (a.eval E) (a.eval E)) (BitVec.ofNat 64 0) = _
  simp only [CmpOp.apply, BinOp.apply, low, ext, Width.bits, BitVec.and_self]
  by_cases h : (a.eval E).toNat = 0
  · simp only [h, decide_true]
    have : a.eval E = 0#64 := BitVec.eq_of_toNat_eq (by simpa using h)
    rw [this]; decide
  · simp only [h, decide_false, beq_eq_false_iff_ne, ne_eq]
    intro he
    apply h
    have := congrArg BitVec.toNat he
    simp [BitVec.toNat_setWidth] at this
    omega

/-- A word's test against `0`. -/
theorem cond_zero (a : Sym) :
    (SBool.cmp .eq .W64 (.bin .and .W64 a a) (.lit 0)).eval E = decide (a.eval E = 0#64) := by
  show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (a.eval E) (a.eval E)) (BitVec.ofNat 64 0) = _
  simp only [CmpOp.apply, BinOp.apply, low, ext, Width.bits, BitVec.and_self, BitVec.setWidth_eq]
  by_cases h : a.eval E = 0#64 <;> simp [h]

omit [Kraken.Labels] in
theorem pick3_spec {s : Sym} (h : pick3 s = true) :
    ∃ c1 c2, s = .bin .sub .W64 (.ite c1 (.var 20) (.ite c2 (vCOf (.var 20) (.var 21)) (vBOf (.var 20) (.var 21))))
      (.var 20) := by
  unfold pick3 at h
  split at h
  next c1 a c2 b c d =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ := h
    exact ⟨_, _, rfl⟩
  · cases h

/-- The second candidate's address, `v[4 (n / 8)]`. -/
theorem ev_vB {v n : Sym} {w : BitVec 64} {N : Nat} (hv : v.eval E = w) (hn : n.eval E = BitVec.ofNat 64 N)
    (hN : N < 2 ^ 59) : (vBOf v n).eval E = w + BitVec.ofNat 64 (24 * (4 * (N / 8))) := by
  have hq := ev_q8 hn (by omega)
  have h3 := ev_x3 hq
  rw [vBOf, ev_add, hv, ev_shl5 h3 (by omega)]
  congr 2
  omega

/-- The third candidate's address, `v[7 (n / 8)]`. -/
theorem ev_vC {v n : Sym} {w : BitVec 64} {N : Nat} (hv : v.eval E = w) (hn : n.eval E = BitVec.ofNat 64 N)
    (hN : N < 2 ^ 59) : (vCOf v n).eval E = w + BitVec.ofNat 64 (24 * (7 * (N / 8))) := by
  have hq := ev_q8 hn (by omega)
  rw [vCOf, ev_add, hv]
  show w + BinOp.apply .mul .W64 ((q8Of n).eval E) (BitVec.ofNat 64 168) = _
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [hq, ← BitVec.ofNat_mul]
  congr 2
  omega

end

/-! ## Into the loop's head -/

section
variable [Host] {rt : Runtime} {S L k : Nat} {σ : RtState} {xs : List T} {m0 : MachineData}
  {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}

/-- The slice's length bound. -/
theorem len_bound (hpre : Pre rt S L σ xs m0) : 24 * xs.length < 2 ^ 63 := hpre.1.1.2.2.2.2.2.1

/-- The frame's base: 8 past a multiple of 16, its 104 bytes below `2^64`. -/
theorem frame_al (hpre : Pre rt S L σ xs m0) (hS : 96 ≤ S) (hA : AtP k S σ xs m0 A P g st) :
    ((g 17).toNat + 8) % 16 = 0 ∧ (g 17).toNat + 104 ≤ 2 ^ 64 := by
  obtain ⟨h1, h2, h3⟩ := frame_bounds hpre hS hA
  have : S ≤ (rspOf m0).toNat := hpre.1.1.1.1.1
  omega

/-- **`lp`'s regions**: `v[0]`, `v[4 (n / 8)]`, `v[7 (n / 8)]` of `cur`, after `pre`, born, read only. -/
theorem lp_regOk (hpre : Pre rt S L σ xs m0) {g : Nat → BitVec 64} {pre cur : List T}
    (hlen : (pre ++ cur).length = xs.length) (h33 : 33 ≤ cur.length)
    (e20 : g 20 = off (reg m0 .rdi) (24 * pre.length))
    (e25 : g 25 = off (reg m0 .rdi) (24 * pre.length) + BitVec.ofNat 64 (24 * (4 * (cur.length / 8))))
    (e26 : g 26 = off (reg m0 .rdi) (24 * pre.length) + BitVec.ofNat 64 (24 * (7 * (cur.length / 8)))) :
    ∀ r, 1 ≤ r → ∀ b n, (lp.regions g)[r]? = some (b, n) → RegOk 24 96 S σ xs m0 lp r b n := by
  have hl' : pre.length + cur.length = xs.length := by simpa using hlen
  have sl : ∀ j, j < cur.length → InSl 24 xs m0 (off (reg m0 .rdi) (24 * pre.length) + BitVec.ofNat 64 (24 * j)) 24 :=
    fun j hj => ⟨24 * pre.length + 24 * j, by omega, by rw [off, addr_add]⟩
  intro r hr b n hb
  have hregs : (lp.regions g) = [(g 17, 104), (g 20, 24), (g 25, 24), (g 26, 24)] := rfl
  rw [hregs] at hb
  match r, hb with
  | 1, hb =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb).symm
    exact regOk_of_sl hpre (by rw [e20]; have := sl 0 (by omega); simpa using this) (by decide) (by decide)
  | 2, hb =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb).symm
    exact regOk_of_sl hpre (by rw [e25]; exact sl _ (by omega)) (by decide) (by decide)
  | 3, hb =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb).symm
    exact regOk_of_sl hpre (by rw [e26]; exact sl _ (by omega)) (by decide) (by decide)

omit [Host] in
/-- `lp`'s regions beyond the frame are read only. -/
theorem lp_ro {g : Nat → BitVec 64} : ∀ r r2 b n b2 n2, 1 ≤ r → 1 ≤ r2 → r ≠ r2 → (lp.regions g)[r]? = some (b, n) →
    (lp.regions g)[r2]? = some (b2, n2) → (r ∉ lp.ro ∨ r2 ∉ lp.ro) → Apart b n b2 n2 := by
  intro r r2 b n b2 n2 hr hr2 hne hb hb2 hro
  have hregs : (lp.regions g) = [(g 17, 104), (g 20, 24), (g 25, 24), (g 26, 24)] := rfl
  rw [hregs] at hb hb2
  have h1 : r < 4 := by
    by_contra h; rw [List.getElem?_eq_none (by simp; omega)] at hb; cases hb
  have h2 : r2 < 4 := by
    by_contra h; rw [List.getElem?_eq_none (by simp; omega)] at hb2; cases hb2
  exfalso
  simp only [lp] at hro
  rcases hro with h | h <;> apply h <;> simp <;> omega

/-- `lp`'s candidates, from its aliases. -/
theorem lp_cand {P : (Nat → BitVec 64) → MachineData → Prop} (hA : AtP k S σ xs m0 lp P g st) {n : Nat}
    (h21 : g 21 = BitVec.ofNat 64 n) (hn : n < 2 ^ 59) :
    g 25 = g 20 + BitVec.ofNat 64 (24 * (4 * (n / 8))) ∧ g 26 = g 20 + BitVec.ofNat 64 (24 * (7 * (n / 8))) := by
  have h2 := hA.m.aliases (vBOf (.var 20) (.var 21)) 2 0 (by decide)
  have h3 := hA.m.aliases (vCOf (.var 20) (.var 21)) 3 0 (by decide)
  have b2 : (lp.envAt k g st.data).base 2 = g 25 := rfl
  have b3 : (lp.envAt k g st.data).base 3 = g 26 := rfl
  rw [b2, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero] at h2
  rw [b3, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero] at h3
  exact ⟨h2.symm.trans (ev_vB (v := .var 20) rfl h21 hn), h3.symm.trans (ev_vC (v := .var 20) rfl h21 hn)⟩

/-- **The pivot below `64` elements**: `v[0]`, `v[4 (n / 8)]` or `v[7 (n / 8)]`, as an offset. -/
theorem lp_piv {P : (Nat → BitVec 64) → MachineData → Prop} (hA : AtP k S σ xs m0 lp P g st) {n : Nat}
    (h21 : g 21 = BitVec.ofNat 64 n) (hn : n < 2 ^ 59) (h33 : 33 ≤ n) {s : Sym} (hs : pick3 s = true) :
    ∃ i, i < n ∧ (i = 0 ∨ 2 ≤ i) ∧ s.eval (lp.envAt k g st.data) = BitVec.ofNat 64 (24 * i) := by
  obtain ⟨c1, c2, rfl⟩ := pick3_spec hs
  obtain ⟨e25, e26⟩ := lp_cand hA h21 hn
  have hB := ev_vB (E := lp.envAt k g st.data) (v := .var 20) (n := .var 21) rfl h21 hn
  have hC := ev_vC (E := lp.envAt k g st.data) (v := .var 20) (n := .var 21) rfl h21 hn
  have hite : (Sym.ite c1 (.var 20) (.ite c2 (vCOf (.var 20) (.var 21)) (vBOf (.var 20) (.var 21)))).eval
      (lp.envAt k g st.data) = if c1.eval (lp.envAt k g st.data) then g 20 else
        if c2.eval (lp.envAt k g st.data) then (vCOf (.var 20) (.var 21)).eval (lp.envAt k g st.data) else
          (vBOf (.var 20) (.var 21)).eval (lp.envAt k g st.data) := rfl
  have h20 : (Sym.var 20).eval (lp.envAt k g st.data) = g 20 := rfl
  rw [ev_sub, hite, h20]
  by_cases h1 : c1.eval (lp.envAt k g st.data) = true
  · simp only [h1, ↓reduceIte]; exact ⟨0, by omega, .inl rfl, by rw [BitVec.sub_self]⟩
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : c2.eval (lp.envAt k g st.data) = true
    · simp only [h2, ↓reduceIte]
      rw [hC, h20, BitVec.add_comm, BitVec.add_sub_cancel]
      exact ⟨7 * (n / 8), by omega, .inr (by omega), rfl⟩
    · simp only [h2, Bool.false_eq_true, ↓reduceIte]
      rw [hB, h20, BitVec.add_comm, BitVec.add_sub_cancel]
      exact ⟨4 * (n / 8), by omega, .inr (by omega), rfl⟩

/-- **A leaf into `lp`**, its ghosts `σLp v n lim anc`: `cur` at `v`, of `n ≥ 33` elements after `pre`. -/
theorem to_lp (hpre : Pre rt S L σ xs m0) (hS : 96 ≤ S) (hA : AtP k S σ xs m0 A P g st)
    (hA0 : A.rs[0]? = some (17, 104)) (hAd : ∀ q ∈ A.dirty, q = (0, 0, 96)) {Sy : SState}
    (hm : Match (A.envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + lp.i))
    {v n lim anc : Sym} {limW : List (Nat × Nat × Nat)} (hok : edgeOk2 (σLp v n lim anc) A lp 1 Sy limW = true)
    (hl : LimOk 24 96 xs m0 A g limW) {pre cur : List T} (hlen : (pre ++ cur).length = xs.length)
    (hv : v.eval (A.envAt k g st.data) = off (reg m0 .rdi) (24 * pre.length))
    (hn : n.eval (A.envAt k g st.data) = BitVec.ofNat 64 cur.length) (h33 : 33 ≤ cur.length)
    (hP : PLp TripleAt 24 Le rt S L σ xs m0 (gOf (σLp v n lim anc) (A.envAt k g st.data)) st'.data) :
    AtP k S σ xs m0 lp (PLp TripleAt 24 Le rt S L σ xs m0) (gOf (σLp v n lim anc) (A.envAt k g st.data)) st' := by
  set E := A.envAt k g st.data with hE
  set g' := gOf (σLp v n lim anc) E with hg'
  have hlb := len_bound hpre
  have hl' : pre.length + cur.length = xs.length := by simpa using hlen
  have hN : cur.length < 2 ^ 59 := by omega
  have e20 : g' 20 = off (reg m0 .rdi) (24 * pre.length) := hv
  have e21 : g' 21 = BitVec.ofNat 64 cur.length := hn
  have e25 : g' 25 = off (reg m0 .rdi) (24 * pre.length) + BitVec.ofNat 64 (24 * (4 * (cur.length / 8))) :=
    ev_vB hv hn hN
  have e26 : g' 26 = off (reg m0 .rdi) (24 * pre.length) + BitVec.ofNat 64 (24 * (7 * (cur.length / 8))) :=
    ev_vC hv hn hN
  refine to_cut hpre hS hA hA0 hAd hm hpc hok hl rfl rfl rfl (lp_regOk hpre hlen h33 e20 e25 e26) lp_ro
    (fun q hq => ?_) (fun q hq => bd0_ok (b := g' 17) rfl (frame_al hpre hS hA).1 (frame_al hpre hS hA).2 q hq) hP
  simp only [lp, List.mem_cons, List.not_mem_nil, or_false] at hq
  have hb1 : (lp.envAt k g' st'.data).base 1 = g' 20 := rfl
  have hb2 : (lp.envAt k g' st'.data).base 2 = g' 25 := rfl
  have hb3 : (lp.envAt k g' st'.data).base 3 = g' 26 := rfl
  rcases hq with rfl | rfl | rfl
  · show g' 20 = _ + _
    rw [hb1, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  · show (vBOf (.var 20) (.var 21)).eval (lp.envAt k g' st'.data) = _
    rw [hb2, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, e25]
    exact ev_vB (v := .var 20) e20 e21 hN
  · show (vCOf (.var 20) (.var 21)).eval (lp.envAt k g' st'.data) = _
    rw [hb3, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, e26]
    exact ev_vC (v := .var 20) e20 e21 hN
end

end

end ProverAsm.Bus.X64.Sort.QsP
