module

public import ProverAsm.Bus.X64.Sort.QsL.Facts

/-!
# A Lomuto `quicksort`: the loop's head

The code's tests (`ult_lit`, `cond_lim0`, `cond_zero`, `ev_dec32`). `lp`'s regions (`lp_regOk`: the median's
candidates, elements of `cur`, born, read only) and candidates (`lp_cand`); the pivot below `64` elements, the
code's two `cmov`s over the candidates (`pick3`, `lp_piv`); a leaf into `lp` (`to_lp`).
-/

namespace ProverAsm.Bus.X64.Sort.QsL

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Model.Sort
open ProverAsm.Bus.X64.Sort.Qs

set_option Elab.async false

@[expose] public section

/-! ## The code's tests -/

section
variable [Kraken.Labels] {E : Env}

/-- An unsigned comparison with a literal. -/
theorem ult_lit {a : Sym} {n c : Nat} (ha : a.eval E = BitVec.ofNat 64 n) (hn : n < 2 ^ 64) (hc : c < 2 ^ 64) :
    (SBool.cmp .ult .W64 a (.lit c)).eval E = decide (n < c) := by
  rw [ev_ult, ha, ev_lit, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt hc]

theorem ev_sub (a b : Sym) : (Sym.bin .sub .W64 a b).eval E = a.eval E - b.eval E := by
  show BinOp.apply .sub .W64 (a.eval E) (b.eval E) = _
  simp only [BinOp.apply, low_W64, ext_W64]

theorem ev_q8 {a : Sym} {n : Nat} (ha : a.eval E = BitVec.ofNat 64 n) (hn : n < 2 ^ 64) :
    (q8Of a).eval E = BitVec.ofNat 64 (n / 8) := by
  show BinOp.apply .shr .W64 (a.eval E) (BitVec.ofNat 64 3) = _
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, low, ext, shiftCount, shiftMask, Width.bits, BitVec.setWidth_eq, BitVec.toNat_ofNat]
  rw [ha, show (BitVec.setWidth 8 3#64).toNat &&& 63 = 3 by decide, BitVec.ushiftRight_eq,
    BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hn)]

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

end

/-! ## Into the loop's head -/

section
variable [Host] {s : Shape} {α : Type} {E : Elem α s.sz s.ko} {rt : Runtime} {S L k : Nat} {σ : RtState}
  {xs : List α} {m0 : MachineData}
  {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}

/-- The slice's length bound. -/
theorem len_bound (hpre : Pre s E rt S L σ xs m0) : s.sz * xs.length < 2 ^ 63 := hpre.1.1.2.2.2.2.2.1

/-- The frame's base: 8 past a multiple of 16, its 104 bytes below `2^64`. -/
theorem frame_al (hpre : Pre s E rt S L σ xs m0) (hS : 96 ≤ S) (hA : AtP s k S σ xs m0 A P g st) :
    ((g 17).toNat + 8) % 16 = 0 ∧ (g 17).toNat + 104 ≤ 2 ^ 64 := by
  obtain ⟨h1, h2, h3⟩ := frame_bounds hpre hS hA
  have : S ≤ (rspOf m0).toNat := hpre.1.1.1.1.1
  omega

/-- A cut's frame facts, from its region 0. -/
theorem bd_of (hs : ShapeOk s) (hpre : Pre s E rt S L σ xs m0) (hS : 96 ≤ S) (hA : AtP s k S σ xs m0 A P g st)
    {B : Cut2} (hB0 : B.rs[0]? = some (17, 104)) (hBb : B.bounds = s.bounds) {g' : Nat → BitVec 64}
    (h17 : g' 17 = g 17) (d : MachineData) :
    ∀ q ∈ B.bounds, (q.1.eval (B.envAt k g' d)).toNat < q.2 := by
  have hal := frame_al hpre hS hA
  rw [← h17] at hal
  intro q hq
  rw [hBb] at hq
  exact hs.hbd _ (g' 17) (by show (B.regions g')[0]? = _; rw [Cut.regions_get, hB0]; rfl) hal.1 hal.2 q hq

/-- **`lp`'s regions**: `v[0]`, `v[4 (n / 8)]`, `v[7 (n / 8)]` of `cur`, after `pre`, born, read only. -/
theorem lp_regOk (hpre : Pre s E rt S L σ xs m0) (hsz : 0 < s.sz) {g : Nat → BitVec 64} {pre cur : List α}
    (hlen : (pre ++ cur).length = xs.length) (h33 : 33 ≤ cur.length)
    (e20 : g 20 = off (reg m0 .rdi) (s.sz * pre.length))
    (e25 : g 25 = off (reg m0 .rdi) (s.sz * pre.length) + BitVec.ofNat 64 (s.sz * (4 * (cur.length / 8))))
    (e26 : g 26 = off (reg m0 .rdi) (s.sz * pre.length) + BitVec.ofNat 64 (s.sz * (7 * (cur.length / 8)))) :
    ∀ r, 1 ≤ r → ∀ b n, ((lp s).regions g)[r]? = some (b, n) → RegOk s.sz 96 S σ xs m0 (lp s) r b n := by
  have hl' : pre.length + cur.length = xs.length := by simpa using hlen
  have sl : ∀ j, j < cur.length →
      InSl s.sz xs m0 (off (reg m0 .rdi) (s.sz * pre.length) + BitVec.ofNat 64 (s.sz * j)) s.sz :=
    fun j hj => ⟨s.sz * pre.length + s.sz * j, by
      have := Nat.mul_le_mul_left s.sz (show pre.length + j + 1 ≤ xs.length by omega)
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_one] at this; omega, by rw [off, addr_add]⟩
  intro r hr b n hb
  have hregs : ((lp s).regions g) = [(g 17, 104), (g 20, s.sz), (g 25, s.sz), (g 26, s.sz)] := rfl
  rw [hregs] at hb
  match r, hb with
  | 1, hb =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb).symm
    exact regOk_of_sl hpre (by rw [e20]; have := sl 0 (by omega); simpa using this) hsz (by simp [lp])
  | 2, hb =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb).symm
    exact regOk_of_sl hpre (by rw [e25]; exact sl _ (by omega)) hsz (by simp [lp])
  | 3, hb =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb).symm
    exact regOk_of_sl hpre (by rw [e26]; exact sl _ (by omega)) hsz (by simp [lp])

omit [Host] in
/-- `lp`'s regions beyond the frame are read only. -/
theorem lp_ro {g : Nat → BitVec 64} : ∀ r r2 b n b2 n2, 1 ≤ r → 1 ≤ r2 → r ≠ r2 →
    ((lp s).regions g)[r]? = some (b, n) → ((lp s).regions g)[r2]? = some (b2, n2) →
    (r ∉ (lp s).ro ∨ r2 ∉ (lp s).ro) → Apart b n b2 n2 := by
  intro r r2 b n b2 n2 hr hr2 hne hb hb2 hro
  have hregs : ((lp s).regions g) = [(g 17, 104), (g 20, s.sz), (g 25, s.sz), (g 26, s.sz)] := rfl
  rw [hregs] at hb hb2
  have h1 : r < 4 := by
    by_contra h; rw [List.getElem?_eq_none (by simp; omega)] at hb; cases hb
  have h2 : r2 < 4 := by
    by_contra h; rw [List.getElem?_eq_none (by simp; omega)] at hb2; cases hb2
  exfalso
  simp only [lp] at hro
  rcases hro with h | h <;> apply h <;> simp <;> omega

/-- `lp`'s candidates, from its aliases. -/
theorem lp_cand (hs : ShapeOk s) (hA : AtP s k S σ xs m0 (lp s) P g st) {n : Nat}
    (h21 : g 21 = BitVec.ofNat 64 n) (hn : n < 2 ^ 60) :
    g 25 = g 20 + BitVec.ofNat 64 (s.sz * (4 * (n / 8))) ∧ g 26 = g 20 + BitVec.ofNat 64 (s.sz * (7 * (n / 8))) := by
  have h2 := hA.m.aliases s.vB 2 0 hs.hal.1
  have h3 := hA.m.aliases s.vC 3 0 hs.hal.2
  have b2 : ((lp s).envAt k g st.data).base 2 = g 25 := rfl
  have b3 : ((lp s).envAt k g st.data).base 3 = g 26 := rfl
  rw [b2, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero] at h2
  rw [b3, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero] at h3
  exact ⟨h2.symm.trans (hs.hvB _ (.var 20) (.var 21) _ n rfl h21 hn), h3.symm.trans
    (hs.hvC _ (.var 20) (.var 21) _ n rfl h21 hn)⟩

/-- **The pivot below `64` elements**: `v[0]`, `v[4 (n / 8)]` or `v[7 (n / 8)]`, as an offset. -/
theorem lp_piv (hs : ShapeOk s) {n : Nat}
    (h21 : g 21 = BitVec.ofNat 64 n) (hn : n < 2 ^ 60) (h33 : 33 ≤ n) {x : Sym} (hx : pick3 s x = true) :
    ∃ i, i < n ∧ (i = 0 ∨ 2 ≤ i) ∧ x.eval ((lp s).envAt k g st.data) = BitVec.ofNat 64 (s.sz * i) := by
  obtain ⟨c1, c2, rfl⟩ := pick3_spec hx
  have hB := hs.hvB ((lp s).envAt k g st.data) (.var 20) (.var 21) _ n rfl h21 hn
  have hC := hs.hvC ((lp s).envAt k g st.data) (.var 20) (.var 21) _ n rfl h21 hn
  have hite : (Sym.ite c1 (.var 20) (.ite c2 s.vC s.vB)).eval ((lp s).envAt k g st.data) =
      if c1.eval ((lp s).envAt k g st.data) then g 20 else
        if c2.eval ((lp s).envAt k g st.data) then s.vC.eval ((lp s).envAt k g st.data) else
          s.vB.eval ((lp s).envAt k g st.data) := rfl
  have h20 : (Sym.var 20).eval ((lp s).envAt k g st.data) = g 20 := rfl
  rw [ev_sub, hite, h20]
  by_cases h1 : c1.eval ((lp s).envAt k g st.data) = true
  · simp only [h1, ↓reduceIte]; exact ⟨0, by omega, .inl rfl, by rw [BitVec.sub_self, Nat.mul_zero]⟩
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : c2.eval ((lp s).envAt k g st.data) = true
    · simp only [h2, ↓reduceIte]
      rw [Shape.vC, hC, BitVec.add_comm, h20, BitVec.add_sub_cancel]
      exact ⟨7 * (n / 8), by omega, .inr (by omega), rfl⟩
    · simp only [h2, Bool.false_eq_true, ↓reduceIte]
      rw [Shape.vB, hB, BitVec.add_comm, h20, BitVec.add_sub_cancel]
      exact ⟨4 * (n / 8), by omega, .inr (by omega), rfl⟩

/-- **A leaf into `lp`**: `cur` at ghost 20, of `n ≥ 33` elements (ghost 21) after `pre`, the candidates' ghosts. -/
theorem to_lp (hs : ShapeOk s) (hpre : Pre s E rt S L σ xs m0) (hS : 96 ≤ S) (hA : AtP s k S σ xs m0 A P g st)
    (hA0 : A.rs[0]? = some (17, 104)) (hAd : ∀ q ∈ A.dirty, q = (0, 0, 96)) {Sy : SState}
    (hm : Match (A.envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + s.iLp))
    {σ' : List (Nat × Sym)} {limW : List (Nat × Nat × Nat)} (hok : edgeOk2 σ' A (lp s) 1 Sy limW = true)
    (hl : LimOk s.sz 96 xs m0 A g limW) {pre cur : List α} (hlen : (pre ++ cur).length = xs.length)
    (h17 : gOf σ' (A.envAt k g st.data) 17 = g 17)
    (e20 : gOf σ' (A.envAt k g st.data) 20 = off (reg m0 .rdi) (s.sz * pre.length))
    (e21 : gOf σ' (A.envAt k g st.data) 21 = BitVec.ofNat 64 cur.length)
    (e25 : gOf σ' (A.envAt k g st.data) 25 =
      off (reg m0 .rdi) (s.sz * pre.length) + BitVec.ofNat 64 (s.sz * (4 * (cur.length / 8))))
    (e26 : gOf σ' (A.envAt k g st.data) 26 =
      off (reg m0 .rdi) (s.sz * pre.length) + BitVec.ofNat 64 (s.sz * (7 * (cur.length / 8))))
    (h33 : 33 ≤ cur.length)
    (hP : PLp E.At s.sz E.Le rt S L σ xs m0 (gOf σ' (A.envAt k g st.data)) st'.data) :
    AtP s k S σ xs m0 (lp s) (PLp E.At s.sz E.Le rt S L σ xs m0) (gOf σ' (A.envAt k g st.data)) st' := by
  have hlb := len_bound hpre
  have hl' : pre.length + cur.length = xs.length := by simpa using hlen
  have hN : cur.length < 2 ^ 60 := by
    have := Nat.mul_le_mul_right xs.length hs.sz8
    omega
  have hB0 : (lp s).rs[0]? = some (17, 104) := rfl
  have hBd : (lp s).dirty = frD := rfl
  have hreg := lp_regOk (s := s) (S := S) (σ := σ) hpre (by have := hs.sz8; omega) hlen h33 e20 e25 e26
  have hbd := bd_of hs hpre hS hA hB0 rfl h17 st'.data
  refine to_cut hpre hS hA hA0 hAd hm (by rw [show (lp s).i = s.iLp from rfl]; exact hpc) hok hl hB0 hBd h17 hreg lp_ro
    (fun q hq => ?_) hbd hP
  simp only [lp, List.mem_cons, List.not_mem_nil, or_false] at hq
  have hb1 : ((lp s).envAt k (gOf σ' (A.envAt k g st.data)) st'.data).base 1 = (gOf σ' (A.envAt k g st.data)) 20 := rfl
  have hb2 : ((lp s).envAt k (gOf σ' (A.envAt k g st.data)) st'.data).base 2 = (gOf σ' (A.envAt k g st.data)) 25 := rfl
  have hb3 : ((lp s).envAt k (gOf σ' (A.envAt k g st.data)) st'.data).base 3 = (gOf σ' (A.envAt k g st.data)) 26 := rfl
  have v20 : ((lp s).envAt k (gOf σ' (A.envAt k g st.data)) st'.data).vars 20 = (gOf σ' (A.envAt k g st.data)) 20 := rfl
  have v21 : ((lp s).envAt k (gOf σ' (A.envAt k g st.data)) st'.data).vars 21 = BitVec.ofNat 64 cur.length := e21
  rcases hq with rfl | rfl | rfl
  · show (gOf σ' (A.envAt k g st.data)) 20 = _ + _
    rw [hb1, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  · show s.vB.eval _ = _
    rw [Shape.vB, hb2, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, e25, hs.hvB _ (.var 20) (.var 21)
      _ _ v20 v21 hN, e20]
  · show s.vC.eval _ = _
    rw [Shape.vC, hb3, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, e26, hs.hvC _ (.var 20) (.var 21)
      _ _ v20 v21 hN, e20]

end

end

end ProverAsm.Bus.X64.Sort.QsL
