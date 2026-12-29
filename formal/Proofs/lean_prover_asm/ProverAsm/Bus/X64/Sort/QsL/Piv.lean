module

public import ProverAsm.Bus.X64.Sort.QsL.Head

/-!
# `quicksort<(usize, Placement)>`: into the pivot's cuts

`to_piv`: a leaf that writes only the frame, from the loop's state, to a cut with the pivot chosen (`Piv`). The cuts'
regions: `an` and `anB` (`an_regOk`: the pivot, the ancestor pivot, the entry's (`anc_regOk`) or the last of `pre`),
`pl r o` and `pe r o` (`pl_regOk`: `v[0..2)` and the pivot).
-/

namespace ProverAsm.Bus.X64.Sort.QsL

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Model.Sort
open ProverAsm.Bus.X64.Sort.Qs
open ProverAsm.Bus.X64.LayoutTables (rsp_sub)

set_option Elab.async false

@[expose] public section

section
variable [Host] {s : Shape} {α : Type} {E : Elem α s.sz s.ko} {rt : Runtime} {S L k : Nat} {σ : RtState} {xs : List α}
    {m0 : MachineData}
  {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}

/-- **The entry's ancestor pivot** as a region: outside the outer memory and the stack, data memory. -/
theorem anc_regOk (hpre : Pre s E rt S L σ xs m0) (hsz : 0 < s.sz) {B : Cut2} {r : Nat} (hr : r ∉ B.born)
    (ha0 : reg m0 .rdx ≠ 0)
    {p : α} (hp : E.At m0.dmem (reg m0 .rdx) p) : RegOk s.sz 96 S σ xs m0 B r (reg m0 .rdx) s.sz := by
  obtain ⟨hall, hpw⟩ := hpre.1.2.2.1 ha0
  obtain ⟨⟨hnw, hap⟩, hown, -⟩ := hall _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))
  have hsl : Apart (reg m0 .rdi) (s.sz * xs.length) (reg m0 .rdx) s.sz :=
    List.rel_of_pairwise_cons hpw (List.mem_singleton_self _)
  have hS0 : S ≤ (rspOf m0).toNat := hpre.1.1.1.1.1
  have hS1 : (rspOf m0).toNat + 8 ≤ 2 ^ 64 := hpre.1.1.1.1.2.1
  have hend := slice_end hpre.1.1
  simp only at hnw hap hown
  unfold NoWrap at hnw
  unfold Apart at hap hsl
  rw [rsp_sub hS0] at hap
  refine ⟨hsz, hnw, fun h => absurd h hr, fun _ i hi => ?_⟩
  have ha : (reg m0 .rdx + BitVec.ofNat 64 i).toNat = (reg m0 .rdx).toNat + i := toNat_add_ofNat _ _ (by omega)
  refine ⟨fun h => ?_, E.mapped _ _ _ hp i hi, fun h => ?_⟩
  · rcases h with h | h | h
    · exact hown i hi h
    · rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0, ha] at h; omega
    · rw [inRange_iff (by omega), ha] at h; omega
  · unfold scratchRet at h
    rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0, ha] at h; omega

omit [Host] in
/-- An element's address. -/
theorem el_sl {j n : Nat} (hj : j + n ≤ xs.length) :
    InSl s.sz xs m0 (off (reg m0 .rdi) (s.sz * j)) (s.sz * n) :=
  ⟨s.sz * j, by have := Nat.mul_le_mul_left s.sz hj; rw [Nat.mul_add] at this; omega, rfl⟩

/-- **A leaf to a pivot's cut** that writes only the frame: the loop's state kept, the pivot element `i` of `cur`
(ghost 24), the limit decremented. -/
theorem to_piv (hpre : Pre s E rt S L σ xs m0) (hsz : 0 < s.sz) (hS : 96 ≤ S) (hA : AtP s k S σ xs m0 A P g st)
    (hA0 : A.rs[0]? = some (17, 104)) (hAd : ∀ q ∈ A.dirty, q = (0, 0, 96)) {Sy : SState}
    (hm : Match (A.envAt k g st.data) Sy st'.data) {B : Cut2} (hpc : st'.pc = Host.addrOf (k + B.i))
    {σ' : List (Nat × Sym)} (hok : edgeOk2 σ' A B 1 Sy limF = true) (hdf : st.data.df = false) {σc : RtState}
    {pre cur : List α} (hrt : RtNow s.sz rt S σ xs m0 σc st.data) (hloop : Loop E.At s.sz E.Le xs m0 g st.data pre cur)
    (h33 : 33 ≤ cur.length) (h17 : gOf σ' (A.envAt k g st.data) 17 = g 17)
    (h20 : gOf σ' (A.envAt k g st.data) 20 = g 20) (h21 : gOf σ' (A.envAt k g st.data) 21 = g 21)
    (h23 : gOf σ' (A.envAt k g st.data) 23 = g 23) (hlim : Lim1 L (gOf σ' (A.envAt k g st.data))) {i : Nat}
    (hi : i < cur.length) (h24 : gOf σ' (A.envAt k g st.data) 24 = BitVec.ofNat 64 (s.sz * i))
    {Q : List α → List α → Nat → Prop} (hQ : Q pre cur i) (hB0 : B.rs[0]? = some (17, 104)) (hBd : B.dirty = frD)
    (hreg : ∀ r, 1 ≤ r → ∀ b n, (B.regions (gOf σ' (A.envAt k g st.data)))[r]? = some (b, n) →
      RegOk s.sz 96 S σ xs m0 B r b n)
    (hap : ∀ r r2 b n b2 n2, 1 ≤ r → 1 ≤ r2 → r ≠ r2 → (B.regions (gOf σ' (A.envAt k g st.data)))[r]? = some (b, n) →
      (B.regions (gOf σ' (A.envAt k g st.data)))[r2]? = some (b2, n2) → (r ∉ B.ro ∨ r2 ∉ B.ro) → Apart b n b2 n2)
    (hal : ∀ q ∈ B.aliases, q.1.eval (B.envAt k (gOf σ' (A.envAt k g st.data)) st'.data) =
      (B.envAt k (gOf σ' (A.envAt k g st.data)) st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hbd : ∀ q ∈ B.bounds, (q.1.eval (B.envAt k (gOf σ' (A.envAt k g st.data)) st'.data)).toNat < q.2) :
    AtP s k S σ xs m0 B (Piv E.At s.sz E.Le rt S L σ xs m0 Q) (gOf σ' (A.envAt k g st.data)) st' := by
  obtain ⟨hv, hperm, hdone, e20, e21, hanc⟩ := hloop
  have hw := ww_of_edgeOk2 hok
  obtain ⟨-, -, hrtf⟩ := leaf_so hpre hS hA hA0 hAd hm hw limF_ok
  have hv' := leaf_keep E.moves.local hpre hS hA hA0 hm hw limF_fr hperm.length_eq hv
  have hlb := len_bound hpre
  have hl := hperm.length_eq
  simp only [List.length_append] at hl
  refine to_cut hpre hS hA hA0 hAd hm hpc hok limF_ok hB0 hBd h17 hreg hap hal hbd
    ⟨(Coarsen.df_leaf hm).trans hdf, ?_, hlim, σc, pre, cur, i, hrtf hrt,
      ⟨hv', hperm, hdone, h20.trans e20, h21.trans e21, by rw [h23]; exact hanc⟩, hi, h24, hQ⟩
  have : cur.length < 2 ^ 64 := by
    have := Nat.mul_le_mul_right cur.length (show 1 ≤ s.sz from hsz)
    have := Nat.mul_le_mul_left s.sz (show cur.length ≤ xs.length by omega)
    omega
  rw [h21, e21, BitVec.toNat_ofNat, Nat.mod_eq_of_lt this]
  exact h33


/-- A born element of `cur` (after `pre`) as a region. -/
theorem el_regOk (hpre : Pre s E rt S L σ xs m0) {B : Cut2} {r : Nat} (hr : r ∈ B.born) {pre cur : List α}
    (hlen : (pre ++ cur).length = xs.length) {i m : Nat} (hi : i + m ≤ cur.length) (hm : 0 < m) {b : BitVec 64}
    (hb : b = off (reg m0 .rdi) (s.sz * (pre.length + i))) {nb : Nat} (hnb : nb = s.sz * m) (hsz : 0 < s.sz) :
    RegOk s.sz 96 S σ xs m0 B r b nb := by
  subst hb hnb
  have hl : pre.length + cur.length = xs.length := by simpa using hlen
  exact regOk_of_sl hpre (el_sl (by omega)) (Nat.mul_pos hsz hm) hr

/-- **`an`'s and `anB`'s regions**: the pivot, element `i` of `cur`; the ancestor pivot, the last of `pre` (`born`) or
the entry's. -/
theorem an_regOk (hpre : Pre s E rt S L σ xs m0) (hsz : 0 < s.sz) {born : Bool} {g' : Nat → BitVec 64}
    {pre cur : List α}
    (hlen : (pre ++ cur).length = xs.length) {i : Nat} (hi : i < cur.length)
    (e29 : g' 29 = off (reg m0 .rdi) (s.sz * (pre.length + i)))
    (hB : born = true → pre ≠ [] ∧ g' 23 = off (reg m0 .rdi) (s.sz * (pre.length - 1)))
    (hE : born = false → g' 23 = reg m0 .rdx ∧ reg m0 .rdx ≠ 0 ∧ ∃ p, E.At m0.dmem (reg m0 .rdx) p) :
    ∀ r, 1 ≤ r → ∀ b n, ((anC s born).regions g')[r]? = some (b, n) → RegOk s.sz 96 S σ xs m0 (anC s born) r b n := by
  intro r hr b n hb
  have hregs : (anC s born).regions g' = [(g' 17, 104), (g' 29, s.sz), (g' 23, s.sz)] := rfl
  rw [hregs] at hb
  match r, hb with
  | 1, hb =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb).symm
    exact el_regOk (m := 1) hpre (by cases born <;> simp [anC]) hlen (by omega) (by decide) e29 (Nat.mul_one _).symm hsz
  | 2, hb =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb).symm
    cases born with
    | true =>
      obtain ⟨hne, h23⟩ := hB rfl
      have : pre.length - 1 + 1 = pre.length := by
        have := List.length_pos_of_ne_nil hne; omega
      exact el_regOk (m := 1) (pre := pre.take (pre.length - 1)) (cur := pre.drop (pre.length - 1) ++ cur)
        (i := 0) hpre (by simp [anC]) (by simp at hlen ⊢; omega) (by simp; omega) (by decide) (by rw [h23]; simp)
        (Nat.mul_one _).symm hsz
    | false =>
      obtain ⟨h23, h0, p, hp⟩ := hE rfl
      rw [h23]
      exact anc_regOk hpre hsz (by simp [anC]) h0 hp

omit [Host] in
/-- `an`'s and `anB`'s regions beyond the frame are read only. -/
theorem an_ro {born : Bool} {g' : Nat → BitVec 64} : ∀ r r2 b n b2 n2, 1 ≤ r → 1 ≤ r2 → r ≠ r2 →
    ((anC s born).regions g')[r]? = some (b, n) → ((anC s born).regions g')[r2]? = some (b2, n2) →
    (r ∉ (anC s born).ro ∨ r2 ∉ (anC s born).ro) → Apart b n b2 n2 := by
  intro r r2 b n b2 n2 hr hr2 hne hb hb2 hro
  have hregs : (anC s born).regions g' = [(g' 17, 104), (g' 29, s.sz), (g' 23, s.sz)] := rfl
  rw [hregs] at hb hb2
  have h1 : r < 3 := by
    by_contra h; rw [List.getElem?_eq_none (by simp; omega)] at hb; cases hb
  have h2 : r2 < 3 := by
    by_contra h; rw [List.getElem?_eq_none (by simp; omega)] at hb2; cases hb2
  exfalso
  simp only [anC] at hro
  rcases hro with h | h <;> apply h <;> simp <;> omega

/-- `an`'s and `anB`'s aliases: the pivot at ghost 29, ghost 20 plus ghost 24. -/
theorem an_al {born : Bool} {g' : Nat → BitVec 64} {d : MachineData} (h29 : g' 29 = g' 20 + g' 24) :
    ∀ q ∈ (anC s born).aliases, q.1.eval ((anC s born).envAt k g' d) =
      ((anC s born).envAt k g' d).base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  intro q hq
  simp only [anC, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · show (Sym.bin .add .W64 (.var 20) (.var 24)).eval _ = g' 29 + _
    rw [ev_add, h29, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]; rfl
  · show g' 23 = g' 23 + _
    rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]

/-- **A partition's start's regions** (`pl r o`, `pe r o`): `v[0..2)` of `cur`, and the pivot, element `i ≥ 2`, in
region 2. -/
theorem pc_regOk (hpre : Pre s E rt S L σ xs m0) (hsz : 0 < s.sz) {B : Cut2} {r : Nat} {g' : Nat → BitVec 64}
    (hrs : B.regions g' = [(g' 17, 104), (g' 20, 2 * s.sz)] ++ (if r = 2 then [(g' 29, s.sz)] else []))
    (hborn : B.born = if r = 2 then [1, 2] else [1]) {pre cur : List α}
    (hlen : (pre ++ cur).length = xs.length) {i : Nat} (hi : i < cur.length) (h2 : 2 ≤ cur.length)
    (e20 : g' 20 = off (reg m0 .rdi) (s.sz * pre.length))
    (e29 : r = 2 → g' 29 = off (reg m0 .rdi) (s.sz * (pre.length + i))) :
    ∀ r', 1 ≤ r' → ∀ b n, (B.regions g')[r']? = some (b, n) → RegOk s.sz 96 S σ xs m0 B r' b n := by
  intro r' hr' b n hb
  rw [hrs] at hb
  match r', hb with
  | 1, hb =>
    simp only [List.cons_append, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
      Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    exact el_regOk (m := 2) (i := 0) hpre (by rw [hborn]; split <;> decide) hlen (by omega) (by decide)
      (by rw [e20]; simp) (Nat.mul_comm _ _) hsz
  | 2, hb =>
    by_cases h : r = 2
    · simp only [h, ↓reduceIte, List.cons_append, List.getElem?_cons_succ, List.getElem?_cons_zero,
        List.nil_append, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      exact el_regOk (m := 1) hpre (by simp [hborn, h]) hlen (by omega) (by decide) (e29 h) (Nat.mul_one _).symm hsz
    · simp [h] at hb
  | r' + 3, hb => by_cases h : r = 2 <;> simp [h] at hb

/-- A partition's start's regions beyond the frame are apart: the pivot not in `v[0..2)`. -/
theorem pc_ap (hpre : Pre s E rt S L σ xs m0) {B : Cut2} {r : Nat} {g' : Nat → BitVec 64}
    (hrs : B.regions g' = [(g' 17, 104), (g' 20, 2 * s.sz)] ++ (if r = 2 then [(g' 29, s.sz)] else []))
    {pre cur : List α} (hlen : (pre ++ cur).length = xs.length) {i : Nat} (hi : i < cur.length)
    (hi2 : r = 2 → 2 ≤ i) (e20 : g' 20 = off (reg m0 .rdi) (s.sz * pre.length))
    (e29 : r = 2 → g' 29 = off (reg m0 .rdi) (s.sz * (pre.length + i))) :
    ∀ r1 r2 b n b2 n2, 1 ≤ r1 → 1 ≤ r2 → r1 ≠ r2 → (B.regions g')[r1]? = some (b, n) →
      (B.regions g')[r2]? = some (b2, n2) → (r1 ∉ B.ro ∨ r2 ∉ B.ro) → Apart b n b2 n2 := by
  intro r1 r2 b n b2 n2 h1 h2 hne hb hb2 _
  have hl : pre.length + cur.length = xs.length := by simpa using hlen
  have hend := slice_end hpre.1.1
  have hlb := len_bound hpre
  rw [hrs] at hb hb2
  by_cases hr : r = 2
  · simp only [hr, ↓reduceIte, List.cons_append, List.nil_append] at hb hb2
    have hi2' := hi2 hr
    have m1 : s.sz * (pre.length + i) = s.sz * pre.length + s.sz * i := Nat.mul_add _ _ _
    have m2 : s.sz * (pre.length + i + 1) ≤ s.sz * xs.length := Nat.mul_le_mul_left _ (by omega)
    have m3 : s.sz * 2 ≤ s.sz * i := Nat.mul_le_mul_left _ hi2'
    rw [Nat.mul_add, Nat.mul_one] at m2
    have a1 : (g' 20).toNat = (reg m0 .rdi).toNat + s.sz * pre.length := by
      rw [e20, off, toNat_add_ofNat _ _ (by omega)]
    have a2 : (g' 29).toNat = (reg m0 .rdi).toNat + s.sz * (pre.length + i) := by
      rw [e29 hr, off, toNat_add_ofNat _ _ (by omega)]
    have : r1 < 3 := by
      by_contra h; rw [List.getElem?_eq_none (by simp; omega)] at hb; cases hb
    have : r2 < 3 := by
      by_contra h; rw [List.getElem?_eq_none (by simp; omega)] at hb2; cases hb2
    match r1, r2, hb, hb2 with
    | 1, 2, hb, hb2 =>
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb hb2
      obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := And.intro hb hb2
      unfold Apart; rw [a1, a2]; omega
    | 2, 1, hb, hb2 =>
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb hb2
      obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := And.intro hb hb2
      unfold Apart; rw [a1, a2]; omega
    | 1, 1, _, _ => exact absurd rfl hne
    | 2, 2, _, _ => exact absurd rfl hne
  · simp only [hr, ↓reduceIte, List.cons_append, List.nil_append] at hb hb2
    have : r1 < 2 := by
      by_contra h; rw [List.getElem?_eq_none (by simp; omega)] at hb; cases hb
    have : r2 < 2 := by
      by_contra h; rw [List.getElem?_eq_none (by simp; omega)] at hb2; cases hb2
    omega

/-- A partition's start's aliases: `v` region 1, the pivot (ghost 20 plus ghost 24) at `o` in region `r`. -/
theorem pc_al {B : Cut2} {r : Nat} {o : Int} {g' : Nat → BitVec 64} {d : MachineData}
    (hal : B.aliases = [(.var 20, 1, 0), (pvA, r, o)])
    (hrs : B.regions g' = [(g' 17, 104), (g' 20, 2 * s.sz)] ++ (if r = 2 then [(g' 29, s.sz)] else []))
    {i : Nat} (hpos : PosOk s r o i) (h24 : g' 24 = BitVec.ofNat 64 (s.sz * i)) (h29 : r = 2 → g' 29 = g' 20 + g' 24) :
    ∀ q ∈ B.aliases, q.1.eval (B.envAt k g' d) = (B.envAt k g' d).base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  have hb1 : (B.envAt k g' d).base 1 = g' 20 := by
    show ((B.regions g')[1]?.map (·.1)).getD 0 = _; rw [hrs]; rfl
  intro q hq
  rw [hal] at hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · show g' 20 = _; rw [hb1, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  · show (Sym.bin .add .W64 (.var 20) (.var 24)).eval _ = _
    rw [ev_add]
    show g' 20 + g' 24 = _
    rcases hpos with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, hi1⟩
    · have hb2 : (B.envAt k g' d).base 2 = g' 29 := by
        show ((B.regions g')[2]?.map (·.1)).getD 0 = _; rw [hrs]; rfl
      rw [hb2, h29 rfl, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    · rw [hb1, h24, show (s.sz * (i : Int)) = ((s.sz * i : Nat) : Int) by omega, BitVec.ofInt_natCast]
end

end

end ProverAsm.Bus.X64.Sort.QsL
