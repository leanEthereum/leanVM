module

public import ProverAsm.Bus.X64.Sort.QsL.Piv

/-!
# `quicksort<(usize, Placement)>`: leaves to the pivot's cuts

From the loop's state with the pivot chosen, element `i` of `cur` (ghost 24, its address ghost 29): `piv_an` to the
ancestor pivot's test (`an` before the first partition, `anB` after), `piv_pl` to the partition by `is_less(x, p)`,
`piv_pe` to the equal partition (`pl r o`, `pe r o`: the pivot `v[0]`, `v[1]` or further).
-/

namespace ProverAsm.Bus.X64.Sort.QsL

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Model.Sort
open ProverAsm.Bus.X64.Sort.Qs

set_option Elab.async false

@[expose] public section

/-- A partition's start, ghost 21 `n`. -/
abbrev PcNext [Host] (s : Shape) {α : Type} [Inhabited α] (E : Elem α s.sz s.ko) (k S L : Nat) (rt : Runtime)
    (σ : RtState) (xs : List α) (m0 : MachineData) (n : BitVec 64) (st : MachineState) : Prop :=
  ∃ eq r o g, AtP s k S σ xs m0 (part s (if eq then s.iPe else s.iPl) r o) (PPc s E rt S L σ xs m0 eq r o) g st ∧
    g 21 = n

/-- Where a pivot's leaf goes: the ancestor test or a partition's start, ghost 21 `n`. -/
def PivNext [Host] (s : Shape) {α : Type} [Inhabited α] (E : Elem α s.sz s.ko) (k S L : Nat) (rt : Runtime)
    (σ : RtState) (xs : List α) (m0 : MachineData) (n : BitVec 64) (st : MachineState) : Prop :=
  (∃ born g, AtP s k S σ xs m0 (anC s born) (PAn E.At s.sz E.Le rt S L σ xs m0 born) g st ∧ g 21 = n) ∨
    PcNext s E k S L rt σ xs m0 n st

section
variable [Host] {s : Shape} {α : Type} {E : Elem α s.sz s.ko} {rt : Runtime} {S L k : Nat} {σ : RtState} {xs : List α}
    {m0 : MachineData}
  {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}

/-- The common hypotheses of a pivot's leaf: the source's state, the target's ghosts. -/
structure PivIn (s : Shape) {α : Type} (E : Elem α s.sz s.ko) (rt : Runtime) (S L : Nat) (σ : RtState) (xs : List α)
    (m0 : MachineData) (g g' : Nat → BitVec 64)
    (d : MachineData) (σc : RtState) (pre cur : List α) (i : Nat) : Prop where
  df : d.df = false
  rt : RtNow s.sz rt S σ xs m0 σc d
  loop : Loop E.At s.sz E.Le xs m0 g d pre cur
  big : 33 ≤ cur.length
  h17 : g' 17 = g 17
  h20 : g' 20 = g 20
  h21 : g' 21 = g 21
  h23 : g' 23 = g 23
  lim : Lim1 L g'
  hi : i < cur.length
  h24 : g' 24 = BitVec.ofNat 64 (s.sz * i)

/-- The pivot's address, ghost 29 when the target cut has it. -/
theorem PivIn.e29 {g g' : Nat → BitVec 64} {d : MachineData} {σc : RtState} {pre cur : List α} {i : Nat}
    (h : PivIn s E rt S L σ xs m0 g g' d σc pre cur i) (h29 : g' 29 = g' 20 + g' 24) :
    g' 29 = off (reg m0 .rdi) (s.sz * (pre.length + i)) := by
  rw [h29, h.h20, h.loop.2.2.2.1, h.h24, off, addr_add, Nat.mul_add]

/-- **To the ancestor pivot's test**, the ancestor pivot not `0`. -/
theorem piv_an [Inhabited α] (hs : ShapeOk s) (hpre : Pre s E rt S L σ xs m0) (hS : 96 ≤ S)
    (hA : AtP s k S σ xs m0 A P g st)
    (hA0 : A.rs[0]? = some (17, 104)) (hAd : ∀ q ∈ A.dirty, q = (0, 0, 96)) {Sy : SState}
    (hm : Match (A.envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + s.iAn))
    {σ' : List (Nat × Sym)} (okA : edgeOk2 σ' A (anC s false) 1 Sy limF = true)
    (okB : edgeOk2 σ' A (anC s true) 1 Sy limF = true)
    {σc : RtState} {pre cur : List α} {i : Nat}
    (h : PivIn s E rt S L σ xs m0 g (gOf σ' (A.envAt k g st.data)) st.data σc pre cur i)
    (h29 : gOf σ' (A.envAt k g st.data) 29 = gOf σ' (A.envAt k g st.data) 20 + gOf σ' (A.envAt k g st.data) 24)
    (ha : g 23 ≠ 0) :
    PivNext s E k S L rt σ xs m0 (g 21) st' := by
  have hlen := h.loop.2.1.length_eq
  have hsz : 0 < s.sz := by have := hs.sz8; omega
  have h23 : gOf σ' (A.envAt k g st.data) 23 ≠ 0 := by rw [h.h23]; exact ha
  have go : ∀ born : Bool, (born = true ↔ pre ≠ []) →
      (∀ r, 1 ≤ r → ∀ b n, ((anC s born).regions (gOf σ' (A.envAt k g st.data)))[r]? = some (b, n) →
        RegOk s.sz 96 S σ xs m0 (anC s born) r b n) →
      edgeOk2 σ' A (anC s born) 1 Sy limF = true → PivNext s E k S L rt σ xs m0 (g 21) st' := fun born hb hreg hok => by
    have hA' := to_piv (Q := fun pre _ _ => gOf σ' (A.envAt k g st.data) 23 ≠ 0 ∧ (born = true ↔ pre ≠ []))
      hpre hsz hS hA hA0 hAd hm (by rw [show (anC s born).i = s.iAn from rfl]; exact hpc) hok h.df h.rt h.loop
      h.big h.h17 h.h20 h.h21 h.h23 h.lim h.hi h.h24 ⟨h23, hb⟩
      rfl rfl hreg an_ro (an_al h29) (bd_of hs hpre hS hA rfl rfl h.h17 _)
    exact .inl ⟨born, _, { hA' with p := hA'.p }, h.h21⟩
  have hanc := h.loop.2.2.2.2.2
  by_cases hp : pre = []
  · rcases hanc with h0 | ⟨-, h1, h2, p, hp', -⟩ | ⟨h1, -⟩
    · exact absurd h0 ha
    · exact go false (by simp [hp]) (an_regOk hpre hsz hlen h.hi (h.e29 h29) (fun h => by cases h)
        fun _ => ⟨h.h23.trans h1, h1 ▸ h2, p, h1 ▸ hp'⟩) okA
    · exact absurd hp h1
  · rcases hanc with h0 | ⟨h1, -⟩ | ⟨-, h1⟩
    · exact absurd h0 ha
    · exact absurd h1 hp
    · exact go true (by simp [hp]) (an_regOk hpre hsz hlen h.hi (h.e29 h29) (fun _ => ⟨hp, h.h23.trans h1⟩)
        fun h => by cases h) okB

omit [Host] in
/-- A partition's start's regions. -/
theorem pc_rs {B : Cut2} {r : Nat} (hB : B.rs = rs0 ++ [(20, 2 * s.sz)] ++ (if r = 2 then [(29, s.sz)] else []))
    (g' : Nat → BitVec 64) :
    B.regions g' = [(g' 17, 104), (g' 20, 2 * s.sz)] ++ (if r = 2 then [(g' 29, s.sz)] else []) := by
  rw [Cut.regions, hB]
  by_cases h : r = 2 <;> simp [h, rs0]

omit [Host] in
/-- The pivot's place in a partition's start, by its index. -/
theorem pos_of (i : Nat) : PosOk s 1 0 i ∨ PosOk s 1 s.sz i ∨ PosOk s 2 0 i := by
  unfold PosOk
  match i with
  | 0 => exact .inl (.inr ⟨rfl, by simp, by omega⟩)
  | 1 => exact .inr (.inl (.inr ⟨rfl, by simp, le_refl _⟩))
  | i + 2 => exact .inr (.inr (.inl ⟨rfl, rfl, by omega⟩))

/-- **To a partition's start** `B` (`pl r o` or `pe r o`): the pivot at `o` of region `r`, `Q` of the loop. -/
theorem to_pc [Inhabited α] (hs : ShapeOk s) (hpre : Pre s E rt S L σ xs m0) (hS : 96 ≤ S)
    (hA : AtP s k S σ xs m0 A P g st)
    (hA0 : A.rs[0]? = some (17, 104)) (hAd : ∀ q ∈ A.dirty, q = (0, 0, 96)) {Sy : SState}
    (hm : Match (A.envAt k g st.data) Sy st'.data) {B : Cut2} (hpc : st'.pc = Host.addrOf (k + B.i))
    {σ' : List (Nat × Sym)} (hok : edgeOk2 σ' A B 1 Sy limF = true) {r : Nat} {o : Int}
    (hB : B.rs = rs0 ++ [(20, 2 * s.sz)] ++ (if r = 2 then [(29, s.sz)] else []))
    (hborn : B.born = if r = 2 then [1, 2] else [1]) (hBd : B.dirty = frD) (hBb : B.bounds = s.bounds)
    (hBa : B.aliases = [(.var 20, 1, 0), (pvA, r, o)])
    {σc : RtState} {pre cur : List α} {i : Nat}
    (h : PivIn s E rt S L σ xs m0 g (gOf σ' (A.envAt k g st.data)) st.data σc pre cur i)
    (h29 : r = 2 → gOf σ' (A.envAt k g st.data) 29 = gOf σ' (A.envAt k g st.data) 20 + gOf σ' (A.envAt k g st.data) 24)
    (hpos : PosOk s r o i) {Q : List α → List α → Nat → Prop} (hQ : Q pre cur i) :
    AtP s k S σ xs m0 B (Piv E.At s.sz E.Le rt S L σ xs m0 Q) (gOf σ' (A.envAt k g st.data)) st' := by
  have hlen := h.loop.2.1.length_eq
  have hsz : 0 < s.sz := by have := hs.sz8; omega
  have hrs := pc_rs hB (gOf σ' (A.envAt k g st.data))
  have e20 : gOf σ' (A.envAt k g st.data) 20 = off (reg m0 .rdi) (s.sz * pre.length) := h.h20.trans h.loop.2.2.2.1
  have hB0 : B.rs[0]? = some (17, 104) := by rw [hB]; rfl
  exact to_piv hpre hsz hS hA hA0 hAd hm hpc hok h.df h.rt h.loop h.big h.h17 h.h20 h.h21 h.h23 h.lim h.hi h.h24 hQ
    hB0 hBd (pc_regOk hpre hsz hrs hborn hlen h.hi (by have := h.big; omega) e20 fun h2 => h.e29 (h29 h2))
    (pc_ap hpre hrs hlen h.hi (fun h2 => by
      rcases hpos with ⟨-, -, h⟩ | ⟨h1, -, -⟩
      · exact h
      · omega) e20 fun h2 => h.e29 (h29 h2))
    (pc_al hBa hrs hpos h.h24 h29)
    (bd_of hs hpre hS hA hB0 hBb h.h17 _)

/-- The ghosts of an edge into a partition's start `P r o`, by the pivot's place: the edge's checks, the loop's
state, the pivot's address in region 2. -/
structure PcIn (s : Shape) (E : Elem α s.sz s.ko) (rt : Runtime) (S L : Nat) (σ : RtState) (xs : List α)
    (m0 : MachineData) (A : Cut2) (k : Nat) (g : Nat → BitVec 64) (d : MachineData) (Sy : SState)
    (P : Nat → Int → Cut2) (σ' : Nat → Int → List (Nat × Sym)) (σc : RtState) (pre cur : List α) (i : Nat) : Prop where
  ok : ∀ r o, PosOk s r o i → edgeOk2 (σ' r o) A (P r o) 1 Sy limF = true
  piv : ∀ r o, PosOk s r o i → PivIn s E rt S L σ xs m0 g (gOf (σ' r o) (A.envAt k g d)) d σc pre cur i
  h29 : ∀ o, PosOk s 2 o i →
    gOf (σ' 2 o) (A.envAt k g d) 29 = gOf (σ' 2 o) (A.envAt k g d) 20 + gOf (σ' 2 o) (A.envAt k g d) 24

/-- **To the partition by `is_less(x, p)`**. -/
theorem piv_pl [Inhabited α] (hs : ShapeOk s) (hpre : Pre s E rt S L σ xs m0) (hS : 96 ≤ S)
    (hA : AtP s k S σ xs m0 A P g st)
    (hA0 : A.rs[0]? = some (17, 104)) (hAd : ∀ q ∈ A.dirty, q = (0, 0, 96)) {Sy : SState}
    (hm : Match (A.envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + s.iPl))
    {σ' : Nat → Int → List (Nat × Sym)} {σc : RtState} {pre cur : List α} {i : Nat}
    (h : PcIn s E rt S L σ xs m0 A k g st.data Sy (pl s) σ' σc pre cur i) :
    PcNext s E k S L rt σ xs m0 (g 21) st' := by
  rcases pos_of i with hp | hp | hp
  · exact ⟨false, 1, 0, _, to_pc hs hpre hS hA hA0 hAd hm (by rw [show (pl s 1 0).i = s.iPl from rfl]; exact hpc)
      (h.ok _ _ hp) rfl rfl rfl rfl rfl (h.piv _ _ hp) (fun h2 => absurd h2 (by decide)) hp ⟨hp, fun h => nomatch h⟩,
      (h.piv _ _ hp).h21⟩
  · exact ⟨false, 1, s.sz, _, to_pc hs hpre hS hA hA0 hAd hm (by rw [show (pl s 1 s.sz).i = s.iPl from rfl]; exact hpc)
      (h.ok _ _ hp) rfl rfl rfl rfl rfl (h.piv _ _ hp) (fun h2 => absurd h2 (by decide)) hp ⟨hp, fun h => nomatch h⟩,
      (h.piv _ _ hp).h21⟩
  · exact ⟨false, 2, 0, _, to_pc hs hpre hS hA hA0 hAd hm (by rw [show (pl s 2 0).i = s.iPl from rfl]; exact hpc)
      (h.ok _ _ hp) rfl rfl rfl rfl rfl (h.piv _ _ hp) (fun _ => h.h29 _ hp) hp ⟨hp, fun h => nomatch h⟩,
      (h.piv _ _ hp).h21⟩

/-- **To the equal partition**, the pivot at most every element of `cur`. -/
theorem piv_pe [Inhabited α] (hs : ShapeOk s) (hpre : Pre s E rt S L σ xs m0) (hS : 96 ≤ S)
    (hA : AtP s k S σ xs m0 A P g st)
    (hA0 : A.rs[0]? = some (17, 104)) (hAd : ∀ q ∈ A.dirty, q = (0, 0, 96)) {Sy : SState}
    (hm : Match (A.envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + s.iPe))
    {σ' : Nat → Int → List (Nat × Sym)} {σc : RtState} {pre cur : List α} {i : Nat}
    (h : PcIn s E rt S L σ xs m0 A k g st.data Sy (pe s) σ' σc pre cur i)
    (hle : ∀ y ∈ cur, E.Le (cur.getD i default) y) :
    PcNext s E k S L rt σ xs m0 (g 21) st' := by
  rcases pos_of i with hp | hp | hp
  · exact ⟨true, 1, 0, _, to_pc hs hpre hS hA hA0 hAd hm (by rw [show (pe s 1 0).i = s.iPe from rfl]; exact hpc)
      (h.ok _ _ hp) rfl rfl rfl rfl rfl (h.piv _ _ hp) (fun h2 => absurd h2 (by decide)) hp ⟨hp, fun _ => hle⟩,
      (h.piv _ _ hp).h21⟩
  · exact ⟨true, 1, s.sz, _, to_pc hs hpre hS hA hA0 hAd hm (by rw [show (pe s 1 s.sz).i = s.iPe from rfl]; exact hpc)
      (h.ok _ _ hp) rfl rfl rfl rfl rfl (h.piv _ _ hp) (fun h2 => absurd h2 (by decide)) hp ⟨hp, fun _ => hle⟩,
      (h.piv _ _ hp).h21⟩
  · exact ⟨true, 2, 0, _, to_pc hs hpre hS hA hA0 hAd hm (by rw [show (pe s 2 0).i = s.iPe from rfl]; exact hpc)
      (h.ok _ _ hp) rfl rfl rfl rfl rfl (h.piv _ _ hp) (fun _ => h.h29 _ hp) hp ⟨hp, fun _ => hle⟩,
      (h.piv _ _ hp).h21⟩
end

end

end ProverAsm.Bus.X64.Sort.QsL
