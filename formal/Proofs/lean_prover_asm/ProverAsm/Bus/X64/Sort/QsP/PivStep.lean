module

public import ProverAsm.Bus.X64.Sort.QsP.Piv

/-!
# `quicksort<(usize, Placement)>`: leaves to the pivot's cuts

From the loop's state with the pivot chosen, element `i` of `cur` (ghost 24, its address ghost 29): `piv_an` to the
ancestor pivot's test (`an` before the first partition, `anB` after), `piv_pl` to the partition by `is_less(x, p)`,
`piv_pe` to the equal partition (`pl r o`, `pe r o`: the pivot `v[0]`, `v[1]` or further).
-/

namespace ProverAsm.Bus.X64.Sort.QsP

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Model.Sort
open ProverAsm.Bus.X64.Sort.Qs

set_option Elab.async false

@[expose] public section

/-- Where a pivot's leaf goes. -/
def PivNext [Host] (k S L : Nat) (rt : Runtime) (σ : RtState) (xs : List T) (m0 : MachineData) (st : MachineState) :
    Prop :=
  (∃ born g, AtP k S σ xs m0 (anC born) (PAn TripleAt 24 Le rt S L σ xs m0 born) g st) ∨
    (∃ r o g, AtP k S σ xs m0 (pl r o) (PPl rt S L σ xs m0 r o) g st) ∨
    (∃ r o g, AtP k S σ xs m0 (pe r o) (PPe rt S L σ xs m0 r o) g st)

section
variable [Host] {rt : Runtime} {S L k : Nat} {σ : RtState} {xs : List T} {m0 : MachineData}
  {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}

/-- The common hypotheses of a pivot's leaf: the source's state, the target's ghosts. -/
structure PivIn (rt : Runtime) (S L : Nat) (σ : RtState) (xs : List T) (m0 : MachineData) (g g' : Nat → BitVec 64)
    (d : MachineData) (σc : RtState) (pre cur : List T) (i : Nat) : Prop where
  df : d.df = false
  rt : RtNow 24 rt S σ xs m0 σc d
  loop : Loop TripleAt 24 Le xs m0 g d pre cur
  big : 33 ≤ cur.length
  h17 : g' 17 = g 17
  h20 : g' 20 = g 20
  h21 : g' 21 = g 21
  h23 : g' 23 = g 23
  lim : Lim1 L g'
  hi : i < cur.length
  h24 : g' 24 = BitVec.ofNat 64 (24 * i)
  h29 : g' 29 = g' 20 + g' 24

/-- The pivot's address. -/
theorem PivIn.e29 {g g' : Nat → BitVec 64} {d : MachineData} {σc : RtState} {pre cur : List T} {i : Nat}
    (h : PivIn rt S L σ xs m0 g g' d σc pre cur i) :
    g' 29 = off (reg m0 .rdi) (24 * (pre.length + i)) := by
  rw [h.h29, h.h20, h.loop.2.2.2.1, h.h24, off, addr_add, Nat.mul_add]

/-- **To the ancestor pivot's test**, the ancestor pivot not `0`. -/
theorem piv_an (hpre : Pre rt S L σ xs m0) (hS : 96 ≤ S) (hA : AtP k S σ xs m0 A P g st)
    (hA0 : A.rs[0]? = some (17, 104)) (hAd : ∀ q ∈ A.dirty, q = (0, 0, 96)) {Sy : SState}
    (hm : Match (A.envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + 90))
    {σ' : List (Nat × Sym)} (okA : edgeOk2 σ' A an 1 Sy limF = true) (okB : edgeOk2 σ' A anB 1 Sy limF = true)
    {σc : RtState} {pre cur : List T} {i : Nat}
    (h : PivIn rt S L σ xs m0 g (gOf σ' (A.envAt k g st.data)) st.data σc pre cur i) (ha : g 23 ≠ 0) :
    PivNext k S L rt σ xs m0 st' := by
  have hlen := h.loop.2.1.length_eq
  have hal := frame_al hpre hS hA
  rw [← h.h17] at hal
  have hbd : ∀ (B : Cut2), B.bounds = bd0 → B.rs[0]? = some (17, 104) →
      ∀ q ∈ B.bounds, (q.1.eval (B.envAt k (gOf σ' (A.envAt k g st.data)) st'.data)).toNat < q.2 :=
    fun B hb h0 q hq => by
      rw [hb] at hq
      exact bd0_ok (b := gOf σ' (A.envAt k g st.data) 17)
        (by show (B.regions _)[0]? = _; rw [Cut.regions_get, h0]; rfl) hal.1 hal.2 q hq
  have h23 : gOf σ' (A.envAt k g st.data) 23 ≠ 0 := by rw [h.h23]; exact ha
  have go : ∀ born : Bool, (born = true ↔ pre ≠ []) →
      (∀ r, 1 ≤ r → ∀ b n, ((anC born).regions (gOf σ' (A.envAt k g st.data)))[r]? = some (b, n) →
        RegOk 24 96 S σ xs m0 (anC born) r b n) →
      edgeOk2 σ' A (anC born) 1 Sy limF = true → PivNext k S L rt σ xs m0 st' := fun born hb hreg hok => by
    have hA' := to_piv (Q := fun pre _ _ => gOf σ' (A.envAt k g st.data) 23 ≠ 0 ∧ (born = true ↔ pre ≠ []))
      hpre hS hA hA0 hAd hm (by rw [show (anC born).i = 90 by cases born <;> rfl]; exact hpc) hok h.df h.rt h.loop
      h.big h.h17 h.h20 h.h21 h.h23 h.lim h.hi h.h24 ⟨h23, hb⟩
      rfl rfl hreg an_ro (an_al h.h29) (hbd _ rfl rfl)
    exact .inl ⟨born, _, { hA' with p := hA'.p }⟩
  have hanc := h.loop.2.2.2.2.2
  by_cases hp : pre = []
  · rcases hanc with h0 | ⟨-, h1, h2, p, hp', -⟩ | ⟨h1, -⟩
    · exact absurd h0 ha
    · exact go false (by simp [hp]) (an_regOk hpre hlen h.hi h.e29 (fun h => by cases h)
        fun _ => ⟨h.h23.trans h1, h1 ▸ h2, p, h1 ▸ hp'⟩) okA
    · exact absurd hp h1
  · rcases hanc with h0 | ⟨h1, -⟩ | ⟨-, h1⟩
    · exact absurd h0 ha
    · exact absurd h1 hp
    · exact go true (by simp [hp]) (an_regOk hpre hlen h.hi h.e29 (fun _ => ⟨hp, h.h23.trans h1⟩)
        fun h => by cases h) okB
end

end

end ProverAsm.Bus.X64.Sort.QsP
