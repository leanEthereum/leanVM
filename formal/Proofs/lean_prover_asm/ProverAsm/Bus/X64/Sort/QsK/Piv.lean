module

public import ProverAsm.Bus.X64.Sort.QsK.Head

/-!
# The 16-byte quicksorts: into a partition's start

`to_pc`: a leaf into a partition's start (`pl0`, `pl1`, `plA`, `pe0`, `pe1`, `peA`), the pivot `cur[i]` chosen:
`v[0..2)` region 1, the pivot region 2 (`i ≥ 2`) or at `16 i` in region 1 (`PosK`).
-/

namespace ProverAsm.Bus.X64.Sort.QsK

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Model.Sort
open ProverAsm.Bus.X64.Sort.Qs
open ProverAsm.Bus.X64.LayoutTables (rsp_sub)

set_option Elab.async false

@[expose] public section

/-- The pivot's region and offset in a partition's start (`pc s i r o`): `v[0]` or `v[1]` in region 1, or region 2. -/
def PosK (r : Nat) (o : Int) (i : Nat) : Prop := (r = 2 ∧ o = 0 ∧ 2 ≤ i) ∨ (r = 1 ∧ o = 16 * (i : Int) ∧ i ≤ 1)

section
variable [Host] {Le : T → T → Prop} {rt : Runtime} {S L k : Nat} {σ : RtState} {xs : List T} {m0 : MachineData}
  {s : Shape} {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}

/-- **A leaf into a partition's start** `pc s i0 r o`, the pivot `cur[i]` at `PosK r o i`. -/
theorem to_pc (hs : FrameOk s) (hpre : Pre Le rt S L σ xs m0) (hS : s.F ≤ S) (hA : AtK s k S σ xs m0 A P g st)
    (hA0 : A.rs[0]? = some (17, s.F + 8)) (hAd : ∀ q ∈ A.dirty, q = (0, 0, s.F)) {Sy : SState}
    (hm : Match (A.envAt k g st.data) Sy st'.data) {i0 r : Nat} {o : Int} (hr : r = 1 ∨ r = 2)
    (hpc : st'.pc = Host.addrOf (k + (pc s i0 r o).i)) {σ' : List (Nat × Sym)} {lim : List (Nat × Nat × Nat)}
    (hok : edgeOk2 σ' A (pc s i0 r o) 1 Sy lim = true) (hl : LimOk 16 s.F xs m0 A g lim)
    (h29 : al29 (pc s i0 r o) σ' = true) {Q : List T → List T → Nat → Prop}
    (hQ : ∀ pre cur i, Q pre cur i → PosK r o i)
    (hP : Piv PairAt 16 Le rt S L σ xs m0 Q (gOf σ' (A.envAt k g st.data)) st'.data) :
    AtK s k S σ xs m0 (pc s i0 r o) (Piv PairAt 16 Le rt S L σ xs m0 Q) (gOf σ' (A.envAt k g st.data)) st' := by
  set E := A.envAt k g st.data with hE
  set g' := gOf σ' E with hg'
  obtain ⟨-, h33, -, σc, pre, cur, i, -, ⟨-, hperm, -, e20, e21, -⟩, hi, e24, hq⟩ := id hP
  have hpos := hQ _ _ _ hq
  have hlb := len_bound hpre
  have hend := slice_end hpre.1.1
  have hlen : pre.length + cur.length = xs.length := by simpa using hperm.length_eq
  have hc : 33 ≤ cur.length := by
    rw [e21, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h33; exact h33
  have h17 : g' 17 = g 17 := by show (sv _ 17).eval E = _; rw [sv_low2 hok (by decide)]; rfl
  have e29 : r = 2 → g' 29 = g' 20 + g' 24 := fun h2 => by
    subst h2
    simp only [al29, pc, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at h29
    rcases h29 with h | h
    · simp at h
    · show (sv _ 29).eval E = _; rw [h, ev_add]; rfl
  have t20 : (g' 20).toNat = (reg m0 .rdi).toNat + 16 * pre.length := by
    rw [e20, off, toNat_add_ofNat _ _ (by omega)]
  have t24 : (g' 24).toNat = 16 * i := by rw [e24, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have s20 : InSl 16 xs m0 (g' 20) 32 := ⟨16 * pre.length, by omega, by rw [e20]⟩
  have s29 : InSl 16 xs m0 (g' 20 + g' 24) 16 :=
    ⟨16 * pre.length + 16 * i, by omega, by rw [e20, e24, off, addr_add]⟩
  have hrs : (pc s i0 r o).rs = rs0 s ++ [(20, 32)] ++ (if r = 2 then [(29, 16)] else []) := rfl
  have hreg : ∀ j, 1 ≤ j → ∀ b n, ((pc s i0 r o).regions g')[j]? = some (b, n) →
      (j = 1 ∧ b = g' 20 ∧ n = 32) ∨ (j = 2 ∧ r = 2 ∧ b = g' 29 ∧ n = 16) := fun j hj b n hb => by
    rw [Cut.regions_get, hrs] at hb
    rcases hr with rfl | rfl
    · match j, hj, hb with
      | 1, _, hb => simp only [rs0] at hb; simp at hb; exact .inl ⟨rfl, hb.1.symm, hb.2.symm⟩
      | j + 2, _, hb => simp [rs0] at hb
    · match j, hj, hb with
      | 1, _, hb => simp only [rs0] at hb; simp at hb; exact .inl ⟨rfl, hb.1.symm, hb.2.symm⟩
      | 2, _, hb => simp only [rs0] at hb; simp at hb; exact .inr ⟨rfl, rfl, hb.1.symm, hb.2.symm⟩
      | j + 3, _, hb => simp [rs0] at hb
  have hborn : ∀ j, (j = 1 ∨ (j = 2 ∧ r = 2)) → j ∈ (pc s i0 r o).born := fun j hj => by
    rcases hj with rfl | ⟨rfl, rfl⟩
    · show 1 ∈ (if r = 2 then [1, 2] else [1]); split <;> simp
    · show 2 ∈ (if 2 = 2 then [1, 2] else [1]); simp
  refine to_cut hpre hS hA hA0 hAd hm hpc hok hl rfl rfl h17 (fun j hj b n hb => ?_)
    (fun j j2 b n b2 n2 hj hj2 hne hb hb2 _ => ?_) (fun q hq => ?_) (bd_at hs hpre hS hA rfl h17 rfl) hP
  · rcases hreg j hj b n hb with ⟨rfl, rfl, rfl⟩ | ⟨rfl, h2, rfl, rfl⟩
    · exact regOk_of_sl hpre s20 (by decide) (hborn 1 (.inl rfl))
    · rw [e29 h2]; exact regOk_of_sl hpre s29 (by decide) (hborn 2 (.inr ⟨rfl, h2⟩))
  · rcases hreg j hj b n hb with ⟨rfl, rfl, rfl⟩ | ⟨rfl, h2, rfl, rfl⟩ <;>
      rcases hreg j2 hj2 b2 n2 hb2 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, h2', rfl, rfl⟩
    · exact absurd rfl hne
    · have hi2 : 2 ≤ i := by rcases hpos with h | h <;> omega
      rw [e29 h2']
      unfold Apart
      rw [BitVec.toNat_add, t20, t24, Nat.mod_eq_of_lt (by omega)]
      omega
    · have hi2 : 2 ≤ i := by rcases hpos with h | h <;> omega
      rw [e29 h2]
      unfold Apart
      rw [BitVec.toNat_add, t20, t24, Nat.mod_eq_of_lt (by omega)]
      omega
    · exact absurd rfl hne
  · have hal : (pc s i0 r o).aliases = [(.var 20, 1, 0), (pvA, r, o)] := rfl
    rw [hal] at hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    have hb : ∀ j b n, ((pc s i0 r o).regions g')[j]? = some (b, n) →
        ((pc s i0 r o).envAt k g' st'.data).base j = b := fun j b n h => Env.base_eq h
    have hpv : (pvA.eval ((pc s i0 r o).envAt k g' st'.data)) = g' 20 + g' 24 := by
      rw [pvA, ev_add]; rfl
    rcases hq with rfl | rfl
    · show g' 20 = _
      rw [hb 1 (g' 20) 32 (by rw [Cut.regions_get, hrs]; rcases hr with rfl | rfl <;> rfl),
        show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    · show pvA.eval _ = _
      rw [hpv]
      rcases hpos with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩
      · rw [hb 2 (g' 29) 16 (by rw [Cut.regions_get, hrs]; rfl), show BitVec.ofInt 64 0 = 0#64 from rfl,
          BitVec.add_zero, e29 rfl]
      · rw [hb 1 (g' 20) 32 (by rw [Cut.regions_get, hrs]; rfl), e24]
        congr 1

/-- **A leaf into the ancestor test** `anC s born`, its regions the pivot (region 1) and the ancestor pivot (region 2,
born when a pivot the function placed). -/
theorem to_an (hs : FrameOk s) (hpre : Pre Le rt S L σ xs m0) (hS : s.F ≤ S) (hA : AtK s k S σ xs m0 A P g st)
    (hA0 : A.rs[0]? = some (17, s.F + 8)) (hAd : ∀ q ∈ A.dirty, q = (0, 0, s.F)) {Sy : SState}
    (hm : Match (A.envAt k g st.data) Sy st'.data) {born : Bool}
    (hpc : st'.pc = Host.addrOf (k + (anC s born).i)) {σ' : List (Nat × Sym)} {lim : List (Nat × Nat × Nat)}
    (hok : edgeOk2 σ' A (anC s born) 1 Sy lim = true) (hl : LimOk 16 s.F xs m0 A g lim)
    (h29 : al29 (anC s born) σ' = true)
    (hP : Qs.PAn PairAt 16 Le rt S L σ xs m0 born (gOf σ' (A.envAt k g st.data)) st'.data) :
    AtK s k S σ xs m0 (anC s born) (Qs.PAn PairAt 16 Le rt S L σ xs m0 born) (gOf σ' (A.envAt k g st.data)) st' := by
  set E := A.envAt k g st.data with hE
  set g' := gOf σ' E with hg'
  obtain ⟨-, h33, -, σc, pre, cur, i, -, ⟨-, hperm, -, e20, e21, hanc⟩, hi, e24, h23, hborn⟩ := id hP
  have hlb := len_bound hpre
  have hend := slice_end hpre.1.1
  have hlen : pre.length + cur.length = xs.length := by simpa using hperm.length_eq
  have h17 : g' 17 = g 17 := by show (sv _ 17).eval E = _; rw [sv_low2 hok (by decide)]; rfl
  have e29 : g' 29 = g' 20 + g' 24 := by
    have hrs' : (anC s born).rs = rs0 s ++ [(29, 16), (23, 16)] := rfl
    simp only [al29, hrs', Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at h29
    rcases h29 with h | h
    · simp [rs0] at h
    · show (sv _ 29).eval E = _; rw [h, ev_add]; rfl
  have s29 : InSl 16 xs m0 (g' 29) 16 :=
    ⟨16 * pre.length + 16 * i, by omega, by rw [e29, e20, e24, off, addr_add]⟩
  have hrs : (anC s born).rs = rs0 s ++ [(29, 16), (23, 16)] := rfl
  have hreg : ∀ j, 1 ≤ j → ∀ b n, ((anC s born).regions g')[j]? = some (b, n) →
      (j = 1 ∧ b = g' 29 ∧ n = 16) ∨ (j = 2 ∧ b = g' 23 ∧ n = 16) := fun j hj b n hb => by
    rw [Cut.regions_get, hrs] at hb
    match j, hj, hb with
    | 1, _, hb => simp only [rs0] at hb; simp at hb; exact .inl ⟨rfl, hb.1.symm, hb.2.symm⟩
    | 2, _, hb => simp only [rs0] at hb; simp at hb; exact .inr ⟨rfl, hb.1.symm, hb.2.symm⟩
    | j + 3, _, hb => simp [rs0] at hb
  refine to_cut hpre hS hA hA0 hAd hm hpc hok hl rfl rfl h17 (fun j hj b n hb => ?_)
    (fun j j2 b n b2 n2 hj hj2 hne hb hb2 hro => ?_) (fun q hq => ?_) (bd_at hs hpre hS hA rfl h17 rfl) hP
  · rcases hreg j hj b n hb with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact regOk_of_sl hpre s29 (by decide) (by show 1 ∈ (if born = true then [1, 2] else [1]); cases born <;> simp)
    · rcases hanc with h0 | ⟨hpre0, ha, -, p, hp, -⟩ | ⟨hpre0, ha⟩
      · exact absurd h0 h23
      · -- the entry's ancestor pivot, outside the slice and the stack
        have hb2 : born = false := by
          cases born
          · rfl
          · exact absurd hpre0 (hborn.mp rfl)
        subst hb2
        have hS0 : S ≤ (rspOf m0).toNat := hpre.1.1.1.1.1
        have hS1 : (rspOf m0).toNat + 8 ≤ 2 ^ 64 := hpre.1.1.1.1.2.1
        obtain ⟨hr1, hpw⟩ := hpre.1.2.2.1 (by rw [← ha]; exact h23)
        obtain ⟨⟨hnw0, hap0⟩, hown, -⟩ := hr1 _ (List.mem_cons_of_mem _ List.mem_cons_self)
        have hnw : (reg m0 .rdx).toNat + 16 ≤ 2 ^ 64 := hnw0
        have hap : Apart (reg m0 .rdx) 16 (rspOf m0 - BitVec.ofNat 64 S) (S + 8) := hap0
        have happ : Apart (reg m0 .rdi) (16 * xs.length) (reg m0 .rdx) 16 := by
          simpa using hpw
        have hmap := pairAt_mapped _ _ _ hp
        unfold Apart at hap happ
        rw [rsp_sub hS0] at hap
        rw [ha]
        rw [ha] at hmap
        refine ⟨by decide, hnw0, fun h => absurd h (by show 2 ∉ (if false = true then [1, 2] else [1]); simp),
          fun _ t ht => ⟨fun hout => ?_, hmap t ht, fun hsr => ?_⟩⟩
        · have et : (reg m0 .rdx + BitVec.ofNat 64 t).toNat = (reg m0 .rdx).toNat + t :=
            toNat_add_ofNat _ _ (by omega)
          rcases hout with h | h | h
          · exact hown t ht h
          · rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0, et] at h
            omega
          · rw [inRange_iff (by omega), et] at h
            omega
        · have et : (reg m0 .rdx + BitVec.ofNat 64 t).toNat = (reg m0 .rdx).toNat + t :=
            toNat_add_ofNat _ _ (by omega)
          unfold scratchRet at hsr
          rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0, et] at hsr
          omega
      · have hb2 : born = true := hborn.mpr hpre0
        subst hb2
        have hpl : 0 < pre.length := List.length_pos_iff.mpr hpre0
        exact regOk_of_sl hpre ⟨16 * (pre.length - 1), by omega, by rw [ha]⟩ (by decide)
          (by show 2 ∈ (if true = true then [1, 2] else [1]); simp)
  · exfalso
    have hro' : (anC s born).ro = [1, 2] := rfl
    rw [hro'] at hro
    rcases hreg j hj b n hb with ⟨rfl, -, -⟩ | ⟨rfl, -, -⟩ <;>
      rcases hreg j2 hj2 b2 n2 hb2 with ⟨rfl, -, -⟩ | ⟨rfl, -, -⟩ <;> simp at hro
  · have hal : (anC s born).aliases = [(pvA, 1, 0), (.var 23, 2, 0)] := rfl
    rw [hal] at hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    have hb : ∀ j b n, ((anC s born).regions g')[j]? = some (b, n) →
        ((anC s born).envAt k g' st'.data).base j = b := fun j b n h => Env.base_eq h
    rcases hq with rfl | rfl
    · show pvA.eval _ = _
      rw [pvA, ev_add, hb 1 (g' 29) 16 (by rw [Cut.regions_get, hrs]; rfl), show BitVec.ofInt 64 0 = 0#64 from rfl,
        BitVec.add_zero, e29]
      rfl
    · show g' 23 = _
      rw [hb 2 (g' 23) 16 (by rw [Cut.regions_get, hrs]; rfl), show BitVec.ofInt 64 0 = 0#64 from rfl,
        BitVec.add_zero]
end

end

end ProverAsm.Bus.X64.Sort.QsK
