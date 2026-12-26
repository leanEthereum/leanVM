module

public import ProverAsm.Bus.X64.Sort.Qs.Rt

/-!
# `quicksort<(usize, Placement)>`: a leaf at a cut

Every cut has the frame as region 0 (`(17, F + 8)`, its dirty range `(0, 0, F)`); its other regions are parts of the slice (born:
the recursion writes the slice, the function's outer memory) or the entry's ancestor pivot (read only, not born). A
leaf writes the frame and regions of the slice (`LimOk`), so the runtime now and the slice's other bytes are kept
(`leaf_so`). `to_cut` takes a leaf to a cut whose regions beyond the frame are such (`RegOk`).
-/

namespace ProverAsm.Bus.X64.Sort.Qs

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Model.Sort
open ProverAsm.Bus.X64.LayoutTables (rsp_sub)

set_option Elab.async false

@[expose] public section

section
variable [Kraken.Labels] {E : Env}

/-- The limit's low 32 bits. -/
theorem ev_trunc32 (a : Sym) : ((Sym.un .trunc .W32 a).eval E).toNat = (a.eval E).toNat % 2 ^ 32 := by
  show (UnOp.apply .trunc .W32 (a.eval E)).toNat = _
  simp only [UnOp.apply, low, ext, Width.bits, BitVec.toNat_setWidth]
  omega

end

section
variable [Host] {α : Type} {At : DataMem → BitVec 64 → α → Prop} {sz F : Nat} {Le : α → α → Prop}
  {rt : Runtime} {S L k : Nat} {σ : RtState} {xs : List α} {m0 : MachineData}
  {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}

/-- The frame's base. -/
theorem base_fr (hA : AtQ sz F k S σ xs m0 A P g st) : g 17 = rspOf m0 - BitVec.ofNat 64 F := by
  rw [← hA.fixed.base, BitVec.add_sub_cancel]

/-- The frame's base, `F` below the entry's RSP, which is 8 past a multiple of 16; the frame below `2^64`. -/
theorem frame_bounds (hpre : Pre At sz Le rt S L σ xs m0) (hS : F ≤ S) (hA : AtQ sz F k S σ xs m0 A P g st) :
    (g 17).toNat = (rspOf m0).toNat - F ∧ (g 17).toNat + F + 8 ≤ 2 ^ 64 ∧ (rspOf m0).toNat % 16 = 8 := by
  have hS0 : S ≤ (rspOf m0).toNat := hpre.1.1.1.1.1
  have hS1 : (rspOf m0).toNat + 8 ≤ 2 ^ 64 := hpre.1.1.1.1.2.1
  rw [base_fr hA, rsp_sub (by omega)]
  exact ⟨rfl, by omega, pre_align hpre.1.1⟩

/-- A byte inside the slice. -/
theorem InSl.sl (hpre : Pre At sz Le rt S L σ xs m0) {b : BitVec 64} {n : Nat} (h : InSl sz xs m0 b n) {a : BitVec 64}
    (h1 : b.toNat ≤ a.toNat) (h2 : a.toNat < b.toNat + n) : Sl sz xs m0 a := by
  obtain ⟨o, ho, rfl⟩ := h
  have hend := slice_end hpre.1.1
  rw [toNat_add_ofNat _ _ (by omega)] at h1 h2
  unfold Sl
  rw [inRange_iff (by omega)]
  omega

theorem InSl.byte (hpre : Pre At sz Le rt S L σ xs m0) {b : BitVec 64} {n : Nat} (h : InSl sz xs m0 b n) {i : Nat} (hi : i < n) :
    Sl sz xs m0 (b + BitVec.ofNat 64 i) := by
  obtain ⟨o, ho, rfl⟩ := id h
  have hend := slice_end hpre.1.1
  refine h.sl hpre ?_ ?_ <;> rw [addr_add, toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)] <;> omega

/-- A byte of the frame's first `hi ≤ F` bytes, region 0. -/
theorem fr_of (hpre : Pre At sz Le rt S L σ xs m0) (hS : F ≤ S) (hA : AtQ sz F k S σ xs m0 A P g st)
    (hA0 : A.rs[0]? = some (17, F + 8)) {q : Nat × Nat × Nat} (h0 : q.1 = 0) (hF : q.2.2 ≤ F) {b : BitVec 64} {n : Nat}
    (hb : (A.regions g)[q.1]? = some (b, n)) {a : BitVec 64} (h1 : b.toNat + q.2.1 ≤ a.toNat)
    (h2 : a.toNat < b.toNat + q.2.2) : Fr F m0 a := by
  have hS0 : S ≤ (rspOf m0).toNat := hpre.1.1.1.1.1
  rw [h0, Cut.regions_get, hA0, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, rfl⟩ := hb
  rw [base_fr hA, rsp_sub (by omega)] at h1 h2
  unfold Fr
  rw [inRange_iff (by rw [rsp_sub (by omega)]; have := hpre.1.1.1.1.2.1; omega), rsp_sub (by omega)]
  omega

/-- **A byte a leaf may write**: the frame's or the slice's. -/
theorem lim_cov (hpre : Pre At sz Le rt S L σ xs m0) (hS : F ≤ S) (hA : AtQ sz F k S σ xs m0 A P g st) (hA0 : A.rs[0]? = some (17, F + 8))
    (hAd : ∀ q ∈ A.dirty, q = (0, 0, F)) {lim : List (Nat × Nat × Nat)} (hl : LimOk sz F xs m0 A g lim) {a : BitVec 64}
    (h : InLim (A.envAt k g st.data) (A.dirty ++ lim) a) : Fr F m0 a ∨ Sl sz xs m0 a := by
  have hS0 : S ≤ (rspOf m0).toNat := hpre.1.1.1.1.1
  obtain ⟨q, hq, b, n, hb, h1, h2⟩ := h
  have hb' : (A.regions g)[q.1]? = some (b, n) := hb
  have fr : q.1 = 0 → q.2.2 ≤ F → Fr F m0 a := fun h0 hF => fr_of hpre hS hA hA0 h0 hF hb' h1 h2
  rcases List.mem_append.mp hq with hq | hq
  · obtain rfl := hAd q hq
    exact .inl (fr rfl le_rfl)
  rcases hl q hq with ⟨h0, hF⟩ | ⟨b', n', hb2, hn, hin⟩
  · exact .inl (fr h0 hF)
  · rw [hb'] at hb2
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb2)
    exact .inr (hin.sl hpre (by omega) (by omega))

/-- **A leaf writing only the frame** keeps the slice's elements. -/
theorem leaf_keep (hloc : Local At sz) (hpre : Pre At sz Le rt S L σ xs m0) (hS : F ≤ S)
    (hA : AtQ sz F k S σ xs m0 A P g st) (hA0 : A.rs[0]? = some (17, F + 8))
    {st' : MachineState} {Sy : SState} (hm : Match (A.envAt k g st.data) Sy st'.data)
    {lim : List (Nat × Nat × Nat)} (hw : writesWithin Sy lim = true) (hl : ∀ q ∈ lim, q.1 = 0 ∧ q.2.2 ≤ F)
    {Ls : List α} (hL : Ls.length = xs.length) (hv : ElemsAt At sz st.data.dmem (reg m0 .rdi) Ls) :
    ElemsAt At sz st'.data.dmem (reg m0 .rdi) Ls := by
  have hso := hm.sameOutside_within hA.wf hw
  refine ElemsAt.of_eq hloc hv fun i hi => hso _ fun h => ?_
  have hs : Sl sz xs m0 (reg m0 .rdi + BitVec.ofNat 64 i) := by
    rw [hL] at hi
    unfold Sl
    have hend := slice_end hpre.1.1
    rw [inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)]
    omega
  obtain ⟨q, hq, b, n, hb, h1, h2⟩ := h
  exact (sl_byte hpre hs).2.2 (scratch_scratchRet' (fr_scratch hpre hS
    (fr_of hpre hS hA hA0 (hl q hq).1 (hl q hq).2 hb h1 h2)))

/-- A born region inside the slice is `RegOk`. -/
theorem regOk_of_sl (hpre : Pre At sz Le rt S L σ xs m0) {B : Cut2} {r : Nat} {b : BitVec 64} {n : Nat}
    (h : InSl sz xs m0 b n) (hn : 0 < n) (hb : r ∈ B.born) : RegOk sz F S σ xs m0 B r b n := by
  obtain ⟨o, ho, rfl⟩ := id h
  have hend := slice_end hpre.1.1
  exact ⟨hn, by unfold NoWrap; rw [toNat_add_ofNat _ _ (by omega)]; omega, fun _ => h, fun h' => absurd hb h'⟩

/-- **A leaf's memory**: changed only in the frame and the slice; the runtime now kept. -/
theorem leaf_so (hpre : Pre At sz Le rt S L σ xs m0) (hS : F ≤ S) (hA : AtQ sz F k S σ xs m0 A P g st)
    (hA0 : A.rs[0]? = some (17, F + 8)) (hAd : ∀ q ∈ A.dirty, q = (0, 0, F)) {st' : MachineState} {Sy : SState}
    (hm : Match (A.envAt k g st.data) Sy st'.data) {lim : List (Nat × Nat × Nat)} (hw : writesWithin Sy lim = true)
    (hl : LimOk sz F xs m0 A g lim) :
    SameOutside st.data.dmem st'.data.dmem (fun a => Fr F m0 a ∨ Sl sz xs m0 a) ∧ Kept st.data.dmem st'.data.dmem ∧
      ∀ {σc}, RtNow sz rt S σ xs m0 σc st.data → RtNow sz rt S σ xs m0 σc st'.data := by
  have hso : SameOutside st.data.dmem st'.data.dmem (fun a => Fr F m0 a ∨ Sl sz xs m0 a) :=
    (hm.sameOutside_within hA.wf hw).mono fun a h =>
      lim_cov hpre hS hA hA0 hAd hl (inLim_append.mpr (.inr h))
  have hk := hm.kept_ro hA.wf
  exact ⟨hso, hk, fun h => h.leaf hpre hS hk hso⟩

/-- A frame byte is in the frame's dirty range of a cut whose region 0 is the frame. -/
theorem fr_inLim (hpre : Pre At sz Le rt S L σ xs m0) (hS : F ≤ S) {B : Cut2} {g' : Nat → BitVec 64} {d : MachineData}
    (hB0 : B.rs[0]? = some (17, F + 8)) (hBd : B.dirty = [(0, 0, F)]) (e17 : g' 17 = rspOf m0 - BitVec.ofNat 64 F)
    {a : BitVec 64} (h : Fr F m0 a) : InLim (B.envAt k g' d) B.dirty a := by
  have hS1 : (rspOf m0).toNat + 8 ≤ 2 ^ 64 := hpre.1.1.1.1.2.1
  unfold Fr at h
  have h96 : F ≤ (rspOf m0).toNat := by have := hpre.1.1.1.1.1; omega
  have hF := rsp_sub (x := rspOf m0) (n := F) h96
  refine ⟨(0, 0, F), by rw [hBd]; exact List.mem_singleton_self _, _, F + 8,
    (by show (B.regions _)[0]? = _; rw [Cut.regions_get, hB0, Option.map_some]), ?_⟩
  rw [inRange_iff (by rw [hF]; omega), hF] at h
  dsimp only
  rw [e17, hF]
  omega

/-- **A leaf at a cut**: its regions beyond the frame `RegOk` and apart unless both read only. -/
theorem to_cut (hpre : Pre At sz Le rt S L σ xs m0) (hS : F ≤ S) (hA : AtQ sz F k S σ xs m0 A P g st)
    (hA0 : A.rs[0]? = some (17, F + 8)) (hAd : ∀ q ∈ A.dirty, q = (0, 0, F)) {B : Cut2} {P' : (Nat → BitVec 64) → MachineData → Prop}
    {st' : MachineState} {Sy : SState} (hm : Match (A.envAt k g st.data) Sy st'.data)
    (hpc : st'.pc = Host.addrOf (k + B.i)) {σ' : List (Nat × Sym)} {lim : List (Nat × Nat × Nat)}
    (hok : edgeOk2 σ' A B 1 Sy lim = true) (hl : LimOk sz F xs m0 A g lim) (hB0 : B.rs[0]? = some (17, F + 8))
    (hBd : B.dirty = [(0, 0, F)]) (h17 : gOf σ' (A.envAt k g st.data) 17 = g 17)
    (hreg : ∀ r, 1 ≤ r → ∀ b n, (B.regions (gOf σ' (A.envAt k g st.data)))[r]? = some (b, n) →
      RegOk sz F S σ xs m0 B r b n)
    (hap : ∀ r r2 b n b2 n2, 1 ≤ r → 1 ≤ r2 → r ≠ r2 → (B.regions (gOf σ' (A.envAt k g st.data)))[r]? = some (b, n) →
      (B.regions (gOf σ' (A.envAt k g st.data)))[r2]? = some (b2, n2) → (r ∉ B.ro ∨ r2 ∉ B.ro) → Apart b n b2 n2)
    (hal : ∀ q ∈ B.aliases, q.1.eval (B.envAt k (gOf σ' (A.envAt k g st.data)) st'.data) =
      (B.envAt k (gOf σ' (A.envAt k g st.data)) st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hbd : ∀ q ∈ B.bounds, (q.1.eval (B.envAt k (gOf σ' (A.envAt k g st.data)) st'.data)).toNat < q.2)
    (hP : P' (gOf σ' (A.envAt k g st.data)) st'.data) :
    AtQ sz F k S σ xs m0 B P' (gOf σ' (A.envAt k g st.data)) st' := by
  have hS0 : S ≤ (rspOf m0).toNat := hpre.1.1.1.1.1
  have hS1 : (rspOf m0).toNat + 8 ≤ 2 ^ 64 := hpre.1.1.1.1.2.1
  have hk : KeptRel (rtRel σ.own) m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have e17 : gOf σ' (A.envAt k g st.data) 17 = rspOf m0 - BitVec.ofNat 64 F := h17.trans (base_fr hA)
  have hF := rsp_sub (x := rspOf m0) (n := F) (by omega)
  -- a byte of a region beyond the frame
  have hbyte : ∀ r, 1 ≤ r → ∀ b n, (B.regions (gOf σ' (A.envAt k g st.data)))[r]? = some (b, n) → ∀ i < n,
      (m0.dmem.get? (b + BitVec.ofNat 64 i)).isSome ∧ ¬scratchRet m0 S (b + BitVec.ofNat 64 i) ∧
        (r ∈ B.born → Out sz F S σ xs m0 (b + BitVec.ofNat 64 i)) ∧ (r ∉ B.born → ¬Out sz F S σ xs m0 (b + BitVec.ofNat 64 i)) :=
    fun r hr b n hb i hi => by
      obtain ⟨-, -, hin, hout⟩ := hreg r hr b n hb
      by_cases hbn : r ∈ B.born
      · have hs := (hin hbn).byte hpre hi
        obtain ⟨-, h2, h3⟩ := sl_byte hpre hs
        exact ⟨h2, h3, fun _ => .inr (.inr hs), fun h => absurd hbn h⟩
      · obtain ⟨h1, h2, h3⟩ := hout hbn i hi
        exact ⟨h2, h3, fun h => absurd h hbn, fun _ => h1⟩
  have hbown : ∀ r, 1 ≤ r → ∀ b n, (B.regions (gOf σ' (A.envAt k g st.data)))[r]? = some (b, n) → ∀ i < n,
      ¬σ.own (b + BitVec.ofNat 64 i) := fun r hr b n hb i hi => by
    obtain ⟨-, -, hin, hout⟩ := hreg r hr b n hb
    by_cases hbn : r ∈ B.born
    · exact (sl_byte hpre ((hin hbn).byte hpre hi)).1
    · exact fun h => (hout hbn i hi).1 (.inl h)
  refine hA.next hm hpc hok (fun r hr b n hb => ?_) hal hbd (fun a h => ?_) hP
  · obtain ⟨hn, hnw, -, -⟩ := hreg r hr b n hb
    refine ⟨fun i hi => hk.getRt (hbown r hr b n hb i hi) (hbyte r hr b n hb i hi).1, hnw, fun r2 b2 n2 hne hb2 hro => ?_,
      fun hbn i hi => (hbyte r hr b n hb i hi).2.2.2 hbn, fun hbn i hi => .inl ((hbyte r hr b n hb i hi).2.2.1 hbn)⟩
    by_cases h2 : 1 ≤ r2
    · exact hap r r2 b n b2 n2 hr h2 (Ne.symm hne) hb hb2 hro
    · obtain rfl : r2 = 0 := by omega
      rw [Cut.regions_get, hB0, Option.map_some, Option.some.injEq, Prod.mk.injEq, e17] at hb2
      obtain ⟨rfl, rfl⟩ := hb2
      by_contra hna
      obtain ⟨a, ⟨h1, h2⟩, h3, h4⟩ := common_of_not_apart hn (by omega) hna
      obtain ⟨i, hi, rfl⟩ := addr_of_range h1 h2
      refine (hbyte r hr b n hb i hi).2.1 ?_
      rw [hF] at h3 h4
      unfold scratchRet
      rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0]
      omega
  · rcases h with h | h
    · rcases lim_cov hpre hS hA hA0 hAd hl h with h | h
      · exact .inl (fr_inLim hpre hS hB0 hBd e17 h)
      · exact .inr h
    · exact .inr h
end

end

end ProverAsm.Bus.X64.Sort.Qs
