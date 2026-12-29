module

public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.DriftSort.RunEnd
public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.Fill

/-!
# `drift::sort`: the reverse, eight words at a time

`rv_step`: eight swaps at once, the front's eight words (from word `8 t`) with the back's (to word
`L - 1 - 8 t`), each block reversed (`Swap8W`); then the next eight, or the single swaps from word
`8 (L / 16)` (`sw`), or, when that is `L / 2`, the sorted run of the reversed words (`dp`).

`sw_run` and `rv_run`: by induction on the swaps left, the reverse reaches the run's depth (`dp`).
-/

namespace ProverAsm.Bus.X64.LayoutOf.StackOffsets.DriftSort

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Whir
open ProverX64V3Clmul.Verifier.StackOffsetsClosure0Closure05
open ProverAsm.Model.Sort
open ProverAsm.Commit.X64 (ult_toNat eq_toNat add_toNat)
open ScratchSort (Hv BornApart FrameByte RegionOk)

set_option Elab.async false

@[expose] public section

/-- A word of a run after `j` swaps of its reverse. -/
theorem revK_getD (T : List Nat) (j : Nat) {p : Nat} (hp : p < T.length) :
    (revK T j).getD p 0 = if p < j ∨ T.length - j ≤ p then T.getD (T.length - 1 - p) 0 else T.getD p 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [revK_length]; exact hp), Option.getD_some,
    getElem_revK]
  split <;> rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]

/-- A byte of `n` words from the word `i` at `p`: in one of them. -/
theorem win_word {p a : BitVec 64} {i n : Nat} (hp : p.toNat + 8 * (i + n) < 2 ^ 64)
    (h : InRange (p + BitVec.ofNat 64 (8 * i)) (8 * n) a) : ∃ q < n,
        InRange (p + BitVec.ofNat 64 (8 * (i + q))) 8 a := by
  rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at h
  refine ⟨(a.toNat - (p.toNat + 8 * i)) / 8, by omega, ?_⟩
  rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)]
  omega

theorem neg_ofNat_inj {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    -BitVec.ofNat 64 a = -BitVec.ofNat 64 b ↔ a = b := by
  rw [neg_inj, ← BitVec.toNat_inj, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

theorem m8_neg (b : Nat) : BitVec.ofNat 64 18446744073709551608 + -BitVec.ofNat 64 b = -BitVec.ofNat 64 (b + 8) := by
  rw [BitVec.ofNat_add, show BitVec.ofNat 64 18446744073709551608 = -BitVec.ofNat 64 8 by decide]
  ring

/-- `(L >> 1) & -8`, the vector swaps' words: `8 (L / 16)`. -/
theorem v8_eval [Kraken.Labels] {E : Env} {L : Nat} (h : E.vars 35 = BitVec.ofNat 64 L) (hL : L < 2 ^ 62) :
    v8S.eval E = BitVec.ofNat 64 (8 * (L / 16)) := by
  show BinOp.apply .and .W64 (BinOp.apply .shr .W64 (E.vars 35) (BitVec.ofNat 64 1))
    (BitVec.ofNat 64 18446744073709551608) = _
  rw [h, shr_ofNat (by omega) (by decide)]
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_and, BitVec.toNat_ofNat]
  rw [show (18446744073709551608 : Nat) % 2 ^ 64 = 2 ^ 64 - 2 ^ 3 by decide,
    and_mask _ 64 3 (Nat.mod_lt _ (by decide)) (by decide)]
  omega

theorem writable_rv : writable rv = [(0, 0, 816), (4, 0, 64), (5, 0, 64)] := by decide

section
variable [Host] {rt : Runtime} {S : Nat} {σ : RtState} {eager : Bool} {sizes xs : List Nat}
  {c sp : BitVec 64} {m0 : MachineData} {k : Nat}

/-- **A leaf to the reverse's eight-word swaps** (`rv`), given its facts. -/
theorem to_rv (hS : 816 ≤ S) (hpre : DriftSortPreP rt S σ eager sizes xs c sp m0) {A : Cut2}
    {Q : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st s : MachineState} {Sy : SState}
    (hA : At2 k m0 816 (Out σ S m0) (Hv m0) A (Pq rt σ S m0 A Q) g st (rtRel σ.own)) (hcA : FrameCut A)
    (hm : Match (A.envAt k g st.data) Sy s.data) (hpc : s.pc = Host.addrOf (k + rv.i))
    {σ' : List (Nat × Sym)} (hok : edgeOkF 18 σ' A rv 4 Sy (writable A) = true)
    (e : ∀ j < 29, gOf σ' (A.envAt k g st.data) j = g j) (hclo : Clo m0 c g)
    (hP : PRv m0 sizes xs eager c (gOf σ' (A.envAt k g st.data)) s.data) :
    At2 k m0 816 (Out σ S m0) (Hv m0) rv (Pq rt σ S m0 rv (PRv m0 sizes xs eager c))
      (gOf σ' (A.envAt k g st.data)) s (rtRel σ.own) := by
  have hb := pre_base hpre
  obtain ⟨W, R, rs, ds, L, t, hctx, -, -, hLR, ht, -, -, -, -, -, g47, g43, g48, g44, -⟩ := id hP
  have hlen : (W ++ R).length = xs.length := hctx.2.2.1.length_eq
  rw [List.length_append] at hlen
  have hend := hb.v_end
  have hL16 : 16 * t + 16 ≤ L := by omega
  have tn : ∀ a, a + 64 ≤ 8 * xs.length → (reg m0 .rdi + BitVec.ofNat 64 a).toNat = (reg m0 .rdi).toNat + a :=
    fun a ha => toNat_add_ofNat _ _ (by omega)
  have hb4 : ((rv.rs[4]?).map fun p => (gOf σ' (A.envAt k g st.data) p.1, p.2)) =
      some (reg m0 .rdi + BitVec.ofNat 64 (8 * (W.length + 8 * t)), 64) := by
    simp only [rv, mcut, rs0, List.cons_append, List.nil_append, List.getElem?_cons_succ,
      List.getElem?_cons_zero, Option.map_some, g47]
  have hb5 : ((rv.rs[5]?).map fun p => (gOf σ' (A.envAt k g st.data) p.1, p.2)) =
      some (reg m0 .rdi + BitVec.ofNat 64 (8 * (W.length + (L - 8 - 8 * t))), 64) := by
    simp only [rv, mcut, rs0, List.cons_append, List.nil_append, List.getElem?_cons_succ,
      List.getElem?_cons_zero, Option.map_some, g48]
  refine run_next hS hpre hA hcA frameCut_rv (by decide) hm hpc hok hclo e (by decide) (by decide)
    (by decide) (fun r b n hr hbr => ?_) (fun r r2 b b2 n n2 hne hr hr2 hbr hbr2 => ?_)
    (al := [(.var 43, 4, 32), (add64 (.var 44) (mul8 (.var 45)), 5, 32)]) rfl (fun q hq => ?_) rfl hP
  · rw [Cut.regions_get] at hbr
    rcases (by omega : r = 4 ∨ r = 5 ∨ 6 ≤ r) with rfl | rfl | h6
    · rw [hb4] at hbr
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbr)
      exact ScratchSort.vwin_regionOk hb (by decide) (by decide) (by decide) (by omega)
    · rw [hb5] at hbr
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbr)
      exact ScratchSort.vwin_regionOk hb (by decide) (by decide) (by decide) (by omega)
    · rw [List.getElem?_eq_none (by simp [rv, mcut, rs0]; omega)] at hbr; cases hbr
  · have h45 : (r = 4 ∧ r2 = 5) ∨ (r = 5 ∧ r2 = 4) := by
      simp only [rv, mcut, List.mem_cons, List.not_mem_nil, or_false] at hr hr2; omega
    rw [Cut.regions_get] at hbr hbr2
    unfold Apart
    rcases h45 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [hb4] at hbr; rw [hb5] at hbr2
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbr)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbr2)
      rw [tn _ (by omega), tn _ (by omega)]; omega
    · rw [hb5] at hbr; rw [hb4] at hbr2
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbr)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbr2)
      rw [tn _ (by omega), tn _ (by omega)]; omega
  · have z : BitVec.ofInt 64 32 = BitVec.ofNat 64 32 := rfl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · show gOf σ' (A.envAt k g st.data) 43 = _
      rw [ScratchSort.base_of (B := rv) (r := 4) (j := 47) (n := 64) rfl, z, g43]
    · show BinOp.apply .add .W64 (gOf σ' (A.envAt k g st.data) 44)
        (BinOp.apply .mul .W64 (gOf σ' (A.envAt k g st.data) 45) (BitVec.ofNat 64 8)) = _
      rw [ScratchSort.base_of (B := rv) (r := 5) (j := 48) (n := 64) rfl, z, ← g44]
      simp only [BinOp.apply, low_W64, ext_W64]

/-- **From the reverse's eight-word swaps**: the front's eight words and the back's exchanged, each
block reversed; the next eight, the single swaps, or the sorted run of the reversed words. -/
theorem rv_step (hp : Placed code k) (hS : 816 ≤ S) (hpre : DriftSortPreP rt S σ eager sizes xs c sp m0)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 816 (Out σ S m0) (Hv m0) rv (Pq rt σ S m0 rv (PRv m0 sizes xs eager c)) g st (rtRel σ.own)) :
    Eventually (step1 Host.exe) (fun st' =>
      (∃ g', At2 k m0 816 (Out σ S m0) (Hv m0) rv (Pq rt σ S m0 rv (PRv m0 sizes xs eager c)) g' st' (rtRel σ.own) ∧
        (g' 48).toNat < (g 48).toNat ∧ g' 23 = g 23) ∨
      (∃ g', At2 k m0 816 (Out σ S m0) (Hv m0) sw (Pq rt σ S m0 sw (PSw m0 sizes xs eager c)) g' st' (rtRel σ.own) ∧
        g' 23 = g 23) ∨
      ∃ g', At2 k m0 816 (Out σ S m0) (Hv m0) dp (Pq rt σ S m0 dp (PDp m0 sizes xs eager c)) g' st' (rtRel σ.own) ∧
        g' 23 = g 23) st := by
  have hb := pre_base hpre
  obtain ⟨-, -, -, -, W, R, rs, ds, L, t, hctx, hv, hadj, hLR, ht, g40, g39, g41, g42, g45, g47, g43, g48, g44,
    g46⟩ := hA.p
  obtain ⟨hclo, hmg, hperm, hruns, hbot, hst, hds, h23, h24, h26, h27, h2, h28⟩ := id hctx
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, k0, k1, k2⟩ := wRun_stack
  have hlen : (W ++ R).length = xs.length := hperm.length_eq
  have hend := hb.v_end
  rw [List.length_append] at hlen
  have hL16 : 16 * t + 16 ≤ L := by omega
  set T := R.take L with hT
  have hTl : T.length = L := List.length_take_of_le hLR
  have hl : (W ++ revK T (8 * t) ++ R.drop L).length = xs.length := by simp [revK_length, hTl]; omega
  set E := rv.envAt k g st.data with hE
  have hr0 : E.regions[0]? = some (rspOf m0 - BitVec.ofNat 64 816, 824) := by
    rw [← ScratchSort.base17 hA]; exact regions_of (B := rv) (r := 0) rfl
  have hTv : ∀ p, T.getD p 0 < 2 ^ 64 := fun p => by
    rcases Nat.lt_or_ge p T.length with h | h
    · have := idx_lt hpre hperm (i := W.length + p) (by simp; omega)
      rw [getD_append_r] at this
      rw [hT, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by omega), ← List.getD_eq_getElem?_getD]
      have := (sizes_facts hpre (ScratchSort.keeps_at hb hS hA frameCut_rv)).2.2.2
      omega
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]; simp
  -- The words the swaps load: the run's, untouched yet.
  have hld : ∀ {r j : Nat} {o : Nat}, rv.rs[r]? = some (j, 64) →
      g j = reg m0 .rdi + BitVec.ofNat 64 (8 * (W.length + o)) → 8 * t + 8 ≤ o + 8 → o + 8 ≤ L - 8 * t →
      ∀ w < 8, E.load r (56 - 8 * w) 8 = BitVec.ofNat 64 (T.getD (o + 7 - w) 0) := by
    intro r j o hr hj h1 h2 w hw
    rw [load_word (regions_of (B := rv) hr) (i := W.length + (o + 7 - w)) hv
      (by rw [hj, off_add, show 8 * (W.length + o) + (56 - 8 * w) = 8 * (W.length + (o + 7 - w)) by omega])
      (by simp [revK_length, hTl]; omega),
      getD_mid _ _ _ (by rw [revK_length, hTl]; omega), revK_getD _ _ (by rw [hTl]; omega), hTl]
    rw [ite_eq_right (by omega)]
  have Lf := hld (r := 4) (j := 47) rfl g47 (by omega) (by omega)
  have Lb := hld (r := 5) (j := 48) rfl g48 (by omega) (by omega)
  -- The memory after the swaps.
  have hmem : ∀ {s : MachineState} {Sy : SState}, Match E Sy s.data → Swap8W Sy →
      writesWithin Sy (writable rv) = true →
      UsizesAt s.data.dmem (reg m0 .rdi) (W ++ revK T (8 * t + 8) ++ R.drop L) := by
    intro s Sy hm h8 hww
    have uw : ∀ {r j o o' : Nat}, rv.rs[r]? = some (j, 64) →
        g j = reg m0 .rdi + BitVec.ofNat 64 (8 * (W.length + o)) →
        (∀ w < 8, ∀ u < 8, findWrite r (8 * w + u) Sy.mem = some (.load (9 - r) (56 - 8 * w) 8, u)) →
        (∀ w < 8, E.load (9 - r) (56 - 8 * w) 8 = BitVec.ofNat 64 (T.getD (o' + 7 - w) 0)) →
        ∀ w < 8, UsizeAt s.data.dmem (reg m0 .rdi + BitVec.ofNat 64 (8 * (W.length + (o + w))))
          (T.getD (o' + 7 - w) 0) := by
      intro r j o o' hr hj hw hL w hw8
      have u := Coarsen.usize_leaf (off := 8 * w) hm (regions_of (B := rv) hr) (by omega) (hw w hw8)
      rw [show (Sym.load (9 - r) (56 - 8 * w) 8).eval E = E.load (9 - r) (56 - 8 * w) 8 from rfl, hL w hw8,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hTv _), hj, off_add,
        show 8 * (W.length + o) + 8 * w = 8 * (W.length + (o + w)) by ring] at u
      exact u
    have uf := uw (r := 4) (j := 47) rfl g47 (fun w hw u hu => (h8 w hw u hu).1) Lb
    have ub := uw (r := 5) (j := 48) rfl g48 (fun w hw u hu => (h8 w hw u hu).2) Lf
    have hnew : ∀ p < L, (revK T (8 * t + 8)).getD p 0 =
        if (8 * t ≤ p ∧ p < 8 * t + 8) ∨ (L - 8 - 8 * t ≤ p ∧ p < L - 8 * t) then T.getD (L - 1 - p) 0
        else (revK T (8 * t)).getD p 0 := fun p hp => by
      rw [revK_getD _ _ (by rw [hTl]; exact hp), revK_getD _ _ (by rw [hTl]; exact hp), hTl]
      by_cases h1 : (8 * t ≤ p ∧ p < 8 * t + 8) ∨ (L - 8 - 8 * t ≤ p ∧ p < L - 8 * t)
      · rw [ite_eq_left h1, ite_eq_left (by omega)]
      · rw [ite_eq_right h1]
        simp only [show (p < 8 * t + 8 ∨ L - (8 * t + 8) ≤ p) ↔ (p < 8 * t ∨ L - 8 * t ≤ p) by omega]
    refine v_update hS hpre hA hm hww hl hv (by simp [revK_length])
      (wr := fun q => (W.length + 8 * t ≤ q ∧ q < W.length + 8 * t + 8) ∨
        (W.length + (L - 8 - 8 * t) ≤ q ∧ q < W.length + (L - 8 * t))) (fun a h => ?_) (fun q hq hw => ?_)
      (fun q hq hw => ?_)
    · rcases sw_lim hA frameCut_rv (r4 := 47) (r5 := 48) rfl rfl writable_rv h with h | h | h
      · exact .inr h
      · rw [g47] at h
        obtain ⟨w, hw, h⟩ := win_word (n := 8) (by omega) h
        exact .inl ⟨W.length + 8 * t + w, by omega, .inl (by omega), h⟩
      · rw [g48] at h
        obtain ⟨w, hw, h⟩ := win_word (n := 8) (by omega) h
        exact .inl ⟨W.length + (L - 8 - 8 * t) + w, by omega, .inr (by omega), h⟩
    · rw [List.getElem_eq_getD 0]
      rcases hw with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · obtain ⟨w, rfl⟩ : ∃ w, q = W.length + (8 * t + w) := ⟨q - W.length - 8 * t, by omega⟩
        rw [getD_mid _ _ _ (by rw [revK_length, hTl]; omega), hnew _ (by omega), ite_eq_left (by omega),
          show L - 1 - (8 * t + w) = L - 8 - 8 * t + 7 - w by omega]
        exact uf w (by omega)
      · obtain ⟨w, rfl⟩ : ∃ w, q = W.length + (L - 8 - 8 * t + w) := ⟨q - W.length - (L - 8 - 8 * t), by omega⟩
        rw [getD_mid _ _ _ (by rw [revK_length, hTl]; omega), hnew _ (by omega), ite_eq_left (by omega),
          show L - 1 - (L - 8 - 8 * t + w) = 8 * t + 7 - w by omega]
        exact ub w (by omega)
    · rw [List.getElem_eq_getD 0, List.getElem_eq_getD 0]
      refine getD_mid_eq (by simp [revK_length]) fun p hp hq' => ?_
      rw [revK_length, hTl] at hp
      rw [hnew p hp, ite_eq_right (by omega)]
  -- The compares.
  have c42 : (SBool.cmp .eq .W64 (.var 42) (add64 m8 (.var 45))).eval E = decide (L / 16 = t + 1) := by
    show CmpOp.apply .eq .W64 (g 42) (BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551608) (g 45)) = _
    rw [g42, g45]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [m8_neg, eq_toNat, decide_eq_decide, BitVec.toNat_inj, neg_ofNat_inj (by omega) (by omega)]
    omega
  have c39 : (SBool.cmp .eq .W64 (.var 39) (.var 41)).eval E = decide (L / 2 = 8 * (L / 16)) := by
    show CmpOp.apply .eq .W64 (g 39) (g 41) = _
    rw [g39, g41, eq_toNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
  have e0 : ∀ {σ' : List (Nat × Sym)}, (∀ j < 29, σ'.lookup j = none) → ∀ j < 29, gOf σ' E j = g j :=
    fun h j hj => gOf_none (h j hj)
  have hσ : ∀ {σ' : List (Nat × Sym)}, (∀ j < 29, σ'.lookup j = none) → ∀ {s : MachineState} {Sy : SState},
      Match E Sy s.data → StackKept Sy = true → RunCtx m0 sizes xs eager c (gOf σ' E) W R rs ds s.data.dmem :=
    fun h s Sy hm hk => RunCtx.next hctx (e0 h) (stackAt_leaf hm hr0 hk hst hds)
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wRv ⟨trivial, trivial, trivial, trivial⟩
    ⟨fun s ⟨hm, hc, hpc⟩ => .done _ (.inl ⟨gOf σRvN E, ?_⟩),
      fun s ⟨hm, hc, hpc⟩ => .done _ (.inr (.inl ⟨gOf σRvSw E, ?_, gOf_none (by decide)⟩)),
      fun s ⟨hm, hc, hpc⟩ => .done _ (.inr (.inr ⟨gOf (σSorted (.var 40)) E, ?_, gOf_none (by decide)⟩)), trivial⟩
  · -- the next eight swaps
    have h1 : (SBool.not (.cmp .eq .W64 (.var 42) (add64 m8 (.var 45)))).eval E = true := hc.1
    have h1' : L / 16 ≠ t + 1 := by
      have : (!(SBool.cmp .eq .W64 (.var 42) (add64 m8 (.var 45))).eval E) = true := h1
      rwa [c42, Bool.not_eq_true', decide_eq_false_iff_not] at this
    obtain ⟨hww, -⟩ := ScratchSort.ww_of_edgeOkF okRvRv
    have g47' : gOf σRvN E 47 = reg m0 .rdi + BitVec.ofNat 64 (8 * (W.length + 8 * (t + 1))) := by
      show BinOp.apply .add .W64 (g 47) (BitVec.ofNat 64 64) = _
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [g47, off_add, show 8 * (W.length + 8 * t) + 64 = 8 * (W.length + 8 * (t + 1)) by ring]
    have g48' : gOf σRvN E 48 = reg m0 .rdi + BitVec.ofNat 64 (8 * (W.length + (L - 8 - 8 * (t + 1)))) := by
      show BinOp.apply .add .W64 (g 48) (BitVec.ofNat 64 18446744073709551552) = _
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [g48, show 8 * (W.length + (L - 8 - 8 * t)) = 8 * (W.length + (L - 8 - 8 * (t + 1))) + 64 by omega,
        ← off_add, BitVec.add_assoc, show BitVec.ofNat 64 64 + BitVec.ofNat 64 18446744073709551552 = 0 by decide,
        add_zero]
    refine ⟨to_rv hS hpre hA frameCut_rv hm hpc okRvRv (e0 (by decide)) hclo
      ⟨W, R, rs, ds, L, t + 1, hσ (by decide) hm k0,
          by rw [show 8 * (t + 1) = 8 * t + 8 by ring]; exact hmem hm wRv_mem.1 hww,
        hadj, hLR, by omega, (gOf_none (by decide)).trans g40, (gOf_none (by decide)).trans g39,
            (gOf_none (by decide)).trans g41,
        (gOf_none (by decide)).trans g42, ?_, g47', ?_, g48', ?_, (gOf_none (by decide)).trans g46⟩, ?_,
        gOf_none (by decide)⟩
    · show BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551608) (g 45) = _
      rw [g45]; simp only [BinOp.apply, low_W64, ext_W64]
      rw [m8_neg, show 8 * t + 8 = 8 * (t + 1) by ring]
    · show BinOp.apply .add .W64 (BitVec.ofNat 64 64) (g 43) = _
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [g47', g43, g47, show 8 * (W.length + 8 * (t + 1)) = 8 * (W.length + 8 * t) + 64 by ring, ← off_add]
      ring
    · show g 44 + BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551608) (g 45) * BitVec.ofNat 64 8 =
        BinOp.apply .add .W64 (g 48) (BitVec.ofNat 64 18446744073709551552) + BitVec.ofNat 64 32
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [show BitVec.ofNat 64 18446744073709551608 = -BitVec.ofNat 64 8 by decide,
        show BitVec.ofNat 64 18446744073709551552 = -(BitVec.ofNat 64 8 * BitVec.ofNat 64 8) by decide]
      rw [show g 44 + (-BitVec.ofNat 64 8 + g 45) * BitVec.ofNat 64 8 =
        g 44 + g 45 * BitVec.ofNat 64 8 - BitVec.ofNat 64 8 * BitVec.ofNat 64 8 by ring, g44]
      ring
    · rw [g48', g48, toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]
      omega
  · -- to the single swaps from word `8 (L / 16)`
    have h1 : (SBool.not (.cmp .eq .W64 (.var 42) (add64 m8 (.var 45)))).eval E = false := hc.2.1
    have h2 : (SBool.not (.cmp .eq .W64 (.var 39) (.var 41))).eval E = true := hc.1
    have h1' : L / 16 = t + 1 := by
      have : (!(SBool.cmp .eq .W64 (.var 42) (add64 m8 (.var 45))).eval E) = false := h1
      rwa [c42, Bool.not_eq_false', decide_eq_true_eq] at this
    have h2' : L / 2 ≠ 8 * (L / 16) := by
      have : (!(SBool.cmp .eq .W64 (.var 39) (.var 41)).eval E) = true := h2
      rwa [c39, Bool.not_eq_true', decide_eq_false_iff_not] at this
    obtain ⟨hww, -⟩ := ScratchSort.ww_of_edgeOkF okRvSw
    have hv' := hmem hm wRv_mem.2.1 hww
    rw [show 8 * t + 8 = 8 * (L / 16) by omega] at hv'
    refine to_sw hS hpre hA frameCut_rv hm hpc okRvSw (e0 (by decide)) hctx (stackAt_leaf hm hr0 k1 hst hds) hv'
      hadj (by omega) hLR (by omega) (g41 : g 41 = _) ((gOf_none (by decide)).trans g39) ((gOf_none
          (by decide)).trans g40) ?_ ?_
    · show BinOp.apply .add .W64 (g 28) (BinOp.apply .mul .W64 (g 41) (BitVec.ofNat 64 8)) = _
      rw [h28, g41, addr2]
    · show BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551608)
        (BinOp.apply .sub .W64 (g 46) (BinOp.apply .mul .W64 (g 41) (BitVec.ofNat 64 8))) = _
      have : BinOp.apply .sub .W64 (g 46) (BinOp.apply .mul .W64 (g 41) (BitVec.ofNat 64 8)) =
          reg m0 .rdi + BitVec.ofNat 64 (8 * (W.length + (L - 1 - 8 * (L / 16)) + 1)) := by
        simp only [BinOp.apply, low_W64, ext_W64]
        rw [g46, g41, Sort4.ofNat_mul8,
          show 8 * (W.length + L) = 8 * (W.length + (L - 1 - 8 * (L / 16)) + 1) + 8 * (8 * (L / 16)) by omega,
          ← off_add, add_sub_cancel_right]
      rw [this, dec8_addr]
  · -- the last eight swaps: the sorted run of the reversed words
    have h1 : (SBool.not (.cmp .eq .W64 (.var 42) (add64 m8 (.var 45)))).eval E = false := hc.2.1
    have h2 : (SBool.not (.cmp .eq .W64 (.var 39) (.var 41))).eval E = false := hc.1
    have h1' : L / 16 = t + 1 := by
      have : (!(SBool.cmp .eq .W64 (.var 42) (add64 m8 (.var 45))).eval E) = false := h1
      rwa [c42, Bool.not_eq_false', decide_eq_true_eq] at this
    have h2' : L / 2 = 8 * (L / 16) := by
      have : (!(SBool.cmp .eq .W64 (.var 39) (.var 41)).eval E) = false := h2
      rwa [c39, Bool.not_eq_false', decide_eq_true_eq] at this
    obtain ⟨hww, -⟩ := ScratchSort.ww_of_edgeOkF okRvDp
    have hv' := hmem hm wRv_mem.2.2 hww
    rw [show 8 * t + 8 = T.length / 2 by omega, revK_half, List.append_assoc] at hv'
    refine run_dp hS hpre hA frameCut_rv hm hpc okRvDp (by decide) hclo hmg hv' ?_ hruns hbot
      (stackAt_leaf hm hr0 k2 hst hds) hds h23 h26 (by rw [List.length_reverse, hTl]; omega) ?_
    · refine List.Perm.trans ?_ hperm
      refine List.Perm.append_left W ?_
      exact ((List.reverse_perm T).append_right (R.drop L)).trans
        (List.Perm.of_eq (by rw [hT, List.take_append_drop]))
    · show RunOk _ _ _ ((sortedS (.var 40)).eval E).toNat _
      rw [sortedS_val (E := E) (a := .var 40) (L := L) g40 (by omega)]
      have := rev_runOk (sizes := sizes) (kk := (reg m0 .rcx).toNat) (eager := eager)
        (T := T) (adj_take hadj hLR)
      rwa [hTl] at this

/-- **The single swaps run to the run's depth**: by induction on the swaps left. -/
theorem sw_run (hp : Placed code k) (hS : 816 ≤ S) (hpre : DriftSortPreP rt S σ eager sizes xs c sp m0) :
    ∀ n {g : Nat → BitVec 64} {st : MachineState}, (g 39).toNat - (g 35).toNat = n →
      At2 k m0 816 (Out σ S m0) (Hv m0) sw (Pq rt σ S m0 sw (PSw m0 sizes xs eager c)) g st (rtRel σ.own) →
      Eventually (step1 Host.exe) (fun st =>
        ∃ g', At2 k m0 816 (Out σ S m0) (Hv m0) dp (Pq rt σ S m0 dp (PDp m0 sizes xs eager c)) g' st (rtRel σ.own) ∧
          g' 23 = g 23) st := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro g st hn hA
    refine Eventually.bind (sw_step hp hS hpre hA) fun s h => ?_
    rcases h with ⟨g', hA', hl, e⟩ | ⟨g', h, e⟩
    · exact (ih _ (by omega) rfl hA').mono fun _ ⟨g2, h2, e2⟩ => ⟨g2, h2, e2.trans e⟩
    · exact .done _ ⟨g', h, e⟩

/-- **The eight-word swaps run to the run's depth**: by induction on the back's address. -/
theorem rv_run (hp : Placed code k) (hS : 816 ≤ S) (hpre : DriftSortPreP rt S σ eager sizes xs c sp m0) :
    ∀ n {g : Nat → BitVec 64} {st : MachineState}, (g 48).toNat = n →
      At2 k m0 816 (Out σ S m0) (Hv m0) rv (Pq rt σ S m0 rv (PRv m0 sizes xs eager c)) g st (rtRel σ.own) →
      Eventually (step1 Host.exe) (fun st =>
        ∃ g', At2 k m0 816 (Out σ S m0) (Hv m0) dp (Pq rt σ S m0 dp (PDp m0 sizes xs eager c)) g' st (rtRel σ.own) ∧
          g' 23 = g 23) st := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro g st hn hA
    refine Eventually.bind (rv_step hp hS hpre hA) fun s h => ?_
    rcases h with ⟨g', hA', hl, e⟩ | ⟨g', hA', e⟩ | ⟨g', h, e⟩
    · exact (ih _ (by omega) rfl hA').mono fun _ ⟨g2, h2, e2⟩ => ⟨g2, h2, e2.trans e⟩
    · exact (sw_run hp hS hpre _ rfl hA').mono fun _ ⟨g2, h2, e2⟩ => ⟨g2, h2, e2.trans e⟩
    · exact .done _ ⟨g', h, e⟩

end

end

end ProverAsm.Bus.X64.LayoutOf.StackOffsets.DriftSort
