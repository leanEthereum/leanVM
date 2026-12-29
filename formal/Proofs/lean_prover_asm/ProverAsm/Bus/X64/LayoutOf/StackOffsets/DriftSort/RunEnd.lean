module

public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.DriftSort.Scan

/-!
# `drift::sort`: the reverse's single swaps

The facts at the eight-word swaps (`PRv`, their steps in `Reverse.lean`) and the run lemmas the run's
end (`Run.lean`) uses: a non-descending run and a reversed strictly descending one are sorted
(`asc_runOk`, `rev_runOk`).

`sw_step`: one swap of the words `j` and `L - 1 - j` (`revK_succ`); after the `L / 2`th, the sorted
run of the reversed words (`sorted_rev_of_adj`).
-/

namespace ProverAsm.Bus.X64.LayoutOf.StackOffsets.DriftSort

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Whir
open ProverX64V3Clmul.Verifier.StackOffsetsClosure0Closure05
open ProverAsm.Model.Sort
open ProverAsm.Commit.X64 (ult_toNat eq_toNat add_toNat)
open ProverAsm.Commit.X64.Absorb (shr_apply_toNat)
open ScratchSort (Hv BornApart FrameByte RegionOk)

set_option Elab.async false

@[expose] public section

theorem frameCut_rv : FrameCut rv := ⟨rfl, fun q hq => by simpa [rv, mcut] using hq⟩

/-- **The facts at the reverse's eight-word swaps** (`rv`): the run `R.take L` strictly descending,
`8 t` of its words swapped with their mirrors, `8 t + 8` at most `v8 = 8 (L / 16)` (41, its negation
42); `L` (40), `L / 2` (39); the front's pointers (47, 43 its middle) at word `8 t`, the back's (48,
and 44 + 8 · 45 its middle) at word `L - 8 - 8 t`, the run's end (46). -/
def PRv [Kraken.Labels] (m0 : MachineData) (sizes xs : List Nat) (eager : Bool) (c : BitVec 64)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ W R rs ds L t, RunCtx m0 sizes xs eager c g W R rs ds d.dmem ∧
    UsizesAt d.dmem (reg m0 .rdi) (W ++ revK (R.take L) (8 * t) ++ R.drop L) ∧ Adj (Dir sizes true) R L ∧
    L ≤ R.length ∧ 8 * t + 8 ≤ 8 * (L / 16) ∧ g 40 = BitVec.ofNat 64 L ∧ g 39 = BitVec.ofNat 64 (L / 2) ∧
    g 41 = BitVec.ofNat 64 (8 * (L / 16)) ∧ g 42 = -BitVec.ofNat 64 (8 * (L / 16)) ∧
    g 45 = -BitVec.ofNat 64 (8 * t) ∧
    g 47 = reg m0 .rdi + BitVec.ofNat 64 (8 * (W.length + 8 * t)) ∧ g 43 = g 47 + BitVec.ofNat 64 32 ∧
    g 48 = reg m0 .rdi + BitVec.ofNat 64 (8 * (W.length + (L - 8 - 8 * t))) ∧
    g 44 + g 45 * BitVec.ofNat 64 8 = g 48 + BitVec.ofNat 64 32 ∧
    g 46 = reg m0 .rdi + BitVec.ofNat 64 (8 * (W.length + L))

/-! ## The words of a reversed run -/

/-- The words `j` and `L - 1 - j` before the `j`th swap: the run's. -/
theorem revK_at (T : List Nat) {j : Nat} (hj : j < T.length / 2) :
    (revK T j).getD j 0 = T.getD j 0 ∧ (revK T j).getD (T.length - 1 - j) 0 = T.getD (T.length - 1 - j) 0 := by
  have hl := revK_length T j
  have g : ∀ p (hp : p < T.length), ¬(p < j ∨ T.length - j ≤ p) → (revK T j).getD p 0 = T.getD p 0 := by
    intro p hp hn
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some, getElem_revK,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp, Option.getD_some]
    simp only [hn, ↓reduceIte]
  exact ⟨g j (by omega) (by omega), g _ (by omega) (by omega)⟩

/-- **A strictly descending run, reversed**, is the sorted run of its words. -/
theorem rev_runOk {sizes : List Nat} {kk : Nat} {eager : Bool} {T : List Nat}
    (h : Adj (Dir sizes true) T T.length) :
    RunOk sizes kk eager (2 * T.length + 1) T.reverse := by
  have := runOk_sorted (sizes := sizes) (k := kk) (eager := eager)
    (sorted_rev_of_adj (a := T) fun j p q hj h1 h2 => of_decide_eq_true (h j p q hj h1 h2))
  rwa [List.length_reverse] at this

/-- **A non-descending run** is the sorted run of its words. -/
theorem asc_runOk {sizes : List Nat} {kk : Nat} {eager : Bool} {T : List Nat}
    (h : Adj (Dir sizes false) T T.length) : RunOk sizes kk eager (2 * T.length + 1) T :=
  runOk_sorted (sorted_of_adj fun j p q hj h1 h2 => of_decide_eq_false (h j p q hj h1 h2))

/-- A word of `W ++ M ++ D` in `M`. -/
theorem getD_mid (W M D : List Nat) {p : Nat} (hp : p < M.length) :
    (W ++ M ++ D).getD (W.length + p) 0 = M.getD p 0 := by
  rw [List.append_assoc, getD_append_r, List.getD_eq_getElem?_getD, List.getElem?_append_left hp,
    ← List.getD_eq_getElem?_getD]

/-- **`W ++ M' ++ D` and `W ++ M ++ D`** agree outside the words where `M'` and `M` differ. -/
theorem getD_mid_eq {W M M' D : List Nat} (hl : M'.length = M.length) {t : Nat}
    (h : ∀ p < M.length, t = W.length + p → M'.getD p 0 = M.getD p 0) :
    (W ++ M' ++ D).getD t 0 = (W ++ M ++ D).getD t 0 := by
  rcases Nat.lt_or_ge t W.length with h1 | h1
  · simp only [List.getD_eq_getElem?_getD, List.append_assoc, List.getElem?_append_left h1]
  rcases Nat.lt_or_ge (t - W.length) M.length with h2 | h2
  · obtain ⟨p, rfl⟩ : ∃ p, t = W.length + p := ⟨t - W.length, by omega⟩
    rw [getD_mid _ _ _ (by omega), getD_mid _ _ _ (by omega), h p (by omega) rfl]
  · obtain ⟨p, rfl⟩ : ∃ p, t = W.length + M.length + p := ⟨t - W.length - M.length, by omega⟩
    rw [show W.length + M.length + p = (W ++ M').length + p by simp [hl], List.append_assoc W M',
      ← List.append_assoc, getD_append_r, show (W ++ M').length + p = (W ++ M).length + p by simp [hl],
      List.append_assoc W M, ← List.append_assoc W M, getD_append_r]

/-- **One more swap** of the reverse: the words `j` and `L - 1 - j` exchanged. -/
theorem revK_succ_getD (T : List Nat) {j p : Nat} (hj : j < T.length / 2) (hp : p < T.length) :
    (revK T (j + 1)).getD p 0 = if p = j then T.getD (T.length - 1 - j) 0
      else if p = T.length - 1 - j then T.getD j 0 else (revK T j).getD p 0 := by
  have hl := revK_length T
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hl]; exact hp), Option.getD_some,
    getElem_revK]
  by_cases e1 : p = j
  · subst e1
    simp only [show p < p + 1 ∨ T.length - (p + 1) ≤ p from .inl (Nat.lt_succ_self p), ↓reduceIte]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
  by_cases e2 : p = T.length - 1 - j
  · subst e2
    simp only [e1, ↓reduceIte, show T.length - 1 - j < j + 1 ∨ T.length - (j + 1) ≤ T.length - 1 - j from
      .inr (by omega)]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
    congr 1; omega
  · simp only [e1, e2, ↓reduceIte]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hl]; exact hp), Option.getD_some,
      getElem_revK]
    have e : (p < j + 1 ∨ T.length - (j + 1) ≤ p) ↔ (p < j ∨ T.length - j ≤ p) := by omega
    simp only [e]

/-- A sorted run's encoding, `2 L + 1`, as the code computes it. -/
theorem sortedS_val [Kraken.Labels] {E : Env} {a : Sym} {L : Nat} (ha : a.eval E = BitVec.ofNat 64 L)
    (hL : L < 2 ^ 62) : ((sortedS a).eval E).toNat = 2 * L + 1 := by
  show (BinOp.apply .add .W64 (BinOp.apply .mul .W64 (a.eval E) (BitVec.ofNat 64 2)) (BitVec.ofNat 64 1)).toNat = _
  rw [ha]
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : L < 2 ^ 64), Nat.mod_eq_of_lt (by omega : L * 2 < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega)]
  omega

theorem m8_add8 : BitVec.ofNat 64 18446744073709551608 + BitVec.ofNat 64 8 = 0 := by decide

/-- `-8 + (p + 8 (n + 1))`: `p + 8 n`. -/
theorem dec8_addr (p : BitVec 64) (n : Nat) :
    BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551608) (p + BitVec.ofNat 64 (8 * (n + 1))) =
      p + BitVec.ofNat 64 (8 * n) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [show 8 * (n + 1) = 8 * n + 8 by omega, BitVec.ofNat_add]
  calc BitVec.ofNat 64 18446744073709551608 + (p + (BitVec.ofNat 64 (8 * n) + BitVec.ofNat 64 8))
      = p + BitVec.ofNat 64 (8 * n) + (BitVec.ofNat 64 18446744073709551608 + BitVec.ofNat 64 8) := by ring
    _ = p + BitVec.ofNat 64 (8 * n) := by rw [m8_add8]; ring

section
variable [Host] {rt : Runtime} {S : Nat} {σ : RtState} {eager : Bool} {sizes xs : List Nat}
  {c sp : BitVec 64} {m0 : MachineData} {k : Nat}

/-- The window's words after a leaf that writes the frame and the words of `v` where `wr` holds:
the new words there, the old ones elsewhere. -/
theorem v_update (hS : 816 ≤ S) (hpre : DriftSortPreP rt S σ eager sizes xs c sp m0) {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st s : MachineState} {Sy : SState}
    (hA : At2 k m0 816 (Out σ S m0) (Hv m0) A P g st (rtRel σ.own))
    (hm : Match (A.envAt k g st.data) Sy s.data) {lim : List (Nat × Nat × Nat)}
    (hw : writesWithin Sy lim = true) {l l' : List Nat} (hl : l.length = xs.length)
    (hv : UsizesAt st.data.dmem (reg m0 .rdi) l) (hlen : l'.length = l.length) {wr : Nat → Prop}
    (hR : ∀ a, InLim (A.envAt k g st.data) lim a →
      (∃ t < l.length, wr t ∧ InRange (reg m0 .rdi + BitVec.ofNat 64 (8 * t)) 8 a) ∨ FrameByte 816 m0 a)
    (hwr : ∀ t (ht : t < l'.length), wr t → UsizeAt s.data.dmem (off (reg m0 .rdi) (8 * t)) l'[t])
    (hk : ∀ t (ht : t < l'.length), ¬wr t → l'[t] = l[t]'(by omega)) : UsizesAt s.data.dmem (reg m0 .rdi) l' := by
  have hb := pre_base hpre
  have hn := hb.2.2.1
  have hnw := hb.v_region.1.1
  unfold NoWrap at hnw
  rw [hn] at hnw
  refine ScratchSort.usizes_update hb hS (hm.sameOutside_within hA.wf hw) hv hlen (by omega)
    (fun i hi => .inl ?_) hR hwr hk
  rw [inRange_iff (by rw [hn]; omega), toNat_add_ofNat _ _ (by omega), hn]
  omega

omit [Host] in
theorem writable_sw : writable sw = [(0, 0, 816), (4, 0, 8), (5, 0, 8)] := by decide

/-- A byte in a range `writable A`, the frame and two born regions of `n` bytes (the swaps' words):
in the frame or one of the two. -/
theorem sw_lim {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k m0 816 (Out σ S m0) (Hv m0) A P g st
        (rtRel σ.own)) (hcA : FrameCut A) {r4 r5 n : Nat}
    (h4 : A.rs[4]? = some (r4, n)) (h5 : A.rs[5]? = some (r5, n))
    (hlim : writable A = [(0, 0, 816), (4, 0, n), (5, 0, n)]) {a : BitVec 64}
    (h : InLim (A.envAt k g st.data) (writable A) a) :
    FrameByte 816 m0 a ∨ InRange (g r4) n a ∨ InRange (g r5) n a := by
  rw [hlim] at h
  obtain ⟨q, hq, b, sz, hbq, h1, h2⟩ := h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact .inl (ScratchSort.dirty_frame hA hcA ⟨_, List.mem_singleton_self _, b, sz, hbq, h1, h2⟩)
  · rw [regions_of h4] at hbq
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbq)
    have hnw := hA.wf.noWrap 4 _ _ (regions_of h4)
    simp only at h1 h2
    exact .inr (.inl (by rw [inRange_iff hnw]; omega))
  · rw [regions_of h5] at hbq
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbq)
    have hnw := hA.wf.noWrap 5 _ _ (regions_of h5)
    simp only at h1 h2
    exact .inr (.inr (by rw [inRange_iff hnw]; omega))

/-- **From the reverse's single swaps**: the swap of the words `j` and `L - 1 - j`; the next, or the
sorted run of the reversed words. -/
theorem sw_step (hp : Placed code k) (hS : 816 ≤ S) (hpre : DriftSortPreP rt S σ eager sizes xs c sp m0)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 816 (Out σ S m0) (Hv m0) sw (Pq rt σ S m0 sw (PSw m0 sizes xs eager c)) g st (rtRel σ.own)) :
    Eventually (step1 Host.exe) (fun st' =>
      (∃ g', At2 k m0 816 (Out σ S m0) (Hv m0) sw (Pq rt σ S m0 sw (PSw m0 sizes xs eager c)) g' st' (rtRel σ.own) ∧
        (g 39).toNat - (g 35).toNat > (g' 39).toNat - (g' 35).toNat ∧ g' 23 = g 23) ∨
      ∃ g', At2 k m0 816 (Out σ S m0) (Hv m0) dp (Pq rt σ S m0 dp (PDp m0 sizes xs eager c)) g' st' (rtRel σ.own) ∧
        g' 23 = g 23) st := by
  have hb := pre_base hpre
  obtain ⟨-, -, -, -, W, R, rs, ds, L, j, hctx, hv, hadj, hL2, hLR, hj, g35, g39, g40, g41, g38⟩ := hA.p
  obtain ⟨hclo, hmg, hperm, hruns, hbot, hst, hds, h23, h24, h26, h27, h2, h28⟩ := id hctx
  have hlen : (W ++ R).length = xs.length := hperm.length_eq
  have hend := hb.v_end
  rw [List.length_append] at hlen
  set T := R.take L with hT
  have hTl : T.length = L := List.length_take_of_le hLR
  have hl : (W ++ revK T j ++ R.drop L).length = xs.length := by simp [revK_length, hTl]; omega
  set E := sw.envAt k g st.data with hE
  have hr0 : E.regions[0]? = some (rspOf m0 - BitVec.ofNat 64 816, 824) := by
    rw [← ScratchSort.base17 hA]; exact regions_of (B := sw) (r := 0) rfl
  obtain ⟨ra, rb⟩ := revK_at T (j := j) (by omega)
  rw [hTl] at rb
  have L4 : E.load 4 0 8 = BitVec.ofNat 64 (T.getD j 0) := by
    rw [load_word (regions_of (B := sw) (r := 4) (j := 41) rfl) (i := W.length + j) hv
      (by rw [g41, BitVec.add_zero]) (by omega), getD_mid _ _ _ (by rw [revK_length]; omega), ra]
  have L5 : E.load 5 0 8 = BitVec.ofNat 64 (T.getD (L - 1 - j) 0) := by
    rw [load_word (regions_of (B := sw) (r := 5) (j := 38) rfl) (i := W.length + (L - 1 - j)) hv
      (by rw [g38, BitVec.add_zero]) (by omega), getD_mid _ _ _ (by rw [revK_length]; omega), rb]
  have hslen := (sizes_facts hpre (ScratchSort.keeps_at hb hS hA frameCut_sw)).2.2.2
  have hTv : ∀ p, T.getD p 0 < 2 ^ 64 := fun p => by
    rcases Nat.lt_or_ge p T.length with h | h
    · have := idx_lt hpre hperm (i := W.length + p) (by simp; omega)
      rw [getD_append_r] at this
      rw [hT, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by omega), ← List.getD_eq_getElem?_getD]
      omega
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]; simp
  -- The memory after the swap.
  have hmem : ∀ {s : MachineState} {Sy : SState}, Match E Sy s.data → SwapW Sy →
      writesWithin Sy (writable sw) = true →
      UsizesAt s.data.dmem (reg m0 .rdi) (W ++ revK T (j + 1) ++ R.drop L) := by
    intro s Sy hm ⟨w4, w5⟩ hww
    have u4 := Coarsen.usize_leaf (off := 0) hm (regions_of (B := sw) (r := 4) (j := 41) rfl) (by decide)
      fun t ht => by rw [Nat.zero_add]; exact w4 t ht
    have u5 := Coarsen.usize_leaf (off := 0) hm (regions_of (B := sw) (r := 5) (j := 38) rfl) (by decide)
      fun t ht => by rw [Nat.zero_add]; exact w5 t ht
    rw [BitVec.add_zero, show (Sym.load 5 0 8).eval E = E.load 5 0 8 from rfl, L5, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (hTv _), g41] at u4
    rw [BitVec.add_zero, show (Sym.load 4 0 8).eval E = E.load 4 0 8 from rfl, L4, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (hTv _), g38] at u5
    have hget : ∀ t, (W ++ revK T (j + 1) ++ R.drop L).getD t 0 =
        if t = W.length + j then T.getD (L - 1 - j) 0 else if t = W.length + (L - 1 - j) then T.getD j 0
        else (W ++ revK T j ++ R.drop L).getD t 0 := fun t => by
      split_ifs with e1 e2
      · subst e1; rw [getD_mid _ _ _ (by rw [revK_length]; omega), revK_succ_getD T (by omega) (by omega), hTl]
        simp
      · subst e2; rw [getD_mid _ _ _ (by rw [revK_length]; omega), revK_succ_getD T (by omega) (by omega), hTl]
        simp only [show L - 1 - j ≠ j by omega, ↓reduceIte]
      · exact getD_mid_eq (by simp [revK_length]) fun p hp ht => by
          rw [revK_length] at hp
          rw [revK_succ_getD T (by omega) hp, hTl]
          simp only [show p ≠ j by omega, show p ≠ L - 1 - j by omega, ↓reduceIte]
    refine v_update hS hpre hA hm hww hl hv (by simp [revK_length])
      (wr := fun t => t = W.length + j ∨ t = W.length + (L - 1 - j)) (fun a h => ?_) (fun t ht hw => ?_)
      (fun t ht hw => ?_)
    · rcases sw_lim hA frameCut_sw (r4 := 41) (r5 := 38) rfl rfl writable_sw h with h | h | h
      · exact .inr h
      · exact .inl ⟨W.length + j, by omega, .inl rfl, by rwa [g41] at h⟩
      · exact .inl ⟨W.length + (L - 1 - j), by omega, .inr rfl, by rwa [g38] at h⟩
    · rw [List.getElem_eq_getD 0, hget]
      rcases hw with rfl | rfl
      · simpa using u4
      · simp only [show W.length + (L - 1 - j) ≠ W.length + j by omega, ↓reduceIte]; exact u5
    · rw [List.getElem_eq_getD 0, List.getElem_eq_getD 0, hget]
      simp only [show ¬t = W.length + j from fun h => hw (.inl h),
        show ¬t = W.length + (L - 1 - j) from fun h => hw (.inr h), ↓reduceIte]
  have c39 : (SBool.cmp .eq .W64 (.var 39) inc35).eval E = decide (L / 2 = j + 1) := by
    show CmpOp.apply .eq .W64 (g 39) (BinOp.apply .add .W64 (g 35) (BitVec.ofNat 64 1)) = _
    rw [eq_toNat, g39, g35, add_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wSw ⟨trivial, trivial, trivial⟩
    ⟨fun s ⟨hm, hc, hpc⟩ => .done _ (.inl ⟨gOf σSwN E, ?_⟩), fun s ⟨hm, hc,
        hpc⟩ => .done _ (.inr ⟨gOf (σSorted (.var 40)) E, ?_, gOf_none (by decide)⟩), trivial⟩
  · -- the next swap
    have h1 : (SBool.not (.cmp .eq .W64 (.var 39) inc35)).eval E = true := hc.1
    have h1' : L / 2 ≠ j + 1 := by
      have : (!(SBool.cmp .eq .W64 (.var 39) inc35).eval E) = true := h1
      rwa [c39, Bool.not_eq_true', decide_eq_false_iff_not] at this
    have e : ∀ j < 29, gOf σSwN E j = g j := fun j hj => gOf_none (by revert hj; revert j; decide)
    have g35' : gOf σSwN E 35 = BitVec.ofNat 64 (j + 1) := by
      show BinOp.apply .add .W64 (g 35) (BitVec.ofNat 64 1) = _; rw [g35, add_ofNat]
    have g39' : gOf σSwN E 39 = g 39 := gOf_none (by decide)
    obtain ⟨hww, -⟩ := ScratchSort.ww_of_edgeOkF okSwSw
    refine ⟨to_sw hS hpre hA frameCut_sw hm hpc okSwSw e hctx
      (stackAt_leaf hm hr0 wRun_stack.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hst hds)
      (hmem hm wSw_mem.1 hww) hadj hL2 hLR (by omega) g35' (g39'.trans g39) ((gOf_none (by decide)).trans g40)
      ?_ ?_, ?_, gOf_none (by decide)⟩
    · show BinOp.apply .add .W64 (g 28) (BinOp.apply .mul .W64 (BinOp.apply .add .W64 (g 35) (BitVec.ofNat 64 1))
        (BitVec.ofNat 64 8)) = _
      rw [h28, g35, add_ofNat, addr2]
    · show BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551608) (g 38) = _
      rw [g38, show W.length + (L - 1 - j) = W.length + (L - 1 - (j + 1)) + 1 by omega, dec8_addr]
    · rw [g39', g35', g35, g39, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
  · -- the last swap: the sorted run of the reversed words
    have h1 : (SBool.not (.cmp .eq .W64 (.var 39) inc35)).eval E = false := hc.1
    have h1' : L / 2 = j + 1 := by
      have : (!(SBool.cmp .eq .W64 (.var 39) inc35).eval E) = false := h1
      rwa [c39, Bool.not_eq_false', decide_eq_true_eq] at this
    obtain ⟨hww, -⟩ := ScratchSort.ww_of_edgeOkF okSwDp
    have hv' := hmem hm wSw_mem.2 hww
    rw [← h1', ← hTl, revK_half, List.append_assoc] at hv'
    refine run_dp hS hpre hA frameCut_sw hm hpc okSwDp (by decide) hclo hmg hv' ?_ hruns hbot
      (stackAt_leaf hm hr0 wRun_stack.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hst hds) hds h23 h26
      (by rw [List.length_reverse, hTl]; omega) ?_
    · refine List.Perm.trans ?_ hperm
      refine List.Perm.append_left W ?_
      rw [hTl]
      exact ((List.reverse_perm T).append_right (R.drop L)).trans
        (List.Perm.of_eq (by rw [hT, List.take_append_drop]))
    · show RunOk _ _ _ ((sortedS (.var 40)).eval E).toNat _
      rw [sortedS_val (E := E) (a := .var 40) (L := L) g40 (by omega)]
      have := rev_runOk (sizes := sizes) (kk := (reg m0 .rcx).toNat) (eager := eager)
        (T := T) (by have := adj_take hadj hLR; exact this)
      rwa [hTl] at this


end

end

end ProverAsm.Bus.X64.LayoutOf.StackOffsets.DriftSort
