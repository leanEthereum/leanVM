module

public import ProverX64V3Clmul.BitFold.NibLoop

/-!
# `BitFold::new`, x86v3clmul: the nibble loop's edges

`NibAt`: the facts every leaf of a pass of the nibble loop shares (`nib_at`); `nib_next`: a leaf
back at `nib`, the next entry, in the same chunk or the next one.
-/

namespace ProverX64V3Clmul.BitFold

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Mle
open ProverAsm.Statement.Commit (off)
open LeanVM.Parameters
open ProverX64V3Clmul.Field.BitFoldNew (code)

public section

theorem nib_labels : nib.labels = gotLs := rfl

/-- Two live blocks of the function are apart. -/
theorem apart_NT [Kraken.Labels] {c : Call} {σ' : RtState} {d : MachineData} {N T : BitVec 64}
    {n t : Nat} (hrt : RtNow c σ' [(N, n), (T, t)] d) : Apart N n T t := by
  have h := hrt.at'.2.1.2.1
  unfold LiveDisjoint at h
  rw [hrt.live] at h
  have := List.rel_of_pairwise_cons (List.Pairwise.sublist (List.sublist_append_left _ _) h)
    (List.mem_singleton_self (T, t))
  exact this

variable [Host] {k : Nat} {c : Call}

/-- **The facts of a pass of the nibble loop** at entry `e` (ghost 28). -/
structure NibAt (c : Call) (g : Nat → BitVec 64) (st : MachineState) : Prop where
  e_lt : (g 28).toNat < 24 * c.nc
  h17 : g 17 = c.base
  h5 : g 5 = c.out
  h18 : g 18 = gotAddr "malloc"
  h19 : g 19 = gotAddr "memset"
  h20 : g 20 = gotAddr "memcpy"
  h30 : g 30 = BitVec.ofNat 64 ((g 28).toNat % 24)
  h6 : (nib.envAt k g st.data).regions[6]? = some (g 26 + BitVec.ofNat 64 (64 * (g 28).toNat), 64)
  hNnw : (g 26).toNat + nibsLen c ≤ 2 ^ 64
  hw : ∀ t < 8, ∀ q < 3, (nib.envAt k g st.data).load 5 (24 * t + 8 * q) 8 =
    eWord (wj c ((g 28).toNat / 24) t) q
  hN : ∀ i < nibsLen c, Heapish c (g 26 + BitVec.ofNat 64 i)
  hT : ∀ i < tabsLen c, Heapish c (g 21 + BitVec.ofNat 64 i)
  apartNT : Apart (g 26) (nibsLen c) (g 21) (tabsLen c)
  hTnw : (g 21).toNat + tabsLen c ≤ 2 ^ 64

theorem nib_at (he : Entry c) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 frameSize (Out c) (Hn c) nib (Pn c) g st (rtRel c.σ.own)) : NibAt (k := k) c g st := by
  have hP := hA.p
  obtain ⟨h17, h5, h18, h19, h20⟩ := base_ghosts (more := [(24, 192), (29, 64)]) rfl nib_labels hA
  have hel : (g 28).toNat < 24 * c.nc := by have := hP.jlt; omega
  obtain ⟨σ', hrt⟩ := hP.rt
  have hN := hrt.heapish (List.mem_cons_self ..)
  have hT := hrt.heapish (b := (g 21, tabsLen c)) (by simp)
  have hH := hrt.handed _ (List.mem_cons_self ..)
  have hb5 : (nib.envAt k g st.data).base 5 = c.w + BitVec.ofNat 64 (192 * ((g 28).toNat / 24)) := by
    rw [Env.base_eq (show (nib.envAt k g st.data).regions[5]? = some (g 24, 192) from rfl), hP.g24]
  refine ⟨hel, h17, h5, h18, h19, h20, ?_, by rw [← hP.g29]; rfl, hH.2.1, ?_, hN, hT, apart_NT hrt,
    (hrt.handed (g 21, tabsLen c) (by simp)).2.1⟩
  · rw [← hP.o_eq, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · refine weights_load hP.jlt hP.rows he.wbytes hb5 (weights_same he hA (fun a h => ?_) fun q hq b n hb => ?_)
    · obtain ⟨t, ht, rfl⟩ := inRange_idx hH.2.1 h
      exact hN t ht
    · simp only [nib, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · rw [region0 hA rfl] at hb; cases hb; exact ⟨by decide, .inl ⟨rfl, rfl⟩⟩
      · change (nib.regions g)[6]? = _ at hb
        rw [nib_regions] at hb; cases hb
        refine ⟨le_refl _, .inr fun i hi => ?_⟩
        rw [hP.g29, addr_add]
        exact hN _ (by simp only [nibsLen, entryBytes] at *; omega)

/-- **After a pass's leaf** whose writes are in the frame, the result and the entry's place: the
runtime, the tables, the nibble entries up to `e`. -/
theorem nib_leaf (he : Entry c) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 frameSize (Out c) (Hn c) nib (Pn c) g st (rtRel c.σ.own)) {S : SState} {d : MachineData}
    (hm : Match (nib.envAt k g st.data) S d) (hnibs : nibsOk S = true) {lim : List (Nat × Nat × Nat)}
    (hlim : lim ⊆ limR) (hW : writesWithin S lim = true) :
    (∃ σ', RtNow c σ' [(g 26, nibsLen c), (g 21, tabsLen c)] d) ∧ TabsAt c (g 21) c.nc d.dmem ∧
      NibsAt c (g 26) ((g 28).toNat + 1) d.dmem := by
  have hP := hA.p
  have hN := nib_at (k := k) he hA
  obtain ⟨σ', hrt⟩ := hP.rt
  have hreg0 := region0 hA rfl
  have e2 : nibsLen c = 1536 * c.nc := by simp only [nibsLen, entryBytes]; omega
  have hoff : (g 26 + BitVec.ofNat 64 (64 * (g 28).toNat)).toNat = (g 26).toNat + 64 * (g 28).toNat :=
    toNat_add_ofNat _ _ (by have := hN.hNnw; have := hN.e_lt; omega)
  -- the ranges `lim`: the frame, the result (clean) or the entry's place (in the nibble block)
  have hreg : ∀ q ∈ lim, ∀ b n, (nib.envAt k g st.data).regions[q.1]? = some (b, n) →
      q.2.2 ≤ n ∧ (q.1 = 6 ∨ q.2.2 ≤ n ∧ Clean c b n) := fun q hq b n hb => by
    have hq' := hlim hq
    simp only [limR, List.mem_cons, List.not_mem_nil, or_false] at hq'
    rcases hq' with rfl | rfl | rfl
    · rw [hreg0] at hb; cases hb; exact ⟨by decide, .inr ⟨by decide, he.frame_clean⟩⟩
    · change (nib.regions g)[1]? = _ at hb
      rw [nib_regions] at hb; cases hb
      exact ⟨by decide, .inr ⟨by decide, by rw [hN.h5]; exact he.out_clean⟩⟩
    · rw [hN.h6] at hb; cases hb; exact ⟨by decide, .inl rfl⟩
  have hsafe : ∀ q ∈ lim, ∀ b n, (nib.envAt k g st.data).regions[q.1]? = some (b, n) →
      q.2.2 ≤ n ∧ ∀ i < n, Safe σ' (b + BitVec.ofNat 64 i) := fun q hq b n hb => by
    have hq' := hlim hq
    simp only [limR, List.mem_cons, List.not_mem_nil, or_false] at hq'
    rcases hq' with rfl | rfl | rfl
    · rw [hreg0] at hb; cases hb; exact ⟨by decide, fun i hi => safe_frame he hrt.own hi⟩
    · change (nib.regions g)[1]? = _ at hb
      rw [nib_regions] at hb; cases hb
      exact ⟨by decide, fun i hi => by rw [hN.h5]; exact safe_out he hrt.own hi⟩
    · rw [hN.h6] at hb; cases hb
      refine ⟨by decide, fun i hi => ?_⟩
      rw [addr_add]
      exact safe_live hrt.at' (b := (g 26, nibsLen c)) (by rw [hrt.live]; simp)
        (by show 64 * (g 28).toNat + i < nibsLen c; have := hN.e_lt; omega)
  refine ⟨⟨σ', RtNow.leaf hA hrt hm hW hsafe⟩, hP.tabs.keep (le_refl _) fun i hi =>
    hm.sameOutside_within hA.wf hW _ fun ⟨q, hq, b, sz, hb, h1, h2⟩ => ?_, ?_⟩
  · obtain ⟨hle, h6 | ⟨-, hcl⟩⟩ := hreg q hq b sz hb
    · rw [h6, hN.h6] at hb; cases hb
      have hap := hN.apartNT
      unfold Apart at hap
      have hTnw := hN.hTnw
      have hel := hN.e_lt
      have := toNat_add_ofNat (g 21) i (by omega)
      simp only [tabsLen, tableBytes, nibsLen, entryBytes] at *
      omega
    · obtain ⟨t, ht, hteq⟩ := addr_of_range (b := b) (a := g 21 + BitVec.ofNat 64 i) (n := sz)
        (by omega) (by omega)
      exact heapish_not_clean (hN.hT i hi) hcl ht hteq
  · exact nibs_step hm hA.wf hN.e_lt hN.hNnw hN.h6 hN.h30 hnibs hN.hw hP.nibs hW fun q hq b n hb => by
      obtain ⟨hle, h6 | ⟨-, hcl⟩⟩ := hreg q hq b n hb
      · exact ⟨hle, .inl h6⟩
      · exact ⟨hle, .inr fun i hi t ht heq => heapish_not_clean (hN.hN i hi) hcl ht heq⟩

omit [Host] in
theorem inLim_cons {env : Env} {q : Nat × Nat × Nat} {l : List (Nat × Nat × Nat)} {a : BitVec 64}
    (h : InLim env (q :: l) a) : InLim env [q] a ∨ InLim env l a := by
  obtain ⟨q', hq', rest⟩ := h
  rcases List.mem_cons.mp hq' with rfl | hq'
  · exact .inl ⟨q', List.mem_singleton_self _, rest⟩
  · exact .inr ⟨q', hq', rest⟩

/-- **A leaf back at `nib`**: the next entry `e + 1`, its ghosts given. -/
theorem nib_next (he : Entry c) {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k c.m0 frameSize (Out c) (Hn c) nib (Pn c) g st (rtRel c.σ.own)) {S : SState}
    (hm : Match (nib.envAt k g st.data) S st'.data) (hpc : st'.pc = Host.addrOf (k + nib.i))
    {σ : List (Nat × Sym)} {p : Nat} (hp5 : 5 ≤ p)
    (hok : edgeOkF 18 σ nib nib p S [(0, 0, 6560), (6, 0, 64)] = true)
    (hcv : [(0, 0, 6560)].all (covered σ [] nib nib) = true) (hnibs : nibsOk S = true)
    (hW : writesWithin S [(0, 0, 6560), (6, 0, 64)] = true)
    (hg : ∀ i, i ∉ [24, 28, 29, 30, 32] → gOf σ (nib.envAt k g st.data) i = g i)
    (he1 : (g 28).toNat + 1 < 24 * c.nc)
    (g28 : (gOf σ (nib.envAt k g st.data) 28).toNat = (g 28).toNat + 1)
    (g29 : gOf σ (nib.envAt k g st.data) 29 = g 26 + BitVec.ofNat 64 (64 * ((g 28).toNat + 1)))
    (g30 : (gOf σ (nib.envAt k g st.data) 30).toNat = ((g 28).toNat + 1) % 24)
    (g24 : gOf σ (nib.envAt k g st.data) 24 = c.w + BitVec.ofNat 64 (192 * (((g 28).toNat + 1) / 24)))
    (g32 : gOf σ (nib.envAt k g st.data) 32 =
      c.w + BitVec.ofNat 64 (192 * (((g 28).toNat + 1) / 24 + 1))) :
    At2 k c.m0 frameSize (Out c) (Hn c) nib (Pn c) (gOf σ (nib.envAt k g st.data)) st' (rtRel c.σ.own) ∧
      μ c 7 (gOf σ (nib.envAt k g st.data)) st'.data < μ c 7 g st.data := by
  have hP := hA.p
  have hN := nib_at (k := k) he hA
  obtain ⟨⟨σ', hrt⟩, htabs, hnibs'⟩ := nib_leaf he hA hm hnibs (by simp [limR]) hW
  have e2 : nibsLen c = 1536 * c.nc := by simp only [nibsLen, entryBytes]; omega
  have hk : KeptOff c.σ.own c.m0.dmem st'.data.dmem := (hA.kept.trans (hm.kept_ro hA.wf)).off
  have hjj : ((g 28).toNat + 1) / 24 < c.nc := by omega
  have hb0 : (nib.envAt k (gOf σ (nib.envAt k g st.data)) st'.data).regions[0]? = some (c.base, 6568) := by
    show (nib.regions _)[0]? = _
    rw [nib_regions, hg 17 (by decide), hN.h17]
    rfl
  have h28 : (gOf σ (nib.envAt k g st.data)) 28 = BitVec.ofNat 64 ((g 28).toNat + 1) := by
    apply BitVec.eq_of_toNat_eq; rw [g28, BitVec.toNat_ofNat]; omega
  refine ⟨At2.nextF (B := nib) (P' := Pn c) (H' := Hn c) hA hm hpc (k0 := 18) (σ := σ) (p := p)
    (lim := [(0, 0, 6560), (6, 0, 64)]) hok ?_ (fun q hq => ?_) (fun q hq => ?_) (fun a h => ?_) ?_, ?_⟩
  · exact nib_fresh he (jj := ((g 28).toNat + 1) / 24) (e := (g 28).toNat + 1) hjj he1 hP.rows
      (by rw [hg 17 (by decide), hN.h17]) (by rw [hg 5 (by decide), hN.h5])
      (by rw [hg 18 (by decide), hN.h18]) (by rw [hg 19 (by decide), hN.h19])
      (by rw [hg 20 (by decide), hN.h20]) g24 (by rw [g29, hg 26 (by decide)])
      (by rw [hg 26 (by decide), hg 21 (by decide)]; exact hrt) hk hp5
  · simp only [nib, List.mem_singleton] at hq
    subst hq
    show (mkAdd64 (.var 26) (mkBin .shl .W64 (.var 28) (.lit 6))).eval _ =
      (nib.envAt k (gOf σ (nib.envAt k g st.data)) st'.data).base 6 + BitVec.ofInt 64 0
    rw [eval_mkAdd64, eval_mkBin, Env.base_eq (show (nib.envAt k (gOf σ (nib.envAt k g st.data)) st'.data).regions[6]? =
      some ((gOf σ (nib.envAt k g st.data)) 29, 64) from rfl)]
    show (gOf σ (nib.envAt k g st.data)) 26 + BinOp.apply .shl .W64 ((gOf σ (nib.envAt k g st.data)) 28) (BitVec.ofNat 64 6) = _
    rw [h28, g29, hg 26 (by decide), show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [show shiftCount Width.W64 (BitVec.ofNat 64 6) = 6 from rfl]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Width.bits,
      Nat.reducePow]
    omega
  · simp only [nib, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact align_ok he hb0
    · show (BinOp.apply .shr .W64 ((gOf σ (nib.envAt k g st.data)) 30) (BitVec.ofNat 64 3)).toNat < 3
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [show shiftCount Width.W64 (BitVec.ofNat 64 3) = 3 from rfl, BitVec.ushiftRight_eq,
        BitVec.toNat_ushiftRight, g30, Nat.shiftRight_eq_div_pow]
      omega
  · -- the frame grows: the frame, or the nibble block
    have hHn : ∀ i < 64, Hn c (gOf σ (nib.envAt k g st.data)) (g 26 + BitVec.ofNat 64 (64 * (g 28).toNat) + BitVec.ofNat 64 i) :=
      fun i hi => by
        unfold Hn
        rw [hg 26 (by decide), addr_add]
        exact inRange_of_lt _ (by omega)
    rcases h with h | h
    · rcases inLim_cons h with h | h
      · exact .inl (covered_all (fun _ _ => rfl) hcv h)
      rcases inLim_cons h with h | h
      · obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
        rw [List.mem_singleton] at hq; subst hq
        rw [hN.h6] at hb; cases hb
        obtain ⟨t, ht, rfl⟩ := addr_of_range (n := 64) h1 (by omega)
        exact .inr (hHn t ht)
      rcases inLim_cons h with h | h
      · exact .inl (covered_all (fun _ _ => rfl) hcv h)
      · obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
        rw [List.mem_singleton] at hq; subst hq
        rw [hN.h6] at hb; cases hb
        obtain ⟨t, ht, rfl⟩ := addr_of_range (n := 64) h1 (by omega)
        exact .inr (hHn t ht)
    · exact .inr (by unfold Hn at h ⊢; rw [hg 26 (by decide)]; exact h)
  · refine ⟨hP.rows, by rw [hg 22 (by decide)]; exact hP.g22, hm.df.trans hP.df,
      by rw [hg 21 (by decide)]; exact hP.t0, by rw [hg 26 (by decide)]; exact hP.n0,
      ⟨σ', by rw [hg 26 (by decide), hg 21 (by decide)]; exact hrt⟩,
      by rw [hg 21 (by decide)]; exact htabs, by rw [g28]; exact hjj, by rw [g30, g28],
      by rw [g24, g28], by rw [g32, g28], by rw [hg 34 (by decide)]; exact hP.g34,
      by rw [hg 35 (by decide)]; exact hP.g35, by rw [g29, g28, hg 26 (by decide)],
      by rw [hg 26 (by decide), g28]; exact hnibs'⟩
  · show 24 * ((gOf σ (nib.envAt k g st.data)) 22).toNat - ((gOf σ (nib.envAt k g st.data)) 28).toNat < 24 * (g 22).toNat - (g 28).toNat
    rw [hg 22 (by decide), g28, hP.g22, BitVec.toNat_ofNat]
    have := hP.rows.nc_lt
    rw [Nat.mod_eq_of_lt (by omega)]
    omega

end

end ProverX64V3Clmul.BitFold
