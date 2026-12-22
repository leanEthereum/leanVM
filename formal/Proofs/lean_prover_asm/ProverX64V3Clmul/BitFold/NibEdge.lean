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

theorem nib_at (he : Entry c) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 frameSize (Out c) (Hn c) nib (Pn c) g st) : NibAt (k := k) c g st := by
  have hP := hA.p
  obtain ⟨h17, h5, h18, h19, h20⟩ := base_ghosts (more := [(24, 192), (29, 64)]) rfl nib_labels hA
  have hel : (g 28).toNat < 24 * c.nc := by have := hP.jlt; omega
  obtain ⟨σ', hrt⟩ := hP.rt
  have hN := hrt.heapish (List.mem_cons_self ..)
  have hT := hrt.heapish (b := (g 21, tabsLen c)) (by simp)
  have hH := hrt.handed _ (List.mem_cons_self ..)
  have hb5 : (nib.envAt k g st.data).base 5 = c.w + BitVec.ofNat 64 (192 * ((g 28).toNat / 24)) := by
    rw [Env.base_eq (show (nib.envAt k g st.data).regions[5]? = some (g 24, 192) from rfl), hP.g24]
  refine ⟨hel, h17, h5, h18, h19, h20, ?_, by rw [← hP.g29]; rfl, hH.2.1, ?_, hN, hT, apart_NT hrt⟩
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

end

end ProverX64V3Clmul.BitFold
