module

public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.ScanGrpKit

/-!
# `Witness::prove`'s groups: the steps (x86-64)

The groups' loops of `ScanCuts`, table `t`'s (`0`: `c616`, `c632`, `c605`; `1`: `c684`, `c699`,
`c673`), from the leaves of `ScanWalksG`:

- `loop_push`: from the loop's head (`PGl`) to a group's push (`PGp`), room in the groups' `Vec`;
- `loop_grow`: the same through `grow_one`, the `Vec` full;
- `push_step`: the group pushed, to the next group, the next table or the groups built.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region)
open ProverAsm.Model.KeccakGkr (grpSize)

public section

variable [Kraken.Labels]

/-- **The group's size and the slots left after it**, from the code's two branches (`cmp $8`): the
size `2^log2 n` below `8`, or `8`. -/
theorem push_size {env : Env} {n : Nat} (h71 : env.vars 71 = BitVec.ofNat 64 n) (hn : 0 < n)
    (hn64 : n < 2 ^ 64) {rbp r : Sym}
    (hbr : (rbp = sizeS ∧ r = .bin .sub .W64 (.var 71) sizeS ∧
        (SBool.cmp .ult .W64 sizeS (.lit 8)).eval env = true) ∨
      (rbp = .lit 8 ∧ r = .bin .sub .W64 (.var 71) (.lit 8) ∧
        (SBool.cmp .ult .W64 sizeS (.lit 8)).eval env = false)) :
    rbp.eval env = BitVec.ofNat 64 (grpSize n) ∧ r.eval env = BitVec.ofNat 64 (n - grpSize n) := by
  have hx : BitVec.ofNat 64 n ≠ 0 := fun h ↦ by
    have := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn64] at this
    have h0 : n = 0 := by simpa using this
    omega
  have hxn : (BitVec.ofNat 64 n).toNat = n := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn64]
  have hs := gsize_eval h71 hx
  rw [hxn] at hs
  have hle : 2 ^ Nat.log2 n ≤ n := Nat.log2_self_le (by omega)
  have hlt : 2 ^ Nat.log2 n < 2 ^ 64 := Nat.lt_of_le_of_lt hle hn64
  have hc : (SBool.cmp .ult .W64 sizeS (.lit 8)).eval env = decide (2 ^ Nat.log2 n < 8) := by
    show (BitVec.ult (low .W64 (sizeS.eval env)) (low .W64 (BitVec.ofNat 64 8))) = _
    rw [low_W64, low_W64, hs, BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
    rfl
  have hsub : ∀ m, m ≤ n → (Sym.bin .sub .W64 (.var 71) (.lit m)).eval env =
      BitVec.ofNat 64 (n - m) := fun m hm ↦ by
    show BinOp.apply .sub .W64 (env.vars 71) (BitVec.ofNat 64 m) = _
    simp only [BinOp.apply, low_W64, ext_W64, h71]
    exact BitVec.ofNat_sub_ofNat_of_le _ _ (by omega) hm
  rcases hbr with ⟨rfl, rfl, hb⟩ | ⟨rfl, rfl, hb⟩
  · rw [hc, decide_eq_true_eq] at hb
    rw [grpSize_lt8 hb]
    refine ⟨hs, ?_⟩
    show BinOp.apply .sub .W64 (env.vars 71) (sizeS.eval env) = _
    rw [hs]
    exact hsub _ hle
  · rw [hc, decide_eq_false_iff_not] at hb
    rw [grpSize_ge8 hb]
    exact ⟨rfl, hsub 8 (by omega)⟩

omit [Kraken.Labels] in
/-- A group's push's ghosts: the slots left, the size, the entry. -/
theorem σgrp_ghosts (S : SState) (r : Reg64) :
    ∀ q ∈ σgrp S r, 21 ≤ q.1 ∧ q.1 ≠ 101 ∧ q.1 ≠ 102 := by
  simp [σgrp]

theorem σgrp_keep {S : SState} {r : Reg64} {env : Env} :
    GrpKeep env.vars (gOf (σgrp S r) env) := by
  unfold GrpKeep
  refine And.intro (fun i hi ↦ gOf_keep fun q hq h ↦ ?_) (fun i hi ↦ gOf_keep fun q hq h ↦ ?_)
  · simp only [σgrp, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> simp at h <;> omega
  · simp only [σgrp, List.mem_cons, List.not_mem_nil, or_false] at hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hq with rfl | rfl | rfl <;> simp at h <;> omega

end

/-! ## The loop's head to a push -/

public section

variable [Host] {k : Nat} {c : Call}

/-- **From the groups' loop to a push** (`c616` to `c605`, `c684` to `c673`), room in the groups'
`Vec`: the push's group, `grpSize` of the slots left. -/
theorem loop_push (he : Entry c) {t : Nat} (ht : t < 2) {A B : Cut2} {g : Nat → BitVec 64}
    {st st' : MachineState} (hA : At2 k c.m0 2008 (Out c) NoH A (PGl c t) g st (rtRel (RelC c))) (hE : OnEntry A)
    {S : SState} (hm : Match (A.envAt k g st.data) S st'.data)
    (hpc : st'.pc = Host.addrOf (k + B.i)) {r : Reg64}
    (hW : writesWithin S lim0 = true) (hWm : writesWithin S limMu = true)
    (hok : edgeOkF 18 (σgrp S r) A B 8 S lim0 = true)
    (hcv : (A.dirty ++ lim0).all (covered (σgrp S r) [] A B) = true)
    (hBrs : B.rs = rs0 ++ [(74, 24)]) (hBal : B.aliases = [(grpAt, 8, 0)])
    (hBbd : B.bounds = [alignFact 0 16]) (hBborn : B.born = [8])
    (hsz : ∀ n, g 71 = BitVec.ofNat 64 n → 0 < n → n < 2 ^ 64 →
      (regOf S .rbp).eval (A.envAt k g st.data) = BitVec.ofNat 64 (grpSize n) ∧
      (regOf S r).eval (A.envAt k g st.data) = BitVec.ofNat 64 (n - grpSize n))
    (hroom : g 102 ≠ g 100) :
    At2 k c.m0 2008 (Out c) NoH B (PGp c t) (gOf (σgrp S r) (A.envAt k g st.data)) st' (rtRel (RelC c)) := by
  obtain ⟨hk, hp, j, gs, hgd, hj, h71⟩ := hA.p
  set n := (slotsM c t).length - j with hn
  have hlen := (hp t ht).le
  have hn64 : n < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.sub_le _ _)
    (Nat.lt_of_le_of_lt hlen (slotsCap g t).isLt)
  obtain ⟨h73, h71'⟩ := hsz n h71 (by omega) hn64
  obtain ⟨⟨lines, σc, hr⟩, -, -⟩ := hk.run
  have hgs64 : gs.length < 2 ^ 64 := Nat.lt_of_le_of_lt hgd.cap (g 100).isLt
  have hroom' : gs.length < (g 100).toNat := by
    refine Nat.lt_of_le_of_ne hgd.cap fun he' ↦ hroom ?_
    rw [hgd.len, he', BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have h102 : (g 102).toNat = gs.length := by
    rw [hgd.len, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hgs64]
  have hne : g 100 ≠ 0 := fun h0 ↦ by rw [h0] at hroom'; simp at hroom'
  have hblk : (g 101, 24 * (g 100).toNat) ∈ scanBl c g (grpsBl g) :=
    ex_scanBl _ (grpBl_sub_grps _ (by rw [grpBl, capBl_of_ne hne]; exact List.mem_singleton_self _))
  have hb0 := region0 hA (A := A) (by rw [hE.rs]; rfl)
  refine grp_edge he hA hE hm hpc hW hWm hok hcv (σgrp_ghosts S r)
    (by simp [gOf, sv, σgrp, List.lookup]) hBrs hBal hBbd hBborn hr hblk (by rw [h102]; exact hroom')
    fun hK hs hdf ↦ ?_
  have e := σgrp_keep (S := S) (r := r) (env := A.envAt k g st.data)
  obtain ⟨hk1, hp1, hgd1⟩ := grp_congr e hk hp hgd
  obtain ⟨hk2, hp2, hgd2⟩ := grp_write he hk1 hp1 hgd1 hK hs (fun p ↦ limMu_stack he hb0)
    (agree_muWalk he hb0 hs) (hdf.trans hk.k.df)
  refine ⟨hk2, hp2, j, gs, hgd2, hj, ?_, ?_, ?_⟩
  · show ((regOf S .rbp).eval (A.envAt k g st.data)).toNat = _
    have h8 : grpSize n ≤ 8 := Nat.min_le_left _ _
    rw [h73, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt h8 (by decide))]
  · exact h71'
  · rw [e.2 100 (by simp)]
    exact hroom'

end

end ProverX64V3Clmul.KeccakGkr.Prove
