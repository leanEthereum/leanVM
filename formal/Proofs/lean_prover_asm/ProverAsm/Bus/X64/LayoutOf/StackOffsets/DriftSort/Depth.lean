module

public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.DriftSort.Div

/-!
# `drift::sort`: the next run's depth

`dp_step`: from `dp`, the next run's depth in the merge tree (`merge_tree_depth`, ghost 49), at most
`64` whatever the scaled midpoints (`depthS_le`: `bsr`'s index xor `63`, or `64` for equal ones),
then the push (`ps`) when the stack has fewer than two entries, else the merge loop's head (`mh`).
The walk keeps `v` and the run stack.
-/

namespace ProverAsm.Bus.X64.LayoutOf.StackOffsets.DriftSort

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Whir
open ProverX64V3Clmul.Verifier.StackOffsetsClosure0Closure05
open ProverAsm.Commit.X64 (bsr_toNat ult_toNat)
open ScratchSort (Hv BornApart)

set_option Elab.async false

@[expose] public section

theorem frameCut_dp : FrameCut dp := ⟨rfl, fun q hq => by simpa [dp, mcut] using hq⟩
theorem frameCut_ps : FrameCut ps := ⟨rfl, fun q hq => by simpa [ps, mcut] using hq⟩
theorem frameCut_mh : FrameCut mh := ⟨rfl, fun q hq => by simpa [mh, mcut] using hq⟩

/-- `xor 63` in 32 bits of a bit index or of `127`: at most `64`. -/
theorem xor63_le : ∀ b < 128, (b < 64 ∨ b = 127) →
    (BinOp.apply .xor .W32 (BitVec.ofNat 64 b) (BitVec.ofNat 64 63)).toNat ≤ 64 := by
  decide +kernel

/-- **The depth is at most `64`.** -/
theorem depthS_le [Kraken.Labels] (E : Env) : (depthS.eval E).toNat ≤ 64 := by
  show (BinOp.apply .xor .W32 (if CmpOp.apply .eq .W64 (xorS.eval E) (BitVec.ofNat 64 0) = true then
    BitVec.ofNat 64 127 else UnOp.apply .bsr .W64 (xorS.eval E)) (BitVec.ofNat 64 63)).toNat ≤ 64
  split
  · exact xor63_le 127 (by decide) (.inr rfl)
  · rename_i h
    have hne : xorS.eval E ≠ 0 := fun h' => h (by rw [h']; rfl)
    have h0 : (xorS.eval E).toNat ≠ 0 := fun h0 => hne (BitVec.eq_of_toNat_eq (by simpa using h0))
    have hlt : Nat.log2 (xorS.eval E).toNat < 64 := (Nat.log2_lt h0).mpr (BitVec.isLt _)
    rw [show UnOp.apply .bsr .W64 (xorS.eval E) = BitVec.ofNat 64 (Nat.log2 (xorS.eval E).toNat) from
      BitVec.eq_of_toNat_eq (by rw [bsr_toNat hne, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])]
    exact xor63_le _ (by omega) (.inl hlt)

section
variable [Host] {rt : Runtime} {S : Nat} {σ : RtState} {eager : Bool} {sizes xs : List Nat}
  {c sp : BitVec 64} {m0 : MachineData} {k : Nat}

/-- **From `dp`**: the depth, then the push or the merge loop's head. -/
theorem dp_step (hp : Placed code k) (hS : 816 ≤ S) (hpre : DriftSortPreP rt S σ eager sizes xs c sp m0)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 816 (Out σ S m0) (Hv m0) dp (Pq rt σ S m0 dp (PDp m0 sizes xs eager c)) g st (rtRel σ.own)) :
    Eventually (step1 Host.exe) (fun st =>
      (∃ g', At2 k m0 816 (Out σ S m0) (Hv m0) ps (Pq rt σ S m0 ps (PPs m0 sizes xs eager c)) g' st (rtRel σ.own) ∧
        g' 23 = g 23) ∨
      ∃ g', At2 k m0 816 (Out σ S m0) (Hv m0) mh (Pq rt σ S m0 mh (PMh m0 sizes xs eager c)) g' st (rtRel σ.own) ∧
        g' 23 = g 23) st := by
  have hb := pre_base hpre
  obtain ⟨-, -, -, -, hclo, hmg, W, N, R, rs, ds, ⟨hv, hperm, hruns, hbot, hst, hds⟩, hN, hNR, h23, h26,
    hN0⟩ := hA.p
  have hNe : N ≠ [] := List.ne_nil_of_length_pos hN0
  have hlen : (W ++ (N ++ R)).length = xs.length := hperm.length_eq
  have e17 := ScratchSort.base17 hA
  have hr0 : (dp.envAt k g st.data).regions[0]? = some (rspOf m0 - BitVec.ofNat 64 816, 824) := by
    rw [← e17]; rfl
  -- Each edge: `v` and the stack kept, the regions `rs0`, the depth.
  have hleaf : ∀ {Sy : SState} {s : MachineState} {B : Cut2} {Q : List Nat → List Nat → Prop},
      Match (dp.envAt k g st.data) Sy s.data → edgeOkF 18 σDp dp B 4 Sy (writable dp) = true →
      StackKept Sy = true → Q N ds →
      Next m0 sizes xs eager (gOf σDp (dp.envAt k g st.data)) s.data.dmem Q ∧
        (gOf σDp (dp.envAt k g st.data) 49).toNat ≤ 64 := by
    intro Sy s B Q hm hok hs hQ
    obtain ⟨hww, -⟩ := ScratchSort.ww_of_edgeOkF hok
    exact ⟨⟨W, N, R, rs, ds, ⟨ScratchSort.v_leaf hb hS hA frameCut_dp rfl hm hww hlen hv, hperm, hruns,
      hbot, stackAt_leaf hm hr0 hs hst hds, hds⟩, hN, hNR, h23, h26, hQ⟩, depthS_le _⟩
  have hregs : ∀ {B : Cut2}, B.rs = rs0 → 0 ∉ B.ro ∧ 1 ∈ B.ro ∧ 2 ∈ B.ro ∧ 3 ∈ B.ro → B.born = [] →
      RegsOk σ S m0 B (gOf σDp (dp.envAt k g st.data)) ∧ BornApart B (gOf σDp (dp.envAt k g st.data)) :=
    fun hrs hro hbn => rs0_regsOk hpre hrs hro hbn e17 hclo
  have hal : ∀ {B : Cut2} {Sy : SState} {s : MachineState}, B.rs.take 4 = rs0 → B.aliases = clos →
      Match (dp.envAt k g st.data) Sy s.data → edgeOkF 18 σDp dp B 4 Sy (writable dp) = true →
      ∀ q ∈ B.aliases, q.1.eval (B.envAt k (gOf σDp (dp.envAt k g st.data)) s.data) =
        (B.envAt k (gOf σDp (dp.envAt k g st.data)) s.data).base q.2.1 + BitVec.ofInt 64 q.2.2 :=
    fun hrs hcl hm hok => by
      rw [hcl]
      exact clos_al hpre hrs hclo (ScratchSort.keeps_leaf hb hS hA frameCut_dp (fun r hr => by cases hr) hm
        (ScratchSort.ww_of_edgeOkF hok).1) (hA.fixed.regs .r9)
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wDp ⟨trivial, trivial, trivial⟩
    ⟨fun s ⟨hm, hc, hpc⟩ => .done _ (.inl ⟨gOf σDp (dp.envAt k g st.data), ?_, gOf_none (by decide)⟩),
      fun s ⟨hm, hc, hpc⟩ => .done _ (.inr ⟨gOf σDp (dp.envAt k g st.data), ?_, gOf_none (by decide)⟩), trivial⟩
  · -- fewer than two entries: the push
    have h2 : CmpOp.apply .ult .W64 (g 26) (BitVec.ofNat 64 2) = true := hc.1
    rw [ult_toNat] at h2
    simp only [BitVec.toNat_ofNat, decide_eq_true_eq] at h2
    obtain ⟨hnext, h49⟩ := hleaf hm okDpPs wDp_stack.1 (Q := fun N ds =>
      (N = [] → (gOf σDp (dp.envAt k g st.data) 49).toNat = 0) ∧
        (ds.length < 2 ∨ ds.getLastD 0 < (gOf σDp (dp.envAt k g st.data) 49).toNat))
      ⟨fun h => absurd h hNe, .inl (by rw [hst.1]; omega)⟩
    obtain ⟨hreg, hba⟩ := hregs (B := ps) rfl (by decide) rfl
    exact ScratchSort.next_at hb hS hA frameCut_dp frameCut_ps (by decide) hm hpc okDpPs hreg hba
      (hal rfl rfl hm okDpPs) (fun q hq => by
        simp only [ps, mcut, List.mem_singleton] at hq
        subst hq
        show (g 26).toNat < 66
        omega) ⟨hclo, hmg, h49, hnext⟩
  · -- two entries or more: the merge loop
    have h2 : CmpOp.apply .ult .W64 (g 26) (BitVec.ofNat 64 2) = false := hc.1
    rw [ult_toNat] at h2
    simp only [BitVec.toNat_ofNat, decide_eq_false_iff_not, Nat.not_lt] at h2
    obtain ⟨hnext, h49⟩ := hleaf hm okDpMh wDp_stack.2
      (Q := fun N ds => (N = [] → (gOf σDp (dp.envAt k g st.data) 49).toNat = 0) ∧ 2 ≤ ds.length)
      ⟨fun h => absurd h hNe, by rw [hst.1]; omega⟩
    obtain ⟨hreg, hba⟩ := hregs (B := mh) rfl (by decide) rfl
    exact ScratchSort.next_at hb hS hA frameCut_dp frameCut_mh (by decide) hm hpc okDpMh hreg hba
      (hal rfl rfl hm okDpMh) (fun q hq => by
        simp only [mh, mcut, List.mem_singleton] at hq
        subst hq
        show (g 26).toNat < 67
        have := hds.length_le
        rw [hst.1] at this
        omega) ⟨hclo, hmg, h49, hnext⟩

end

end

end ProverAsm.Bus.X64.LayoutOf.StackOffsets.DriftSort
