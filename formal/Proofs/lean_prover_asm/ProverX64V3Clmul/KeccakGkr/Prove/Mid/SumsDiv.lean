module

public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.SumsMemset
public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.ValueSteps
import ProverX64V3Clmul.KeccakGkr.Prove.Mid.Away
import all Kraken.X64.Semantics
import all Kraken.X64.OmniSemantics

/-!
# `step_sums`' sums buffer and job: from `memset` to the dispatch's head (x86-64)

- `c919_step`: the registers back, to the last entry's stores (`c970`): the last entry a region of
  the cut (`fresh_last`);
- `c970_step`: the last entry zeroed (`zero_bytes`), the closure and the chunks' slice stored;
  `n = 0` is infeasible; to the division, `divq` (`c1000`) or `divl` (`c1006`, `n < 2^32`), the
  chunk `512`, the quotient `n / 512`, the remainder `0` (`PDiv2`);
- `c1000_step`, `c1006_step`: the division;
- `c1001_step`, `c1007_step`: the task count `⌈n / 512⌉ = n / 512`, `n`, `pr` and `data` stored, at
  the head (`c1018`, `P1018`);
- `to1018`: from `c883` to the head, or a stop.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier LeanVM.Protocol.Compile
open ProverX64V3Clmul.KeccakGkr.WitnessProve

/-! ## Bytes a walk zeroed -/

public section

variable [Kraken.Labels]

/-- **Bytes a walk wrote zero**: each of the `n` bytes from region `r`'s base, written by a `0`
whose newest write starts on an `8`-byte boundary. -/
theorem zero_bytes {env : Env} {S : SState} {m : MachineData} (hm : Match env S m) {r : Nat}
    {b : BitVec 64} {sz n : Nat} (hb : env.regions[r]? = some (b, sz)) (hsz : n ≤ sz)
    (hw : (List.range n).all (fun i ↦ decide (findWrite r i S.mem = some (.lit 0, i % 8))) = true) :
    ∀ i < n, m.dmem.get? (b + BitVec.ofNat 64 i) = some 0 := by
  intro i hi
  have h := hm.mem r b sz hb i (by omega)
  unfold memByte at h
  have hf : findWrite r i S.mem = some (.lit 0, i % 8) := by
    simpa using List.all_eq_true.mp hw i (List.mem_range.mpr hi)
  rw [hf] at h
  rw [h]
  simp [byteOf, Sym.eval]

end

/-! ## The steps -/

public section

variable [Host] {k : Nat} {c : Call}

omit [Host] in
theorem c970_regions [Kraken.Labels] (g : Nat → BitVec 64) :
    c970.regions g = c919.regions g ++ [(g 126, 48)] := by
  simp [Cut.regions, c970, c919, base, List.map_append]

/-- **The last entry, a new region of `c970`** (born), from the buffer's block of the run. -/
theorem fresh_last (he : Entry c) {g g' : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 2008 (Out c) NoH c919 (PZ k919 c) g st) (hlow : ∀ i < 126, g' i = g i)
    (h126 : g' 126 = g 82 + BitVec.ofNat 64 (48 * nM c - 48)) {d : MachineData}
    {lines : Nat → BitVec 64 × Nat} {bl : List Region} {σc : RtState}
    (hr : RunAt c lines bl (sp1 c) σc d) (hbl : sumsBl c g ∈ bl) :
    Fresh2 c.m0 d (Out c) c970 g' 8 := by
  have hlowR : c919.regions g' = entryC.regions (gE c) := by
    rw [← regions_onEntry hA ⟨rfl, rfl⟩]
    show c919.rs.map (fun p ↦ (g' p.1, p.2)) = c919.rs.map (fun p ↦ (g p.1, p.2))
    refine List.map_congr_left fun p hp ↦ ?_
    rw [show c919.rs = rs0 from rfl, rs0_eq] at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rw [hlow p.1 (by rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)]
  have hlt := nM_lt he
  have hge := nM_ge he
  have hnw := hr.blockNw hbl
  have hnw' : (g 82).toNat + 48 * nM c ≤ 2 ^ 64 := hnw
  -- The last entry's bytes are the buffer's.
  have hin : ∀ i < 48, InRange (sumsBl c g).1 (sumsBl c g).2 (g' 126 + BitVec.ofNat 64 i) :=
    fun i hi ↦ by
      rw [h126, add_add_ofNat]
      exact inRange_of_lt _ (by show 48 * nM c - 48 + i < 48 * nM c; omega)
  have hlen : (entryC.regions (gE c)).length = 8 := rfl
  intro r hr8 b n hb
  rw [c970_regions, hlowR, List.getElem?_append_right (by omega), hlen] at hb
  obtain rfl : r = 8 := by
    rcases Nat.lt_or_ge (r - 8) 1 with h | h
    · omega
    · rw [List.getElem?_eq_none (by simp; omega)] at hb; cases hb
  simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, rfl⟩ := hb
  refine ⟨fun i hi ↦ (hr.block_off hbl (hin i hi)).2, ?_, fun r2 b2 n2 hne hb2 _ ↦ ?_,
    fun h ↦ absurd (by simp [c970]) h, fun _ i hi ↦ ?_⟩
  · unfold NoWrap
    rw [h126, toNat_add_ofNat _ _ (by omega)]
    omega
  · have h8 : r2 < 8 := by
      by_contra h
      rw [c970_regions, hlowR, List.getElem?_append_right (by omega), hlen,
        List.getElem?_eq_none (by simp; omega)] at hb2
      cases hb2
    rw [c970_regions, hlowR, List.getElem?_append_left (by omega)] at hb2
    obtain ⟨-, hmap, hno⟩ := he.regions_clean hb2
    have hpos : 0 < n2 := by
      rw [entry_regions] at hb2
      have := List.mem_of_getElem? hb2
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at this
      rcases this with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ |
        ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> decide
    refine apart_of_bytes (by decide) hpos fun i hi hin' ↦ ?_
    obtain ⟨j, hj, hje⟩ := eq_add_of_inRange hin'
    rcases hr.block_out hbl (hin j hj) with h' | h'
    · exact hno i hi (hje ▸ h')
    · exact not_unm_of_isSome (hmap i hi) (hje ▸ h')
  · rcases hr.block_out hbl (hin i hi) with h' | h'
    · exact .inl h'
    · exact .inr (Option.isNone_iff_eq_none.mp h')

end

end ProverX64V3Clmul.KeccakGkr.Prove
