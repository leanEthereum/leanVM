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
  simp [Sym.byteOf, Sym.eval]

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
    (hA : At2 k c.m0 2008 (Out c) NoH c919 (PZ k919 c) g st (rtRel (RelC c))) (hlow : ∀ i < 126, g' i = g i)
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

omit [Host] in
/-- The last entry's address, `buf + 48 n - 48`. -/
theorem lastS_val (x : BitVec 64) {n : Nat} (h48 : 48 ≤ n) :
    BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551568)
      (BinOp.apply .add .W64 x (BitVec.ofNat 64 n)) = x + BitVec.ofNat 64 (n - 48) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [show BitVec.ofNat 64 n = BitVec.ofNat 64 (n - 48) + BitVec.ofNat 64 48 by
      rw [← BitVec.ofNat_add, Nat.sub_add_cancel h48],
    BitVec.add_comm, BitVec.add_assoc, BitVec.add_assoc,
    show BitVec.ofNat 64 48 + BitVec.ofNat 64 18446744073709551568 = 0#64 from by decide,
    BitVec.add_zero]

/-- `lastS`'s value. -/
theorem lastS_eval (he : Entry c) {env : Env}
    (h31 : env.vars 31 = BitVec.ofNat 64 c.w.shape.nLog) :
    lastS.eval env = env.vars 82 + BitVec.ofNat 64 (48 * nM c - 48) := by
  show BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551568)
    (BinOp.apply .add .W64 (env.vars 82) (n48S.eval env)) = _
  rw [n48S_eval he h31, lastS_val _ (by have := nM_ge he; omega)]

/-- **The registers back** (`c919` to `c970`): the last entry a region (ghost `126`). -/
theorem c919_step (hp : Placed WitnessProve.code k) (he : Entry c) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k c.m0 2008 (Out c) NoH c919 (PZ k919 c) g st (rtRel (RelC c))) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ g', At2 k c.m0 2008 (Out c) NoH c970 (P970 c) g' st' (rtRel (RelC c)))
      st := by
  obtain ⟨wl, wm⟩ := w919_ok
  refine At2.walk hp hA w919 ⟨trivial, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ ↦ .done _ ⟨gOf σ970 (c919.envAt k g st.data), ?_⟩, trivial⟩
  let env := c919.envAt k g st.data
  have hb0 := region0 hA (A := c919) rfl
  set g' := gOf σ970 env
  have hlow : ∀ i < 126, g' i = g i := fun i hi ↦ gOf_keep fun q hq ↦ by
    simp only [σ970, List.mem_singleton] at hq; subst hq; dsimp; omega
  have h126 : g' 126 = g 82 + BitVec.ofNat 64 (48 * nM c - 48) := lastS_eval he hA.p.1.p.k.g31
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hs1 := hm.sameOutside_within hA.wf wl
  have hP1 : PZ k919 c g st1.data :=
    hA.p.write he (Nat.sub_le _ _) hk1 hs1 (fun p hp ↦ lim0_stack he hb0 hp)
      (agree_muWalk he hb0 (hm.sameOutside_within hA.wf wm)) (hm.df.trans hA.p.1.p.k.df)
  obtain ⟨-, -, -, -, tns, -, ⟨lines, σc, hr⟩, -, -⟩ := hP1.1
  refine At2.nextF (B := c970) (H' := NoH) hA hm hpc e970 (fresh_last he hA hlow h126 hr
      List.mem_cons_self) (fun q hq ↦ ?_) (fun q hq ↦ ?_)
    (covered_cov (fun _ _ ↦ rfl) e970_cov fun a h ↦ h)
    ⟨hP1.congr fun i hi ↦ hlow i (by omega), h126⟩
  · simp only [c970, List.mem_singleton] at hq
    subst hq
    show lastS.eval (c970.envAt k g' st1.data) = (c970.envAt k g' st1.data).base 8 + BitVec.ofInt 64 0
    rw [lastS_eval (env := c970.envAt k g' st1.data) he
      ((hlow 31 (by decide)).trans hA.p.1.p.k.g31),
      Env.base_eq (b := g' 126) (n := 48) (by
        show (c970.regions g')[8]? = _
        rw [c970_regions]; rfl), BitVec.ofInt_ofNat, BitVec.add_zero, h126]
    exact congrArg (· + BitVec.ofNat 64 (48 * nM c - 48)) (hlow 82 (by decide))
  · simp only [c970, base, List.mem_singleton] at hq
    subst hq
    refine align0 he ?_
    show (c970.regions g')[0]? = _
    rw [Cut.regions_get]
    show some (g' 17, 2016) = _
    rw [hlow 17 (by decide), hA.fixed.base_eq]

end

#guard_axioms ProverX64V3Clmul.KeccakGkr.Prove.c919_step

end ProverX64V3Clmul.KeccakGkr.Prove
