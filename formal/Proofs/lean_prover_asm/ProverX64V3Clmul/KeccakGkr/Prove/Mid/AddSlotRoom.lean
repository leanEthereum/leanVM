module

public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.AddSlotState

/-!
# `add_scalar`'s slot with room for the scalar's bytes (x86-64)

From `.LBB220_291` at the count `n` (`c1610k n`), the walk's leaf with at least `24` bytes free in
the proof's block goes straight to `.LBB220_294` (`c1651`): `room_leaf`. Region `8` of `c1651`
is the `24` bytes after the proof's, in its block, which is the entry's (`ProofB`, outer memory
for `OutT`).

- `proofVec_loads`: the proof's capacity, pointer and length as the walks load them;
- `room_of`: the walk's test `cap - len > 23` is `len + 24 ≤ cap`;
- `proofB_apart`: bytes of the proof's old block are apart from every entry region.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier LeanVM.Protocol.Compile
open ProverAsm.Statement.Transcript (observed)

/-! ## The proof's `Vec` -/

public section

variable [Kraken.Labels] {c : Call}

/-- **The proof's `Vec`** as the walks load it from the transcript (region `3`). -/
theorem proofVec_loads {env : Env} {a : BitVec 64} (h3 : env.regions[3]? = some (a, 288))
    {σ : RtState} {sp : Sponge} {pf : List UInt8} {os : List (List UInt8)} {hh : PsHeap}
    (hps : ProverStateAt σ env.mem0 a sp pf os hh) :
    (Sym.load 3 240 8).eval env = hh.proof.cap ∧ (Sym.load 3 248 8).eval env = hh.proof.ptr ∧
      (Sym.load 3 256 8).eval env = BitVec.ofNat 64 pf.length := by
  have hb : env.base 3 = a := Env.base_eq h3
  obtain ⟨⟨hcap, hptr, hlen, -⟩, -, -⟩ := hps.2.1
  refine ⟨?_, ?_, load_of_wordAt (by rw [hb, BitVec.add_assoc]; rfl) hlen⟩
  · rw [load_of_wordAt (by rw [hb]) hcap, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · rw [load_of_wordAt (by rw [hb, BitVec.add_assoc]; rfl) hptr, BitVec.ofNat_toNat,
      BitVec.setWidth_eq]

/-- **The walk's room test**: `cap - len ≤ 23` false, with `len ≤ cap`, is `len + 24 ≤ cap`. -/
theorem room_of {env : Env} {cap : BitVec 64} {len : Nat}
    (hcap : (Sym.load 3 240 8).eval env = cap)
    (hlen : (Sym.load 3 256 8).eval env = BitVec.ofNat 64 len) (hle : len ≤ cap.toNat)
    (hc : roomC.eval env = false) : len + 24 ≤ cap.toNat := by
  have hlt : len < 2 ^ 64 := Nat.lt_of_le_of_lt hle cap.isLt
  have hlenN : (BitVec.ofNat 64 len).toNat = len := toNat_ofNat_lt hlt
  have hsub : (cap - BitVec.ofNat 64 len).toNat = cap.toNat - len := by
    rw [NativeRustcX64.Sym.toNat_sub_of_le _ _ (by rw [hlenN]; exact hle), hlenN]
  simp only [roomC, SBool.eval, CmpOp.apply, Sym.eval, BinOp.apply, low_W64, ext_W64,
    Bool.or_eq_false_iff] at hc
  rw [show (Sym.load 3 240 8).eval env = env.load 3 240 8 from rfl] at hcap
  rw [show (Sym.load 3 256 8).eval env = env.load 3 256 8 from rfl] at hlen
  rw [hcap, hlen] at hc
  obtain ⟨h1, h2⟩ := hc
  simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt, hsub, BitVec.toNat_ofNat,
    beq_eq_false_iff_ne, ne_eq] at h1 h2
  have h2' : cap.toNat - len ≠ 23 := fun h ↦ h2 (BitVec.eq_of_toNat_eq (by rw [hsub, h]; rfl))
  have h64 : (2 : Nat) ^ Width.W64.bits = 2 ^ 64 := rfl
  simp only [h64] at h1
  omega

/-- **Bytes of the proof's old block are apart from every entry region.** -/
theorem proofB_apart (he : Entry c) {r : Nat} {b2 : BitVec 64} {n2 : Nat}
    (hr : (entryC.regions (gE c))[r]? = some (b2, n2)) {b : BitVec 64} {n : Nat} (hn : 0 < n)
    (hin : ∀ i < n, ProofB c (b + BitVec.ofNat 64 i)) : Apart b n b2 n2 := by
  have hn2 : 0 < n2 := by
    have h := hr
    rw [entry_regions] at h
    match r, h with
    | 0, h | 1, h | 2, h | 3, h | 4, h | 5, h | 6, h | 7, h => cases h; decide
  refine Apart.symm' (apart_of_bytes hn2 hn fun i hi hb ↦ ?_)
  obtain ⟨j, hj, he'⟩ := eq_add_of_inRange hb
  exact entry_notProofB he hr hj (by rw [← he']; exact hin i hi)

end

/-! ## The leaf -/

public section

variable [Host] {k : Nat} {c : Call}

/-- The ghosts at `c1651` from `.LBB220_291`'s leaf: the scalar's limbs, the proof's slot and length,
the others kept. -/
theorem gSlot_keep {S : SState} {env : Env} {j : Nat} (h64 : j ≠ 64) (h65 : j ≠ 65) (h66 : j ≠ 66)
    (h122 : j ≠ 122) (h123 : j ≠ 123) : gOf (σCv S ++ σSlot) env j = env.vars j :=
  gOf_keep fun q hq ↦ by
    simp only [σCv, σSlot, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
      or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> simp only <;> omega

/-- **With room**: the leaf of `.LBB220_291` at the count `n` that skips the growth, at
`.LBB220_294` (`c1651`), the scalar observed, its slot after the proof's bytes in their block. -/
theorem room_leaf (he : Entry c) {n : Nat} (hn4 : n < 4) {g : Nat → BitVec 64}
    {st st1 : MachineState} (hA : At2 k c.m0 2008 (OutT c) NoH (c1610k n) (P1610 c) g st (rtRel (RelC c)))
    (hn : (preAbs (sp1 c)).pending.length = n)
    (hm : Match ((c1610k n).envAt k g st.data) (w1610S n 1) st1.data)
    (hc : roomC.eval ((c1610k n).envAt k g st.data) = false)
    (hpc : st1.pc = Host.addrOf (k + c1651.i)) :
    At2 k c.m0 2008 (OutT c) NoH c1651 (P1651 c)
      (gOf (σCv (w1610S n 1) ++ σSlot) ((c1610k n).envAt k g st.data)) st1 (rtRel (RelC c)) := by
  obtain ⟨hfw, h432, h440, hrbx, hW⟩ := w1610_store n hn4 1 (by decide)
  have hpa := slot_state he hA hn hm hfw hW
  have hA' := at2_ofT hA rfl
  have hP := hA.p
  set env := (c1610k n).envAt k g st.data with henv
  set g' := gOf (σCv (w1610S n 1) ++ σSlot) env with hg'
  have h3 := base3 hA' tabRs_pre rfl
  obtain ⟨⟨lines0, σ0, hr0⟩, -, -⟩ := hP.pa.run
  obtain ⟨hcap, hptr, hlen⟩ := proofVec_loads h3 hr0.ps
  have hle : c.pf.length ≤ c.h.proof.cap.toNat := hr0.ps.2.1.1.2.2.2
  have hroom := room_of hcap hlen hle hc
  have hlt : c.pf.length < 2 ^ 64 := Nat.lt_of_le_of_lt hle c.h.proof.cap.isLt
  -- the ghosts
  have hk : ∀ j, j ≤ 20 → g' j = g j := fun j hj ↦
    gSlot_keep (by omega) (by omega) (by omega) (by omega) (by omega)
  have g122 : g' 122 = c.h.proof.ptr + BitVec.ofNat 64 c.pf.length := by
    show (Sym.load 3 248 8).eval env + (Sym.load 3 256 8).eval env = _
    rw [hptr, hlen]
  have g123 : g' 123 = BitVec.ofNat 64 c.pf.length := hlen
  have hcv := cvM_eq (env := env) hP.pa.acc hP.pa.ai.sumsLen.1
  -- the proof's block at `st1`
  have hpa' : PAcc c (observed (sp1 c) (cvM c)) g' st1.data := hpa.congrL fun i hi ↦
    gSlot_keep (by omega) (by omega) (by omega) (by omega) (by omega)
  obtain ⟨⟨lines1, σ1, hr1⟩, hpos1, hpw1⟩ := hpa'.run
  have hcap0 : c.h.proof.cap ≠ 0 := fun h0 ↦ by
    have h00 : (0 : BitVec 64).toNat = 0 := rfl
    rw [h0, h00] at hroom
    omega
  have hblk : c.h.proof.block 1 = [(c.h.proof.ptr, 1 * c.h.proof.cap.toNat)] := by
    unfold VecHdr.block; simp only [hcap0, ↓reduceIte]
  obtain ⟨-, hmapB, hnwB⟩ := hr1.ps.2.1.2.1 _ (by rw [hblk]; exact List.mem_singleton_self _)
  simp only [Nat.one_mul] at hmapB hnwB
  unfold NoWrap at hnwB
  have hslot : ∀ i, g' 122 + BitVec.ofNat 64 i = c.h.proof.ptr + BitVec.ofNat 64 (c.pf.length + i) :=
    fun i ↦ by rw [g122, BitVec.add_assoc, BitVec.ofNat_add]
  have hpb : ∀ i < 24, ProofB c (g' 122 + BitVec.ofNat 64 i) := fun i hi ↦
    ⟨_, by rw [hblk]; exact List.mem_singleton_self _, by
      rw [hslot]; exact inRange_of_lt _ (by simp only [Nat.one_mul]; omega)⟩
  have hnw : NoWrap (g' 122) 24 := by
    unfold NoWrap
    rw [g122, toNat_add_ofNat _ _ (by omega)]
    omega
  have hpre : ∀ r < 8, (c1651.regions g')[r]? = (entryC.regions (gE c))[r]? := fun r hr ↦ by
    rw [← regions_preTab hA' tabRs_pre rfl hr, Cut.regions_get, Cut.regions_get,
      show c1651.rs = rs0 ++ [(122, 24)] from rfl, show (c1610k n).rs = rs0 ++ [(93, 16)] from rfl,
      List.getElem?_append_left (by rw [rs0_eq]; simp; omega),
      List.getElem?_append_left (by rw [rs0_eq]; simp; omega)]
    have hsmall : ∀ p ∈ rs0, p.1 ≤ 20 := by rw [rs0_eq]; decide
    cases h : rs0[r]? with
    | none => rfl
    | some p => simp only [Option.map_some, hk p.1 (hsmall p (List.mem_of_getElem? h))]
  have hfr : Fresh2 c.m0 st1.data (OutT c) c1651 g' 8 := by
    refine fresh2_new (p := 8) rfl List.mem_cons_self rfl (fun i hi ↦ ?_) hnw
      (fun r2 b2 n2 hne hr2 _ ↦ ?_) fun i hi ↦ .inl (.inr (hpb i hi))
    · rw [hslot]; exact hmapB _ (by omega)
    · rcases Nat.lt_or_ge r2 8 with hlt8 | hge
      · rw [hpre r2 hlt8] at hr2
        exact proofB_apart he hr2 (by decide) hpb
      · rw [Cut.regions_get, List.getElem?_eq_none (by
          show (rs0 ++ [(122, 24)]).length ≤ r2; rw [rs0_eq]; simp; omega)] at hr2
        cases hr2
  have hb0' : (c1651.envAt k g' st1.data).regions[0]? = some (c.base, 2016) := by
    show (c1651.regions g')[0]? = _
    rw [hpre 0 (by decide), entry_regions]
    rfl
  refine At2.nextFO (H' := NoH) hA hm hpc (e1651a n hn4) hfr (fun q hq ↦ ?_) (fun q hq ↦ ?_)
    (fun a h ↦ (covered_cov (fun _ _ ↦ rfl) (e1651a_cov n hn4) (H := NoH g) (H' := NoH g')
      (fun _ h ↦ h) a h).elim .inl fun h ↦ .inr (.inl h)) ⟨hpa'.k, hpa'.ai, ?_, ?_, ?_⟩
  · -- the slot's alias: the proof's buffer plus its length
    rw [show c1651.aliases = [(.bin .add .W64 (.load 3 248 8) (.var 123), 8, 0)] from rfl,
      List.mem_singleton] at hq
    subst hq
    have hb3 : (c1651.envAt k g' st1.data).base 3 = reg c.m0 .rdx := by
      rw [Env.base_eq (b := g' 3) (n := 288) rfl, hk 3 (by decide)]
      exact hA.fixed.regs .rdx
    have hb8 : (c1651.envAt k g' st1.data).base 8 = g' 122 := Env.base_eq (n := 24) rfl
    have hld := load_of_wordAt (env := c1651.envAt k g' st1.data) (r := 3) (off := 248)
      (by rw [hb3, BitVec.add_assoc]; rfl) hr1.ps.2.1.1.2.1
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
    rw [show (c1651.envAt k g' st1.data).load 3 248 8 = _ from hld, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, hb8, g122, show (c1651.envAt k g' st1.data).vars 123 = g' 123 from rfl,
      g123]
    simp
  · rw [show c1651.bounds = [alignFact 0 16] from rfl, List.mem_singleton] at hq
    subst hq
    exact align0 he hb0'
  · -- the scalar's limbs
    refine ⟨?_, ?_, ?_⟩
    · show ((wOfA (w1610S n 1) 0 432).eval env).toNat = _
      rw [h432, hcv]; rfl
    · show ((wOfA (w1610S n 1) 0 440).eval env).toNat = _
      rw [h440, hcv]; rfl
    · show ((regOf (w1610S n 1) .rbx).eval env).toNat = _
      rw [hrbx, hcv]; rfl
  · exact (congrArg BitVec.toNat g123).trans (toNat_ofNat_lt hlt)
  · exact ⟨lines1, c.h.proof, σ1, hr1.toRunT, hroom, g122.trans (congrArg _ g123.symm), hpos1,
      hpw1⟩

end

end ProverX64V3Clmul.KeccakGkr.Prove
