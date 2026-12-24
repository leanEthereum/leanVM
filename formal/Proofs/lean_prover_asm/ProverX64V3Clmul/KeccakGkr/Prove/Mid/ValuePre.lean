module

public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.ValuePool
public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.ValueHead
public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.WorkerTls

/-!
# `AtInstance::value`'s dispatch: `drain`'s precondition at its entry (x86-64)

At `drain`'s entry `m` (RSP `8` into the frame's region), memory changed from the head's `d0` only
as the publication changes it (`PubKeep`); the head holds `HeadV` and the run with the buffer
(`d0`'s `RunAt`). `preV_at` proves the kit's precondition `PreV`:

- the job's invariant (`vInv_at`): the job's frame words (`envWords`, head words off the site's
  slots, `frame_same`), `eq`'s and `sums`' entries (bytes of the run's blocks, `block_same`, as
  `F192W`), `WORKER_ID`'s `tls_index` (read bytes, `WorkerTls`), the accumulators (the buffer);
- the runtime, the workers' scratches, the job's bytes and the stack off the runtime's state
  (`vJc_off`), the stack and `WORKER_ID`'s cell apart from the job's bytes, the tags `0`, the
  buffer off the stack, the runtime's memory and the pool's counter.

`WORKER_ID`'s cell lies in no worker's `SCRATCH` cell (`CellOffScratch`): a fact of the threads'
blocks the dispatch's facts leave unstated, a hypothesis of the segment.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region)
open ProverX64V3Clmul.Mle.FillTab (Disp)

@[expose] public section

variable [Kraken.Labels]

/-- **`WORKER_ID`'s cell lies in no worker's `SCRATCH` cell.** -/
def CellOffScratch (X : Disp) : Prop :=
  ∀ i < X.T, ∀ j < 8, ¬ InRange (scratchCell (X.tbs i) X.off) scratchCellBytes
    (X.cell + BitVec.ofNat 64 j)

end

/-! ## Words and entries -/

public section

/-- An `F192`'s layout is its three limbs' words. -/
theorem f192W_of {R : BitVec 64 → Prop} {d : DataMem} {a : BitVec 64} {x : LeanVM.Parameters.E}
    (h : ProverAsm.Statement.F192At R d a x) : F192W d a (ofE x) := fun j hj ↦ by
  obtain ⟨h0, h1, h2⟩ := h
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
  · show WordAt d (a + BitVec.ofNat 64 0) 8 x.c0.lane.toNat
    rw [ProverX64V3Clmul.Trace.add_ofNat_zero]
    exact wordAt_of_natAt h0
  · exact wordAt_of_natAt h1
  · exact wordAt_of_natAt h2

/-- Three limbs' words keep their values where their `24` bytes do. -/
theorem F192W.keep {d d' : DataMem} {a : BitVec 64} {x : ProverAsm.FieldE.F192}
    (h : F192W d a x) (hag : ∀ i < 24, d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) :
    F192W d' a x := fun j hj ↦ (h j hj).of_agree fun i hi ↦ by
  rw [add_add]; exact hag _ (by omega)

end

/-! ## At `drain`'s entry -/

public section

variable [Host] {k : Nat} {c : Call} {g : Nat → BitVec 64} {st : MachineState}
  {lines : Nat → BitVec 64 × Nat} {σc : RtState} {d0 m : MachineData}

/-- A frame word's bytes from region `0`'s `o`, `184 ≤ o`, miss `valueSite`'s slots. -/
theorem offValue (he : Entry c) {o : Nat} (h184 : 184 ≤ o) (ho : o + 8 ≤ 2016) :
    ∀ i < 8, OffSlots valueSite c (o + i) := fun i hi s hs ↦ by
  simp only [valueSite, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact offSlot_of he (by omega) (by decide) (.inr (by dsimp only; omega))
  · exact offSlot_of he (by omega) (by decide) (.inr (by dsimp only; omega))

/-- **A job's frame word at `drain`'s entry**: a head word from `184` keeps its value. -/
theorem env_word (he : Entry c) (hV : HeadV k c g st d0)
    (hr : RunAt c lines ((g 131, 128 * c.X.T) :: blk1239 c g) (sp1 c) σc d0)
    {sl : List (Nat × Nat × DVal)} (hk : PubKeep valueSite c sl d0 m.dmem) {w : Write} (hw : w ∈ envWords)
    (h184 : 184 ≤ w.off) :
    WordAt m.dmem (c.base + BitVec.ofNat 64 w.off) 8 (w.v.eval (c1394.envAt k g st.data)).toNat := by
  have hh := List.all_eq_true.mp envWords_head w hw
  have ho : w.off + 8 ≤ 2016 := by
    simp only [headWord, Bool.and_eq_true, decide_eq_true_eq] at hh
    exact hh.1.1.1.1.2
  refine (hV.words w hh).of_agree fun i hi ↦ ?_
  rw [add_add_ofNat]
  exact frame_same he hr hk (by omega) (by omega) (offValue he h184 ho i hi)

/-- A region-`0` pointer of `c1394`: the frame's base plus the offset. -/
theorem ptr0_eval (hA : At2 k c.m0 2008 (Out c) NoH c1394 (P1394 c) g st) (o : Nat) :
    (Sym.ptr 0 (o : Int)).eval (c1394.envAt k g st.data) = c.base + BitVec.ofNat 64 o := by
  show (c1394.envAt k g st.data).base 0 + BitVec.ofInt 64 o = _
  rw [Env.base_eq (region0 hA rfl), ofInt_lit]

/-- A byte of `n` bytes at region `0`'s `a`, `a + n ≤ 2016`, is on the call's stack. -/
theorem frame_byte (he : Entry c) {a n : Nat} (ha : a + n ≤ 2016) {p : BitVec 64}
    (hp : InRange (c.base + BitVec.ofNat 64 a) n p) : scratchRet c.m0 c.n p := by
  obtain ⟨j, hj, rfl⟩ := off_of_inRange hp
  exact he.frame_stack (by omega)

/-- `n` bytes at region `0`'s `a` do not wrap around. -/
theorem frame_noWrap (he : Entry c) {a n : Nat} (ha : a + n ≤ 2016) (hn : 0 < n) :
    NoWrap (c.base + BitVec.ofNat 64 a) n := by
  obtain ⟨h1, h2, h3, h4, hn, hS⟩ := he.rsp_toNat
  unfold NoWrap
  rw [toNat_add_ofNat _ _ (by omega)]
  omega

/-- `n` bytes at region `0`'s `a` are data memory where the entry's are kept. -/
theorem frame_mapped (he : Entry c) {d : DataMem} (hk : Kept c.m0.dmem d) {a n : Nat}
    (ha : a + n ≤ 2016) : Mapped d (c.base + BitVec.ofNat 64 a) n := fun i hi ↦ by
  rw [add_add_ofNat]
  exact hk _ (he.stack_mapped (he.frame_stack (by omega)))

/-- **The job's invariant at `drain`'s entry.** -/
theorem vInv_at (he : Entry c) (hA : At2 k c.m0 2008 (Out c) NoH c1394 (P1394 c) g st)
    (hV : HeadV k c g st d0)
    (hr : RunAt c lines ((g 131, 128 * c.X.T) :: blk1239 c g) (sp1 c) σc d0)
    {sl : List (Nat × Nat × DVal)} (hk : PubKeep valueSite c sl d0 m.dmem) (hk0 : Kept c.m0.dmem d0.dmem)
    (hwt : WorkerTls c.Rd c.m0.dmem c.X) : VInv c.X.dtp (vE c g) (vM c) m.dmem := by
  have hB := hV.p.1
  have hkm : Kept c.m0.dmem m.dmem := fun q hq ↦ hk.kept q (hk0 q hq)
  have W := fun {w : Write} (hw : w ∈ envWords) (h : 184 ≤ w.off) ↦ env_word he hV hr hk hw h
  have P := ptr0_eval hA
  have hbl : ∀ {b : Region}, b ∈ blk1239 c g → b ∈ (g 131, 128 * c.X.T) :: blk1239 c g :=
    fun hb ↦ List.mem_cons_of_mem _ hb
  have hnM := nM_lt he
  -- `eq`'s entries and `sums`' pairs, at the head and then at the entry
  have heq := hB.k.eq
  have hsums := hB.ai.sums
  refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_, ⟨?_, frame_mapped he hkm (a := 256) (by decide)⟩, ?_,
    fun j hj ↦ ?_, ?_, ⟨?_, ?_, frame_mapped he hkm (a := 360) (by decide)⟩, ?_,
    fun t ht ↦ ?_, fun t ht ↦ ?_, ?_, ?_, ?_, ?_⟩
  · -- the environment
    show WordAt m.dmem (c.base + BitVec.ofNat 64 208 + BitVec.ofNat 64 (8 * j)) 8 _
    rw [add_add_ofNat]
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
    · have := W (w := ⟨0, 208, 8, .ptr 0 1048⟩) (by decide) (by decide)
      change WordAt _ _ 8 ((Sym.ptr 0 ((1048 : Nat) : Int)).eval _).toNat at this
      rwa [P 1048] at this
    · have := W (w := ⟨0, 216, 8, .ptr 0 256⟩) (by decide) (by decide)
      change WordAt _ _ 8 ((Sym.ptr 0 ((256 : Nat) : Int)).eval _).toNat at this
      rwa [P 256] at this
  · -- `view`
    show WordAt m.dmem (c.base + BitVec.ofNat 64 1048 + BitVec.ofNat 64 (8 * j)) 8 _
    rw [add_add_ofNat]
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
    · exact W (w := ⟨0, 1048, 8, .var 131⟩) (by decide) (by decide)
    · exact W (w := ⟨0, 1056, 8, .lit 1⟩) (by decide) (by decide)
    · have := W (w := ⟨0, 1064, 8, .var 127⟩) (by decide) (by decide)
      rwa [show (Sym.var 127).eval (c1394.envAt k g st.data) = g 127 from rfl, hB.T] at this
  · -- `run`'s third word
    show WordAt m.dmem (c.base + BitVec.ofNat 64 256 + BitVec.ofNat 64 16) 8 _
    rw [add_add_ofNat]
    have := W (w := ⟨0, 272, 8, .ptr 0 192⟩) (by decide) (by decide)
    change WordAt _ _ 8 ((Sym.ptr 0 ((192 : Nat) : Int)).eval _).toNat at this
    rwa [P 192] at this
  · -- `&fold`
    have := W (w := ⟨0, 192, 8, .ptr 0 592⟩) (by decide) (by decide)
    change WordAt _ _ 8 ((Sym.ptr 0 ((592 : Nat) : Int)).eval _).toNat at this
    rwa [P 592] at this
  · -- `fold`
    show WordAt m.dmem (c.base + BitVec.ofNat 64 592 + BitVec.ofNat 64 (8 * j)) 8 _
    rw [add_add_ofNat]
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl
    · have := W (w := ⟨0, 592, 8, .ptr 0 184⟩) (by decide) (by decide)
      change WordAt _ _ 8 ((Sym.ptr 0 ((184 : Nat) : Int)).eval _).toNat at this
      rwa [P 184] at this
    · exact W (w := ⟨0, 600, 8, .var 52⟩) (by decide) (by decide)
    · have := W (w := ⟨0, 608, 8, .var 53⟩) (by decide) (by decide)
      rwa [show (Sym.var 53).eval (c1394.envAt k g st.data) = g 53 from rfl, hB.k.eqLen.1] at this
    · have := W (w := ⟨0, 616, 8, .ptr 0 360⟩) (by decide) (by decide)
      change WordAt _ _ 8 ((Sym.ptr 0 ((360 : Nat) : Int)).eval _).toNat at this
      rwa [P 360] at this
  · -- the chunk
    have := W (w := ⟨0, 184, 8, .var 122⟩) (by decide) (by decide)
    rw [show (Sym.var 122).eval (c1394.envAt k g st.data) = g 122 from rfl, hB.chunk] at this
    rw [show (vM c).chunk = 512 from chunkM_eq he]
    exact this
  · -- `sums`' buffer
    show WordAt m.dmem (c.base + BitVec.ofNat 64 360 + BitVec.ofNat 64 8) 8 _
    rw [add_add_ofNat]
    exact W (w := ⟨0, 368, 8, .var 82⟩) (by decide) (by decide)
  · -- `sums`' length
    show WordAt m.dmem (c.base + BitVec.ofNat 64 360 + BitVec.ofNat 64 16) 8 (nM c)
    rw [add_add_ofNat]
    have := W (w := ⟨0, 376, 8, .var 83⟩) (by decide) (by decide)
    rwa [show (Sym.var 83).eval (c1394.envAt k g st.data) = g 83 from rfl, hB.ai.sumsLen.2.1,
      toNat_ofNat_lt (by omega)] at this
  · -- `WORKER_ID`'s `tls_index`
    obtain ⟨hm, -, hw, hR⟩ := hwt
    refine ⟨fun i hi ↦ hkm _ (hm i hi), hw.of_agree fun i hi ↦ ?_⟩
    rw [add_add_ofNat]
    have hm' := hm (8 + i) (by omega)
    exact (rd_same he hr hk (hR _ (by omega)) hm').trans (hr.rd_get he (hR _ (by omega)) hm')
  · -- `eq`'s entries
    have hts : t < (eqM c).toList.length := by
      have ht' : t < (eqM c).size := ht
      simpa using ht'
    have he0 := f192W_of (heq.2.2.2 t hts)
    rw [BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq] at he0
    have hx : (eqM c).toList[t] = (eqM c).getD t 0 := by
      have ht' : t < (eqM c).size := ht
      simp [Array.getD, ht']
    rw [hx] at he0
    refine he0.keep fun i hi ↦ block_same he hr hk (b := (g 52, 24 * (g 51).toNat))
      (hbl (by simp [blk1239, keptBl])) ?_
    rw [add_add]
    have := hB.k.eqLen.2.1
    have ht' : t < (eqM c).size := ht
    exact inRange_of_lt _ (by omega)
  · -- `sums`' pairs
    have ht2 : 2 * t < (atM c).sums.size := by rw [hB.ai.sumsLen.1]; change t < nM c at ht; omega
    have hs0 := f192W_of (hsums.2 (2 * t) ht2)
    rw [BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq,
      show 24 * (2 * t) = 48 * t by omega] at hs0
    refine hs0.keep fun i hi ↦ ?_
    have hin : InRange (g 82) (48 * nM c) (g 82 + BitVec.ofNat 64 (48 * t) + BitVec.ofNat 64 i) := by
      rw [add_add]; exact inRange_of_lt _ (by change t < nM c at ht; omega)
    obtain ⟨b, hb, hin'⟩ := capBl_byte (size := 48) hB.ai.sumsLen.2.2 (le_refl _) hin
    exact block_same he hr hk (hbl (by simp [blk1239, hb])) hin'
  · -- no wrap-around
    have hpn := hsums.1
    rw [hB.ai.sumsLen.1] at hpn
    have hen := heq.2.2.1
    simp only [Array.length_toList] at hen
    exact ⟨frame_noWrap he (by decide) (by decide), frame_noWrap he (by decide) (by decide), frame_noWrap he (by decide) (by decide),
      frame_noWrap he (by decide) (by decide), frame_noWrap he (by decide) (by decide), frame_noWrap he (by decide) (by decide),
      frame_noWrap he (by decide) (by decide), hwt.2.1, by unfold NoWrap; exact hen,
      by unfold NoWrap; show (g 82).toNat + 48 * nM c ≤ _; omega,
      by unfold NoWrap; exact hB.nw⟩
  · -- the accumulators, data memory
    intro i hi
    have hin : InRange (g 131) (128 * c.X.T) (g 131 + BitVec.ofNat 64 i) := inRange_of_lt _ hi
    show (m.dmem.get? (g 131 + BitVec.ofNat 64 i)).isSome
    rw [block_same he hr hk List.mem_cons_self hin]
    exact (hr.block_off List.mem_cons_self hin).2
  · -- the accumulators, apart from what the job reads
    intro p hp hR
    change InRange (g 131) (128 * c.X.T) p at hp
    have hns : ¬ scratchRet c.m0 c.n p := he.block_not_stack hr List.mem_cons_self hp
    have hdj := (List.pairwise_cons.mp hB.run.2.2).1
    have hnw0 := hr.blockNw (List.mem_cons_self (a := (g 131, 128 * c.X.T)) (l := blk1239 c g))
    rcases hR with h | h | h | h | h | h | h | h | h | h
    · exact hns (frame_byte he (a := 208) (by decide) h)
    · exact hns (frame_byte he (a := 1048) (by decide) h)
    · exact hns (frame_byte he (a := 256) (by decide) h)
    · exact hns (frame_byte he (a := 192) (by decide) h)
    · exact hns (frame_byte he (a := 592) (by decide) h)
    · exact hns (frame_byte he (a := 184) (by decide) h)
    · exact hns (frame_byte he (a := 360) (by decide) h)
    · -- `WORKER_ID`'s `tls_index`, read bytes of the entry
      obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange h
      have hRd := hwt.2.2.2 j hj
      have hm := hwt.1 j hj
      rcases (hr.blocks _ List.mem_cons_self).2 _ hp with h' | h' | h'
      · exact (he.rd _ hRd).1 h'
      · exact not_unm_of_isSome hm h'
      · exact (he.oldLine_off h').2.2.1 hRd
    · -- `eq`'s entries
      have hb : (g 52, 24 * (g 51).toNat) ∈ blk1239 c g := by simp [blk1239, keptBl]
      have := hB.k.eqLen.2.1
      refine ProverX64V3Clmul.Runtime.not_inRange_of_apart (hdj _ hb) hnw0 (hr.blockNw (hbl hb)) ?_ hp
      change InRange (g 52) (24 * (eqM c).size) p at h
      show InRange (g 52) (24 * (g 51).toNat) p
      unfold InRange at h ⊢
      omega
    · -- `sums`' entries
      change InRange (g 82) (48 * nM c) p at h
      obtain ⟨b, hb, hin⟩ := capBl_byte (size := 48) hB.ai.sumsLen.2.2 (le_refl _) h
      have hb' : b ∈ blk1239 c g := by simp [blk1239, hb]
      exact ProverX64V3Clmul.Runtime.not_inRange_of_apart (hdj _ hb') hnw0 (hr.blockNw (hbl hb')) hin
        hp
  · -- the steps
    show tasksM c * chunkM c < 2 ^ 64
    rw [tasksM_eq he, chunkM_eq he]
    have := Nat.div_mul_le_self (nM c) 512
    omega

/-- **A byte of the job's** (but `WORKER_ID`'s cell): a frame byte from region `0`'s `184`, a byte
of a block of the run, or a read byte of the entry (`WORKER_ID`'s `tls_index`). -/
theorem vJ_cases (hV : HeadV k c g st d0) (hwt : WorkerTls c.Rd c.m0.dmem c.X) {p : BitVec 64}
    (h : VJ (vE c g) (vM c) p) :
    (∃ o, 184 ≤ o ∧ o < 2016 ∧ p = c.base + BitVec.ofNat 64 o) ∨
      (∃ b ∈ (g 131, 128 * c.X.T) :: blk1239 c g, InRange b.1 b.2 p) ∨
      (c.Rd p ∧ (c.m0.dmem.get? p).isSome) := by
  have hB := hV.p.1
  have fr : ∀ {a n : Nat}, 184 ≤ a → a + n ≤ 2016 → InRange (c.base + BitVec.ofNat 64 a) n p →
      ∃ o, 184 ≤ o ∧ o < 2016 ∧ p = c.base + BitVec.ofNat 64 o := fun h1 h2 hp ↦ by
    obtain ⟨j, hj, rfl⟩ := off_of_inRange hp
    exact ⟨_, by omega, by omega, rfl⟩
  rcases h with (h | h | h | h | h | h | h | h | h | h) | h
  · exact .inl (fr (a := 208) (by decide) (by decide) h)
  · exact .inl (fr (a := 1048) (by decide) (by decide) h)
  · exact .inl (fr (a := 256) (by decide) (by decide) h)
  · exact .inl (fr (a := 192) (by decide) (by decide) h)
  · exact .inl (fr (a := 592) (by decide) (by decide) h)
  · exact .inl (fr (a := 184) (by decide) (by decide) h)
  · exact .inl (fr (a := 360) (by decide) (by decide) h)
  · obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange h
    exact .inr (.inr ⟨hwt.2.2.2 j hj, hwt.1 j hj⟩)
  · change InRange (g 52) (24 * (eqM c).size) p at h
    have := hB.k.eqLen.2.1
    refine .inr (.inl ⟨(g 52, 24 * (g 51).toNat), List.mem_cons_of_mem _ (by simp [blk1239, keptBl]),
      ?_⟩)
    show InRange (g 52) (24 * (g 51).toNat) p
    unfold InRange at h ⊢
    omega
  · change InRange (g 82) (48 * nM c) p at h
    obtain ⟨b, hb, hin⟩ := capBl_byte (size := 48) hB.ai.sumsLen.2.2 (le_refl _) h
    exact .inr (.inl ⟨b, List.mem_cons_of_mem _ (by simp [blk1239, hb]), hin⟩)
  · exact .inr (.inl ⟨_, List.mem_cons_self, h⟩)

/-- **`drain`'s precondition for the kit at its entry** `m`, from the head's `d0`: `PreV`. -/
theorem preV_at (he : Entry c) (hA : At2 k c.m0 2008 (Out c) NoH c1394 (P1394 c) g st)
    (hV : HeadV k c g st d0)
    (hr : RunAt c lines ((g 131, 128 * c.X.T) :: blk1239 c g) (sp1 c) σc d0)
    (hk : PubKeep valueSite c valueSite.slots d0 m.dmem) (hk0 : Kept c.m0.dmem d0.dmem)
    (hwt : WorkerTls c.Rd c.m0.dmem c.X) (hcs : CellOffScratch c.X)
    (hrsp : rspOf m = c.base + 8#64) {S : Nat} (hS : S + 8 ≤ c.S) (hrdi : reg m .rdi = c.X.p)
    (hT2 : 2 ≤ c.X.T) : PreV S c g σc lines m := by
  obtain ⟨h1, h2, h3, h4, hn, hS0⟩ := he.rsp_toNat
  have hdisp := hr.disp
  have hcellSh : ∀ {q : BitVec 64}, InRange c.X.cell 8 q → c.X.Shared lines d0.dmem q :=
    fun hq ↦ .inr (.inl (.inr (.inr hq)))
  -- a byte of a block of the run is off the dispatch's shared bytes
  have hbSh : ∀ {b : Region}, b ∈ (g 131, 128 * c.X.T) :: blk1239 c g → ∀ {q : BitVec 64},
      InRange b.1 b.2 q → ¬ c.X.Shared lines d0.dmem q := fun {b} hb {q} hq ↦ (hr.blOff b hb q hq).1
  refine ⟨vInv_at he hA hV hr hk hk0 hwt, hk.rtAt he hr, hk.tls he hr, fun p hp ↦ ?_,
    fun p hp hj ↦ ?_, fun i hi hj ↦ ?_, fun w hw ↦ ?_, fun p hp ↦ ⟨fun hs ↦ ?_, fun hx ↦ ?_, fun hx ↦ ?_⟩⟩
  · -- the job's bytes and the stack, off the runtime's state
    rcases hp with (hj | hcell) | hs
    · rcases vJ_cases hV hwt hj with ⟨o, -, ho, rfl⟩ | ⟨b, hb, hin⟩ | ⟨hRd, hm⟩
      · exact frame_off he hr (he.frame_stack ho)
      · exact block_off' hr hb hin
      · exact rd_off he hr hRd hm
    · obtain ⟨hown, hgot⟩ := hdisp.own p (hcellSh hcell)
      refine ⟨hown, hgot fun i hi hin ↦ ?_, fun i hi hin ↦ ?_⟩
      · obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hcell
        exact hcs i hi j hj hin
      rcases hin with hin | hin
      · obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hcell
        exact hcs i hi j hj hin
      · exact (hdisp.apart p (.inr (.inr ⟨i, hi, hin⟩))).2.1 hcell
    · exact frame_off he hr (stack_entry he hrsp hS hs).1
  · -- the stack, none of the job's bytes
    obtain ⟨hst, hlt⟩ := stack_entry he hrsp hS hp
    rcases hj with hj | hcell
    · rcases vJ_cases hV hwt hj with ⟨o, ho1, ho, rfl⟩ | ⟨b, hb, hin⟩ | ⟨hRd, -⟩
      · rw [toNat_add_ofNat _ _ (by omega)] at hlt
        omega
      · exact he.block_not_stack hr hb hin hst
      · exact (he.rd _ hRd).2.1 hst
    · exact hr.stackX p (.inl hst) (hcellSh hcell)
  · -- `WORKER_ID`'s cell, none of the job's bytes
    have hsh := hcellSh (inRange_of_lt (n := 8) c.X.cell hi)
    rcases vJ_cases hV hwt hj with ⟨o, -, ho, he'⟩ | ⟨b, hb, hin⟩ | ⟨hRd, hm⟩
    · rw [he'] at hsh
      exact hr.stackX _ (.inl (he.frame_stack ho)) hsh
    · exact hbSh hb hin hsh
    · exact hr.rd_notShared he hRd hm hsh
  · -- the tags `0`
    have ht := hV.p.2 w hw
    have ht' : WordAt m.dmem (g 131 + BitVec.ofNat 64 (128 * w)) 8 0 := ht.of_agree fun i hi ↦ by
      rw [add_add]
      exact block_same he hr hk List.mem_cons_self (inRange_of_lt _ (by omega))
    exact ht'.2
  · -- the accumulators off the stack
    have hs' : scratchRet m S p := by unfold scratch at hs; unfold scratchRet InRange at *; omega
    exact he.block_not_stack hr List.mem_cons_self hp (stack_entry he hrsp hS hs').1
  · -- off the runtime's memory
    rcases hx with hx | hx | ⟨i, hi, hl⟩
    · exact (hr.block_off List.mem_cons_self hp).1 hx
    · have hm : (m.dmem.get? p).isSome := by
        rw [block_same he hr hk List.mem_cons_self hp]
        exact (hr.block_off List.mem_cons_self hp).2
      exact not_isNone_of_isSome hm hx
    · exact hbSh List.mem_cons_self hp (.inl (.inr (.inr ⟨i, hi, hl⟩)))
  · -- off the pool's counter
    rw [hrdi] at hx
    exact hbSh List.mem_cons_self hp (.inl (.inl ⟨hT2, .inl (counter_pool hx)⟩))

end

#guard_axioms ProverX64V3Clmul.KeccakGkr.Prove.preV_at

end ProverX64V3Clmul.KeccakGkr.Prove
