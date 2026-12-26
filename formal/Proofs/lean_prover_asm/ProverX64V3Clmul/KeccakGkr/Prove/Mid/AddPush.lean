module

public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.AddGrow
public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.AddModel
public import ProverX64V3Clmul.KeccakGkr.Prove.TailReloc
public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.Seg1153
public import ProverAsm.Heavy
public import ProverAsm.Model.KeccakGkr.Witness.Footprint

/-!
# `add_scalar`'s push: the scalar's bytes after the proof's (x86-64)

From `.LBB220_294` (`c1651`) the walk stores the scalar's `24` bytes in region `8` (the proof's
slot, in its block `pv`) and the proof's new length at the transcript's `256`, reaching `c1658`:
`add_push` (`AddPushStmt`) builds `P1666` there.

- `RunT.push`: the run across a push of bytes `xs` onto the proof;
- `cvM_toE`: the committed value from its limbs (`CvAt`);
- `At2.wordAt0`: a word of a cut's frame;
- `movedAt_1658`: `open`'s moved arguments, `eq` and the `AtInstance`, at code `496` and `344`;
- `blk1239_perm`: the run's blocks as `open` takes them and the drops free them.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier LeanVM.Protocol.Compile
open ProverAsm.Statement.Transcript (observed stateSize)
open ProverAsm.Statement (SliceAt F192At VecEAt at' NatAt KAt ElemsAt)
open ProverX64V3Clmul.Mle.FillTab (Disp DispAt)
open ProverX64V3Clmul.Runtime (not_inRange_of_apart)

/-! ## The run across a push onto the proof -/

public section

variable [Kraken.Labels] {c : Call} {lines : Nat → BitVec 64 × Nat} {bl : List Region}
  {sp : Sponge} {pf : List UInt8} {pv : VecHdr} {σc : RtState} {d d' : MachineData}

omit [Kraken.Labels] in
/-- A byte of the proof's block below its capacity. -/
theorem pv_in {i : Nat} (hi : i < pv.cap.toNat) :
    InRegions (pv.block 1) (pv.ptr + BitVec.ofNat 64 i) := by
  have hc0 : pv.cap ≠ 0 := fun h0 ↦ by rw [h0] at hi; exact absurd hi (by simp)
  refine ⟨(pv.ptr, 1 * pv.cap.toNat), ?_, inRange_of_lt _ (by simp only [Nat.one_mul]; omega)⟩
  unfold VecHdr.block
  simp only [hc0, ↓reduceIte, List.mem_singleton]

/-- **The run across a push of `xs` onto the proof**: memory changed only on the stack, in the
proof's length word (the transcript's `256`) and in the `xs.length` bytes after the proof's in its
block, which then hold `xs`, the length word the new length. -/
theorem RunT.push (he : Entry c) (h : RunT c lines bl sp pf pv σc d) (hk : Kept d.dmem d'.dmem)
    {W : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem W) {xs : List UInt8}
    (hW : ∀ p, W p → scratchRet c.m0 c.n p ∨
      (∃ i, 256 ≤ i ∧ i < 264 ∧ p = reg c.m0 .rdx + BitVec.ofNat 64 i) ∨
      ∃ j < xs.length, p = pv.ptr + BitVec.ofNat 64 (pf.length + j))
    (hroom : pf.length + xs.length ≤ pv.cap.toNat)
    (hlen : WordAt d'.dmem (reg c.m0 .rdx + BitVec.ofNat 64 256) 8 (pf.length + xs.length))
    (hby : ∀ j (hj : j < xs.length),
      d'.dmem.get? (pv.ptr + BitVec.ofNat 64 (pf.length + j)) = some xs[j]) :
    RunT c lines bl sp (pf ++ xs) pv σc d' := by
  set T := reg c.m0 .rdx with hTe
  obtain ⟨hfs, hpv, hov, hobl, hsl, hslots, hdis⟩ := h.ps
  simp only [hT] at hpv hov hobl hsl hslots
  have hnwT : NoWrap T psSize := he.apart3.2.1
  have hla := h.frame.2.2.1
  have hTN : ∀ i < psSize, (T + BitVec.ofNat 64 i).toNat = T.toNat + i := fun i hi ↦ by
    unfold NoWrap at hnwT; simp only [psSize] at hnwT hi; exact toNat_add_ofNat _ _ (by omega)
  -- the proof's block
  have hpvL : ∀ b ∈ pv.block 1, b ∈ σc.live := fun b hb ↦ (hpv.2.1 b hb).1
  have hpvN : ∀ i < pv.cap.toNat, (pv.ptr + BitVec.ofNat 64 i).toNat = pv.ptr.toNat + i :=
    fun i hi ↦ by
      have hc0 : pv.cap ≠ 0 := fun h0 ↦ by rw [h0] at hi; exact absurd hi (by simp)
      have hnw := (hpv.2.1 (pv.ptr, 1 * pv.cap.toNat) (by
        unfold VecHdr.block; simp only [hc0, ↓reduceIte, List.mem_singleton])).2.2
      have hnw' : pv.ptr.toNat + pv.cap.toNat ≤ 2 ^ 64 := by unfold NoWrap at hnw; simpa using hnw
      exact toNat_add_ofNat _ _ (by omega)
  have hpvT : ∀ b ∈ pv.block 1, b ∈ (hT c pv).blocks := fun b hb ↦ by
    simp only [hT, PsHeap.blocks, List.mem_append]; exact .inl (.inl hb)
  -- the bytes the push writes
  have hWcls : ∀ p, W p → scratchRet c.m0 c.n p ∨ InRange T psSize p ∨
      InRegions (pv.block 1) p := fun p hp ↦ by
    rcases hW p hp with h' | ⟨i, h1, h2, rfl⟩ | ⟨j, hj, rfl⟩
    · exact .inl h'
    · exact .inr (.inl (inRange_of_lt _ (by simp only [psSize]; omega)))
    · exact .inr (.inr (pv_in (by omega)))
  have hnS : ∀ q, c.X.Shared lines d.dmem q → ¬W q := fun q hq hw ↦ by
    rcases hWcls q hw with h' | h' | ⟨b, hb, hin⟩
    · exact h.stackX q (.inl h') hq
    · exact h.stackX q (.inr (.inl h')) hq
    · exact h.stackX q (.inr (.inr ⟨b, hpvT b hb, hin⟩)) hq
  have hsh : ∀ q, c.X.Shared lines d'.dmem q ↔ c.X.Shared lines d.dmem q :=
    Disp.shared_congr fun hT' q hq ↦ hs q (hnS q (Disp.shared_of_array hT' hq))
  -- the frame
  have hrt : RtAt c.rt σc d.dmem := h.frame.rtAt
  have f2 : ProverX64V3Clmul.KeccakGkr.Frame c.rt σc σc W (fun _ ↦ False) d d' :=
    Frame.of_same hrt hk hs (fun p hp ho ↦ by
      rcases hWcls p hp with h' | h' | ⟨b, hb, hin⟩
      · exact he.prov_off (h.born (.inl ho)) h'
      · exact he.ps_not_prov h' (h.born (.inl ho))
      · exact live_not_own hla (hpvL b hb) hin ho)
      fun l hl i hi hw ↦ by
        rcases hWcls _ hw with h' | h' | ⟨b, hb, hin⟩
        · exact he.rt.2.2.2.2.2 l hl i hi h'
        · exact he.gotApart.2 l hl i hi h'
        · exact h.frame.2.2.2.2.2.1.2.1 b (hpvL b hb) l hl i hi hin
  have hframe : ProverX64V3Clmul.KeccakGkr.Frame c.rt c.σ σc
      (fun p ↦ Wr c p ∨ ProofB c p ∨ InRange (reg c.m0 .rdi) 48 p)
      (fun p ↦ oldLine c p ∨ ProofB c p) c.m0 d' := by
    refine ProverX64V3Clmul.KeccakGkr.SlotWeights.Frame.drop_born (W' := InRegions (pv.block 1))
      ((h.frame.trans f2).mono (fun p hp ↦ ?_) fun _ h' ↦ h'.elim id False.elim) fun p hp ↦ ?_
    · rcases hp with hp | hp
      · exact .inl hp
      · rcases hWcls p hp with h' | h' | h'
        · exact .inl (.inl (.inl h'))
        · exact .inl (.inl (.inr (.inl h')))
        · exact .inr h'
    · rcases h.pvFrom p hp with h' | h' | h' | h'
      · exact .inr (.inl h')
      · exact .inr (.inr (.inl h'))
      · exact .inr (.inr (.inr (.inl h')))
      · exact .inl (.inr (.inl h'))
  -- the transcript's bytes but the length word
  have agA : ∀ i < psSize, (i < 256 ∨ 264 ≤ i) →
      d'.dmem.get? (T + BitVec.ofNat 64 i) = d.dmem.get? (T + BitVec.ofNat 64 i) :=
    fun i hi hi' ↦ hs _ fun hw ↦ by
      rcases hW _ hw with h' | ⟨i', h1, h2, he'⟩ | ⟨j, hj, he'⟩
      · exact (he.psBytes_off (.inl (inRange_of_lt _ hi))).1 h'
      · have := congrArg BitVec.toNat he'
        rw [hTN i hi, hTN i' (by simp only [psSize]; omega)] at this
        omega
      · exact he.ps_not_prov (inRange_of_lt _ hi) (by rw [he']; exact h.pvFrom _ (pv_in (by omega)))
  -- the openings' and the slots' blocks
  have hTblocks : (hT c pv).blocks = pv.block 1 ++
      (c.h.openings.block vecSize ++ c.h.slots.flatMap (·.block 1)) := by
    simp only [hT, PsHeap.blocks, List.append_assoc]
  have hdis' := hdis
  rw [hTblocks] at hdis'
  have hrest : ∀ q ∈ c.h.openings.block vecSize ++ c.h.slots.flatMap (·.block 1),
      q ∈ (hT c pv).blocks := fun q hq ↦ by rw [hTblocks]; exact List.mem_append_right _ hq
  have agB : ∀ q ∈ c.h.openings.block vecSize ++ c.h.slots.flatMap (·.block 1), ∀ i < q.2,
      d'.dmem.get? (q.1 + BitVec.ofNat 64 i) = d.dmem.get? (q.1 + BitVec.ofNat 64 i) :=
    fun q hq i hi ↦ hs _ fun hw ↦ by
      have hin := inRange_of_lt q.1 hi
      have hnwq := hdis'.1 q (.tail _ (List.mem_append_right _ hq))
      rcases hWcls _ hw with h' | h' | ⟨b, hb, hin'⟩
      · rcases hT_blocks ⟨q, hrest q hq, hin⟩ with h'' | h''
        · exact he.prov_off (h.pvFrom _ h'') h'
        · exact (he.psBytes_off (.inr h'')).1 h'
      · exact not_inRange_of_apart ((List.pairwise_cons.mp hdis'.2).1 q
          (List.mem_append_right _ hq)) hnwT hnwq hin h'
      · have hpw := (List.pairwise_append.mp (List.pairwise_cons.mp hdis'.2).2).2.2 b hb q hq
        exact not_inRange_of_apart hpw (hdis'.1 b (.tail _ (List.mem_append_left _ hb))) hnwq hin
          hin'
  have hlive : ∀ b ∈ (hT c pv).blocks, b ∈ σc.live := psAt_live h.ps
  -- the transcript with the proof `pf ++ xs`
  have hps' : ProverStateAt σc d'.dmem T sp (pf ++ xs) c.os (hT c pv) := by
    obtain ⟨bytes, hsb, hb⟩ := hfs
    have hlenS := NativeProver.Transcript.length_stateBytes hsb
    obtain ⟨⟨hc, hp, -, -⟩, hbl, hbytes⟩ := hpv
    refine ⟨⟨bytes, hsb, bytesAt_agree hb fun i hi ↦ agA i (by
        rw [hlenS] at hi; simp only [stateSize, psSize] at hi ⊢; omega)
        (.inl (by rw [hlenS] at hi; simp only [stateSize] at hi; omega))⟩,
      ⟨⟨WordAt.of_agree hc fun i hi ↦ ?_, WordAt.of_agree hp fun i hi ↦ ?_, ?_,
        by rw [List.length_append]; exact hroom⟩,
        fun b hb ↦ ⟨hpvL b hb, fun i hi ↦ hk _ ((hbl b hb).2.1 i hi), (hbl b hb).2.2⟩, fun i hi ↦ ?_⟩,
      vecHdrAt_agree hov fun i hi ↦ by
        rw [add_add_ofNat]
        exact agA _ (by simp only [openingsOff, psSize]; omega)
          (.inr (by simp only [openingsOff]; omega)),
      blocksLive_keep hobl (fun b hb ↦ agB b (List.mem_append_left _ hb)) fun b hb ↦
        hlive b (hrest b (List.mem_append_left _ hb)),
      hsl, fun i hi hs' ↦ ?_, hdis⟩
    · rw [add_add_ofNat]
      exact agA _ (by simp only [proofOff, psSize]; omega) (.inl (by simp only [proofOff]; omega))
    · rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, add_add_ofNat, add_add_ofNat]
      exact agA _ (by simp only [proofOff, psSize]; omega) (.inl (by simp only [proofOff]; omega))
    · rw [List.length_append, show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl,
        add_add_ofNat]
      exact hlen
    · simp only [hT]
      rw [List.length_append] at hi
      by_cases hil : i < pf.length
      · rw [List.getElem_append_left hil]
        refine (hs _ fun hw ↦ ?_).trans (hbytes i hil)
        have hpr : Prov c (pv.ptr + BitVec.ofNat 64 i) := h.pvFrom _ (pv_in (by omega))
        rcases hW _ hw with h' | ⟨i', h1, h2, he'⟩ | ⟨j, hj, he'⟩
        · exact he.prov_off hpr h'
        · exact he.ps_not_prov (by rw [he']; exact inRange_of_lt _ (by simp only [psSize]; omega))
            hpr
        · have := congrArg BitVec.toNat he'
          rw [hpvN i (by omega), hpvN _ (by omega)] at this
          omega
      · rw [List.getElem_append_right (by omega)]
        have := hby (i - pf.length) (by omega)
        rwa [show pf.length + (i - pf.length) = i by omega] at this
    · have hle := hov.2.2.2
      have hcap0 : c.h.openings.cap ≠ 0 := fun h0 ↦ by
        rw [h0, show (0 : BitVec 64).toNat = 0 from rfl] at hle; omega
      have hb1 : c.h.openings.block vecSize =
          [(c.h.openings.ptr, vecSize * c.h.openings.cap.toNat)] := by
        unfold VecHdr.block; split
        · exact absurd ‹_› hcap0
        · rfl
      have hob : (c.h.openings.ptr, vecSize * c.h.openings.cap.toNat) ∈
          c.h.openings.block vecSize ++ c.h.slots.flatMap (·.block 1) := by
        simp [hb1]
      have hsb' : ∀ b ∈ c.h.slots[i].block 1,
          b ∈ c.h.openings.block vecSize ++ c.h.slots.flatMap (·.block 1) := fun b hb ↦ by
        simp only [List.mem_append, List.mem_flatMap]
        exact .inr ⟨_, List.getElem_mem hs', hb⟩
      refine bytesVecAt_keep (hslots i hi hs') (fun j hj ↦ ?_) (fun b hb ↦ agB b (hsb' b hb))
        fun b hb ↦ hlive b (hrest b (hsb' b hb))
      rw [add_add_ofNat]
      exact agB _ hob _ (by simp only [vecSize] at *; omega)
  exact ⟨hframe, h.keep, h.blocks, fun b hb p hp ↦ by rw [hsh]; exact h.blOff b hb p hp,
    h.disp.of_kept hk fun q hq ↦ hs q (hnS q hq),
    h.linesFrom, fun q hq ↦ by rw [hsh]; exact h.stackX q hq, hps', h.pvFrom,
    fun hT' ↦ started_trans (h.started hT') (.of_eq fun q hq ↦ hs q (hnS q (Disp.shared_of_array hT' hq)))⟩

end

/-! ## The committed value's bytes -/

public section

variable [Kraken.Labels]

omit [Kraken.Labels] in
/-- A `K` word from its lane's value. -/
theorem kOf_of_toNat {w : BitVec 64} {x : LeanVM.Parameters.K} (h : w.toNat = x.lane.toNat) :
    ProverAsm.FieldE.kOf w = x := by
  cases x with
  | ofLane l =>
    show LeanVM.Parameters.K.ofLane (UInt64.ofBitVec w) = _
    congr 1
    exact UInt64.toNat_inj.mp h

omit [Kraken.Labels] in
/-- **The committed value from its limbs** (`CvAt`). -/
theorem cvM_toE {c : Call} {g : Nat → BitVec 64} (h : CvAt c g) :
    cvM c = (⟨g 64, g 65, g 66⟩ : ProverAsm.FieldE.F192).toE := by
  show _ = LeanVM.Parameters.E.ofLimbs (ProverAsm.FieldE.kOf (g 64)) (ProverAsm.FieldE.kOf (g 65))
    (ProverAsm.FieldE.kOf (g 66))
  rw [kOf_of_toNat h.1, kOf_of_toNat h.2.1, kOf_of_toNat h.2.2]

end

/-! ## Words of a cut -/

public section

variable [Host] {k : Nat} {c : Call}

/-- **A word of a cut's frame** (region `0` at `c.base`). -/
theorem At2.wordAt0 {O : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 2008 O H A P g st (rtRel (RelC c)))
    (hb0 : (A.envAt k g st.data).regions[0]? = some (c.base, 2016)) {o : Nat} {v : Sym}
    (hw : (⟨0, o, 8, v⟩ : Write) ∈ A.words) :
    WordAt st.data.dmem (c.base + BitVec.ofNat 64 o) 8 (v.eval (A.envAt k g st.data)).toNat := by
  refine ProverX64V3Clmul.Trace.wordAt_of_bytesAt fun i hi ↦ ?_
  simp only [List.length_map, List.length_range] at hi
  simp only [List.getElem_map, List.getElem_range]
  rw [add_add_ofNat]
  have := hA.m.known ⟨0, o, 8, v⟩ hw i hi
  rwa [Env.base_eq hb0] at this

end

/-! ## `open`'s moved arguments -/

public section

/-- An element's bytes: its limbs', `y^0` first. -/
theorem toE_toBytes (f : ProverAsm.FieldE.F192) :
    f.toE.toBytes = (List.range 8).map (Sym.byteOf f.c0) ++ (List.range 8).map (Sym.byteOf f.c1) ++
      (List.range 8).map (Sym.byteOf f.c2) := by
  show LeanVM.Parameters.K.toBytes (ProverAsm.FieldE.kOf f.c0) ++
    LeanVM.Parameters.K.toBytes (ProverAsm.FieldE.kOf f.c1) ++
    LeanVM.Parameters.K.toBytes (ProverAsm.FieldE.kOf f.c2) = _
  rw [ProverAsm.Commit.X64.Standard.toBytes_kOf, ProverAsm.Commit.X64.Standard.toBytes_kOf,
    ProverAsm.Commit.X64.Standard.toBytes_kOf]

theorem lt_256_8 {x : BitVec 64} : x.toNat < 256 ^ 8 := by
  rw [show (256 : Nat) ^ 8 = 2 ^ 64 by norm_num]; exact x.isLt

/-- **A `Vec<F192>` from its three words**, its elements a slice. -/
theorem vecEAt_words {d : DataMem} {a cap ptr : BitVec 64} {xs : List LeanVM.Parameters.E}
    (h0 : WordAt d a 8 cap.toNat) (h1 : WordAt d (a + BitVec.ofNat 64 8) 8 ptr.toNat)
    (h2 : WordAt d (a + BitVec.ofNat 64 16) 8 xs.length) (hle : xs.length ≤ cap.toNat)
    (hcap : cap.toNat < 2 ^ 63) (hs : SliceAt 24 8 (F192At fun _ ↦ True) d ptr.toNat xs) :
    VecEAt (fun _ ↦ True) d a xs :=
  ⟨cap.toNat, ptr.toNat, natAt_of_wordAt h0 lt_256_8, natAt_of_wordAt h1 lt_256_8,
    natAt_of_wordAt h2 (Nat.lt_of_le_of_lt hle lt_256_8), hle, hcap, hs⟩

/-- **The sums' `Vec<[F192; 2]>` from its three words**, its buffer nonzero and aligned. -/
theorem pairVecEAt_words {d : DataMem} {a cap ptr : BitVec 64}
    {xs : Array LeanVM.Parameters.E}
    (h0 : WordAt d a 8 cap.toNat) (h1 : WordAt d (a + BitVec.ofNat 64 8) 8 ptr.toNat)
    (h2 : WordAt d (a + BitVec.ofNat 64 16) 8 (xs.size / 2)) (hev : xs.size % 2 = 0)
    (hle : xs.size / 2 ≤ cap.toNat) (hcap : cap.toNat < 2 ^ 63) (hne : ptr ≠ 0)
    (hal : ptr.toNat % 8 = 0) (hs : PairsAt (fun _ ↦ True) d ptr.toNat xs) :
    PairVecEAt (fun _ ↦ True) d a xs.toList := by
  have hg : ∀ i (hi : i < xs.size), xs.getD i 0 = xs.toList[i]'(by simpa using hi) := by
    intro i hi; simp [Array.getD, hi]
  have he : ElemsAt 24 (F192At fun _ ↦ True) d ptr.toNat xs.toList :=
    ⟨by simpa using hs.1, fun i hi ↦ by
      have hi' : i < xs.size := by simpa using hi
      rw [← hg i hi']; exact hs.2 i hi'⟩
  have h2' : WordAt d (a + BitVec.ofNat 64 16) 8 (xs.toList.length / 2) := by
    rw [Array.length_toList]; exact h2
  have hle' : xs.toList.length / 2 ≤ cap.toNat := by rw [Array.length_toList]; exact hle
  have hev' : xs.toList.length % 2 = 0 := by rw [Array.length_toList]; exact hev
  have hne' : ptr.toNat ≠ 0 := fun h0 ↦ hne (BitVec.eq_of_toNat_eq h0)
  exact ⟨cap.toNat, ptr.toNat, natAt_of_wordAt h0 lt_256_8, natAt_of_wordAt h1 lt_256_8,
    natAt_of_wordAt h2' (Nat.lt_of_le_of_lt hle' lt_256_8), hev', hle', hcap, hne', hal, he⟩

end

/-! ## The walk's leaf -/

/-- The run's ranges written from `.LBB220_294` with region `8`: only its own. -/
theorem lim1651_8 : ∀ q ∈ c1651.dirty ++ (lim0 ++ [(3, 256, 264), (8, 0, 24)]), q.1 = 8 →
    q = (8, 0, 24) := by
  decide +kernel

/-- The run's ranges written from `.LBB220_294` but region `8`: `e1658_cov`'s. -/
theorem lim1651_n8 : ∀ q ∈ c1651.dirty ++ (lim0 ++ [(3, 256, 264), (8, 0, 24)]), q.1 ≠ 8 →
    q ∈ (c1651.dirty.filter fun d : Nat × Nat × Nat ↦ d.1 != 8) ++ lim0 ++ [(3, 256, 264)] := by
  decide +kernel

public section

variable [Host] {k : Nat} {c : Call}

/-- **The scalar's bytes pushed**: the leaf of `.LBB220_294` at `c1658`, `P1666` there. -/
theorem push_leaf (he : Entry c)
    {pl : ProverAsm.Model.KeccakGkr.Witness.WitnessM → Nat → LeanVM.Protocol.Verifier.KeccakClaim →
      LeanVM.Prover.Script LeanVM.Protocol.Verifier.KeccakClaim}
    {g : Nat → BitVec 64} {st st1 : MachineState}
    (hA : At2 k c.m0 2008 (OutT c) NoH c1651 (P1651 c) g st (rtRel (RelC c)))
    (hm : Match (c1651.envAt k g st.data) w1651.S0 st1.data)
    (hpc : st1.pc = Host.addrOf (k + c1658.i)) :
    At2 k c.m0 2008 (OutT c) NoH c1658 (P1666 c pl)
      (gOf σ1658 (c1651.envAt k g st.data)) st1 (rtRel (RelC c)) := by
  have hP := hA.p
  set env := c1651.envAt k g st.data with henv
  set g' := gOf σ1658 env with hg'
  set T := reg c.m0 .rdx with hTe
  have hk : ∀ j, j ≠ 67 → g' j = g j := fun j hj ↦ gOf_keep fun q hq ↦ by
    simp only [σ1658, List.mem_singleton] at hq; subst hq; exact fun h ↦ hj h.symm
  obtain ⟨lines, pv, σc, hrun, hroom, h122, hpos, hpw⟩ := hP.res
  have hla := hrun.frame.2.2.1
  have hlt : c.pf.length < 2 ^ 64 := by have := pv.cap.isLt; omega
  have h123 : g 123 = BitVec.ofNat 64 c.pf.length :=
    BitVec.eq_of_toNat_eq (by rw [hP.len, toNat_ofNat_lt hlt])
  have hslotEq : ∀ j, g 122 + BitVec.ofNat 64 j = pv.ptr + BitVec.ofNat 64 (c.pf.length + j) :=
    fun j ↦ by rw [h122, h123, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hslotIn : ∀ j < 24, InRegions (hT c pv).blocks (g 122 + BitVec.ofNat 64 j) := fun j hj ↦ by
    obtain ⟨b, hb, hin⟩ := pv_in (pv := pv) (i := c.pf.length + j) (by omega)
    exact ⟨b, by simp only [hT, PsHeap.blocks, List.mem_append]; exact .inl (.inl hb),
      by rw [hslotEq]; exact hin⟩
  have hslotProv : ∀ j < 24, Prov c (g 122 + BitVec.ofNat 64 j) := fun j hj ↦ by
    rw [hslotEq]; exact hrun.pvFrom _ (pv_in (by omega))
  -- the cut's regions
  have hb0 : env.regions[0]? = some (c.base, 2016) := by
    show (c1651.regions g)[0]? = _
    rw [Cut.regions_get]
    show some (g 17, 2016) = _
    rw [hA.fixed.base_eq]
  have h3 : env.regions[3]? = some (T, 288) := by
    show (c1651.regions g)[3]? = _
    rw [Cut.regions_get]
    show some (g 3, 288) = _
    rw [show g 3 = T from hA.fixed.regs .rdx]
  have h8 : env.regions[8]? = some (g 122, 24) := by
    show (c1651.regions g)[8]? = _
    rw [Cut.regions_get]
    rfl
  have hnwT : NoWrap T psSize := he.apart3.2.1
  have hTN : ∀ i < psSize, (T + BitVec.ofNat 64 i).toNat = T.toNat + i := fun i hi ↦ by
    unfold NoWrap at hnwT; simp only [psSize] at hnwT hi; exact toNat_add_ofNat _ _ (by omega)
  -- the walk's writes
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hs1 := hm.sameOutside_within hA.wf w1651_ok
  have hcls : ∀ p, InLim env [(0, 8, 1576), (3, 256, 264), (8, 0, 24)] p →
      (∃ o, o < 1576 ∧ p = c.base + BitVec.ofNat 64 o) ∨
      (∃ i, 256 ≤ i ∧ i < 264 ∧ p = T + BitVec.ofNat 64 i) ∨
      ∃ j < 24, p = g 122 + BitVec.ofNat 64 j := by
    rintro p ⟨q, hq, b, sz, hb, h1, h2⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> simp only at hb h1 h2
    · rw [hb0] at hb
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
      obtain ⟨o, ho, rfl⟩ := addr_of_range (by omega) h2
      exact .inl ⟨o, ho, rfl⟩
    · rw [h3] at hb
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
      obtain ⟨o, ho, rfl⟩ := addr_of_range (by omega) h2
      rw [hTN o (by simp only [psSize]; omega)] at h1
      exact .inr (.inl ⟨o, by omega, ho, rfl⟩)
    · rw [h8] at hb
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
      obtain ⟨o, ho, rfl⟩ := addr_of_range (by omega) h2
      exact .inr (.inr ⟨o, ho, rfl⟩)
  -- the run's blocks and the first claim's `mu`, kept
  have hagB : AgreeBl (blk1239 c g) st.data.dmem st1.data.dmem := fun b hb i hi ↦
    hs1 _ fun hw ↦ by
      have hin := inRange_of_lt b.1 hi
      rcases hcls _ hw with ⟨o, ho, he'⟩ | ⟨i', h1, h2, he'⟩ | ⟨j, hj, he'⟩
      · exact he.prov_off ((hrun.blocks b hb).2 _ hin) (by rw [he']; exact he.frame_stack (by omega))
      · exact (hrun.blOff b hb _ hin).2.1
          (by rw [he']; exact inRange_of_lt _ (by simp only [psSize]; omega))
      · exact (hrun.blOff b hb _ hin).2.2 (by rw [he']; exact hslotIn j hj)
  have hmu : AgreeOn st.data.dmem st1.data.dmem (BitVec.ofNat 64 (fr c 1560))
      (24 * (firstM c).mu.length) := fun i hi ↦ by
    obtain ⟨e, hlt'⟩ := mu_addr he hi
    rw [e]
    refine hs1 _ fun hw ↦ ?_
    have hst := he.frame_stack (i := 1576 + i) (by omega)
    rcases hcls _ hw with ⟨o, ho, he'⟩ | ⟨i', -, h2, he'⟩ | ⟨j, hj, he'⟩
    · have := congrArg BitVec.toNat he'
      rw [code88_toNat he _ (by omega), code88_toNat he _ (by omega)] at this
      omega
    · exact (he.psBytes_off (.inl (by rw [he']; exact inRange_of_lt _ (by
        simp only [psSize]; omega)))).1 hst
    · exact he.prov_off (by rw [he']; exact hslotProv j hj) hst
  have hdf : st1.data.df = false := hm.df.trans hP.k.df
  have hK : MidK c g st1.data :=
    hP.k.keep (hagB.of_sub fun b hb ↦ by simp [blk1239, hb]) hmu hdf
  have hI : AtI c g st1.data := hP.ai.keep hagB
  -- the push
  have hxs : (cvM c).toBytes = (List.range 8).map (Sym.byteOf (g 64)) ++
      (List.range 8).map (Sym.byteOf (g 65)) ++ (List.range 8).map (Sym.byteOf (g 66)) := by
    rw [cvM_toE hP.cv, toE_toBytes]
  have hxsL : (cvM c).toBytes.length = 24 := by rw [hxs]; simp
  have hlenW : WordAt st1.data.dmem (T + BitVec.ofNat 64 256) 8
      ((Sym.bin .add .W64 (.lit 24) (.var 123)).eval env).toNat := by
    refine ProverX64V3Clmul.Trace.wordAt_of_bytesAt fun j hj ↦ ?_
    simp only [List.length_map, List.length_range] at hj
    simp only [List.getElem_map, List.getElem_range]
    rw [add_add_ofNat, hm.mem 3 _ 288 h3 (256 + j) (by omega)]
    unfold memByte
    rw [w1651_len j hj]
  have hlenV : ((Sym.bin .add .W64 (.lit 24) (.var 123)).eval env).toNat = c.pf.length + 24 := by
    have e : (Sym.bin .add .W64 (.lit 24) (.var 123)).eval env =
        BitVec.ofNat 64 24 + g 123 := by
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
      rfl
    rw [e, h123, ← BitVec.ofNat_add, toNat_ofNat_lt (by omega)]
    omega
  have hbyL : ∀ j < 24, st1.data.dmem.get? (g 122 + BitVec.ofNat 64 j) =
      some ((cvM c).toBytes.getD j 0) := fun j hj ↦ by
    rw [hm.mem 8 _ 24 h8 j hj]
    unfold memByte
    rw [w1651_slot j hj, hxs]
    interval_cases j <;> rfl
  have hrunP := hrun.push he hk1 hs1 (xs := (cvM c).toBytes) (fun p hp ↦ by
      rcases hcls p hp with ⟨o, ho, rfl⟩ | ⟨i, h1, h2, rfl⟩ | ⟨j, hj, rfl⟩
      · exact .inl (he.frame_stack (by omega))
      · exact .inr (.inl ⟨i, h1, h2, rfl⟩)
      · exact .inr (.inr ⟨j, by rw [hxsL]; exact hj, hslotEq j⟩))
    (by rw [hxsL]; exact hroom) (by rw [hxsL, ← hlenV]; exact hlenW) fun j hj ↦ by
      rw [← hslotEq, hbyL j (by rw [hxsL] at hj; exact hj), List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hj]
      rfl
  -- the blocks as `open` takes them and the drops free them
  have hsLen := hI.sumsLen
  have h81 : g 81 ≠ 0 := fun h0 ↦ by
    have := hsLen.2.2; rw [h0] at this; have := nM_pos (c := c); simp at *; omega
  have hbwN : c.output.blockWeights.size < 2 ^ 64 := by
    have := hI.bw.2.2.1; simp only [Array.length_toList] at this; omega
  have hbwP : 0 < c.output.blockWeights.size := by
    rw [he.bws]; exact Nat.mul_pos (by decide) (Nat.two_pow_pos _)
  have h87 : g 87 ≠ 0 := by rw [hI.bwLen.2, hI.bwLen.1]; exact ofNat_ne0 hbwN hbwP
  have hptN : ptLen c < 2 ^ 64 := by
    have := hK.point.2.2.1; rw [hK.pointLen.1] at this; omega
  have hptP : 0 < ptLen c := by
    have := hpos (g 38, 24 * ptLen c) (by simp [blk1239, keptBl]); simp only at this; omega
  have hpt : vecBl (g 39) (g 38) = [(g 38, 24 * ptLen c)] := by
    unfold vecBl
    rw [hK.pointLen.2]
    simp only [ofNat_ne0 hptN hptP, ↓reduceIte, toNat_ofNat_lt hptN]
  have hseg : segBl c g = vecBl (g 35) (g 36) := by
    unfold segBl vecBl
    by_cases h0 : segN c = 0
    · simp only [h0, hK.segCap0 h0, ↓reduceIte]
    · have hl : (segment c).length ≠ 0 := by rw [length_sampledN]; exact h0
      have h35 : g 35 ≠ 0 := fun h35 ↦ by
        have := hK.segCap.1
        rw [h35, show (0 : BitVec 64).toNat = 0 from rfl] at this
        exact hl (Nat.eq_zero_of_le_zero this)
      simp only [h0, h35, ↓reduceIte]
  let a : OpenMoved := ⟨eqM c, atM c, (g 52, (g 51).toNat), (g 82, (g 81).toNat),
    (g 85, (g 84).toNat), (g 88, (g 87).toNat)⟩
  have hperm : (a.taken ++ bl2058 g).Perm (blk1239 c g) := by
    simp only [a, OpenMoved.taken, vecBlock, pairBlock, bl2058, bl2063, bl2066, blk1239, keptBl,
      capBl_ne h81, capBl_ne h87, hseg, hpt]
    exact List.perm_iff_count.mpr fun x ↦ by
      simp only [List.count_cons, List.count_append, List.count_nil]; omega
  have hbl : bl2058 g' = bl2058 g := by
    simp only [bl2058, bl2063, bl2066, hk 39 (by decide), hk 38 (by decide), hk 43 (by decide),
      hk 35 (by decide), hk 36 (by decide)]
  -- the cut `c1658`
  have hb0B : (c1658.envAt k g' st1.data).regions[0]? = some (c.base, 2016) := by
    show (c1658.regions g')[0]? = _
    rw [Cut.regions_get]
    show some (g' 17, 2016) = _
    rw [hk 17 (by decide), hA.fixed.base_eq]
  have hB : At2 k c.m0 2008 (OutT c) NoH c1658 (fun _ _ ↦ True) g' st1 (rtRel (RelC c)) :=
    At2.nextFO (H' := NoH) hA hm hpc e1658 (fresh2_none (by decide)) (fun q hq ↦ (by cases hq))
      (fun q hq ↦ by
        rw [show c1658.bounds = [alignFact 0 16] from rfl, List.mem_singleton] at hq
        subst hq
        exact align0 he hb0B)
      (fun a h ↦ by
        rcases h with ⟨q, hq, b, sz, hb, h1, h2⟩ | h
        · by_cases h8q : q.1 = 8
          · have hq8 := lim1651_8 q hq h8q
            subst hq8
            simp only at hb h1 h2
            rw [h8] at hb
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
            obtain ⟨j, hj, rfl⟩ := addr_of_range (by omega) h2
            exact .inr (.inr (prov_outT (hslotProv j hj)))
          · exact (covered_cov (fun _ _ ↦ rfl) e1658_cov (H := NoH g) (H' := NoH g')
              (fun _ h ↦ h) a (.inl ⟨q, lim1651_n8 q hq h8q, b, sz, hb, h1, h2⟩)).elim .inl
              fun h ↦ .inr (.inl h)
        · exact h.elim) trivial
  have hmem : ∀ {o : Nat} {v : Sym}, (⟨0, o, 8, v⟩ : Write) ∈ words1658 →
      (⟨0, o, 8, v⟩ : Write) ∈ c1658.words := fun h ↦ List.mem_append_right _ h
  have hW : ∀ {o j : Nat}, (⟨0, o, 8, .var j⟩ : Write) ∈ words1658 →
      WordAt st1.data.dmem (c.base + BitVec.ofNat 64 o) 8 (g' j).toNat := fun h ↦
    At2.wordAt0 hB hb0B (hmem h)
  -- `mu[0]`
  have hmuL : (firstM c).mu.length = 16 := muM_length he
  have hmu0 := hK.mu.2.2.2 0 (by rw [hmuL]; decide)
  rw [Nat.mul_zero, Nat.add_zero, ofNat_fr] at hmu0
  have hgetD : (firstM c).mu.getD 0 0 = (firstM c).mu[0]'(by rw [hmuL]; decide) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hmuL]; decide)]; rfl
  have hw49 := hW (o := 1576) (j := 49) (by simp [words1658])
  have hw50 := hW (o := 1584) (j := 50) (by simp [words1658])
  have hw48 := hW (o := 1592) (j := 48) (by simp [words1658])
  have m0 := wordAt_of_natAt hmu0.1
  have m1 := wordAt_of_natAt hmu0.2.1
  have m2 := wordAt_of_natAt hmu0.2.2
  simp only [at', add_add_ofNat] at m1 m2
  -- `open`'s moved arguments
  have hlive : ∀ b ∈ blk1239 c g, b.1 ≠ 0 ∧ b.2 < 2 ^ 63 := fun b hb ↦
    ⟨(hla.2.2 b (hrun.blocks b hb).1).2.2.1, (hla.2.2 b (hrun.blocks b hb).1).2.2.2.1⟩
  have hsB := hlive (g 82, 48 * (g 81).toNat) (by simp [blk1239, capBl_ne h81])
  have hbB := hlive (g 88, 24 * (g 87).toNat) (by simp [blk1239, capBl_ne h87])
  have hsz : (atM c).sums.size = 2 * nM c := hsLen.1
  have hmv : MovedAt c a 512 360 st1.data.dmem := by
    have hRe : VecEAt (fun _ ↦ True) st1.data.dmem (fa c 512) (eqM c).toList :=
      vecEAt_words (cap := g' 51) (ptr := g' 52) (hW (o := 512) (j := 51) (by simp [words1658]))
        (by rw [add_add_ofNat]; exact hW (o := 520) (j := 52) (by simp [words1658]))
        (by
          have := hW (o := 528) (j := 53) (by simp [words1658])
          rw [add_add_ofNat, Array.length_toList]
          rwa [hk 53 (by decide), hK.eqLen.1, toNat_ofNat_lt (by
            have := hK.eq.2.2.1; simp only [Array.length_toList] at this; omega)] at this)
        (by rw [Array.length_toList, hk 51 (by decide)]; exact hK.eqLen.2.1)
        (by rw [hk 51 (by decide)]; exact hK.eqLen.2.2)
        (by rw [hk 52 (by decide)]; exact hK.eq)
    -- the frame words of `open`'s moved arguments, at the ghosts `g`
    have w51 : WordAt st1.data.dmem (fa c 512) 8 (g 51).toNat := by
      rw [← hk 51 (by decide)]; exact hW (o := 512) (j := 51) (by simp [words1658])
    have w52 : WordAt st1.data.dmem (fa c 512 + 8#64) 8 (g 52).toNat := by
      rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, add_add_ofNat, ← hk 52 (by decide)]
      exact hW (o := 520) (j := 52) (by simp [words1658])
    have w81 : WordAt st1.data.dmem (fa c 360) 8 (g 81).toNat := by
      rw [← hk 81 (by decide)]; exact hW (o := 360) (j := 81) (by simp [words1658])
    have w82 : WordAt st1.data.dmem (fa c 360 + 8#64) 8 (g 82).toNat := by
      rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, add_add_ofNat, ← hk 82 (by decide)]
      exact hW (o := 368) (j := 82) (by simp [words1658])
    have w83 : WordAt st1.data.dmem (fa c 360 + BitVec.ofNat 64 16) 8 ((atM c).sums.size / 2) := by
      rw [add_add_ofNat, hsz, Nat.mul_div_cancel_left _ (by decide),
        ← toNat_ofNat_lt (a := nM c) (by have := hsB.2; omega), ← hsLen.2.1, ← hk 83 (by decide)]
      exact hW (o := 376) (j := 83) (by simp [words1658])
    have w84 : WordAt st1.data.dmem (fa c 384) 8 (g 84).toNat := by
      rw [← hk 84 (by decide)]; exact hW (o := 384) (j := 84) (by simp [words1658])
    have w85 : WordAt st1.data.dmem (fa c 384 + 8#64) 8 (g 85).toNat := by
      rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, add_add_ofNat, ← hk 85 (by decide)]
      exact hW (o := 392) (j := 85) (by simp [words1658])
    have w86 : WordAt st1.data.dmem (fa c 384 + BitVec.ofNat 64 16) 8 (cwM c).toList.length := by
      have hcw64 : (cwM c).size < 2 ^ 64 := by
        have := hI.cw.2.2.1; simp only [Array.length_toList] at this; omega
      rw [add_add_ofNat, Array.length_toList, ← toNat_ofNat_lt hcw64, ← hI.cwLen.1,
        ← hk 86 (by decide)]
      exact hW (o := 400) (j := 86) (by simp [words1658])
    have w87 : WordAt st1.data.dmem (fa c 408) 8 (g 87).toNat := by
      rw [← hk 87 (by decide)]; exact hW (o := 408) (j := 87) (by simp [words1658])
    have w88 : WordAt st1.data.dmem (fa c 408 + 8#64) 8 (g 88).toNat := by
      rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, add_add_ofNat, ← hk 88 (by decide)]
      exact hW (o := 416) (j := 88) (by simp [words1658])
    have w89 : WordAt st1.data.dmem (fa c 408 + BitVec.ofNat 64 16) 8
        c.output.blockWeights.toList.length := by
      rw [add_add_ofNat, Array.length_toList, ← toNat_ofNat_lt hbwN, ← hI.bwLen.1,
        ← hk 89 (by decide)]
      exact hW (o := 424) (j := 89) (by simp [words1658])
    have hRs : PairVecEAt (fun _ ↦ True) st1.data.dmem (fa c 360) (atM c).sums.toList :=
      pairVecEAt_words w81 (by rw [← show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl]; exact w82)
        w83 (by rw [hsz]; omega) (by rw [hsz]; have := hsLen.2.2; omega)
        (by have := hsB.2; omega) hsB.1 hI.sumsAl hI.sums
    have hRc : VecEAt (fun _ ↦ True) st1.data.dmem (fa c 384) (cwM c).toList :=
      vecEAt_words w84 (by rw [← show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl]; exact w85)
        w86 (by rw [Array.length_toList]; exact hI.cwLen.2.1) hI.cwLen.2.2 hI.cw
    have hRb : VecEAt (fun _ ↦ True) st1.data.dmem (fa c 408) c.output.blockWeights.toList :=
      vecEAt_words w87 (by rw [← show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl]; exact w88)
        w89 (by rw [Array.length_toList, hI.bwLen.2, hI.bwLen.1, toNat_ofNat_lt hbwN])
        (by have := hbB.2; omega) hI.bw
    have hin360 : ∀ o, ∀ i < 24, o + 24 ≤ 72 →
        InRange (fa c 360) 72 (fa c (360 + o) + BitVec.ofNat 64 i) := fun o i hi ho ↦ by
      rw [show fa c (360 + o) + BitVec.ofNat 64 i = fa c 360 + BitVec.ofNat 64 (o + i) by
        simp only [fa, add_add_ofNat, Nat.add_assoc]]
      exact inRange_of_lt _ (by omega)
    refine ⟨vecEAt_reloc (b := a.eb) hRe w51 w52 (fun i hi ↦ ⟨.inl (inRange_of_lt _ hi), rfl⟩)
        fun p hp ↦ ⟨.inr ⟨_, List.mem_singleton_self _, hp⟩, rfl⟩, w51,
      by rw [show fa c (512 + 8) = fa c 512 + 8#64 by simp only [fa, add_add_ofNat]]; exact w52,
      pairVecEAt_reloc (b := a.sb) hRs w81 w82 (fun i hi ↦ ⟨.inl (by simpa using hin360 0 i hi (by decide)), rfl⟩)
        fun p hp ↦ ⟨.inr ⟨_, List.mem_singleton_self _, hp⟩, rfl⟩, w81,
      by rw [show fa c (360 + 8) = fa c 360 + 8#64 by simp only [fa, add_add_ofNat]]; exact w82,
      vecEAt_reloc (b := a.cb) hRc w84 w85 (fun i hi ↦ ⟨.inl (hin360 24 i hi (by decide)), rfl⟩)
        fun p hp ↦ ⟨.inr ⟨_, List.mem_singleton_self _, hp⟩, rfl⟩, w84,
      by rw [show fa c (360 + 32) = fa c 384 + 8#64 by simp only [fa, add_add_ofNat]]; exact w85,
      vecEAt_reloc (b := a.bb) hRb w87 w88 (fun i hi ↦ ⟨.inl (hin360 48 i hi (by decide)), rfl⟩)
        fun p hp ↦ ⟨.inr ⟨_, List.mem_singleton_self _, hp⟩, rfl⟩, w87,
      by rw [show fa c (360 + 56) = fa c 408 + 8#64 by simp only [fa, add_add_ofNat]]; exact w88⟩
  -- `segments - 1`
  have hseg1 : 1 ≤ 24 / c.w.shape.depth := by
    have h := ProverAsm.Model.KeccakGkr.Witness.Shape.segments_mul c.w.shape he.shape
    simp only [ProverAsm.Model.KeccakGkr.Witness.Shape.segments] at h
    refine Nat.pos_of_ne_zero fun h0 ↦ ?_
    rw [h0, Nat.mul_zero] at h
    exact absurd h (by decide)
  have h67 : (g' 67).toNat = (shM c).segments - 1 := by
    show ((segm1S).eval env).toNat = 24 / c.w.shape.depth - 1
    have e : (segm1S).eval env = g 56 - BitVec.ofNat 64 1 := by
      simp only [segm1S, Sym.eval, BinOp.apply, low_W64, ext_W64]
      rfl
    have h24 : 24 / c.w.shape.depth < 2 ^ 64 := by have := Nat.div_le_self 24 c.w.shape.depth; omega
    rw [e, hK.g56, NativeRustcX64.Sym.toNat_sub_of_le _ _ (by
      rw [toNat_ofNat_lt h24, toNat_ofNat_lt (by decide)]; exact hseg1),
      toNat_ofNat_lt h24, toNat_ofNat_lt (by decide)]
  -- `mu[0]`
  have hmu0' : (g' 49).toNat = ((firstM c).mu.getD 0 0).c0.lane.toNat ∧
      (g' 50).toNat = ((firstM c).mu.getD 0 0).c1.lane.toNat ∧
      (g' 48).toNat = ((firstM c).mu.getD 0 0).c2.lane.toNat := by
    rw [hgetD]
    exact ⟨hw49.2.symm.trans m0.2, hw50.2.symm.trans m1.2, hw48.2.symm.trans m2.2⟩
  refine at2_withP hB
    { df := hdf
      g30 := (hk 30 (by decide)).trans hK.g30
      g31 := (hk 31 (by decide)).trans hK.g31
      g67 := h67
      cv := ⟨(congrArg BitVec.toNat (hk 64 (by decide))).trans hP.cv.1,
        (congrArg BitVec.toNat (hk 65 (by decide))).trans hP.cv.2.1,
        (congrArg BitVec.toNat (hk 66 (by decide))).trans hP.cv.2.2⟩
      res := ⟨a, lines, pv, σc, observed (sp1 c) (cvM c), c.pf ++ (cvM c).toBytes, rfl, rfl,
        by rw [hbl]; exact hrunP.sub fun b hb ↦ hperm.subset hb,
        by rw [hbl]; exact fun b hb ↦ hpos b (hperm.subset hb),
        by rw [hbl]; exact (List.Perm.pairwise_iff (fun h ↦ Apart.symm' h) hperm).mpr hpw,
        hmv, whole_1658 c pl rfl rfl⟩
      seg := by rw [hk 36 (by decide)]; exact hK.seg
      segLen := (hk 37 (by decide)).trans hK.segLen
      segCap := by rw [hk 35 (by decide)]; exact hK.segCap
      segCap0 := fun h0 ↦ (hk 35 (by decide)).trans (hK.segCap0 h0)
      point := by rw [hk 38 (by decide)]; exact hK.point
      pointLen := ⟨hK.pointLen.1, (hk 39 (by decide)).trans hK.pointLen.2⟩
      clone := by rw [hk 43 (by decide)]; exact hK.clone
      weightsLen := hK.weightsLen
      mu := hK.mu
      mu0 := hmu0'
      value := hK.value }

/-- **The scalar's bytes pushed** (`1651 → 1658`). -/
theorem add_push {H : Call → Prop} : AddPushStmt H := fun _ _ _ _ _ hp he _ hA ↦
  At2.walk hp hA w1651 ⟨trivial, trivial⟩
    ⟨fun _ ⟨hm, _, hpc⟩ ↦ .done _ (.inr ⟨_, push_leaf he hA hm hpc⟩), trivial⟩

end

#guard_axioms add_push

end ProverX64V3Clmul.KeccakGkr.Prove
