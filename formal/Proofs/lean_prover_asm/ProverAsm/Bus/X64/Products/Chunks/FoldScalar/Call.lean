module

public import ProverAsm.Bus.X64.Products.Chunks.FoldScalar.Task

/-!
# `fold_scalar`'s trampoline: the window's call (x86-64)

`call_pre`: at the call of task `t`'s window, its stack 32 bytes below the trampoline's entry RSP
and memory the claim's first tasks' effect but on the trampoline's stack, the window's
precondition (`FoldWindowPre`) holds on rows `t R ..`, its output task `t`'s chunk.
`call_post`: the window's return (`TaskPost`) is the next task's memory (`ChunksView.Done.step`).
-/

namespace ProverAsm.Bus.X64.Products.FoldScalarTramp

open NativeRustcX64 NativeRustcX64.Sym LeanVM.Parameters ProverX64V3Clmul.Pool
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Bus ProverAsm.Model.Gkr ProverAsm.Bus.X64.Products.ChunksArith
open ProverX64V3Clmul.Calib (stackBelow_toNat)

public section

variable [Kraken.Labels] {rt : Runtime} {σ : RtState} {T : Nat} {tbs : Nat → BitVec 64} {dtp : Nat}
  {lines : Nat → BitVec 64 × Nat} {S S' : Nat} {y : ChunksView} {a b p c e : BitVec 64}
  {R fullRows : Nat} {identity : List (Nat × Nat)} {values : Array E} {r : E}
  {inputs : BitVec 64 → Prop} {cl : Claim} {m : MachineData}

/-- The window's rows: `4 n` scalars, task `t`'s chunk. -/
theorem chunk_snd (hx : Hyp rt σ T tbs dtp lines S S' y a b p c e R fullRows identity values r inputs cl m)
    (t : Nat) : (y.chunk t).2 = 4 * min R (fullRows - t * R) := by
  simp only [ChunksView.chunk, hx.hw, hx.hl]
  have : 4 * R * t = 4 * (t * R) := by rw [Nat.mul_comm t R, Nat.mul_assoc]
  rw [this]
  omega

/-- A byte of the window's stack is one of the trampoline's. -/
theorem callee_stack (hx : Ctx S S' y inputs cl m) {m4 : MachineData}
    (hrsp : rspOf m4 = stackBelow m 32) {q : BitVec 64} :
    scratchRet m4 S' q → (rspOf m).toNat - S ≤ q.toNat ∧ q.toNat < (rspOf m).toNat - 24 := by
  have := hx.st.1
  have := hx.st.2.1
  have := hx.hS
  intro h
  unfold scratchRet InRange at h
  rw [hrsp] at h
  unfold stackBelow at h
  bv_omega

/-- **The window's precondition** at task `t`'s call. -/
theorem call_pre (hx : Hyp rt σ T tbs dtp lines S S' y a b p c e R fullRows identity values r inputs cl m)
    {t : Nat} (htk : t < y.tasks) {m4 : MachineData} (hrsp : rspOf m4 = stackBelow m 32)
    (hdf : m4.df = false)
    (hD4 : y.Done (vals values r identity R fullRows) m.dmem cl (scratch m S) t m4.dmem)
    (hrdi : reg m4 .rdi = e) (hrsi : reg m4 .rsi = BitVec.ofNat 64 (t * R))
    (hrdx : reg m4 .rdx = off y.dst (24 * (y.chunk t).1))
    (hrcx : reg m4 .rcx = BitVec.ofNat 64 (min (y.len - y.width * t) y.width)) :
    FoldWindowPre S' identity values r (t * R) (min R (fullRows - t * R)) inputs m4 := by
  have hF := hx.valsFit
  have hinv := hx.inv
  have hnwD : y.dst.toNat + 24 * y.len < 2 ^ 64 := hinv.2.2.1
  have hpos : 0 < y.width := hinv.2.2.2.1
  have hS0 := hx.st.1
  have hS1 := hx.st.2.1
  have hSS := hx.hS
  have h32 := stackBelow_toNat (m0 := m) (F := 32) (by omega)
  have hwt : y.width * t < y.len := ChunksView.chunk_fst_lt hpos htk
  have hc2 := chunk_snd hx t
  have hc1 : (y.chunk t).1 = y.width * t := rfl
  set n := min R (fullRows - t * R) with hn
  have hn0 : 0 < n := by
    have hwt' := hwt
    have e4 : 4 * R * t = 4 * (t * R) := by rw [Nat.mul_comm t R, Nat.mul_assoc]
    rw [hx.hw, hx.hl, e4] at hwt'
    have := hx.R0
    rw [hn]; omega
  have hle := ChunksView.chunk_snd_le y t
  -- The chunk: its bytes the destination's, apart from the stack and the constants.
  set ch := off y.dst (24 * (y.chunk t).1) with hch
  have hchN : ch.toNat = y.dst.toNat + 24 * (y.width * t) := by
    rw [hch, hc1, toNat_add_ofNat _ _ (by omega)]
  have hchJ : ∀ q, InRange ch (24 * (4 * n)) q → y.Dst q := fun q hq ↦
    ChunksView.chunkAt_dst ((ChunksView.inRange_chunk_iff hnwD).mp (by rw [hc2]; exact hq))
  have hJoff : ∀ q, JF y inputs q → ¬ scratchRet m4 S' q := fun q hq h ↦ by
    have := callee_stack hx.toCtx hrsp h
    have := hx.toCtx.off hq
    omega
  have hscr4 : ∀ q, scratchRet m4 S' q → scratchRet m S q := fun q h ↦ by
    have := callee_stack hx.toCtx hrsp h
    rw [scratchRet_iff hx.st]; omega
  -- Bytes off the stack and the destination are the entry's.
  have hsame : ∀ q, ¬ scratch m S q → ¬ y.Dst q → m4.dmem.get? q = m.dmem.get? q :=
    fun q h1 h2 ↦ hD4.get? hF hnwD h1 h2
  have hJsame : ∀ q, JF y inputs q → ¬ y.Dst q → m4.dmem.get? q = m.dmem.get? q :=
    fun q hq h2 ↦ hsame q (fun h ↦ hx.J q (by
      rw [scratchRet_iff hx.st]; rw [scratch_iff hx.st] at h; omega) hq) h2
  have hk4 : Kept m.dmem m4.dmem := hD4.2
  -- The window's stack.
  have hst4 : StackOk m4 S' := by
    refine ⟨by rw [hrsp, h32]; omega, by rw [hrsp, h32]; omega, fun i hi ↦ hk4 _ ?_⟩
    have := hx.st.2.2 (S - 32 - S' + i) (by omega)
    rwa [show rspOf m - BitVec.ofNat 64 S + BitVec.ofNat 64 (S - 32 - S' + i) =
        rspOf m4 - BitVec.ofNat 64 S' + BitVec.ofNat 64 i by
      rw [hrsp]; unfold stackBelow; bv_omega] at this
  have hstk4 : NoWrap (rspOf m4 - BitVec.ofNat 64 S') (S' + 8) := by
    unfold NoWrap
    rw [hrsp]
    unfold stackBelow
    bv_omega
  have hchNW : NoWrap ch (24 * (4 * n)) := by
    unfold NoWrap; rw [hchN, ← hc2]; omega
  have hchOff : OffStack m4 S' ch (24 * (4 * n)) := by
    refine ⟨hchNW, apart_of_bytes hchNW hstk4 (by omega) (by omega) fun i hi h ↦ ?_⟩
    have hq := hchJ _ (ProverX64V3Clmul.Runtime.inRange_add (by omega) hi)
    exact hJoff _ (.inl (.inl hq)) h
  -- The runtime at the call.
  have hoff := hx.offrt
  have hso4 : SameOutside m.dmem m4.dmem (fun q ↦ scratch m S q ∨ y.Dst q) := fun q hq ↦
    hsame q (fun h ↦ hq (.inl h)) (fun h ↦ hq (.inr h))
  have hWoff : ∀ q, scratch m S q ∨ y.Dst q → OffRt σ T tbs dtp lines q := fun q hq ↦
    hq.elim (fun h ↦ hoff q (.inr (by rw [scratchRet_iff hx.st]; rw [scratch_iff hx.st] at h; omega)))
      (fun h ↦ hoff q (.inl (.inl (.inl h))))
  have hin1 : ∀ x : BitVec 64, InRange x 1 x := fun x ↦ by simp [InRange]
  have hrtpre : RtPre rt S' σ m4 :=
    ⟨hst4, rt.inv_frame σ _ _ hx.rtat.1 fun q ho ↦ hso4 q fun h ↦ (hWoff q h).1 ho,
      ProverX64V3Clmul.Runtime.LiveApart.of_kept hx.rtat.2.1 hk4,
      fun q hq ho ↦ (hoff q (.inr (hscr4 q hq))).1 ho,
      ProverX64V3Clmul.Runtime.GotSlots.of_sameOutside hx.rtat.2.2 hso4
        fun l hl i hi h ↦ (hWoff _ h).2.1 l hl i hi (hin1 _),
      fun l hl i hi h ↦ (hoff _ (.inr (hscr4 _ h))).2.1 l hl i hi (hin1 _)⟩
  have hgot := (RtPre.gotAt hrtpre (syms := ["memcpy", "memset"]) (by decide)
    (areas := [(ch, 24 * (4 * n))]) (by
      intro x hx'
      simp only [List.mem_singleton] at hx'
      subst hx'
      refine ⟨hchNW, by omega, fun l hl i hi h ↦ ?_⟩
      exact (hoff _ (.inl (.inl (.inl (hchJ _ h))))).2.1 l hl i hi (hin1 _))).1
  -- The constants.
  have hro : ∀ t ∈ productsRodata, 0 < t.2.length := by decide
  have hTables : TablesAt m4 S' productsRodata := by
    intro tb htb
    obtain ⟨hby, hnw, hal⟩ := hx.ro tb htb
    have hin : ∀ i < tb.2.length, RodataBytes ((Kraken.label! tb.1).toBitVec + BitVec.ofNat 64 i) :=
      fun i hi ↦ ⟨_, List.mem_map_of_mem htb, inRange_add_nw hnw hi⟩
    have hby4 : BytesAt m4.dmem (Kraken.label! tb.1).toBitVec tb.2 := fun i hi ↦ by
      rw [hJsame _ (.inr (.inl (hin i hi))) (hx.ap _ (.inr (hin i hi)))]
      exact hby i hi
    refine ⟨⟨hby4, hal⟩, fun i hi ↦ by rw [hby4 i hi]; rfl, hnw,
      apart_of_bytes hnw hstk4 (hro tb htb) (by omega) fun i hi h ↦ ?_⟩
    exact hJoff _ (.inr (.inl (hin i hi))) h
  have hRA : RegionsApart (tableRegions productsRodata) [(ch, 24 * (4 * n))] := by
    intro q hq ⟨x, hx', hqx⟩
    simp only [List.mem_singleton] at hx'
    subst hx'
    exact hx.ap q (.inr hq) (hchJ q hqx)
  unfold FoldWindowPre TaskPre
  rw [hrdx]
  refine ⟨⟨hdf, hst4, ?_, ⟨hTables, hRA⟩, hgot, ?_, ?_, List.pairwise_singleton _ _, ?_⟩, ?_, ?_, ?_,
    hx.vsz, hx.sorted, ?_⟩
  · rw [hrsp, h32]
    have := hx.al
    omega
  · rw [hrdi]
    intro d' hd'
    exact hx.reads d' fun q hq ↦ (hd' q hq).trans (hJsame q (.inr (.inr hq)) (hx.ap q (.inl hq)))
  · intro x hx'
    simp only [List.mem_singleton] at hx'
    subst hx'
    refine ⟨fun i hi ↦ hk4 _ ?_, hchOff⟩
    have hq := hchJ _ (ProverX64V3Clmul.Runtime.inRange_add (by omega) hi)
    have hm := hinv.2.1 ((ch + BitVec.ofNat 64 i) - y.dst).toNat hq
    rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at hm
  · intro q hq
    refine ⟨hJoff q (.inr (.inr hq)), fun ⟨x, hx', hqx⟩ ↦ ?_⟩
    simp only [List.mem_singleton] at hx'
    subst hx'
    exact hx.ap q (.inl hq) (hchJ q hqx)
  · rw [hrsi, ofNat_lt (by have := hx.vrows; have := hx.vsz; omega)]
  · rw [hrcx, ofNat_lt (by omega)]
    have := hc2
    simp only [ChunksView.chunk] at this
    omega
  · have := hx.vrows
    omega
  · rw [hchN]
    have := hx.dst8
    omega

end

end ProverAsm.Bus.X64.Products.FoldScalarTramp
