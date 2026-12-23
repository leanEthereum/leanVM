module

public import ProverAsm.Bus.X64.Products.Chunks.NextLevel.Head

/-!
# `next_level`'s trampoline: the call of `products_into` (x86-64)

`pi_pre`: at `products_into`'s entry for task `t` (`PiAt`), its precondition on the slice of the
level (`ProductsIntoPre`): the slice read from the inputs, which no task writes; the stage in the
frame; the constants and `memcpy`'s GOT slot off the callee's stack, the slice and the stage (the
inputs none of the constants' bytes, `Hyp.inro`); the callee's stack inside the claim's.
`pi_call`: its return (`PiRet`), the stage holding task `t`'s values, memory changed only below the
saved registers.
-/

namespace ProverAsm.Bus.X64.Products.NextLevelTramp

open NativeRustcX64 NativeRustcX64.Sym LeanVM.Parameters ProverX64V3Clmul.Pool
open ProverX64V3Clmul.Bus.NextLevelClosure0Closure0
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64 ProverAsm.Model.Gkr
open ProverAsm.Bus.X64.Products.FoldScalarTramp (JF apart_of_bytes word_J scratchRet_iff scratch_iff
  inRange_add_nw stop_or_ret)

public section

theorem productsInto_sub : ∀ tb ∈ productsIntoRodata, tb ∈ productsRodata := fun _ h ↦ by
  unfold productsRodata gkrRodata
  exact List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ h))

theorem productsInto_pos : ∀ tb ∈ productsIntoRodata, 0 < tb.2.length := by decide

theorem inRange_self1 (x : BitVec 64) : InRange x 1 x := by simp [InRange]

/-- The byte `q` of the `n` bytes from `a` is `a` plus its offset. -/
theorem eq_add_off {a q : BitVec 64} : q = a + BitVec.ofNat 64 (q - a).toNat := by
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]

section
variable [Kraken.Labels] {rt : Runtime} {σ : RtState} {T : Nat} {tbs : Nat → BitVec 64} {dtp : Nat}
  {lines : Nat → BitVec 64 × Nat} {S Spi Sm : Nat} {y : ChunksView} {a h cp : BitVec 64}
  {cur : List E} {inputs : BitVec 64 → Prop} {cl : Claim} {m : MachineData}

/-- A byte of task `t`'s slice is an input. -/
theorem Hyp.slice_in (hx : Hyp rt σ T tbs dtp lines S Spi Sm y a h cp cur inputs cl m) {t n : Nat}
    (hcur : 2048 * t + 4 * n ≤ cur.length) {q : BitVec 64}
    (hq : InRange (cp + BitVec.ofNat 64 (24 * (2048 * t))) (24 * (4 * n)) q) : inputs q := by
  unfold InRange at hq
  rw [eq_add_off (a := cp + BitVec.ofNat 64 (24 * (2048 * t))) (q := q), BitVec.add_assoc,
    ← BitVec.ofNat_add]
  exact reads_in hx.reads (by omega)

/-- The frame's bytes from its offset `o` to `o'`, as an interval. -/
theorem Hyp.frame_iff (hx : Hyp rt σ T tbs dtp lines S Spi Sm y a h cp cur inputs cl m) {o n : Nat}
    (hon : o + n ≤ 12368) {q : BitVec 64} :
    InRange (fb m + BitVec.ofNat 64 o) n q ↔
      (fb m).toNat + o ≤ q.toNat ∧ q.toNat < (fb m).toNat + o + n := by
  have hfn := hx.fb_nw
  unfold NoWrap at hfn
  rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega),
    toNat_add_ofNat _ _ (by omega)]

end

variable [Host] {k : Nat} {rt : Runtime} {σ : RtState} {T : Nat} {tbs : Nat → BitVec 64} {dtp : Nat}
  {lines : Nat → BitVec 64 × Nat} {S Spi Sm : Nat} {y : ChunksView} {a h cp : BitVec 64}
  {cur : List E} {inputs : BitVec 64 → Prop} {cl : Claim} {m : MachineData}

/-- **`products_into`'s precondition** at task `t`'s call. -/
theorem pi_pre (hx : Hyp rt σ T tbs dtp lines S Spi Sm y a h cp cur inputs cl m) {t : Nat}
    {st : MachineState} (hl : LoopAt k S y (vals cur y) cl m t st) {st4 : MachineState}
    (hc : PiAt k m y cp t st.data.dmem st4) :
    ProductsIntoPre Spi (slice' cur y t) st4.data := by
  obtain ⟨hn0, hn512, hnl, hc1, hcur, -⟩ := hx.nums hl.ht.2
  have hfn := hx.fb_toNat
  have hS1 := hx.st.1
  have hS2 := hx.st.2.1
  have hSpi := hx.hSpi
  have hfnw := hx.fb_nw
  unfold NoWrap at hfnw
  have hlen' : (slice' cur y t).length = 4 * nOf y t := by
    simp only [slice', Array.length_toList, Array.size_extract, List.size_toArray, hc1]
    unfold nOf at hcur ⊢
    omega
  have hsl : slice' cur y t = (cur.toArray.extract (2048 * t) (2048 * t + 4 * nOf y t)).toList := by
    rw [slice', hc1, show 4 * (512 * t) = 2048 * t by omega,
      show 4 * (512 * t + (y.chunk t).2) = 2048 * t + 4 * nOf y t by unfold nOf; omega]
  -- Memory at the call: the head's but for the return slot; the job's bytes off the stack and the
  -- destination are the entry's.
  have hk4 : Kept m.dmem st4.data.dmem := fun q hq ↦ hc.kept q (hl.done.2 q hq)
  have hfr8 : ∀ q, InRange (fb m) 8 q → scratch m S q := fun q hq ↦ by
    have := (hx.frame_iff (o := 0) (n := 8) (by decide) (q := q)).mp (by rwa [BitVec.add_zero])
    exact hx.fr_scratch (by omega) (by omega)
  have hJs : ∀ q, JF y inputs q → ¬ scratch m S q := fun q hq hs ↦
    hx.J q (by unfold scratchRet; unfold scratch at hs; unfold InRange at hs ⊢; omega) hq
  have hsame : ∀ q, ¬ scratch m S q → ¬ y.Dst q → st4.data.dmem.get? q = m.dmem.get? q :=
    fun q h1 h2 ↦ (hc.so q fun h ↦ h1 (hfr8 q h)).trans
      (hl.done.get? (fits hx.len4) hx.inv.2.2.1 h1 h2)
  have hJsame : ∀ q, JF y inputs q → ¬ y.Dst q → st4.data.dmem.get? q = m.dmem.get? q :=
    fun q hq hd ↦ hsame q (hJs q hq) hd
  -- The callee's stack.
  have hrsp := hc.sp
  have hst4 : StackOk st4.data Spi := by
    refine ⟨by rw [hrsp, hfn]; omega, by rw [hrsp, hfn]; omega, fun i hi ↦ hk4 _ ?_⟩
    have := hx.st.2.2 (S - 12368 - Spi + i) (by omega)
    rwa [show rspOf m - BitVec.ofNat 64 S + BitVec.ofNat 64 (S - 12368 - Spi + i) =
      rspOf st4.data - BitVec.ofNat 64 Spi + BitVec.ofNat 64 i by
        rw [hrsp]; unfold fb stackBelow; bv_omega] at this
  have hstk4 : NoWrap (rspOf st4.data - BitVec.ofNat 64 Spi) (Spi + 8) := by
    unfold NoWrap; rw [hrsp]; unfold fb stackBelow at hfn ⊢; bv_omega
  have hcal : ∀ q, scratchRet st4.data Spi q →
      (rspOf m).toNat - S ≤ q.toNat ∧ q.toNat < (fb m).toNat + 8 := fun q hq ↦ by
    unfold scratchRet InRange at hq
    rw [hrsp] at hq
    unfold fb stackBelow at hq hfn ⊢
    bv_omega
  have hscr4 : ∀ q, scratchRet st4.data Spi q → scratchRet m S q := fun q hq ↦ by
    have := hcal q hq
    rw [scratchRet_iff hx.st]; omega
  have hJoff4 : ∀ q, JF y inputs q → ¬ scratchRet st4.data Spi q := fun q hq h ↦
    hx.J q (hscr4 q h) hq
  -- The slice and the stage.
  set sl := cp + BitVec.ofNat 64 (24 * (2048 * t)) with hslv
  set sg := fb m + BitVec.ofNat 64 32 with hsgv
  have hsgN : sg.toNat = (fb m).toNat + 32 := toNat_add_ofNat _ _ (by omega)
  have hes : EsAt st4.data.dmem cp cur :=
    hx.reads _ fun q hq ↦ hJsame q (.inr (.inr hq)) fun hd ↦ hx.ap q (.inl hq) hd
  have hes' : EsAt st4.data.dmem sl (slice' cur y t) := by
    rw [hsl, hslv]
    exact esAt_slice hes (by omega) (by omega)
  have hslJ : ∀ q, InRange sl (24 * (4 * nOf y t)) q → JF y inputs q := fun q hq ↦
    .inr (.inr (hx.slice_in hcur hq))
  have hslNW : NoWrap sl (24 * (4 * nOf y t)) := by have := hes'.1; rwa [hlen'] at this
  have hsgNW : NoWrap sg (24 * nOf y t) := by unfold NoWrap; rw [hsgN]; omega
  have hsgS : ∀ q, InRange sg (24 * nOf y t) q →
      (fb m).toNat + 32 ≤ q.toNat ∧ q.toNat < (fb m).toNat + 12320 := fun q hq ↦ by
    have := (hx.frame_iff (o := 32) (n := 24 * nOf y t) (by omega) (q := q)).mp hq
    omega
  have hsgR : ∀ q, InRange sg (24 * nOf y t) q → scratchRet m S q := fun q hq ↦
    hx.fr_scratchRet (by have := hsgS q hq; omega) (by have := hsgS q hq; omega)
  have hin : ∀ {x : BitVec 64} {nn i : Nat}, NoWrap x nn → i < nn → InRange x nn (x + BitVec.ofNat 64 i) :=
    fun hnw hi ↦ inRange_add_nw hnw hi
  -- The runtime at the call.
  have hoff := hx.offrt
  have hso4 : SameOutside m.dmem st4.data.dmem (fun q ↦ scratch m S q ∨ y.Dst q) := fun q hq ↦
    hsame q (fun h ↦ hq (.inl h)) (fun h ↦ hq (.inr h))
  have hWoff : ∀ q, scratch m S q ∨ y.Dst q → OffRt σ T tbs dtp lines q := fun q hq ↦
    hq.elim (fun h ↦ hoff q (.inr (by unfold scratchRet; unfold scratch at h; unfold InRange at h ⊢; omega)))
      (fun h ↦ hoff q (.inl (.inl (.inl h))))
  have hrtpre : RtPre rt Spi σ st4.data :=
    ⟨hst4, rt.inv_frame σ _ _ hx.rtat.1 fun q ho ↦ hso4 q fun h ↦ (hWoff q h).1 ho,
      ProverX64V3Clmul.Runtime.LiveApart.of_kept hx.rtat.2.1 hk4,
      fun q hq ho ↦ (hoff q (.inr (hscr4 q hq))).1 ho,
      ProverX64V3Clmul.Runtime.GotSlots.of_sameOutside hx.rtat.2.2 hso4
        fun l hl i hi h ↦ (hWoff _ h).2.1 l hl i hi (inRange_self1 _),
      fun l hl i hi h ↦ (hoff _ (.inr (hscr4 _ h))).2.1 l hl i hi (inRange_self1 _)⟩
  have hgot := (RtPre.gotAt hrtpre (syms := ["memcpy"]) (by decide)
    (areas := [(sl, 24 * (4 * nOf y t)), (sg, 24 * nOf y t)]) (by
      intro x hx'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx'
      rcases hx' with rfl | rfl
      · exact ⟨hslNW, by omega, fun l hl i hi h ↦ (hoff _ (.inl (hslJ _ h))).2.1 l hl i hi (inRange_self1 _)⟩
      · exact ⟨hsgNW, by omega, fun l hl i hi h ↦ (hoff _ (.inr (hsgR _ h))).2.1 l hl i hi (inRange_self1 _)⟩)).1
  -- The constants.
  have hTables : TablesAt st4.data Spi productsIntoRodata := by
    intro tb htb
    have htb' := productsInto_sub tb htb
    obtain ⟨hby, hnw, hal⟩ := hx.ro tb htb'
    have hrb : ∀ i < tb.2.length, RodataBytes ((Kraken.label! tb.1).toBitVec + BitVec.ofNat 64 i) :=
      fun i hi ↦ ⟨_, List.mem_map_of_mem htb', inRange_add_nw hnw hi⟩
    have hby4 : BytesAt st4.data.dmem (Kraken.label! tb.1).toBitVec tb.2 := fun i hi ↦ by
      rw [hJsame _ (.inr (.inl (hrb i hi))) (hx.ap _ (.inr (hrb i hi)))]
      exact hby i hi
    refine ⟨hby4, ⟨fun i hi ↦ by rw [hby4 i hi]; rfl, hnw,
      apart_of_bytes hnw hstk4 (productsInto_pos tb htb) (by omega) fun i hi h ↦ ?_⟩, hal⟩
    exact hJoff4 _ (.inr (.inl (hrb i hi))) h
  have hRA : RegionsApart (tableRegions productsIntoRodata) [(sl, 24 * (4 * nOf y t)), (sg, 24 * nOf y t)] := by
    intro q ⟨r, hr, hqr⟩ ⟨x, hx', hqx⟩
    have hrod : RodataBytes q := by
      refine ⟨r, ?_, hqr⟩
      obtain ⟨tb, htb, rfl⟩ := List.mem_map.mp hr
      exact List.mem_map_of_mem (productsInto_sub tb htb)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx'
    rcases hx' with rfl | rfl
    · exact hx.inro q (hx.slice_in hcur hqx) hrod
    · exact hx.J q (hsgR q hqx) (.inr (.inl hrod))
  unfold ProductsIntoPre
  rw [hc.di, hc.dx, hc.si, hc.cx, hlen', show 4 * nOf y t / 4 = nOf y t by omega]
  refine ⟨hc.df, hst4, ⟨hTables, hRA⟩, ofNat_toNat_lt' (by omega), ?_, ofNat_toNat_lt' (by omega),
    fun i hi ↦ ?_, ⟨hslNW, ?_⟩, ⟨hsgNW, ?_⟩, ?_, hgot, by have := hx.cur63; omega⟩
  · exact hes'
  · rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hk4 _ (hx.fb_mapped _ (by omega))
  · exact apart_of_bytes hslNW hstk4 (by omega) (by omega) fun i hi h ↦
      hJoff4 _ (hslJ _ (hin hslNW hi)) h
  · unfold Apart
    rw [hsgN, hrsp]
    unfold fb stackBelow at hfn ⊢
    bv_omega
  · exact apart_of_bytes hslNW hsgNW (by omega) (by omega) fun i hi h ↦
      hx.J _ (hsgR _ h) (hslJ _ (hin hslNW hi))
where
  ofNat_toNat_lt' {a : Nat} (ha : a < 2 ^ 64) : (BitVec.ofNat 64 a).toNat = a := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha]

/-- **The call of `products_into`**: back at directive `96` with the stage holding task `t`'s
values, or a stop entry. -/
theorem pi_call (hpi : ProductsIntoSpec Spi)
    (hx : Hyp rt σ T tbs dtp lines S Spi Sm y a h cp cur inputs cl m) {t : Nat}
    {st : MachineState} (hl : LoopAt k S y (vals cur y) cl m t st) {st4 : MachineState}
    (hc : PiAt k m y cp t st.data.dmem st4) :
    Eventually (step1 Host.exe) (fun st' ↦ AtStop st' ∨ PiRet k S m y cur t st.data.dmem st') st4 := by
  obtain ⟨hn0, hn512, -, -, -, -⟩ := hx.nums hl.ht.2
  have hfn := hx.fb_toNat
  have hS1 := hx.st.1
  have hS2 := hx.st.2.1
  have hSpi := hx.hSpi
  have hfnw := hx.fb_nw
  unfold NoWrap at hfnw
  have hlen' : (slice' cur y t).length = 4 * nOf y t := by
    obtain ⟨-, -, -, hc1, hcur, -⟩ := hx.nums hl.ht.2
    simp only [slice', Array.length_toList, Array.size_extract, List.size_toArray, hc1]
    unfold nOf at hcur ⊢
    omega
  refine (stop_or_ret (hpi (slice' cur y t)) hc.pc (pi_pre hx hl hc)).bind fun st5 h5 ↦ ?_
  rcases h5 with ⟨hpc5, hrsp5, hdf5, hrax, hrdx5, hes5, hso5, hsv5⟩ | hstop
  swap
  · exact .done _ (.inl hstop)
  refine .done _ (.inr ⟨hpc5.trans hc.ret, by rw [hrsp5, hc.sp], hrax.trans hc.dx,
    by rw [hrdx5, hlen']; omega, (hsv5.1 .r12 rfl).trans hc.r12, (hsv5.1 .r13 rfl).trans hc.r13,
    (hsv5.1 .r14 rfl).trans hc.r14, (hsv5.1 .rbx rfl).trans hc.rbx, ?_, ⟨fun q hq ↦ ?_,
      fun q hq ↦ hsv5.2 q (hc.kept q hq)⟩, hdf5⟩)
  · rw [hc.dx] at hes5
    exact hes5
  · rw [hso5 q fun h' ↦ hq (.inl ?_), hc.so q fun h' ↦ hq (.inl ?_)]
    · -- the return slot
      have := (hx.frame_iff (o := 0) (n := 8) (by decide) (q := q)).mp (by rwa [BitVec.add_zero])
      exact ⟨by omega, .inl (by omega)⟩
    · rcases h' with hr | hs
      · have hqx : InRange (reg st4.data .rdx) (24 * ((slice' cur y t).length / 4)) q := hr
        rw [hc.dx, hlen', show 4 * nOf y t / 4 = nOf y t by omega] at hqx
        have := (hx.frame_iff (o := 32) (n := 24 * nOf y t) (by omega) (q := q)).mp hqx
        exact ⟨by omega, .inr ⟨by omega, by omega⟩⟩
      · unfold scratch InRange at hs
        rw [hc.sp] at hs
        unfold Low
        unfold fb stackBelow at hs hfn ⊢
        constructor <;> bv_omega

end

end ProverAsm.Bus.X64.Products.NextLevelTramp
