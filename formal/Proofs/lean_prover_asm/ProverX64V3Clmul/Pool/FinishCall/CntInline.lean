module

public import ProverX64V3Clmul.Pool.FinishCall.CntChain
public import ProverX64V3Clmul.Pool.FinishCall.Scan

/-!
# The count pass's inline path in `segments::run` (x86-64)

`cnt_inline`: from the chain's end at the inline scan (`L662`, `4070`), the scan (`scan_spec`) runs
every task of the count pass in order, to `L731` (`4567`).

`cnt_scanOk`: what the scan takes (`ScanFix`, `ScanHyp`) at the chain's end, for the layout
`cntLayout` over the buffer `b` the head allocated. The trampoline's words are the frame's or the
buffer's; the buffer holds no count, since every count is mapped at `L608` and not the runtime's,
and the buffer's bytes were the runtime's or unmapped there (`CHead.notBuf`).

`chain_keep`, `chain_frame`: memory at the chain's end is `L608`'s off the stack and `IN_TASK`
where it was mapped and not the runtime's, and in the frame below `312` off the chain's words.
-/

namespace ProverX64V3Clmul.Pool.FinishCall.Cnt

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverX64V3Clmul.Execute.SegmentsRun

public section

section
variable [Host] {k : Nat}

/-- **Memory at `L636`** keeps `L608`'s. -/
theorem CHead.kept {rt : Runtime} {Sa : Nat} {R it base : BitVec 64} {L : Nat} {σ : RtState}
    {d : DataMem} {st0 st : MachineState} (h : CHead k rt Sa R it base L σ d st0 st) :
    KeptOff (σ.own ·) d st.data.dmem := by
  obtain ⟨-, -, -, -, -, σ', d1, ha, hc⟩ := h
  exact fun q hn hq ↦ hc.2.2 q (ha.kept q hn hq)

/-- **A byte off the stack and `IN_TASK`** at the chain's end `m`: `L608`'s, where it was mapped
and not the runtime's. -/
theorem chain_keep {rt : Runtime} {S Sa : Nat} {R it base tot : BitVec 64} {seg : Nat → BitVec 64}
    {L P : Nat} {σ : RtState} {d : DataMem} {st0 st : MachineState} {m : MachineData}
    (hF : FrameFit S R) (hsa : Sa ≤ S) (hc : CHead k rt Sa R it base L σ d st0 st)
    (ho : ChainOut R it (reg st.data .rax) tot seg L P st.data.dmem m) {q : BitVec 64}
    (hq : (d.get? q).isSome) (hown : ¬ σ.own q) (hs : ¬ stk R S q) (hi : ¬ InRange it 1 q) :
    m.dmem.get? q = d.get? q :=
  (ho.same q fun h ↦ h.elim (fun h ↦ hs (chainW_stk hF h)) hi).trans
    (hc.same q hq hown hi (fun hw ↦ hs (wakeSt_stk hF hsa hw))
      fun h3 ↦ hs (hF.win_stk (by decide) (by decide) h3)).2

/-- **A frame word below `312`, off the chain's**, at the chain's end: `L608`'s. -/
theorem chain_frame {rt : Runtime} {S Sa : Nat} {R it cell base rs tot : BitVec 64}
    {seg : Nat → BitVec 64} {L P T : Nat} {σ : RtState} {tbs : Nat → BitVec 64} {off : Nat}
    {lines : Nat → BitVec 64 × Nat} {d : DataMem}
    (h : CntSite rt S Sa R it cell base rs tot seg L P T σ tbs off lines d)
    {st0 st : MachineState} {m : MachineData} (hc : CHead k rt Sa R it base L σ d st0 st)
    (ho : ChainOut R it (reg st.data .rax) tot seg L P st.data.dmem m) {o n v : Nat}
    (hon : o + n ≤ 80 ∨ (88 ≤ o ∧ o + n ≤ 312)) (hn : 0 < n)
    (hw : WordAt d (R + BitVec.ofNat 64 o) n v) : WordAt m.dmem (R + BitVec.ofNat 64 o) n v := by
  have hF := h.frame
  refine hw.of_agree fun i hi ↦ ?_
  have hq := inRange_add (a := R + BitVec.ofNat 64 o) (show n < 2 ^ 64 by omega) hi
  obtain ⟨hs, hws, h3⟩ := frame_lo hF h.sa (by omega) hn hq
  have hit : ¬ InRange it 1 (R + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := fun hi' ↦ by
    rw [eq_of_inRange_one hi'] at hs; exact h.itLow hs
  refine (ho.same _ fun h' ↦ h'.elim (chainW_word hF (by omega) hn hq) hit).trans ?_
  exact (hc.same _ (h.lowOk _ hs).1 (h.lowOk _ hs).2 hit hws h3).2

/-- A count's byte is mapped at `L608` and not the runtime's. -/
theorem CntSite.slotOk {rt : Runtime} {S Sa : Nat} {R it cell base rs tot : BitVec 64}
    {seg : Nat → BitVec 64} {L P T : Nat} {σ : RtState} {tbs : Nat → BitVec 64} {off : Nat}
    {lines : Nat → BitVec 64 × Nat} {d : DataMem}
    (h : CntSite rt S Sa R it cell base rs tot seg L P T σ tbs off lines d) {j : Nat}
    (hj : j < P) {p : BitVec 64} (hr : slotReg tot seg L j p) : (d.get? p).isSome ∧ ¬ σ.own p := by
  refine ⟨?_, (h.rtOff p (.inr (.inr (.inr (.inr ⟨j, hj, hr⟩))))).1⟩
  obtain ⟨q, -, hq, -, hpq⟩ := hr
  have := h.cntM j hj q (by omega) _ hpq
  rwa [addr_of_sub'] at this

omit [Host] in
/-- **The count pass's trampoline's words** for the layout over the buffer `b`: the frame's, from
`R + 448` to `R + 1048`, or the buffer's. -/
theorem cntReads {R tot b : BitVec 64} {seg : Nat → BitVec 64} {L P : Nat} (hL8 : 8 * L < 2 ^ 64)
    {q : BitVec 64} (h : (cntLayout R tot b seg L P).Reads q) :
    (∃ o, 448 ≤ o ∧ o + 8 ≤ 1048 ∧ InRange (R + BitVec.ofNat 64 o) 8 q) ∨ InRange b (8 * L) q := by
  obtain ⟨a, hwa, hin⟩ := h
  have h536 : R + 528#64 + 8#64 = R + BitVec.ofNat 64 536 := by rw [BitVec.add_assoc]; rfl
  have h544 : R + 528#64 + 16#64 = R + BitVec.ofNat 64 544 := by rw [BitVec.add_assoc]; rfl
  have h456 : R + 448#64 + 8#64 = R + BitVec.ofNat 64 456 := by rw [BitVec.add_assoc]; rfl
  have h1032 : R + 1024#64 + 8#64 = R + BitVec.ofNat 64 1032 := by rw [BitVec.add_assoc]; rfl
  have h1040 : R + 1024#64 + 16#64 = R + BitVec.ofNat 64 1040 := by rw [BitVec.add_assoc]; rfl
  rcases hwa with rfl | rfl | rfl | rfl | rfl | rfl | ⟨i, hi, rfl⟩ | rfl | rfl | rfl | rfl
  · exact .inl ⟨704, by decide, by decide, hin⟩
  · exact .inl ⟨448, by decide, by decide, hin⟩
  · exact .inl ⟨672, by decide, by decide, hin⟩
  · exact .inl ⟨664, by decide, by decide, hin⟩
  · exact .inl ⟨536, by decide, by decide, h536 ▸ hin⟩
  · exact .inl ⟨544, by decide, by decide, h544 ▸ hin⟩
  · have hi' : i < L := hi
    exact .inr (inRange_sub hin (by omega) hL8)
  · exact .inl ⟨456, by decide, by decide, h456 ▸ hin⟩
  · exact .inl ⟨1024, by decide, by decide, hin⟩
  · exact .inl ⟨1032, by decide, by decide, h1032 ▸ hin⟩
  · exact .inl ⟨1040, by decide, by decide, h1040 ▸ hin⟩

/-- **What the inline scan takes** at the chain's end `m`, for the count pass's layout over the
buffer `b` (RAX at `L636`). -/
theorem cnt_scanOk {rt : Runtime} {S Sa : Nat} {R it cell base rs tot : BitVec 64}
    {seg : Nat → BitVec 64} {L P T : Nat} {σ : RtState} {tbs : Nat → BitVec 64} {off : Nat}
    {lines : Nat → BitVec 64 × Nat} {d : DataMem}
    (h : CntSite rt S Sa R it cell base rs tot seg L P T σ tbs off lines d)
    {st0 st : MachineState} {m : MachineData} (hc : CHead k rt Sa R it base L σ d st0 st)
    (ho : ChainOut R it (reg st.data .rax) tot seg L P st.data.dmem m) :
    ScanFix R cell (cntLayout R tot (reg st.data .rax) seg L P) ∧
      ScanHyp R it (cntLayout R tot (reg st.data .rax) seg L P) m.dmem := by
  have hF := h.frame
  have hnb := hc.notBuf
  have hkm : KeptOff (σ.own ·) d m.dmem := fun q hn hq ↦ ho.kept q (hc.kept q hn hq)
  have hitW := chain_frame h hc ho (o := 64) (n := 8) (.inl (by decide)) (by decide) h.wIt
  obtain ⟨-, -, -, -, -, σ', d1, ha, -⟩ := hc
  set b := reg st.data .rax
  have hhi := hF.hi
  have e : ∀ {o : Nat}, o < 2448 → (R + BitVec.ofNat 64 o).toNat = R.toNat + o := hF.off_toNat
  have hsp : b.toNat + 8 * L < 2 ^ 64 := by
    rcases ha.blk with hL | ⟨hlv, -, -⟩
    · subst hL; exact b.isLt
    · exact (ha.rt.2.1.2.2 _ hlv).2.2.2.2.2
  have hL8 : 8 * L < 2 ^ 64 := by have := h.o64; omega
  have nw : CountsNoWrap (cntLayout R tot b seg L P) := by
    have e704 := e (o := 704) (by decide)
    have e448 := e (o := 448) (by decide)
    have e672 := e (o := 672) (by decide)
    have e664 := e (o := 664) (by decide)
    have e536 := e (o := 536) (by decide)
    have e1024 := e (o := 1024) (by decide)
    have h536 : R + 528#64 + 8#64 = R + BitVec.ofNat 64 536 := by rw [BitVec.add_assoc]; rfl
    exact ⟨by show (R + 704#64).toNat + 8 ≤ _; omega, by show (R + 448#64).toNat + 16 ≤ _; omega,
      by show (R + 672#64).toNat + 8 ≤ _; omega, by show (R + 664#64).toNat + 8 ≤ _; omega,
      by show (R + 528#64 + 8#64).toNat + 16 ≤ _; rw [h536]; omega,
      by show (R + 1024#64).toNat + 24 ≤ _; omega, hsp, h.totNw, h.cntNw⟩
  have apart : ∀ p, (cntLayout R tot b seg L P).Reads p → ∀ j < P, ¬ slotReg tot seg L j p := by
    intro p hrd j hj hr
    rcases cntReads hL8 hrd with ⟨o, -, ho, hin⟩ | hin
    · exact h.frameCnt p (hF.win_stk (by omega) (by decide) hin) j hj hr
    · obtain ⟨hm, hown⟩ := h.slotOk hj hr
      exact hnb p hm hown hin
  exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, nw, h.cnt, hF.noWrap,
      fun p hp j hj ↦ h.frameCnt p (hF.stk_of_frame hp) j hj⟩,
    ⟨⟨ho.env, fun j hj q hq i hi ↦ hkm _ (h.slotOk hj ⟨q, Nat.zero_le _, by have : q < L + 1 := hq; omega, hq, inRange_add (n := 4) (by decide) hi⟩).2 (h.cntM j hj q hq i hi), apart⟩,
      fun i hi ↦ hkm _ (h.lowOk _ (hF.frame_stk hi)).2 (h.lowOk _ (hF.frame_stk hi)).1, ho.nT, hitW⟩⟩

/-- **The count pass's inline path** (`L662` to `L731`): from the chain's end at `4070`, every task
of the count pass run in order on the chain's memory. -/
theorem cnt_inline (hp : Placed code k) {rt : Runtime} {S Sa : Nat}
    {R it cell base rs tot : BitVec 64} {seg : Nat → BitVec 64} {L P T : Nat} {σ : RtState}
    {tbs : Nat → BitVec 64} {off : Nat} {lines : Nat → BitVec 64 × Nat} {d : DataMem}
    (h : CntSite rt S Sa R it cell base rs tot seg L P T σ tbs off lines d)
    {st0 st st' : MachineState} (hc : CHead k rt Sa R it base L σ d st0 st)
    (hpc : st'.pc = Host.addrOf (k + 4070))
    (ho : ChainOut R it (reg st.data .rax) tot seg L P st.data.dmem st'.data) :
    Eventually (step1 Host.exe) (fun s ↦ s.pc = Host.addrOf (k + 4567) ∧
      s.data.dmem = tasksRun (countsTask tot seg L P) ((P + 4096 - 1) / 4096) st'.data.dmem ∧
      reg s.data .rsp = R ∧ reg s.data .rax = it ∧ s.data.df = st'.data.df) st' := by
  obtain ⟨hf, hs⟩ := cnt_scanOk h hc ho
  exact scan_spec hp hf hpc hs ho.r14 ho.rsp

end

end

end ProverX64V3Clmul.Pool.FinishCall.Cnt
