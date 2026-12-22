module

public import ProverAsm.Transcript.X64Tier.IntoProof.Exit
public meta import ProverAsm.Transcript.X64Tier.IntoProof.Cuts
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.Transcript.ProverStateIntoProof

/-!
# `into_proof`: the second loop and the ends

`Ctx.from10` (the proof moved to `out`, to the free loop's head `c12`, or the end),
`Ctx.from12` (an opening's block freed through `free`'s slot, back at `c12r`, or skipped, to `c12`,
or the end) and `Ctx.from12r` (after `free`, to `c12` or the end). The end returns, or tail-jumps to
`free` of the openings' block.
-/

namespace ProverAsm.Transcript.X64Tier.IntoProof

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.TranscriptTier ProverAsm.Statement.Transcript
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash
open ProverX64V3Clmul.Transcript.ProverStateIntoProof

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

@[expose] public section

sym_walk w10 := run code (jumpTable code) cuts c10.i c10.S
sym_walk w12 := run code (jumpTable code) cuts c12.i c12.S
sym_walk w12r := run code (jumpTable code) cuts c12r.i c12r.S

/-! ## The edges -/

/-- The proof's header copied to `out`. -/
abbrev lim10 : List (Nat × Nat × Nat) := [(2, 0, 24)]

/-- `c10`'s edge to `c12`: the openings' pointer and count, the first header. -/
def σ10 : List (Nat × Sym) := [(20, .load 1 272 8), (23, .load 1 280 8), (27, .load 1 272 8),
  (29, .bin .add .W64 (.load 1 272 8) (.lit 8))]

/-- `c12`'s edge to itself, the opening's block empty: the next header. -/
def σ12 : List (Nat × Sym) := [(23, .bin .sub .W64 (.var 23) (.lit 1)), (27, .ptr 4 24),
  (29, .bin .add .W64 (.lit 24) (.var 29))]

/-- `c12`'s call of `free`, back at `c12r`: R12 the header plus 8. -/
def σ12r : List (Nat × Sym) := [(28, .var 29)]

/-- `c12r`'s edge to `c12`: the next header. -/
def σr12 : List (Nat × Sym) := [(23, .bin .sub .W64 (.var 23) (.lit 1)),
  (27, .bin .add .W64 (.lit 16) (.var 28)), (29, .bin .add .W64 (.lit 24) (.var 28))]

theorem exit10 : exitOk fsz c10.toCut w10.S0 (.var 16) lim10 = true := by decide +kernel
theorem tail10 : tailOk fsz c10.toCut w10.S1 lim10 = true := by decide +kernel
theorem chk10_12 : edgeOk2 σ10 c10 c12 4 w10.S2 lim10 = true := by decide +kernel
theorem cov10_12 : (c10.dirty ++ lim10).all (covered σ10 [] c10 c12) = true := by decide +kernel
theorem exit12 : exitOk fsz c12.toCut w12.S0 (.var 16) [] = true := by decide +kernel
theorem tail12 : tailOk fsz c12.toCut w12.S1 [] = true := by decide +kernel
theorem chk12_12 : edgeOk2 σ12 c12 c12 4 w12.S2 [] = true := by decide +kernel
theorem cov12_12 : (c12.dirty ++ []).all (covered σ12 [] c12 c12) = true := by decide +kernel
theorem chk12_r : callOk2 σ12r [] [] c12 c12r 4 w12.S3 [(0, 0, 8)] [] [] = true := by decide +kernel
theorem cov12_r : (c12.dirty ++ [(0, 0, 8)] ++ []).all (covered σ12r [] c12 c12r) = true := by
  decide +kernel
theorem exitr : exitOk fsz c12r.toCut w12r.S0 (.var 16) [] = true := by decide +kernel
theorem tailr : tailOk fsz c12r.toCut w12r.S1 [] = true := by decide +kernel
theorem chkr_12 : edgeOk2 σr12 c12r c12 4 w12r.S2 [] = true := by decide +kernel
theorem covr_12 : (c12r.dirty ++ []).all (covered σr12 [] c12r c12) = true := by decide +kernel

/-- The proof's header copied to `out`, at each leaf of `c10`. -/
abbrev Copied (S : SState) : Prop :=
  (∀ i < 8, findWrite 2 (0 + i) S.mem = some (.load 1 240 8, i)) ∧
    (∀ i < 8, findWrite 2 (8 + i) S.mem = some (.load 1 248 8, i)) ∧
    ∀ i < 8, findWrite 2 (16 + i) S.mem = some (.load 1 256 8, i)

theorem cp10_0 : Copied w10.S0 := by decide +kernel
theorem cp10_1 : Copied w10.S1 := by decide +kernel
theorem cp10_2 : Copied w10.S2 := by decide +kernel
theorem wr10_0 : writesWithin w10.S0 lim10 = true := by decide +kernel
theorem wr10_1 : writesWithin w10.S1 lim10 = true := by decide +kernel
theorem wr10_2 : writesWithin w10.S2 lim10 = true := by decide +kernel
theorem r10_rdi : w10.S1.reg .rdi = some (.load 1 272 8) := by decide +kernel
theorem r12_rdi : w12.S1.reg .rdi = some (.var 20) := by decide +kernel
theorem r12r_rdi : w12r.S1.reg .rdi = some (.var 20) := by decide +kernel
theorem r12c_rdi : w12.S3.reg .rdi = some (.load 4 8 8) := by decide +kernel
theorem r12c_rsp : w12.S3.reg .rsp = some (.ptr 0 0) := by decide +kernel
theorem wr12 : writesWithin w12.S2 [] = true := by decide +kernel
theorem wr12_0 : writesWithin w12.S0 [] = true := by decide +kernel
theorem wr12c : writesWithin w12.S3 [(0, 0, 8)] = true := by decide +kernel
theorem wrr12 : writesWithin w12r.S2 [] = true := by decide +kernel

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {sponge : Sponge}
  {proof : List UInt8} {O : List (List UInt8)} {h : PsHeap} {m0 : MachineData}
  (hc : Ctx rt S σ0 sponge proof O h m0)

include hc

/-- `ps`'s last 24 bytes, the openings' `Vec`, as at the entry, at a cut whose writes are the frame,
the proof's header and `out`. -/
theorem Ctx.psTail_at {k : Nat} {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Out S σ0 h m0) (Hp S σ0 h m0) A P g st)
    (hrs : A.rs.take 3 = [(17, 88), (4, 288), (5, 24)])
    (hl : ∀ q ∈ A.dirty, (q.1 = 0 ∧ q.2.2 ≤ 88) ∨ (q.1 = 1 ∧ q.2.2 ≤ 264) ∨ (q.1 = 2 ∧ q.2.2 ≤ 24))
    {i : Nat} (hi : i < 24) :
    st.data.dmem.get? (reg m0 .rsi + BitVec.ofNat 64 (264 + i)) =
      m0.dmem.get? (reg m0 .rsi + BitVec.ofNat 64 (264 + i)) := by
  obtain ⟨h17, h4, h5⟩ := ghosts_of hA
  have hpn := hc.psNw
  unfold NoWrap at hpn
  simp only [psSize] at hpn
  have hon := hc.outNw
  unfold NoWrap at hon
  obtain ⟨f1, f2, f3⟩ := hc.frame_toNat
  have hps : InRange (reg m0 .rsi) psSize (reg m0 .rsi + BitVec.ofNat 64 (264 + i)) :=
    inRange_self_add _ (by simp only [psSize]; omega) (by omega)
  have ho : Ours S m0 (reg m0 .rsi + BitVec.ofNat 64 (264 + i)) := .inr (.inr hps)
  have e : (reg m0 .rsi + BitVec.ofNat 64 (264 + i)).toNat = (reg m0 .rsi).toNat + 264 + i := by
    rw [toNat_add_ofNat _ _ (by omega)]
    omega
  have hr : ∀ j, j < 3 → (A.envAt k g st.data).regions[j]? = (A.rs[j]?).map fun p => (g p.1, p.2) :=
    fun j _ => Cut.regions_get _ _ _
  have r0 : A.rs[0]? = some (17, 88) := by have := congrArg (·[0]?) hrs; simpa using this
  have r1 : A.rs[1]? = some (4, 288) := by have := congrArg (·[1]?) hrs; simpa using this
  have r2 : A.rs[2]? = some (5, 24) := by have := congrArg (·[2]?) hrs; simpa using this
  refine hA.frame _ ?_
  rintro (⟨q, hq, b, sz, hb, h1, h2⟩ | h1 | h1 | h1)
  · rcases hl q hq with ⟨e', hhi⟩ | ⟨e', hhi⟩ | ⟨e', hhi⟩
    · rw [e', hr 0 (by omega), r0] at hb
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, -⟩ := hb
      rw [h17, f1] at h1 h2
      exact (hc.frame_not_ps (show Frame m0 _ by
        unfold Frame; rw [inRange_iff (by rw [f1]; omega), f1]; omega)).1 hps
    · rw [e', hr 1 (by omega), r1] at hb
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, -⟩ := hb
      rw [h4, e] at h2
      omega
    · rw [e', hr 2 (by omega), r2] at hb
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, -⟩ := hb
      rw [h5] at h1 h2
      exact apart_not_both hc.outNw hc.psNw hc.aparts.2.2.2.1
        (by rw [inRange_iff hon]; simp only [vecSize]; omega) hps
  · rcases h1 with h1 | h1
    · exact hc.not_out_ours ho (hc.not_scratch (.inr (.inl hps))) h1
    · exact hc.ours_mapped ho h1
  · exact hc.not_out_ours ho (hc.not_scratch (.inr (.inl hps))) h1
  · exact hc.ours_mapped ho h1

/-- The return address's 8 bytes: nothing the function may change. -/
theorem Ctx.ret_slot {i : Nat} (hi : i < 8) : ¬PostR S σ0 h m0 (rspOf m0 + BitVec.ofNat 64 i) := by
  obtain ⟨f1, f2, f3⟩ := hc.frame_toNat
  obtain ⟨s1, s2⟩ := hc.stack_toNat
  have hst := hc.stack.1
  have e : (rspOf m0 + BitVec.ofNat 64 i).toNat = (rspOf m0).toNat + i := toNat_add_ofNat _ _ (by omega)
  have hfr : Frame m0 (rspOf m0 + BitVec.ofNat 64 i) := by
    unfold Frame
    rw [inRange_iff (by omega)]
    omega
  have ho := hc.frame_ours hfr
  have hsn := hc.stackNw
  unfold NoWrap at hsn
  rintro (h1 | h1 | (h1 | h1 | h1) | h1)
  · exact hc.ours_not_own ho h1
  · unfold scratch at h1
    rw [inRange_iff (by omega), s1, e] at h1
    omega
  · exact (hc.frame_not_ps hfr).2 h1
  · exact (hc.frame_not_ps hfr).1 h1
  · exact hc.ours_not_blocks ho h1
  · exact hc.ours_mapped ho h1

/-- With the return address in place and RSP at it, `ret` goes where it went at the entry. -/
theorem Ctx.ret_of {d : MachineData} (hso : SameOutside m0.dmem d.dmem (PostR S σ0 h m0))
    (hrsp : rspOf d = rspOf m0) : retOf d = retOf m0 := by
  obtain ⟨s1, s2⟩ := hc.stack_toNat
  have hst := hc.stack.1
  have hsn := hc.stackNw
  unfold NoWrap at hsn
  have hmap : Mapped m0.dmem (rspOf m0) 8 := fun i hi => by
    have e : rspOf m0 + BitVec.ofNat 64 i = rspOf m0 - BitVec.ofNat 64 (intoProofStack S) +
        BitVec.ofNat 64 (intoProofStack S + i) := by
      apply BitVec.eq_of_toNat_eq
      rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega), s1]
      omega
    rw [e]
    exact hc.stack.2.2 _ (by omega)
  rw [retOf_eq_word, retOf_eq_word, hrsp, word_congr hmap fun i hi => hso _ (hc.ret_slot hi)]

/-- An exit's frame: what the function wrote, among what it may change. -/
theorem Ctx.post_frame {A : Cut2} (hrs : A.rs.take 3 = [(17, 88), (4, 288), (5, 24)]) {k : Nat}
    {g : Nat → BitVec 64} {d d' : MachineData} (h17 : g 17 = rspOf m0 - BitVec.ofNat 64 80)
    (h4 : g 4 = reg m0 .rsi) (h5 : g 5 = reg m0 .rdi) {l : List (Nat × Nat × Nat)}
    (hl : ∀ q ∈ l, (q.1 = 0 ∧ q.2.2 ≤ 80) ∨ (q.1 = 1 ∧ q.2.2 ≤ 288) ∨ (q.1 = 2 ∧ q.2.2 ≤ 24))
    (hso : SameOutside m0.dmem d'.dmem
      (fun q => InLim (A.envAt k g d) l q ∨ Hp S σ0 h m0 g q ∨ Out S σ0 h m0 q ∨ Unm m0 q)) :
    SameOutside m0.dmem d'.dmem (PostR S σ0 h m0) :=
  hso.mono fun q hq => by
    rcases hq with h1 | h1 | h1 | h1
    · exact hc.inLim_post hrs h17 h4 h5 hl h1
    · exact hc.postR_of_hp h1
    · exact hc.postR_of_hp (.inl h1)
    · exact hc.postR_of_hp (.inr h1)

/-- An opening's header is in the openings' block. -/
theorem Ctx.hdr_open {c i : Nat} (hcN : c < O.length) (hi : i < 24) :
    InRegions (h.openings.block vecSize) (hdrAt h c + BitVec.ofNat 64 i) := by
  have hle := hc.psAt.2.2.1.2.2.2
  have hcap : h.openings.cap ≠ 0 := cap_ne_of_lt (n := c) (by omega)
  have hb : (h.openings.ptr, vecSize * h.openings.cap.toNat) ∈ h.blocks := by
    simp [PsHeap.blocks, block_eq hcap]
  have hnw := hc.blockNw hb
  unfold NoWrap at hnw
  simp only [vecSize] at hnw
  refine ⟨(h.openings.ptr, vecSize * h.openings.cap.toNat),
    by rw [block_eq hcap]; exact List.mem_singleton_self _, ?_⟩
  unfold hdrAt
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have h1 : 24 * c + i < 24 * h.openings.cap.toNat := by omega
  exact inRange_self_add _ (by simp only [vecSize]; exact h1) (by omega)

/-- An opening's header is data memory where the openings' block is as at the entry. -/
theorem Ctx.hdr_mapped {d : MachineData} (hra : RdA h m0 d) {c : Nat} (hcN : c < O.length) :
    ∀ i < 24, (d.dmem.get? (hdrAt h c + BitVec.ofNat 64 i)).isSome := fun i hi => by
  have hin := hc.hdr_open hcN hi
  rw [hra _ hin]
  have := (hc.open_bytes hin (i := 0)).1
  unfold OwnSrc Unm at this
  cases h0 : m0.dmem.get? (hdrAt h c + BitVec.ofNat 64 i) with
  | none => exact absurd (.inr (.inl (by rw [h0]; rfl))) this
  | some _ => rfl

/-- Where the function ends: it returns as its contract says, or stops. -/
abbrev Done (rt : Runtime) (S : Nat) (σ0 : RtState) (proof : List UInt8) (O : List (List UInt8))
    (h : PsHeap) (m0 : MachineData) (st : MachineState) : Prop :=
  (st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ IntoProofPost rt S σ0 proof O h m0 st.data) ∨
    AtStop st

/-- **From `c10`**: the proof moved to `out`, to the free loop's head, or, with no opening, the
end. -/
theorem Ctx.from10 (hF : FreeSpec rt S) {k : Nat} (hp : Placed code k) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k m0 fsz (Out S σ0 h m0) (Hp S σ0 h m0) c10 (F10 rt σ0 proof O h m0) g st) :
    Eventually (step1 Host.exe) (fun st' => Done rt S σ0 proof O h m0 st' ∨ ∃ g',
      At2 k m0 fsz (Out S σ0 h m0) (Hp S σ0 h m0) c12 (F12 rt σ0 proof O h m0) g' st' ∧
        μ O h 7 g' st'.data < μ O h 6 g st.data) st := by
  obtain ⟨hbase, hrd, σ', hpv, hH⟩ := hA.p
  obtain ⟨h17, h4, h5⟩ := ghosts_of hA
  obtain ⟨w264, w272, w280⟩ := hc.psTail (d := st.data.dmem) fun i hi =>
    hc.psTail_at hA rfl (by decide) hi
  have hb1E : (c10.envAt k g st.data).base 1 = reg m0 .rsi := (base1 (c := c10.toCut) rfl).trans h4
  have l264 : (c10.envAt k g st.data).load 1 264 8 = h.openings.cap := by
    rw [load_eq (v := h.openings.cap.toNat) (by rw [hb1E]; exact w264)]
    simp
  have l272 : (c10.envAt k g st.data).load 1 272 8 = h.openings.ptr := by
    rw [load_eq (v := h.openings.ptr.toNat) (by rw [hb1E]; exact w272)]
    simp
  have l280 : (c10.envAt k g st.data).load 1 280 8 = BitVec.ofNat 64 O.length :=
    load_eq (by rw [hb1E]; exact w280)
  obtain ⟨l240, l248, l256⟩ := hH.loads hb1E rfl
  have hcnt := hc.count_lt
  have hN64 : O.length < 2 ^ 64 := by omega
  have hdf : ∀ {S' : SState} {st' : MachineState}, Match (c10.envAt k g st.data) S' st'.data →
      st'.data.df = false := fun hm => hm.df.trans hbase.2.2
  -- the leaves copy the proof's header to `out`
  have hmove : ∀ {S' : SState} {st' : MachineState}, Match (c10.envAt k g st.data) S' st'.data →
      Copied S' → writesWithin S' lim10 = true →
      HeapAt rt σ0 h m0 [] st'.data.dmem (reg m0 .rdi) (proof ++ pushed O 0) σ' hpv ∧
        RdA h m0 st'.data := by
    intro S' st' hm hcp hwr
    have hso := hm.sameOutside_within hA.wf hwr
    have hk := hm.kept_ro hA.wf
    have hE2 : (c10.envAt k g st.data).regions[2]? = some (reg m0 .rdi, 24) := by rw [← h5]; rfl
    have hon := hc.outNw
    unfold NoWrap at hon
    have he : ∀ p, ¬Ours S m0 p → st'.data.dmem.get? p = st.data.dmem.get? p := fun p hn =>
      hso p fun h1 => hn (by
        obtain ⟨h2, h3⟩ := inLim_one hE2 h1
        exact .inr (.inl (by rw [inRange_iff hon]; simp only [vecSize]; omega)))
    have e240 : (Sym.load 1 240 8).eval (c10.envAt k g st.data) = hpv.cap := l240
    have e248 : (Sym.load 1 248 8).eval (c10.envAt k g st.data) = hpv.ptr := l248
    have e256 : (Sym.load 1 256 8).eval (c10.envAt k g st.data) =
        BitVec.ofNat 64 (proof ++ pushed O 0).length := l256
    have b0 := hm.bytesAt_write hE2 (o := 0) (n := 8) (by omega) hcp.1
    have b8 := hm.bytesAt_write hE2 (o := 8) (n := 8) (by omega) hcp.2.1
    have b16 := hm.bytesAt_write hE2 (o := 16) (n := 8) (by omega) hcp.2.2
    rw [e240] at b0
    rw [e248] at b8
    rw [e256] at b16
    have w0 := wordAt_of_bytes b0
    have w16 := wordAt_of_bytes b16
    rw [ofNat_toNat_of_le hH.vec.1.2.2.2] at w16
    rw [show reg m0 .rdi + BitVec.ofNat 64 0 = reg m0 .rdi by simp] at w0
    refine ⟨hH.move hk (fun p hp' => he p fun ho => ?_) ⟨w0, wordAt_of_bytes b8, w16,
      hH.vec.1.2.2.2⟩, fun p hp' => (he p (hc.open_bytes hp' (i := 0)).2.1).trans
        (hrd p (by obtain ⟨r, hr, hin⟩ := hp'; exact ⟨r, List.mem_append_left _ hr, hin⟩))⟩
    rcases hp' with h1 | h1
    · exact hc.ours_not_src (freed := []) (by simp) ho (hH.own p h1)
    · exact hH.not_block (hc.ours_not_src (freed := []) (by simp) ho) h1
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) w10 ⟨trivial, trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hcnd, hpc⟩ => ?_, fun st' ⟨hm, hcnd, hpc⟩ => ?_,
    fun st' ⟨hm, hcnd, hpc⟩ => ?_, trivial⟩
  · -- no opening, the openings' block empty: `ret`
    have hcap : h.openings.cap = 0 := by
      have := hcnd.1
      simp [SBool.eval, CmpOp.apply, Sym.eval] at this
      rwa [l264] at this
    have hN : O.length = 0 := by
      have := hcnd.2.1
      simp [SBool.eval, CmpOp.apply, Sym.eval] at this
      rw [l280] at this
      simp only [BinOp.apply, low_W64, ext_W64, BitVec.and_self] at this
      exact ofNat_eq_zero hN64 this
    obtain ⟨hpc', hrsp', hsv', hso'⟩ := hA.exit hm hpc exit10
    obtain ⟨hH2, -⟩ := hmove hm cp10_0 wr10_0
    refine .done _ (.inl (.inl ⟨hpc', hrsp', hc.end_ret hsv' (hc.post_frame rfl h17 h4 h5
      (by decide) hso') (by rw [hN]; exact hH2) hcap (hdf hm)⟩))
  · -- no opening: the tail jump to `free` of the openings' block
    have hcap : h.openings.cap ≠ 0 := by
      have := hcnd.1
      simp [SBool.eval, CmpOp.apply, Sym.eval] at this
      rwa [l264] at this
    have hN : O.length = 0 := by
      have := hcnd.2.1
      simp [SBool.eval, CmpOp.apply, Sym.eval] at this
      rw [l280] at this
      simp only [BinOp.apply, low_W64, ext_W64, BitVec.and_self] at this
      exact ofNat_eq_zero hN64 this
    obtain ⟨hrsp', hsv', hso'⟩ := At2.tail hA hm tail10
    have hso2 := hc.post_frame rfl h17 h4 h5 (by decide) hso'
    obtain ⟨hH2, -⟩ := hmove hm cp10_1 wr10_1
    exact (hc.end_free hF hpc hrsp' (hc.ret_of hso2 hrsp') hsv' hso2 (by rw [hN]; exact hH2)
      ((hm.regs .rdi _ r10_rdi).trans l272) hcap (hdf hm)).mono fun _ h => .inl h
  · -- the free loop's head, at the first opening
    have hN : O.length ≠ 0 := by
      have := hcnd.1
      simp [SBool.eval, CmpOp.apply, Sym.eval] at this
      rw [l280] at this
      simp only [BinOp.apply, low_W64, ext_W64, BitVec.and_self] at this
      exact fun h0 => this (by rw [h0])
    obtain ⟨hH2, hra⟩ := hmove hm cp10_2 wr10_2
    have g27 : gOf σ10 (c10.envAt k g st.data) 27 = hdrAt h 0 := by
      show (c10.envAt k g st.data).load 1 272 8 = _
      rw [l272]
      simp [hdrAt]
    have hk := hm.kept_ro hA.wf
    refine .done _ (.inr ⟨_, hA.next (B := c12) hm hpc (σ := σ10) (p := 4) (lim := lim10)
      chk10_12 (hc.fresh_hdr rfl (by decide) ⟨by decide, by decide⟩ h17 h4 h5 (by omega)
        (hc.hdr_mapped hra (by omega)) g27) (fun q hq => ?_) (fun q hq => by cases hq)
      (covered_cov (ex := []) (fun _ _ => rfl) cov10_12 fun _ h => h) ?_, ?_⟩)
    · simp only [c12, List.mem_singleton] at hq
      subst hq
      show BinOp.apply .add .W64 ((c10.envAt k g st.data).load 1 272 8) (BitVec.ofNat 64 8) =
        (c12.envAt k _ st'.data).base 4 + BitVec.ofInt 64 8
      rw [base4 rfl, g27, l272]
      simp [BinOp.apply, low_W64, ext_W64, hdrAt]
    · refine ⟨⟨hbase.1, l272, hdf hm⟩, hra, 0, by omega, ?_, g27, ?_, σ', hpv, hH2⟩
      · show (c10.envAt k g st.data).load 1 280 8 = _
        rw [l280]
        rfl
      · show BinOp.apply .add .W64 ((c10.envAt k g st.data).load 1 272 8) (BitVec.ofNat 64 8) = _
        rw [l272]
        simp [BinOp.apply, low_W64, ext_W64, hdrAt]
    · show μ O h 7 (gOf σ10 (c10.envAt k g st.data)) st'.data < μ O h 6 g st.data
      have e23 : (gOf σ10 (c10.envAt k g st.data) 23).toNat = O.length := by
        show ((c10.envAt k g st.data).load 1 280 8).toNat = _
        rw [l280, BitVec.toNat_ofNat]
        exact Nat.mod_eq_of_lt hN64
      simp only [μ]
      rw [e23]
      omega

end

end

end ProverAsm.Transcript.X64Tier.IntoProof
