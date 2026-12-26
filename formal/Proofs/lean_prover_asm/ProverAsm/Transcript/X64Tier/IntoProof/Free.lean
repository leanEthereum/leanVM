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
theorem wr12_1 : writesWithin w12.S1 [] = true := by decide +kernel
theorem wrr12_0 : writesWithin w12r.S0 [] = true := by decide +kernel
theorem wrr12_1 : writesWithin w12r.S1 [] = true := by decide +kernel

/-- The count down by one. -/
theorem ofNat_sub_one {n : Nat} (hn1 : 1 ≤ n) (hn : n < 2 ^ 64) :
    BinOp.apply .sub .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 1) = BitVec.ofNat 64 (n - 1) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  have hM : 1 < 2 ^ 64 := by decide
  generalize (2 : Nat) ^ 64 = M at hn hM ⊢
  rw [Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt hM, show M - 1 + n = (n - 1) + M by omega,
    Nat.add_mod_right]

theorem toNat_ofNat_of_lt {n : Nat} (hn : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]

theorem hdrAt_succ (h : PsHeap) (c : Nat) :
    hdrAt h (c + 1) = hdrAt h c + BitVec.ofNat 64 24 := by
  unfold hdrAt
  rw [show 24 * (c + 1) = 24 * c + 24 by omega, BitVec.ofNat_add, BitVec.add_assoc]

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {sponge : Sponge}
  {proof : List UInt8} {O : List (List UInt8)} {h : PsHeap} {m0 : MachineData}
  (hc : Ctx rt S σ0 sponge proof O h m0)

include hc

/-- `ps`'s last 24 bytes, the openings' `Vec`, as at the entry, at a cut whose writes are the frame,
the proof's header and `out`. -/
theorem Ctx.psTail_at {k : Nat} {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Out S σ0 h m0) (Hp S σ0 h m0) A P g st (rtRel (RtR σ0 h)))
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
    (hA : At2 k m0 fsz (Out S σ0 h m0) (Hp S σ0 h m0) c10 (F10 rt σ0 proof O h m0) g st (rtRel (RtR σ0 h))) :
    Eventually (step1 Host.exe) (fun st' => Done rt S σ0 proof O h m0 st' ∨ ∃ g',
      At2 k m0 fsz (Out S σ0 h m0) (Hp S σ0 h m0) c12 (F12 rt σ0 proof O h m0) g' st' (rtRel (RtR σ0 h)) ∧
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
    refine ⟨hH.move hk (fun p hp' => he p fun ho => ?_)
      (fun l hl i hi => he _ (hc.got_not_ours hl hi)) ⟨w0, wordAt_of_bytes b8, w16,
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
    refine .done _ (.inl (.inl ⟨hpc', hrsp', hc.end_ret hsv'.regs (hc.post_frame rfl h17 h4 h5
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
    exact (hc.end_free hF hpc hrsp' (hc.ret_of hso2 hrsp') hsv'.regs hso2 (by rw [hN]; exact hH2)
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

/-- **An opening's header's words**, where the openings' block is as at the entry. -/
theorem Ctx.hdr_words' {d : MachineData} (hra : RdA h m0 d) {c : Nat} (hcN : c < O.length) :
    wordOf d.dmem (hdrAt h c) 8 = (slotOf h c).cap.toNat ∧
      wordOf d.dmem (hdrAt h c + BitVec.ofNat 64 8) 8 = (slotPtr h c).toNat := by
  obtain ⟨⟨w0, w8, -, -⟩, -, -⟩ := hc.slot_vec hcN
  have e : ∀ o, o + 8 ≤ 24 → wordOf d.dmem (hdrAt h c + BitVec.ofNat 64 o) 8 =
      wordOf m0.dmem (hdrAt h c + BitVec.ofNat 64 o) 8 := fun o ho =>
    wordOf_congr fun i hi => by
      rw [add_off]
      exact hra _ (hc.hdr_open hcN (i := o + i) (by omega))
  refine ⟨?_, (e 8 (by omega)).trans w8.2⟩
  have := e 0 (by omega)
  simp only [BitVec.add_zero] at this
  exact this.trans w0.2

/-- **The end by `ret`, from a leaf that writes nothing**. -/
theorem Ctx.end_ret_leaf {k : Nat} {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st' : MachineState} {S' : SState}
    (hA : At2 k m0 fsz (Out S σ0 h m0) (Hp S σ0 h m0) A P g st (rtRel (RtR σ0 h)))
    (hrs : A.rs.take 3 = [(17, 88), (4, 288), (5, 24)])
    (hl : ∀ q ∈ A.dirty ++ [], (q.1 = 0 ∧ q.2.2 ≤ 80) ∨ (q.1 = 1 ∧ q.2.2 ≤ 288) ∨
      (q.1 = 2 ∧ q.2.2 ≤ 24))
    (hm : Match (A.envAt k g st.data) S' st'.data)
    (hpc : st'.pc = Int64.ofBitVec ((Sym.var 16).eval (A.envAt k g st.data)))
    (hex : exitOk fsz A.toCut S' (.var 16) [] = true) (hw : writesWithin S' [] = true)
    {σ' : RtState} {hp : VecHdr}
    (hH : HeapAt rt σ0 h m0 (freedTo h O.length) st.data.dmem (reg m0 .rdi) (proof ++ pushed O 0)
      σ' hp)
    (hcap : h.openings.cap = 0) (hdf : st.data.df = false) : Done rt S σ0 proof O h m0 st' := by
  obtain ⟨h17, h4, h5⟩ := ghosts_of hA
  obtain ⟨hpc', hrsp', hsv', hso'⟩ := hA.exit hm hpc hex
  have hs : SameOutside st.data.dmem st'.data.dmem (fun _ => False) := same_nil hm hA.wf hw
  exact .inl ⟨hpc', hrsp', hc.end_ret hsv'.regs (hc.post_frame hrs h17 h4 h5 hl hso')
    (hH.transport (hm.kept_ro hA.wf) (fun p _ => hs p id) fun _ _ _ _ => hs _ id) hcap (hm.df.trans hdf)⟩

/-- **The end by the tail jump to `free`, from a leaf that writes nothing**. -/
theorem Ctx.end_free_leaf (hF : FreeSpec rt S) {k : Nat} {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    {S' : SState} (hA : At2 k m0 fsz (Out S σ0 h m0) (Hp S σ0 h m0) A P g st (rtRel (RtR σ0 h)))
    (hrs : A.rs.take 3 = [(17, 88), (4, 288), (5, 24)])
    (hl : ∀ q ∈ A.dirty ++ [], (q.1 = 0 ∧ q.2.2 ≤ 80) ∨ (q.1 = 1 ∧ q.2.2 ≤ 288) ∨
      (q.1 = 2 ∧ q.2.2 ≤ 24))
    (hm : Match (A.envAt k g st.data) S' st'.data) (hpc : st'.pc = Kraken.label! "free")
    (htl : tailOk fsz A.toCut S' [] = true) (hw : writesWithin S' [] = true)
    (hrdi : reg st'.data .rdi = h.openings.ptr) {σ' : RtState} {hp : VecHdr}
    (hH : HeapAt rt σ0 h m0 (freedTo h O.length) st.data.dmem (reg m0 .rdi) (proof ++ pushed O 0)
      σ' hp)
    (hcap : h.openings.cap ≠ 0) (hdf : st.data.df = false) :
    Eventually (step1 Host.exe) (Done rt S σ0 proof O h m0) st' := by
  obtain ⟨h17, h4, h5⟩ := ghosts_of hA
  obtain ⟨hrsp', hsv', hso'⟩ := At2.tail hA hm htl
  have hso2 := hc.post_frame hrs h17 h4 h5 hl hso'
  have hs : SameOutside st.data.dmem st'.data.dmem (fun _ => False) := same_nil hm hA.wf hw
  exact hc.end_free hF hpc hrsp' (hc.ret_of hso2 hrsp') hsv'.regs hso2
    (hH.transport (hm.kept_ro hA.wf) (fun p _ => hs p id) fun _ _ _ _ => hs _ id) hrdi hcap (hm.df.trans hdf)

/-- The openings' `Vec` at a cut of the free loop: its capacity and count. -/
theorem Ctx.tail_loads {k : Nat} {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Out S σ0 h m0) (Hp S σ0 h m0) A P g st (rtRel (RtR σ0 h)))
    (hrs : A.rs.take 3 = [(17, 88), (4, 288), (5, 24)]) (hd : A.dirty = dirty2) :
    (A.envAt k g st.data).load 1 264 8 = h.openings.cap := by
  obtain ⟨-, h4, -⟩ := ghosts_of hA
  obtain ⟨w264, -, -⟩ := hc.psTail (d := st.data.dmem) fun i hi =>
    hc.psTail_at hA hrs (by rw [hd]; decide) hi
  have hb1E : (A.envAt k g st.data).base 1 = reg m0 .rsi :=
    (base1 (c := A.toCut) (by
      have := congrArg (List.take 2) hrs
      simpa [List.take_take] using this)).trans h4
  rw [load_eq (v := h.openings.cap.toNat) (by rw [hb1E]; exact w264)]
  simp

omit [Host] hc in
/-- A source of the heap, the freed blocks among the state's: the outer memory or not data
memory. -/
theorem src_out_f {freed : List Region} (hf : ∀ r ∈ freed, r ∈ h.blocks) {p : BitVec 64}
    (hs : OwnSrc σ0 h m0 freed p) : Out S σ0 h m0 p ∨ Unm m0 p := by
  rcases hs with h1 | h1 | ⟨r, hr, h1⟩ | ⟨r, hr, h1⟩
  · exact .inl (.inl h1)
  · exact .inr h1
  · exact .inl (.inr (.inr ⟨r, by simp [PsHeap.blocks, hr], h1⟩))
  · exact .inl (.inr (.inr ⟨r, hf r hr, h1⟩))

omit [Host] hc in
/-- The free loop's count less one, as a condition. -/
theorem count_cond [Kraken.Labels] {env : Env} {N i : Nat} (hi : i < N) (hN : N < 2 ^ 64)
    (h23 : env.vars 23 = BitVec.ofNat 64 (N - i)) :
    SBool.eval env (.cmp .eq .W64 (.bin .sub .W64 (.var 23) (.lit 1)) (.lit 0)) =
      (BitVec.ofNat 64 (N - i - 1) == 0) := by
  show (low .W64 (BinOp.apply .sub .W64 (env.vars 23) (BitVec.ofNat 64 1)) ==
    low .W64 (BitVec.ofNat 64 0)) = _
  rw [h23, ofNat_sub_one (by omega) (by omega)]
  simp [low_W64]

/-- **The call of `free`** from `c12`, the opening's block not empty: back at `c12r`, the block
freed. -/
theorem Ctx.free_leaf (hF : FreeSpec rt S) {k : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Out S σ0 h m0) (Hp S σ0 h m0) c12 (F12 rt σ0 proof O h m0) g st (rtRel (RtR σ0 h)))
    {st1 : MachineState} (hm : Match (c12.envAt k g st.data) w12.S3 st1.data)
    (hpc : Stop.Ok (c12.envAt k g st.data) k st1 (.call "free" 82))
    (hnz : ¬(c12.envAt k g st.data).load 4 0 8 = 0) :
    Eventually (step1 Host.exe) (fun st2 => ∃ g',
      At2 k m0 fsz (Out S σ0 h m0) (Hp S σ0 h m0) c12r (F12r rt σ0 proof O h m0) g' st2 (rtRel (RtR σ0 h)) ∧
        μ O h 8 g' st2.data < μ O h 7 g st.data) st1 := by
  obtain ⟨hbase, hra, i, hi, h23, h27, h29, σ', hpv, hH⟩ := hA.p
  obtain ⟨h17, h4, h5⟩ := ghosts_of hA
  obtain ⟨f1, f2, f3⟩ := hc.frame_toNat
  have hb4 : (c12.envAt k g st.data).base 4 = hdrAt h i := (base4 rfl).trans h27
  obtain ⟨wc, wp⟩ := hc.hdr_words' hra hi
  have l40 : (c12.envAt k g st.data).load 4 0 8 = (slotOf h i).cap := by
    rw [load_eq (v := (slotOf h i).cap.toNat) (by
      rw [hb4, show hdrAt h i + BitVec.ofNat 64 0 = hdrAt h i by simp]; exact wc)]
    simp
  have l48 : (c12.envAt k g st.data).load 4 8 8 = slotPtr h i := by
    rw [load_eq (v := (slotPtr h i).toNat) (by rw [hb4]; exact wp)]
    simp
  have hcapi : (slotOf h i).cap ≠ 0 := fun h0 => hnz (by rw [l40, h0])
  let x : Region := (slotPtr h i, 1 * (slotOf h i).cap.toNat)
  have hx : x ∈ (slotOf h i).block 1 := by
    rw [block_eq hcapi]
    exact List.mem_singleton_self _
  have hxB : x ∈ h.blocks := hc.slot_blocks hi hx
  have hpos := block_pos hx
  have hxnw := hc.blockNw hxB
  obtain ⟨hxp, hxf, hxo⟩ := hc.slot_fresh hi hx
  have hxS : x ∈ h.slots.flatMap (·.block 1) := by
    simp only [PsHeap.blocks, List.mem_append] at hxB
    rcases hxB with (h1 | h1) | h1
    · exact absurd h1 hxp
    · exact absurd h1 hxo
    · exact h1
  have hxb : ∀ p, InRange x.1 x.2 p → ¬Ours S m0 p ∧ ¬OwnSrc σ0 h m0 [] p := fun p hin =>
    have r := hc.rd_not_src ⟨x, List.mem_append_right _ hxS, hin⟩
    ⟨r.2.1, r.1⟩
  -- the call leaf writes the return address
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hs1 : SameOutside st.data.dmem st1.data.dmem (Frame m0) :=
    (hm.sameOutside_within hA.wf wr12c).mono fun a ha =>
      hc.frame_writes (c := c12) rfl h17 (by omega) ha
  have hH1 := hc.heap_frame freed_blocks hH (fun p hp' => .inr hp') hs1 hk1
  have hra1 := hc.rdA_frame hra hs1
  have rsp1 : rspOf st1.data = rspOf m0 - BitVec.ofNat 64 80 := by
    rw [show rspOf st1.data = _ from hm.regs .rsp _ r12c_rsp]
    show (c12.envAt k g st.data).base 0 + BitVec.ofInt 64 0 = _
    rw [show (c12.envAt k g st.data).base 0 = g 17 from rfl, h17]
    simp
  have rdi1 : reg st1.data .rdi = slotPtr h i := (hm.regs .rdi _ r12c_rdi).trans l48
  have hrS : rspOf st1.data - BitVec.ofNat 64 S = rspOf m0 - BitVec.ofNat 64 (intoProofStack S) := by
    rw [rsp1]
    exact hc.rsp_sub
  obtain ⟨hpre, -⟩ := hc.rtPre_of (o := 80) (le_refl _) rsp1 freed_blocks hH1
  have hlive : x ∈ σ'.live := (hH1.swap x).mpr (.inl ⟨((hc.slot_vec hi).2.1 x hx).1, fun hm' =>
    (List.mem_append.mp hm').elim hxp hxf⟩)
  have hPc : FreePre rt S σ' x.2 st1.data ∧ st1.data.df = false :=
    ⟨⟨hpre, .inr ⟨by rw [rdi1]; exact hlive, by rw [rdi1]; exact (hH1.apart.2.2 x hlive).1,
      by
        rw [rdi1]
        exact ⟨hxnw, fun j hj hs => (hxb _ (inRange_self_add _ hj (by
          have := hxnw; unfold NoWrap at this; omega))).1 (hc.scratchRet_ours (o := 80) (le_refl _) rsp1 hs)⟩⟩⟩, hm.df.trans hbase.2.2⟩
  have rcno : ∀ p, ¬OwnSrc σ0 h m0 (freedTo h i) p →
      ¬InRange (rspOf m0 - BitVec.ofNat 64 (intoProofStack S)) S p → ¬InRange x.1 x.2 p →
      ¬(σ'.own p ∨ scratch st1.data S p ∨ InRange x.1 x.2 p) := by
    rintro p h1 h2 h3 (h4 | h4 | h4)
    · exact h1 (hH1.own p h4)
    · unfold scratch at h4
      rw [hrS] at h4
      exact h2 h4
    · exact h3 h4
  refine (At2.call (σ := σ12r) (res := []) (resM := []) (p := 4) (lim := [(0, 0, 8)]) (clim := [])
    (cp := []) (Rc := fun a => σ'.own a ∨ scratch st1.data S a ∨ InRange x.1 x.2 a ∨
      (st1.data.dmem.get? a).isNone) (B := c12r) (H' := Hp S σ0 h m0) (P' := F12r rt σ0 proof O h m0) hA hm hpc
    (hF σ' x.2) hPc rfl chk12_r fun st2 hq => ?_).mono fun st2 h2 => ⟨_, h2, ?_⟩
  · obtain ⟨⟨σ'', hcase⟩, hdf2⟩ := hq
    rcases hcase with ⟨h0, -⟩ | ⟨-, hR, hl⟩
    · exact absurd (rdi1.symm.trans h0) (hc.nonNull x hxB)
    rw [rdi1] at hR hl
    refine ⟨CallEff.of_rt_free hR (hA.kept.trans hk1) (fun a h1 => src_rt freed_blocks (hH1.own a h1))
      (fun a h1 => .inl (Or.elim h1 .inl fun h2 => .inr (.inr h2)))
      (fun a h1 => by unfold scratch at h1; rw [hrS] at h1; exact .inl (.inr (.inl h1)))
      (fun a h1 => .inl (.inr ⟨x, hxB, h1⟩))
      (fun r b n hb j hj => hk1 _ (hA.wf.mapped r b n hb j hj)) (fun r b n hb j hj => ?_),
      (fun c hc' => by cases hc'), fresh2_none (by decide), (fun q hq => by cases hq),
      (fun q hq => by cases hq), fun a ha => ?_, ?_⟩
    · rcases regs5 (c := c12.toCut) rfl hb with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · have hfr : Frame m0 (g 17 + BitVec.ofNat 64 j) := by
          rw [h17]; exact inRange_self_add _ hj (by omega)
        have ho := hc.frame_ours hfr
        exact rcno _ (hc.ours_not_src freed_blocks ho) (hc.not_scratch (.inl hfr))
          fun hin => (hxb _ hin).1 ho
      · rw [h4]
        have ho : Ours S m0 (reg m0 .rsi + BitVec.ofNat 64 j) := ours_ps hj
        exact rcno _ (hc.ours_not_src freed_blocks ho)
          (hc.not_scratch (.inr (.inl (inRange_self_add _ hj (by omega))))) fun hin => (hxb _ hin).1 ho
      · rw [h5]
        have ho : Ours S m0 (reg m0 .rdi + BitVec.ofNat 64 j) := ours_out hj
        exact rcno _ (hc.ours_not_src freed_blocks ho)
          (hc.not_scratch (.inr (.inr (inRange_self_add _ hj (by omega))))) fun hin => (hxb _ hin).1 ho
      · rw [hbase.1]
        exact rcno _ (hc.got_not_src freed_blocks hj).1
          (fun h' => hc.got_not_out hj (.inr (.inl h')))
          fun hin => (hc.got_not_src (freed := []) (by simp) hj).2 ⟨x, hxB, hin⟩
      · rw [h27]
        obtain ⟨a1, a2, a3⟩ := hc.open_bytes (hc.hdr_open hi hj) (i := i)
        exact rcno _ a1 (fun h' => a2 (.inl (inRange_widen h' (by unfold intoProofStack; omega))))
          fun h' => a3 ⟨x, hxS, h'⟩
    · exact (covered_cov (ex := []) (gC_gok σ12r [] [] _ st2.data) cov12_r
        (H' := Hp S σ0 h m0 (gC σ12r [] [] (c12.envAt k g st.data) st2.data)) (fun _ h => h) a
        ha).elim .inl fun h => .inr (.inl h)
    · refine ⟨⟨hbase.1, hbase.2.1, hdf2⟩, fun p hp' => ?_, i, hi, h23, h29, σ'', hpv, ?_⟩
      · obtain ⟨a1, a2, a3⟩ := hc.open_bytes hp' (i := i)
        refine (hR.2.2.2.1 p ?_).trans (hra1 p hp')
        rintro (h1 | h1 | h1 | h1)
        · exact a1 (hH1.own p h1)
        · unfold scratch at h1
          rw [hrS] at h1
          exact a2 (.inl (inRange_widen h1 (by unfold intoProofStack; omega)))
        · exact a3 ⟨x, hxS, h1⟩
        · rw [hra1 p hp'] at h1
          exact a1 (.inr (.inl h1))
      · rw [freedTo_succ (by rw [hc.slots_len]; omega), block_eq hcapi]
        refine hH1.free hpos hR hl (fun hb => (hxb _ (inRange_self_add _ hpos
          (by unfold NoWrap at hxnw; omega))).2 (hH1.origin x hb 0 hpos)) fun p hp' => ?_
        rcases hp' with h1 | h1
        · have hon := hc.outNw
          obtain ⟨c, hcm, j, hj, rfl⟩ := inRegions_cases (bs := [(reg m0 .rdi, vecSize)])
            ⟨_, List.mem_singleton_self _, h1⟩
            (fun c hc' => by rw [List.mem_singleton] at hc'; subst hc'; exact hon)
          rw [List.mem_singleton] at hcm
          subst hcm
          have ho : Ours S m0 (reg m0 .rdi + BitVec.ofNat 64 j) := ours_out hj
          refine ⟨fun hs => ?_, fun hb => (hxb _ hb).1 ho,
            fun h2 => hc.ours_not_src freed_blocks ho (hH1.own _ h2), hH1.keep _ (hc.ours_not_src freed_blocks ho) (hc.outMapped j hj)⟩
          unfold scratch at hs
          rw [hrS] at hs
          exact hc.not_scratch (.inr (.inr (inRange_self_add _ hj (by simp only [vecSize] at hj; omega)))) hs
        · obtain ⟨c, hcm, j, hj, rfl⟩ := inRegions_cases h1 hH1.blockNw
          have hsrc := hH1.origin c hcm j hj
          have hno : ¬Ours S m0 (c.1 + BitVec.ofNat 64 j) := fun ho =>
            hc.ours_not_src (freed := []) (by simp) ho hsrc
          refine ⟨fun hs => ?_, fun hb => (hxb _ hb).2 hsrc, hH1.block_not_own h1,
            (hH1.vec.2.1 c hcm).2.1 j hj⟩
          unfold scratch at hs
          rw [hrS] at hs
          exact hno (.inl (inRange_widen hs (by unfold intoProofStack; omega)))
  · show 3 * (g 23).toNat + 1 < 3 * (g 23).toNat + 2
    omega

/-- **From `c12`**: the opening's block freed through `free` (to `c12r`), or skipped when empty, to
the next opening or the end. -/
theorem Ctx.from12 (hF : FreeSpec rt S) {k : Nat} (hp : Placed code k) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k m0 fsz (Out S σ0 h m0) (Hp S σ0 h m0) c12 (F12 rt σ0 proof O h m0) g st (rtRel (RtR σ0 h))) :
    Eventually (step1 Host.exe) (fun st' => Done rt S σ0 proof O h m0 st' ∨ ∃ g',
      (At2 k m0 fsz (Out S σ0 h m0) (Hp S σ0 h m0) c12 (F12 rt σ0 proof O h m0) g' st' (rtRel (RtR σ0 h)) ∧
        μ O h 7 g' st'.data < μ O h 7 g st.data) ∨
      (At2 k m0 fsz (Out S σ0 h m0) (Hp S σ0 h m0) c12r (F12r rt σ0 proof O h m0) g' st' (rtRel (RtR σ0 h)) ∧
        μ O h 8 g' st'.data < μ O h 7 g st.data)) st := by
  obtain ⟨hbase, hra, i, hi, h23, h27, h29, σ', hpv, hH⟩ := hA.p
  obtain ⟨h17, h4, h5⟩ := ghosts_of hA
  have l264 := hc.tail_loads hA rfl rfl
  have hcnt := hc.count_lt
  have hN64 : O.length < 2 ^ 64 := by omega
  have hb4 : (c12.envAt k g st.data).base 4 = hdrAt h i := (base4 rfl).trans h27
  obtain ⟨wc, -⟩ := hc.hdr_words' hra hi
  have l40 : (c12.envAt k g st.data).load 4 0 8 = (slotOf h i).cap := by
    rw [load_eq (v := (slotOf h i).cap.toNat) (by
      rw [hb4, show hdrAt h i + BitVec.ofNat 64 0 = hdrAt h i by simp]; exact wc)]
    simp
  have hcc := count_cond (env := c12.envAt k g st.data) hi hN64 h23
  have capv : SBool.eval (c12.envAt k g st.data) (.cmp .eq .W64 (.load 4 0 8) (.lit 0)) =
      ((slotOf h i).cap == 0) := by
    show (low .W64 ((c12.envAt k g st.data).load 4 0 8) == low .W64 (BitVec.ofNat 64 0)) = _
    rw [l40]
    simp [low_W64]
  have opv : SBool.eval (c12.envAt k g st.data) (.cmp .eq .W64 (.load 1 264 8) (.lit 0)) =
      (h.openings.cap == 0) := by
    show (low .W64 ((c12.envAt k g st.data).load 1 264 8) == low .W64 (BitVec.ofNat 64 0)) = _
    rw [l264]
    simp [low_W64]
  have hfr0 : (slotOf h i).cap = 0 → freedTo h (i + 1) = freedTo h i := fun h0 => by
    rw [freedTo_succ (by rw [hc.slots_len]; exact hi), block_nil h0, List.append_nil]
  have hlt : ∀ n, O.length - n < 2 ^ 64 := fun n => Nat.lt_of_le_of_lt (Nat.sub_le _ _) hN64
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) w12
    ⟨trivial, trivial, trivial, rfl, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hcnd, hpc⟩ => ?_, fun st' ⟨hm, hcnd, hpc⟩ => ?_,
    fun st' ⟨hm, hcnd, hpc⟩ => ?_, fun st1 ⟨hm, hcnd, hpc⟩ => ?_, trivial⟩
  · -- the last opening, its block and the openings' block empty: `ret`
    have hcap : h.openings.cap = 0 := beq_iff_eq.mp (opv.symm.trans hcnd.1)
    have hNi : O.length - i - 1 = 0 :=
      ofNat_eq_zero (hlt _ |>.trans_le' (Nat.sub_le _ _)) (beq_iff_eq.mp (hcc.symm.trans hcnd.2.1))
    have hci : (slotOf h i).cap = 0 := beq_iff_eq.mp (capv.symm.trans hcnd.2.2.1)
    have hH' : HeapAt rt σ0 h m0 (freedTo h O.length) st.data.dmem (reg m0 .rdi)
        (proof ++ pushed O 0) σ' hpv := by
      rw [show O.length = i + 1 by omega, hfr0 hci]
      exact hH
    exact .done _ (.inl (hc.end_ret_leaf hA rfl (by decide) hm hpc exit12 wr12_0 hH' hcap
      hbase.2.2))
  · -- the last opening, its block empty: the tail jump to `free` of the openings' block
    have hcap : h.openings.cap ≠ 0 := beq_eq_false_iff_ne.mp (opv.symm.trans hcnd.1)
    have hNi : O.length - i - 1 = 0 :=
      ofNat_eq_zero (hlt _ |>.trans_le' (Nat.sub_le _ _)) (beq_iff_eq.mp (hcc.symm.trans hcnd.2.1))
    have hci : (slotOf h i).cap = 0 := beq_iff_eq.mp (capv.symm.trans hcnd.2.2.1)
    have hH' : HeapAt rt σ0 h m0 (freedTo h O.length) st.data.dmem (reg m0 .rdi)
        (proof ++ pushed O 0) σ' hpv := by
      rw [show O.length = i + 1 by omega, hfr0 hci]
      exact hH
    exact (hc.end_free_leaf hF hA rfl (by decide) hm hpc tail12 wr12_1
      ((hm.regs .rdi _ r12_rdi).trans hbase.2.1) hH' hcap hbase.2.2).mono fun _ h => .inl h
  · -- the opening's block empty: the next opening
    have hNi : O.length - i - 1 ≠ 0 := fun h0 => by
      have := beq_eq_false_iff_ne.mp (hcc.symm.trans hcnd.1)
      rw [h0] at this
      exact this rfl
    have hci : (slotOf h i).cap = 0 := beq_iff_eq.mp (capv.symm.trans hcnd.2.1)
    have hi1 : i + 1 < O.length := by omega
    have hs : SameOutside st.data.dmem st'.data.dmem (fun _ => False) := same_nil hm hA.wf wr12
    have hra' : RdA h m0 st'.data := fun p hp' => (hs p id).trans (hra p hp')
    have hH' := hH.transport (hm.kept_ro hA.wf) (fun p _ => hs p id) fun _ _ _ _ => hs _ id
    have e23 : gOf σ12 (c12.envAt k g st.data) 23 = BitVec.ofNat 64 (O.length - (i + 1)) := by
      show BinOp.apply .sub .W64 (g 23) (BitVec.ofNat 64 1) = _
      rw [h23, ofNat_sub_one (by omega) (hlt _), show O.length - i - 1 = O.length - (i + 1) by omega]
    have e27 : gOf σ12 (c12.envAt k g st.data) 27 = hdrAt h (i + 1) := by
      show (c12.envAt k g st.data).base 4 + BitVec.ofInt 64 24 = _
      rw [hb4, hdrAt_succ]
      rfl
    have e29 : gOf σ12 (c12.envAt k g st.data) 29 = hdrAt h (i + 1) + 8#64 := by
      show BinOp.apply .add .W64 (BitVec.ofNat 64 24) (g 29) = _
      rw [h29, hdrAt_succ]
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [BitVec.add_comm (BitVec.ofNat 64 24), BitVec.add_assoc, BitVec.add_assoc,
        BitVec.add_comm 8#64]
    refine .done _ (.inr ⟨_, .inl ⟨hA.next (B := c12) hm hpc (σ := σ12) (p := 4) (lim := [])
      chk12_12 (hc.fresh_hdr rfl (by decide) ⟨by decide, by decide⟩ h17 h4 h5 hi1
        (hc.hdr_mapped hra' hi1) e27) (fun q hq => ?_) (fun q hq => by cases hq)
      (covered_cov (ex := []) (fun _ _ => rfl) cov12_12 fun _ h => h)
      ⟨⟨hbase.1, hbase.2.1, hm.df.trans hbase.2.2⟩, hra', i + 1, hi1, e23, e27, e29, σ', hpv,
        by rw [hfr0 hci]; exact hH'⟩, ?_⟩⟩)
    · simp only [c12, List.mem_singleton] at hq
      subst hq
      show gOf σ12 (c12.envAt k g st.data) 29 = (c12.envAt k _ st'.data).base 4 + BitVec.ofInt 64 8
      rw [base4 rfl, e27, e29]
      rfl
    · show 3 * (gOf σ12 (c12.envAt k g st.data) 23).toNat + 2 < 3 * (g 23).toNat + 2
      rw [e23, h23, toNat_ofNat_of_lt (hlt _), toNat_ofNat_of_lt (hlt _)]
      omega
  · -- the opening's block not empty: `free`
    have hnz : ¬(c12.envAt k g st.data).load 4 0 8 = 0 := fun h0 => by
      have := beq_eq_false_iff_ne.mp (capv.symm.trans hcnd.1)
      rw [l40] at h0
      exact this h0
    exact (hc.free_leaf hF hA hm hpc hnz).mono fun _ ⟨g', h1, h2⟩ => .inr ⟨g', .inr ⟨h1, h2⟩⟩

/-- **From `c12r`**: after `free`, to the next opening or the end. -/
theorem Ctx.from12r (hF : FreeSpec rt S) {k : Nat} (hp : Placed code k) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k m0 fsz (Out S σ0 h m0) (Hp S σ0 h m0) c12r (F12r rt σ0 proof O h m0) g st (rtRel (RtR σ0 h))) :
    Eventually (step1 Host.exe) (fun st' => Done rt S σ0 proof O h m0 st' ∨ ∃ g',
      At2 k m0 fsz (Out S σ0 h m0) (Hp S σ0 h m0) c12 (F12 rt σ0 proof O h m0) g' st' (rtRel (RtR σ0 h)) ∧
        μ O h 7 g' st'.data < μ O h 8 g st.data) st := by
  obtain ⟨hbase, hra, i, hi, h23, h28, σ', hpv, hH⟩ := hA.p
  obtain ⟨h17, h4, h5⟩ := ghosts_of hA
  have l264 := hc.tail_loads hA rfl rfl
  have hcnt := hc.count_lt
  have hN64 : O.length < 2 ^ 64 := by omega
  have hcc := count_cond (env := c12r.envAt k g st.data) hi hN64 h23
  have opv : SBool.eval (c12r.envAt k g st.data) (.cmp .eq .W64 (.load 1 264 8) (.lit 0)) =
      (h.openings.cap == 0) := by
    show (low .W64 ((c12r.envAt k g st.data).load 1 264 8) == low .W64 (BitVec.ofNat 64 0)) = _
    rw [l264]
    simp [low_W64]
  have hlt : ∀ n, O.length - n < 2 ^ 64 := fun n => Nat.lt_of_le_of_lt (Nat.sub_le _ _) hN64
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) w12r
    ⟨trivial, trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hcnd, hpc⟩ => ?_, fun st' ⟨hm, hcnd, hpc⟩ => ?_,
    fun st' ⟨hm, hcnd, hpc⟩ => ?_, trivial⟩
  · have hcap : h.openings.cap = 0 := beq_iff_eq.mp (opv.symm.trans hcnd.1)
    have hNi : O.length - i - 1 = 0 :=
      ofNat_eq_zero (hlt _ |>.trans_le' (Nat.sub_le _ _)) (beq_iff_eq.mp (hcc.symm.trans hcnd.2.1))
    have hH' : HeapAt rt σ0 h m0 (freedTo h O.length) st.data.dmem (reg m0 .rdi)
        (proof ++ pushed O 0) σ' hpv := by
      rw [show O.length = i + 1 by omega]
      exact hH
    exact .done _ (.inl (hc.end_ret_leaf hA rfl (by decide) hm hpc exitr wrr12_0 hH' hcap
      hbase.2.2))
  · have hcap : h.openings.cap ≠ 0 := beq_eq_false_iff_ne.mp (opv.symm.trans hcnd.1)
    have hNi : O.length - i - 1 = 0 :=
      ofNat_eq_zero (hlt _ |>.trans_le' (Nat.sub_le _ _)) (beq_iff_eq.mp (hcc.symm.trans hcnd.2.1))
    have hH' : HeapAt rt σ0 h m0 (freedTo h O.length) st.data.dmem (reg m0 .rdi)
        (proof ++ pushed O 0) σ' hpv := by
      rw [show O.length = i + 1 by omega]
      exact hH
    exact (hc.end_free_leaf hF hA rfl (by decide) hm hpc tailr wrr12_1
      ((hm.regs .rdi _ r12r_rdi).trans hbase.2.1) hH' hcap hbase.2.2).mono fun _ h => .inl h
  · have hNi : O.length - i - 1 ≠ 0 := fun h0 => by
      have := beq_eq_false_iff_ne.mp (hcc.symm.trans hcnd.1)
      rw [h0] at this
      exact this rfl
    have hi1 : i + 1 < O.length := by omega
    have hs : SameOutside st.data.dmem st'.data.dmem (fun _ => False) := same_nil hm hA.wf wrr12
    have hra' : RdA h m0 st'.data := fun p hp' => (hs p id).trans (hra p hp')
    have hH' := hH.transport (hm.kept_ro hA.wf) (fun p _ => hs p id) fun _ _ _ _ => hs _ id
    have e23 : gOf σr12 (c12r.envAt k g st.data) 23 = BitVec.ofNat 64 (O.length - (i + 1)) := by
      show BinOp.apply .sub .W64 (g 23) (BitVec.ofNat 64 1) = _
      rw [h23, ofNat_sub_one (by omega) (hlt _), show O.length - i - 1 = O.length - (i + 1) by omega]
    have e27 : gOf σr12 (c12r.envAt k g st.data) 27 = hdrAt h (i + 1) := by
      show BinOp.apply .add .W64 (BitVec.ofNat 64 16) (g 28) = _
      rw [h28, hdrAt_succ]
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [BitVec.add_comm, BitVec.add_assoc]
      rfl
    have e29 : gOf σr12 (c12r.envAt k g st.data) 29 = hdrAt h (i + 1) + 8#64 := by
      show BinOp.apply .add .W64 (BitVec.ofNat 64 24) (g 28) = _
      rw [h28, hdrAt_succ]
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [BitVec.add_comm (BitVec.ofNat 64 24), BitVec.add_assoc, BitVec.add_assoc,
        BitVec.add_comm 8#64]
    refine .done _ (.inr ⟨_, hA.next (B := c12) hm hpc (σ := σr12) (p := 4) (lim := [])
      chkr_12 (hc.fresh_hdr rfl (by decide) ⟨by decide, by decide⟩ h17 h4 h5 hi1
        (hc.hdr_mapped hra' hi1) e27) (fun q hq => ?_) (fun q hq => by cases hq)
      (covered_cov (ex := []) (fun _ _ => rfl) covr_12 fun _ h => h)
      ⟨⟨hbase.1, hbase.2.1, hm.df.trans hbase.2.2⟩, hra', i + 1, hi1, e23, e27, e29, σ', hpv, hH'⟩,
      ?_⟩)
    · simp only [c12, List.mem_singleton] at hq
      subst hq
      show gOf σr12 (c12r.envAt k g st.data) 29 =
        (c12.envAt k _ st'.data).base 4 + BitVec.ofInt 64 8
      rw [base4 rfl, e27, e29]
      rfl
    · show 3 * (gOf σr12 (c12r.envAt k g st.data) 23).toNat + 2 < 3 * (g 23).toNat + 1
      rw [e23, h23, toNat_ofNat_of_lt (hlt _), toNat_ofNat_of_lt (hlt _)]
      omega

end

end

end ProverAsm.Transcript.X64Tier.IntoProof
