module

public import ProverAsm.Transcript.X64Tier.IntoProof.Loop
public meta import ProverAsm.Transcript.X64Tier.IntoProof.Cuts
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.Transcript.ProverStateIntoProof

/-!
# `into_proof`: a byte appended

The steps that append an opening's byte to the proof: `Ctx.from6` (the byte read, to `c8` when
the proof has room, else the call of `do_reserve_and_handle`, back at `cr`), `Ctx.fromR` (after
the growth, to `c8`) and `Ctx.from8` (the byte written, back at the loop's head `c1`).
-/

namespace ProverAsm.Transcript.X64Tier.IntoProof

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.TranscriptTier ProverAsm.Statement.Transcript
open ProverAsm.Statement.RawVec
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash
open ProverX64V3Clmul.Transcript.ProverStateIntoProof

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

@[expose] public section

sym_walk w6 := run code (jumpTable code) cuts c6.i c6.S
sym_walk wr := run code (jumpTable code) cuts cr.i cr.S
sym_walk w8 := run code (jumpTable code) cuts c8.i c8.S

/-! ## The edges -/

/-- `c6`'s edge to `c8`: R14 past the byte, the proof's length, the byte, its address in the
proof's block. -/
def σ68 : List (Nat × Sym) := [(22, .ptr 4 1), (24, .load 1 256 8),
  (25, .un (.zext .W8) .W32 (.load 4 0 1)), (26, .bin .add .W64 (.load 1 248 8) (.load 1 256 8))]

/-- `c6`'s call of `do_reserve_and_handle`, back at `cr`: R14 past the byte, the proof's length,
the byte (saved at 15 of the frame). -/
def σ6r : List (Nat × Sym) := [(22, .ptr 4 1), (24, .load 1 256 8),
  (25, .un .trunc .W8 (.un (.zext .W8) .W32 (.load 4 0 1)))]

/-- `cr`'s edge to `c8`: the byte reloaded, its address in the new block. -/
def σr8 : List (Nat × Sym) := [(25, .un (.zext .W8) .W32 (.un (.bytes 0 1) .W64 (.var 25))),
  (26, .bin .add .W64 (.load 1 248 8) (.var 24))]

/-- The ranges `do_reserve_and_handle` writes besides its footprint: the proof's capacity and
pointer. -/
abbrev climR : List (Nat × Nat × Nat) := [(1, 240, 256)]

/-- The call leaf's writes: the return address and the byte at 15. -/
abbrev limR : List (Nat × Nat × Nat) := [(0, 0, 16)]

/-- `c8`'s writes: the proof's length and its byte. -/
abbrev lim8 : List (Nat × Nat × Nat) := [(1, 256, 264), (4, 0, 1)]

theorem wr6 : writesWithin w6.S0 [] = true := by decide +kernel
theorem chk6_8 : edgeOk2 σ68 c6 c8 4 w6.S0 [] = true := by decide +kernel
theorem cov6_8 : (c6.dirty ++ []).all (covered σ68 [] c6 c8) = true := by decide +kernel
theorem wr6r : writesWithin w6.S1 limR = true := by decide +kernel
theorem chk6_r : callOk2 σ6r [] [] c6 cr 4 w6.S1 limR climR [] = true := by decide +kernel
theorem cov6_r : (c6.dirty ++ limR ++ climR).all (covered σ6r [] c6 cr) = true := by decide +kernel
theorem wrr : writesWithin wr.S0 [] = true := by decide +kernel
theorem chkr_8 : edgeOk2 σr8 cr c8 4 wr.S0 [] = true := by decide +kernel
theorem covr_8 : (cr.dirty ++ []).all (covered σr8 [] cr c8) = true := by decide +kernel
theorem chk8_1 : edgeOk2 [] c8 c1 4 w8.S0 lim8 = true := by decide +kernel
theorem wr8 : writesWithin w8.S0 lim8 = true := by decide +kernel
theorem fw8_len : ∀ i < 8, findWrite 1 (256 + i) w8.S0.mem =
    some (.bin .add .W64 (.var 24) (.lit 1), i) := by decide +kernel
theorem fw8_byte : ∀ i < 1, findWrite 4 (0 + i) w8.S0.mem = some (.un .trunc .W8 (.var 25), i) := by
  decide +kernel
theorem cov8_1 : (c8.dirty ++ [(1, 256, 264)]).all (covered [] [] c8 c1) = true := by decide +kernel

/-! ## Bytes and words -/

/-- Byte `0` of a byte zero-extended. -/
theorem byteOf_zext (x : BitVec 64) : byteOf (UnOp.apply (.zext .W8) .W32 x) 0 = byteOf x 0 := by
  simp only [UnOp.apply, ext, low, byteOf_mod]
  congr 1
  simp only [Width.bits, BitVec.toNat_setWidth]
  omega

/-- Byte `0` of a value truncated to a byte. -/
theorem byteOf_trunc (x : BitVec 64) : byteOf (UnOp.apply .trunc .W8 x) 0 = byteOf x 0 := by
  simp only [UnOp.apply, ext, low, byteOf_mod]
  congr 1
  simp only [Width.bits, BitVec.toNat_setWidth]
  omega

/-- Byte `0` of the low byte. -/
theorem byteOf_bytes (x : BitVec 64) : byteOf (UnOp.apply (.bytes 0 1) .W64 x) 0 = byteOf x 0 := by
  simp only [UnOp.apply, Sym.bytesOf, byteOf_mod, BitVec.toNat_ofNat]
  congr 1
  simp only [Nat.mul_zero, Nat.pow_zero, Nat.div_one, Nat.mul_one]
  omega

/-- A one-byte load's byte `0`. -/
theorem byteOf_load1 [Kraken.Labels] {env : Env} {r : Nat} {b : UInt8}
    (h : env.mem0.get? (env.base r) = some b) : byteOf (env.load r 0 1) 0 = b := by
  rw [byteOf_load (by omega) (by omega)]
  simpa using congrArg (·.getD 0) h

theorem r6_rdi : w6.S1.reg .rdi = some (.ptr 1 240) := by decide +kernel
theorem r6_rsi : w6.S1.reg .rsi = some (.load 1 256 8) := by decide +kernel
theorem r6_rsp : w6.S1.reg .rsp = some (.ptr 0 0) := by decide +kernel

/-- RDX at the call, before the `cmove`: the opening's bytes left after the one read, plus one. -/
abbrev rdx6 : Sym := .bin .add .W64 (.bin .sub .W64 (.var 23) (.ptr 4 1)) (.lit 1)

theorem r6_rdx : w6.S1.reg .rdx =
    some (.ite (.cmp .eq .W64 rdx6 (.lit 0)) (.lit 18446744073709551615) rdx6) := by decide +kernel

/-- `x`, or `-1` where `x` is `0`: at least `1`. -/
theorem one_le_ite [Kraken.Labels] (env : Env) (e : Sym) :
    1 ≤ ((Sym.ite (.cmp .eq .W64 e (.lit 0)) (.lit 18446744073709551615) e).eval env).toNat := by
  simp only [Sym.eval, SBool.eval, CmpOp.apply, low_W64]
  split
  · decide
  · rename_i h0
    have hne : e.eval env ≠ 0 := fun h' => h0 (by simp [h'])
    rcases Nat.eq_zero_or_pos (e.eval env).toNat with h1 | h1
    · exact absurd (BitVec.eq_of_toNat_eq (by simpa using h1)) hne
    · exact h1

theorem inRange_widen {a p : BitVec 64} {n m : Nat} (h : InRange a n p) (hnm : n ≤ m) :
    InRange a m p := by
  unfold InRange at h ⊢
  omega

/-- A length below a word's value is its own value as a word. -/
theorem ofNat_toNat_of_le {n : Nat} {x : BitVec 64} (h : n ≤ x.toNat) :
    (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt h x.isLt)

/-- A byte of a one-range limit, as `toNat`. -/
theorem inLim_one [Kraken.Labels] {E : Env} {r lo hi : Nat} {b : BitVec 64} {sz : Nat}
    (hb : E.regions[r]? = some (b, sz)) {p : BitVec 64} (h : InLim E [(r, lo, hi)] p) :
    b.toNat + lo ≤ p.toNat ∧ p.toNat < b.toNat + hi := by
  obtain ⟨q, hq, b', sz', hb', h1, h2⟩ := h
  rw [List.mem_singleton] at hq
  subst hq
  rw [hb, Option.some.injEq, Prod.mk.injEq] at hb'
  obtain ⟨rfl, -⟩ := hb'
  exact ⟨h1, h2⟩

/-- **A word written little-endian**: its 8 bytes read back as its value. -/
theorem wordAt_of_bytes {d : DataMem} {a x : BitVec 64}
    (h : BytesAt d a ((List.range 8).map (byteOf x))) : WordAt d a 8 x.toNat := by
  refine wordAt_of_digits (by have := x.isLt; simpa using this) fun i hi => ?_
  have := h i (by simpa using hi)
  rw [this]
  simp only [List.getElem_map, List.getElem_range, byteOf]
  rw [Nat.pow_mul]

/-- The prefix of `j + 1` elements: the prefix of `j` and element `j`. -/
theorem take_succ_getD {l : List UInt8} {j : Nat} (hj : j < l.length) :
    l.take (j + 1) = l.take j ++ [l.getD j 0] := by
  rw [List.take_add_one, getD_of_lt _ hj, List.getElem?_eq_getElem hj]
  rfl

section
variable [Kraken.Labels] {rt : Runtime} {σ0 : RtState} {h : PsHeap} {m0 : MachineData} {freed : List Region}
  {d : DataMem} {a : BitVec 64} {bytes : List UInt8} {σ' : RtState} {hp : VecHdr}

/-- **The proof's header, loaded**: at an environment whose region 1 is `ps` and whose memory
holds the heap. -/
theorem HeapAt.loads {ps : BitVec 64} (hH : HeapAt rt σ0 h m0 freed d (ps + BitVec.ofNat 64 proofOff) bytes σ' hp)
    {env : Env} (hb : env.base 1 = ps) (hd : env.mem0 = d) :
    env.load 1 240 8 = hp.cap ∧ env.load 1 248 8 = hp.ptr ∧
      env.load 1 256 8 = BitVec.ofNat 64 bytes.length := by
  obtain ⟨⟨w0, w8, w16, -⟩, -, -⟩ := hH.vec
  have e : ∀ o, ps + BitVec.ofNat 64 (240 + o) = ps + BitVec.ofNat 64 proofOff + BitVec.ofNat 64 o :=
    fun o => (add_off _ _ _).symm
  refine ⟨?_, ?_, ?_⟩
  · rw [load_eq (v := hp.cap.toNat) (by rw [hb, hd, show (240 : Nat) = 240 + 0 from rfl, e]; simpa using w0.2)]
    simp
  · rw [load_eq (v := hp.ptr.toNat) (by rw [hb, hd, show (248 : Nat) = 240 + 8 from rfl, e]; exact w8.2)]
    simp
  · exact load_eq (by rw [hb, hd, show (256 : Nat) = 240 + 16 from rfl, e]; exact w16.2)

/-- A byte of the block: a source of the heap, data memory, not wrapping. -/
theorem HeapAt.byte (hH : HeapAt rt σ0 h m0 freed d a bytes σ' hp) {i : Nat}
    (hi : i < hp.cap.toNat) :
    OwnSrc σ0 h m0 [] (hp.ptr + BitVec.ofNat 64 i) ∧ (d.get? (hp.ptr + BitVec.ofNat 64 i)).isSome ∧
      NoWrap (hp.ptr + BitVec.ofNat 64 i) 1 := by
  have hb : (hp.ptr, 1 * hp.cap.toNat) ∈ hp.block 1 := by
    rw [block_eq (cap_ne_of_lt hi)]
    exact List.mem_singleton_self _
  have hnw := hH.blockNw _ hb
  unfold NoWrap at hnw
  simp only [Nat.one_mul] at hnw
  refine ⟨hH.origin _ hb i (by simpa using hi), (hH.vec.2.1 _ hb).2.1 i (by simpa using hi), ?_⟩
  unfold NoWrap
  rw [toNat_add_ofNat _ _ (by omega)]
  omega

end

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {sponge : Sponge}
  {proof : List UInt8} {O : List (List UInt8)} {h : PsHeap} {m0 : MachineData}
  (hc : Ctx rt S σ0 sponge proof O h m0)

include hc

omit [Host] hc in
/-- A source of the heap is the outer memory or was not data memory. -/
theorem src_out {p : BitVec 64} (hs : OwnSrc σ0 h m0 [] p) :
    Out S σ0 h m0 p ∨ m0.dmem.get? p = none := by
  rcases hs with h1 | h1 | ⟨r, hr, h1⟩ | ⟨r, hr, -⟩
  · exact .inl (.inl h1)
  · exact .inr (Option.isNone_iff_eq_none.mp h1)
  · exact .inl (.inr (.inr ⟨r, by simp [PsHeap.blocks, hr], h1⟩))
  · cases hr

omit [Host] hc in
/-- A source of the heap is the outer memory or was not data memory, as `Unm`. -/
theorem src_out' {p : BitVec 64} (hs : OwnSrc σ0 h m0 [] p) : Out S σ0 h m0 p ∨ Unm m0 p :=
  (src_out hs).imp id fun h0 => by unfold Unm; rw [h0]; rfl

/-- The callees' scratch stack below the frame. -/
theorem Ctx.rsp_sub : rspOf m0 - BitVec.ofNat 64 80 - BitVec.ofNat 64 S =
    rspOf m0 - BitVec.ofNat 64 (intoProofStack S) := by
  obtain ⟨f1, f2, -⟩ := hc.frame_toNat
  obtain ⟨s1, s2⟩ := hc.stack_toNat
  have hst := hc.stack.1
  have := (rspOf m0).isLt
  apply BitVec.eq_of_toNat_eq
  rw [s1, BitVec.toNat_sub, f1, BitVec.toNat_ofNat]
  omega

/-- The proof's capacity and pointer: in `ps`'s bytes 240 to 256. -/
theorem Ctx.hdr_inLim {E : Env} (hE : E.regions[1]? = some (reg m0 .rsi, 288)) {p : BitVec 64}
    (hp : InRange (reg m0 .rsi + BitVec.ofNat 64 proofOff) 16 p) : InLim E climR p := by
  have hnw := hc.psNw
  unfold NoWrap at hnw
  simp only [psSize] at hnw
  have e : (reg m0 .rsi + BitVec.ofNat 64 proofOff).toNat = (reg m0 .rsi).toNat + 240 :=
    toNat_add_ofNat _ _ (by simp only [proofOff]; omega)
  rw [inRange_iff (by rw [e]; omega), e] at hp
  exact ⟨(1, 240, 256), List.mem_singleton_self _, _, _, hE, by dsimp only; omega,
    by dsimp only; omega⟩

/-- **The `Vec`, the callee's stack and the block, apart**: `do_reserve_and_handle`'s
precondition. -/
theorem Ctx.disj_reserve {d : DataMem} {bytes : List UInt8} {σ' : RtState} {hp : VecHdr}
    (hH : HeapAt rt σ0 h m0 [] d (reg m0 .rsi + BitVec.ofNat 64 proofOff) bytes σ' hp) :
    Disjoint ((reg m0 .rsi + BitVec.ofNat 64 proofOff, 16) ::
      (rspOf m0 - BitVec.ofNat 64 (intoProofStack S), S + 8) :: hp.block 1) := by
  have hpn := hc.psNw
  have hsn := hc.stackNw
  have hsz : intoProofStack S = 80 + S := by unfold intoProofStack; omega
  obtain ⟨-, a2, -⟩ := hc.aparts
  unfold NoWrap at hpn hsn
  simp only [psSize] at hpn
  have e : (reg m0 .rsi + BitVec.ofNat 64 proofOff).toNat = (reg m0 .rsi).toNat + 240 :=
    toNat_add_ofNat _ _ (by simp only [proofOff]; omega)
  have hstk : ∀ j < S + 8, Ours S m0 (rspOf m0 - BitVec.ofNat 64 (intoProofStack S) + BitVec.ofNat 64 j) :=
    fun j hj => .inl (inRange_self_add _ (by omega) (by omega))
  have hhdr : ∀ i < 16, Ours S m0 (reg m0 .rsi + BitVec.ofNat 64 proofOff + BitVec.ofNat 64 i) :=
    fun i hi => by rw [add_off]; exact ours_ps (by simp only [proofOff, psSize] at hi ⊢; omega)
  have hblk : ∀ b ∈ hp.block 1, ∀ j < b.2, ¬Ours S m0 (b.1 + BitVec.ofNat 64 j) :=
    fun b hb j hj ho => hc.ours_not_src (freed := []) (by simp) ho (hH.origin b hb j hj)
  refine ⟨fun r hr => ?_, ?_⟩
  · simp only [List.mem_cons] at hr
    rcases hr with rfl | rfl | hr
    · unfold NoWrap; rw [e]; omega
    · unfold NoWrap; dsimp only; omega
    · exact hH.blockNw r hr
  · refine List.Pairwise.cons ?_ (List.Pairwise.cons ?_ ?_)
    · intro r hr
      simp only [List.mem_cons] at hr
      rcases hr with rfl | hr
      · dsimp only
        refine apart_by (fun p => InRange (reg m0 .rsi) psSize p) (by omega)
          (by omega) (fun i hi => hdr_in_ps (inRange_self_add _ (by omega) (by omega)))
          fun j hj hin => ?_
        exact apart_not_both hc.stackNw hc.psNw a2 (inRange_self_add _ (by omega) (by omega)) hin
      · exact apart_by (Ours S m0) (by omega) (block_pos hr) hhdr (hblk r hr)
    · exact fun r hr => apart_by (Ours S m0) (by omega) (block_pos hr) hstk (hblk r hr)
    · unfold VecHdr.block
      split <;> simp

/-- **Opening `c`'s byte `j`**, in memory that agrees with the entry's on the openings' blocks. -/
theorem Ctx.byte_at {d : MachineData} (hr : Rd h m0 d) {c j : Nat} (hcN : c < O.length)
    (hj : j < lenAt O c) :
    d.dmem.get? (slotPtr h c + BitVec.ofNat 64 j) = some ((O.getD c []).getD j 0) := by
  rw [hr _ (hc.byte_in hcN hj), slotPtr_eq, (hc.slot_vec hcN).2.2 j hj]
  have hj' : j < (O.getD c []).length := hj
  rw [getD_of_lt _ hj']
  rfl

/-- The proof's byte about to be written is new at the edge to a cut whose region 4 is it. -/
theorem Ctx.fresh_pbyte {B : Cut2} (hrs : B.rs = rs0 ++ [(26, 1)]) (hborn : 4 ∈ B.born)
    (hro : 3 ∈ B.ro) {g' : Nat → BitVec 64} {d : MachineData}
    (h17 : g' 17 = rspOf m0 - BitVec.ofNat 64 80) (h4 : g' 4 = reg m0 .rsi)
    (h5 : g' 5 = reg m0 .rdi) (h18 : g' 18 = gotAddr freeSym) {freed : List Region}
    {a : BitVec 64} {bytes : List UInt8} {σ' : RtState} {hp : VecHdr}
    (hH : HeapAt rt σ0 h m0 freed d.dmem a bytes σ' hp) (hi : bytes.length < hp.cap.toNat)
    (h26 : g' 26 = hp.ptr + BitVec.ofNat 64 bytes.length) :
    Fresh2 m0 d (Out S σ0 h m0) B g' 4 := by
  obtain ⟨hsrc, hmap, hnw⟩ := hH.byte hi
  have e0 : g' 26 + BitVec.ofNat 64 0 = hp.ptr + BitVec.ofNat 64 bytes.length := by
    rw [h26]; simp
  refine hc.fresh4 hrs hborn hro h17 h4 h5 (by omega) (fun i hi => ?_) (h26 ▸ hnw)
    (fun i hi => ?_) (fun _ => ?_) (fun i hi => ?_)
  · obtain rfl : i = 0 := by omega
    rw [e0]; exact hmap
  · obtain rfl : i = 0 := by omega
    rw [e0]
    exact fun ho => hc.ours_not_src (freed := []) (by simp) ho hsrc
  · refine apart_by (fun p => OwnSrc σ0 h m0 [] p) (by omega) (by omega) (fun i hi => ?_)
      fun j hj => h18 ▸ (hc.got_not_src (by simp) hj).1
    obtain rfl : i = 0 := by omega
    rw [e0]; exact hsrc
  · obtain rfl : i = 0 := by omega
    rw [e0]; exact src_out hsrc

end

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {sponge : Sponge}
  {proof : List UInt8} {O : List (List UInt8)} {h : PsHeap} {m0 : MachineData}
  (hc : Ctx rt S σ0 sponge proof O h m0)

include hc

/-- Where `c6`, `cr` and `c8` may go: a stop entry, or `cr` or `c8` at a smaller measure. -/
def To8 (rt : Runtime) (S : Nat) (σ0 : RtState) (proof : List UInt8) (O : List (List UInt8))
    (h : PsHeap) (m0 : MachineData) (k : Nat) (n : Nat) (st' : MachineState) : Prop :=
  AtStop st' ∨ ∃ g',
    (At2 k m0 fsz (Out S σ0 h m0) (Hp S σ0 h m0) cr (Fr rt σ0 proof O h m0) g' st' (rtRel (RtR σ0 h)) ∧
      μ O h 4 g' st'.data < n) ∨
    (At2 k m0 fsz (Out S σ0 h m0) (Hp S σ0 h m0) c8 (F8 rt σ0 proof O h m0) g' st' (rtRel (RtR σ0 h)) ∧
      μ O h 5 g' st'.data < n)

/-- **The call of `do_reserve_and_handle`** from `c6`: it stops, or grows the proof's block and
returns to `cr`. -/
theorem Ctx.reserve_leaf (hR : ReserveSpec rt S) {k : Nat} {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k m0 fsz (Out S σ0 h m0) (Hp S σ0 h m0) c6 (F6 rt σ0 proof O h m0) g st (rtRel (RtR σ0 h)))
    {st1 : MachineState} (hm : Match (c6.envAt k g st.data) w6.S1 st1.data)
    (hpc : Stop.Ok (c6.envAt k g st.data) k st1 (.call reserveSym 56)) :
    Eventually (step1 Host.exe) (To8 rt S σ0 proof O h m0 k (μ O h 3 g st.data)) st1 := by
  obtain ⟨hbase, hrd, c, j, hcN, hj, h21, h22, h23, σ', hpv, hH⟩ := hA.p
  obtain ⟨h17, h4, h5⟩ := ghosts_of hA
  obtain ⟨f1, f2, f3⟩ := hc.frame_toNat
  obtain ⟨b, -, hb1, -, hnw, hle, hnz⟩ := hc.slot_byte hcN hj
  have hlen : lenAt O c < 2 ^ 64 := by
    have : b.1.toNat ≠ 0 := fun h0 => hnz (BitVec.eq_of_toNat_eq (by simpa using h0))
    unfold NoWrap at hnw
    omega
  have hb1E : (c6.envAt k g st.data).base 1 = reg m0 .rsi := (base1 (c := c6.toCut) rfl).trans h4
  have hE1 : (c6.envAt k g st.data).regions[1]? = some (reg m0 .rsi, 288) := by rw [← h4]; rfl
  obtain ⟨-, -, l256⟩ := hH.loads hb1E rfl
  have hb4 : (c6.envAt k g st.data).base 4 = g 22 := base4 rfl
  have e25 : byteOf ((c6.envAt k g st.data).load 4 0 1) 0 = (O.getD c []).getD j 0 :=
    byteOf_load1 (by rw [hb4, h22]; exact hc.byte_at hrd hcN hj)
  have hcOf := hc.cOf_eq hcN.le h21
  have hjOf := hc.jOf_eq hcN.le h21 (by omega) h22
  have e22 : (Sym.ptr 4 1).eval (c6.envAt k g st.data) = slotPtr h c + BitVec.ofNat 64 (j + 1) := by
    show (c6.envAt k g st.data).base 4 + BitVec.ofInt 64 1 = _
    rw [hb4, h22, BitVec.add_assoc, show BitVec.ofInt 64 1 = BitVec.ofNat 64 1 by decide,
      ← BitVec.ofNat_add]
  -- the call leaf writes the frame only
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hs1 : SameOutside st.data.dmem st1.data.dmem (Frame m0) :=
    (hm.sameOutside_within hA.wf wr6r).mono fun a ha =>
      hc.frame_writes (c := c6) rfl h17 (by omega) ha
  have hH1 := hc.heap_frame (by simp) hH (fun p hp'' => .inl (hdr_in_ps hp'')) hs1 hk1
  have hrd1 := hc.rd_frame hrd hs1
  -- the registers at the call
  have rdi1 : reg st1.data .rdi = reg m0 .rsi + BitVec.ofNat 64 proofOff := by
    rw [show reg st1.data .rdi = _ from hm.regs .rdi _ r6_rdi]
    show (c6.envAt k g st.data).base 1 + BitVec.ofInt 64 240 = _
    rw [hb1E]
    rfl
  have rsp1 : rspOf st1.data = rspOf m0 - BitVec.ofNat 64 80 := by
    rw [show rspOf st1.data = _ from hm.regs .rsp _ r6_rsp]
    show (c6.envAt k g st.data).base 0 + BitVec.ofInt 64 0 = _
    rw [show (c6.envAt k g st.data).base 0 = g 17 from rfl, h17]
    simp
  have hrS : rspOf st1.data - BitVec.ofNat 64 S = rspOf m0 - BitVec.ofNat 64 (intoProofStack S) := by
    rw [rsp1]
    exact hc.rsp_sub
  have rsi1 : (reg st1.data .rsi).toNat = (proof ++ (pushed O (c + 1) ++ (O.getD c []).take j)).length := by
    rw [show reg st1.data .rsi = _ from hm.regs .rsi _ r6_rsi]
    show ((c6.envAt k g st.data).load 1 256 8).toNat = _
    rw [l256]
    exact ofNat_toNat_of_le (hH.vec.1.2.2.2.trans (le_refl _))
  have rdx1 : 1 ≤ (reg st1.data .rdx).toNat := by
    rw [show reg st1.data .rdx = _ from hm.regs .rdx _ r6_rdx]
    exact one_le_ite _ _
  -- `do_reserve_and_handle`'s precondition
  have hpre : ReservePreFor 1 1 false rt S σ' hpv st1.data := by
    refine ⟨hm.df.trans hbase.2.2, ⟨?_, hH1.inv, hH1.apart, fun p hp' ho => ?_, hH1.got,
      fun l hl i hi hin => hc.got_not_ours hl hi (.inl (inRange_widen
        (by unfold scratchRet at hin; rw [hrS] at hin; exact hin) (by unfold intoProofStack; omega)))⟩,
      ?_, ?_, hH1.vec.2.1, (fun h => nomatch h), ?_, fun p hp' => ?_, ?_⟩
    · obtain ⟨s1, s2⟩ := hc.stack_toNat
      obtain ⟨hst1, -, hmap⟩ := hc.stack
      refine ⟨by rw [rsp1, f1]; omega, by rw [rsp1, f1]; omega, fun i hi => ?_⟩
      rw [hrS]
      exact hH1.keep _ (hc.ours_not_src (freed := []) (by simp)
        (.inl (inRange_self_add _ (by unfold intoProofStack; omega) (by omega)))) (hmap i (by omega))
    · unfold scratchRet at hp'
      rw [hrS] at hp'
      exact hc.ours_not_src (freed := []) (by simp)
        (.inl (inRange_widen hp' (by unfold intoProofStack; omega))) (hH1.own p ho)
    · show RawVecAt st1.data.dmem (reg st1.data .rdi) hpv
      rw [rdi1]
      exact ⟨hH1.vec.1.1, hH1.vec.1.2.1⟩
    · rw [rsi1]
      exact hH1.vec.1.2.2.2
    · show Disjoint ((reg st1.data .rdi, 16) :: stackRegion st1.data S :: hpv.block 1)
      unfold stackRegion
      rw [rdi1, hrS]
      exact hc.disj_reserve hH1
    · obtain ⟨r, hr, hin⟩ := hp'
      rw [List.mem_singleton] at hr
      subst hr
      rw [rdi1] at hin
      exact fun ho => hc.ours_not_src (freed := []) (by simp)
        (.inr (.inr (hdr_in_ps (inRange_widen hin (by omega))))) (hH1.own p ho)
    · intro l hl i hi hin
      rw [rdi1] at hin
      exact hc.got_not_ours hl hi (.inr (.inr (hdr_in_ps (inRange_widen hin (by omega)))))
  -- what `do_reserve_and_handle` may change besides the proof's capacity and pointer
  let Rc : BitVec 64 → Prop := fun a => σ'.own a ∨ scratch st1.data S a ∨
    InRegions (hpv.block 1) a ∨ (st1.data.dmem.get? a).isNone
  have rcno : ∀ p, ¬OwnSrc σ0 h m0 [] p →
      ¬InRange (rspOf m0 - BitVec.ofNat 64 (intoProofStack S)) S p →
      (st1.data.dmem.get? p).isSome → ¬Rc p := by
    rintro p h1 h2 h3 (h4 | h4 | h4 | h4)
    · exact h1 (hH1.own p h4)
    · unfold scratch at h4
      rw [hrS] at h4
      exact h2 h4
    · exact hH1.not_block h1 h4
    · rw [Option.isNone_iff_eq_none.mp h4] at h3
      cases h3
  refine (At2.callS (Stp := AtStop) (σ := σ6r) (res := []) (resM := []) (p := 4) (lim := limR)
    (clim := climR) (cp := []) (Rc := Rc) (B := cr) (H' := Hp S σ0 h m0)
    (P' := Fr rt σ0 proof O h m0) hA hm hpc (hR σ' hpv) hpre rfl chk6_r
    fun st2 hq => ?_).mono fun st2 h2 => ?_
  · obtain ⟨σ'', hv', hRt, hraw, hroom, -, -, hbl, hby, hlive, hmv, hno, -, -, hdf2⟩ := hq
    rw [rdi1] at hRt hraw hno
    rw [rsi1] at hby hroom
    -- a byte of the openings' blocks: kept by the call
    have keep : ∀ p, InRegions (restBlocks h) p → st2.data.dmem.get? p = st1.data.dmem.get? p := by
      intro p hp'
      obtain ⟨hns, hno', -⟩ := hc.rd_not_src hp'
      refine hRt.2.2.2.1 p ?_
      rintro (h1 | h1 | (h1 | h1) | h1)
      · exact hns (hH1.own p h1)
      · unfold scratch at h1
        rw [hrS] at h1
        exact hno' (.inl (inRange_widen h1 (by unfold intoProofStack; omega)))
      · exact hno' (.inr (.inr (hdr_in_ps (inRange_widen h1 (by omega)))))
      · exact hH1.not_block hns h1
      · have := hc.rest_mapped hrd1 hp'
        rw [Option.isNone_iff_eq_none.mp h1] at this
        cases this
    -- the `Vec<u8>` in the block returned: its length word kept by the call
    have hv : BytesVecAt σ'' st2.data.dmem (reg m0 .rsi + BitVec.ofNat 64 proofOff) hv'
        (proof ++ (pushed O (c + 1) ++ (O.getD c []).take j)) := by
      refine bytesVecAt_of_grown hraw hbl hby hH1.vec.2.2
        (WordAt.of_agree hH1.vec.1.2.2.1 fun i hi => hRt.2.2.2.1 _ ?_) (by omega)
      have hpn := hc.psNw
      unfold NoWrap at hpn
      simp only [psSize] at hpn
      have e0 : (reg m0 .rsi + BitVec.ofNat 64 proofOff).toNat = (reg m0 .rsi).toNat + 240 :=
        toNat_add_ofNat _ _ (by simp only [proofOff]; omega)
      have ea : reg m0 .rsi + BitVec.ofNat 64 proofOff + 16#64 + BitVec.ofNat 64 i =
          reg m0 .rsi + BitVec.ofNat 64 (proofOff + 16 + i) := by
        rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, add_off, add_off, Nat.add_assoc]
      have hlt : proofOff + 16 + i < psSize := by simp only [proofOff, psSize]; omega
      have hin : InRange (reg m0 .rsi) psSize (reg m0 .rsi + BitVec.ofNat 64 (proofOff + 16 + i)) :=
        inRange_self_add _ hlt (by unfold psSize at hlt; omega)
      have ho : Ours S m0 (reg m0 .rsi + BitVec.ofNat 64 proofOff + 16#64 + BitVec.ofNat 64 i) := by
        rw [ea]
        exact .inr (.inr hin)
      rintro (h1 | h1 | (h1 | h1) | h1)
      · exact hc.ours_not_src (freed := []) (by simp) ho (hH1.own _ h1)
      · unfold scratch at h1
        rw [hrS, ea] at h1
        exact hc.not_scratch (.inr (.inl hin)) h1
      · have e1 : (reg m0 .rsi + BitVec.ofNat 64 (proofOff + 16 + i)).toNat =
            (reg m0 .rsi).toNat + (proofOff + 16 + i) :=
          toNat_add_ofNat _ _ (by unfold psSize at hlt; omega)
        rw [ea, inRange_iff (by rw [e0]; omega), e0, e1] at h1
        simp only [proofOff] at h1
        omega
      · exact hH1.not_block (hc.ours_not_src (freed := []) (by simp) ho) h1
      · have := hH1.keep _ (hc.ours_not_src (freed := []) (by simp) (.inr (.inr hin))) (hc.psMapped _ hlt)
        rw [ea] at h1
        rw [Option.isNone_iff_eq_none.mp h1] at this
        cases this
    have horig : ∀ p, InRegions (hpv.block 1) p → OwnSrc σ0 h m0 [] p := fun p h1 => by
      obtain ⟨b, hb, i, hi, rfl⟩ := inRegions_cases h1 hH1.blockNw
      exact hH1.origin b hb i hi
    have hsw : LiveSwap σ' σ'' (hpv.block 1) (hv'.block 1) := liveSwap_of_grown hH1.apart.2.1 hlive
    refine ⟨⟨hRt.2.2.2.1.mono fun a ha => ?_, fun a ha => ?_, fun r b n hb i hi => ?_,
      hRt.keepGive.map_rt (f := fun R a => Rc a ∧ (R a ∨ Unm m0 a)) fun a ha => ha.elim
        (fun h1 => ⟨.inl h1, src_rt (by simp) (hH1.own a h1)⟩) fun h1 => ⟨.inr (.inr (.inl h1)), src_rt (by simp) (horig a h1)⟩,
      hRt.regs⟩, (fun c hc' => by cases hc'), fresh2_none (by decide), (fun q hq => by cases hq),
      (fun q hq => by cases hq), fun a ha => ?_, ?_⟩
    · rcases ha with h1 | h1 | (h1 | h1) | h1
      · exact .inr (.inl (.inl h1))
      · exact .inr (.inl (.inr (.inl h1)))
      · exact .inl (hc.hdr_inLim hE1 h1)
      · exact .inr (.inl (.inr (.inr (.inl h1))))
      · exact .inr (.inl (.inr (.inr (.inr h1))))
    · rcases ha with h1 | h1 | h1 | h1
      · exact src_out' (hH1.own a h1)
      · unfold scratch at h1
        rw [hrS] at h1
        exact .inl (.inr (.inl h1))
      · exact src_out' (horig a h1)
      · exact src_out' (hH1.src h1)
    · have hmap1 : (st1.data.dmem.get? (b + BitVec.ofNat 64 i)).isSome :=
        hk1 _ (hA.wf.mapped r b n hb i hi)
      rcases regs5 (c := c6.toCut) rfl hb with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · have hfr : Frame m0 (g 17 + BitVec.ofNat 64 i) := by
          rw [h17]; exact inRange_self_add _ hi (by omega)
        exact rcno _ (hc.ours_not_src (by simp) (hc.frame_ours hfr)) (hc.not_scratch (.inl hfr))
          hmap1
      · rw [h4] at hmap1 ⊢
        exact rcno _ (hc.ours_not_src (by simp) (ours_ps hi))
          (hc.not_scratch (.inr (.inl (inRange_self_add _ hi (by omega))))) hmap1
      · rw [h5] at hmap1 ⊢
        exact rcno _ (hc.ours_not_src (by simp) (ours_out hi))
          (hc.not_scratch (.inr (.inr (inRange_self_add _ hi (by omega))))) hmap1
      · rw [hbase.1] at hmap1 ⊢
        exact rcno _ (hc.got_not_src (by simp) hi).1
          (fun h' => hc.got_not_out hi (.inr (.inl h'))) hmap1
      · obtain rfl : i = 0 := by omega
        have e0 : g 22 + BitVec.ofNat 64 0 = slotPtr h c + BitVec.ofNat 64 j := by rw [h22]; simp
        rw [e0] at hmap1 ⊢
        obtain ⟨hns, hno', -⟩ := hc.rd_not_src (hc.byte_in hcN hj)
        exact rcno _ hns (fun h' => hno' (.inl (inRange_widen h' (by unfold intoProofStack; omega))))
          hmap1
    · exact (covered_cov (ex := []) (gC_gok σ6r [] [] _ st2.data) cov6_r
        (H' := Hp S σ0 h m0 (gC σ6r [] [] (c6.envAt k g st.data) st2.data)) (fun _ h => h) a ha).elim
        .inl fun h => .inr (.inl h)
    · refine ⟨⟨hbase.1, hbase.2.1, hdf2⟩, fun p hp' => (keep p hp').trans (hrd1 p hp'), c, j, hcN,
        hj, h21, e22, h23, ?_, σ'', hv', HeapAt.reserve hc hH1 hRt hv hsw hmv hno,
        by omega, l256, trivial⟩
      show byteOf (UnOp.apply .trunc .W8
        (UnOp.apply (.zext .W8) .W32 ((c6.envAt k g st.data).load 4 0 1))) 0 = _
      rw [byteOf_trunc, byteOf_zext, e25]
  · rcases h2 with h2 | h2
    · refine .inr ⟨_, .inl ⟨h2, ?_⟩⟩
      show μ O h 4 (gC σ6r [] [] (c6.envAt k g st.data) st2.data) st2.data < μ O h 3 g st.data
      have e1 : cOf h (gC σ6r [] [] (c6.envAt k g st.data) st2.data) = c := hc.cOf_eq hcN.le h21
      have e2 : jOf h (gC σ6r [] [] (c6.envAt k g st.data) st2.data) = j + 1 :=
        hc.jOf_eq hcN.le h21 (by omega) e22
      simp only [μ]
      rw [e1, e2, hcOf, hjOf]
      omega
    · exact .inl h2

/-- **From `c6`**: to `c8` when the proof has room for the byte, else through the call of
`do_reserve_and_handle` to `cr`, or a stop. -/
theorem Ctx.from6 (hR : ReserveSpec rt S) {k : Nat} (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Out S σ0 h m0) (Hp S σ0 h m0) c6 (F6 rt σ0 proof O h m0) g st (rtRel (RtR σ0 h))) :
    Eventually (step1 Host.exe) (To8 rt S σ0 proof O h m0 k (μ O h 3 g st.data)) st := by
  obtain ⟨hbase, hrd, c, j, hcN, hj, h21, h22, h23, σ', hpv, hH⟩ := hA.p
  obtain ⟨h17, h4, h5⟩ := ghosts_of hA
  obtain ⟨b, -, hb1, -, hnw, hle, hnz⟩ := hc.slot_byte hcN hj
  have hlen : lenAt O c < 2 ^ 64 := by
    have : b.1.toNat ≠ 0 := fun h0 => hnz (BitVec.eq_of_toNat_eq (by simpa using h0))
    unfold NoWrap at hnw
    omega
  have hb1E : (c6.envAt k g st.data).base 1 = reg m0 .rsi := (base1 (c := c6.toCut) rfl).trans h4
  obtain ⟨l240, l248, l256⟩ := hH.loads hb1E rfl
  have hb4 : (c6.envAt k g st.data).base 4 = g 22 := base4 rfl
  have e25 : byteOf ((c6.envAt k g st.data).load 4 0 1) 0 = (O.getD c []).getD j 0 :=
    byteOf_load1 (by rw [hb4, h22]; exact hc.byte_at hrd hcN hj)
  have hcOf := hc.cOf_eq hcN.le h21
  have hjOf := hc.jOf_eq hcN.le h21 (by omega) h22
  have e22 : (Sym.ptr 4 1).eval (c6.envAt k g st.data) = slotPtr h c + BitVec.ofNat 64 (j + 1) := by
    show (c6.envAt k g st.data).base 4 + BitVec.ofInt 64 1 = _
    rw [hb4, h22, BitVec.add_assoc, show BitVec.ofInt 64 1 = BitVec.ofNat 64 1 by decide,
      ← BitVec.ofNat_add]
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) w6 ⟨trivial, rfl, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hcnd, hpc⟩ => ?_, fun st1 ⟨hm, _, hpc⟩ => hc.reserve_leaf hR hA hm hpc,
    trivial⟩
  -- room: the byte goes in the block
  have hne : ¬(c6.envAt k g st.data).load 1 256 8 = (c6.envAt k g st.data).load 1 240 8 := by
    have := hcnd.1
    simp only [SBool.eval, CmpOp.apply, Sym.eval] at this
    simpa using this
  rw [l240, l256] at hne
  have hroom : (proof ++ (pushed O (c + 1) ++ (O.getD c []).take j)).length < hpv.cap.toNat := by
    have hle' := hH.vec.1.2.2.2
    rcases Nat.lt_or_ge _ hpv.cap.toNat with h1 | h1
    · exact h1
    · exact absurd (by rw [show (proof ++ (pushed O (c + 1) ++ (O.getD c []).take j)).length =
        hpv.cap.toNat by omega]; simp) hne
  have hs : SameOutside st.data.dmem st'.data.dmem (Frame m0) := same_nil hm hA.wf wr6
  have hk := hm.kept_ro hA.wf
  have hH' := hc.heap_frame (by simp) hH (fun p hp'' => .inl (hdr_in_ps hp'')) hs hk
  have g26 : gOf σ68 (c6.envAt k g st.data) 26 =
      hpv.ptr + BitVec.ofNat 64 (proof ++ (pushed O (c + 1) ++ (O.getD c []).take j)).length := by
    show BinOp.apply .add .W64 ((c6.envAt k g st.data).load 1 248 8)
      ((c6.envAt k g st.data).load 1 256 8) = _
    simp only [BinOp.apply, low_W64, ext_W64, l248, l256]
  have hb1' : (c8.envAt k (gOf σ68 (c6.envAt k g st.data)) st'.data).base 1 = reg m0 .rsi :=
    (base1 (c := c8.toCut) rfl).trans h4
  obtain ⟨-, l248', -⟩ := hH'.loads hb1' rfl
  refine .done _ (.inr ⟨_, .inr ⟨hA.next (B := c8) hm hpc (σ := σ68) (p := 4) (lim := [])
    chk6_8 (hc.fresh_pbyte rfl (by decide) (by decide) h17 h4 h5 hbase.1 hH' hroom g26)
    (fun q hq => ?_) (fun q hq => by cases hq)
    (covered_cov (ex := []) (fun _ _ => rfl) cov6_8 fun _ h => h) ?_, ?_⟩⟩)
  · simp only [c8, List.mem_singleton] at hq
    subst hq
    show BinOp.apply .add .W64 ((c8.envAt k _ st'.data).load 1 248 8)
      ((c6.envAt k g st.data).load 1 256 8) = (c8.envAt k _ st'.data).base 4 + BitVec.ofInt 64 0
    rw [base4 rfl, g26, l248', l256]
    simp [BinOp.apply, low_W64, ext_W64]
  · refine ⟨⟨hbase.1, hbase.2.1, hm.df.trans hbase.2.2⟩, hc.rd_frame hrd hs, c, j, hcN, hj, h21,
      e22, h23, ?_, σ', hpv, hH', hroom, l256, ?_⟩
    · show byteOf (UnOp.apply (.zext .W8) .W32 ((c6.envAt k g st.data).load 4 0 1)) 0 = _
      rw [byteOf_zext, e25]
    · rw [g26]
      show _ = hpv.ptr + (c6.envAt k g st.data).load 1 256 8
      rw [l256]
  · show μ O h 5 (gOf σ68 (c6.envAt k g st.data)) st'.data < μ O h 3 g st.data
    have e1 : cOf h (gOf σ68 (c6.envAt k g st.data)) = c := hc.cOf_eq hcN.le h21
    have e2 : jOf h (gOf σ68 (c6.envAt k g st.data)) = j + 1 :=
      hc.jOf_eq hcN.le h21 (by omega) e22
    simp only [μ]
    rw [e1, e2, hcOf, hjOf]
    omega

/-- **From `cr`**: after the growth, to `c8`, the byte's address in the new block. -/
theorem Ctx.fromR {k : Nat} (hp : Placed code k) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Out S σ0 h m0) (Hp S σ0 h m0) cr (Fr rt σ0 proof O h m0) g st (rtRel (RtR σ0 h))) :
    Eventually (step1 Host.exe) (To8 rt S σ0 proof O h m0 k (μ O h 4 g st.data)) st := by
  obtain ⟨hbase, hrd, c, j, hcN, hj, h21, h22, h23, h25, σ', hpv, hH, hroom, h24, -⟩ := hA.p
  obtain ⟨h17, h4, h5⟩ := ghosts_of hA
  obtain ⟨b, -, hb1, -, hnw, hle, hnz⟩ := hc.slot_byte hcN hj
  have hlen : lenAt O c < 2 ^ 64 := by
    have : b.1.toNat ≠ 0 := fun h0 => hnz (BitVec.eq_of_toNat_eq (by simpa using h0))
    unfold NoWrap at hnw
    omega
  have hb1E : (cr.envAt k g st.data).base 1 = reg m0 .rsi := (base1 (c := cr.toCut) rfl).trans h4
  obtain ⟨-, l248, -⟩ := hH.loads hb1E rfl
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wr ⟨trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, _, hpc⟩ => ?_, trivial⟩
  have hs : SameOutside st.data.dmem st'.data.dmem (Frame m0) := same_nil hm hA.wf wrr
  have hk := hm.kept_ro hA.wf
  have hH' := hc.heap_frame (by simp) hH (fun p hp'' => .inl (hdr_in_ps hp'')) hs hk
  have g26 : gOf σr8 (cr.envAt k g st.data) 26 =
      hpv.ptr + BitVec.ofNat 64 (proof ++ (pushed O (c + 1) ++ (O.getD c []).take j)).length := by
    show BinOp.apply .add .W64 ((cr.envAt k g st.data).load 1 248 8) (g 24) = _
    simp only [BinOp.apply, low_W64, ext_W64, l248, h24]
  have hb1' : (c8.envAt k (gOf σr8 (cr.envAt k g st.data)) st'.data).base 1 = reg m0 .rsi :=
    (base1 (c := c8.toCut) rfl).trans h4
  obtain ⟨-, l248', -⟩ := hH'.loads hb1' rfl
  refine .done _ (.inr ⟨_, .inr ⟨hA.next (B := c8) hm hpc (σ := σr8) (p := 4) (lim := [])
    chkr_8 (hc.fresh_pbyte rfl (by decide) (by decide) h17 h4 h5 hbase.1 hH' hroom g26)
    (fun q hq => ?_) (fun q hq => by cases hq)
    (covered_cov (ex := []) (fun _ _ => rfl) covr_8 fun _ h => h) ?_, ?_⟩⟩)
  · simp only [c8, List.mem_singleton] at hq
    subst hq
    show BinOp.apply .add .W64 ((c8.envAt k _ st'.data).load 1 248 8) (g 24) =
      (c8.envAt k _ st'.data).base 4 + BitVec.ofInt 64 0
    rw [base4 rfl, g26, l248', h24]
    simp [BinOp.apply, low_W64, ext_W64]
  · refine ⟨⟨hbase.1, hbase.2.1, hm.df.trans hbase.2.2⟩, hc.rd_frame hrd hs, c, j, hcN, hj, h21,
      h22, h23, ?_, σ', hpv, hH', hroom, h24, ?_⟩
    · show byteOf (UnOp.apply (.zext .W8) .W32 (UnOp.apply (.bytes 0 1) .W64 (g 25))) 0 = _
      rw [byteOf_zext, byteOf_bytes, h25]
    · show _ = hpv.ptr + g 24
      rw [g26, h24]
  · show μ O h 5 (gOf σr8 (cr.envAt k g st.data)) st'.data < μ O h 4 g st.data
    have e1 : cOf h (gOf σr8 (cr.envAt k g st.data)) = c := hc.cOf_eq hcN.le h21
    have e2 : jOf h (gOf σr8 (cr.envAt k g st.data)) = j + 1 := hc.jOf_eq hcN.le h21 (by omega) h22
    have e1' : cOf h g = c := hc.cOf_eq hcN.le h21
    have e2' : jOf h g = j + 1 := hc.jOf_eq hcN.le h21 (by omega) h22
    simp only [μ]
    rw [e1, e2, e1', e2']
    omega

/-- **From `c8`**: the byte written and the proof's length increased, back at the loop's head. -/
theorem Ctx.from8 {k : Nat} (hp : Placed code k) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Out S σ0 h m0) (Hp S σ0 h m0) c8 (F8 rt σ0 proof O h m0) g st (rtRel (RtR σ0 h))) :
    Eventually (step1 Host.exe) (fun st' => ∃ g',
      At2 k m0 fsz (Out S σ0 h m0) (Hp S σ0 h m0) c1 (F1 rt σ0 proof O h m0) g' st' (rtRel (RtR σ0 h)) ∧
        μ O h 0 g' st'.data < μ O h 5 g st.data) st := by
  obtain ⟨hbase, hrd, c, j, hcN, hj, h21, h22, h23, h25, σ', hpv, hH, hroom, h24, h26⟩ := hA.p
  obtain ⟨h17, h4, h5⟩ := ghosts_of hA
  have hpn := hc.psNw
  unfold NoWrap at hpn
  simp only [psSize] at hpn
  have hE1 : (c8.envAt k g st.data).regions[1]? = some (reg m0 .rsi, 288) := by rw [← h4]; rfl
  have hE4 : (c8.envAt k g st.data).regions[4]? = some (g 26, 1) := rfl
  -- the proof's byte
  obtain ⟨hsrc, -, -⟩ := hH.byte hroom
  have e26 : g 26 = hpv.ptr +
      BitVec.ofNat 64 (proof ++ (pushed O (c + 1) ++ (O.getD c []).take j)).length := by
    rw [h26, h24]
  have hb26 : ¬Ours S m0 (g 26) := by
    rw [e26]
    exact fun ho => hc.ours_not_src (freed := []) (by simp) ho hsrc
  have hlenlt : (proof ++ (pushed O (c + 1) ++ (O.getD c []).take j)).length + 1 < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hroom) hpv.cap.isLt
  have hj' : j < (O.getD c []).length := hj
  -- what the walk writes: the length and the byte
  have hin8 : ∀ p, InLim (c8.envAt k g st.data) lim8 p →
      (InRange (reg m0 .rsi) psSize p ∧ ¬InRange (reg m0 .rsi + BitVec.ofNat 64 proofOff) 16 p) ∨
        p = g 26 := by
    intro p hp'
    rw [show lim8 = [(1, 256, 264)] ++ [(4, 0, 1)] from rfl, inLim_append] at hp'
    rcases hp' with hp' | hp'
    · obtain ⟨h1, h2⟩ := inLim_one hE1 hp'
      have e : (reg m0 .rsi + BitVec.ofNat 64 proofOff).toNat = (reg m0 .rsi).toNat + 240 :=
        toNat_add_ofNat _ _ (by simp only [proofOff]; omega)
      refine .inl ⟨by rw [inRange_iff (by omega)]; simp only [psSize]; omega, fun h3 => ?_⟩
      rw [inRange_iff (by rw [e]; omega), e] at h3
      omega
    · obtain ⟨h1, h2⟩ := inLim_one hE4 hp'
      exact .inr (BitVec.eq_of_toNat_eq (by omega))
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) w8 ⟨trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, _, hpc⟩ => ?_, trivial⟩
  have hso := hm.sameOutside_within hA.wf wr8
  have hk := hm.kept_ro hA.wf
  have hkeep : ∀ p, ¬InRange (reg m0 .rsi) psSize p → p ≠ g 26 →
      st'.data.dmem.get? p = st.data.dmem.get? p :=
    fun p h1 h2 => hso p fun h3 => (hin8 p h3).elim (fun h => h1 h.1) h2
  -- the bytes the walk wrote
  have hbyte : st'.data.dmem.get? (g 26) = some ((O.getD c []).getD j 0) := by
    have hb := hm.bytesAt_write (r := 4) (o := 0) (n := 1) (sz := 1) hE4 (le_refl _) fw8_byte 0
      (by simp)
    simp only [List.getElem_map, List.getElem_range, BitVec.add_zero] at hb
    rw [hb]
    show some (byteOf (UnOp.apply .trunc .W8 (g 25)) 0) = _
    rw [byteOf_trunc, h25]
  have hw : WordAt st'.data.dmem (reg m0 .rsi + BitVec.ofNat 64 proofOff + 16#64) 8
      ((proof ++ (pushed O (c + 1) ++ (O.getD c []).take j)) ++ [(O.getD c []).getD j 0]).length := by
    have hb := hm.bytesAt_write (r := 1) (o := 256) (n := 8) (sz := 288) hE1 (by omega) fw8_len
    have hv : (Sym.bin .add .W64 (.var 24) (.lit 1)).eval (c8.envAt k g st.data) =
        BitVec.ofNat 64 ((proof ++ (pushed O (c + 1) ++ (O.getD c []).take j)).length + 1) := by
      show BinOp.apply .add .W64 (g 24) (BitVec.ofNat 64 1) = _
      simp only [BinOp.apply, low_W64, ext_W64, h24, BitVec.ofNat_add]
    rw [hv] at hb
    have := wordAt_of_bytes hb
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlenlt] at this
    rw [List.length_append, List.length_singleton, BitVec.add_assoc]
    exact this
  have hpush := hH.push hroom hk (b := (O.getD c []).getD j 0) (by rw [← e26]; exact hbyte) hw
    (fun p hp' => by
      rcases hp' with h1 | h1 | ⟨h1, h2⟩
      · refine hkeep p (fun h3 => hc.ours_not_src (freed := []) (by simp) (.inr (.inr h3))
          (hH.own p h1)) fun h3 => ?_
        exact hH.block_not_own (by rw [h3, e26]; exact inBlock_of_lt hroom) h1
      · exact hso p fun h3 => (hin8 p h3).elim (fun h => h.2 h1) fun h => hb26 (by
          rw [← h]; exact .inr (.inr (hdr_in_ps (inRange_widen h1 (by omega)))))
      · refine hkeep p (fun h3 => ?_) fun h3 => h2 (h3.trans e26)
        exact hH.not_block (hc.ours_not_src (freed := []) (by simp) (.inr (.inr h3))) h1)
    (fun l hl i hi => hkeep _ (fun h3 => hc.got_not_ours hl hi (.inr (.inr h3))) fun h3 => by
      obtain ⟨b, hb, hin⟩ := inBlock_of_lt (hv := hpv) hroom
      exact hH.got.2.1 b (hH.blockLive b hb) l hl i hi (by rw [h3, e26]; exact hin))
  have hrd' : Rd h m0 st'.data := fun p hp' => by
    obtain ⟨hns, hno, -⟩ := hc.rd_not_src hp'
    rw [hkeep p (fun h3 => hno (.inr (.inr h3))) fun h3 => hns (by rw [h3, e26]; exact hsrc)]
    exact hrd p hp'
  refine .done _ ⟨_, hA.next (B := c1) hm hpc (σ := []) (p := 4) (lim := lim8) chk8_1
    (fresh2_none (by decide)) (fun q hq => by cases hq) (fun q hq => by cases hq)
    (fun a ha => ?_) ?_, ?_⟩
  · rcases ha with ha | ha
    · rw [show c8.dirty ++ lim8 = (c8.dirty ++ [(1, 256, 264)]) ++ [(4, 0, 1)] from rfl,
        inLim_append] at ha
      rcases ha with ha | ha
      · exact covered_cov (ex := []) (fun _ _ => rfl) cov8_1 (H := fun _ => False)
          (H' := Hp S σ0 h m0 g) (fun _ h => h.elim) a (.inl ha)
      · obtain ⟨h1, h2⟩ := inLim_one hE4 ha
        have e : a = g 26 := BitVec.eq_of_toNat_eq (by omega)
        rw [e, e26]
        exact .inr (src_out' hsrc)
    · exact .inr ha
  · refine ⟨⟨hbase.1, hbase.2.1, hm.df.trans hbase.2.2⟩, hrd', c, hcN.le, h21,
      .inr ⟨hcN, j + 1, by omega, by omega, h22, h23, σ', hpv, ?_⟩⟩
    rw [take_succ_getD hj']
    simp only [List.append_assoc] at hpush ⊢
    exact hpush
  · show μ O h 0 g st'.data < μ O h 5 g st.data
    simp only [μ]
    omega

end

end

end ProverAsm.Transcript.X64Tier.IntoProof
