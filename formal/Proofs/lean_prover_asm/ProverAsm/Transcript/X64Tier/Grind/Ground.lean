module

public import ProverAsm.Transcript.X64Tier.Grind.Nonce
public meta import Elf.X64.Sym.Cfg.Call2
public meta import ProverAsm.Transcript.X64Tier.Grind.Cuts
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.Transcript.ProverStateGrind

/-!
# `grind`'s ground challenge and the proof's room

From `ground` (418) the walk keeps the last `duplex`'s challenge (at the frame's offset 40) as the
state's ground, tag `1` (`groundW`): the state is the sponge `absorbNonce` leaves (`sF`,
`fsAt_ground`). Then the proof's room is tested: with 24 bytes free the walk reaches `push` (428),
the 24 bytes after the proof's in its old block (`ground_room`); else `do_reserve_and_handle`.

`Mid` is the run at `push`: the runtime and the pool after calls that dispatch, the proof's old block
among the blocks they may hand back, the proof's `Vec` at `pv` with room for the nonce.
-/

namespace ProverAsm.Transcript.X64Tier.Grind

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement ProverAsm.Statement.Transcript ProverAsm.Statement.TranscriptTier
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open NativeRustcX64.Hasher NativeProver.Transcript
open ProverAsm.Statement.Commit.X64 (DispatchRt)
open ProverX64V3Clmul.Transcript.ProverStateGrind (code)
open ProverAsm.Commit.X64 (Apart.symm Apart.sub InRange.exists)

set_option Elab.async false

sym_walk wGround := run code (jumpTable code) cuts ground.i ground.S

@[expose] public section

/-! ## The ground challenge -/

/-- The ground walk's write at byte `j` of the state: the tag `1`, the challenge's limbs from the
frame's offset 40. -/
def groundW (j : Nat) : Option (Sym × Nat) :=
  if j < 8 then some (.lit 1, j)
  else if j < 16 then some (.load 0 40 8, j - 8)
  else if j < 24 then some (.load 0 48 8, j - 16)
  else if j < 32 then some (.load 0 56 8, j - 24)
  else none

section
open NativeRustc LeanVM.Protocol.KeccakHash NativeRustcProverX64.Transcript
open NativeRustcProverX64.Transcript.Observe

/-- **The state after the ground's store**: the walk wrote `groundW` over the state at region 1;
its ground is the challenge `y` at region 0's offset 40. -/
theorem fsAt_ground [Kraken.Labels] {env : Env} {S : SState} {d : MachineData} (hm : Match env S d)
    {b : BitVec 64} {sz : Nat} (hb : env.regions[1]? = some (b, sz)) (hsz : 240 ≤ sz) {s : Sponge}
    (hfs : FsAt env.mem0 b s) (hfw : ∀ j < 240, findWrite 1 j S.mem = groundW j) {y : E}
    (hy : BytesAt env.mem0 (env.base 0 + BitVec.ofNat 64 40) y.toBytes) :
    FsAt d.dmem b { s with ground := some y } := by
  obtain ⟨B, ⟨hle, spare, hsp, rfl⟩, hat⟩ := hfs
  have hyl : y.toBytes.length = 24 := length_toBytes y
  have hG : (groundBytes s.ground spare).length = 32 := length_groundBytes _ hsp
  have hL := length_lanesBytes (duplexInput s)
  have hW := length_wordBytes s.pending.length.toUInt64
  have hdi : duplexInput { s with ground := some y } = duplexInput s := rfl
  refine ⟨_, ⟨hle, spare, hsp, rfl⟩, fun j hj => ?_⟩
  have hv : ∀ (L : List UInt8) (h : j < L.length), L[j] = L.getD j 0 := fun L h => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; rfl
  have hGy : (groundBytes (some y) spare).length = 32 := length_groundBytes _ hsp
  simp only [hdi, List.length_append, hGy, hL, hW] at hj
  unfold lanesSize at hj
  rw [hm.mem 1 b sz hb j (by omega), memByte, hfw j (by omega),
    hv _ (by simp only [hdi, List.length_append, hGy, hL, hW]; unfold lanesSize; omega), hdi]
  have hmid : ∀ o, o < 3 → 8 + 8 * o ≤ j → j < 16 + 8 * o →
      some (Sym.byteOf ((Sym.load 0 (40 + 8 * o) 8).eval env) (j - (8 + 8 * o))) =
        some ((groundBytes (some y) spare ++ lanesBytes (duplexInput s) ++
          wordBytes s.pending.length.toUInt64).getD j 0) := fun o ho h1 h2 => by
    rw [List.append_assoc, List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [hGy]; omega),
      ← List.getD_eq_getElem?_getD]
    simp only [Sym.eval]
    rw [byteOf_load (by omega) (by decide), show 40 + 8 * o + (j - (8 + 8 * o)) = 40 + (j - 8) by omega,
      ← addr_add, hy (j - 8) (by rw [hyl]; omega)]
    simp only [Option.getD_some, groundBytes]
    rw [getD_append_right' _ _ (by rw [length_wordBytes]; omega), length_wordBytes,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hyl]; omega)]
    rfl
  dsimp only
  unfold groundW
  split_ifs with h1 h2 h3 h4
  · simp only [groundBytes, List.append_assoc]
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [length_wordBytes]; exact h1),
      ← List.getD_eq_getElem?_getD, getD_wordBytes _ h1]
    rfl
  · exact hmid 0 (by decide) (by omega) (by omega)
  · exact (by simpa using hmid 1 (by decide) (by omega) (by omega))
  · exact (by simpa using hmid 2 (by decide) (by omega) (by omega))
  · simp only
    rw [hat j (by simp only [List.length_append, hG, hL, hW]; unfold lanesSize; omega),
      hv _ (by simp only [List.length_append, hG, hL, hW]; unfold lanesSize; omega),
      List.append_assoc, List.append_assoc,
      getD_append_right' (groundBytes s.ground spare) _ (by rw [hG]; omega),
      getD_append_right' (groundBytes (some y) spare) _ (by rw [hGy]; omega), hG, hGy]

end

/-- The sponge `grind` leaves on a hit with the nonce `x`: `x` bound (`absorbNonce`). -/
def sF (c : Call) (x : UInt64) : Sponge :=
  (Id.run (absorbNonce (m := Id) keccakF1600 c.sponge (LeanVM.Prover.nonceOf x.toNat))).2

/-- `absorbNonce` is the absorb, the `duplex`, the challenge kept as the ground. -/
theorem sF_eq (c : Call) (x : UInt64) :
    sF c x = { duplexed (Id.run (absorb (m := Id) keccakF1600 c.sponge
        (LeanVM.Prover.nonceOf x.toNat) dsPowNonce)) with
      ground := some (challengeOf (duplexed (Id.run (absorb (m := Id) keccakF1600 c.sponge
        (LeanVM.Prover.nonceOf x.toNat) dsPowNonce))).state) } := rfl

/-! ## The run at `push` -/

/-- **At `push`**, the nonce `x` found: the direction flag clear, `IN_TASK` clear, the search's nonce
`x`; the runtime at `σ'` and the pool after calls that dispatch, the proof's old block among the
blocks they may hand back (`DispatchRt`); the state `sF`; the proof's `Vec` at `pv` holding the
proof with 24 bytes free, its block live, the old one or one handed out (`MovedD`), apart from the
stack, the state and the openings' blocks; the state none of the runtime's; the openings' header as at the entry; the proof's block none of
the bytes `PoolReady` reads and not `IN_TASK`. -/
structure Mid [Kraken.Labels] (c : Call) (x : UInt64) (σ' : RtState) (pv : VecHdr)
    (lines' : Nat → BitVec 64 × Nat) (d : MachineData) : Prop where
  df : d.df = false
  it : WordAt d.dmem c.it 1 0
  found : grindFound c.sponge = some (LeanVM.Prover.nonceOf x.toNat)
  rt : DispatchRt c.rt c.σ σ' c.p c.wp c.cell c.T c.sc c.old lines' c.m0 d
  fs : FsAt d.dmem c.ps (sF c x)
  vec : BytesVecAt σ' d.dmem (c.ps + BitVec.ofNat 64 proofOff) pv c.proof
  room : c.proof.length + scalarSize ≤ pv.cap.toNat
  moved : MovedD c.n c.σ σ' c.T c.sc.lines c.m0 d c.old (pv.block 1)
  disj : Disjoint ((c.ps, psSize) :: { c.h with proof := pv }.blocks)
  stkApart : ∀ b ∈ pv.block 1, Apart c.stk.1 c.stk.2 b.1 b.2
  psNO : NotOwned σ' [(c.ps, psSize)]
  hdrO : ∀ i, openingsOff ≤ i → i < psSize →
    d.dmem.get? (c.ps + BitVec.ofNat 64 i) = c.m0.dmem.get? (c.ps + BitVec.ofNat 64 i)
  blkReads : ∀ b ∈ pv.block 1, ∀ q, InRange b.1 b.2 q →
    ¬PoolReads c.p c.wp c.T c.cell c.sc.tbs c.sc.off d.dmem q
  blkIt : ∀ b ∈ pv.block 1, ¬InRange b.1 b.2 c.it

/-- At `push`: `Mid`, RSI the proof's length (ghost 40), region 2 the 24 bytes after the proof's
(ghost 41), the nonce (ghost 38). -/
def Pp [Kraken.Labels] (c : Call) (x : UInt64) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  (∃ σ' pv lines', Mid c x σ' pv lines' d ∧ g 41 = pv.ptr + BitVec.ofNat 64 c.proof.length) ∧
    g 40 = BitVec.ofNat 64 c.proof.length ∧ g 38 = x.toBitVec

/-- The ghosts at `push` from the ground's and the growth's walks: the proof's length, the slot
after it. -/
abbrev σPush : List (Nat × Sym) :=
  [(40, .load 1 256 8), (41, .bin .add .W64 (.load 1 248 8) (.load 1 256 8))]

/-- What the walk from `ground` writes before the call of `do_reserve_and_handle`: the return
address, the state's tag and ground. -/
abbrev limR : List (Nat × Nat × Nat) := [(0, 0, 8), (1, 0, 32)]

/-- What `do_reserve_and_handle` writes in the regions: the proof's `RawVecInner`. -/
abbrev climR : List (Nat × Nat × Nat) := [(1, 240, 256)]

/-- **The proof's `Vec` header** as the walks load it from the state (region 1). -/
theorem hdr_loads [Kraken.Labels] {c : Call} {σ : RtState} {hv : VecHdr} {E : Env}
    (h : BytesVecAt σ E.mem0 (c.ps + BitVec.ofNat 64 proofOff) hv c.proof) (hb : E.base 1 = c.ps) :
    E.load 1 240 8 = hv.cap ∧ E.load 1 248 8 = hv.ptr ∧
      E.load 1 256 8 = BitVec.ofNat 64 c.proof.length := by
  obtain ⟨⟨h0, h8, h16, -⟩, -⟩ := h
  have e0 : c.ps + BitVec.ofNat 64 proofOff = E.base 1 + BitVec.ofNat 64 240 := by rw [hb]
  have e8 : c.ps + BitVec.ofNat 64 proofOff + 8#64 = E.base 1 + BitVec.ofNat 64 248 := by
    rw [hb, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, addr_add]
  have e16 : c.ps + BitVec.ofNat 64 proofOff + 16#64 = E.base 1 + BitVec.ofNat 64 256 := by
    rw [hb, show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, addr_add]
  rw [e0] at h0
  rw [e8] at h8
  rw [e16] at h16
  refine ⟨?_, ?_, load_of_wordAt h16⟩
  · rw [load_of_wordAt h0, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · rw [load_of_wordAt h8, BitVec.ofNat_toNat, BitVec.setWidth_eq]

section
variable [Kraken.Labels] {c : Call} (he : Entry c)
include he

/-- The proof's old block is no scratch line. -/
theorem old_not_line {b : Region} (hb : b ∈ c.old) : b ∉ c.sc.blocks c.T := fun hl => by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hl
  have hpos : 0 < (lineBlock (c.sc.lines i)).2 := VecHdr.pos_of_mem hb (by decide)
  have hb' : lineBlock (c.sc.lines i) ∈ c.h.blocks := by
    simp only [PsHeap.blocks, List.mem_append]; exact .inl (.inl hb)
  refine he.scratch _ ⟨_, List.mem_flatMap.mpr ⟨i, hi, List.mem_cons_of_mem _ (List.mem_cons_self ..)⟩,
    inRange_add _ (j := 0) hpos⟩ ⟨_, List.mem_cons_of_mem _ (List.mem_append_right _
      (List.mem_cons_of_mem _ hb')), inRange_add _ (j := 0) hpos⟩

/-- **The proof's `Vec` as at the entry**, its header (`TailAt`) and its old block (`OldAt`) kept, the
block live at `σ'`. -/
theorem vec_now {σ' : RtState} {d : MachineData} (ht : TailAt c d) (ho : OldAt c d)
    (hk : KeptRel (rtRel c.R0) c.m0.dmem d.dmem) (hl : ∀ b ∈ c.old, b ∈ σ'.live) :
    BytesVecAt σ' d.dmem (c.ps + BitVec.ofNat 64 proofOff) c.h.proof c.proof := by
  have h0 := he.ps.2.1
  have hso : SameOutside c.m0.dmem d.dmem (fun q => d.dmem.get? q ≠ c.m0.dmem.get? q) :=
    fun q hq => by by_contra h; exact hq h
  have hle := h0.1.2.2.2
  refine ⟨VecHdrAt.keep h0.1 hso fun i hi h => h ?_, fun b hb => ⟨hl b hb,
    fun i hi => Call.kept_at hk (not_R0_of he ⟨b, old_rest hb, inRange_add b.1 hi⟩
      (he.old_off ⟨b, hb, inRange_add b.1 hi⟩).2.2.2.1 ((h0.2.1 b hb).2.1 i hi)) ((h0.2.1 b hb).2.1 i hi),
    (h0.2.1 b hb).2.2⟩,
    BytesAt.keep h0.2.2 hso fun i hi h => h ?_⟩
  · rw [addr_add]
    exact ht (proofOff + i) (by unfold proofOff; omega) (by unfold proofOff psSize; unfold vecSize at hi; omega)
  · have hb := VecHdr.block_of_lt (size := 1) (show i < c.h.proof.cap.toNat by omega)
    exact ho _ ⟨(c.h.proof.ptr, 1 * c.h.proof.cap.toNat), by
      show _ ∈ c.h.proof.block 1; rw [hb]; exact List.mem_singleton_self _,
      inRange_add (n := 1 * c.h.proof.cap.toNat) _ (by omega)⟩

/-- **The 24 bytes after the proof's** at `push` (region 2, ghost 41) are fresh: mapped, apart
from the frame and the state, in the proof's block, the old one or one handed out (`MovedD`), so
outer memory or unmapped at the entry. -/
theorem push_fresh {x : UInt64} {σ' : RtState} {pv : VecHdr} {lines' : Nat → BitVec 64 × Nat}
    {d : MachineData} (mid : Mid c x σ' pv lines' d) {g' : Nat → BitVec 64} (hg5 : g' 5 = c.ps)
    (hg17 : g' 17 = rspOf c.m0 - BitVec.ofNat 64 672)
    (h41 : g' 41 = pv.ptr + BitVec.ofNat 64 c.proof.length) :
    Fresh2 c.m0 d (Out c) push g' 2 := by
  intro r hr b n hb
  have hr2 : r = 2 := by
    rcases Nat.lt_or_ge r 3 with h | h
    · omega
    · rw [Cut.regions_get, List.getElem?_eq_none (by simp [push, rsH]; omega)] at hb
      cases hb
  subst hr2
  have hb' : some (g' 41, 24) = some (b, n) := hb
  simp only [Option.some.injEq, Prod.mk.injEq] at hb'
  obtain ⟨rfl, rfl⟩ := hb'
  rw [h41]
  have hroom : c.proof.length + 24 ≤ pv.cap.toNat := mid.room
  have hpvb := VecHdr.block_of_lt (size := 1) (show c.proof.length < pv.cap.toNat by omega)
  have hpvM : (pv.ptr, 1 * pv.cap.toNat) ∈ pv.block 1 := by rw [hpvb]; exact List.mem_singleton_self _
  have hpvL := mid.vec.2.1 _ hpvM
  have nwB : NoWrap pv.ptr pv.cap.toNat := by simpa using hpvL.2.2
  have aSlot : ∀ {b : BitVec 64} {n : Nat}, Apart pv.ptr pv.cap.toNat b n →
      Apart (pv.ptr + BitVec.ofNat 64 c.proof.length) 24 b n := fun h =>
    Apart.sub h (by rw [toNat_add_ofNat _ _ (by unfold NoWrap at nwB; omega)]; omega)
      (by rw [toNat_add_ofNat _ _ (by unfold NoWrap at nwB; omega)]; omega)
  refine ⟨fun i hi => ?_, by unfold NoWrap at nwB ⊢; rw [toNat_add_ofNat _ _ (by omega)]; omega,
    fun r2 b2 n2 hne hb2 _ => ?_, fun h => absurd (by decide) h, fun _ i hi => ?_⟩
  · rw [addr_add]
    exact hpvL.2.1 _ (by omega)
  · have hr2 : r2 < 2 := by
      rcases Nat.lt_or_ge r2 3 with h | h
      · omega
      · rw [Cut.regions_get, List.getElem?_eq_none (by simp [push, rsH]; omega)] at hb2
        cases hb2
    interval_cases r2
    · have hb2' : some (g' 17, 680) = some (b2, n2) := hb2
      simp only [Option.some.injEq, Prod.mk.injEq] at hb2'
      obtain ⟨rfl, rfl⟩ := hb2'
      rw [hg17]
      have aStk : Apart pv.ptr pv.cap.toNat c.stk.1 c.stk.2 := by
        simpa only [Nat.one_mul] using Apart.symm (mid.stkApart _ hpvM)
      refine aSlot (Apart.sub aStk.symm ?_ ?_).symm
      · show c.stk.1.toNat ≤ _
        rw [stk_toNat he, base_toNat he]; have := n_S c; omega
      · rw [stk_toNat he, base_toNat he]; have := he.stack.1; have := n_S c
        show _ ≤ _ + (c.n + 8); omega
    · have hb2' : some (g' 5, 288) = some (b2, n2) := hb2
      simp only [Option.some.injEq, Prod.mk.injEq] at hb2'
      obtain ⟨rfl, rfl⟩ := hb2'
      rw [hg5]
      have hmem : (pv.ptr, 1 * pv.cap.toNat) ∈ ({ c.h with proof := pv } : PsHeap).blocks := by
        simp only [PsHeap.blocks, List.mem_append]
        exact .inl (.inl hpvM)
      have aPs : Apart pv.ptr (1 * pv.cap.toNat) c.ps psSize :=
        Apart.symm (Disjoint.head_apart mid.disj _ hmem)
      rw [Nat.one_mul] at aPs
      exact aSlot aPs
  · rw [addr_add]
    rcases mid.moved with e | hh
    · have hm : (pv.ptr, 1 * pv.cap.toNat) ∈ c.old := by rw [← e]; exact hpvM
      have hin : InRange pv.ptr (1 * pv.cap.toNat) (pv.ptr + BitVec.ofNat 64 (c.proof.length + i)) :=
        inRange_add _ (by omega)
      exact .inl (.inr (.inr (.inr (.inr ⟨_, hm, hin⟩))))
    · rcases ((hh _ hpvM).2.2 (c.proof.length + i) (by omega)).1 with h | h | h | h | h | ⟨j, hj, h⟩
      · exact .inl (.inr (.inl h))
      · exact .inr (Option.isNone_iff_eq_none.mp h)
      · exact .inl (.inr (.inr (.inr (.inr h))))
      · exact .inl (.inr (.inl h))
      · exact .inr (Option.isNone_iff_eq_none.mp h)
      · exact .inl (.inr (.inr (.inr (.inl (.inl ⟨j, hj, .inr h⟩)))))

end

/-! ## From `ground` -/

section
variable [Host] {k : Nat} {c : Call} (he : Entry c)
include he

omit he in
/-- **The slot's alias at `push`**: region 2 is the proof's pointer plus its length (ghost 40). -/
theorem push_alias {x : UInt64} {σ' : RtState} {pv : VecHdr} {lines' : Nat → BitVec 64 × Nat}
    {d : MachineData} (mid : Mid c x σ' pv lines' d) {g' : Nat → BitVec 64} (hg5 : g' 5 = c.ps)
    (h40 : g' 40 = BitVec.ofNat 64 c.proof.length)
    (h41 : g' 41 = pv.ptr + BitVec.ofNat 64 c.proof.length) :
    ∀ q ∈ push.aliases, q.1.eval (push.envAt k g' d) =
      (push.envAt k g' d).base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  intro q hq
  simp only [push, List.mem_singleton] at hq
  subst hq
  have hp1 : (push.envAt k g' d).base 1 = c.ps := hg5
  have h := mid.vec.1.2.1
  rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, addr_add, ← hp1] at h
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
  rw [load_of_wordAt h, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  show pv.ptr + g' 40 = g' 41 + BitVec.ofInt 64 0
  rw [h40, h41, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]

omit [Host] he in
/-- **The leaf at the call of `do_reserve_and_handle`**: RDI the `RawVecInner` (the state's offset
240), RSI the proof's length, RDX `24`, RSP the frame's base; the walk's writes `limR`, the ground's
store (`groundW`); the call's edge to `grown`. -/
theorem reserve_leafS :
    wGround.S0.reg .rdi = some (.ptr 1 240) ∧ wGround.S0.reg .rsi = some (.load 1 256 8) ∧
      wGround.S0.reg .rdx = some (.lit 24) ∧ wGround.S0.reg .rsp = some (.ptr 0 0) ∧
      writesWithin wGround.S0 limR = true ∧
      callOk2 [] [] [] ground grown 2 wGround.S0 limR climR [] = true ∧
      (ground.dirty ++ limR ++ climR).all (covered [] (exOf [] []) ground grown) = true ∧
      ∀ j < 240, findWrite 1 j wGround.S0.mem = groundW j :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- **From `ground`**: the challenge kept as the state's ground, then with 24 bytes free in the
proof's block `push` (`kP`), its old block; else the call of `do_reserve_and_handle` (`kR`). -/
theorem ground_spec (hp : Placed code k) {x : UInt64} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 672 (Out c) (HIt c) ground (Pg c x) g st (rtRel c.R0)) {R : MachineState → Prop}
    (kR : ∀ st', Leaf.Holds (ground.envAt k g st.data) k
      ⟨[(.or (.cmp .ult .W64 (.bin .sub .W64 (.load 1 240 8) (.load 1 256 8)) (.lit 23))
          (.cmp .eq .W64 (.bin .sub .W64 (.load 1 240 8) (.load 1 256 8)) (.lit 23)), true)],
        wGround.S0, .call reserveSym 499⟩ st' → Eventually (step1 Host.exe) R st')
    (kP : ∀ g st, At2 k c.m0 672 (Out c) (HIt c) push (Pp c x) g st (rtRel c.R) → Eventually (step1 Host.exe) R st) :
    Eventually (step1 Host.exe) R st := by
  refine At2.walk hp hA wGround (by simp [AllOf, Stop.RetOk]; rfl) ⟨kR, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨⟨hdf, hrc, hold, hit, hfd, hx, htail, σ', lines', hrt⟩, hfs, hch⟩ := hA.p
  have hg5 : g 5 = c.ps := hA.fixed.regs .rdi
  have hg17 : g 17 = rspOf c.m0 - BitVec.ofNat 64 672 := by
    rw [← hA.fixed.base, BitVec.add_sub_cancel]
  set env := ground.envAt k g st.data with henv
  have hb1 : env.regions[1]? = some (c.ps, 288) := by rw [← hg5]; rfl
  have hk1 : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
  have hs1 := hm.sameOutside_within hA.wf (lim := [(1, 0, 32)]) (by decide +kernel)
  have hpnw := he.ps_nw
  have hlim : ∀ {a : BitVec 64}, InLim env [(1, 0, 32)] a → InRange c.ps 32 a :=
    fun h => inLim_single hb1 (by unfold NoWrap psSize at *; omega) h
  -- The state: the challenge its ground.
  have hfs' : FsAt st'.data.dmem c.ps (sF c x) := by
    rw [sF_eq]
    exact fsAt_ground hm hb1 (by decide) (hg5 ▸ hfs) (by decide +kernel) hch
  -- The proof's `Vec` as at the entry, its block live after the dispatches.
  have hlive : ∀ b ∈ c.old, b ∈ σ'.live := fun b hb =>
    hrt.2.1 b (he.ps.2.1.2.1 b hb).1 (old_not_line he hb) (by simp)
  have hoff : ∀ {q : BitVec 64}, InRange c.ps 32 q → ∀ i, 240 ≤ i → i < psSize →
      q ≠ c.ps + BitVec.ofNat 64 i := fun h i h1 h2 e => by
    subst e
    exact not_inRange_off (o := 0) (n := 32) hpnw h2 (by decide) (.inr (by omega))
      (by rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero])
  have htail' : TailAt c st'.data := fun i h1 h2 =>
    (hs1 _ fun h => hoff (hlim h) i h1 h2 rfl).trans (htail i h1 h2)
  have hold' : OldAt c st'.data := fun q hq => by
    obtain ⟨-, hp0, -⟩ := he.old_off hq
    exact (hs1 _ fun h => hp0 (InRange.mono (hlim h) (by decide))).trans (hold q hq)
  have hvec := vec_now he htail' hold' (hA.kept.trans hk1) hlive
  -- The proof's capacity, pointer and length the walk loads.
  have hvec0 := vec_now he htail hold hA.kept hlive
  obtain ⟨hcap, hptr, hlen⟩ := hdr_loads (E := env) hvec0 (Env.base_eq hb1)
  have hle := hvec0.1.2.2.2
  have hcapLt := c.h.proof.cap.isLt
  have hlenN : (BitVec.ofNat 64 c.proof.length).toNat = c.proof.length := by
    rw [BitVec.toNat_ofNat]; omega
  -- The room: the walk's condition.
  have hroom : c.proof.length + scalarSize ≤ c.h.proof.cap.toNat := by
    by_contra hlt
    simp only [scalarSize] at hlt
    have hcond := hc.1
    simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64, hcap, hlen] at hcond
    have hd : (c.h.proof.cap - BitVec.ofNat 64 c.proof.length).toNat =
        c.h.proof.cap.toNat - c.proof.length := by
      rw [BitVec.toNat_sub, hlenN]
      omega
    rcases Nat.lt_or_ge (c.h.proof.cap - BitVec.ofNat 64 c.proof.length).toNat 23 with h | h
    · simp [BitVec.ult] at hcond
      have h' : 23 ≤ (c.h.proof.cap - BitVec.ofNat 64 c.proof.length).toNat := by
        rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; exact hcond.1
      omega
    · have : c.h.proof.cap - BitVec.ofNat 64 c.proof.length = 23#64 :=
        BitVec.eq_of_toNat_eq (by rw [hd]; simp only [BitVec.toNat_ofNat]; omega)
      simp [this] at hcond
  have h40 : gOf σPush env 40 = BitVec.ofNat 64 c.proof.length := hlen
  have h41 : gOf σPush env 41 = c.h.proof.ptr + BitVec.ofNat 64 c.proof.length := by
    show BinOp.apply .add .W64 (env.load 1 248 8) (env.load 1 256 8) = _
    rw [hptr, hlen]
    rfl
  have hQ := Qh.keep he ⟨hdf, hrc, hold, hit, hfd, hx, htail, σ', lines', hrt⟩ hk1 hm.df hs1
    (fun q h => .inr (InRange.mono (hlim h) (by decide))) (W := InLim env [(1, 0, 32)]) rfl
  obtain ⟨hdf', -, -, hit', -⟩ := hQ
  have hrt'' : DispatchRt c.rt c.σ σ' c.p c.wp c.cell c.T c.sc [] lines' c.m0 st'.data :=
    hrt.keep hk1 hs1 (fun q h => by
      obtain ⟨j, hj, rfl⟩ := InRange.exists (hlim h)
      exact ps_rt he (by unfold psSize; omega) hrt)
      fun l hl i hi h => he.gotPs l hl i hi (InRange.mono (m := psSize) (hlim h) (by decide))
  have mid : Mid c x σ' c.h.proof lines' st'.data := ⟨hdf', hit', hfd,
      hrt''.freed_mono (by simp), hfs', hvec, hroom, .inl rfl,
      he.ps.2.2.2.2.2.2, fun b hb => he.stk_apart b (List.mem_append_right _ (List.mem_cons_of_mem _
        (by simp only [PsHeap.blocks, List.mem_append]; exact .inl (.inl hb)))),
      fun q ⟨r, hr, hin⟩ => by
        rw [List.mem_singleton] at hr
        subst hr
        obtain ⟨j, hj, rfl⟩ := InRange.exists hin
        exact (ps_rt he hj hrt'').1,
      fun i h1 h2 => htail' i (by unfold openingsOff at h1; omega) h2,
      fun b hb q hq => by
        have hbB : b ∈ c.h.blocks := by simp only [PsHeap.blocks, List.mem_append]; exact .inl (.inl hb)
        have hbl := he.ps.2.1.2.1 b hb
        obtain ⟨j, hj, rfl⟩ := InRange.exists hq
        exact (rest_rt he ⟨b, List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ hbB)),
          hq⟩ (he.liveApart.1 b hbl.1 j hj) hrt'' (hbl.2.1 j hj) fun ⟨_, h, _⟩ => by cases h).2,
      fun b hb h => (he.old_off ⟨b, hb, h⟩).2.2.1 (by
        show (c.it - c.it).toNat < 1
        rw [BitVec.sub_self]; decide)⟩
  exact kP _ _ ((hA.next (B := push) (H' := HIt c) (P' := Pp c x) hm hpc (σ := σPush) (p := 2) (lim := [(1, 0, 32)])
    (by decide +kernel) (push_fresh he mid hg5 hg17 h41) (push_alias mid hg5 h40 h41)
    (fun q hq => by cases hq)
    (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel) h)) .inr)
    ⟨⟨σ', c.h.proof, lines', mid, h41⟩, h40, hx⟩).relax_rt fun _ h => Call.R0_R h)

end

end

end ProverAsm.Transcript.X64Tier.Grind
