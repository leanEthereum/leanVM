module

public import ProverAsm.Transcript.X64Tier.Grind.Hit
public meta import Elf.X64.Sym.Cfg.Call2
public meta import ProverAsm.Transcript.X64Tier.Grind.Cuts
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.Transcript.ProverStateGrind

/-!
# `grind`'s nonce into the state

From `join1` (`p < 4` scalars waiting, the state `sH`'s) the walk stores the nonce `x` (ghost 38)
at lane `4 p`, zeros at lanes `4 p + 1` and `4 p + 2`, the tag `DS_POW_NONCE` at lane `4 p + 3`,
and counts it (`nonceW`): the state is the sponge's with `x`'s scalar absorbed (`fsAt_nonce`, by
`absorbBytes_room` and `stateBytes_absorb`). Then `duplex` (`dup_call`) permutes it, its challenge
at the frame's offset 40, and the walk reaches `ground` (`Pg`).
-/

namespace ProverAsm.Transcript.X64Tier.Grind

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement ProverAsm.Statement.Transcript ProverAsm.Statement.TranscriptTier
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open NativeRustcX64.Hasher NativeProver.Transcript
open ProverX64V3Clmul.Transcript.ProverStateGrind (code)

set_option Elab.async false

sym_walk wJoin1 := run code (jumpTable code) cuts join1.i join1.S
sym_walk wStore10 := run code (jumpTable code) cuts 409 (store1S 0)
sym_walk wStore11 := run code (jumpTable code) cuts 409 (store1S 1)
sym_walk wStore12 := run code (jumpTable code) cuts 409 (store1S 2)
sym_walk wStore13 := run code (jumpTable code) cuts 409 (store1S 3)

@[expose] public section

/-! ## The nonce's bytes -/

section
open NativeRustc LeanVM.Protocol.KeccakHash NativeRustcProverX64.Transcript
open NativeRustcProverX64.Transcript.Observe

/-- The nonce's scalar: its word, two zero limbs. -/
theorem toBytes_nonceOf (x : UInt64) :
    (LeanVM.Prover.nonceOf x.toNat).toBytes = wordBytes x ++ List.replicate 16 0 := by
  show E.toBytes (E.ofLimbs (K.ofBits x.toNat) 0 0) = _
  have h0 : wordBytes 0 = List.replicate 8 0 := rfl
  simp [E.toBytes, K.toBytes, K.ofBits, E.limb, h0]

/-- Byte `t` of the nonce's scalar and its tag. -/
theorem nonce_src_getD (x : UInt64) (t : Nat) :
    ((LeanVM.Prover.nonceOf x.toNat).toBytes ++ wordBytes dsPowNonce.toUInt64).getD t 0 =
      if t < 8 then Sym.byteOf x.toBitVec t else if t < 24 then 0
      else if t < 32 then Sym.byteOf (BitVec.ofNat 64 4) (t - 24) else 0 := by
  rw [toBytes_nonceOf]
  have hw : ∀ w : UInt64, (wordBytes w).length = 8 := fun w => length_wordBytes w
  split_ifs with h1 h2 h3
  · rw [List.append_assoc, List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [hw]; exact h1),
      ← List.getD_eq_getElem?_getD, getD_wordBytes _ h1]
  · rw [getD_append_mid _ _ _ (j := t - 8) (by rw [hw]; omega) (by simp; omega),
      List.getD_eq_getElem?_getD, List.getElem?_replicate_of_lt (by omega)]
    rfl
  · rw [getD_append_right' _ _ (by simp [hw]; omega), getD_wordBytes _ (by simp [hw]; omega)]
    simp [hw]; rfl
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp [hw]; omega)]
    rfl

/-- The walk's write at byte `j` of the state, the nonce (ghost 38) stored past `p` waiting
scalars: the count, the tag at lane `4 p + 3`, zeros at lanes `4 p + 2` and `4 p + 1`, the nonce at
lane `4 p`. -/
def nonceW (p j : Nat) : Option (Sym × Nat) :=
  if 232 ≤ j ∧ j < 240 then some (.bin .add .W64 (.load 1 232 8) (.lit 1), j - 232)
  else if 56 + 32 * p ≤ j ∧ j < 64 + 32 * p then some (.lit 4, j - (56 + 32 * p))
  else if 48 + 32 * p ≤ j ∧ j < 56 + 32 * p then some (.lit 0, j - (48 + 32 * p))
  else if 40 + 32 * p ≤ j ∧ j < 48 + 32 * p then some (.lit 0, j - (40 + 32 * p))
  else if 32 + 32 * p ≤ j ∧ j < 40 + 32 * p then some (.var 38, j - (32 + 32 * p))
  else none

/-- **The state after the nonce's store**: the walk wrote `nonceW` over the state at region 1,
`p < 4` scalars waiting; the state is the sponge's with the nonce `x` absorbed, tag
`DS_POW_NONCE`. -/
theorem fsAt_nonce [Kraken.Labels] {env : Env} {S : SState} {d : MachineData} (hm : Match env S d)
    {b : BitVec 64} {sz : Nat} (hb : env.regions[1]? = some (b, sz)) (hsz : 240 ≤ sz) {s : Sponge}
    (hfs : FsAt env.mem0 b s) {p : Nat} (hp : s.pending.length = p) (hp4 : p < 4)
    (hfw : ∀ j < 240, findWrite 1 j S.mem = nonceW p j) {x : UInt64}
    (h38 : (Sym.var 38).eval env = x.toBitVec) :
    FsAt d.dmem b
      (Id.run (absorb (m := Id) keccakF1600 s (LeanVM.Prover.nonceOf x.toNat) dsPowNonce)) := by
  obtain ⟨B, hB, hat⟩ := hfs
  have hBl : B.length = 240 := length_stateBytes hB
  have hbase : env.base 1 = b := Env.base_eq hb
  have hS := stateBytes_absorb hB (LeanVM.Prover.nonceOf x.toNat) dsPowNonce
  rw [absorbBytes_room _ _ (by omega), hp] at hS
  have hsrc : ((LeanVM.Prover.nonceOf x.toNat).toBytes ++ wordBytes dsPowNonce.toUInt64).length = 32 := by
    rw [List.length_append, length_toBytes, length_wordBytes]
  have hw1 := length_writeAt' B _ (32 + 32 * p) (by rw [hsrc, hBl]; omega)
  have hw2 := length_writeAt' _ (wordBytes (p + 1).toUInt64) 232 (by rw [hw1, hBl, length_wordBytes])
  refine ⟨_, hS, fun j hj => ?_⟩
  have hj' : j < 240 := by rw [hw2, hw1, hBl] at hj; exact hj
  have hv : ∀ (L : List UInt8) (h : j < L.length), L[j] = L.getD j 0 := fun L h => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; rfl
  rw [hm.mem 1 b sz hb j (by omega), memByte, hfw j hj', hv _ hj,
    getD_writeAt _ _ _ _ (by rw [hw1, hBl, length_wordBytes]), length_wordBytes,
    getD_writeAt _ _ _ _ (by rw [hsrc, hBl]; omega), hsrc, nonce_src_getD]
  unfold nonceW
  split_ifs <;> dsimp only <;> first
    | omega
    | (rw [getD_wordBytes _ (by omega)]
       refine congrArg some (congrArg (Sym.byteOf · _) ?_)
       simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
       rw [load_count (s := s) (by rw [hbase]; exact ⟨B, hB, hat⟩), hp]
       show BitVec.ofNat 64 p + 1#64 = BitVec.ofNat 64 (p + 1)
       rw [BitVec.ofNat_add])
    | (rw [show j - (32 + 32 * p) - 24 = j - (56 + 32 * p) by omega]; rfl)
    | (simp [Sym.byteOf, Sym.eval]; done)
    | rw [h38]
    | rw [hat j (by omega), hv _ (by omega)]

end

/-! ## The sponge -/

/-- At `join1` fewer than four scalars wait. -/
theorem sH_lt {c : Call} (h : c.sponge.pending.length ≤ 4) : (sH c).pending.length < 4 := by
  unfold sH
  split_ifs with h4
  · simp [duplexed, duplex]
  · omega

/-- Absorbing into `sH` is absorbing into the state's sponge: `absorb` permutes a full queue. -/
theorem absorb_sH (c : Call) (y : E) :
    Id.run (absorb (m := Id) keccakF1600 (sH c) y dsPowNonce) =
      Id.run (absorb (m := Id) keccakF1600 c.sponge y dsPowNonce) := by
  unfold sH
  split_ifs with h4
  · simp [absorb, duplexed, duplex, h4, rateScalars]
  · rfl

/-- At `ground`: `Pdup` of the sponge with the nonce `x` absorbed. -/
def Pg [Kraken.Labels] (c : Call) (x : UInt64) : (Nat → BitVec 64) → MachineData → Prop :=
  Pdup c x (Id.run (absorb (m := Id) keccakF1600 c.sponge (LeanVM.Prover.nonceOf x.toNat) dsPowNonce))

/-! ## From `join1` to `ground` -/

section
variable [Host] {k : Nat} {c : Call} (he : Entry c)
include he

/-- **The nonce's store and the last `duplex`** from `join1`, `p` scalars waiting: the state the
sponge's with the nonce absorbed (`fsAt_nonce`), then `dup_call` to `ground`. -/
theorem store1_call (hD : DuplexSpec) {x : UInt64} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 672 (Out c) (HIt c) join1 (Pj1 c x) g st (rtRel c.R0)) {p : Nat} (hp : (g 39).toNat = p)
    {S : SState} {st1 : MachineState} (hm : Match (join1.envAt k g st.data) S st1.data)
    (hpc : Stop.Ok (join1.envAt k g st.data) k st1 (.call duplexSym 418))
    (hlimS : writesWithin S limH = true) (hrsp : S.reg .rsp = some (.ptr 0 0))
    (hrsi : S.reg .rsi = some (.ptr 1 0)) (hrdi : S.reg .rdi = some (.ptr 0 40))
    (hok : callOk2 [] [] [] join1 ground 2 S limH climH [] = true)
    (hcov : (join1.dirty ++ limH ++ climH).all (covered [] (exOf [] []) join1 ground) = true)
    (hfw : ∀ j < 240, findWrite 1 j S.mem = nonceW p j) :
    Eventually (step1 Host.exe)
      (fun st2 => ∃ g', At2 k c.m0 672 (Out c) (HIt c) ground (Pg c x) g' st2 (rtRel c.R0)) st1 := by
  obtain ⟨hQ, hfs, hcnt⟩ := hA.p
  have hg5 : g 5 = c.ps := hA.fixed.regs .rdi
  have hfs1 := fsAt_nonce hm (b := g 5) (sz := 288) rfl (by decide) hfs (hcnt.symm.trans hp)
    (by rw [← hp, hcnt]; exact sH_lt (FsAt.count_le he.fs)) hfw hQ.2.2.2.2.2.1
  rw [absorb_sH, hg5] at hfs1
  exact dup_call he hD hA rfl rfl rfl rfl hQ hm hpc rfl hlimS hrsp hrsi hrdi hok hcov hfs1

/-- **From `join1` to `ground`**: the lane's bound holds (`4 p < 22`), then the nonce's store at the
literal lane `4 p` and the last `duplex` (`store1_call`). -/
theorem join1_ground (hp : Placed code k) (hD : DuplexSpec) {x : UInt64} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k c.m0 672 (Out c) (HIt c) join1 (Pj1 c x) g st (rtRel c.R0))
    {R : MachineState → Prop}
    (kG : ∀ g st, At2 k c.m0 672 (Out c) (HIt c) ground (Pg c x) g st (rtRel c.R0) →
      Eventually (step1 Host.exe) R st) :
    Eventually (step1 Host.exe) R st := by
  have hc4 : (g 39).toNat < 4 := by rw [hA.p.2.2]; exact sH_lt (FsAt.count_le he.fs)
  have hsh := shl_two hc4
  refine At2.walk hp hA wJoin1 (by simp [AllOf, Stop.RetOk])
    ⟨fun st' ⟨_, hc, _⟩ => ?_, fun st' ⟨hm, _, hpc⟩ => ?_, trivial⟩
  · -- The lane's bound fails: unreachable.
    exfalso
    simp only [CondsOk, AllOf, SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64,
      shiftCount_lit .W64 2 (by decide)] at hc
    change (!((g 39 <<< 2).ult (BitVec.ofNat 64 22))) = true ∧ True at hc
    rw [hsh.1] at hc
    exact absurd hc.1 (by decide)
  · -- The store, at the literal lane index.
    have hS : wJoin1.S1 = stuck1 := by
      unfold stuck1
      rw [wJoin1]
      rfl
    have hrdi : st'.data.regs.get64 .rdi =
        (Sym.lit (4 * (g 39).toNat)).eval (join1.envAt k g st.data) := by
      rw [hm.regs .rdi (.bin .shl .W64 (.var 39) (.lit 2)) rfl]
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, shiftCount_lit .W64 2 (by decide)]
      exact hsh.2
    have hm' : Match (join1.envAt k g st.data) (store1S (g 39).toNat) st'.data := by
      rw [store1S, ← hS]
      exact hm.withReg hrdi
    generalize hc : (g 39).toNat = cc at hm' hc4
    obtain rfl | rfl | rfl | rfl : cc = 0 ∨ cc = 1 ∨ cc = 2 ∨ cc = 3 := by omega
    · exact walk_then hp wStore10 hA.wf (by simp [AllOf, Stop.RetOk]; rfl) hpc hm'
        ⟨fun st1 ⟨hm1, _, hpc1⟩ => Eventually.bind (store1_call he hD hA hc hm1 hpc1
          (by decide +kernel) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel))
          fun _ ⟨_, hA2⟩ => kG _ _ hA2, trivial⟩
    · exact walk_then hp wStore11 hA.wf (by simp [AllOf, Stop.RetOk]; rfl) hpc hm'
        ⟨fun st1 ⟨hm1, _, hpc1⟩ => Eventually.bind (store1_call he hD hA hc hm1 hpc1
          (by decide +kernel) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel))
          fun _ ⟨_, hA2⟩ => kG _ _ hA2, trivial⟩
    · exact walk_then hp wStore12 hA.wf (by simp [AllOf, Stop.RetOk]; rfl) hpc hm'
        ⟨fun st1 ⟨hm1, _, hpc1⟩ => Eventually.bind (store1_call he hD hA hc hm1 hpc1
          (by decide +kernel) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel))
          fun _ ⟨_, hA2⟩ => kG _ _ hA2, trivial⟩
    · exact walk_then hp wStore13 hA.wf (by simp [AllOf, Stop.RetOk]; rfl) hpc hm'
        ⟨fun st1 ⟨hm1, _, hpc1⟩ => Eventually.bind (store1_call he hD hA hc hm1 hpc1
          (by decide +kernel) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel))
          fun _ ⟨_, hA2⟩ => kG _ _ hA2, trivial⟩

end

end

end ProverAsm.Transcript.X64Tier.Grind
