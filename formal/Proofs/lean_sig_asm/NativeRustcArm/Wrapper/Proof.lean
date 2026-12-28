module

public import NativeRustcArm.Sphincs
public import NativeRustcArm.Wrapper.Exec
public import Elf.Arm.Frame

/-!
# Verified AArch64 bindings wrappers (`sphincs_verify_bool`, `sphincs_verify_checked`)

Composes the symbolically executed wrapper blocks (`NativeRustcArm.Wrapper.Exec`) directly with
`NativeRustcArm.SphincsVerifier.verify_confined` via `Eventually.frame_restrict`:

- `verify_bool_confined`: `sphincs_verify_bool` forwards `(pk, msg, sig)` to `sphincs_verify`
  and returns `1` iff `Sphincs.verify` accepts the input bytes, confined to its
  `wrapperStackSize`-byte stack plus inputs and `.rodata`.
- `verify_checked_invalid`: whenever `checkedErrorCode` rejects `(pk, pkLen, msg, msgLen, sig, sigLen)`,
  `sphincs_verify_checked` returns the exact error code (`2..7`) in `X0` with zero data-memory
  accesses (empty confined memory) and full ABI register preservation.
- `verify_checked_valid_confined`: whenever `checkedErrorCode` accepts, `sphincs_verify_checked`
  calls `sphincs_verify` and returns `0` iff `Sphincs.verify` accepts else `1`, confined
  to its `wrapperStackSize`-byte stack plus inputs and `.rodata`.
-/

namespace NativeRustcArm.Wrapper

open NativeRustc NativeRustcArm NativeRustcArm.Sym NativeRustcArm.SphincsVerifier
open Native.SphincsVerifier

@[expose] public section

/-- Total stack bytes below entry SP used by the AArch64 wrappers (`16 + sphincsStackSize`). -/
abbrev wrapperStackSize : Nat := 16 + sphincsStackSize

/-- Non-wrapping read-only byte buffer at `addr`, disjoint from the wrapper's `wrapperStackSize`-byte
stack span below entry SP. -/
def WrapperReadOnlyBuf (dmem : DataMem) (addr : BitVec 64) (bytes : List UInt8)
    (initState : MachineData) : Prop :=
  BytesAt dmem addr bytes ∧ NoWrap addr bytes.length ∧
    Apart addr bytes.length (stackBottomAddr initState wrapperStackSize) wrapperStackSize

end

public section

private theorem toNat_sub_small {a : BitVec 64} {n : Nat} (h : n ≤ a.toNat) :
    (a - BitVec.ofNat 64 n).toNat = a.toNat - n := by
  have ha := a.isLt
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  have hn : n % 2 ^ 64 = n := Nat.mod_eq_of_lt (by omega)
  rw [hn]; omega

private theorem toNat_add_small {a : BitVec 64} {n : Nat} (h : a.toNat + n < 2 ^ 64) :
    (a + BitVec.ofNat 64 n).toNat = a.toNat + n := by
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  have hn : n % 2 ^ 64 = n := Nat.mod_eq_of_lt (by omega)
  rw [hn]; exact Nat.mod_eq_of_lt h

private def bytes8 (x : BitVec 64) : List UInt8 :=
  (List.range 8).map (fun i => Sym.byteOf x i)

private theorem bytes8_length (x : BitVec 64) : (bytes8 x).length = 8 := by
  simp [bytes8]

private theorem infix_of [NativeRustcArm.Host] {code b : List Directive} {k j : Nat}
    (hb : b.IsInfixAt code j) (hne : b ≠ []) (hp : Placed code k) :
    b.IsInfixAt (NativeRustcArm.Host.prog) (k + j) :=
  hb.trans hp.1 hne

private theorem sub_sub_16 (sp : BitVec 64) :
    sp - 16#64 - BitVec.ofNat 64 sphincsStackSize = sp - BitVec.ofNat 64 wrapperStackSize := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, wrapperStackSize, sphincsStackSize,
    NativeRustcArm.SphincsVerifyProof.sphincsStack]
  have := sp.isLt
  omega

private theorem frame_addr_add (sp : BitVec 64) (i : Nat) :
    sp - BitVec.ofNat 64 wrapperStackSize + BitVec.ofNat 64 (sphincsStackSize + i) =
      sp - 16#64 + BitVec.ofNat 64 i := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat, wrapperStackSize,
    sphincsStackSize, NativeRustcArm.SphincsVerifyProof.sphincsStack]
  have := sp.isLt
  omega

private theorem apart_sub_16 {a sp : BitVec 64} {n : Nat} (hsp : wrapperStackSize ≤ sp.toNat)
    (h : Apart a n (sp - BitVec.ofNat 64 wrapperStackSize) wrapperStackSize) :
    Apart a n (sp - 16#64) 16 ∧ Apart a n (sp - 16#64 - BitVec.ofNat 64 sphincsStackSize) sphincsStackSize := by
  have h16 : (sp - 16#64).toNat = sp.toNat - 16 := toNat_sub_small (by
    simp only [wrapperStackSize, sphincsStackSize, NativeRustcArm.SphincsVerifyProof.sphincsStack] at hsp
    omega)
  have hw : (sp - BitVec.ofNat 64 wrapperStackSize).toNat = sp.toNat - wrapperStackSize :=
    toNat_sub_small hsp
  rw [sub_sub_16]
  unfold Apart at h ⊢
  rw [hw] at h
  rw [h16, hw]
  simp only [wrapperStackSize, sphincsStackSize, NativeRustcArm.SphincsVerifyProof.sphincsStack] at hsp h ⊢
  omega

private theorem inRange_split {sp p : BitVec 64} (hsp : wrapperStackSize ≤ sp.toNat)
    (hp : ¬ InRange (sp - BitVec.ofNat 64 wrapperStackSize) wrapperStackSize p) :
    ¬ InRange (sp - 16#64) 16 p ∧
    ¬ InRange (sp - 16#64 - BitVec.ofNat 64 sphincsStackSize) sphincsStackSize p := by
  have hspLt := sp.isLt
  have h16 : (sp - 16#64).toNat = sp.toNat - 16 := toNat_sub_small (by
    simp only [wrapperStackSize, sphincsStackSize, NativeRustcArm.SphincsVerifyProof.sphincsStack] at hsp
    omega)
  have hw : (sp - BitVec.ofNat 64 wrapperStackSize).toNat = sp.toNat - wrapperStackSize :=
    toNat_sub_small hsp
  have hnwW : (sp - BitVec.ofNat 64 wrapperStackSize).toNat + wrapperStackSize ≤ 2 ^ 64 := by
    rw [hw]; omega
  have hnw16 : (sp - 16#64).toNat + 16 ≤ 2 ^ 64 := by rw [h16]; omega
  have hnwC : (sp - BitVec.ofNat 64 wrapperStackSize).toNat + sphincsStackSize ≤ 2 ^ 64 := by
    rw [hw]; simp only [wrapperStackSize, sphincsStackSize, NativeRustcArm.SphincsVerifyProof.sphincsStack] at hsp ⊢; omega
  rw [sub_sub_16]
  rw [inRange_iff hnwW] at hp
  rw [inRange_iff hnw16, inRange_iff hnwC]
  rw [hw] at hp
  rw [h16, hw]
  simp only [wrapperStackSize, sphincsStackSize, NativeRustcArm.SphincsVerifyProof.sphincsStack] at hsp hp ⊢
  constructor
  · rintro ⟨h1, h2⟩; exact hp ⟨by omega, by omega⟩
  · rintro ⟨h1, h2⟩; exact hp ⟨by omega, by omega⟩

private theorem bytesAt_of_sameOutside {d₁ d₂ : DataMem} {a b : BitVec 64} {bs : List UInt8}
    {n : Nat} (hb : BytesAt d₁ a bs) (hnwA : NoWrap a bs.length) (hnwB : NoWrap b n)
    (hap : Apart a bs.length b n) (hsame : SameOutside d₁ d₂ (InRange b n)) :
    BytesAt d₂ a bs := by
  intro i hi
  unfold NoWrap at hnwA hnwB
  rw [hsame _ (fun hr => by
    rw [inRange_iff hnwB] at hr
    have hadd : (a + BitVec.ofNat 64 i).toNat = a.toNat + i := toNat_add_small (by omega)
    rw [hadd] at hr
    unfold Apart at hap
    omega)]
  exact hb i hi

private theorem WrapperReadOnlyBuf.restrict {d : DataMem} {addr : BitVec 64} {bytes : List UInt8}
    {initState : MachineData}
    (h : WrapperReadOnlyBuf d addr bytes initState)
    {areas : List (BitVec 64 × Nat)} (ha : (addr, bytes.length) ∈ areas) :
    WrapperReadOnlyBuf (restrictMemory d areas) addr bytes
      { initState with dmem := restrictMemory d areas } :=
  ⟨h.1.restrict ha, h.2.1, h.2.2⟩

/-- Lift `verify_confined_aux` to any superset memory `m1.dmem` via `Eventually.frame_restrict`. -/
private theorem verify_confined_framed [NativeRustcArm.Host]
    {kVerify kMemcpy kMemset kKeccakF kUpdate kFinalize kHash kWots kTree : Nat}
    (hpVerify : Placed Sphincs.SphincsVerify.code kVerify)
    (hpMemcpy : Placed Common.Memcpy.code kMemcpy)
    (hpMemset : Placed Common.Memset.code kMemset)
    (hpKeccakF : Placed Common.KeccakF.code kKeccakF)
    (hpUpdate : Placed Common.Update.code kUpdate)
    (hpFinalize : Placed Common.Finalize.code kFinalize)
    (hpHash : Placed Common.Hash.code kHash)
    (hpWots : Placed Sphincs.WotsLeaf.code kWots)
    (hpTree : Placed Sphincs.TreeFold.code kTree)
    (pkBytes : Vector UInt8 pkSize) (msgBytes : Vector UInt8 msgSize) (sigBytes : Vector UInt8 sigSize)
    (m1 : MachineData)
    (hStackOk : StackOk m1 sphincsStackSize)
    (hRoundConsts : ReadOnlyBuf m1.dmem roundConstsAddr roundConstsBytes m1 sphincsStackSize)
    (hFrame : ReadOnlyBuf m1.dmem frameCtxAddr frameCtxBytes m1 sphincsStackSize)
    (hPkBuf : ReadOnlyBuf m1.dmem m1.regs.X0.toBitVec pkBytes.toList m1 sphincsStackSize)
    (hMsgBuf : ReadOnlyBuf m1.dmem m1.regs.X1.toBitVec msgBytes.toList m1 sphincsStackSize)
    (hSigBuf : ReadOnlyBuf m1.dmem m1.regs.X2.toBitVec sigBytes.toList m1 sphincsStackSize) :
    Eventually (step1 NativeRustcArm.Host.exe)
      (fun st ↦
        st.pc = returnAddrOf m1 ∧
        st.data.regs.X0 = (if _root_.Sphincs.verify ⟨pkBytes⟩ ⟨msgBytes⟩ ⟨sigBytes⟩
          then 1 else 0) ∧
        SameOutside m1.dmem st.data.dmem (InRange (stackBottomAddr m1 sphincsStackSize) sphincsStackSize) ∧
        CalleeSavedAndMemKept m1 st.data)
      ⟨m1, label NativeRustcArm.Sphincs.SphincsVerify.entryLabel⟩ := by
  have ⟨_, hev⟩ := verify_confined_aux hpVerify hpMemcpy hpMemset hpKeccakF hpUpdate hpFinalize hpHash hpWots hpTree
    pkBytes msgBytes sigBytes m1 hStackOk hRoundConsts hFrame hPkBuf hMsgBuf hSigBuf
  refine Eventually.mono (Eventually.frame_restrict hev) ?_
  intro st₂ ⟨d₁', hframe, hpc, hx0, hsame, ⟨hregs, hsp, _⟩⟩
  refine ⟨hpc, hx0, ?_, ⟨hregs, hsp, ?_⟩⟩
  · intro p hp
    cases hd0 : (restrictMemory m1.dmem _).get? p with
    | none => exact hframe.out p hd0
    | some b =>
      have hsub := restrictMemory_sub m1.dmem _ p b hd0
      have hs := hsame p hp
      rw [hd0] at hs
      rw [hframe.sub p b hs, hsub]
  · intro p hp
    cases hd0 : (restrictMemory m1.dmem _).get? p with
    | none => rw [hframe.out p hd0]; exact hp
    | some b =>
      cases hd1 : d₁'.get? p with
      | none =>
        have hnone := (hframe.dom p).mp hd1
        rw [hd0] at hnone; cases hnone
      | some b' => rw [hframe.sub p b' hd1]; rfl

private def calleeSavedList : List XReg :=
  [.X19, .X20, .X21, .X22, .X23, .X24, .X25, .X26, .X27, .X28, .X29]

private theorem low_W64 (x : BitVec 64) : low .W64 x = x := by
  apply BitVec.eq_of_toNat_eq
  simp [low, RegWidth.bits, BitVec.take]

private theorem mem_calleeSavedList {r : XReg} (h : calleeSaved r = true) : r ∈ calleeSavedList := by
  cases r <;> simp [calleeSaved, calleeSavedList] at h ⊢

private theorem env_load_bytes8 {env : Env} {off : Nat} {x : BitVec 64}
    (hget : ∀ i < 8, env.mem0.get? (env.base 0 + BitVec.ofNat 64 (off + i)) = some (Sym.byteOf x i)) :
    env.load 0 off 8 = x := by
  unfold Env.load
  have hmap : (List.range 8).map (fun i => (env.mem0.get? (env.base 0 + BitVec.ofNat 64 (off + i))).getD 0) =
      (List.range 8).map (fun i => Sym.byteOf x i) :=
    List.map_congr_left fun i hi => by
      rw [List.mem_range] at hi
      rw [hget i hi]; rfl
  rw [hmap]
  have hof := Sym.ofBytes_byteOf x 0 8
  simp only [Nat.zero_add, Nat.mul_zero, Nat.pow_zero, Nat.div_one,
    Nat.mod_eq_of_lt x.isLt] at hof
  rw [hof]
  simp

/-- Common epilogue after `sphincs_verify` returns into `b1`/`b10` of an AArch64 wrapper:
checks `cmp x0, #1; cset w0, eq/ne; ldp x29, x30, [sp], #16; ret`. -/
private theorem arm_wrapper_epilogue [NativeRustcArm.Host]
    {m0 m2 : MachineData} {k : Nat} {st2pc : Int64} {b : List Directive} {S' : SState} {x0Sym : Sym}
    (hbInfix : b.IsInfixAt (NativeRustcArm.Host.prog) k)
    (hrun : exec b sAfterCall = some (S', .ret))
    (hS'mem : S'.mem = [])
    (hS'sp : S'.sp = .ptr 0 16)
    (hS'x29 : S'.reg .X29 = some (.load 0 0 8))
    (hS'x30 : S'.reg .X30 = some (.load 0 8 8))
    (hS'x0 : S'.reg .X0 = some x0Sym)
    (hS'saved : ∀ r ∈ calleeSavedList, r ≠ .X29 → S'.reg r = some (.reg r))
    (hsp0 : wrapperStackSize ≤ m0.regs.SP.toBitVec.toNat)
    (hal0 : m0.regs.SP.toBitVec.toNat % 16 = 0)
    (hMap16 : Mapped m2.dmem (m0.regs.SP.toBitVec - 16#64) 16)
    (hFrameBytes : BytesAt m2.dmem (m0.regs.SP.toBitVec - 16#64)
      (bytes8 m0.regs.X29.toBitVec ++ bytes8 m0.regs.X30.toBitVec))
    (hm2sp : m2.regs.SP = UInt64.ofBitVec (m0.regs.SP.toBitVec - 16#64))
    (hm2pc : st2pc = NativeRustcArm.Host.addrOf k)
    (hm2regs : ∀ r, calleeSaved r = true → r ≠ .X29 → m2.regs.getXReg r = m0.regs.getXReg r)
    (h02same : SameOutside m0.dmem m2.dmem (InRange (stackBottomAddr m0 wrapperStackSize) wrapperStackSize))
    (h02kept : Kept m0.dmem m2.dmem)
    {outVal : UInt64}
    (hOut : ∀ env, env.regs .X0 = m2.regs.X0.toBitVec → UInt64.ofBitVec (x0Sym.eval env) = outVal) :
    Eventually (step1 NativeRustcArm.Host.exe)
      (fun st ↦
        st.pc = returnAddrOf m0 ∧
        st.data.regs.X0 = outVal ∧
        SameOutside m0.dmem st.data.dmem (InRange (stackBottomAddr m0 wrapperStackSize) wrapperStackSize) ∧
        CalleeSavedAndMemKept m0 st.data)
      ⟨m2, st2pc⟩ := by
  have h16 : (m0.regs.SP.toBitVec - 16#64).toNat = m0.regs.SP.toBitVec.toNat - 16 :=
    toNat_sub_small (by
      simp only [wrapperStackSize, sphincsStackSize, NativeRustcArm.SphincsVerifyProof.sphincsStack] at hsp0
      omega)
  have hnw16 : NoWrap (m0.regs.SP.toBitVec - 16#64) 16 := by
    show (m0.regs.SP.toBitVec - 16#64).toNat + 16 ≤ 2 ^ 64
    rw [h16]; have := m0.regs.SP.toBitVec.isLt; omega
  let env2 := Env.ofMachine m2 [(m0.regs.SP.toBitVec - 16#64, 16)]
  have hwf2 : env2.WF := Env.wf_of ⟨⟨hMap16, hnw16⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hb2 : env2.base 0 = m0.regs.SP.toBitVec - 16#64 := Env.base_ofMachine m2 _ _ rfl
  have hm2 : Match env2 sAfterCall m2 :=
    match_ofMachine ⟨rfl, fun _ => by rw [h16]; omega, trivial⟩
      (by simp only [Sym.eval, hm2sp]; simp) trivial trivial trivial trivial
  have hload29 : env2.load 0 0 8 = m0.regs.X29.toBitVec := env_load_bytes8 fun i hi => by
    have h := hFrameBytes i (by simp [bytes8_length]; omega)
    have hlen : (bytes8 m0.regs.X29.toBitVec).length = 8 := bytes8_length _
    rw [List.getElem_append_left (by omega)] at h
    rw [hb2]
    simpa [env2, Env.ofMachine, bytes8, Std.ExtHashMap.get?_eq_getElem?] using h
  have hload30 : env2.load 0 8 8 = m0.regs.X30.toBitVec := env_load_bytes8 fun i hi => by
    have h := hFrameBytes (8 + i) (by simp [bytes8_length]; omega)
    have hlen : (bytes8 m0.regs.X29.toBitVec).length = 8 := bytes8_length _
    rw [List.getElem_append_right (by omega)] at h
    rw [hb2]
    simpa [env2, Env.ofMachine, bytes8, hlen, Std.ExtHashMap.get?_eq_getElem?] using h
  refine exec_at hbInfix hrun hwf2 hm2pc hm2 fun st3 hm3 hpc3 => .done _ ?_
  have hdmem3 : st3.data.dmem = m2.dmem := hm3.dmem_eq hwf2 hS'mem
  have hx30 : st3.data.regs.X30 = m0.regs.X30 := by
    have h := hm3.regs .X30 _ hS'x30
    simp only [Sym.eval, hload30] at h
    exact UInt64.eq_of_toBitVec_eq (by simpa [Reg64s.getXReg] using h)
  have hx29 : st3.data.regs.X29 = m0.regs.X29 := by
    have h := hm3.regs .X29 _ hS'x29
    simp only [Sym.eval, hload29] at h
    exact UInt64.eq_of_toBitVec_eq (by simpa [Reg64s.getXReg] using h)
  have hsp3 : st3.data.regs.SP = m0.regs.SP := by
    have h := hm3.sp
    rw [hS'sp] at h
    simp only [Sym.eval, hb2] at h
    exact UInt64.eq_of_toBitVec_eq (by simpa [BitVec.sub_add_cancel] using h)
  have hx0 : st3.data.regs.X0 = outVal := by
    have h := hm3.regs .X0 x0Sym hS'x0
    rw [← hOut env2 rfl]
    exact UInt64.eq_of_toBitVec_eq (by simpa [Reg64s.getXReg] using h)
  refine ⟨?_, hx0, ?_, ?_, hsp3, ?_⟩
  · simp only [PcOk] at hpc3
    unfold returnAddrOf
    unfold retOf at hpc3 ⊢
    rw [hpc3, hx30]
  · intro p hp
    rw [hdmem3]
    exact h02same p hp
  · intro r hr
    by_cases h29 : r = .X29
    · subst h29; exact hx29
    · have h := hm3.regs r _ (hS'saved r (mem_calleeSavedList hr) h29)
      have hreg : st3.data.regs.getXReg r = m2.regs.getXReg r :=
        UInt64.eq_of_toBitVec_eq (by simpa [Sym.eval, env2, Env.ofMachine] using h)
      exact hreg.trans (hm2regs r hr h29)
  · intro p hp
    rw [hdmem3]
    exact h02kept p hp

/-- `verify_bool_confined` with its hypotheses written out. -/
private theorem verify_bool_confined_aux [NativeRustcArm.Host]
    {kBool kVerify kMemcpy kMemset kKeccakF kUpdate kFinalize kHash kWots kTree : Nat}
    (hpBool : Placed Bool.code kBool)
    (hpVerify : Placed Sphincs.SphincsVerify.code kVerify)
    (hpMemcpy : Placed Common.Memcpy.code kMemcpy)
    (hpMemset : Placed Common.Memset.code kMemset)
    (hpKeccakF : Placed Common.KeccakF.code kKeccakF)
    (hpUpdate : Placed Common.Update.code kUpdate)
    (hpFinalize : Placed Common.Finalize.code kFinalize)
    (hpHash : Placed Common.Hash.code kHash)
    (hpWots : Placed Sphincs.WotsLeaf.code kWots)
    (hpTree : Placed Sphincs.TreeFold.code kTree)
    (pkBytes : Vector UInt8 pkSize) (msgBytes : Vector UInt8 msgSize) (sigBytes : Vector UInt8 sigSize)
    (initState : MachineData)
    (hStackOk : StackOk initState wrapperStackSize)
    (hRoundConsts : WrapperReadOnlyBuf initState.dmem roundConstsAddr roundConstsBytes initState)
    (hFrame : WrapperReadOnlyBuf initState.dmem frameCtxAddr frameCtxBytes initState)
    (hPkBuf : WrapperReadOnlyBuf initState.dmem initState.regs.X0.toBitVec pkBytes.toList initState)
    (hMsgBuf : WrapperReadOnlyBuf initState.dmem initState.regs.X1.toBitVec msgBytes.toList initState)
    (hSigBuf : WrapperReadOnlyBuf initState.dmem initState.regs.X2.toBitVec sigBytes.toList initState) :
    let allowedRegions := [
      (stackBottomAddr initState wrapperStackSize, wrapperStackSize),
      (initState.regs.X0.toBitVec, pkSize), (initState.regs.X1.toBitVec, msgSize),
      (initState.regs.X2.toBitVec, sigSize),
      (roundConstsAddr, roundConstsSize),
      (frameCtxAddr, frameCtxSize)]
    let confinedState := { initState with dmem := restrictMemory initState.dmem allowedRegions }
    (∀ addr, ¬ InRegions allowedRegions addr → confinedState.dmem.get? addr = none) ∧
    Eventually (step1 NativeRustcArm.Host.exe)
      (fun finalState ↦
        finalState.pc = returnAddrOf confinedState ∧
        finalState.data.regs.X0 = (if _root_.Sphincs.verify ⟨pkBytes⟩ ⟨msgBytes⟩ ⟨sigBytes⟩
          then 1 else 0) ∧
        SameOutside confinedState.dmem finalState.data.dmem
          (InRange (stackBottomAddr confinedState wrapperStackSize) wrapperStackSize) ∧
        CalleeSavedAndMemKept confinedState finalState.data)
      ⟨confinedState, label Bool.entryLabel⟩ := by
  dsimp only
  let allowedRegions := [
    (stackBottomAddr initState wrapperStackSize, wrapperStackSize),
    (initState.regs.X0.toBitVec, pkSize), (initState.regs.X1.toBitVec, msgSize),
    (initState.regs.X2.toBitVec, sigSize),
    (roundConstsAddr, roundConstsSize),
    (frameCtxAddr, frameCtxSize)]
  let m0 : MachineData := { initState with dmem := restrictMemory initState.dmem allowedRegions }
  refine ⟨fun addr hOut => restrictMemory_outside initState.dmem hOut, ?_⟩
  have hStack0 : StackOk m0 wrapperStackSize :=
    ⟨hStackOk.1, hStackOk.2.1, hStackOk.2.2.restrict (List.mem_cons_self)⟩
  have hRC0 := hRoundConsts.restrict (areas := allowedRegions) (by change (roundConstsAddr, roundConstsSize) ∈ allowedRegions; simp [allowedRegions])
  have hFR0 := hFrame.restrict (areas := allowedRegions) (by simp [allowedRegions, frameCtxBytes_length])
  have hPk0 := hPkBuf.restrict (areas := allowedRegions) (by simp [allowedRegions, pkBytes.length_toList])
  have hMsg0 := hMsgBuf.restrict (areas := allowedRegions) (by simp [allowedRegions, msgBytes.length_toList])
  have hSig0 := hSigBuf.restrict (areas := allowedRegions) (by simp [allowedRegions, sigBytes.length_toList])
  have hEntry := hpBool.label Bool.entry_at
  rw [hEntry, Bool.entryOffset, Nat.add_zero]
  have hal0 : m0.regs.SP.toBitVec.toNat % 16 = 0 := hStack0.1
  have hsp0 : wrapperStackSize ≤ m0.regs.SP.toBitVec.toNat := hStack0.2.1
  have h16 : (m0.regs.SP.toBitVec - 16#64).toNat = m0.regs.SP.toBitVec.toNat - 16 :=
    toNat_sub_small (by
      simp only [wrapperStackSize, sphincsStackSize, NativeRustcArm.SphincsVerifyProof.sphincsStack] at hsp0
      omega)
  have hnw16 : NoWrap (m0.regs.SP.toBitVec - 16#64) 16 := by
    show (m0.regs.SP.toBitVec - 16#64).toNat + 16 ≤ 2 ^ 64
    rw [h16]; have := m0.regs.SP.toBitVec.isLt; omega
  have hMap16_0 : Mapped m0.dmem (m0.regs.SP.toBitVec - 16#64) 16 := fun i hi => by
    have h := hStack0.2.2 (sphincsStackSize + i) (by unfold wrapperStackSize; omega)
    rwa [frame_addr_add] at h
  let env0 := Env.ofMachine m0 [(m0.regs.SP.toBitVec - 16#64, 16)]
  have hwf0 : env0.WF := Env.wf_of ⟨⟨hMap16_0, hnw16⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hb0 : env0.base 0 = m0.regs.SP.toBitVec - 16#64 := Env.base_ofMachine m0 _ _ rfl
  have hm0 : Match env0 sCall m0 :=
    match_ofMachine ⟨rfl, fun _ => by rw [h16]; omega, trivial⟩
      (by simp only [Sym.eval]; exact (BitVec.sub_add_cancel _ _).symm)
      trivial trivial trivial trivial
  refine exec_then (infix_of Bool.b0_in_code (by simp [Bool.b0]) hpBool) bool_b0 hwf0 hm0
    fun st1 hm1 hpc1 => ?_
  obtain ⟨m1, pc1⟩ := st1
  obtain ⟨hpc1_call, hpc1_ret⟩ := hpc1
  have h01same : SameOutside m0.dmem m1.dmem (InRange (m0.regs.SP.toBitVec - 16#64) 16) := by
    intro p hp
    refine hm1.get?_mem0 hwf0 fun hw => hp ?_
    rw [inRange_iff hnw16]
    have hmem : ∀ w ∈ (match exec Bool.b0 sCall with | some (S', _) => S'.mem | none => []),
        w.r = 0 ∧ w.off + w.n ≤ 16 := by decide +kernel
    rw [bool_b0] at hmem
    obtain ⟨w, hwm, b, sz, hreg, hle1, hlt2⟩ := hw
    obtain ⟨hr0, hle⟩ := hmem w hwm
    rw [hr0] at hreg
    simp only [env0, Env.ofMachine, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hreg
    obtain ⟨rfl, rfl⟩ := hreg
    omega
  have h01kept : Kept m0.dmem m1.dmem := hm1.kept hwf0
  have hm1sp : m1.regs.SP = UInt64.ofBitVec (m0.regs.SP.toBitVec - 16#64) := by
    have h := hm1.sp
    simp only [Sym.eval, hb0] at h
    exact UInt64.eq_of_toBitVec_eq (by simpa using h)
  have hm1x0 : m1.regs.X0 = m0.regs.X0 := UInt64.eq_of_toBitVec_eq (by simpa [Sym.eval, Reg64s.getXReg, env0, Env.ofMachine] using hm1.regs .X0 _ rfl)
  have hm1x1 : m1.regs.X1 = m0.regs.X1 := UInt64.eq_of_toBitVec_eq (by simpa [Sym.eval, Reg64s.getXReg, env0, Env.ofMachine] using hm1.regs .X1 _ rfl)
  have hm1x2 : m1.regs.X2 = m0.regs.X2 := UInt64.eq_of_toBitVec_eq (by simpa [Sym.eval, Reg64s.getXReg, env0, Env.ofMachine] using hm1.regs .X2 _ rfl)
  have hm1regs : ∀ r, calleeSaved r = true → r ≠ .X29 → m1.regs.getXReg r = m0.regs.getXReg r := by
    intro r hr h29
    have hall : ∀ r ∈ calleeSavedList, r ≠ .X29 →
        (match exec Bool.b0 sCall with | some (S', _) => S'.reg r | none => none) = some (.reg r) := by
      decide +kernel
    rw [bool_b0] at hall
    exact UInt64.eq_of_toBitVec_eq (by simpa [Sym.eval, env0, Env.ofMachine] using hm1.regs r _ (hall r (mem_calleeSavedList hr) h29))
  have hFrame1 : BytesAt m1.dmem (m0.regs.SP.toBitVec - 16#64)
      (bytes8 m0.regs.X29.toBitVec ++ bytes8 m0.regs.X30.toBitVec) := by
    have hb29 : BytesAt m1.dmem (m0.regs.SP.toBitVec - 16#64 + BitVec.ofNat 64 0) (bytes8 m0.regs.X29.toBitVec) :=
      hm1.bytesAt_write (r := 0) (o := 0) (n := 8) (b := m0.regs.SP.toBitVec - 16#64) (sz := 16)
        (v := .reg .X29) rfl (by omega) (by decide +kernel)
    have hb30 : BytesAt m1.dmem (m0.regs.SP.toBitVec - 16#64 + BitVec.ofNat 64 8) (bytes8 m0.regs.X30.toBitVec) :=
      hm1.bytesAt_write (r := 0) (o := 8) (n := 8) (b := m0.regs.SP.toBitVec - 16#64) (sz := 16)
        (v := .reg .X30) rfl (by omega) (by decide +kernel)
    intro i hi
    have hi16 : i < 16 := by simpa [bytes8_length] using hi
    have hlen : (bytes8 m0.regs.X29.toBitVec).length = 8 := bytes8_length _
    by_cases h8 : i < 8
    · rw [List.getElem_append_left (by omega)]
      simpa using hb29 i (by rw [bytes8_length]; omega)
    · rw [List.getElem_append_right (by omega)]
      have h := hb30 (i - 8) (by rw [bytes8_length]; omega)
      have haddr : m0.regs.SP.toBitVec - 16#64 + BitVec.ofNat 64 8 + BitVec.ofNat 64 (i - 8) =
          m0.regs.SP.toBitVec - 16#64 + BitVec.ofNat 64 i := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 8 + (i - 8) = i by omega]
      simpa [haddr, hlen] using h
  have hStack1 : StackOk m1 sphincsStackSize := by
    refine ⟨?_, ?_, ?_⟩
    · change m1.regs.SP.toBitVec.toNat % 16 = 0
      rw [hm1sp, UInt64.toBitVec_ofBitVec, h16]; omega
    · change sphincsStackSize ≤ m1.regs.SP.toBitVec.toNat
      rw [hm1sp, UInt64.toBitVec_ofBitVec, h16]
      simp only [wrapperStackSize, sphincsStackSize, NativeRustcArm.SphincsVerifyProof.sphincsStack] at hsp0 ⊢
      omega
    · intro i hi
      rw [hm1sp, UInt64.toBitVec_ofBitVec, sub_sub_16]
      exact h01kept _ (hStack0.2.2 i (by unfold wrapperStackSize; omega))
  have mkRO : ∀ {a bs}, WrapperReadOnlyBuf m0.dmem a bs m0 →
      ReadOnlyBuf m1.dmem a bs m1 sphincsStackSize := fun {a bs} hro => by
    have ⟨hap16, hapC⟩ := apart_sub_16 hsp0 hro.2.2
    refine ⟨bytesAt_of_sameOutside hro.1 hro.2.1 hnw16 hap16 h01same, hro.2.1, ?_⟩
    simpa [stackBottomAddr, stackBelow, hm1sp] using hapC
  have hCall := verify_confined_framed hpVerify hpMemcpy hpMemset hpKeccakF hpUpdate hpFinalize hpHash hpWots hpTree
    pkBytes msgBytes sigBytes m1 hStack1 (mkRO hRC0) (mkRO hFR0)
    (by rw [hm1x0]; exact mkRO hPk0) (by rw [hm1x1]; exact mkRO hMsg0) (by rw [hm1x2]; exact mkRO hSig0)
  rw [← hpc1_call] at hCall
  refine Eventually.bind hCall fun st2 ⟨hpc2, hx02, h12same, ⟨h12regs, h12sp, h12kept⟩⟩ => ?_
  have hpc2' : st2.pc = NativeRustcArm.Host.addrOf (kBool + Bool.b1Offset) := by
    unfold returnAddrOf at hpc2
    rw [hpc2, hpc1_ret]; rfl
  have hnwC : NoWrap (m0.regs.SP.toBitVec - 16#64 - BitVec.ofNat 64 sphincsStackSize) sphincsStackSize := by
    rw [sub_sub_16]
    show (m0.regs.SP.toBitVec - BitVec.ofNat 64 wrapperStackSize).toNat + sphincsStackSize ≤ 2 ^ 64
    rw [toNat_sub_small hsp0]
    have := m0.regs.SP.toBitVec.isLt
    simp only [wrapperStackSize, sphincsStackSize, NativeRustcArm.SphincsVerifyProof.sphincsStack] at hsp0 ⊢
    omega
  have hap16C : Apart (m0.regs.SP.toBitVec - 16#64) 16
      (m0.regs.SP.toBitVec - 16#64 - BitVec.ofNat 64 sphincsStackSize) sphincsStackSize := by
    rw [sub_sub_16]
    unfold Apart
    rw [h16, toNat_sub_small hsp0]
    simp only [wrapperStackSize, sphincsStackSize, NativeRustcArm.SphincsVerifyProof.sphincsStack] at hsp0 ⊢
    omega
  have h12same' : SameOutside m1.dmem st2.data.dmem
      (InRange (m0.regs.SP.toBitVec - 16#64 - BitVec.ofNat 64 sphincsStackSize) sphincsStackSize) := by
    simpa [stackBottomAddr, stackBelow, hm1sp] using h12same
  have hFrame2 : BytesAt st2.data.dmem (m0.regs.SP.toBitVec - 16#64)
      (bytes8 m0.regs.X29.toBitVec ++ bytes8 m0.regs.X30.toBitVec) :=
    bytesAt_of_sameOutside hFrame1 (by simpa [bytes8_length] using hnw16) hnwC
      (by simpa [bytes8_length] using hap16C) h12same'
  have hMap16_2 : Mapped st2.data.dmem (m0.regs.SP.toBitVec - 16#64) 16 := fun i hi =>
    h12kept _ (h01kept _ (hMap16_0 i hi))
  have h02same : SameOutside m0.dmem st2.data.dmem
      (InRange (stackBottomAddr m0 wrapperStackSize) wrapperStackSize) := by
    intro p hp
    have ⟨hp16, hpC⟩ := inRange_split hsp0 hp
    exact (h12same' p hpC).trans (h01same p hp16)
  have h02kept : Kept m0.dmem st2.data.dmem := fun p hp => h12kept p (h01kept p hp)
  have hm2sp : st2.data.regs.SP = UInt64.ofBitVec (m0.regs.SP.toBitVec - 16#64) :=
    h12sp.trans hm1sp
  have hm2regs : ∀ r, calleeSaved r = true → r ≠ .X29 → st2.data.regs.getXReg r = m0.regs.getXReg r :=
    fun r hr h29 => (h12regs r hr).trans (hm1regs r hr h29)
  refine arm_wrapper_epilogue (infix_of Bool.b1_in_code (by simp [Bool.b1]) hpBool) bool_b1
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl (by decide +kernel) hsp0 hal0 hMap16_2 hFrame2 hm2sp hpc2' hm2regs h02same h02kept ?_
  intro env hregs
  simp only [Sym.eval, SBool.eval, CmpOp.apply, low_W64, hregs, hx02]
  cases _root_.Sphincs.verify ⟨pkBytes⟩ ⟨msgBytes⟩ ⟨sigBytes⟩ <;> decide +kernel

private structure ArgsKept (m0 m : MachineData) : Prop where
  x0 : m.regs.X0 = m0.regs.X0
  x1 : m.regs.X1 = m0.regs.X1
  x2 : m.regs.X2 = m0.regs.X2
  x3 : m.regs.X3 = m0.regs.X3
  x4 : m.regs.X4 = m0.regs.X4
  x5 : m.regs.X5 = m0.regs.X5
  x30 : m.regs.X30 = m0.regs.X30

private theorem ArgsKept.refl (m : MachineData) : ArgsKept m m :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Helper advancing one register-only branch block of `sphincs_verify_checked`. -/
private theorem stepRegBlock [NativeRustcArm.Host] {kChk off : Nat} {b : List Directive}
    {S' : SState} {c : SBool} {tgt : Label} {m0 : MachineData} {st : MachineState} {R : MachineState → Prop}
    (hpChk : Placed Checked.code kChk)
    (hinf : b.IsInfixAt Checked.code off) (hne : b ≠ [])
    (hrun : exec b sNone = some (S', .cond c tgt))
    (hmem : S'.mem = []) (hsp : S'.sp = .sp)
    (hsav : ∀ r ∈ calleeSavedList, S'.reg r = some (.reg r))
    (hargs : ∀ r ∈ [XReg.X0, .X1, .X2, .X3, .X4, .X5, .X30], S'.reg r = some (.reg r))
    (hpc : st.pc = NativeRustcArm.Host.addrOf (kChk + off))
    (hstd : st.data.dmem = m0.dmem)
    (hs0 : CalleeSavedAndMemKept m0 st.data)
    (ha0 : ArgsKept m0 st.data)
    (cont : ∀ st',
      st'.data.dmem = m0.dmem →
      CalleeSavedAndMemKept m0 st'.data →
      ArgsKept m0 st'.data →
      PcOk (Env.ofMachine st.data []) (.cond c tgt) (NativeRustcArm.Host.addrOf (kChk + off + b.length)) st' →
      Eventually (step1 NativeRustcArm.Host.exe) R st') :
    Eventually (step1 NativeRustcArm.Host.exe) R st := by
  refine exec_at (infix_of hinf hne hpChk) hrun (Env.wf_nil _) hpc (match_nil _) fun st' hm' hpc' => ?_
  have hd' : st'.data.dmem = m0.dmem := (hm'.dmem_eq (Env.wf_nil _) hmem).trans hstd
  have hs' : CalleeSavedAndMemKept m0 st'.data :=
    ⟨fun r hr => (UInt64.eq_of_toBitVec_eq (by simpa [Sym.eval, Env.ofMachine] using hm'.regs r _ (hsav r (mem_calleeSavedList hr)))).trans (hs0.1 r hr),
     (UInt64.eq_of_toBitVec_eq (by have h := hm'.sp; rw [hsp] at h; simpa [Sym.eval, Env.ofMachine] using h)).trans hs0.2.1,
     fun p hp => by rw [hd']; exact hp⟩
  have hget : ∀ r ∈ [XReg.X0, .X1, .X2, .X3, .X4, .X5, .X30], st'.data.regs.getXReg r = st.data.regs.getXReg r :=
    fun r hr => UInt64.eq_of_toBitVec_eq (by simpa [Sym.eval, Env.ofMachine] using hm'.regs r _ (hargs r hr))
  have ha' : ArgsKept m0 st'.data :=
    ⟨(hget .X0 (by simp)).trans ha0.x0, (hget .X1 (by simp)).trans ha0.x1,
     (hget .X2 (by simp)).trans ha0.x2, (hget .X3 (by simp)).trans ha0.x3,
     (hget .X4 (by simp)).trans ha0.x4, (hget .X5 (by simp)).trans ha0.x5,
     (hget .X30 (by simp)).trans ha0.x30⟩
  exact cont st' hd' hs' ha' (by simpa [Nat.add_assoc] using hpc')

/-- Helper finishing an error-return block of `sphincs_verify_checked`. -/
private theorem stepErrRet [NativeRustcArm.Host] {kChk off code : Nat} {b : List Directive}
    {S' : SState} {m0 : MachineData} {st : MachineState}
    (hpChk : Placed Checked.code kChk)
    (hinf : b.IsInfixAt Checked.code off) (hne : b ≠ [])
    (hrun : exec b sNone = some (S', .ret))
    (hmem : S'.mem = []) (hsp : S'.sp = .sp) (h30 : S'.reg .X30 = some (.reg .X30))
    (hsav : ∀ r ∈ calleeSavedList, S'.reg r = some (.reg r))
    (hx0 : S'.reg .X0 = some (.lit code))
    (hpc : st.pc = NativeRustcArm.Host.addrOf (kChk + off))
    (hst30 : st.data.regs.X30 = m0.regs.X30)
    (hstd : st.data.dmem = m0.dmem)
    (hs0 : CalleeSavedAndMemKept m0 st.data) :
    Eventually (step1 NativeRustcArm.Host.exe)
      (fun finalState ↦
        finalState.pc = returnAddrOf m0 ∧
        finalState.data.regs.X0 = UInt64.ofNat code ∧
        finalState.data.dmem = m0.dmem ∧
        CalleeSavedAndMemKept m0 finalState.data) st := by
  refine exec_at (infix_of hinf hne hpChk) hrun (Env.wf_nil _) hpc (match_nil _) fun st' hm' hpc' => .done _ ?_
  have hd : st'.data.dmem = m0.dmem := (hm'.dmem_eq (Env.wf_nil _) hmem).trans hstd
  have hx30' : st'.data.regs.X30 = m0.regs.X30 :=
    (UInt64.eq_of_toBitVec_eq (by simpa [Sym.eval, Reg64s.getXReg, Env.ofMachine] using hm'.regs .X30 _ h30)).trans hst30
  have hsp' : st'.data.regs.SP = m0.regs.SP := by
    have h := hm'.sp; rw [hsp] at h
    exact (UInt64.eq_of_toBitVec_eq (by simpa [Sym.eval, Env.ofMachine] using h)).trans hs0.2.1
  refine ⟨?_, ?_, hd, ?_, hsp', fun p hp => by rw [hd]; exact hp⟩
  · simp only [PcOk] at hpc'
    unfold returnAddrOf
    unfold retOf at hpc' ⊢
    rw [hpc', hx30']
  · have h := hm'.regs .X0 _ hx0
    apply UInt64.eq_of_toBitVec_eq
    change st'.data.regs.X0.toBitVec = BitVec.ofNat 64 code
    simpa [Sym.eval, Reg64s.getXReg] using h
  · intro r hr
    exact (UInt64.eq_of_toBitVec_eq (by simpa [Sym.eval, Env.ofMachine] using hm'.regs r _ (hsav r (mem_calleeSavedList hr)))).trans (hs0.1 r hr)

/-- `verify_checked_invalid` with its hypotheses written out. -/
private theorem verify_checked_invalid_aux [NativeRustcArm.Host]
    {kChk : Nat} (hpChk : Placed Checked.code kChk)
    (initState : MachineData) (errCode : Nat)
    (hErr : checkedErrorCode initState.regs.X0.toBitVec initState.regs.X1.toBitVec
      initState.regs.X2.toBitVec initState.regs.X3.toBitVec
      initState.regs.X4.toBitVec initState.regs.X5.toBitVec = some errCode) :
    let confinedState := { initState with dmem := restrictMemory initState.dmem [] }
    (∀ addr, confinedState.dmem.get? addr = none) ∧
    Eventually (step1 NativeRustcArm.Host.exe)
      (fun finalState ↦
        finalState.pc = returnAddrOf confinedState ∧
        finalState.data.regs.X0 = UInt64.ofNat errCode ∧
        finalState.data.dmem = confinedState.dmem ∧
        CalleeSavedAndMemKept confinedState finalState.data)
      ⟨confinedState, label Checked.entryLabel⟩ := by
  dsimp only
  let m0 : MachineData := { initState with dmem := restrictMemory initState.dmem [] }
  refine ⟨fun addr => restrictMemory_outside initState.dmem (by simp [ReadRegions]), ?_⟩
  have hEntry : Labels.label Checked.entryLabel = NativeRustcArm.Host.addrOf (kChk + Checked.b0Offset) := by
    simpa [Checked.entryOffset, Checked.b0Offset] using hpChk.label Checked.entry_at
  have hlbl10 : Labels.label Checked.label_10 = NativeRustcArm.Host.addrOf (kChk + Checked.b11Offset) := hpChk.label Checked.label_10_at
  have hlbl11 : Labels.label Checked.label_11 = NativeRustcArm.Host.addrOf (kChk + Checked.b12Offset) := hpChk.label Checked.label_11_at
  have hlbl12 : Labels.label Checked.label_12 = NativeRustcArm.Host.addrOf (kChk + Checked.b13Offset) := hpChk.label Checked.label_12_at
  have hlbl13 : Labels.label Checked.label_13 = NativeRustcArm.Host.addrOf (kChk + Checked.b14Offset) := hpChk.label Checked.label_13_at
  have hlbl14 : Labels.label Checked.label_14 = NativeRustcArm.Host.addrOf (kChk + Checked.b15Offset) := hpChk.label Checked.label_14_at
  have hlbl15 : Labels.label Checked.label_15 = NativeRustcArm.Host.addrOf (kChk + Checked.b16Offset) := hpChk.label Checked.label_15_at
  have hs0 : CalleeSavedAndMemKept m0 m0 := ⟨fun _ _ => rfl, rfl, fun _ h => h⟩
  have ha0 : ArgsKept m0 m0 := ArgsKept.refl m0
  unfold checkedErrorCode at hErr
  refine stepRegBlock hpChk Checked.b0_in_code (by simp [Checked.b0]) chk_b0 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hEntry rfl hs0 ha0 fun s1 hd1 hs1 ha1 hp1 => ?_
  by_cases h1 : initState.regs.X1.toBitVec = 0#64
  · simp only [h1, ↓reduceIte, Option.some.injEq] at hErr; subst hErr
    simp only [PcOk, SBool.eval, CmpOp.apply, low_W64, Sym.eval, Env.ofMachine, Reg64s.getXReg, h1, beq_self_eq_true, ↓reduceIte] at hp1
    exact stepErrRet hpChk Checked.b11_in_code (by simp [Checked.b11]) chk_b11 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (hp1.trans hlbl10) ha1.x30 hd1 hs1
  · simp only [h1, ↓reduceIte] at hErr
    simp only [PcOk, SBool.eval, CmpOp.apply, low_W64, Sym.eval, Env.ofMachine, Reg64s.getXReg, show (initState.regs.X1.toBitVec == 0#64) = false from beq_false_of_ne h1, Bool.false_eq_true, ↓reduceIte] at hp1
    refine stepRegBlock hpChk Checked.b1_in_code (by simp [Checked.b1]) chk_b1 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) hp1 hd1 hs1 ha1 fun s2 hd2 hs2 ha2 hp2 => ?_
    by_cases h2 : initState.regs.X0.toBitVec = 0#64
    · simp only [h2, ↓reduceIte, Option.some.injEq] at hErr; subst hErr
      have hx0 : s1.data.regs.X0.toBitVec = 0#64 := by rw [ha1.x0]; exact h2
      simp only [PcOk, SBool.eval, CmpOp.apply, low_W64, Sym.eval, Env.ofMachine, Reg64s.getXReg, hx0, beq_self_eq_true, ↓reduceIte] at hp2
      exact stepErrRet hpChk Checked.b12_in_code (by simp [Checked.b12]) chk_b12 (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (hp2.trans hlbl11) ha2.x30 hd2 hs2
    · simp only [h2, ↓reduceIte] at hErr
      have hx0 : (s1.data.regs.X0.toBitVec == 0#64) = false := beq_false_of_ne (by rw [ha1.x0]; exact h2)
      simp only [PcOk, SBool.eval, CmpOp.apply, low_W64, Sym.eval, Env.ofMachine, Reg64s.getXReg, hx0, Bool.false_eq_true, ↓reduceIte] at hp2
      refine stepRegBlock hpChk Checked.b2_in_code (by simp [Checked.b2]) chk_b2 (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) hp2 hd2 hs2 ha2 fun s3 hd3 hs3 ha3 hp3 => ?_
      split at hErr
      · next h3 =>
        cases hErr
        have hne : (s2.data.regs.X1.toBitVec == 40#64) = false := beq_false_of_ne (by rw [ha2.x1]; exact h3)
        simp only [PcOk, SBool.eval, CmpOp.apply, low_W64, Sym.eval, Env.ofMachine, Reg64s.getXReg, hne, Bool.not_false, ↓reduceIte] at hp3
        exact stepErrRet hpChk Checked.b11_in_code (by simp [Checked.b11]) chk_b11 (by decide +kernel)
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (hp3.trans hlbl10) ha3.x30 hd3 hs3
      · next h3 =>
        have heq : s2.data.regs.X1.toBitVec = 40#64 := by rw [ha2.x1]; exact Classical.not_not.mp h3
        simp only [PcOk, SBool.eval, CmpOp.apply, low_W64, Sym.eval, Env.ofMachine, Reg64s.getXReg, heq, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hp3
        refine stepRegBlock hpChk Checked.b3_in_code (by simp [Checked.b3]) chk_b3 (by decide +kernel)
          (by decide +kernel) (by decide +kernel) (by decide +kernel) hp3 hd3 hs3 ha3 fun s4 hd4 hs4 ha4 hp4 => ?_
        by_cases h4 : initState.regs.X3.toBitVec = 0#64
        · simp only [h4, ↓reduceIte, Option.some.injEq] at hErr; subst hErr
          have hx3 : s3.data.regs.X3.toBitVec = 0#64 := by rw [ha3.x3]; exact h4
          simp only [PcOk, SBool.eval, CmpOp.apply, low_W64, Sym.eval, Env.ofMachine, Reg64s.getXReg, hx3, beq_self_eq_true, ↓reduceIte] at hp4
          exact stepErrRet hpChk Checked.b13_in_code (by simp [Checked.b13]) chk_b13 (by decide +kernel)
            (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
            (hp4.trans hlbl12) ha4.x30 hd4 hs4
        · simp only [h4, ↓reduceIte] at hErr
          have hx3 : (s3.data.regs.X3.toBitVec == 0#64) = false := beq_false_of_ne (by rw [ha3.x3]; exact h4)
          simp only [PcOk, SBool.eval, CmpOp.apply, low_W64, Sym.eval, Env.ofMachine, Reg64s.getXReg, hx3, Bool.false_eq_true, ↓reduceIte] at hp4
          refine stepRegBlock hpChk Checked.b4_in_code (by simp [Checked.b4]) chk_b4 (by decide +kernel)
            (by decide +kernel) (by decide +kernel) (by decide +kernel) hp4 hd4 hs4 ha4 fun s5 hd5 hs5 ha5 hp5 => ?_
          by_cases h5 : initState.regs.X2.toBitVec = 0#64
          · simp only [h5, ↓reduceIte, Option.some.injEq] at hErr; subst hErr
            have hx2 : s4.data.regs.X2.toBitVec = 0#64 := by rw [ha4.x2]; exact h5
            simp only [PcOk, SBool.eval, CmpOp.apply, low_W64, Sym.eval, Env.ofMachine, Reg64s.getXReg, hx2, beq_self_eq_true, ↓reduceIte] at hp5
            exact stepErrRet hpChk Checked.b14_in_code (by simp [Checked.b14]) chk_b14 (by decide +kernel)
              (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
              (hp5.trans hlbl13) ha5.x30 hd5 hs5
          · simp only [h5, ↓reduceIte] at hErr
            have hx2 : (s4.data.regs.X2.toBitVec == 0#64) = false := beq_false_of_ne (by rw [ha4.x2]; exact h5)
            simp only [PcOk, SBool.eval, CmpOp.apply, low_W64, Sym.eval, Env.ofMachine, Reg64s.getXReg, hx2, Bool.false_eq_true, ↓reduceIte] at hp5
            refine stepRegBlock hpChk Checked.b5_in_code (by simp [Checked.b5]) chk_b5 (by decide +kernel)
              (by decide +kernel) (by decide +kernel) (by decide +kernel) hp5 hd5 hs5 ha5 fun s6 hd6 hs6 ha6 hp6 => ?_
            split at hErr
            · next h6 =>
              cases hErr
              have hne : (s5.data.regs.X3.toBitVec == 40#64) = false := beq_false_of_ne (by rw [ha5.x3]; exact h6)
              simp only [PcOk, SBool.eval, CmpOp.apply, low_W64, Sym.eval, Env.ofMachine, Reg64s.getXReg, hne, Bool.not_false, ↓reduceIte] at hp6
              exact stepErrRet hpChk Checked.b13_in_code (by simp [Checked.b13]) chk_b13 (by decide +kernel)
                (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
                (hp6.trans hlbl12) ha6.x30 hd6 hs6
            · next h6 =>
              have heq : s5.data.regs.X3.toBitVec = 40#64 := by rw [ha5.x3]; exact Classical.not_not.mp h6
              simp only [PcOk, SBool.eval, CmpOp.apply, low_W64, Sym.eval, Env.ofMachine, Reg64s.getXReg, heq, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hp6
              refine stepRegBlock hpChk Checked.b6_in_code (by simp [Checked.b6]) chk_b6 (by decide +kernel)
                (by decide +kernel) (by decide +kernel) (by decide +kernel) hp6 hd6 hs6 ha6 fun s7 hd7 hs7 ha7 hp7 => ?_
              by_cases h7 : initState.regs.X5.toBitVec = 0#64
              · simp only [h7, ↓reduceIte, Option.some.injEq] at hErr; subst hErr
                have hx5 : s6.data.regs.X5.toBitVec = 0#64 := by rw [ha6.x5]; exact h7
                simp only [PcOk, SBool.eval, CmpOp.apply, low_W64, Sym.eval, Env.ofMachine, Reg64s.getXReg, hx5, beq_self_eq_true, ↓reduceIte] at hp7
                exact stepErrRet hpChk Checked.b15_in_code (by simp [Checked.b15]) chk_b15 (by decide +kernel)
                  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
                  (hp7.trans hlbl14) ha7.x30 hd7 hs7
              · simp only [h7, ↓reduceIte] at hErr
                have hx5 : (s6.data.regs.X5.toBitVec == 0#64) = false := beq_false_of_ne (by rw [ha6.x5]; exact h7)
                simp only [PcOk, SBool.eval, CmpOp.apply, low_W64, Sym.eval, Env.ofMachine, Reg64s.getXReg, hx5, Bool.false_eq_true, ↓reduceIte] at hp7
                refine stepRegBlock hpChk Checked.b7_in_code (by simp [Checked.b7]) chk_b7 (by decide +kernel)
                  (by decide +kernel) (by decide +kernel) (by decide +kernel) hp7 hd7 hs7 ha7 fun s8 hd8 hs8 ha8 hp8 => ?_
                by_cases h8 : initState.regs.X4.toBitVec = 0#64
                · simp only [h8, ↓reduceIte, Option.some.injEq] at hErr; subst hErr
                  have hx4 : s7.data.regs.X4.toBitVec = 0#64 := by rw [ha7.x4]; exact h8
                  simp only [PcOk, SBool.eval, CmpOp.apply, low_W64, Sym.eval, Env.ofMachine, Reg64s.getXReg, hx4, beq_self_eq_true, ↓reduceIte] at hp8
                  exact stepErrRet hpChk Checked.b16_in_code (by simp [Checked.b16]) chk_b16 (by decide +kernel)
                    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
                    (hp8.trans hlbl15) ha8.x30 hd8 hs8
                · simp only [h8, ↓reduceIte] at hErr
                  have hx4 : (s7.data.regs.X4.toBitVec == 0#64) = false := beq_false_of_ne (by rw [ha7.x4]; exact h8)
                  simp only [PcOk, SBool.eval, CmpOp.apply, low_W64, Sym.eval, Env.ofMachine, Reg64s.getXReg, hx4, Bool.false_eq_true, ↓reduceIte] at hp8
                  refine stepRegBlock hpChk Checked.b8_in_code (by simp [Checked.b8]) chk_b8 (by decide +kernel)
                    (by decide +kernel) (by decide +kernel) (by decide +kernel) hp8 hd8 hs8 ha8 fun s9 hd9 hs9 ha9 hp9 => ?_
                  split at hErr
                  · next h9 =>
                    cases hErr
                    have hne : (s8.data.regs.X5.toBitVec == 6772#64) = false := beq_false_of_ne (by rw [ha8.x5]; exact h9)
                    simp only [PcOk, SBool.eval, CmpOp.apply, low_W64, Sym.eval, Env.ofMachine, Reg64s.getXReg, hne, Bool.not_false, ↓reduceIte] at hp9
                    exact stepErrRet hpChk Checked.b15_in_code (by simp [Checked.b15]) chk_b15 (by decide +kernel)
                      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
                      (hp9.trans hlbl14) ha9.x30 hd9 hs9
                  · cases hErr

/-- `verify_checked_valid_confined` with its hypotheses written out. -/
private theorem verify_checked_valid_confined_aux [NativeRustcArm.Host]
    {kChk kVerify kMemcpy kMemset kKeccakF kUpdate kFinalize kHash kWots kTree : Nat}
    (hpChk : Placed Checked.code kChk)
    (hpVerify : Placed Sphincs.SphincsVerify.code kVerify)
    (hpMemcpy : Placed Common.Memcpy.code kMemcpy)
    (hpMemset : Placed Common.Memset.code kMemset)
    (hpKeccakF : Placed Common.KeccakF.code kKeccakF)
    (hpUpdate : Placed Common.Update.code kUpdate)
    (hpFinalize : Placed Common.Finalize.code kFinalize)
    (hpHash : Placed Common.Hash.code kHash)
    (hpWots : Placed Sphincs.WotsLeaf.code kWots)
    (hpTree : Placed Sphincs.TreeFold.code kTree)
    (pkBytes : Vector UInt8 pkSize) (msgBytes : Vector UInt8 msgSize) (sigBytes : Vector UInt8 sigSize)
    (initState : MachineData)
    (hValid : checkedErrorCode initState.regs.X0.toBitVec initState.regs.X1.toBitVec
      initState.regs.X2.toBitVec initState.regs.X3.toBitVec
      initState.regs.X4.toBitVec initState.regs.X5.toBitVec = none)
    (hStackOk : StackOk initState wrapperStackSize)
    (hRoundConsts : WrapperReadOnlyBuf initState.dmem roundConstsAddr roundConstsBytes initState)
    (hFrame : WrapperReadOnlyBuf initState.dmem frameCtxAddr frameCtxBytes initState)
    (hPkBuf : WrapperReadOnlyBuf initState.dmem initState.regs.X0.toBitVec pkBytes.toList initState)
    (hMsgBuf : WrapperReadOnlyBuf initState.dmem initState.regs.X2.toBitVec msgBytes.toList initState)
    (hSigBuf : WrapperReadOnlyBuf initState.dmem initState.regs.X4.toBitVec sigBytes.toList initState) :
    let allowedRegions := [
      (stackBottomAddr initState wrapperStackSize, wrapperStackSize),
      (initState.regs.X0.toBitVec, pkSize), (initState.regs.X2.toBitVec, msgSize),
      (initState.regs.X4.toBitVec, sigSize),
      (roundConstsAddr, roundConstsSize),
      (frameCtxAddr, frameCtxSize)]
    let confinedState := { initState with dmem := restrictMemory initState.dmem allowedRegions }
    (∀ addr, ¬ InRegions allowedRegions addr → confinedState.dmem.get? addr = none) ∧
    Eventually (step1 NativeRustcArm.Host.exe)
      (fun finalState ↦
        finalState.pc = returnAddrOf confinedState ∧
        finalState.data.regs.X0 = (if _root_.Sphincs.verify ⟨pkBytes⟩ ⟨msgBytes⟩ ⟨sigBytes⟩
          then 0 else 1) ∧
        SameOutside confinedState.dmem finalState.data.dmem
          (InRange (stackBottomAddr confinedState wrapperStackSize) wrapperStackSize) ∧
        CalleeSavedAndMemKept confinedState finalState.data)
      ⟨confinedState, label Checked.entryLabel⟩ := by
  dsimp only
  let allowedRegions := [
    (stackBottomAddr initState wrapperStackSize, wrapperStackSize),
    (initState.regs.X0.toBitVec, pkSize), (initState.regs.X2.toBitVec, msgSize),
    (initState.regs.X4.toBitVec, sigSize),
    (roundConstsAddr, roundConstsSize),
    (frameCtxAddr, frameCtxSize)]
  let m0 : MachineData := { initState with dmem := restrictMemory initState.dmem allowedRegions }
  refine ⟨fun addr hOut => restrictMemory_outside initState.dmem hOut, ?_⟩
  have hStack0 : StackOk m0 wrapperStackSize :=
    ⟨hStackOk.1, hStackOk.2.1, hStackOk.2.2.restrict (List.mem_cons_self)⟩
  have hRC0 := hRoundConsts.restrict (areas := allowedRegions) (by change (roundConstsAddr, roundConstsSize) ∈ allowedRegions; simp [allowedRegions])
  have hFR0 := hFrame.restrict (areas := allowedRegions) (by simp [allowedRegions, frameCtxBytes_length])
  have hPk0 := hPkBuf.restrict (areas := allowedRegions) (by simp [allowedRegions, pkBytes.length_toList])
  have hMsg0 := hMsgBuf.restrict (areas := allowedRegions) (by simp [allowedRegions, msgBytes.length_toList])
  have hSig0 := hSigBuf.restrict (areas := allowedRegions) (by simp [allowedRegions, sigBytes.length_toList])
  unfold checkedErrorCode at hValid
  split_ifs at hValid with h1 h2 h3 h4 h5 h6 h7 h8 h9
  have hpkLen : initState.regs.X1.toBitVec = 40#64 := Classical.not_not.mp h3
  have hmsgLen : initState.regs.X3.toBitVec = 40#64 := Classical.not_not.mp h6
  have hsigLen : initState.regs.X5.toBitVec = 6772#64 := Classical.not_not.mp h9
  have hEntry : Labels.label Checked.entryLabel = NativeRustcArm.Host.addrOf (kChk + Checked.b0Offset) := by
    simpa [Checked.entryOffset, Checked.b0Offset] using hpChk.label Checked.entry_at
  have hs0 : CalleeSavedAndMemKept m0 m0 := ⟨fun _ _ => rfl, rfl, fun _ h => h⟩
  have ha0 : ArgsKept m0 m0 := ArgsKept.refl m0
  refine stepRegBlock hpChk Checked.b0_in_code (by simp [Checked.b0]) chk_b0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hEntry rfl hs0 ha0 fun s1 hd1 hs1 ha1 hp1 => ?_
  simp only [PcOk, SBool.eval, CmpOp.apply, low_W64, Sym.eval, Env.ofMachine, Reg64s.getXReg, show (initState.regs.X1.toBitVec == 0#64) = false from beq_false_of_ne h1, Bool.false_eq_true, ↓reduceIte] at hp1
  refine stepRegBlock hpChk Checked.b1_in_code (by simp [Checked.b1]) chk_b1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hp1 hd1 hs1 ha1 fun s2 hd2 hs2 ha2 hp2 => ?_
  simp only [PcOk, SBool.eval, CmpOp.apply, low_W64, Sym.eval, Env.ofMachine, Reg64s.getXReg, show (s1.data.regs.X0.toBitVec == 0#64) = false from beq_false_of_ne (by rw [ha1.x0]; exact h2), Bool.false_eq_true, ↓reduceIte] at hp2
  refine stepRegBlock hpChk Checked.b2_in_code (by simp [Checked.b2]) chk_b2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hp2 hd2 hs2 ha2 fun s3 hd3 hs3 ha3 hp3 => ?_
  simp only [PcOk, SBool.eval, CmpOp.apply, low_W64, Sym.eval, Env.ofMachine, Reg64s.getXReg, show s2.data.regs.X1.toBitVec = 40#64 by rw [ha2.x1]; exact hpkLen, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hp3
  refine stepRegBlock hpChk Checked.b3_in_code (by simp [Checked.b3]) chk_b3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hp3 hd3 hs3 ha3 fun s4 hd4 hs4 ha4 hp4 => ?_
  simp only [PcOk, SBool.eval, CmpOp.apply, low_W64, Sym.eval, Env.ofMachine, Reg64s.getXReg, show (s3.data.regs.X3.toBitVec == 0#64) = false from beq_false_of_ne (by rw [ha3.x3]; exact h4), Bool.false_eq_true, ↓reduceIte] at hp4
  refine stepRegBlock hpChk Checked.b4_in_code (by simp [Checked.b4]) chk_b4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hp4 hd4 hs4 ha4 fun s5 hd5 hs5 ha5 hp5 => ?_
  simp only [PcOk, SBool.eval, CmpOp.apply, low_W64, Sym.eval, Env.ofMachine, Reg64s.getXReg, show (s4.data.regs.X2.toBitVec == 0#64) = false from beq_false_of_ne (by rw [ha4.x2]; exact h5), Bool.false_eq_true, ↓reduceIte] at hp5
  refine stepRegBlock hpChk Checked.b5_in_code (by simp [Checked.b5]) chk_b5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hp5 hd5 hs5 ha5 fun s6 hd6 hs6 ha6 hp6 => ?_
  simp only [PcOk, SBool.eval, CmpOp.apply, low_W64, Sym.eval, Env.ofMachine, Reg64s.getXReg, show s5.data.regs.X3.toBitVec = 40#64 by rw [ha5.x3]; exact hmsgLen, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hp6
  refine stepRegBlock hpChk Checked.b6_in_code (by simp [Checked.b6]) chk_b6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hp6 hd6 hs6 ha6 fun s7 hd7 hs7 ha7 hp7 => ?_
  simp only [PcOk, SBool.eval, CmpOp.apply, low_W64, Sym.eval, Env.ofMachine, Reg64s.getXReg, show (s6.data.regs.X5.toBitVec == 0#64) = false from beq_false_of_ne (by rw [ha6.x5]; exact h7), Bool.false_eq_true, ↓reduceIte] at hp7
  refine stepRegBlock hpChk Checked.b7_in_code (by simp [Checked.b7]) chk_b7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hp7 hd7 hs7 ha7 fun s8 hd8 hs8 ha8 hp8 => ?_
  simp only [PcOk, SBool.eval, CmpOp.apply, low_W64, Sym.eval, Env.ofMachine, Reg64s.getXReg, show (s7.data.regs.X4.toBitVec == 0#64) = false from beq_false_of_ne (by rw [ha7.x4]; exact h8), Bool.false_eq_true, ↓reduceIte] at hp8
  refine stepRegBlock hpChk Checked.b8_in_code (by simp [Checked.b8]) chk_b8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hp8 hd8 hs8 ha8 fun s9 hd9 hs9 ha9 hp9 => ?_
  simp only [PcOk, SBool.eval, CmpOp.apply, low_W64, Sym.eval, Env.ofMachine, Reg64s.getXReg, show s8.data.regs.X5.toBitVec = 6772#64 by rw [ha8.x5]; exact hsigLen, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hp9
  -- Now at b9: prologue + arg shuffle + bl sphincs_verify
  have hal0 : m0.regs.SP.toBitVec.toNat % 16 = 0 := hStack0.1
  have hsp0 : wrapperStackSize ≤ m0.regs.SP.toBitVec.toNat := hStack0.2.1
  have h16 : (m0.regs.SP.toBitVec - 16#64).toNat = m0.regs.SP.toBitVec.toNat - 16 :=
    toNat_sub_small (by simp only [wrapperStackSize, sphincsStackSize, NativeRustcArm.SphincsVerifyProof.sphincsStack] at hsp0; omega)
  have hnw16 : NoWrap (m0.regs.SP.toBitVec - 16#64) 16 := by
    show (m0.regs.SP.toBitVec - 16#64).toNat + 16 ≤ 2 ^ 64; rw [h16]; have := m0.regs.SP.toBitVec.isLt; omega
  have hMap16_0 : Mapped m0.dmem (m0.regs.SP.toBitVec - 16#64) 16 := fun i hi => by
    have h := hStack0.2.2 (sphincsStackSize + i) (by unfold wrapperStackSize; omega)
    rwa [frame_addr_add] at h
  let env9 := Env.ofMachine s9.data [(m0.regs.SP.toBitVec - 16#64, 16)]
  have hwf9 : env9.WF := Env.wf_of ⟨⟨by change Mapped s9.data.dmem _ _; rwa [hd9], hnw16⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hb9 : env9.base 0 = m0.regs.SP.toBitVec - 16#64 := Env.base_ofMachine s9.data _ _ rfl
  have hm9s : Match env9 sCall s9.data :=
    match_ofMachine ⟨rfl, fun _ => by rw [h16]; omega, trivial⟩
      (by simp only [Sym.eval, hs9.2.1]; exact (BitVec.sub_add_cancel _ _).symm)
      trivial trivial trivial trivial
  refine exec_at (infix_of Checked.b9_in_code (by simp [Checked.b9]) hpChk) chk_b9 hwf9 hp9 hm9s
    fun st1 hm10 hpc10 => ?_
  obtain ⟨m1, pc1⟩ := st1
  obtain ⟨hpc1_call, hpc1_ret⟩ := hpc10
  have h01same : SameOutside m0.dmem m1.dmem (InRange (m0.regs.SP.toBitVec - 16#64) 16) := by
    intro p hp
    rw [← hd9]
    refine hm10.get?_mem0 hwf9 fun hw => hp ?_
    rw [inRange_iff hnw16]
    have hmem : ∀ w ∈ (match exec Checked.b9 sCall with | some (S', _) => S'.mem | none => []),
        w.r = 0 ∧ w.off + w.n ≤ 16 := by decide +kernel
    rw [chk_b9] at hmem
    obtain ⟨w, hwm, b, sz, hreg, hle1, hlt2⟩ := hw
    obtain ⟨hr0, hle⟩ := hmem w hwm
    rw [hr0] at hreg
    simp only [env9, Env.ofMachine, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hreg
    obtain ⟨rfl, rfl⟩ := hreg
    omega
  have h01kept : Kept m0.dmem m1.dmem := fun p hp => hm10.kept hwf9 p (by change (s9.data.dmem.get? p).isSome = true; rwa [hd9])
  have hm1sp : m1.regs.SP = UInt64.ofBitVec (m0.regs.SP.toBitVec - 16#64) := by
    have h := hm10.sp; simp only [Sym.eval, hb9] at h; exact UInt64.eq_of_toBitVec_eq (by simpa using h)
  have hm1x0 : m1.regs.X0 = m0.regs.X0 := (UInt64.eq_of_toBitVec_eq (by simpa [Sym.eval, Reg64s.getXReg, env9, Env.ofMachine] using hm10.regs .X0 _ rfl)).trans ha9.x0
  have hm1x1 : m1.regs.X1 = m0.regs.X2 := (UInt64.eq_of_toBitVec_eq (by simpa [Sym.eval, Reg64s.getXReg, env9, Env.ofMachine] using hm10.regs .X1 _ rfl)).trans ha9.x2
  have hm1x2 : m1.regs.X2 = m0.regs.X4 := (UInt64.eq_of_toBitVec_eq (by simpa [Sym.eval, Reg64s.getXReg, env9, Env.ofMachine] using hm10.regs .X2 _ rfl)).trans ha9.x4
  have hm1regs : ∀ r, calleeSaved r = true → r ≠ .X29 → m1.regs.getXReg r = m0.regs.getXReg r := by
    intro r hr h29
    have hall : ∀ r ∈ calleeSavedList, r ≠ .X29 →
        (match exec Checked.b9 sCall with | some (S', _) => S'.reg r | none => none) = some (.reg r) := by
      decide +kernel
    rw [chk_b9] at hall
    exact (UInt64.eq_of_toBitVec_eq (by simpa [Sym.eval, env9, Env.ofMachine] using hm10.regs r _ (hall r (mem_calleeSavedList hr) h29))).trans (hs9.1 r hr)
  have hFrame1 : BytesAt m1.dmem (m0.regs.SP.toBitVec - 16#64)
      (bytes8 m0.regs.X29.toBitVec ++ bytes8 m0.regs.X30.toBitVec) := by
    have h29eq : s9.data.regs.X29 = m0.regs.X29 := hs9.1 .X29 (by decide)
    have h30eq : s9.data.regs.X30 = m0.regs.X30 := ha9.x30
    have hb29 : BytesAt m1.dmem (m0.regs.SP.toBitVec - 16#64 + BitVec.ofNat 64 0) (bytes8 m0.regs.X29.toBitVec) := by
      have h := hm10.bytesAt_write (r := 0) (o := 0) (n := 8) (b := m0.regs.SP.toBitVec - 16#64) (sz := 16)
        (v := .reg .X29) rfl (by omega) (by decide +kernel)
      simpa [Sym.eval, Reg64s.getXReg, env9, Env.ofMachine, h29eq, bytes8] using h
    have hb30 : BytesAt m1.dmem (m0.regs.SP.toBitVec - 16#64 + BitVec.ofNat 64 8) (bytes8 m0.regs.X30.toBitVec) := by
      have h := hm10.bytesAt_write (r := 0) (o := 8) (n := 8) (b := m0.regs.SP.toBitVec - 16#64) (sz := 16)
        (v := .reg .X30) rfl (by omega) (by decide +kernel)
      simpa [Sym.eval, Reg64s.getXReg, env9, Env.ofMachine, h30eq, bytes8] using h
    intro i hi
    have hi16 : i < 16 := by simpa [bytes8_length] using hi
    have hlen : (bytes8 m0.regs.X29.toBitVec).length = 8 := bytes8_length _
    by_cases h8 : i < 8
    · rw [List.getElem_append_left (by omega)]
      simpa using hb29 i (by rw [bytes8_length]; omega)
    · rw [List.getElem_append_right (by omega)]
      have h := hb30 (i - 8) (by rw [bytes8_length]; omega)
      have haddr : m0.regs.SP.toBitVec - 16#64 + BitVec.ofNat 64 8 + BitVec.ofNat 64 (i - 8) =
          m0.regs.SP.toBitVec - 16#64 + BitVec.ofNat 64 i := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 8 + (i - 8) = i by omega]
      simpa [haddr, hlen] using h
  have hStack1 : StackOk m1 sphincsStackSize := by
    refine ⟨?_, ?_, ?_⟩
    · change m1.regs.SP.toBitVec.toNat % 16 = 0
      rw [hm1sp, UInt64.toBitVec_ofBitVec, h16]; omega
    · change sphincsStackSize ≤ m1.regs.SP.toBitVec.toNat
      rw [hm1sp, UInt64.toBitVec_ofBitVec, h16]
      simp only [wrapperStackSize, sphincsStackSize, NativeRustcArm.SphincsVerifyProof.sphincsStack] at hsp0 ⊢; omega
    · intro i hi
      rw [hm1sp, UInt64.toBitVec_ofBitVec, sub_sub_16]
      exact h01kept _ (hStack0.2.2 i (by unfold wrapperStackSize; omega))
  have mkRO : ∀ {a bs}, WrapperReadOnlyBuf m0.dmem a bs m0 →
      ReadOnlyBuf m1.dmem a bs m1 sphincsStackSize := fun {a bs} hro => by
    have ⟨hap16, hapC⟩ := apart_sub_16 hsp0 hro.2.2
    refine ⟨bytesAt_of_sameOutside hro.1 hro.2.1 hnw16 hap16 h01same, hro.2.1, ?_⟩
    simpa [stackBottomAddr, stackBelow, hm1sp] using hapC
  have hCall := verify_confined_framed hpVerify hpMemcpy hpMemset hpKeccakF hpUpdate hpFinalize hpHash hpWots hpTree
    pkBytes msgBytes sigBytes m1 hStack1 (mkRO hRC0) (mkRO hFR0)
    (by rw [hm1x0]; exact mkRO hPk0) (by rw [hm1x1]; exact mkRO hMsg0) (by rw [hm1x2]; exact mkRO hSig0)
  rw [← hpc1_call] at hCall
  refine Eventually.bind hCall fun st2 ⟨hpc2, hx02, h12same, ⟨h12regs, h12sp, h12kept⟩⟩ => ?_
  have hpc2' : st2.pc = NativeRustcArm.Host.addrOf (kChk + Checked.b10Offset) := by
    unfold returnAddrOf at hpc2
    rw [hpc2, hpc1_ret]; rfl
  have hnwC : NoWrap (m0.regs.SP.toBitVec - 16#64 - BitVec.ofNat 64 sphincsStackSize) sphincsStackSize := by
    rw [sub_sub_16]
    show (m0.regs.SP.toBitVec - BitVec.ofNat 64 wrapperStackSize).toNat + sphincsStackSize ≤ 2 ^ 64
    rw [toNat_sub_small hsp0]; have := m0.regs.SP.toBitVec.isLt
    simp only [wrapperStackSize, sphincsStackSize, NativeRustcArm.SphincsVerifyProof.sphincsStack] at hsp0 ⊢; omega
  have hap16C : Apart (m0.regs.SP.toBitVec - 16#64) 16
      (m0.regs.SP.toBitVec - 16#64 - BitVec.ofNat 64 sphincsStackSize) sphincsStackSize := by
    rw [sub_sub_16]; unfold Apart; rw [h16, toNat_sub_small hsp0]
    simp only [wrapperStackSize, sphincsStackSize, NativeRustcArm.SphincsVerifyProof.sphincsStack] at hsp0 ⊢; omega
  have h12same' : SameOutside m1.dmem st2.data.dmem
      (InRange (m0.regs.SP.toBitVec - 16#64 - BitVec.ofNat 64 sphincsStackSize) sphincsStackSize) := by
    simpa [stackBottomAddr, stackBelow, hm1sp] using h12same
  have hFrame2 : BytesAt st2.data.dmem (m0.regs.SP.toBitVec - 16#64)
      (bytes8 m0.regs.X29.toBitVec ++ bytes8 m0.regs.X30.toBitVec) :=
    bytesAt_of_sameOutside hFrame1 (by simpa [bytes8_length] using hnw16) hnwC
      (by simpa [bytes8_length] using hap16C) h12same'
  have hMap16_2 : Mapped st2.data.dmem (m0.regs.SP.toBitVec - 16#64) 16 := fun i hi =>
    h12kept _ (h01kept _ (hMap16_0 i hi))
  have h02same : SameOutside m0.dmem st2.data.dmem
      (InRange (stackBottomAddr m0 wrapperStackSize) wrapperStackSize) := by
    intro p hp; have ⟨hp16, hpC⟩ := inRange_split hsp0 hp
    exact (h12same' p hpC).trans (h01same p hp16)
  have h02kept : Kept m0.dmem st2.data.dmem := fun p hp => h12kept p (h01kept p hp)
  have hm2sp : st2.data.regs.SP = UInt64.ofBitVec (m0.regs.SP.toBitVec - 16#64) := h12sp.trans hm1sp
  have hm2regs : ∀ r, calleeSaved r = true → r ≠ .X29 → st2.data.regs.getXReg r = m0.regs.getXReg r :=
    fun r hr h29 => (h12regs r hr).trans (hm1regs r hr h29)
  refine arm_wrapper_epilogue (infix_of Checked.b10_in_code (by simp [Checked.b10]) hpChk) chk_b10
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl (by decide +kernel) hsp0 hal0 hMap16_2 hFrame2 hm2sp hpc2' hm2regs h02same h02kept ?_
  intro env hregs
  simp only [Sym.eval, SBool.eval, CmpOp.apply, low_W64, hregs, hx02]
  cases _root_.Sphincs.verify ⟨pkBytes⟩ ⟨msgBytes⟩ ⟨sigBytes⟩ <;> decide +kernel

/-! ## The statement's theorems -/

/-- **AArch64 `sphincs_verify_bool` is correct and read/write confined**, and stays in its code and
`sphincs_verify`'s until it returns. -/
theorem verify_bool_confined : SphincsAsm.Statement.Arm.WrapperBoolConfined :=
  fun {_ _ _ _ _ _ _ _ _ _ _} hpBool hpVerify hpMemcpy hpMemset hpKeccakF hpUpdate hpFinalize hpHash hpWots hpTree
      pkBytes msgBytes sigBytes initState hRet hStackOk
      hRoundConsts hFrame hPkBuf hMsgBuf hSigBuf => by
    have h := @verify_bool_confined_aux (Host.confineTo (Bool.code :: SphincsAsm.Statement.Arm.verifyCodes)) _ _ _ _ _ _ _ _ _ _
      (hpBool.confineTo (by mem_codes))
      (hpVerify.confineTo (by mem_codes))
      (hpMemcpy.confineTo (by mem_codes))
      (hpMemset.confineTo (by mem_codes))
      (hpKeccakF.confineTo (by mem_codes))
      (hpUpdate.confineTo (by mem_codes))
      (hpFinalize.confineTo (by mem_codes))
      (hpHash.confineTo (by mem_codes))
      (hpWots.confineTo (by mem_codes))
      (hpTree.confineTo (by mem_codes))
      pkBytes msgBytes sigBytes initState hStackOk
      (by rw [Host.labels_confineTo]; exact hRoundConsts) (by rw [Host.labels_confineTo]; exact hFrame)
      hPkBuf hMsgBuf hSigBuf
    rw [Host.labels_confineTo] at h
    exact ⟨h.1, RunsUntilExit.of_confine h.2 fun _ hst => hst.1 ▸ hRet⟩

/-- **AArch64 `sphincs_verify_checked` rejects invalid pointer/length inputs** without writing a
byte of data memory, returning the exact error code `2..7` in `X0`, and without leaving its own
code before it returns. -/
theorem verify_checked_invalid : SphincsAsm.Statement.Arm.WrapperCheckedInvalid :=
  fun {_ _} hpChk initState hRet errCode hErr => by
    have h := @verify_checked_invalid_aux (Host.confineTo [Checked.code]) _
      (hpChk.confineTo (by mem_codes)) initState errCode hErr
    rw [Host.labels_confineTo] at h
    exact ⟨h.1, RunsUntilExit.of_confine h.2 fun _ hst => hst.1 ▸ hRet⟩

/-- **AArch64 `sphincs_verify_checked` on valid pointers/lengths is correct and read/write
confined**, and stays in its code and `sphincs_verify`'s until it returns. Returns `0` iff
`Sphincs.verify` accepts else `1`. -/
theorem verify_checked_valid_confined : SphincsAsm.Statement.Arm.WrapperCheckedValidConfined :=
  fun {_ _ _ _ _ _ _ _ _ _ _} hpChk hpVerify hpMemcpy hpMemset hpKeccakF hpUpdate hpFinalize hpHash hpWots hpTree
      pkBytes msgBytes sigBytes initState hRet hValid hStackOk
      hRoundConsts hFrame hPkBuf hMsgBuf hSigBuf => by
    have h := @verify_checked_valid_confined_aux (Host.confineTo (Checked.code :: SphincsAsm.Statement.Arm.verifyCodes)) _ _ _ _ _ _ _ _ _ _
      (hpChk.confineTo (by mem_codes))
      (hpVerify.confineTo (by mem_codes))
      (hpMemcpy.confineTo (by mem_codes))
      (hpMemset.confineTo (by mem_codes))
      (hpKeccakF.confineTo (by mem_codes))
      (hpUpdate.confineTo (by mem_codes))
      (hpFinalize.confineTo (by mem_codes))
      (hpHash.confineTo (by mem_codes))
      (hpWots.confineTo (by mem_codes))
      (hpTree.confineTo (by mem_codes))
      pkBytes msgBytes sigBytes initState hValid hStackOk
      (by rw [Host.labels_confineTo]; exact hRoundConsts) (by rw [Host.labels_confineTo]; exact hFrame)
      hPkBuf hMsgBuf hSigBuf
    rw [Host.labels_confineTo] at h
    exact ⟨h.1, RunsUntilExit.of_confine h.2 fun _ hst => hst.1 ▸ hRet⟩

end

end NativeRustcArm.Wrapper
