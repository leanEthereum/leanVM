module

public import NativeRustcX64.Xmss
public import NativeRustcX64.Wrapper.Xmss.Exec
public import XmssAsm.Statement.Sizes
public import Elf.X64.Frame

/-!
# Verified x86-64 bindings wrappers (`xmss_verify_bool`, `xmss_verify_checked`)

Composes the symbolically executed wrapper blocks (`NativeRustcX64.Wrapper.Xmss.Exec`) directly with
`NativeRustcX64.XmssVerifier.verify_confined` via `Eventually.frame_restrict`, and lifts
`zmms`/`df` preservation across any `Host` via `stripZmmsDfHost` + `Eventually.lift_stripZmmsDf`:

- `verify_bool_confined`: `xmss_verify_bool` forwards `(pk, msg, sig, leaf_index)` to `xmss_verify`
  (the leaf index in `RCX` untouched) and returns `1` iff `LeanXmss.verifyWithKeccak` accepts the bytes
  with the leaf index `RCX` carries, confined to its
  `7,344`-byte stack (+ 8 B return address), inputs, `.rodata`, and GOT slots
  `["xmss_verify", "memcpy", "memset"]`.
- `verify_checked_invalid`: whenever `checkedErrorCode` rejects `(pk, pkLen, msg, msgLen, sig, sigLen)`,
  `xmss_verify_checked` returns the exact error code (`2..7`) in `RAX` confined to ONLY the
  8-byte return address at `RSP` (zero input or stack reads/writes) with full ABI, `zmms`, and `df`
  preservation.
- `verify_checked_valid_confined`: whenever `checkedErrorCode` accepts, `xmss_verify_checked`
  loads its seventh argument, the leaf index, from the stack word at `RSP + 8` into `ECX`, calls
  `xmss_verify` and returns `0` iff `LeanXmss.verifyWithKeccak` accepts the bytes with that leaf index
  else `1`, confined to its `7,344`-byte stack (+ 8 B return address), inputs, the stack word,
  `.rodata`, and GOT slots.
-/

namespace NativeRustcX64.Wrapper.Xmss

open NativeRustc NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.XmssVerifier
open LeanVM.Protocol.KeccakHash
open XmssAsm.Statement (leafIndexOf)

@[expose] public section

/-- Byte length of the stack word at `RSP + 8` that holds `xmss_verify_checked`'s seventh argument, the leaf
index. -/
abbrev leafArgSize : Nat := 8

/-- Total stack bytes below entry RSP used by the x86-64 wrappers (`16 + 7328 = 7344`). -/
abbrev wrapperStackSize : Nat := 16 + xmssStackSize

/-- Non-wrapping read-only byte buffer at `addr`, disjoint from the wrapper's `wrapperStackSize + 8`-byte
entry stack span (`[rsp - 7344, rsp + 8)`). -/
def WrapperReadOnlyBuf (dmem : DataMem) (addr : BitVec 64) (bytes : List UInt8)
    (initState : MachineData) : Prop :=
  BytesAt dmem addr bytes ∧ NoWrap addr bytes.length ∧
    Apart addr bytes.length (stackBottomAddr initState wrapperStackSize) (wrapperStackSize + retAddrSize)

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

private def calleeSavedList : List Reg64 := [.rbx, .rbp, .r12, .r13, .r14, .r15]

private theorem mem_calleeSavedList {r : Reg64} (h : calleeSaved r = true) : r ∈ calleeSavedList := by
  cases r <;> simp [calleeSaved, calleeSavedList] at h ⊢

private theorem infix_of [Host] {code b : List Directive} {k j : Nat}
    (hb : b.IsInfixAt code j) (hne : b ≠ []) (hp : Placed code k) :
    b.IsInfixAt (Host.prog) (k + j) :=
  hb.trans hp.1 hne

private theorem sub_sub_16 (sp : BitVec 64) :
    sp - 16#64 - BitVec.ofNat 64 xmssStackSize = sp - BitVec.ofNat 64 wrapperStackSize := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, wrapperStackSize, xmssStackSize_eq]
  have := sp.isLt
  omega

private theorem frame_addr_add (sp : BitVec 64) (i : Nat) :
    sp - BitVec.ofNat 64 wrapperStackSize + BitVec.ofNat 64 (xmssStackSize + i) =
      sp - 16#64 + BitVec.ofNat 64 i := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat, wrapperStackSize,
    xmssStackSize_eq]
  have := sp.isLt
  omega

private theorem apart_sub_16 {a sp : BitVec 64} {n : Nat}
    (hsp : wrapperStackSize ≤ sp.toNat) (hsp8 : sp.toNat + 8 ≤ 2 ^ 64)
    (h : Apart a n (sp - BitVec.ofNat 64 wrapperStackSize) (wrapperStackSize + retAddrSize)) :
    Apart a n (sp - 16#64) 24 ∧
    Apart a n (sp - 16#64 - BitVec.ofNat 64 xmssStackSize) (xmssStackSize + retAddrSize) := by
  have h16 : (sp - 16#64).toNat = sp.toNat - 16 := toNat_sub_small (by
    simp only [wrapperStackSize, xmssStackSize_eq] at hsp
    omega)
  have hw : (sp - BitVec.ofNat 64 wrapperStackSize).toNat = sp.toNat - wrapperStackSize :=
    toNat_sub_small hsp
  rw [sub_sub_16]
  unfold Apart at h ⊢
  rw [hw] at h
  rw [h16, hw]
  simp only [wrapperStackSize, xmssStackSize_eq, retAddrSize] at hsp h ⊢
  omega

private theorem inRange_split {sp p : BitVec 64} (hsp : wrapperStackSize ≤ sp.toNat)
    (hp : ¬ InRange (sp - BitVec.ofNat 64 wrapperStackSize) wrapperStackSize p) :
    ¬ InRange (sp - 16#64) 16 p ∧
    ¬ InRange (sp - 16#64 - BitVec.ofNat 64 xmssStackSize) xmssStackSize p := by
  have hspLt := sp.isLt
  have h16 : (sp - 16#64).toNat = sp.toNat - 16 := toNat_sub_small (by
    simp only [wrapperStackSize, xmssStackSize_eq] at hsp
    omega)
  have hw : (sp - BitVec.ofNat 64 wrapperStackSize).toNat = sp.toNat - wrapperStackSize :=
    toNat_sub_small hsp
  have hnwW : (sp - BitVec.ofNat 64 wrapperStackSize).toNat + wrapperStackSize ≤ 2 ^ 64 := by
    rw [hw]; omega
  have hnw16 : (sp - 16#64).toNat + 16 ≤ 2 ^ 64 := by rw [h16]; omega
  have hnwC : (sp - BitVec.ofNat 64 wrapperStackSize).toNat + xmssStackSize ≤ 2 ^ 64 := by
    rw [hw]; simp only [wrapperStackSize, xmssStackSize_eq] at hsp ⊢; omega
  rw [sub_sub_16]
  rw [inRange_iff hnwW] at hp
  rw [inRange_iff hnw16, inRange_iff hnwC]
  rw [hw] at hp
  rw [h16, hw]
  simp only [wrapperStackSize, xmssStackSize_eq] at hsp hp ⊢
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

private theorem wordBytes_getElem_eq_byteOf (x : BitVec 64) {i : Nat} (hi : i < 8) :
    (wordBytes (UInt64.ofBitVec x))[i]'(by simp [wordBytes, hi]) = Sym.byteOf x i := by
  rw [Sym.byteOf_mod]
  simp only [wordBytes, List.getElem_map, List.getElem_range]
  apply UInt8.toNat_inj.mp
  simp only [UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, UInt64.toNat_ofBitVec,
    UInt8.toNat_ofNat', Nat.shiftRight_eq_div_pow]
  have hmod : (8 * i) % 64 = 8 * i := Nat.mod_eq_of_lt (by omega)
  simp [hmod]

private theorem low_W64 (x : BitVec 64) : low .W64 x = x := by
  apply BitVec.eq_of_toNat_eq; simp [low, Width.bits]

private theorem ext_W64 (x : BitVec 64) : ext .W64 x = x := by
  apply BitVec.eq_of_toNat_eq; simp [ext]

private theorem intToBytes_getElem_eq_byteOf (x : BitVec 64) {i : Nat} (hi : i < 8) :
    (Int.toBytes 8 x.toInt)[i]'(by simp [Int.toBytes_length, hi]) = Sym.byteOf x i := by
  simp [Sym.toBytes_byteOf]

private theorem env_load_wordBytes {env : Env} {off : Nat} {x : BitVec 64}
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

/-- `exec_at_ro`: `Sym.exec_then_ro` from a machine state at the block's address. -/
private theorem exec_at_ro [Host] {env : Env} {ds : List Directive} {k : Nat} {S S' : SState} {x : Exit}
    {st : MachineState} {R : MachineState → Prop} (hk : ds.IsInfixAt Host.prog k)
    (hx : exec ds S = some (S', x)) (hwf : env.WFRo)
    (hret : ∀ l, x = .call l → env.ret = (Host.addrOf (k + ds.length)).toBitVec)
    (hpc : st.pc = Host.addrOf k) (hm : Match env S st.data)
    (cont : ∀ st', Match env S' st'.data → PcOk env x (Host.addrOf (k + ds.length)) st' →
      Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨m, pc⟩ := st
  cases hpc
  exact exec_then_ro hk hx hwf hret hm cont

/-- The leaf index of a zero-extended 4-byte load of the bytes of `x`. -/
private theorem leafIndexOf_load {env : Env} {r : Nat} {a x : BitVec 64} (hb : env.base r = a)
    (hget : ∀ i < 8, env.mem0.get? (a + BitVec.ofNat 64 i) = some (Sym.byteOf x i)) :
    leafIndexOf (env.load r 0 4) = leafIndexOf x := by
  have hmap : (List.range 4).map (fun i => (env.mem0.get? (env.base r + BitVec.ofNat 64 (0 + i))).getD 0) =
      (List.range 4).map (fun i => Sym.byteOf x (0 + i)) :=
    List.map_congr_left fun i hi => by
      rw [List.mem_range] at hi
      rw [hb, Nat.zero_add, hget i (by omega)]; rfl
  unfold Env.load
  rw [hmap, Sym.ofBytes_byteOf x 0 4, BitVec.ofInt_natCast]
  unfold leafIndexOf
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mul_zero, Nat.pow_zero, Nat.div_one]
  omega

private theorem WrapperReadOnlyBuf.restrict {d : DataMem} {addr : BitVec 64} {bytes : List UInt8}
    {initState : MachineData}
    (h : WrapperReadOnlyBuf d addr bytes initState)
    {areas : List (BitVec 64 × Nat)} (ha : (addr, bytes.length) ∈ areas) :
    WrapperReadOnlyBuf (restrictMemory d areas) addr bytes
      { initState with dmem := restrictMemory d areas } :=
  ⟨h.1.restrict ha, h.2.1, h.2.2⟩

/-- Lift `verify_confined` to any superset memory `m1.dmem` via `Eventually.frame_restrict`. -/
private theorem verify_confined_framed [Host]
    {kVerify kMemcpy kMemset kKeccakF kUpdate kFinalize kHash : Nat}
    (hVerify : Placed NativeRustcX64.Xmss.XmssVerify.code kVerify)
    (hMemcpy : Placed Common.Memcpy.code kMemcpy)
    (hMemset : Placed Common.Memset.code kMemset)
    (hKeccakF : Placed Common.KeccakF.code kKeccakF)
    (hUpdate : Placed Common.Update.code kUpdate)
    (hFinalize : Placed Common.Finalize.code kFinalize)
    (hHash : Placed Common.Hash.code kHash)
    (pkBytes : Vector UInt8 pkSize) (msgBytes : Vector UInt8 msgSize) (sigBytes : Vector UInt8 sigSize)
    (m1 : MachineData) (retAddr1 : Int64)
    (hStackOk : StackOk m1 xmssStackSize)
    (hRetAddr : BytesAt m1.dmem (rspOf m1) (wordBytes (UInt64.ofBitVec retAddr1.toBitVec)))
    (hRoundConsts : ReadOnlyBuf m1.dmem roundConstsAddr roundConstsBytes m1 (xmssStackSize + retAddrSize))
    (hPkBuf : ReadOnlyBuf m1.dmem (reg m1 .rdi) pkBytes.toList m1 (xmssStackSize + retAddrSize))
    (hMsgBuf : ReadOnlyBuf m1.dmem (reg m1 .rsi) msgBytes.toList m1 (xmssStackSize + retAddrSize))
    (hSigBuf : ReadOnlyBuf m1.dmem (reg m1 .rdx) sigBytes.toList m1 (xmssStackSize + retAddrSize))
    (hGotSlots : GotSlotsOk m1 xmssStackSize ["memcpy", "memset"]) :
    Eventually (step1 Host.exe)
      (fun st ↦
        st.pc = retAddr1 ∧
        rspOf st.data = rspOf m1 + 8#64 ∧
        reg st.data .rax = (if LeanXmss.verifyWithKeccak ⟨pkBytes⟩ (leafIndexOf (reg m1 .rcx)) ⟨msgBytes⟩ ⟨sigBytes⟩
          then 1 else 0) ∧
        SameOutside m1.dmem st.data.dmem (InRange (stackBottomAddr m1 xmssStackSize) xmssStackSize) ∧
        CalleeSavedAndMemKept m1 st.data)
      ⟨m1, Labels.label NativeRustcX64.Xmss.XmssVerify.entryLabel⟩ := by
  have ⟨_, hev⟩ := verify_confined hVerify hMemcpy hMemset hKeccakF hUpdate hFinalize hHash
    pkBytes msgBytes sigBytes m1 retAddr1 hStackOk hRetAddr hRoundConsts
    hPkBuf hMsgBuf hSigBuf hGotSlots
  refine Eventually.mono (Eventually.frame_restrict hev) ?_
  intro st₂ ⟨d₁', hframe, hpc, hrsp, hrax, hsame, ⟨hregs, _⟩, _, _⟩
  refine ⟨hpc, hrsp, hrax, ?_, ⟨hregs, ?_⟩⟩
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

/-- Common x86-64 epilogue (`bool_b1` / `chk_b10`) after `xmss_verify` returns. -/
private theorem x64_wrapper_epilogue [Host]
    {m0 m2 : MachineData} {retAddr : Int64} {k : Nat} {st2pc : Int64}
    {b : List Directive} {S' : SState} {raxSym : Sym}
    (hbInfix : b.IsInfixAt (Host.prog) k)
    (hrun : exec b sAfterCall = some (S', .ret (.load 0 16 8)))
    (hS'mem : S'.mem = [])
    (hS'rsp : S'.reg .rsp = some (.ptr 0 24))
    (hS'rax : S'.reg .rax = some raxSym)
    (hS'saved : ∀ r ∈ calleeSavedList, S'.reg r = some (.reg r))
    (hsp0 : wrapperStackSize ≤ (rspOf m0).toNat)
    (hsp08 : (rspOf m0).toNat + 8 ≤ 2 ^ 64)
    (hMap24 : Mapped m2.dmem (rspOf m0 - 16#64) 24)
    (hRet2 : BytesAt m2.dmem (rspOf m0) (wordBytes (UInt64.ofBitVec retAddr.toBitVec)))
    (hm2rsp : rspOf m2 = rspOf m0 - 8#64)
    (hm2pc : st2pc = Host.addrOf k)
    (hm2regs : ∀ r, calleeSaved r = true → m2.regs.get64 r = m0.regs.get64 r)
    (h02same : SameOutside m0.dmem m2.dmem (InRange (stackBottomAddr m0 wrapperStackSize) wrapperStackSize))
    (h02kept : Kept m0.dmem m2.dmem)
    {outVal : BitVec 64}
    (hOut : ∀ env, env.regs .rax = m2.regs.get64 .rax → raxSym.eval env = outVal) :
    Eventually (step1 Host.exe)
      (fun st ↦
        st.pc = retAddr ∧
        rspOf st.data = rspOf m0 + 8#64 ∧
        reg st.data .rax = outVal ∧
        SameOutside m0.dmem st.data.dmem (InRange (stackBottomAddr m0 wrapperStackSize) wrapperStackSize) ∧
        CalleeSavedAndMemKept m0 st.data)
      ⟨m2, st2pc⟩ := by
  have h16 : (rspOf m0 - 16#64).toNat = (rspOf m0).toNat - 16 := toNat_sub_small (by
    simp only [wrapperStackSize, xmssStackSize_eq] at hsp0
    omega)
  have hnw24 : NoWrap (rspOf m0 - 16#64) 24 := by
    show (rspOf m0 - 16#64).toNat + 24 ≤ 2 ^ 64
    rw [h16]; omega
  let env2 := Env.ofMachine m2 [(rspOf m0 - 16#64, 24)]
  have hwf2 : env2.WF := Env.wf_of ⟨⟨hMap24, hnw24⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hb2 : env2.base 0 = rspOf m0 - 16#64 := rfl
  have hm2 : Match env2 sAfterCall m2 :=
    match_ofMachine ⟨rfl, trivial⟩
      ⟨by
        simp only [Sym.eval]
        show rspOf m2 = rspOf m0 - 16#64 + 8#64
        rw [hm2rsp]; bv_omega, trivial⟩
      trivial trivial trivial
  have hloadRet : env2.load 0 16 8 = retAddr.toBitVec := env_load_wordBytes fun i hi => by
    have h := hRet2 i (by simp [wordBytes, hi])
    rw [wordBytes_getElem_eq_byteOf retAddr.toBitVec hi] at h
    have haddr : rspOf m0 - 16#64 + BitVec.ofNat 64 (16 + i) = rspOf m0 + BitVec.ofNat 64 i := by
      rw [BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel]
    rw [hb2, haddr]
    simpa [env2, Env.ofMachine, Std.ExtHashMap.get?_eq_getElem?] using h
  refine exec_at hbInfix hrun hwf2 (fun _ h => by cases h) hm2pc hm2 fun st3 hm3 hpc3 => .done _ ?_
  have hdmem3 : st3.data.dmem = m2.dmem := hm3.dmem_eq hwf2 hS'mem
  have hrsp3 : rspOf st3.data = rspOf m0 + 8#64 := by
    have h := hm3.regs .rsp _ hS'rsp
    simp only [Sym.eval, hb2] at h
    show st3.data.regs.get64 .rsp = rspOf m0 + 8#64
    rw [h]; bv_omega
  have hrax3 : reg st3.data .rax = outVal := by
    have h := hm3.regs .rax raxSym hS'rax
    rw [← hOut env2 rfl]
    exact h
  refine ⟨?_, hrsp3, hrax3, ?_, ?_, ?_⟩
  · simp only [PcOk, Sym.eval, hloadRet] at hpc3
    rw [hpc3, Int64.ofBitVec_toBitVec]
  · intro p hp; rw [hdmem3]; exact h02same p hp
  · intro r hr
    have h := hm3.regs r _ (hS'saved r (mem_calleeSavedList hr))
    simpa [Sym.eval, env2, Env.ofMachine] using h.trans (hm2regs r hr)
  · intro p hp; rw [hdmem3]; exact h02kept p hp

private theorem verify_bool_confined_raw [Host]
    {kBool kVerify kMemcpy kMemset kKeccakF kUpdate kFinalize kHash : Nat}
    (hBool : Placed XmssBool.code kBool)
    (hVerify : Placed NativeRustcX64.Xmss.XmssVerify.code kVerify)
    (hMemcpy : Placed Common.Memcpy.code kMemcpy)
    (hMemset : Placed Common.Memset.code kMemset)
    (hKeccakF : Placed Common.KeccakF.code kKeccakF)
    (hUpdate : Placed Common.Update.code kUpdate)
    (hFinalize : Placed Common.Finalize.code kFinalize)
    (hHash : Placed Common.Hash.code kHash)
    (pkBytes : Vector UInt8 pkSize) (msgBytes : Vector UInt8 msgSize) (sigBytes : Vector UInt8 sigSize)
    (initState : MachineData) (retAddr : Int64)
    (hStackOk : StackOk initState wrapperStackSize)
    (hRetAddr : BytesAt initState.dmem (rspOf initState) (wordBytes (UInt64.ofBitVec retAddr.toBitVec)))
    (hRoundConsts : WrapperReadOnlyBuf initState.dmem roundConstsAddr roundConstsBytes initState)
    (hPkBuf : WrapperReadOnlyBuf initState.dmem (reg initState .rdi) pkBytes.toList initState)
    (hMsgBuf : WrapperReadOnlyBuf initState.dmem (reg initState .rsi) msgBytes.toList initState)
    (hSigBuf : WrapperReadOnlyBuf initState.dmem (reg initState .rdx) sigBytes.toList initState)
    (hGotSlots : GotSlotsOk initState wrapperStackSize ["xmss_verify", "memcpy", "memset"]) :
    let allowedRegions := [
      (stackBottomAddr initState wrapperStackSize, wrapperStackSize + retAddrSize),
      (reg initState .rdi, pkSize), (reg initState .rsi, msgSize), (reg initState .rdx, sigSize),
      (roundConstsAddr, roundConstsSize),
      (gotAddr "xmss_verify", gotSlotSize), (gotAddr "memcpy", gotSlotSize), (gotAddr "memset", gotSlotSize)]
    let confinedState := { initState with dmem := restrictMemory initState.dmem allowedRegions }
    Eventually (step1 Host.exe)
      (fun finalState ↦
        finalState.pc = retAddr ∧
        rspOf finalState.data = rspOf confinedState + 8#64 ∧
        reg finalState.data .rax = (if LeanXmss.verifyWithKeccak ⟨pkBytes⟩ (leafIndexOf (reg initState .rcx)) ⟨msgBytes⟩ ⟨sigBytes⟩
          then 1 else 0) ∧
        SameOutside confinedState.dmem finalState.data.dmem
          (InRange (stackBottomAddr confinedState wrapperStackSize) wrapperStackSize) ∧
        CalleeSavedAndMemKept confinedState finalState.data)
      ⟨confinedState, Labels.label XmssBool.entryLabel⟩ := by
  dsimp only
  let allowedRegions := [
    (stackBottomAddr initState wrapperStackSize, wrapperStackSize + retAddrSize),
    (reg initState .rdi, pkSize), (reg initState .rsi, msgSize), (reg initState .rdx, sigSize),
    (roundConstsAddr, roundConstsSize),
    (gotAddr "xmss_verify", gotSlotSize), (gotAddr "memcpy", gotSlotSize), (gotAddr "memset", gotSlotSize)]
  let m0 : MachineData := { initState with dmem := restrictMemory initState.dmem allowedRegions }
  have hStack0 : StackOk m0 wrapperStackSize :=
    ⟨hStackOk.1, hStackOk.2.1, hStackOk.2.2.restrict List.mem_cons_self⟩
  have hRet0 : BytesAt m0.dmem (rspOf m0) (wordBytes (UInt64.ofBitVec retAddr.toBitVec)) := by
    intro i hi
    have hi8 : i < 8 := by simpa [wordBytes] using hi
    have haddr : rspOf initState + BitVec.ofNat 64 i =
        stackBottomAddr initState wrapperStackSize + BitVec.ofNat 64 (wrapperStackSize + i) := by
      simp only [stackBottomAddr, stackBelow, wrapperStackSize, xmssStackSize_eq]
      bv_omega
    show (restrictMemory initState.dmem allowedRegions).get? (rspOf initState + BitVec.ofNat 64 i) = _
    rw [haddr, restrictMemory_inside initState.dmem (n := wrapperStackSize + retAddrSize)
      List.mem_cons_self (by unfold retAddrSize; omega), ← haddr]
    exact hRetAddr i hi
  have hRC0 := hRoundConsts.restrict (areas := allowedRegions) (by change (roundConstsAddr, roundConstsSize) ∈ allowedRegions; simp [allowedRegions])
  have hPk0 := hPkBuf.restrict (areas := allowedRegions) (by simp [allowedRegions, pkBytes.length_toList])
  have hMsg0 := hMsgBuf.restrict (areas := allowedRegions) (by simp [allowedRegions, msgBytes.length_toList])
  have hSig0 := hSigBuf.restrict (areas := allowedRegions) (by simp [allowedRegions, sigBytes.length_toList])
  have hGot0 : GotSlotsOk m0 wrapperStackSize ["xmss_verify", "memcpy", "memset"] := by
    refine ⟨?_, hGotSlots.2⟩
    intro l hl
    obtain ⟨hb, hn, hs, ha⟩ := hGotSlots.1 l hl
    refine ⟨hb.restrict ?_, hn, hs, ha⟩
    simp only [Int.toBytes_length]
    simp at hl
    rcases hl with rfl | rfl | rfl <;> simp [allowedRegions]
  have hEntry := hBool.label XmssBool.entry_at
  rw [hEntry, XmssBool.entryOffset, Nat.add_zero]
  have hsp0 := hStack0.1
  have hsp08 := hStack0.2.1
  have h16 : (rspOf m0 - 16#64).toNat = (rspOf m0).toNat - 16 := toNat_sub_small (by
    simp only [wrapperStackSize, xmssStackSize_eq] at hsp0
    omega)
  have hnw24 : NoWrap (rspOf m0 - 16#64) 24 := by show (rspOf m0 - 16#64).toNat + 24 ≤ 2 ^ 64; rw [h16]; omega
  have hnw16 : NoWrap (rspOf m0 - 16#64) 16 := by show (rspOf m0 - 16#64).toNat + 16 ≤ 2 ^ 64; rw [h16]; omega
  have hMap24_0 : Mapped m0.dmem (rspOf m0 - 16#64) 24 := fun i hi => by
    have h := hStack0.2.2 (xmssStackSize + i) (by unfold wrapperStackSize; omega)
    rwa [frame_addr_add] at h
  obtain ⟨hGotSV_bytes, hGotSV_nw, hGotSV_ap, _⟩ := hGot0.1 "xmss_verify" (by simp)
  have ⟨hGotSV_ap24, _⟩ := apart_sub_16 (a := gotAddr "xmss_verify") (n := 8) hsp0 hsp08
    (by simpa [stackBottomAddr, stackBelow, retAddrSize] using hGotSV_ap)
  let retAddr1 : Int64 := Host.addrOf (kBool + XmssBool.b0.length)
  let env0 := Env.ofMachine m0 [(rspOf m0 - 16#64, 24), (gotAddr "xmss_verify", 8)] (ret := retAddr1.toBitVec)
  have hwf0 : env0.WF := Env.wf_of
    ⟨⟨hMap24_0, hnw24⟩,
     ⟨fun i hi => by
        show (m0.dmem.get? (gotAddr "xmss_verify" + BitVec.ofNat 64 i)).isSome = true
        rw [hGotSV_bytes i (by simp [Int.toBytes_length, hi])]; rfl, hGotSV_nw⟩,
     trivial⟩
    (List.pairwise_pair.mpr hGotSV_ap24.symm)
  have hb0_0 : env0.base 0 = rspOf m0 - 16#64 := rfl
  have hb0_1 : env0.base 1 = gotAddr "xmss_verify" := rfl
  have hm0_base : Match env0 (init [24, 8] [(.rsp, .ptr 0 16)] (aliases := [(.gotSlot "xmss_verify", 1, 0)])) m0 :=
    match_ofMachine ⟨rfl, rfl, trivial⟩
      ⟨by simp only [Sym.eval]; exact (BitVec.sub_add_cancel _ _).symm, trivial⟩
      trivial trivial
      ⟨by simp only [Sym.eval, gotAddr]; simp, trivial⟩
  have hm0 : Match env0 sCall m0 := hm0_base.withKnownBytes fun i hi => by
    have hb := hGotSV_bytes i (by simp [Int.toBytes_length, hi])
    rw [intToBytes_getElem_eq_byteOf _ hi] at hb
    rw [hb0_1, Nat.zero_add]
    simpa [env0, Env.ofMachine, Sym.eval, Std.ExtHashMap.get?_eq_getElem?] using hb
  refine exec_then (infix_of XmssBool.b0_in_code (by simp [XmssBool.b0]) hBool) bool_b0 hwf0
    (fun _ _ => rfl) hm0 fun st1 hm1 hpc1 => ?_
  obtain ⟨m1, pc1⟩ := st1
  obtain ⟨hpc1_call, _⟩ := hpc1
  have h01same : SameOutside m0.dmem m1.dmem (InRange (rspOf m0 - 16#64) 16) := by
    intro p hp
    refine hm1.get?_mem0 hwf0 fun hw => hp ?_
    rw [inRange_iff hnw16]
    have hmem : ∀ w ∈ (match exec XmssBool.b0 sCall with | some (S', _) => S'.mem | none => []),
        w.r = 0 ∧ w.off + w.n ≤ 16 := by decide +kernel
    rw [bool_b0] at hmem
    obtain ⟨w, hwm, b, sz, hreg, hle1, hlt2⟩ := hw
    obtain ⟨hr0, hle⟩ := hmem w hwm
    rw [hr0] at hreg
    simp [env0, Env.ofMachine] at hreg
    obtain ⟨rfl, rfl⟩ := hreg
    omega
  have h01kept : Kept m0.dmem m1.dmem := hm1.kept hwf0
  have hm1rsp : rspOf m1 = rspOf m0 - 16#64 := by
    have h := hm1.regs .rsp _ rfl
    simp only [Sym.eval, hb0_0] at h
    show m1.regs.get64 .rsp = rspOf m0 - 16#64
    rw [h]; bv_omega
  have hm1rdi : reg m1 .rdi = reg m0 .rdi := by simpa [Sym.eval, env0, Env.ofMachine] using hm1.regs .rdi _ rfl
  have hm1rsi : reg m1 .rsi = reg m0 .rsi := by simpa [Sym.eval, env0, Env.ofMachine] using hm1.regs .rsi _ rfl
  have hm1rdx : reg m1 .rdx = reg m0 .rdx := by simpa [Sym.eval, env0, Env.ofMachine] using hm1.regs .rdx _ rfl
  have hm1rcx : reg m1 .rcx = reg m0 .rcx := by simpa [Sym.eval, env0, Env.ofMachine] using hm1.regs .rcx _ rfl
  have hm1regs : ∀ r, calleeSaved r = true → m1.regs.get64 r = m0.regs.get64 r := by
    intro r hr
    have hall : ∀ r ∈ calleeSavedList,
        (match exec XmssBool.b0 sCall with | some (S', _) => S'.reg r | none => none) = some (.reg r) := by
      decide +kernel
    rw [bool_b0] at hall
    simpa [Sym.eval, env0, Env.ofMachine] using hm1.regs r _ (hall r (mem_calleeSavedList hr))
  have hRet1 : BytesAt m1.dmem (rspOf m1) (wordBytes (UInt64.ofBitVec retAddr1.toBitVec)) := by
    have hbw := hm1.bytesAt_write (r := 0) (o := 0) (n := 8) (b := rspOf m0 - 16#64) (sz := 24)
      (v := .retAddr) rfl (by omega) (by decide +kernel)
    intro i hi
    have hi8 : i < 8 := by simpa [wordBytes] using hi
    have hg := hbw i (by simp [hi8])
    rw [BitVec.add_zero, ← hm1rsp] at hg
    rw [wordBytes_getElem_eq_byteOf retAddr1.toBitVec hi8]
    simpa [Sym.eval, env0, Env.ofMachine] using hg
  have hStack1 : StackOk m1 xmssStackSize := by
    refine ⟨?_, ?_, ?_⟩
    · rw [hm1rsp, h16]
      simp only [wrapperStackSize, xmssStackSize_eq] at hsp0 ⊢; omega
    · rw [hm1rsp, h16]; omega
    · intro i hi
      rw [hm1rsp, sub_sub_16]
      exact h01kept _ (hStack0.2.2 i (by unfold wrapperStackSize; omega))
  have mkRO : ∀ {a bs}, WrapperReadOnlyBuf m0.dmem a bs m0 →
      ReadOnlyBuf m1.dmem a bs m1 (xmssStackSize + retAddrSize) := fun {a bs} hro => by
    have ⟨hap24, hapC⟩ := apart_sub_16 hsp0 hsp08 hro.2.2
    have hap16 : Apart a bs.length (rspOf m0 - 16#64) 16 := by unfold Apart at hap24 ⊢; omega
    refine ⟨bytesAt_of_sameOutside hro.1 hro.2.1 hnw16 hap16 h01same, hro.2.1, ?_⟩
    simpa [stackBottomAddr, stackBelow, hm1rsp] using hapC
  have hGot1 : GotSlotsOk m1 xmssStackSize ["memcpy", "memset"] := by
    have hsub := hGot0.symbols (symbols' := ["memcpy", "memset"]) (by decide)
    refine hsub.transport ?_ ?_ (fun _ _ _ ha => by cases ha)
    · intro l hl i hi
      obtain ⟨_, hnwG, hapG, _⟩ := hsub.1 l hl
      have ⟨hap24, _⟩ := apart_sub_16 (a := gotAddr l) (n := 8) hsp0 hsp08 (by simpa [stackBottomAddr, stackBelow, retAddrSize] using hapG)
      refine h01same _ fun hr => ?_
      rw [inRange_iff hnw16] at hr
      unfold NoWrap at hnwG
      have hadd : (gotAddr l + BitVec.ofNat 64 i).toNat = (gotAddr l).toNat + i := toNat_add_small (by omega)
      rw [hadd] at hr; unfold Apart at hap24; omega
    · intro l hl
      obtain ⟨_, _, hapG, _⟩ := hsub.1 l hl
      have ⟨_, hapC⟩ := apart_sub_16 (a := gotAddr l) (n := 8) hsp0 hsp08 (by simpa [stackBottomAddr, stackBelow, retAddrSize] using hapG)
      simpa [hm1rsp, retAddrSize] using hapC
  have hCall := verify_confined_framed hVerify hMemcpy hMemset hKeccakF hUpdate hFinalize hHash
    pkBytes msgBytes sigBytes m1 retAddr1 hStack1 hRet1 (mkRO hRC0)
    (by rw [hm1rdi]; exact mkRO hPk0) (by rw [hm1rsi]; exact mkRO hMsg0) (by rw [hm1rdx]; exact mkRO hSig0) hGot1
  have hpc1_eq : pc1 = Labels.label NativeRustcX64.Xmss.XmssVerify.entryLabel := hpc1_call
  rw [← hpc1_eq] at hCall
  refine Eventually.bind hCall fun st2 ⟨hpc2, hrsp2, hrax2, h12same, ⟨h12regs, h12kept⟩⟩ => ?_
  have hpc2' : st2.pc = Host.addrOf (kBool + XmssBool.b1Offset) := by
    rw [hpc2]; rfl
  have hnwC : NoWrap (rspOf m0 - 16#64 - BitVec.ofNat 64 xmssStackSize) xmssStackSize := by
    rw [sub_sub_16]
    show (rspOf m0 - BitVec.ofNat 64 wrapperStackSize).toNat + xmssStackSize ≤ 2 ^ 64
    rw [toNat_sub_small hsp0]; have := (rspOf m0).isLt
    simp only [wrapperStackSize, xmssStackSize_eq] at hsp0 ⊢; omega
  have h12same' : SameOutside m1.dmem st2.data.dmem
      (InRange (rspOf m0 - 16#64 - BitVec.ofNat 64 xmssStackSize) xmssStackSize) := by
    simpa [stackBottomAddr, stackBelow, hm1rsp] using h12same
  have h02same : SameOutside m0.dmem st2.data.dmem
      (InRange (stackBottomAddr m0 wrapperStackSize) wrapperStackSize) := by
    intro p hp; have ⟨hp16, hpC⟩ := inRange_split hsp0 hp
    exact (h12same' p hpC).trans (h01same p hp16)
  have h02kept : Kept m0.dmem st2.data.dmem := fun p hp => h12kept p (h01kept p hp)
  have hRet2 : BytesAt st2.data.dmem (rspOf m0) (wordBytes (UInt64.ofBitVec retAddr.toBitVec)) := by
    intro i hi
    have hi8 : i < 8 := by simpa [wordBytes] using hi
    have hnwW : NoWrap (stackBottomAddr m0 wrapperStackSize) wrapperStackSize := by
      show (rspOf m0 - BitVec.ofNat 64 wrapperStackSize).toNat + wrapperStackSize ≤ 2 ^ 64
      rw [toNat_sub_small hsp0]; have := (rspOf m0).isLt; omega
    rw [h02same _ fun hr => by
      rw [inRange_iff hnwW] at hr
      rw [show (stackBottomAddr m0 wrapperStackSize).toNat = (rspOf m0).toNat - wrapperStackSize from toNat_sub_small hsp0] at hr
      have hadd : (rspOf m0 + BitVec.ofNat 64 i).toNat = (rspOf m0).toNat + i := toNat_add_small (by omega)
      rw [hadd] at hr; omega]
    exact hRet0 i hi
  have hMap24_2 : Mapped st2.data.dmem (rspOf m0 - 16#64) 24 := fun i hi =>
    h12kept _ (h01kept _ (hMap24_0 i hi))
  have hm2rsp : rspOf st2.data = rspOf m0 - 8#64 := by rw [hrsp2, hm1rsp]; bv_omega
  have hm2regs : ∀ r, calleeSaved r = true → st2.data.regs.get64 r = m0.regs.get64 r :=
    fun r hr => (h12regs r hr).trans (hm1regs r hr)
  refine x64_wrapper_epilogue (infix_of XmssBool.b1_in_code (by simp [XmssBool.b1]) hBool) bool_b1
    (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) hsp0 hsp08 hMap24_2 hRet2
    hm2rsp hpc2' hm2regs h02same h02kept ?_
  intro env hregs
  simp only [Sym.eval, SBool.eval, CmpOp.apply, low_W64, hregs]
  have hrax_val : st2.data.regs.get64 .rax = (if LeanXmss.verifyWithKeccak ⟨pkBytes⟩ (leafIndexOf (reg initState .rcx)) ⟨msgBytes⟩ ⟨sigBytes⟩ then 1 else 0) := by
    rw [hm1rcx] at hrax2; exact hrax2
  rw [hrax_val]
  cases LeanXmss.verifyWithKeccak ⟨pkBytes⟩ (leafIndexOf (reg initState .rcx)) ⟨msgBytes⟩ ⟨sigBytes⟩ <;> decide +kernel

/-- **x86-64 `xmss_verify_bool` is correct, read/write confined, and preserves `zmms` and `df`**. -/
theorem verify_bool_confined [h : Host]
    {kBool kVerify kMemcpy kMemset kKeccakF kUpdate kFinalize kHash : Nat}
    (hBool : Placed XmssBool.code kBool)
    (hVerify : Placed NativeRustcX64.Xmss.XmssVerify.code kVerify)
    (hMemcpy : Placed Common.Memcpy.code kMemcpy)
    (hMemset : Placed Common.Memset.code kMemset)
    (hKeccakF : Placed Common.KeccakF.code kKeccakF)
    (hUpdate : Placed Common.Update.code kUpdate)
    (hFinalize : Placed Common.Finalize.code kFinalize)
    (hHash : Placed Common.Hash.code kHash)
    (pkBytes : Vector UInt8 pkSize) (msgBytes : Vector UInt8 msgSize) (sigBytes : Vector UInt8 sigSize)
    (initState : MachineData) (retAddr : Int64)
    (hStackOk : StackOk initState wrapperStackSize)
    (hRetAddr : BytesAt initState.dmem (rspOf initState) (wordBytes (UInt64.ofBitVec retAddr.toBitVec)))
    (hRoundConsts : WrapperReadOnlyBuf initState.dmem roundConstsAddr roundConstsBytes initState)
    (hPkBuf : WrapperReadOnlyBuf initState.dmem (reg initState .rdi) pkBytes.toList initState)
    (hMsgBuf : WrapperReadOnlyBuf initState.dmem (reg initState .rsi) msgBytes.toList initState)
    (hSigBuf : WrapperReadOnlyBuf initState.dmem (reg initState .rdx) sigBytes.toList initState)
    (hGotSlots : GotSlotsOk initState wrapperStackSize ["xmss_verify", "memcpy", "memset"]) :
    let allowedRegions := [
      (stackBottomAddr initState wrapperStackSize, wrapperStackSize + retAddrSize),
      (reg initState .rdi, pkSize), (reg initState .rsi, msgSize), (reg initState .rdx, sigSize),
      (roundConstsAddr, roundConstsSize),
      (gotAddr "xmss_verify", gotSlotSize), (gotAddr "memcpy", gotSlotSize), (gotAddr "memset", gotSlotSize)]
    let confinedState := { initState with dmem := restrictMemory initState.dmem allowedRegions }
    (∀ addr, ¬ InRegions allowedRegions addr → confinedState.dmem.get? addr = none) ∧
    Eventually (step1 Host.exe)
      (fun finalState ↦
        finalState.pc = retAddr ∧
        rspOf finalState.data = rspOf confinedState + 8#64 ∧
        reg finalState.data .rax = (if LeanXmss.verifyWithKeccak ⟨pkBytes⟩ (leafIndexOf (reg initState .rcx)) ⟨msgBytes⟩ ⟨sigBytes⟩
          then 1 else 0) ∧
        SameOutside confinedState.dmem finalState.data.dmem
          (InRange (stackBottomAddr confinedState wrapperStackSize) wrapperStackSize) ∧
        CalleeSavedAndMemKept confinedState finalState.data ∧
        finalState.data.zmms = confinedState.zmms ∧
        finalState.data.df = confinedState.df)
      ⟨confinedState, Labels.label XmssBool.entryLabel⟩ := by
  dsimp only
  refine ⟨fun addr hOut => restrictMemory_outside initState.dmem hOut, ?_⟩
  have hnoBool : XmssBool.code.all noZmmsDf = true := by decide +kernel
  have hnoVerify : NativeRustcX64.Xmss.XmssVerify.code.all noZmmsDf = true := by decide +kernel
  have hnoMemcpy : Common.Memcpy.code.all noZmmsDf = true := Common.Memcpy.code_noZmmsDf
  have hnoMemset : Common.Memset.code.all noZmmsDf = true := Common.Memset.code_noZmmsDf
  have hnoKeccakF : Common.KeccakF.code.all noZmmsDf = true := Common.KeccakF.code_noZmmsDf
  have hnoUpdate : Common.Update.code.all noZmmsDf = true := Common.Update.code_noZmmsDf
  have hnoFinalize : Common.Finalize.code.all noZmmsDf = true := Common.Finalize.code_noZmmsDf
  have hnoHash : Common.Hash.code.all noZmmsDf = true := Common.Hash.code_noZmmsDf
  have hL : @instLabelsOfHost (stripZmmsDfHost h) = @instLabelsOfHost h := stripZmmsDfHost_labels h
  have hstrip := @verify_bool_confined_raw (stripZmmsDfHost h)
    _ _ _ _ _ _ _ _
    (hBool.toStripZmmsDf hnoBool) (hVerify.toStripZmmsDf hnoVerify)
    (hMemcpy.toStripZmmsDf hnoMemcpy) (hMemset.toStripZmmsDf hnoMemset)
    (hKeccakF.toStripZmmsDf hnoKeccakF) (hUpdate.toStripZmmsDf hnoUpdate)
    (hFinalize.toStripZmmsDf hnoFinalize) (hHash.toStripZmmsDf hnoHash)
    pkBytes msgBytes sigBytes initState retAddr hStackOk hRetAddr
    (hL.symm ▸ hRoundConsts) hPkBuf hMsgBuf hSigBuf
    (hL.symm ▸ hGotSlots)
  have hlifted := Eventually.lift_stripZmmsDf hstrip
  rw [hL] at hlifted
  exact Eventually.mono hlifted fun st ⟨⟨h1, h2, h3, h4, h5⟩, hz, hd⟩ => ⟨h1, h2, h3, h4, h5, hz, hd⟩

private structure ArgsKept (m0 m : MachineData) : Prop where
  rdi : m.regs.get64 .rdi = m0.regs.get64 .rdi
  rsi : m.regs.get64 .rsi = m0.regs.get64 .rsi
  rdx : m.regs.get64 .rdx = m0.regs.get64 .rdx
  rcx : m.regs.get64 .rcx = m0.regs.get64 .rcx
  r8 : m.regs.get64 .r8 = m0.regs.get64 .r8
  r9 : m.regs.get64 .r9 = m0.regs.get64 .r9
  rsp : rspOf m = rspOf m0

private theorem ArgsKept.refl (m : MachineData) : ArgsKept m m := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem stepRegBlock [Host] {kChk off : Nat} {b : List Directive}
    {S' : SState} {c : SBool} {tgt : Label} {m0 : MachineData} {st : MachineState} {R : MachineState → Prop}
    (hChk : Placed XmssChecked.code kChk)
    (hinf : b.IsInfixAt XmssChecked.code off) (hne : b ≠ [])
    (hrun : exec b sNone = some (S', .cond c tgt))
    (hmem : S'.mem = [])
    (hsav : ∀ r ∈ calleeSavedList, S'.reg r = some (.reg r))
    (hargs : ∀ r ∈ [Reg64.rdi, .rsi, .rdx, .rcx, .r8, .r9, .rsp], S'.reg r = some (.reg r))
    (hpc : st.pc = Host.addrOf (kChk + off))
    (hstd : st.data.dmem = m0.dmem)
    (hs0 : CalleeSavedAndMemKept m0 st.data)
    (ha0 : ArgsKept m0 st.data)
    (cont : ∀ st',
      st'.data.dmem = m0.dmem →
      CalleeSavedAndMemKept m0 st'.data →
      ArgsKept m0 st'.data →
      Match (Env.ofMachine st.data []) S' st'.data →
      PcOk (Env.ofMachine st.data []) (.cond c tgt) (Host.addrOf (kChk + off + b.length)) st' →
      Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  refine exec_at (infix_of hinf hne hChk) hrun (Env.wf_nil _) (fun _ h => by cases h) hpc (match_nil _)
    fun st' hm' hpc' => ?_
  have hd' : st'.data.dmem = m0.dmem := (hm'.dmem_eq (Env.wf_nil _) hmem).trans hstd
  have hs' : CalleeSavedAndMemKept m0 st'.data :=
    ⟨fun r hr => by
       have h := hm'.regs r _ (hsav r (mem_calleeSavedList hr))
       simp only [Sym.eval, Env.ofMachine] at h
       exact h.trans (hs0.1 r hr),
     fun p hp => by rw [hd']; exact hp⟩
  have hget : ∀ r ∈ [Reg64.rdi, .rsi, .rdx, .rcx, .r8, .r9, .rsp], st'.data.regs.get64 r = st.data.regs.get64 r :=
    fun r hr => by simpa [Sym.eval, Env.ofMachine] using hm'.regs r _ (hargs r hr)
  have ha' : ArgsKept m0 st'.data :=
    ⟨(hget .rdi (by simp)).trans ha0.rdi, (hget .rsi (by simp)).trans ha0.rsi,
     (hget .rdx (by simp)).trans ha0.rdx, (hget .rcx (by simp)).trans ha0.rcx,
     (hget .r8 (by simp)).trans ha0.r8, (hget .r9 (by simp)).trans ha0.r9,
     (hget .rsp (by simp)).trans ha0.rsp⟩
  exact cont st' hd' hs' ha' hm' (by simpa [Nat.add_assoc] using hpc')

private theorem stepErrRet [Host] {kChk off : Nat} {b : List Directive}
    {S' : SState} {m0 : MachineData} {retAddr : Int64} {st : MachineState} {code : BitVec 64}
    (hChk : Placed XmssChecked.code kChk)
    (hinf : b.IsInfixAt XmssChecked.code off) (hne : b ≠ [])
    (hrun : exec b sRet = some (S', .ret (.load 0 0 8)))
    (hmem : S'.mem = []) (hrsp : S'.reg .rsp = some (.ptr 0 8))
    (hsav : ∀ r ∈ calleeSavedList, S'.reg r = some (.reg r))
    (hrax : ∀ env, env.regs .rax = st.data.regs.get64 .rax → (S'.reg .rax).map (·.eval env) = some code)
    (hsp08 : (rspOf m0).toNat + 8 ≤ 2 ^ 64)
    (hRet0 : BytesAt m0.dmem (rspOf m0) (wordBytes (UInt64.ofBitVec retAddr.toBitVec)))
    (hpc : st.pc = Host.addrOf (kChk + off))
    (hstd : st.data.dmem = m0.dmem)
    (hs0 : CalleeSavedAndMemKept m0 st.data)
    (hrsp0 : rspOf st.data = rspOf m0) :
    Eventually (step1 Host.exe)
      (fun finalState ↦
        finalState.pc = retAddr ∧
        rspOf finalState.data = rspOf m0 + 8#64 ∧
        reg finalState.data .rax = code ∧
        finalState.data.dmem = m0.dmem ∧
        CalleeSavedAndMemKept m0 finalState.data) st := by
  have hMap8 : Mapped st.data.dmem (rspOf m0) 8 := fun i hi => by
    show (st.data.dmem.get? (rspOf m0 + BitVec.ofNat 64 i)).isSome = true
    rw [hstd, hRet0 i (by simp [wordBytes, hi])]; rfl
  let envR := Env.ofMachine st.data [(rspOf m0, 8)]
  have hwfR : envR.WF := Env.wf_of ⟨⟨hMap8, hsp08⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hbR : envR.base 0 = rspOf m0 := rfl
  have hmR : Match envR sRet st.data :=
    match_ofMachine ⟨rfl, trivial⟩
      ⟨by simp only [Sym.eval]; show rspOf st.data = rspOf m0 + BitVec.ofInt 64 0; rw [hrsp0]; bv_omega, trivial⟩
      trivial trivial trivial
  have hloadRet : envR.load 0 0 8 = retAddr.toBitVec := env_load_wordBytes fun i hi => by
    have h := hRet0 i (by simp [wordBytes, hi])
    rw [wordBytes_getElem_eq_byteOf retAddr.toBitVec hi] at h
    rw [hbR, Nat.zero_add]
    simpa [envR, Env.ofMachine, hstd, Std.ExtHashMap.get?_eq_getElem?] using h
  refine exec_at (infix_of hinf hne hChk) hrun hwfR (fun _ h => by cases h) hpc hmR fun st' hm' hpc' => .done _ ?_
  have hd : st'.data.dmem = m0.dmem := (hm'.dmem_eq hwfR hmem).trans hstd
  have hrsp' : rspOf st'.data = rspOf m0 + 8#64 := by
    have h := hm'.regs .rsp _ hrsp; simp only [Sym.eval, hbR] at h; exact h
  have hrax' : reg st'.data .rax = code := by
    have h := hrax envR rfl
    cases hreg : S'.reg .rax with
    | none => simp [hreg] at h
    | some sym =>
      simp [hreg] at h
      exact (hm'.regs .rax sym hreg).trans h
  refine ⟨?_, hrsp', hrax', hd, ?_, fun p hp => by rw [hd]; exact hp⟩
  · simp only [PcOk, Sym.eval, hloadRet] at hpc'
    rw [hpc', Int64.ofBitVec_toBitVec]
  · intro r hr
    have h := hm'.regs r _ (hsav r (mem_calleeSavedList hr))
    simp only [Sym.eval, envR, Env.ofMachine] at h
    exact h.trans (hs0.1 r hr)

private theorem verify_checked_invalid_raw [Host]
    {kChk : Nat} (hChk : Placed XmssChecked.code kChk)
    (initState : MachineData) (retAddr : Int64) (errCode : Nat)
    (hsp8 : (rspOf initState).toNat + 8 ≤ 2 ^ 64)
    (hRetAddr : BytesAt initState.dmem (rspOf initState) (wordBytes (UInt64.ofBitVec retAddr.toBitVec)))
    (hErr : XmssAsm.Statement.checkedErrorCode (reg initState .rdi) (reg initState .rsi)
      (reg initState .rdx) (reg initState .rcx) (reg initState .r8) (reg initState .r9) = some errCode) :
    let allowedRegions := [(rspOf initState, retAddrSize)]
    let confinedState := { initState with dmem := restrictMemory initState.dmem allowedRegions }
    Eventually (step1 Host.exe)
      (fun finalState ↦
        finalState.pc = retAddr ∧
        rspOf finalState.data = rspOf confinedState + 8#64 ∧
        reg finalState.data .rax = BitVec.ofNat 64 errCode ∧
        finalState.data.dmem = confinedState.dmem ∧
        CalleeSavedAndMemKept confinedState finalState.data)
      ⟨confinedState, Labels.label XmssChecked.entryLabel⟩ := by
  dsimp only
  let allowedRegions := [(rspOf initState, retAddrSize)]
  let m0 : MachineData := { initState with dmem := restrictMemory initState.dmem allowedRegions }
  have hRet0 : BytesAt m0.dmem (rspOf m0) (wordBytes (UInt64.ofBitVec retAddr.toBitVec)) :=
    hRetAddr.restrict (by simp [allowedRegions, wordBytes, retAddrSize])
  have hEntry : Labels.label XmssChecked.entryLabel = Host.addrOf (kChk + XmssChecked.b0Offset) := by
    simpa [XmssChecked.entryOffset, XmssChecked.b0Offset] using hChk.label XmssChecked.entry_at
  have hlbl2 : Labels.label XmssChecked.label_2 = Host.addrOf (kChk + XmssChecked.b11Offset) := hChk.label XmssChecked.label_2_at
  have hlbl3 : Labels.label XmssChecked.label_3 = Host.addrOf (kChk + XmssChecked.b12Offset) := hChk.label XmssChecked.label_3_at
  have hlbl7 : Labels.label XmssChecked.label_7 = Host.addrOf (kChk + XmssChecked.b13Offset) := hChk.label XmssChecked.label_7_at
  have hlbl11 : Labels.label XmssChecked.label_11 = Host.addrOf (kChk + XmssChecked.b14Offset) := hChk.label XmssChecked.label_11_at
  have hs0 : CalleeSavedAndMemKept m0 m0 := ⟨fun _ _ => rfl, fun _ h => h⟩
  have ha0 : ArgsKept m0 m0 := ArgsKept.refl m0
  have ret3 {st : MachineState} {c : Nat} (hpc : st.pc = Host.addrOf (kChk + XmssChecked.b12Offset))
      (hd : st.data.dmem = m0.dmem) (hs : CalleeSavedAndMemKept m0 st.data) (hrsp : rspOf st.data = rspOf m0)
      (hrax : st.data.regs.get64 .rax = BitVec.ofNat 64 c) :=
    stepErrRet (m0 := m0) (code := BitVec.ofNat 64 c) hChk XmssChecked.b12_in_code (by simp [XmssChecked.b12]) chk_b12 (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
      (fun env he => by show Option.map _ (some (Sym.reg .rax)) = some _; simp [Sym.eval, he, hrax]) hsp8 hRet0 hpc hd hs hrsp
  have ret2 {st : MachineState} (hpc : st.pc = Host.addrOf (kChk + XmssChecked.b11Offset))
      (hd : st.data.dmem = m0.dmem) (hs : CalleeSavedAndMemKept m0 st.data) (hrsp : rspOf st.data = rspOf m0) :
      Eventually (step1 Host.exe)
        (fun finalState ↦
          finalState.pc = retAddr ∧ rspOf finalState.data = rspOf m0 + 8#64 ∧
          reg finalState.data .rax = BitVec.ofNat 64 2 ∧
          finalState.data.dmem = m0.dmem ∧ CalleeSavedAndMemKept m0 finalState.data) st := by
    refine exec_at (infix_of XmssChecked.b11_in_code (by simp [XmssChecked.b11]) hChk) chk_b11
      (Env.wf_nil _) (fun _ h => by cases h) hpc (match_nil _) fun st' hm' hpc' => ?_
    have hd' : st'.data.dmem = m0.dmem := (hm'.dmem_eq (Env.wf_nil _) (by decide +kernel)).trans hd
    have hsav11 : ∀ r ∈ calleeSavedList,
        (match exec XmssChecked.b11 sNone with | some (S', _) => S'.reg r | none => none) = some (.reg r) := by
      decide +kernel
    rw [chk_b11] at hsav11
    have hs' : CalleeSavedAndMemKept m0 st'.data :=
      ⟨fun r hr => by
         have h := hm'.regs r _ (hsav11 r (mem_calleeSavedList hr))
         simp only [Sym.eval, Env.ofMachine] at h
         exact h.trans (hs.1 r hr),
       fun p hp => by rw [hd']; exact hp⟩
    have hrsp' : rspOf st'.data = rspOf m0 := by
      have h := hm'.regs .rsp _ rfl; simp only [Sym.eval, Env.ofMachine] at h; exact h.trans hrsp
    have hrax' : st'.data.regs.get64 .rax = BitVec.ofNat 64 2 := by simpa [Sym.eval] using hm'.regs .rax _ rfl
    exact ret3 (by simp only [PcOk] at hpc'; rw [hpc']; rfl) hd' hs' hrsp' hrax'
  have ret4 {st : MachineState} (hpc : st.pc = Host.addrOf (kChk + XmssChecked.b13Offset))
      (hd : st.data.dmem = m0.dmem) (hs : CalleeSavedAndMemKept m0 st.data) (hrsp : rspOf st.data = rspOf m0) :=
    stepErrRet (m0 := m0) (code := BitVec.ofNat 64 4) hChk XmssChecked.b13_in_code (by simp [XmssChecked.b13]) chk_b13 (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
      (fun _ _ => rfl) hsp8 hRet0 hpc hd hs hrsp
  have ret6 {st : MachineState} (hpc : st.pc = Host.addrOf (kChk + XmssChecked.b14Offset))
      (hd : st.data.dmem = m0.dmem) (hs : CalleeSavedAndMemKept m0 st.data) (hrsp : rspOf st.data = rspOf m0) :=
    stepErrRet (m0 := m0) (code := BitVec.ofNat 64 6) hChk XmssChecked.b14_in_code (by simp [XmssChecked.b14]) chk_b14 (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
      (fun _ _ => rfl) hsp8 hRet0 hpc hd hs hrsp
  unfold XmssAsm.Statement.checkedErrorCode at hErr
  refine stepRegBlock hChk XmssChecked.b0_in_code (by simp [XmssChecked.b0]) chk_b0 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hEntry rfl hs0 ha0 fun s1 hd1 hs1 ha1 hm1 hp1 => ?_
  have hrax1 : s1.data.regs.get64 .rax = BitVec.ofNat 64 3 := by simpa [Sym.eval] using hm1.regs .rax _ rfl
  by_cases h1 : reg initState .rsi = 0#64
  · simp only [h1, ↓reduceIte, Option.some.injEq] at hErr; subst hErr
    simp only [PcOk, SBool.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64, Sym.eval, Env.ofMachine, show initState.regs.get64 .rsi = 0#64 from h1, BitVec.and_self, beq_self_eq_true, ↓reduceIte] at hp1
    exact ret3 (hp1.trans hlbl3) hd1 hs1 ha1.rsp hrax1
  · simp only [h1, ↓reduceIte] at hErr
    have h1' : (initState.regs.get64 .rsi &&& initState.regs.get64 .rsi == 0#64) = false := by rw [BitVec.and_self]; exact beq_false_of_ne h1
    simp only [PcOk, SBool.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64, Sym.eval, Env.ofMachine, h1', Bool.false_eq_true, ↓reduceIte] at hp1
    refine stepRegBlock hChk XmssChecked.b1_in_code (by simp [XmssChecked.b1]) chk_b1 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) hp1 hd1 hs1 ha1 fun s2 hd2 hs2 ha2 hm2 hp2 => ?_
    have hrax2 : s2.data.regs.get64 .rax = BitVec.ofNat 64 3 := by
      have h := hm2.regs .rax _ rfl; simp only [Sym.eval, Env.ofMachine] at h; exact h.trans hrax1
    by_cases h2 : reg initState .rdi = 0#64
    · simp only [h2, ↓reduceIte, Option.some.injEq] at hErr; subst hErr
      have hrdi : s1.data.regs.get64 .rdi = 0#64 := ha1.rdi.trans h2
      simp only [PcOk, SBool.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64, Sym.eval, Env.ofMachine, hrdi, BitVec.and_self, beq_self_eq_true, ↓reduceIte] at hp2
      exact ret2 (hp2.trans hlbl2) hd2 hs2 ha2.rsp
    · simp only [h2, ↓reduceIte] at hErr
      have h2' : (s1.data.regs.get64 .rdi &&& s1.data.regs.get64 .rdi == 0#64) = false := by
        rw [BitVec.and_self, ha1.rdi]; exact beq_false_of_ne h2
      simp only [PcOk, SBool.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64, Sym.eval, Env.ofMachine, h2', Bool.false_eq_true, ↓reduceIte] at hp2
      refine stepRegBlock hChk XmssChecked.b2_in_code (by simp [XmssChecked.b2]) chk_b2 (by decide +kernel)
        (by decide +kernel) (by decide +kernel) hp2 hd2 hs2 ha2 fun s3 hd3 hs3 ha3 hm3 hp3 => ?_
      have hrax3 : s3.data.regs.get64 .rax = BitVec.ofNat 64 3 := by
        have h := hm3.regs .rax _ rfl; simp only [Sym.eval, Env.ofMachine] at h; exact h.trans hrax2
      split at hErr
      · next h3 =>
        cases hErr
        have h3' : (s2.data.regs.get64 .rsi == 40#64) = false := by rw [ha2.rsi]; exact beq_false_of_ne h3
        simp only [PcOk, SBool.eval, CmpOp.apply, low_W64, Sym.eval, Env.ofMachine, h3', Bool.not_false, ↓reduceIte] at hp3
        exact ret3 (hp3.trans hlbl3) hd3 hs3 ha3.rsp hrax3
      · next h3 =>
        have h3' : s2.data.regs.get64 .rsi = 40#64 := ha2.rsi.trans (Classical.not_not.mp h3)
        simp only [PcOk, SBool.eval, CmpOp.apply, low_W64, Sym.eval, Env.ofMachine, h3', beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hp3
        refine stepRegBlock hChk XmssChecked.b3_in_code (by simp [XmssChecked.b3]) chk_b3 (by decide +kernel)
          (by decide +kernel) (by decide +kernel) hp3 hd3 hs3 ha3 fun s4 hd4 hs4 ha4 hm4 hp4 => ?_
        have hrax4 : s4.data.regs.get64 .rax = BitVec.ofNat 64 5 := by simpa [Sym.eval] using hm4.regs .rax _ rfl
        by_cases h4 : reg initState .rcx = 0#64
        · simp only [h4, ↓reduceIte, Option.some.injEq] at hErr; subst hErr
          have hrcx : s3.data.regs.get64 .rcx = 0#64 := ha3.rcx.trans h4
          simp only [PcOk, SBool.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64, Sym.eval, Env.ofMachine, hrcx, BitVec.and_self, beq_self_eq_true, ↓reduceIte] at hp4
          exact ret3 (hp4.trans hlbl3) hd4 hs4 ha4.rsp hrax4
        · simp only [h4, ↓reduceIte] at hErr
          have h4' : (s3.data.regs.get64 .rcx &&& s3.data.regs.get64 .rcx == 0#64) = false := by
            rw [BitVec.and_self, ha3.rcx]; exact beq_false_of_ne h4
          simp only [PcOk, SBool.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64, Sym.eval, Env.ofMachine, h4', Bool.false_eq_true, ↓reduceIte] at hp4
          refine stepRegBlock hChk XmssChecked.b4_in_code (by simp [XmssChecked.b4]) chk_b4 (by decide +kernel)
            (by decide +kernel) (by decide +kernel) hp4 hd4 hs4 ha4 fun s5 hd5 hs5 ha5 hm5 hp5 => ?_
          have hrax5 : s5.data.regs.get64 .rax = BitVec.ofNat 64 5 := by
            have h := hm5.regs .rax _ rfl; simp only [Sym.eval, Env.ofMachine] at h; exact h.trans hrax4
          by_cases h5 : reg initState .rdx = 0#64
          · simp only [h5, ↓reduceIte, Option.some.injEq] at hErr; subst hErr
            have hrdx : s4.data.regs.get64 .rdx = 0#64 := ha4.rdx.trans h5
            simp only [PcOk, SBool.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64, Sym.eval, Env.ofMachine, hrdx, BitVec.and_self, beq_self_eq_true, ↓reduceIte] at hp5
            exact ret4 (hp5.trans hlbl7) hd5 hs5 ha5.rsp
          · simp only [h5, ↓reduceIte] at hErr
            have h5' : (s4.data.regs.get64 .rdx &&& s4.data.regs.get64 .rdx == 0#64) = false := by
              rw [BitVec.and_self, ha4.rdx]; exact beq_false_of_ne h5
            simp only [PcOk, SBool.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64, Sym.eval, Env.ofMachine, h5', Bool.false_eq_true, ↓reduceIte] at hp5
            refine stepRegBlock hChk XmssChecked.b5_in_code (by simp [XmssChecked.b5]) chk_b5 (by decide +kernel)
              (by decide +kernel) (by decide +kernel) hp5 hd5 hs5 ha5 fun s6 hd6 hs6 ha6 hm6 hp6 => ?_
            have hrax6 : s6.data.regs.get64 .rax = BitVec.ofNat 64 5 := by
              have h := hm6.regs .rax _ rfl; simp only [Sym.eval, Env.ofMachine] at h; exact h.trans hrax5
            split at hErr
            · next h6 =>
              cases hErr
              have h6' : (s5.data.regs.get64 .rcx == 40#64) = false := by rw [ha5.rcx]; exact beq_false_of_ne h6
              simp only [PcOk, SBool.eval, CmpOp.apply, low_W64, Sym.eval, Env.ofMachine, h6', Bool.not_false, ↓reduceIte] at hp6
              exact ret3 (hp6.trans hlbl3) hd6 hs6 ha6.rsp hrax6
            · next h6 =>
              have h6' : s5.data.regs.get64 .rcx = 40#64 := ha5.rcx.trans (Classical.not_not.mp h6)
              simp only [PcOk, SBool.eval, CmpOp.apply, low_W64, Sym.eval, Env.ofMachine, h6', beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hp6
              refine stepRegBlock hChk XmssChecked.b6_in_code (by simp [XmssChecked.b6]) chk_b6 (by decide +kernel)
                (by decide +kernel) (by decide +kernel) hp6 hd6 hs6 ha6 fun s7 hd7 hs7 ha7 hm7 hp7 => ?_
              have hrax7 : s7.data.regs.get64 .rax = BitVec.ofNat 64 7 := by simpa [Sym.eval] using hm7.regs .rax _ rfl
              by_cases h7 : reg initState .r9 = 0#64
              · simp only [h7, ↓reduceIte, Option.some.injEq] at hErr; subst hErr
                have hr9 : s6.data.regs.get64 .r9 = 0#64 := ha6.r9.trans h7
                simp only [PcOk, SBool.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64, Sym.eval, Env.ofMachine, hr9, BitVec.and_self, beq_self_eq_true, ↓reduceIte] at hp7
                exact ret3 (hp7.trans hlbl3) hd7 hs7 ha7.rsp hrax7
              · simp only [h7, ↓reduceIte] at hErr
                have h7' : (s6.data.regs.get64 .r9 &&& s6.data.regs.get64 .r9 == 0#64) = false := by
                  rw [BitVec.and_self, ha6.r9]; exact beq_false_of_ne h7
                simp only [PcOk, SBool.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64, Sym.eval, Env.ofMachine, h7', Bool.false_eq_true, ↓reduceIte] at hp7
                refine stepRegBlock hChk XmssChecked.b7_in_code (by simp [XmssChecked.b7]) chk_b7 (by decide +kernel)
                  (by decide +kernel) (by decide +kernel) hp7 hd7 hs7 ha7 fun s8 hd8 hs8 ha8 hm8 hp8 => ?_
                have hrax8 : s8.data.regs.get64 .rax = BitVec.ofNat 64 7 := by
                  have h := hm8.regs .rax _ rfl; simp only [Sym.eval, Env.ofMachine] at h; exact h.trans hrax7
                by_cases h8 : reg initState .r8 = 0#64
                · simp only [h8, ↓reduceIte, Option.some.injEq] at hErr; subst hErr
                  have hr8 : s7.data.regs.get64 .r8 = 0#64 := ha7.r8.trans h8
                  simp only [PcOk, SBool.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64, Sym.eval, Env.ofMachine, hr8, BitVec.and_self, beq_self_eq_true, ↓reduceIte] at hp8
                  exact ret6 (hp8.trans hlbl11) hd8 hs8 ha8.rsp
                · simp only [h8, ↓reduceIte] at hErr
                  have h8' : (s7.data.regs.get64 .r8 &&& s7.data.regs.get64 .r8 == 0#64) = false := by
                    rw [BitVec.and_self, ha7.r8]; exact beq_false_of_ne h8
                  simp only [PcOk, SBool.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64, Sym.eval, Env.ofMachine, h8', Bool.false_eq_true, ↓reduceIte] at hp8
                  refine stepRegBlock hChk XmssChecked.b8_in_code (by simp [XmssChecked.b8]) chk_b8 (by decide +kernel)
                    (by decide +kernel) (by decide +kernel) hp8 hd8 hs8 ha8 fun s9 hd9 hs9 ha9 hm9 hp9 => ?_
                  have hrax9 : s9.data.regs.get64 .rax = BitVec.ofNat 64 7 := by
                    have h := hm9.regs .rax _ rfl; simp only [Sym.eval, Env.ofMachine] at h; exact h.trans hrax8
                  split at hErr
                  · next h9 =>
                    cases hErr
                    have h9' : (s8.data.regs.get64 .r9 == 2260#64) = false := by rw [ha8.r9]; exact beq_false_of_ne h9
                    simp only [PcOk, SBool.eval, CmpOp.apply, low_W64, Sym.eval, Env.ofMachine, h9', Bool.not_false, ↓reduceIte] at hp9
                    exact ret3 (hp9.trans hlbl3) hd9 hs9 ha9.rsp hrax9
                  · cases hErr

/-- **x86-64 `xmss_verify_checked` rejects invalid pointer/length inputs** confined to ONLY the
8-byte return address at `RSP`, returning the exact error code `2..7` in `RAX` and preserving
every byte of memory, callee-saved registers, `zmms`, and `df`. -/
theorem verify_checked_invalid [h : Host]
    {kChk : Nat} (hChk : Placed XmssChecked.code kChk)
    (initState : MachineData) (retAddr : Int64) (errCode : Nat)
    (hsp8 : (rspOf initState).toNat + 8 ≤ 2 ^ 64)
    (hRetAddr : BytesAt initState.dmem (rspOf initState) (wordBytes (UInt64.ofBitVec retAddr.toBitVec)))
    (hErr : XmssAsm.Statement.checkedErrorCode (reg initState .rdi) (reg initState .rsi)
      (reg initState .rdx) (reg initState .rcx) (reg initState .r8) (reg initState .r9) = some errCode) :
    let allowedRegions := [(rspOf initState, retAddrSize)]
    let confinedState := { initState with dmem := restrictMemory initState.dmem allowedRegions }
    (∀ addr, ¬ InRegions allowedRegions addr → confinedState.dmem.get? addr = none) ∧
    Eventually (step1 Host.exe)
      (fun finalState ↦
        finalState.pc = retAddr ∧
        rspOf finalState.data = rspOf confinedState + 8#64 ∧
        reg finalState.data .rax = BitVec.ofNat 64 errCode ∧
        finalState.data.dmem = confinedState.dmem ∧
        CalleeSavedAndMemKept confinedState finalState.data ∧
        finalState.data.zmms = confinedState.zmms ∧
        finalState.data.df = confinedState.df)
      ⟨confinedState, Labels.label XmssChecked.entryLabel⟩ := by
  dsimp only
  refine ⟨fun addr hOut => restrictMemory_outside initState.dmem hOut, ?_⟩
  have hnoChk : XmssChecked.code.all noZmmsDf = true := by decide +kernel
  have hL : @instLabelsOfHost (stripZmmsDfHost h) = @instLabelsOfHost h := stripZmmsDfHost_labels h
  have hstrip := @verify_checked_invalid_raw (stripZmmsDfHost h) _ (hChk.toStripZmmsDf hnoChk)
    initState retAddr errCode hsp8 hRetAddr hErr
  have hlifted := Eventually.lift_stripZmmsDf hstrip
  rw [hL] at hlifted
  exact Eventually.mono hlifted fun st ⟨⟨h1, h2, h3, h4, h5⟩, hz, hd⟩ => ⟨h1, h2, h3, h4, h5, hz, hd⟩

private theorem verify_checked_valid_confined_raw [Host]
    {kChk kVerify kMemcpy kMemset kKeccakF kUpdate kFinalize kHash : Nat}
    (hChk : Placed XmssChecked.code kChk)
    (hVerify : Placed NativeRustcX64.Xmss.XmssVerify.code kVerify)
    (hMemcpy : Placed Common.Memcpy.code kMemcpy)
    (hMemset : Placed Common.Memset.code kMemset)
    (hKeccakF : Placed Common.KeccakF.code kKeccakF)
    (hUpdate : Placed Common.Update.code kUpdate)
    (hFinalize : Placed Common.Finalize.code kFinalize)
    (hHash : Placed Common.Hash.code kHash)
    (pkBytes : Vector UInt8 pkSize) (msgBytes : Vector UInt8 msgSize) (sigBytes : Vector UInt8 sigSize)
    (initState : MachineData) (retAddr : Int64) (leafWord : UInt64)
    (hValid : XmssAsm.Statement.checkedErrorCode (reg initState .rdi) (reg initState .rsi)
      (reg initState .rdx) (reg initState .rcx) (reg initState .r8) (reg initState .r9) = none)
    (hStackOk : StackOk initState wrapperStackSize)
    (hRetAddr : BytesAt initState.dmem (rspOf initState) (wordBytes (UInt64.ofBitVec retAddr.toBitVec)))
    (hLeafArg : BytesAt initState.dmem (rspOf initState + 8#64) (wordBytes leafWord))
    (hLeafNoWrap : NoWrap (rspOf initState + 8#64) 8)
    (hRoundConsts : WrapperReadOnlyBuf initState.dmem roundConstsAddr roundConstsBytes initState)
    (hPkBuf : WrapperReadOnlyBuf initState.dmem (reg initState .rdi) pkBytes.toList initState)
    (hMsgBuf : WrapperReadOnlyBuf initState.dmem (reg initState .rdx) msgBytes.toList initState)
    (hSigBuf : WrapperReadOnlyBuf initState.dmem (reg initState .r8) sigBytes.toList initState)
    (hGotSlots : GotSlotsOk initState wrapperStackSize ["xmss_verify", "memcpy", "memset"]) :
    let allowedRegions := [
      (stackBottomAddr initState wrapperStackSize, wrapperStackSize + retAddrSize),
      (reg initState .rdi, pkSize), (reg initState .rdx, msgSize), (reg initState .r8, sigSize),
      (rspOf initState + 8#64, leafArgSize),
      (roundConstsAddr, roundConstsSize),
      (gotAddr "xmss_verify", gotSlotSize), (gotAddr "memcpy", gotSlotSize), (gotAddr "memset", gotSlotSize)]
    let confinedState := { initState with dmem := restrictMemory initState.dmem allowedRegions }
    Eventually (step1 Host.exe)
      (fun finalState ↦
        finalState.pc = retAddr ∧
        rspOf finalState.data = rspOf confinedState + 8#64 ∧
        reg finalState.data .rax = (if LeanXmss.verifyWithKeccak ⟨pkBytes⟩ (leafIndexOf leafWord.toBitVec) ⟨msgBytes⟩ ⟨sigBytes⟩
          then 0 else 1) ∧
        SameOutside confinedState.dmem finalState.data.dmem
          (InRange (stackBottomAddr confinedState wrapperStackSize) wrapperStackSize) ∧
        CalleeSavedAndMemKept confinedState finalState.data)
      ⟨confinedState, Labels.label XmssChecked.entryLabel⟩ := by
  dsimp only
  let allowedRegions := [
    (stackBottomAddr initState wrapperStackSize, wrapperStackSize + retAddrSize),
    (reg initState .rdi, pkSize), (reg initState .rdx, msgSize), (reg initState .r8, sigSize),
    (rspOf initState + 8#64, leafArgSize),
    (roundConstsAddr, roundConstsSize),
    (gotAddr "xmss_verify", gotSlotSize), (gotAddr "memcpy", gotSlotSize), (gotAddr "memset", gotSlotSize)]
  let m0 : MachineData := { initState with dmem := restrictMemory initState.dmem allowedRegions }
  have hStack0 : StackOk m0 wrapperStackSize :=
    ⟨hStackOk.1, hStackOk.2.1, hStackOk.2.2.restrict List.mem_cons_self⟩
  have hRet0 : BytesAt m0.dmem (rspOf m0) (wordBytes (UInt64.ofBitVec retAddr.toBitVec)) := by
    intro i hi
    have hi8 : i < 8 := by simpa [wordBytes] using hi
    have haddr : rspOf initState + BitVec.ofNat 64 i =
        stackBottomAddr initState wrapperStackSize + BitVec.ofNat 64 (wrapperStackSize + i) := by
      simp only [stackBottomAddr, stackBelow, wrapperStackSize, xmssStackSize_eq]
      bv_omega
    show (restrictMemory initState.dmem allowedRegions).get? (rspOf initState + BitVec.ofNat 64 i) = _
    rw [haddr, restrictMemory_inside initState.dmem (n := wrapperStackSize + retAddrSize)
      List.mem_cons_self (by unfold retAddrSize; omega), ← haddr]
    exact hRetAddr i hi
  have hRC0 := hRoundConsts.restrict (areas := allowedRegions) (by change (roundConstsAddr, roundConstsSize) ∈ allowedRegions; simp [allowedRegions])
  have hPk0 := hPkBuf.restrict (areas := allowedRegions) (by simp [allowedRegions, pkBytes.length_toList])
  have hMsg0 := hMsgBuf.restrict (areas := allowedRegions) (by simp [allowedRegions, msgBytes.length_toList])
  have hSig0 := hSigBuf.restrict (areas := allowedRegions) (by simp [allowedRegions, sigBytes.length_toList])
  have hLeaf0 : BytesAt m0.dmem (rspOf m0 + 8#64) (wordBytes leafWord) :=
    hLeafArg.restrict (by simp [allowedRegions, wordBytes, leafArgSize])
  have hGot0 : GotSlotsOk m0 wrapperStackSize ["xmss_verify", "memcpy", "memset"] := by
    refine ⟨?_, hGotSlots.2⟩
    intro l hl
    obtain ⟨hb, hn, hs, ha⟩ := hGotSlots.1 l hl
    refine ⟨hb.restrict ?_, hn, hs, ha⟩
    simp only [Int.toBytes_length]; simp at hl
    rcases hl with rfl | rfl | rfl <;> simp [allowedRegions]
  unfold XmssAsm.Statement.checkedErrorCode at hValid
  split_ifs at hValid with h1 h2 h3 h4 h5 h6 h7 h8 h9
  have hpkLen : reg initState .rsi = 40#64 := Classical.not_not.mp h3
  have hmsgLen : reg initState .rcx = 40#64 := Classical.not_not.mp h6
  have hsigLen : reg initState .r9 = 2260#64 := Classical.not_not.mp h9
  have hEntry : Labels.label XmssChecked.entryLabel = Host.addrOf (kChk + XmssChecked.b0Offset) := by
    simpa [XmssChecked.entryOffset, XmssChecked.b0Offset] using hChk.label XmssChecked.entry_at
  have hs0 : CalleeSavedAndMemKept m0 m0 := ⟨fun _ _ => rfl, fun _ h => h⟩
  have ha0 : ArgsKept m0 m0 := ArgsKept.refl m0
  refine stepRegBlock hChk XmssChecked.b0_in_code (by simp [XmssChecked.b0]) chk_b0 (by decide +kernel) (by decide +kernel) (by decide +kernel) hEntry rfl hs0 ha0 fun s1 hd1 hs1 ha1 _ hp1 => ?_
  simp only [PcOk, SBool.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64, Sym.eval, Env.ofMachine, show (initState.regs.get64 .rsi &&& initState.regs.get64 .rsi == 0#64) = false by rw [BitVec.and_self]; exact beq_false_of_ne h1, Bool.false_eq_true, ↓reduceIte] at hp1
  refine stepRegBlock hChk XmssChecked.b1_in_code (by simp [XmssChecked.b1]) chk_b1 (by decide +kernel) (by decide +kernel) (by decide +kernel) hp1 hd1 hs1 ha1 fun s2 hd2 hs2 ha2 _ hp2 => ?_
  simp only [PcOk, SBool.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64, Sym.eval, Env.ofMachine, show (s1.data.regs.get64 .rdi &&& s1.data.regs.get64 .rdi == 0#64) = false by rw [BitVec.and_self, ha1.rdi]; exact beq_false_of_ne h2, Bool.false_eq_true, ↓reduceIte] at hp2
  refine stepRegBlock hChk XmssChecked.b2_in_code (by simp [XmssChecked.b2]) chk_b2 (by decide +kernel) (by decide +kernel) (by decide +kernel) hp2 hd2 hs2 ha2 fun s3 hd3 hs3 ha3 _ hp3 => ?_
  simp only [PcOk, SBool.eval, CmpOp.apply, low_W64, Sym.eval, Env.ofMachine, show s2.data.regs.get64 .rsi = 40#64 from ha2.rsi.trans hpkLen, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hp3
  refine stepRegBlock hChk XmssChecked.b3_in_code (by simp [XmssChecked.b3]) chk_b3 (by decide +kernel) (by decide +kernel) (by decide +kernel) hp3 hd3 hs3 ha3 fun s4 hd4 hs4 ha4 _ hp4 => ?_
  simp only [PcOk, SBool.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64, Sym.eval, Env.ofMachine, show (s3.data.regs.get64 .rcx &&& s3.data.regs.get64 .rcx == 0#64) = false by rw [BitVec.and_self, ha3.rcx]; exact beq_false_of_ne h4, Bool.false_eq_true, ↓reduceIte] at hp4
  refine stepRegBlock hChk XmssChecked.b4_in_code (by simp [XmssChecked.b4]) chk_b4 (by decide +kernel) (by decide +kernel) (by decide +kernel) hp4 hd4 hs4 ha4 fun s5 hd5 hs5 ha5 _ hp5 => ?_
  simp only [PcOk, SBool.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64, Sym.eval, Env.ofMachine, show (s4.data.regs.get64 .rdx &&& s4.data.regs.get64 .rdx == 0#64) = false by rw [BitVec.and_self, ha4.rdx]; exact beq_false_of_ne h5, Bool.false_eq_true, ↓reduceIte] at hp5
  refine stepRegBlock hChk XmssChecked.b5_in_code (by simp [XmssChecked.b5]) chk_b5 (by decide +kernel) (by decide +kernel) (by decide +kernel) hp5 hd5 hs5 ha5 fun s6 hd6 hs6 ha6 _ hp6 => ?_
  simp only [PcOk, SBool.eval, CmpOp.apply, low_W64, Sym.eval, Env.ofMachine, show s5.data.regs.get64 .rcx = 40#64 from ha5.rcx.trans hmsgLen, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hp6
  refine stepRegBlock hChk XmssChecked.b6_in_code (by simp [XmssChecked.b6]) chk_b6 (by decide +kernel) (by decide +kernel) (by decide +kernel) hp6 hd6 hs6 ha6 fun s7 hd7 hs7 ha7 _ hp7 => ?_
  simp only [PcOk, SBool.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64, Sym.eval, Env.ofMachine, show (s6.data.regs.get64 .r9 &&& s6.data.regs.get64 .r9 == 0#64) = false by rw [BitVec.and_self, ha6.r9]; exact beq_false_of_ne h7, Bool.false_eq_true, ↓reduceIte] at hp7
  refine stepRegBlock hChk XmssChecked.b7_in_code (by simp [XmssChecked.b7]) chk_b7 (by decide +kernel) (by decide +kernel) (by decide +kernel) hp7 hd7 hs7 ha7 fun s8 hd8 hs8 ha8 _ hp8 => ?_
  simp only [PcOk, SBool.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64, Sym.eval, Env.ofMachine, show (s7.data.regs.get64 .r8 &&& s7.data.regs.get64 .r8 == 0#64) = false by rw [BitVec.and_self, ha7.r8]; exact beq_false_of_ne h8, Bool.false_eq_true, ↓reduceIte] at hp8
  refine stepRegBlock hChk XmssChecked.b8_in_code (by simp [XmssChecked.b8]) chk_b8 (by decide +kernel) (by decide +kernel) (by decide +kernel) hp8 hd8 hs8 ha8 fun s9 hd9 hs9 ha9 _ hp9 => ?_
  simp only [PcOk, SBool.eval, CmpOp.apply, low_W64, Sym.eval, Env.ofMachine, show s8.data.regs.get64 .r9 = 2260#64 from ha8.r9.trans hsigLen, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hp9
  -- Now at b9: pushq %rax; movl 16(%rsp), %ecx; movq %rdx, %rsi; movq %r8, %rdx; callq *xmss_verify@GOTPCREL(%rip)
  have hsp0 := hStack0.1
  have hsp08 := hStack0.2.1
  have h16 : (rspOf m0 - 16#64).toNat = (rspOf m0).toNat - 16 := toNat_sub_small (by
    simp only [wrapperStackSize, xmssStackSize_eq] at hsp0; omega)
  have hnw24 : NoWrap (rspOf m0 - 16#64) 24 := by show (rspOf m0 - 16#64).toNat + 24 ≤ 2 ^ 64; rw [h16]; omega
  have hnw16 : NoWrap (rspOf m0 - 16#64) 16 := by show (rspOf m0 - 16#64).toNat + 16 ≤ 2 ^ 64; rw [h16]; omega
  have hMap24_0 : Mapped m0.dmem (rspOf m0 - 16#64) 24 := fun i hi => by
    have h := hStack0.2.2 (xmssStackSize + i) (by unfold wrapperStackSize; omega)
    rwa [frame_addr_add] at h
  obtain ⟨hGotSV_bytes, hGotSV_nw, hGotSV_ap, _⟩ := hGot0.1 "xmss_verify" (by simp)
  have ⟨hGotSV_ap24, _⟩ := apart_sub_16 (a := gotAddr "xmss_verify") (n := 8) hsp0 hsp08
    (by simpa [stackBottomAddr, stackBelow, retAddrSize] using hGotSV_ap)
  have hLeafAp24 : Apart (rspOf m0 + 8#64) 8 (rspOf m0 - 16#64) 24 := by
    have hadd : (rspOf m0 + 8#64).toNat = ((rspOf m0).toNat + 8) % 2 ^ 64 := by simp [BitVec.toNat_add]
    simp only [wrapperStackSize, xmssStackSize_eq] at hsp0
    unfold Apart; rw [h16, hadd]; omega
  let retAddr1 : Int64 := Host.addrOf (kChk + XmssChecked.b9Offset + XmssChecked.b9.length)
  let env9 : Env := { Env.ofMachine s9.data [(rspOf m0 - 16#64, 24), (gotAddr "xmss_verify", 8), (rspOf m0 + 8#64, 8)]
    (ret := retAddr1.toBitVec) with roRegions := [1, 2] }
  have hwf9 : env9.WFRo := Env.wf_of_ro
    ⟨⟨by change Mapped s9.data.dmem _ _; rwa [hd9], hnw24⟩,
     ⟨fun i hi => by
        show (s9.data.dmem.get? (gotAddr "xmss_verify" + BitVec.ofNat 64 i)).isSome = true
        rw [hd9, hGotSV_bytes i (by simp [Int.toBytes_length, hi])]; rfl, hGotSV_nw⟩,
     ⟨fun i hi => by
        show (s9.data.dmem.get? (rspOf m0 + 8#64 + BitVec.ofNat 64 i)).isSome = true
        rw [hd9, hLeaf0 i (by simp [wordBytes, hi])]; rfl, hLeafNoWrap⟩,
     trivial⟩
    (fun r r' b b' n n' hro hne hr hr' => by
      have hr0 : r = 0 := by
        have hlt := (List.getElem?_eq_some_iff.mp hr).1
        simp only [env9, Env.ofMachine, List.length_cons, List.length_nil] at hlt
        simp only [env9, List.mem_cons, List.not_mem_nil, or_false, not_or] at hro
        omega
      subst hr0
      have h0 : b = rspOf m0 - 16#64 ∧ n = 24 := by simpa [env9, Env.ofMachine] using hr.symm
      obtain ⟨rfl, rfl⟩ := h0
      have hlt := (List.getElem?_eq_some_iff.mp hr').1
      simp only [env9, Env.ofMachine, List.length_cons, List.length_nil] at hlt
      have : r' = 1 ∨ r' = 2 := by omega
      rcases this with rfl | rfl
      · have h1 : b' = gotAddr "xmss_verify" ∧ n' = 8 := by simpa [env9, Env.ofMachine] using hr'.symm
        obtain ⟨rfl, rfl⟩ := h1; exact hGotSV_ap24.symm
      · have h1 : b' = rspOf m0 + 8#64 ∧ n' = 8 := by simpa [env9, Env.ofMachine] using hr'.symm
        obtain ⟨rfl, rfl⟩ := h1; exact hLeafAp24.symm)
  have hb9_0 : env9.base 0 = rspOf m0 - 16#64 := rfl
  have hb9_1 : env9.base 1 = gotAddr "xmss_verify" := rfl
  have hb9_2 : env9.base 2 = rspOf m0 + 8#64 := rfl
  have hm9_base : Match env9 (initRo [1, 2] [24, 8, 8] [(.rsp, .ptr 0 16)] [] []
      [(.gotSlot "xmss_verify", 1, 0), (.ptr 0 24, 2, 0)]) s9.data :=
    match_ofMachine_ro ⟨rfl, rfl, rfl, trivial⟩
      ⟨by simp only [Sym.eval]; show rspOf s9.data = _; rw [ha9.rsp]; exact (BitVec.sub_add_cancel _ _).symm, trivial⟩
      trivial trivial
      ⟨by simp only [Sym.eval]; rw [hb9_1]; simp [gotAddr],
       by simp only [Sym.eval]; rw [hb9_0, hb9_2]; simp; bv_omega, trivial⟩
  have hm9s : Match env9 sCallLeaf s9.data := hm9_base.withKnownBytes fun i hi => by
    have hb := hGotSV_bytes i (by simp [Int.toBytes_length, hi])
    rw [intToBytes_getElem_eq_byteOf _ hi] at hb
    rw [hb9_1, Nat.zero_add]
    simpa [env9, Env.ofMachine, hd9, Sym.eval, Std.ExtHashMap.get?_eq_getElem?] using hb
  refine exec_at_ro (infix_of XmssChecked.b9_in_code (by simp [XmssChecked.b9]) hChk) chk_b9 hwf9
    (fun _ _ => by simp [env9, Env.ofMachine, retAddr1, Nat.add_assoc])
    hp9 hm9s
    fun st1 hm10 hpc10 => ?_
  obtain ⟨m1, pc1⟩ := st1
  obtain ⟨hpc1_call, _⟩ := hpc10
  have h01same : SameOutside m0.dmem m1.dmem (InRange (rspOf m0 - 16#64) 16) := by
    intro p hp; rw [← hd9]
    refine hm10.get?_mem0_ro hwf9 fun hw => hp ?_
    rw [inRange_iff hnw16]
    have hmem : ∀ w ∈ (match exec XmssChecked.b9 sCallLeaf with | some (S', _) => S'.mem | none => []),
        w.r = 0 ∧ w.off + w.n ≤ 16 := by decide +kernel
    rw [chk_b9] at hmem
    obtain ⟨w, hwm, b, sz, hreg, hle1, hlt2⟩ := hw
    obtain ⟨hr0, hle⟩ := hmem w hwm; rw [hr0] at hreg
    simp [env9, Env.ofMachine] at hreg; obtain ⟨rfl, rfl⟩ := hreg; omega
  have h01kept : Kept m0.dmem m1.dmem := fun p hp =>
    hm10.kept_ro hwf9 p (by change (s9.data.dmem.get? p).isSome = true; rwa [hd9])
  have hm1rsp : rspOf m1 = rspOf m0 - 16#64 := by
    have h := hm10.regs .rsp _ rfl; simp only [Sym.eval, hb9_0] at h
    show m1.regs.get64 .rsp = rspOf m0 - 16#64; rw [h]; bv_omega
  have hm1rdi : reg m1 .rdi = reg m0 .rdi := by
    have h := hm10.regs .rdi _ rfl; simp only [Sym.eval, env9, Env.ofMachine] at h; exact h.trans ha9.rdi
  have hm1rsi : reg m1 .rsi = reg m0 .rdx := by
    have h := hm10.regs .rsi _ rfl; simp only [Sym.eval, env9, Env.ofMachine] at h; exact h.trans ha9.rdx
  have hm1rdx : reg m1 .rdx = reg m0 .r8 := by
    have h := hm10.regs .rdx _ rfl; simp only [Sym.eval, env9, Env.ofMachine] at h; exact h.trans ha9.r8
  have hm1rcx : leafIndexOf (reg m1 .rcx) = leafIndexOf leafWord.toBitVec := by
    have h := hm10.regs .rcx _ rfl
    simp only [Sym.eval] at h
    show leafIndexOf (m1.regs.get64 .rcx) = _
    rw [h]
    exact leafIndexOf_load (env := env9) hb9_2 fun i hi => by
      have := hLeaf0 i (by simp [wordBytes, hi])
      rw [wordBytes_getElem_eq_byteOf leafWord.toBitVec hi] at this
      simpa [env9, Env.ofMachine, hd9, Std.ExtHashMap.get?_eq_getElem?] using this
  have hm1regs : ∀ r, calleeSaved r = true → m1.regs.get64 r = m0.regs.get64 r := by
    intro r hr
    have hall : ∀ r ∈ calleeSavedList,
        (match exec XmssChecked.b9 sCallLeaf with | some (S', _) => S'.reg r | none => none) = some (.reg r) := by
      decide +kernel
    rw [chk_b9] at hall
    have h := hm10.regs r _ (hall r (mem_calleeSavedList hr))
    simp only [Sym.eval, env9, Env.ofMachine] at h
    exact h.trans (hs9.1 r hr)
  have hRet1 : BytesAt m1.dmem (rspOf m1) (wordBytes (UInt64.ofBitVec retAddr1.toBitVec)) := by
    have hbw := hm10.bytesAt_write (r := 0) (o := 0) (n := 8) (b := rspOf m0 - 16#64) (sz := 24)
      (v := .retAddr) rfl (by omega) (by decide +kernel)
    intro i hi
    have hi8 : i < 8 := by simpa [wordBytes] using hi
    have hg := hbw i (by simp [hi8])
    rw [BitVec.add_zero, ← hm1rsp] at hg
    rw [wordBytes_getElem_eq_byteOf retAddr1.toBitVec hi8]
    simpa [Sym.eval, env9, Env.ofMachine] using hg
  have hStack1 : StackOk m1 xmssStackSize := by
    refine ⟨?_, ?_, ?_⟩
    · rw [hm1rsp, h16]
      simp only [wrapperStackSize, xmssStackSize_eq] at hsp0 ⊢; omega
    · rw [hm1rsp, h16]; omega
    · intro i hi
      rw [hm1rsp, sub_sub_16]
      exact h01kept _ (hStack0.2.2 i (by unfold wrapperStackSize; omega))
  have mkRO : ∀ {a bs}, WrapperReadOnlyBuf m0.dmem a bs m0 →
      ReadOnlyBuf m1.dmem a bs m1 (xmssStackSize + retAddrSize) := fun {a bs} hro => by
    have ⟨hap24, hapC⟩ := apart_sub_16 hsp0 hsp08 hro.2.2
    have hap16 : Apart a bs.length (rspOf m0 - 16#64) 16 := by unfold Apart at hap24 ⊢; omega
    refine ⟨bytesAt_of_sameOutside hro.1 hro.2.1 hnw16 hap16 h01same, hro.2.1, ?_⟩
    simpa [stackBottomAddr, stackBelow, hm1rsp] using hapC
  have hGot1 : GotSlotsOk m1 xmssStackSize ["memcpy", "memset"] := by
    have hsub := hGot0.symbols (symbols' := ["memcpy", "memset"]) (by decide)
    refine hsub.transport ?_ ?_ (fun _ _ _ ha => by cases ha)
    · intro l hl i hi
      obtain ⟨_, hnwG, hapG, _⟩ := hsub.1 l hl
      have ⟨hap24, _⟩ := apart_sub_16 (a := gotAddr l) (n := 8) hsp0 hsp08 (by simpa [stackBottomAddr, stackBelow, retAddrSize] using hapG)
      refine h01same _ fun hr => ?_
      rw [inRange_iff hnw16] at hr; unfold NoWrap at hnwG
      have hadd : (gotAddr l + BitVec.ofNat 64 i).toNat = (gotAddr l).toNat + i := toNat_add_small (by omega)
      rw [hadd] at hr; unfold Apart at hap24; omega
    · intro l hl
      obtain ⟨_, _, hapG, _⟩ := hsub.1 l hl
      have ⟨_, hapC⟩ := apart_sub_16 (a := gotAddr l) (n := 8) hsp0 hsp08 (by simpa [stackBottomAddr, stackBelow, retAddrSize] using hapG)
      simpa [hm1rsp, retAddrSize] using hapC
  have hCall := verify_confined_framed hVerify hMemcpy hMemset hKeccakF hUpdate hFinalize hHash
    pkBytes msgBytes sigBytes m1 retAddr1 hStack1 hRet1 (mkRO hRC0)
    (by rw [hm1rdi]; exact mkRO hPk0) (by rw [hm1rsi]; exact mkRO hMsg0) (by rw [hm1rdx]; exact mkRO hSig0) hGot1
  have hpc1_eq : pc1 = Labels.label NativeRustcX64.Xmss.XmssVerify.entryLabel := hpc1_call
  rw [← hpc1_eq] at hCall
  refine Eventually.bind hCall fun st2 ⟨hpc2, hrsp2, hrax2, h12same, ⟨h12regs, h12kept⟩⟩ => ?_
  have hpc2' : st2.pc = Host.addrOf (kChk + XmssChecked.b10Offset) := by
    rw [hpc2]; rfl
  have h12same' : SameOutside m1.dmem st2.data.dmem
      (InRange (rspOf m0 - 16#64 - BitVec.ofNat 64 xmssStackSize) xmssStackSize) := by
    simpa [stackBottomAddr, stackBelow, hm1rsp] using h12same
  have h02same : SameOutside m0.dmem st2.data.dmem
      (InRange (stackBottomAddr m0 wrapperStackSize) wrapperStackSize) := by
    intro p hp; have ⟨hp16, hpC⟩ := inRange_split hsp0 hp
    exact (h12same' p hpC).trans (h01same p hp16)
  have h02kept : Kept m0.dmem st2.data.dmem := fun p hp => h12kept p (h01kept p hp)
  have hRet2 : BytesAt st2.data.dmem (rspOf m0) (wordBytes (UInt64.ofBitVec retAddr.toBitVec)) := by
    intro i hi
    have hi8 : i < 8 := by simpa [wordBytes] using hi
    have hnwW : NoWrap (stackBottomAddr m0 wrapperStackSize) wrapperStackSize := by
      show (rspOf m0 - BitVec.ofNat 64 wrapperStackSize).toNat + wrapperStackSize ≤ 2 ^ 64
      rw [toNat_sub_small hsp0]; have := (rspOf m0).isLt; omega
    rw [h02same _ fun hr => by
      rw [inRange_iff hnwW] at hr
      rw [show (stackBottomAddr m0 wrapperStackSize).toNat = (rspOf m0).toNat - wrapperStackSize from toNat_sub_small hsp0] at hr
      have hadd : (rspOf m0 + BitVec.ofNat 64 i).toNat = (rspOf m0).toNat + i := toNat_add_small (by omega)
      rw [hadd] at hr; omega]
    exact hRet0 i hi
  have hMap24_2 : Mapped st2.data.dmem (rspOf m0 - 16#64) 24 := fun i hi =>
    h12kept _ (h01kept _ (hMap24_0 i hi))
  have hm2rsp : rspOf st2.data = rspOf m0 - 8#64 := by rw [hrsp2, hm1rsp]; bv_omega
  have hm2regs : ∀ r, calleeSaved r = true → st2.data.regs.get64 r = m0.regs.get64 r :=
    fun r hr => (h12regs r hr).trans (hm1regs r hr)
  refine x64_wrapper_epilogue (infix_of XmssChecked.b10_in_code (by simp [XmssChecked.b10]) hChk) chk_b10
    (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) hsp0 hsp08 hMap24_2 hRet2
    hm2rsp hpc2' hm2regs h02same h02kept ?_
  intro env hregs
  simp only [Sym.eval, SBool.eval, CmpOp.apply, low_W64, hregs]
  have hrax_val : st2.data.regs.get64 .rax = (if LeanXmss.verifyWithKeccak ⟨pkBytes⟩ (leafIndexOf leafWord.toBitVec) ⟨msgBytes⟩ ⟨sigBytes⟩ then 1 else 0) := by
    rw [hm1rcx] at hrax2; exact hrax2
  rw [hrax_val]
  cases LeanXmss.verifyWithKeccak ⟨pkBytes⟩ (leafIndexOf leafWord.toBitVec) ⟨msgBytes⟩ ⟨sigBytes⟩ <;> decide +kernel

/-- **x86-64 `xmss_verify_checked` on valid pointer/length inputs is correct, read/write confined,
and preserves `zmms` and `df`**. Returns `0` iff `LeanXmss.verifyWithKeccak` accepts else `1`. -/
theorem verify_checked_valid_confined [h : Host]
    {kChk kVerify kMemcpy kMemset kKeccakF kUpdate kFinalize kHash : Nat}
    (hChk : Placed XmssChecked.code kChk)
    (hVerify : Placed NativeRustcX64.Xmss.XmssVerify.code kVerify)
    (hMemcpy : Placed Common.Memcpy.code kMemcpy)
    (hMemset : Placed Common.Memset.code kMemset)
    (hKeccakF : Placed Common.KeccakF.code kKeccakF)
    (hUpdate : Placed Common.Update.code kUpdate)
    (hFinalize : Placed Common.Finalize.code kFinalize)
    (hHash : Placed Common.Hash.code kHash)
    (pkBytes : Vector UInt8 pkSize) (msgBytes : Vector UInt8 msgSize) (sigBytes : Vector UInt8 sigSize)
    (initState : MachineData) (retAddr : Int64) (leafWord : UInt64)
    (hValid : XmssAsm.Statement.checkedErrorCode (reg initState .rdi) (reg initState .rsi)
      (reg initState .rdx) (reg initState .rcx) (reg initState .r8) (reg initState .r9) = none)
    (hStackOk : StackOk initState wrapperStackSize)
    (hRetAddr : BytesAt initState.dmem (rspOf initState) (wordBytes (UInt64.ofBitVec retAddr.toBitVec)))
    (hLeafArg : BytesAt initState.dmem (rspOf initState + 8#64) (wordBytes leafWord))
    (hLeafNoWrap : NoWrap (rspOf initState + 8#64) 8)
    (hRoundConsts : WrapperReadOnlyBuf initState.dmem roundConstsAddr roundConstsBytes initState)
    (hPkBuf : WrapperReadOnlyBuf initState.dmem (reg initState .rdi) pkBytes.toList initState)
    (hMsgBuf : WrapperReadOnlyBuf initState.dmem (reg initState .rdx) msgBytes.toList initState)
    (hSigBuf : WrapperReadOnlyBuf initState.dmem (reg initState .r8) sigBytes.toList initState)
    (hGotSlots : GotSlotsOk initState wrapperStackSize ["xmss_verify", "memcpy", "memset"]) :
    let allowedRegions := [
      (stackBottomAddr initState wrapperStackSize, wrapperStackSize + retAddrSize),
      (reg initState .rdi, pkSize), (reg initState .rdx, msgSize), (reg initState .r8, sigSize),
      (rspOf initState + 8#64, leafArgSize),
      (roundConstsAddr, roundConstsSize),
      (gotAddr "xmss_verify", gotSlotSize), (gotAddr "memcpy", gotSlotSize), (gotAddr "memset", gotSlotSize)]
    let confinedState := { initState with dmem := restrictMemory initState.dmem allowedRegions }
    (∀ addr, ¬ InRegions allowedRegions addr → confinedState.dmem.get? addr = none) ∧
    Eventually (step1 Host.exe)
      (fun finalState ↦
        finalState.pc = retAddr ∧
        rspOf finalState.data = rspOf confinedState + 8#64 ∧
        reg finalState.data .rax = (if LeanXmss.verifyWithKeccak ⟨pkBytes⟩ (leafIndexOf leafWord.toBitVec) ⟨msgBytes⟩ ⟨sigBytes⟩
          then 0 else 1) ∧
        SameOutside confinedState.dmem finalState.data.dmem
          (InRange (stackBottomAddr confinedState wrapperStackSize) wrapperStackSize) ∧
        CalleeSavedAndMemKept confinedState finalState.data ∧
        finalState.data.zmms = confinedState.zmms ∧
        finalState.data.df = confinedState.df)
      ⟨confinedState, Labels.label XmssChecked.entryLabel⟩ := by
  dsimp only
  refine ⟨fun addr hOut => restrictMemory_outside initState.dmem hOut, ?_⟩
  have hnoChk : XmssChecked.code.all noZmmsDf = true := by decide +kernel
  have hnoVerify : NativeRustcX64.Xmss.XmssVerify.code.all noZmmsDf = true := by decide +kernel
  have hnoMemcpy : Common.Memcpy.code.all noZmmsDf = true := Common.Memcpy.code_noZmmsDf
  have hnoMemset : Common.Memset.code.all noZmmsDf = true := Common.Memset.code_noZmmsDf
  have hnoKeccakF : Common.KeccakF.code.all noZmmsDf = true := Common.KeccakF.code_noZmmsDf
  have hnoUpdate : Common.Update.code.all noZmmsDf = true := Common.Update.code_noZmmsDf
  have hnoFinalize : Common.Finalize.code.all noZmmsDf = true := Common.Finalize.code_noZmmsDf
  have hnoHash : Common.Hash.code.all noZmmsDf = true := Common.Hash.code_noZmmsDf
  have hL : @instLabelsOfHost (stripZmmsDfHost h) = @instLabelsOfHost h := stripZmmsDfHost_labels h
  have hstrip := @verify_checked_valid_confined_raw (stripZmmsDfHost h)
    _ _ _ _ _ _ _ _
    (hChk.toStripZmmsDf hnoChk) (hVerify.toStripZmmsDf hnoVerify)
    (hMemcpy.toStripZmmsDf hnoMemcpy) (hMemset.toStripZmmsDf hnoMemset)
    (hKeccakF.toStripZmmsDf hnoKeccakF) (hUpdate.toStripZmmsDf hnoUpdate)
    (hFinalize.toStripZmmsDf hnoFinalize) (hHash.toStripZmmsDf hnoHash)
    pkBytes msgBytes sigBytes initState retAddr leafWord hValid hStackOk hRetAddr hLeafArg hLeafNoWrap
    (hL.symm ▸ hRoundConsts) hPkBuf hMsgBuf hSigBuf
    (hL.symm ▸ hGotSlots)
  have hlifted := Eventually.lift_stripZmmsDf hstrip
  rw [hL] at hlifted
  exact Eventually.mono hlifted fun st ⟨⟨h1, h2, h3, h4, h5⟩, hz, hd⟩ => ⟨h1, h2, h3, h4, h5, hz, hd⟩

end

end NativeRustcX64.Wrapper.Xmss
