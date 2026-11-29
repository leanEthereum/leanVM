module

public import X86.Pilot.Permute
public import X86.Pilot.Memcpy
public import X86.Sym.ByteChain
public import X86.Code.F.Finalize
public meta import X86.Code.F.Finalize
public meta import X86.Sym

/-!
# Pilot: `keccak256::Hasher::finalize`, the padding byte at a symbolic offset

`finalize(&self)` (`crates/keccak256/src/lib.rs`): the state copied, the buffered `n < 136` bytes copied into a zeroed
block by `memcpy`, the padding bytes `0x01` at `n` and `0x80` at 135 XORed in (`final_block`), the block's lanes XORed
into the state, `keccak_f`, the digest the first four lanes (`absorb`, `digest_of`). `self` at RSI (the state at 0, the
buffer at 200, its length at 336), the digest at RDI.

The padding byte's address depends on `n`: the walk after `memcpy` runs once per `n`, all 136 decided together
(`p_ok`). Its lanes are byte assemblies (`chainS`); `eval_chainS` and `word_eq` compare them with the block's
little-endian lanes byte by byte.
-/

namespace X86.Pilot.Finalize

open X86.Sym X86.Model.Keccak X86.Code.F.Finalize
open X86.Pilot.KeccakF (rcL rcBytes rcBytes_length tbl lanesAt)

@[expose] public section

/-- `self` (region 0), the frame from the calls' return address up (region 1). -/
def SA : SState := init [344, 376] [(.rsi, .ptr 0 0), (.rsp, .ptr 1 368)]
/-- Back from `memcpy`, `n` bytes buffered: the frame (region 0). -/
def SB (n : Nat) : SState := init [376] [(.rsp, .ptr 0 8), (.r14, .lit n)]
/-- Back from `keccak_f`: the digest (region 0), the frame (region 1). -/
def SC : SState := init [32, 376] [(.rbx, .ptr 0 0), (.rsp, .ptr 1 8)]

sym_walk wA := run code jumps [] 0 SA
def wB (n : Nat) : Option (List Leaf) := run code jumps [] 34 (SB n)
sym_walk wC := run code jumps [] 46 SC

def kfL : Label := "_RNvCs2PBT4gprX9H_9keccak2568keccak_f"

/-- A lane of a `vxorps` of a value with itself. -/
def zS (v : VSym) (k : Nat) : Sym := .vlane (.un .low .W256 (.bin .xor .W128 v v)) k

theorem zS_eval [Labels] (E : Env) (v : VSym) (k : Nat) : (zS v k).eval E = 0 := by
  simp only [zS, Sym.eval, VSym.eval, VBin.apply, VUn.apply, BitVec.xor_self, vext, vlow]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.take]

def stV : VSym := .lanes4 (.load 0 0 8) (.load 0 8 8) (.load 0 16 8) (.load 0 24 8)

/-- Word `q` of the zeroed block. -/
def zeroS (q : Nat) : Sym := if q < 16 then zS stV (q % 4) else .lit 0

/-- Byte `i` of the block after the padding, `n` bytes buffered. -/
def byteS (n i : Nat) : Sym :=
  let b : Sym := .load 0 (8 + i) 1
  let b := if i = n then xorByteS b 1 else b
  if i = 135 then xorByteS b 18446744073709551488 else b

/-- Lane `j` of the block as the walk reads it: a byte assembly where the padding fell, else the word. -/
def laneS (n j : Nat) : Sym :=
  if j = n / 8 ∨ j = 16 then chainS ((List.range 8).map fun t => byteS n (8 * j + t)) else .load 0 (8 + 8 * j) 8

def kept4 : List Reg64 := [.rbp, .r12, .r13, .r15]

/-- Count `n`'s walk reaches `keccak_f` with the block XORed into the state. -/
def pOk (n : Nat) : Bool :=
  match wB n with
  | some [lf] => lf.stop == .call kfL 46 && lf.S.reg .rdi == some (.ptr 0 152) && lf.S.reg .rsp == some (.ptr 0 0) &&
      lf.S.reg .rbx == some (.reg .rbx) && lf.S.reg .r14 == some (.lit n) &&
      kept4.all (fun q => lf.S.reg q == some (.reg q)) &&
      (List.range 25).all (fun j => loadSym lf.S.mem 0 (152 + 8 * j) 8 ==
        if j < 17 then .bin .xor .W64 (.load 0 (152 + 8 * j) 8) (laneS n j) else .load 0 (152 + 8 * j) 8) &&
      loadSym lf.S.mem 0 352 8 == .load 0 352 8 && loadSym lf.S.mem 0 360 8 == .load 0 360 8 &&
      loadSym lf.S.mem 0 368 8 == .load 0 368 8 && writesWithin lf.S [(0, 0, 352)] && lf.S.regions == [376]
  | _ => false

theorem p_ok : ∀ n < 136, pOk n = true := by decide +kernel

theorem wA_ok : (wA.S1.reg .rdi == some (.ptr 1 8) && wA.S1.reg .rsi == some (.ptr 0 200) &&
    wA.S1.reg .rdx == some (.load 0 336 8) && wA.S1.reg .rsp == some (.ptr 1 0) &&
    wA.S1.reg .rbx == some (.reg .rdi) && wA.S1.reg .r14 == some (.load 0 336 8) &&
    kept4.all (fun q => wA.S1.reg q == some (.reg q)) &&
    (List.range 17).all (fun q => loadSym wA.S1.mem 1 (8 + 8 * q) 8 == zeroS q) &&
    (List.range 25).all (fun j => loadSym wA.S1.mem 1 (152 + 8 * j) 8 == .load 0 (8 * j) 8) &&
    loadSym wA.S1.mem 1 352 8 == .reg .rbx && loadSym wA.S1.mem 1 360 8 == .reg .r14 &&
    loadSym wA.S1.mem 1 368 8 == .load 1 368 8 && writesWithin wA.S1 [(1, 0, 368)] &&
    wA.S1.regions == [344, 376]) = true := by decide +kernel

theorem wC_ok : (wC.S0.reg .rsp == some (.ptr 1 376) && wC.S0.reg .rbx == some (.load 1 352 8) &&
    wC.S0.reg .r14 == some (.load 1 360 8) && kept4.all (fun q => wC.S0.reg q == some (.reg q)) &&
    (List.range 4).all (fun j => loadSym wC.S0.mem 0 (8 * j) 8 == .load 1 (152 + 8 * j) 8) &&
    writesWithin wC.S0 [(0, 0, 32)] && wC.S0.regions == [32, 376]) = true := by decide +kernel

theorem xb1 : ∀ x < 256, BitVec.ofNat 64 ((BitVec.ofNat 64 x).toNat % 256 ^^^ 1 % 256) = BitVec.ofNat 64 (x ^^^ 1) := by
  decide +kernel

theorem xb128 : ∀ x < 256, BitVec.ofNat 64 ((BitVec.ofNat 64 x).toNat % 256 ^^^ 18446744073709551488 % 256) =
    BitVec.ofNat 64 (x ^^^ 128) := by decide +kernel

/-- The first test of the length: never taken below 136. -/
theorem big_c : ∀ n < 136, (!(CmpOp.apply .ult .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 136)) &&
    !(CmpOp.apply .eq .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 136))) = false := by decide +kernel

theorem eq_c : ∀ n < 136, CmpOp.apply .eq .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 136) = false := by decide +kernel

def selfOf (m : MachineData) : BitVec 64 := m.regs.get64 .rsi
def outOf (m : MachineData) : BitVec 64 := m.regs.get64 .rdi
/-- The buffered length. -/
def nOf (m : MachineData) : Nat := (word m.dmem (selfOf m + BitVec.ofNat 64 336)).toNat
/-- Buffered byte `i`. -/
def msgOf (m : MachineData) (i : Nat) : UInt8 := (m.dmem.get? (selfOf m + BitVec.ofNat 64 (200 + i))).getD 0
/-- Byte `i` of `final_block` of the buffered bytes. -/
def padByte (m : MachineData) (i : Nat) : UInt8 :=
  (if i < nOf m then msgOf m i else 0) ^^^ (if i = nOf m then 1 else 0) ^^^ (if i = 135 then 128 else 0)
/-- Lane `j` of the final block, little-endian. -/
def blockLane (m : MachineData) (j : Nat) : BitVec 64 :=
  BitVec.ofNat 64 (Nat.ofBytes ((List.range 8).map fun t => padByte m (8 * j + t)))
/-- The state with the final block XORed in. -/
def absorbed (m : MachineData) : KeccakState := Vector.ofFn fun j => UInt64.ofBitVec
  (if j.val < 17 then word m.dmem (selfOf m + BitVec.ofNat 64 (8 * j.val)) ^^^ blockLane m j.val
    else word m.dmem (selfOf m + BitVec.ofNat 64 (8 * j.val)))

/-- The stack the function and its callees use: 656 bytes below the return address. -/
def F (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 656
/-- The frame from the calls' return address up. -/
def Fr (m : MachineData) : BitVec 64 := F m + BitVec.ofNat 64 288

section
variable [Host]

/-- The precondition: fewer than 136 bytes buffered; `self`, the digest and the stack data memory, apart, not
wrapping; the stack aligned and DF clear, as at a call; the round constants, apart from the stack. -/
structure Pre (m : MachineData) : Prop where
  n136 : nOf m < 136
  sMap : Mapped m.dmem (selfOf m) 344
  sNw : NoWrap (selfOf m) 344
  oMap : Mapped m.dmem (outOf m) 32
  oNw : NoWrap (outOf m) 32
  sp : 656 ≤ (rspOf m).toNat
  fMap : Mapped m.dmem (F m) 664
  fNw : NoWrap (F m) 664
  al : (rspOf m).toNat % 16 = 8
  df : m.df = false
  so : Apart (selfOf m) 344 (outOf m) 32
  sF : Apart (selfOf m) 344 (F m) 664
  oF : Apart (outOf m) 32 (F m) 664
  rcAt : BytesAt m.dmem (tbl rcL) rcBytes
  rcNw : NoWrap (tbl rcL) 192
  rcF : Apart (tbl rcL) 192 (F m) 664

/-- The postcondition: the digest the first four lanes of Keccak-f[1600] of the state with the final block XORed in;
every other byte as it was but the digest and the stack; the callee-saved registers kept. -/
def Post (m m' : MachineData) : Prop :=
  (∀ j < 4, word m'.dmem (outOf m + BitVec.ofNat 64 (8 * j)) = (lane (keccakF1600 (absorbed m)) j).toBitVec) ∧
    SameOutside m.dmem m'.dmem (fun p => InRange (outOf m) 32 p ∨ InRange (F m) 656 p) ∧ Saved m m'

theorem spec {k : Nat} (hp : Placed code k) (hkf : Spec (Labels.label kfL) Permute.Pre Permute.Post)
    (hmc : Spec (Labels.label "memcpy") Memcpy.Pre Memcpy.Post) : Spec (Host.addrOf k) Pre Post := by
  intro m hpre
  have s0 := hpre.sNw
  have o0 := hpre.oNw
  have f0 := hpre.fNw
  have r0 := hpre.rcNw
  have sF := hpre.sF
  have oF := hpre.oF
  have rF := hpre.rcF
  have hsp := hpre.sp
  have hal := hpre.al
  have hn := hpre.n136
  unfold NoWrap at s0 o0 f0 r0
  unfold Apart at sF oF rF
  have hF : (F m).toNat = (rspOf m).toNat - 656 := by
    unfold F
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp; omega)]
    simp
  have hFr : (Fr m).toNat = (F m).toNat + 288 := by unfold Fr; rw [toNat_add_ofNat _ _ (by omega)]
  have hR : Fr m + BitVec.ofNat 64 368 = rspOf m := by
    unfold Fr
    rw [← add_ofNat_add]
    exact BitVec.sub_add_cancel _ _
  have hFr152 : Fr m + BitVec.ofNat 64 152 = F m + BitVec.ofNat 64 440 := by unfold Fr; rw [← add_ofNat_add]
  have hFr8 : Fr m + BitVec.ofNat 64 8 = F m + BitVec.ofNat 64 296 := by unfold Fr; rw [← add_ofNat_add]
  have hmFr : Mapped m.dmem (Fr m) 376 := hpre.fMap.shift (by omega)
  have hnFr : NoWrap (Fr m) 376 := hpre.fNw.shift (by omega) (by omega)
  have hn656 : NoWrap (F m) 656 := hpre.fNw.mono (by omega)
  have hsFr : Apart (selfOf m) 344 (Fr m) 376 := by unfold Apart; omega
  have hoFr : Apart (outOf m) 32 (Fr m) 376 := by unfold Apart; omega
  let EA := Env.ofMachine m [(selfOf m, 344), (Fr m, 376)] (fun _ => 0) (Host.addrOf (k + 34)).toBitVec
  have hwf : EA.WF := Env.wf_of ⟨⟨hpre.sMap, hpre.sNw⟩, ⟨hmFr, hnFr⟩, trivial⟩ (by simp [EA, hsFr])
  have hm : Match EA SA m :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm,
      hR.symm.trans (eval_ptr rfl 368).symm, trivial⟩ trivial trivial trivial
  have hL : ∀ o, o + 8 ≤ 344 → (Sym.load 0 o 8).eval EA = word m.dmem (selfOf m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq (r := 0) rfl hpre.sMap ho
  have hnx : (Sym.load 0 336 8).eval EA = BitVec.ofNat 64 (nOf m) := by
    rw [hL 336 (by decide)]
    apply BitVec.eq_of_toNat_eq
    simp [nOf]
  have hokA := wA_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hokA
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hdiA, hsiA⟩, hdxA⟩, hspA⟩, hbxA⟩, h14A⟩, hk4A⟩, hzA⟩, hstA⟩, hs352⟩, hs360⟩, hs368⟩, hwwA⟩,
    hrA⟩ := hokA
  refine walk_then hp wA hwf (by walk_ret) rfl hm ⟨fun st ⟨_, hc, _⟩ => ?_, fun st ⟨_, hc, _⟩ => ?_,
    fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  · have h : (!(CmpOp.apply .ult .W64 ((Sym.load 0 336 8).eval EA) (BitVec.ofNat 64 136)) &&
        !(CmpOp.apply .eq .W64 ((Sym.load 0 336 8).eval EA) (BitVec.ofNat 64 136))) = true := hc.1
    rw [hnx, big_c _ hn] at h
    exact absurd h (by decide)
  · have h : CmpOp.apply .eq .W64 ((Sym.load 0 336 8).eval EA) (BitVec.ofNat 64 136) = true := hc.1
    rw [hnx, eq_c _ hn] at h
    exact absurd h (by decide)
  have hk1 : Kept m.dmem st1.data.dmem := hm1.kept hwf
  have hw1 : ∀ o, o + 8 ≤ 376 → word st1.data.dmem (Fr m + BitVec.ofNat 64 o) = (loadSym wA.S1.mem 1 o 8).eval EA :=
    fun o ho => hm1.word hwf (r := 1) (by rw [hrA]; rfl) rfl ho
  have hf1 : SameOutside m.dmem st1.data.dmem (InRange (Fr m + BitVec.ofNat 64 0) (368 - 0)) :=
    hm1.sameOutside_range hwf hwwA (r := 1) (sz := 376) (lo := 0) (hi := 368) rfl (hnFr.mono (by omega)) (by decide)
  simp only [BitVec.add_zero, Nat.sub_zero] at hf1
  have hsp1 : rspOf st1.data = Fr m := (hm1.regs .rsp _ hspA).trans ((eval_ptr rfl 0).trans (BitVec.add_zero _))
  have hd1 : Memcpy.dst st1.data = Fr m + BitVec.ofNat 64 8 := (hm1.regs .rdi _ hdiA).trans (eval_ptr rfl 8)
  have hs1 : Memcpy.src st1.data = selfOf m + BitVec.ofNat 64 200 := (hm1.regs .rsi _ hsiA).trans (eval_ptr rfl 200)
  have hn1 : Memcpy.len st1.data = nOf m := by
    unfold Memcpy.len reg
    rw [hm1.regs .rdx _ hdxA, hnx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hz1 : Memcpy.zone st1.data = F m + BitVec.ofNat 64 248 := by
    unfold Memcpy.zone
    rw [hsp1]
    unfold Fr
    rw [show BitVec.ofNat 64 288 = BitVec.ofNat 64 248 + BitVec.ofNat 64 40 from rfl, ← BitVec.add_assoc,
      BitVec.add_sub_cancel]
  have hpreM1 : Memcpy.Pre st1.data := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> try simp only [hd1, hs1, hn1, hz1]
    · exact (hmFr.shift (by omega)).of_kept hk1
    · unfold NoWrap; rw [toNat_add_ofNat _ _ (by omega)]; omega
    · exact (hpre.sMap.shift (by omega)).of_kept hk1
    · unfold NoWrap; rw [toNat_add_ofNat _ _ (by omega)]; omega
    · unfold Apart; rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]; omega
    · exact (hpre.fMap.shift (by omega)).of_kept hk1
    · exact hpre.fNw.shift (by omega) (by omega)
    · unfold Apart; rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]; omega
    · unfold Apart; rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]; omega
    · rw [hsp1]; omega
    · exact hm1.df.trans hpre.df
  refine call_leaf hpc1 hmc hpreM1 fun st2 hpc2 hsp2 hQ => ?_
  obtain ⟨hbytes, _, hf2, hsv2⟩ := hQ
  simp only [hd1, hs1, hn1, hz1] at hbytes hf2
  have hk2 : Kept m.dmem st2.data.dmem := hk1.trans hsv2.2.1
  -- The block's bytes after `memcpy`: the buffered bytes, then the zeros.
  have hbuf : ∀ i < 136, (st2.data.dmem.get? (Fr m + BitVec.ofNat 64 (8 + i))).getD 0 =
      if i < nOf m then msgOf m i else 0 := by
    intro i hi
    rcases Nat.lt_or_ge i (nOf m) with h | h
    · simp only [h, ↓reduceIte]
      have hb := congrArg (fun l => l[i]?) hbytes
      simp only [bytesOf, List.getElem?_map, List.getElem?_range h, Option.map_some, Option.some.injEq] at hb
      rw [add_ofNat_add, hb, ← add_ofNat_add]
      unfold msgOf
      rw [hf1 _ fun hq => by revert hq; range_omega]
    · simp only [show ¬i < nOf m by omega, ↓reduceIte]
      rw [hf2 _ fun hq => by revert hq; range_omega]
      have hq := beq_iff_eq.mp (List.all_eq_true.mp hzA (i / 8) (List.mem_range.mpr (by omega)))
      have hw := hw1 (8 + 8 * (i / 8)) (by omega)
      rw [hq] at hw
      have h0 : (zeroS (i / 8)).eval EA = 0 := by
        unfold zeroS
        split
        · exact zS_eval _ _ _
        · rfl
      rw [h0] at hw
      have hmap : Mapped st1.data.dmem (Fr m + BitVec.ofNat 64 (8 + 8 * (i / 8))) 8 :=
        (hmFr.shift (by omega)).of_kept hk1
      rw [show Fr m + BitVec.ofNat 64 (8 + i) = Fr m + BitVec.ofNat 64 (8 + 8 * (i / 8)) + BitVec.ofNat 64 (i % 8) by
        rw [← add_ofNat_add]; congr 2; omega, get?_of_word hmap (Nat.mod_lt _ (by decide)), hw]
      simp [byteOf]
  have hr14 : st2.data.regs.get64 .r14 = BitVec.ofNat 64 (nOf m) :=
    (hsv2.1 .r14 rfl).trans ((hm1.regs .r14 _ h14A).trans hnx)
  have hbx2 : st2.data.regs.get64 .rbx = outOf m := (hsv2.1 .rbx rfl).trans (hm1.regs .rbx _ hbxA)
  have hsp2' : rspOf st2.data = Fr m + BitVec.ofNat 64 8 := hsp2.trans (by rw [hsp1])
  have hok := p_ok (nOf m) hn
  unfold pOk at hok
  split at hok
  next lf hlf =>
    simp only [Bool.and_eq_true, beq_iff_eq] at hok
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hstop, hdiB⟩, hspB⟩, hbxB⟩, h14B⟩, hk4B⟩, hlnB⟩, hb352⟩, hb360⟩, hb368⟩, hwwB⟩, hrB⟩ := hok
    let EB := Env.ofMachine st2.data [(Fr m, 376)] (fun _ => 0) (Host.addrOf (k + 46)).toBitVec
    have hwf2 : EB.WF := Env.wf_of ⟨⟨hmFr.of_kept hk2, hnFr⟩, trivial⟩ (by simp [EB])
    have hm2 : Match EB (SB (nOf m)) st2.data :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨hsp2'.trans (eval_ptr rfl 8).symm, hr14, trivial⟩ trivial trivial trivial
    refine walk_then hp hlf hwf2 ⟨show Stop.RetOk EB k lf.stop by rw [hstop]; rfl, trivial⟩ hpc2 hm2
      ⟨fun st3 ⟨hm3, _, hpc3⟩ => ?_, trivial⟩
    rw [hstop] at hpc3
    have hk3 : Kept m.dmem st3.data.dmem := hk2.trans (hm3.kept hwf2)
    have hw3 : ∀ o, o + 8 ≤ 376 → word st3.data.dmem (Fr m + BitVec.ofNat 64 o) = (loadSym lf.S.mem 0 o 8).eval EB :=
      fun o ho => hm3.word hwf2 (r := 0) (by rw [hrB]; rfl) rfl ho
    have hf3 : SameOutside st2.data.dmem st3.data.dmem (InRange (Fr m + BitVec.ofNat 64 0) (352 - 0)) :=
      hm3.sameOutside_range hwf2 hwwB (r := 0) (sz := 376) (lo := 0) (hi := 352) rfl (hnFr.mono (by omega))
        (by decide)
    simp only [BitVec.add_zero, Nat.sub_zero] at hf3
    have hLB : ∀ o, o + 8 ≤ 376 → (Sym.load 0 o 8).eval EB = word st2.data.dmem (Fr m + BitVec.ofNat 64 o) :=
      fun o ho => load_eq (r := 0) rfl (hmFr.of_kept hk2) ho
    have hst2 : ∀ j < 25, word st2.data.dmem (Fr m + BitVec.ofNat 64 (152 + 8 * j)) =
        word m.dmem (selfOf m + BitVec.ofNat 64 (8 * j)) := fun j hj => by
      rw [hf2.word fun i hi => by range_omega, hw1 _ (by omega),
        beq_iff_eq.mp (List.all_eq_true.mp hstA j (List.mem_range.mpr hj)), hL _ (by omega)]
    -- The block's bytes and lanes as the walk reads them.
    have hld : ∀ i < 136, (Sym.load 0 (8 + i) 1).eval EB =
        BitVec.ofNat 64 ((if i < nOf m then msgOf m i else 0 : UInt8)).toNat := fun i hi => by
      rw [eval_load1 (r := 0) rfl (8 + i), hbuf i hi]
    have hbyte : ∀ i < 136, (byteS (nOf m) i).eval EB = BitVec.ofNat 64 (padByte m i).toNat := by
      intro i hi
      have hx : ∀ (s : Sym) (u : UInt8), s.eval EB = BitVec.ofNat 64 u.toNat →
          (xorByteS s 1).eval EB = BitVec.ofNat 64 (u ^^^ 1).toNat ∧
          (xorByteS s 18446744073709551488).eval EB = BitVec.ofNat 64 (u ^^^ 128).toNat := fun s u h => by
        rw [eval_xorByteS, eval_xorByteS, h, xb1 _ u.toNat_lt, xb128 _ u.toNat_lt, UInt8.toNat_xor, UInt8.toNat_xor]
        exact ⟨rfl, rfl⟩
      unfold byteS padByte
      have h0 := hld i hi
      by_cases h1 : i = nOf m <;> by_cases h2 : i = 135
      · simp only [eq_true h1, eq_true h2, ↓reduceIte]
        exact (hx _ _ (hx _ _ h0).1).2
      · simp only [eq_true h1, eq_false h2, ↓reduceIte, UInt8.xor_zero]
        exact (hx _ _ h0).1
      · simp only [eq_false h1, eq_true h2, ↓reduceIte, UInt8.xor_zero]
        exact (hx _ _ h0).2
      · simp only [eq_false h1, eq_false h2, ↓reduceIte, UInt8.xor_zero]
        exact h0
    have hbyteLt : ∀ i < 136, ((byteS (nOf m) i).eval EB).toNat < 256 := fun i hi => by
      rw [hbyte i hi, BitVec.toNat_ofNat]
      have := (padByte m i).toNat_lt
      omega
    have hlane : ∀ j < 17, (laneS (nOf m) j).eval EB = blockLane m j := by
      intro j hj
      unfold laneS blockLane
      split
      · rw [eval_chainS _ _ (fun b hb => by
          obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hb
          exact hbyteLt _ (by have := List.mem_range.mp ht; omega)), List.map_map]
        congr 2
        refine List.map_congr_left fun t ht => ?_
        have ht' := List.mem_range.mp ht
        simp only [Function.comp, hbyte _ (by omega : 8 * j + t < 136), BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt (by have := (padByte m (8 * j + t)).toNat_lt; omega), UInt8.ofNat_toNat]
      · rename_i hjn
        rw [hLB _ (by omega), word_eq ((hmFr.shift (by omega)).of_kept hk2)]
        congr 2
        refine List.map_congr_left fun t ht => ?_
        have ht' := List.mem_range.mp ht
        rw [← add_ofNat_add, show 8 + 8 * j + t = 8 + (8 * j + t) by omega, hbuf _ (by omega)]
        unfold padByte
        simp only [show ¬8 * j + t = nOf m by omega, show ¬8 * j + t = 135 by omega, ↓reduceIte, UInt8.xor_zero]
    have hlan3 : lanesAt st3.data.dmem (Fr m + BitVec.ofNat 64 152) = absorbed m := by
      unfold lanesAt absorbed
      refine congrArg Vector.ofFn (funext fun j => congrArg UInt64.ofBitVec ?_)
      have hj := j.isLt
      rw [← add_ofNat_add, hw3 _ (by omega), beq_iff_eq.mp (List.all_eq_true.mp hlnB j.val (List.mem_range.mpr hj))]
      split
      · rename_i hj17
        show BinOp.apply .xor .W64 ((Sym.load 0 (152 + 8 * j.val) 8).eval EB) ((laneS (nOf m) j.val).eval EB) = _
        rw [hLB _ (by omega), hst2 _ hj, hlane _ hj17]
        rfl
      · rw [hLB _ (by omega), hst2 _ hj]
    have hsp3 : rspOf st3.data = Fr m := (hm3.regs .rsp _ hspB).trans ((eval_ptr rfl 0).trans (BitVec.add_zero _))
    have ha3 : KeccakF.a st3.data = Fr m + BitVec.ofNat 64 152 := (hm3.regs .rdi _ hdiB).trans (eval_ptr rfl 152)
    have hG3 : Permute.G st3.data = F m := by
      unfold Permute.G
      rw [hsp3]
      unfold Fr
      exact BitVec.add_sub_cancel _ _
    have hf13 := hf1.trans (hf2.trans hf3)
    have hpreK : Permute.Pre st3.data := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, hpre.rcNw, ?_, ?_⟩ <;> try simp only [ha3, hG3]
      · exact (hmFr.shift (by omega)).of_kept hk3
      · exact hnFr.shift (by omega) (by omega)
      · rw [hsp3]; omega
      · exact (hpre.fMap.mono (by omega)).of_kept hk3
      · exact hpre.fNw.mono (by omega)
      · unfold Apart; rw [toNat_add_ofNat _ _ (by omega)]; omega
      · exact hpre.rcAt.of_sameOutside hf13 fun i hi => by rw [rcBytes_length] at hi; range_omega
      · unfold Apart; rw [toNat_add_ofNat _ _ (by omega)]; omega
      · unfold Apart; omega
    refine call_leaf hpc3 hkf hpreK fun st4 hpc4 hsp4 hQ => ?_
    obtain ⟨hout, hf4, hsv4⟩ := hQ
    simp only [ha3, hG3] at hf4
    simp only [KeccakF.A, ha3, hlan3] at hout
    have hk4 : Kept m.dmem st4.data.dmem := hk3.trans hsv4.2.1
    have hsp4' : rspOf st4.data = Fr m + BitVec.ofNat 64 8 := hsp4.trans (by rw [hsp3])
    have hbx4 : st4.data.regs.get64 .rbx = outOf m := (hsv4.1 .rbx rfl).trans ((hm3.regs .rbx _ hbxB).trans hbx2)
    let EC := Env.ofMachine st4.data [(outOf m, 32), (Fr m, 376)] (fun _ => 0) 0
    have hwf4 : EC.WF := Env.wf_of ⟨⟨hpre.oMap.of_kept hk4, hpre.oNw⟩, ⟨hmFr.of_kept hk4, hnFr⟩, trivial⟩
      (by simp [EC, hoFr])
    have hm4 : Match EC SC st4.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hbx4.trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm,
        hsp4'.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
    have hokC := wC_ok
    simp only [Bool.and_eq_true, beq_iff_eq] at hokC
    obtain ⟨⟨⟨⟨⟨⟨hspC, hbxC⟩, h14C⟩, hk4C⟩, houtC⟩, hwwC⟩, hrC⟩ := hokC
    refine walk_then hp wC hwf4 (by walk_ret) hpc4 hm4 ⟨fun st5 ⟨hm5, _, hpc5⟩ => .done _ ?_, trivial⟩
    have hL4' : ∀ o, o + 8 ≤ 376 → (Sym.load 1 o 8).eval EC = word st4.data.dmem (Fr m + BitVec.ofNat 64 o) :=
      fun o ho => load_eq (r := 1) rfl (hmFr.of_kept hk4) ho
    have hf5 : SameOutside st4.data.dmem st5.data.dmem (InRange (outOf m + BitVec.ofNat 64 0) (32 - 0)) :=
      hm5.sameOutside_range hwf4 hwwC (r := 0) (sz := 32) (lo := 0) (hi := 32) rfl hpre.oNw (by decide)
    simp only [BitVec.add_zero, Nat.sub_zero] at hf5
    have hslot : ∀ o, 352 ≤ o → o + 8 ≤ 376 →
        word st4.data.dmem (Fr m + BitVec.ofNat 64 o) = word st1.data.dmem (Fr m + BitVec.ofNat 64 o) := by
      intro o h1 h2
      rw [hf4.word fun i hi => by range_omega, hf3.word fun i hi => by range_omega,
        hf2.word fun i hi => by range_omega]
    have hret : word st4.data.dmem (Fr m + BitVec.ofNat 64 368) = word m.dmem (rspOf m) := by
      rw [hslot 368 (by omega) (by omega), hw1 368 (by omega), hs368, ← hR]
      exact load_eq (r := 1) rfl hmFr (by decide)
    have hpc5' : st5.pc = Int64.ofBitVec ((Sym.load 1 368 8).eval EC) := hpc5
    refine ⟨by rw [hpc5', hL4' 368 (by decide), hret]; rfl, (hm5.regs .rsp _ hspC).trans ((eval_ptr rfl 376).trans
      (by rw [← hR, ← add_ofNat_add])), fun j hj => ?_, ?_, ?_⟩
    · rw [hm5.word hwf4 (r := 0) (by rw [hrC]; rfl) rfl (by omega),
        beq_iff_eq.mp (List.all_eq_true.mp houtC j (List.mem_range.mpr hj)), hL4' _ (by omega), add_ofNat_add]
      exact hout j (by omega)
    · refine (hf1.trans (hf2.trans (hf3.trans (hf4.trans hf5)))).mono fun p h => ?_
      rcases h with h | (h | h) | h | (h | h) | h
      · exact .inr ((show InRange (F m + BitVec.ofNat 64 288) 368 p from h).widen (by omega) hn656 (by omega))
      · rcases Nat.eq_zero_or_pos (nOf m) with h0 | h0
        · rw [h0] at h
          exact absurd h (Nat.not_lt_zero _)
        · rw [hFr8] at h
          exact .inr (h.widen (by omega) hn656 h0)
      · exact .inr (h.widen (by omega) hn656 (by omega))
      · exact .inr ((show InRange (F m + BitVec.ofNat 64 288) 352 p from h).widen (by omega) hn656 (by omega))
      · rw [hFr152] at h
        exact .inr (h.widen (by omega) hn656 (by omega))
      · exact .inr (h.mono (by omega))
      · exact .inl h
    · refine ⟨fun r hr => ?_, hk4.trans (hm5.kept hwf4), hm5.df.trans (hsv4.2.2.trans (hm3.df.trans
        (hsv2.2.2.trans hm1.df)))⟩
      have hcases : r = .rbx ∨ r = .r14 ∨ r ∈ kept4 := by cases r <;> simp_all [calleeSaved, kept4]
      rcases hcases with rfl | rfl | hmem
      · rw [hm5.regs .rbx _ hbxC, hL4' 352 (by decide), hslot 352 (by omega) (by omega), hw1 352 (by omega), hs352]
        rfl
      · rw [hm5.regs .r14 _ h14C, hL4' 360 (by decide), hslot 360 (by omega) (by omega), hw1 360 (by omega), hs360]
        rfl
      · have hA := beq_iff_eq.mp (List.all_eq_true.mp hk4A r hmem)
        have hB := beq_iff_eq.mp (List.all_eq_true.mp hk4B r hmem)
        have hC := beq_iff_eq.mp (List.all_eq_true.mp hk4C r hmem)
        exact (hm5.regs r _ hC).trans ((hsv4.1 r hr).trans ((hm3.regs r _ hB).trans ((hsv2.1 r hr).trans
          (hm1.regs r _ hA))))
  next => exact absurd hok Bool.false_ne_true

end

end

end X86.Pilot.Finalize
