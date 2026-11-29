module

public import X86.Pilot.HasherModel
public import X86.Pilot.Memset
public import X86.Sym.Copy
public import X86.Code.F.Hash_hasher
public meta import X86.Code.F.Hash_hasher
public meta import X86.Sym

/-!
# Pilot: `lean_xmss::hash::hasher`, a hasher after `P | A`

`hasher(pp, tw) = prefixed_hasher(pp, address(tw))` (`crates/lean_xmss/src/hash.rs`, `crates/keccak256/src/lib.rs`):
`address(tw)`'s 16 bytes built on the stack, a fresh `Hasher` (`memset`), `update` with the 16-byte public parameter
then the address, the hasher copied out (`memcpy`, the return slot at RDI). The parameter at RSI, the tweak at RDX:
rustc lays `Tweak { t, step, hi, lo }` out as `hi` at 0, `lo` at 4, `t` at 8, `step` at 9. The contract: the hasher
value the two `update`s leave (`HasherModel.updM`).
-/

namespace X86.Pilot.HashHasher

open X86.Sym X86.Model.Keccak X86.Code.F.Hash_hasher
open X86.Pilot.KeccakF (rcL rcBytes rcBytes_length tbl)
open X86.Pilot.HasherModel

@[expose] public section

def updL : Label := "_RNvMCs2PBT4gprX9H_9keccak256NtB2_6Hasher6update"

/-- At the entry: the tweak (region 0), the frame from the calls' return address up (region 1). -/
def SA : SState := init [10, 408] [(.rdx, .ptr 0 0), (.rsp, .ptr 1 400)]
/-- Between calls: the frame, the hasher in R12, the address in R15. -/
def SM : SState := init [408] [(.rsp, .ptr 0 8), (.r12, .ptr 0 24), (.r15, .ptr 0 8)]

sym_walk wA := run code jumps [] 0 SA
sym_walk wB := run code jumps [] 25 SM
sym_walk wC := run code jumps [] 29 SM
sym_walk wD := run code jumps [] 33 SM
/-- Back from `memcpy`: the frame. -/
def SE : SState := init [408] [(.rsp, .ptr 0 8)]

sym_walk wE := run code jumps [] 37 SE

/-- Byte 6 of the address: `hi`'s byte 2. -/
def v14S : Sym := .un .trunc .W8 (.bin .shr .W32 (.load 0 0 4) (.lit 16))
/-- `step` in a byte register. -/
def smS : Sym := .bin .merge .W8 (.reg .rcx) (.un .trunc .W8 (.load 0 9 1))
/-- `step << 5` merged in. -/
def aS : Sym := .bin .merge .W8 smS (.bin .shl .W8 smS (.lit 5))
/-- Byte 7 of the address: `t | step << 5`. -/
def v15S : Sym := .un .trunc .W8 (.bin .merge .W8 aS (.bin .or .W8 aS (.load 0 8 1)))

theorem wA_ok : (wA.S0.reg .rdi == some (.ptr 1 24) && wA.S0.reg .rsi == some (.lit 0) &&
    wA.S0.reg .rdx == some (.lit 344) && wA.S0.reg .rsp == some (.ptr 1 0) && wA.S0.reg .rbx == some (.reg .rdi) &&
    wA.S0.reg .r14 == some (.reg .rsi) && wA.S0.reg .r12 == some (.ptr 1 24) && wA.S0.reg .r15 == some (.ptr 1 8) &&
    wA.S0.reg .rbp == some (.reg .rbp) && wA.S0.reg .r13 == some (.reg .r13) &&
    loadSym wA.S0.mem 1 368 8 == .reg .rbx && loadSym wA.S0.mem 1 376 8 == .reg .r12 &&
    loadSym wA.S0.mem 1 384 8 == .reg .r14 && loadSym wA.S0.mem 1 392 8 == .reg .r15 &&
    writesWithin wA.S0 [(0, 0, 0), (1, 0, 400)] && wA.S0.regions == [10, 408] &&
    copyOk wA.S0.mem 1 8 0 4 4 && copyOk wA.S0.mem 1 12 0 0 2 && findWrite 1 14 wA.S0.mem == some (v14S, 0) &&
    findWrite 1 15 wA.S0.mem == some (v15S, 0) &&
    (List.range 8).all (fun j => findWrite 1 (16 + j) wA.S0.mem == some (.lit 0, j))) = true := by decide +kernel

/-- A walk between calls: to the call with these arguments, the frame's pointers kept. -/
def midOk (S : SState) (rdi rsi rdx : Sym) : Bool :=
  S.reg .rsp == some (.ptr 0 0) && S.reg .rbx == some (.reg .rbx) && S.reg .r14 == some (.reg .r14) &&
    S.reg .r12 == some (.ptr 0 24) && S.reg .r15 == some (.ptr 0 8) && S.reg .rbp == some (.reg .rbp) &&
    S.reg .r13 == some (.reg .r13) && S.reg .rdi == some rdi && S.reg .rsi == some rsi && S.reg .rdx == some rdx &&
    writesWithin S [(0, 0, 8)] && S.regions == [408]

theorem wB_ok : midOk wB.S0 (.ptr 0 24) (.reg .r14) (.lit 16) = true := by decide +kernel
theorem wC_ok : midOk wC.S0 (.ptr 0 24) (.ptr 0 8) (.lit 16) = true := by decide +kernel
theorem wD_ok : midOk wD.S0 (.reg .rbx) (.ptr 0 24) (.lit 344) = true := by decide +kernel
theorem wE_ok : (wE.S0.reg .rsp == some (.ptr 0 408) && wE.S0.reg .rbx == some (.load 0 368 8) &&
    wE.S0.reg .r12 == some (.load 0 376 8) && wE.S0.reg .r14 == some (.load 0 384 8) &&
    wE.S0.reg .r15 == some (.load 0 392 8) && wE.S0.reg .rbp == some (.reg .rbp) &&
    wE.S0.reg .r13 == some (.reg .r13) && wE.S0.reg .rax == some (.reg .rax) && wE.S0.mem == []) = true := by
  decide +kernel

theorem byteOf0 (x : BitVec 64) : (byteOf x 0).toBitVec = x.setWidth 8 := by
  unfold byteOf
  rw [Nat.mul_zero, Nat.pow_zero, Nat.div_one]
  exact BitVec.ofNat_toNat 8 x

theorem byte14 (x : BitVec 64) :
    byteOf (UnOp.apply .trunc .W8 (BinOp.apply .shr .W32 x (BitVec.ofNat 64 16))) 0 = byteOf x 2 := by
  apply byteOf_congr
  intro i hi
  simp only [UnOp.apply, BinOp.apply, ext, low, shiftCount, shiftMask, BitVec.getLsbD_setWidth]
  simp [BitVec.getLsbD_ushiftRight, Width.bits, hi, show i < 64 by omega, show 16 + i < 32 by omega]

theorem byte15 (c s t : BitVec 64) :
    byteOf (UnOp.apply .trunc .W8 (BinOp.apply .merge .W8
      (BinOp.apply .merge .W8 (BinOp.apply .merge .W8 c (UnOp.apply .trunc .W8 s))
        (BinOp.apply .shl .W8 (BinOp.apply .merge .W8 c (UnOp.apply .trunc .W8 s)) (BitVec.ofNat 64 5)))
      (BinOp.apply .or .W8 (BinOp.apply .merge .W8 (BinOp.apply .merge .W8 c (UnOp.apply .trunc .W8 s))
        (BinOp.apply .shl .W8 (BinOp.apply .merge .W8 c (UnOp.apply .trunc .W8 s)) (BitVec.ofNat 64 5))) t))) 0 =
      byteOf t 0 ||| (byteOf s 0 <<< 5) := by
  apply UInt8.eq_of_toBitVec_eq
  rw [UInt8.toBitVec_or, UInt8.toBitVec_shiftLeft, byteOf0, byteOf0, byteOf0]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have rl : ∀ (x y : BitVec 64) (j : Nat), j < 64 →
      (x.replaceLow (low .W8 y)).getLsbD j = if j < 8 then y.getLsbD j else x.getLsbD j :=
    fun x y j hj => replaceLow_bit x y .W8 hj
  have lb : ∀ (y : BitVec 64) (j : Nat), (low .W8 y).getLsbD j = (decide (j < 8) && y.getLsbD j) :=
    fun y j => BitVec.getLsbD_setWidth ..
  simp only [UnOp.apply, BinOp.apply, ext, BitVec.getLsbD_setWidth, BitVec.getLsbD_or,
    show shiftCount .W8 (BitVec.ofNat 64 5) = 5 from rfl]
  simp (disch := omega) only [rl, lb, BitVec.getLsbD_or, BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft]
  by_cases hl : i < 5 <;> simp [hi, hl, show i < 64 by omega, show i - 5 < 8 by omega, show i - 5 < 64 by omega,
    Width.bits, Bool.or_comm]

def outOf (m : MachineData) : BitVec 64 := m.regs.get64 .rdi
def ppOf (m : MachineData) : BitVec 64 := m.regs.get64 .rsi
def twOf (m : MachineData) : BitVec 64 := m.regs.get64 .rdx
/-- The stack the function and its callees use: 880 bytes below the return address. -/
def F (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 880
/-- The frame from the calls' return address up. -/
def Fr (m : MachineData) : BitVec 64 := F m + BitVec.ofNat 64 480
/-- The hasher on the stack. -/
def hsh (m : MachineData) : BitVec 64 := F m + BitVec.ofNat 64 504
/-- The address on the stack. -/
def adr (m : MachineData) : BitVec 64 := F m + BitVec.ofNat 64 488

/-- Byte `i` of the tweak. -/
def twB (m : MachineData) (i : Nat) : UInt8 := (m.dmem.get? (twOf m + BitVec.ofNat 64 i)).getD 0
/-- `address(tw)`: `lo`'s bytes, `hi`'s first three, `t | step << 5`, eight zeros. -/
def addrB (m : MachineData) : List UInt8 :=
  [twB m 4, twB m 5, twB m 6, twB m 7, twB m 0, twB m 1, twB m 2, twB m 8 ||| (twB m 9 <<< 5), 0, 0, 0, 0, 0, 0, 0, 0]
/-- The public parameter. -/
def ppB (m : MachineData) : List UInt8 := bytesOf m.dmem (ppOf m) 16

/-- `prefixed_hasher(pp, address(tw))`: a fresh hasher updated with the parameter, then the address. -/
def hval (m : MachineData) : KeccakState × List UInt8 :=
  updM (updM zeroState [] (ppB m)).1 (updM zeroState [] (ppB m)).2 (addrB m)

section
variable [Host]

/-- The precondition: the return slot, the parameter, the tweak and the stack data memory, the first three apart from
the stack, the parameter's end an address; the stack aligned and DF clear, as at a call; the round constants, apart
from the stack. -/
structure Pre (m : MachineData) : Prop where
  sp : 880 ≤ (rspOf m).toNat
  fMap : Mapped m.dmem (F m) 888
  fNw : NoWrap (F m) 888
  al : (rspOf m).toNat % 16 = 8
  df : m.df = false
  oMap : Mapped m.dmem (outOf m) 344
  oNw : NoWrap (outOf m) 344
  oF : Apart (outOf m) 344 (F m) 888
  pMap : Mapped m.dmem (ppOf m) 16
  pLt : (ppOf m).toNat + 16 < 2 ^ 64
  pF : Apart (ppOf m) 16 (F m) 888
  tMap : Mapped m.dmem (twOf m) 10
  tNw : NoWrap (twOf m) 10
  tF : Apart (twOf m) 10 (F m) 888
  rcAt : BytesAt m.dmem (tbl rcL) rcBytes
  rcNw : NoWrap (tbl rcL) 192
  rcF : Apart (tbl rcL) 192 (F m) 888

/-- The postcondition: the return slot holds `prefixed_hasher(pp, address(tw))`, RAX its address; every other byte as
it was but the stack; the callee-saved registers kept. -/
def Post (m m' : MachineData) : Prop :=
  HasherVal m'.dmem (outOf m) (hval m).1 (hval m).2 ∧ m'.regs.get64 .rax = outOf m ∧
    SameOutside m.dmem m'.dmem (fun p => InRange (outOf m) 344 p ∨ InRange (F m) 880 p) ∧ Saved m m'

/-- The bounds the proofs use, on `toNat`. -/
structure Geo (m : MachineData) : Prop where
  f0 : (F m).toNat + 888 ≤ 2 ^ 64
  fr : (F m).toNat + 880 = (rspOf m).toNat
  frN : (Fr m).toNat = (F m).toNat + 480

theorem geo {m : MachineData} (hpre : Pre m) : Geo m := by
  have hs := hpre.sp
  have f0 := hpre.fNw
  unfold NoWrap at f0
  have hF : (F m).toNat + 880 = (rspOf m).toNat := by
    unfold F
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  exact ⟨f0, hF, by unfold Fr; rw [toNat_add_ofNat _ _ (by omega)]⟩

omit [Host] in
theorem fr_off (m : MachineData) (o : Nat) : Fr m + BitVec.ofNat 64 o = F m + BitVec.ofNat 64 (480 + o) := by
  unfold Fr
  rw [← add_ofNat_add]

omit [Host] in
theorem fr_add (m : MachineData) : Fr m + BitVec.ofNat 64 400 = rspOf m := by
  rw [fr_off]
  exact BitVec.sub_add_cancel _ _

omit [Host] in
theorem bytesOf_congr {d d' : DataMem} {R : BitVec 64 → Prop} (hf : SameOutside d d' R) {a : BitVec 64} {n : Nat}
    (hR : ∀ i < n, ¬R (a + BitVec.ofNat 64 i)) : bytesOf d' a n = bytesOf d a n := by
  unfold bytesOf
  exact List.map_congr_left fun i hi => by rw [hf _ (hR i (List.mem_range.mp hi))]

/-- Between calls: RSP `o` above the calls' return address, the frame's pointers, the saves, the frame, DF. -/
structure Mid (m : MachineData) (o : Nat) (d : MachineData) : Prop where
  rsp : rspOf d = Fr m + BitVec.ofNat 64 o
  rbx : d.regs.get64 .rbx = outOf m
  r14 : d.regs.get64 .r14 = ppOf m
  r12 : d.regs.get64 .r12 = Fr m + BitVec.ofNat 64 24
  r15 : d.regs.get64 .r15 = Fr m + BitVec.ofNat 64 8
  rbp : d.regs.get64 .rbp = m.regs.get64 .rbp
  r13 : d.regs.get64 .r13 = m.regs.get64 .r13
  s368 : word d.dmem (Fr m + BitVec.ofNat 64 368) = m.regs.get64 .rbx
  s376 : word d.dmem (Fr m + BitVec.ofNat 64 376) = m.regs.get64 .r12
  s384 : word d.dmem (Fr m + BitVec.ofNat 64 384) = m.regs.get64 .r14
  s392 : word d.dmem (Fr m + BitVec.ofNat 64 392) = m.regs.get64 .r15
  frame : SameOutside m.dmem d.dmem (InRange (F m) 880)
  kept : Kept m.dmem d.dmem
  df : d.df = m.df

/-- **A call's return**: a callee writing below the saves keeps `Mid`. -/
theorem mid_ret {m : MachineData} (hpre : Pre m) {d d' : MachineData} (hM : Mid m 0 d) (hsv : Saved d d')
    (hsp : rspOf d' = rspOf d + 8#64) {R : BitVec 64 → Prop} (hf : SameOutside d.dmem d'.dmem R)
    (hR : ∀ p, R p → InRange (F m) 848 p) : Mid m 8 d' := by
  obtain ⟨f0, _, frN⟩ := geo hpre
  refine ⟨by rw [hsp, hM.rsp, BitVec.add_zero], (hsv.1 .rbx rfl).trans hM.rbx, (hsv.1 .r14 rfl).trans hM.r14,
    (hsv.1 .r12 rfl).trans hM.r12, (hsv.1 .r15 rfl).trans hM.r15, (hsv.1 .rbp rfl).trans hM.rbp,
    (hsv.1 .r13 rfl).trans hM.r13, (hf.word fun i hi h => ?_).trans hM.s368,
    (hf.word fun i hi h => ?_).trans hM.s376, (hf.word fun i hi h => ?_).trans hM.s384,
    (hf.word fun i hi h => ?_).trans hM.s392,
    (hM.frame.trans hf).mono fun p h => h.elim id fun h => (hR p h).mono (by omega), hM.kept.trans hsv.2.1,
    hsv.2.2.trans hM.df⟩ <;>
  · have := hR _ h
    revert this
    range_omega

/-- The environment between calls. -/
abbrev EM (m d : MachineData) (ret : BitVec 64) : Env := Env.ofMachine d [(Fr m, 408)] (fun _ => 0) ret

theorem wf_EM {m d : MachineData} (hpre : Pre m) (hk : Kept m.dmem d.dmem) (ret : BitVec 64) : (EM m d ret).WF := by
  obtain ⟨f0, _, frN⟩ := geo hpre
  exact Env.wf_of ⟨⟨by unfold Fr; exact (hpre.fMap.shift (by omega)).of_kept hk, by
    unfold Fr; exact hpre.fNw.shift (by omega) (by omega)⟩, trivial⟩ (by simp)

theorem match_SM {m d : MachineData} {ret : BitVec 64} (hM : Mid m 8 d) : Match (EM m d ret) SM d :=
  match_ofMachine ⟨rfl, trivial⟩ ⟨hM.rsp.trans (eval_ptr rfl 8).symm, hM.r12.trans (eval_ptr rfl 24).symm,
    hM.r15.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial

/-- A point between calls, at directive `i`: the hasher `(S, bs)`, the address on the stack. -/
structure Pt (k : Nat) (m : MachineData) (i : Nat) (S : KeccakState) (bs : List UInt8) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + i)
  mid : Mid m 8 st.data
  hv : HasherVal st.data.dmem (hsh m) S bs
  addr : bytesOf st.data.dmem (adr m) 16 = addrB m

/-- **A walk between calls**: only the call's return address written; the hasher and the address kept. -/
theorem midWalk {m : MachineData} (hpre : Pre m) {d : MachineData} (hM : Mid m 8 d) {ret : BitVec 64} {S : SState}
    {st : MachineState} (hm : Match (EM m d ret) S st.data) (hwf : (EM m d ret).WF) {rdi rsi rdx : Sym}
    (hok : midOk S rdi rsi rdx = true) {S0 : KeccakState} {bs : List UInt8}
    (hv : HasherVal d.dmem (hsh m) S0 bs) (had : bytesOf d.dmem (adr m) 16 = addrB m) :
    Mid m 0 st.data ∧ HasherVal st.data.dmem (hsh m) S0 bs ∧ bytesOf st.data.dmem (adr m) 16 = addrB m ∧
      st.data.regs.get64 .rdi = rdi.eval (EM m d ret) ∧ st.data.regs.get64 .rsi = rsi.eval (EM m d ret) ∧
      st.data.regs.get64 .rdx = rdx.eval (EM m d ret) := by
  obtain ⟨f0, _, frN⟩ := geo hpre
  simp only [midOk, Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hsp, hbx⟩, h14⟩, h12⟩, h15⟩, hbp⟩, h13⟩, hdi⟩, hsi⟩, hdx⟩, hww⟩, _⟩ := hok
  have hf : SameOutside d.dmem st.data.dmem (InRange (Fr m + BitVec.ofNat 64 0) (8 - 0)) :=
    hm.sameOutside_range hwf hww (r := 0) (sz := 408) (lo := 0) (hi := 8) rfl
      (by unfold NoWrap; omega) (by decide)
  simp only [BitVec.add_zero, Nat.sub_zero] at hf
  refine ⟨⟨(hm.regs .rsp _ hsp).trans (eval_ptr rfl 0), (hm.regs .rbx _ hbx).trans hM.rbx,
    (hm.regs .r14 _ h14).trans hM.r14, (hm.regs .r12 _ h12).trans (eval_ptr rfl 24),
    (hm.regs .r15 _ h15).trans (eval_ptr rfl 8), (hm.regs .rbp _ hbp).trans hM.rbp,
    (hm.regs .r13 _ h13).trans hM.r13, (hf.word fun i hi => ?_).trans hM.s368,
    (hf.word fun i hi => ?_).trans hM.s376, (hf.word fun i hi => ?_).trans hM.s384,
    (hf.word fun i hi => ?_).trans hM.s392, (hM.frame.trans hf).mono fun p h => h.elim id fun h => ?_,
    hM.kept.trans (hm.kept hwf), hm.df.trans hM.df⟩,
    hv.congr hf fun j hj => ?_, (bytesOf_congr hf fun j hj => ?_).trans had, hm.regs .rdi _ hdi,
    hm.regs .rsi _ hsi, hm.regs .rdx _ hdx⟩
  all_goals try (unfold hsh Fr; range_omega)
  all_goals try (unfold adr Fr; range_omega)
  all_goals try range_omega
  unfold Fr at h
  exact h.widen (by omega) (hpre.fNw.mono (by omega)) (by decide)

/-- **`memset`**: a fresh hasher. -/
theorem memset_step {k : Nat} (hms : Spec (Labels.label "memset") Memset.Pre Memset.Post) {m : MachineData}
    (hpre : Pre m) {st : MachineState} (hpc : st.pc = Labels.label "memset")
    (hret : retOf st.data = Host.addrOf (k + 25)) (hM : Mid m 0 st.data)
    (had : bytesOf st.data.dmem (adr m) 16 = addrB m)
    (hdi : st.data.regs.get64 .rdi = Fr m + BitVec.ofNat 64 24) (hsi : st.data.regs.get64 .rsi = BitVec.ofNat 64 0)
    (hdx : st.data.regs.get64 .rdx = BitVec.ofNat 64 344) :
    Eventually (step1 Host.exe) (Pt k m 25 zeroState []) st := by
  obtain ⟨f0, fr, frN⟩ := geo hpre
  have hal := hpre.al
  have hd1 : Memset.dst st.data = hsh m := hdi.trans (fr_off m 24)
  have hn1 : Memset.len st.data = 344 := by unfold Memset.len reg; rw [hdx]; rfl
  have hb1 : Memset.byte st.data = 0 := by unfold Memset.byte reg; rw [hsi]; rfl
  have hz1 : Memset.zone st.data = F m + BitVec.ofNat 64 440 := by
    unfold Memset.zone
    rw [hM.rsp, BitVec.add_zero]
    unfold Fr
    rw [show BitVec.ofNat 64 480 = BitVec.ofNat 64 440 + BitVec.ofNat 64 40 from rfl, ← BitVec.add_assoc,
      BitVec.add_sub_cancel]
  have hpreM : Memset.Pre st.data := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> try simp only [hd1, hn1, hz1]
    · exact (hpre.fMap.shift (by omega)).of_kept hM.kept
    · exact hpre.fNw.shift (by omega) (by omega)
    · exact (hpre.fMap.shift (by omega)).of_kept hM.kept
    · exact hpre.fNw.shift (by omega) (by omega)
    · unfold Apart hsh; rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]; omega
    · rw [hM.rsp, BitVec.add_zero, frN]; omega
    · exact hM.df.trans hpre.df
  refine call_leaf (env := EM m st.data 0) ⟨hpc, hret⟩ hms hpreM fun st2 hpc2 hsp2 hQ => .done _ ?_
  obtain ⟨hbytes, _, hf2, hsv2⟩ := hQ
  simp only [hd1, hn1, hb1, hz1] at hbytes hf2
  refine ⟨hpc2, mid_ret hpre hM hsv2 hsp2 hf2 fun p h => ?_,
    HasherVal.zero hbytes ((hpre.fMap.shift (by omega)).of_kept (hM.kept.trans hsv2.2.1)),
    (bytesOf_congr hf2 fun j hj => ?_).trans had⟩
  · rcases h with h | h
    · exact h.widen (by omega) (hpre.fNw.mono (by omega)) (by decide)
    · exact h.widen (by omega) (hpre.fNw.mono (by omega)) (by decide)
  · unfold hsh adr
    rintro (h | h) <;> revert h <;> range_omega

/-- **`Hasher::update`** with `L` bytes at `p`. -/
theorem update_step {k i : Nat} (hup : Spec (Labels.label updL) HasherUpdate.Pre HasherUpdate.Post)
    {m : MachineData} (hpre : Pre m) {st : MachineState} (hpc : st.pc = Labels.label updL)
    (hret : retOf st.data = Host.addrOf (k + i)) (hM : Mid m 0 st.data) {S : KeccakState} {bs : List UInt8}
    (hv : HasherVal st.data.dmem (hsh m) S bs) (had : bytesOf st.data.dmem (adr m) 16 = addrB m) {p : BitVec 64}
    {L : Nat} (hdi : st.data.regs.get64 .rdi = Fr m + BitVec.ofNat 64 24) (hsi : st.data.regs.get64 .rsi = p)
    (hdx : st.data.regs.get64 .rdx = BitVec.ofNat 64 L) (hL : L < 2 ^ 64) (hpm : Mapped st.data.dmem p L)
    (hpLt : p.toNat + L < 2 ^ 64) (hsd : Apart (hsh m) 344 p L) (hpF : Apart p L (F m) 488) :
    Eventually (step1 Host.exe) (Pt k m i (updM S bs (bytesOf st.data.dmem p L)).1
      (updM S bs (bytesOf st.data.dmem p L)).2) st := by
  obtain ⟨f0, fr, frN⟩ := geo hpre
  have hal := hpre.al
  have r0 := hpre.rcNw
  have rF := hpre.rcF
  have pF := hpF
  have sd := hsd
  unfold NoWrap at r0
  unfold Apart at rF pF sd
  have hs : HasherUpdate.selfOf st.data = hsh m := hdi.trans (fr_off m 24)
  have hd : HasherUpdate.dataOf st.data = p := hsi
  have hn : HasherUpdate.lenOf st.data = L := by
    unfold HasherUpdate.lenOf
    rw [hdx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hL]
  have hFu : HasherUpdate.F st.data = F m := by
    unfold HasherUpdate.F
    rw [hM.rsp, BitVec.add_zero]
    unfold Fr
    exact BitVec.add_sub_cancel _ _
  have hlen := hv.len
  have hpreU : HasherUpdate.Pre st.data := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hpre.rcNw, ?_, ?_⟩ <;>
      try simp only [hs, hd, hn, hFu]
    · unfold HasherUpdate.nOf
      rw [hs, hv.blen, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      exact hlen
    · exact (hpre.fMap.shift (by omega)).of_kept hM.kept
    · exact hpre.fNw.shift (by omega) (by omega)
    · exact hpm
    · unfold NoWrap; omega
    · exact hpLt
    · rw [hM.rsp, BitVec.add_zero, frN]; omega
    · exact (hpre.fMap.mono (by omega)).of_kept hM.kept
    · exact hpre.fNw.mono (by omega)
    · rw [hM.rsp, BitVec.add_zero, frN]; omega
    · exact hM.df.trans hpre.df
    · exact hsd
    · unfold Apart hsh; rw [toNat_add_ofNat _ _ (by omega)]; omega
    · exact hpF
    · exact hpre.rcAt.of_sameOutside hM.frame fun i hi => by rw [rcBytes_length] at hi; range_omega
    · unfold Apart hsh; rw [toNat_add_ofNat _ _ (by omega)]; omega
    · unfold Apart; omega
  refine call_leaf (env := EM m st.data 0) ⟨hpc, hret⟩ hup hpreU fun st2 hpc2 hsp2 hQ => .done _ ?_
  have hv2 := update_val (hs ▸ hv) hQ
  obtain ⟨_, _, _, _, hf2, hsv2⟩ := hQ
  simp only [hs, hFu] at hf2
  have hdb : dataB st.data = bytesOf st.data.dmem p L := by
    unfold dataB
    rw [hd, hn]
  rw [hs, hdb] at hv2
  refine ⟨hpc2, mid_ret hpre hM hsv2 hsp2 hf2 fun q h => ?_, hv2, (bytesOf_congr hf2 fun j hj => ?_).trans had⟩
  · rcases h with h | h
    · exact h.widen (by omega) (hpre.fNw.mono (by omega)) (by decide)
    · exact h.mono (by omega)
  · unfold hsh adr
    rintro (h | h) <;> revert h <;> range_omega


omit [Host] in
/-- A walk's writes within the frame's first 400 bytes. -/
theorem frame2' {m : MachineData} {E : Env} {S : SState} {d : MachineData} [Labels]
    (hm : Match E S d) (hwf : E.WF) (hww : writesWithin S [(0, 0, 0), (1, 0, 400)] = true)
    (hnF : NoWrap (Fr m) 408) (hE : E.regions[1]? = some (Fr m, 408) := by rfl) :
    SameOutside E.mem0 d.dmem (InRange (Fr m) 400) := by
  have h := hm.sameOutside_within hwf hww
  refine h.mono fun q ⟨p, hp, b, sz, hbq, hq1, hq2⟩ => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  unfold NoWrap at hnF
  rcases hp with rfl | rfl
  · dsimp only at hq1 hq2
    omega
  · rw [hE] at hbq
    simp only [Option.some.injEq, Prod.mk.injEq] at hbq
    obtain ⟨rfl, rfl⟩ := hbq
    dsimp only at hq1 hq2
    exact (inRange_iff (by omega)).mpr ⟨by omega, by omega⟩

omit [Host] in
theorem adr_eq (m : MachineData) (i : Nat) : adr m + BitVec.ofNat 64 i = Fr m + BitVec.ofNat 64 (8 + i) := by
  rw [fr_off]
  unfold adr
  rw [← add_ofNat_add, show 480 + (8 + i) = 488 + i by omega]

/-- **The entry**: the saves pushed, `address(tw)` on the stack, a fresh hasher. -/
theorem entry {k : Nat} (hp : Placed code k) (hms : Spec (Labels.label "memset") Memset.Pre Memset.Post)
    {m : MachineData} (hpre : Pre m) : Eventually (step1 Host.exe) (Pt k m 25 zeroState []) ⟨m, Host.addrOf k⟩ := by
  obtain ⟨f0, _, frN⟩ := geo hpre
  have t0 := hpre.tNw
  have tF := hpre.tF
  unfold NoWrap at t0
  unfold Apart at tF
  have hap : Apart (twOf m) 10 (Fr m) 408 := by unfold Apart; omega
  have hmF : Mapped m.dmem (Fr m) 408 := by unfold Fr; exact hpre.fMap.shift (by omega)
  have hnF : NoWrap (Fr m) 408 := by unfold Fr; exact hpre.fNw.shift (by omega) (by omega)
  let E := Env.ofMachine m [(twOf m, 10), (Fr m, 408)] (fun _ => 0) (Host.addrOf (k + 25)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨hpre.tMap, hpre.tNw⟩, ⟨hmF, hnF⟩, trivial⟩ (by simp [E, hap])
  have hm : Match E SA m :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm,
      ((eval_ptr rfl 400).trans (fr_add m)).symm, trivial⟩ trivial trivial trivial
  have hok := wA_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hdi, hsi⟩, hdx⟩, hsp⟩, hbx⟩, h14⟩, h12⟩, h15⟩, hbp⟩, h13⟩, s368⟩, s376⟩, s384⟩, s392⟩,
    hww⟩, hr⟩, hcA⟩, hcB⟩, hf14⟩, hf15⟩, hall⟩ := hok
  refine walk_then hp wA hwf (by walk_ret) rfl hm ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  have hf := frame2' hm1 hwf hww hnF
  have hw : ∀ o, o + 8 ≤ 408 → word st1.data.dmem (Fr m + BitVec.ofNat 64 o) = (loadSym wA.S0.mem 1 o 8).eval E :=
    fun o ho => hm1.word hwf (r := 1) (sz := 408) (by rw [hr]; rfl) rfl ho
  have hM : Mid m 0 st1.data := ⟨(hm1.regs .rsp _ hsp).trans (eval_ptr rfl 0), hm1.regs .rbx _ hbx,
    hm1.regs .r14 _ h14, (hm1.regs .r12 _ h12).trans (eval_ptr rfl 24), (hm1.regs .r15 _ h15).trans (eval_ptr rfl 8),
    hm1.regs .rbp _ hbp, hm1.regs .r13 _ h13, by rw [hw 368 (by decide), s368]; rfl,
    by rw [hw 376 (by decide), s376]; rfl, by rw [hw 384 (by decide), s384]; rfl,
    by rw [hw 392 (by decide), s392]; rfl, hf.mono fun p h => by
      unfold Fr at h
      exact h.widen (by omega) (hpre.fNw.mono (by omega)) (by decide), hm1.kept hwf, hm1.df⟩
  have hbyte : ∀ i < 16, (st1.data.dmem.get? (Fr m + BitVec.ofNat 64 (8 + i))).getD 0 = (addrB m).getD i 0 := by
    intro i hi
    by_cases h4 : i < 4
    · rw [hm1.copy hcA (bd := Fr m) (szd := 408) rfl (by decide) (bs := twOf m) (szs := 10) rfl h4]
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl <;> rfl
    by_cases h6 : i < 6
    · rw [show 8 + i = 12 + (i - 4) by omega, hm1.copy hcB (bd := Fr m) (szd := 408) rfl (by decide)
        (bs := twOf m) (szs := 10) rfl (show i - 4 < 2 by omega)]
      rcases (show i = 4 ∨ i = 5 by omega) with rfl | rfl <;> rfl
    by_cases h7 : i < 8
    · rcases (show i = 6 ∨ i = 7 by omega) with rfl | rfl
      · show (st1.data.dmem.get? (Fr m + BitVec.ofNat 64 14)).getD 0 = _
        rw [hm1.mem 1 (Fr m) 408 rfl 14 (by decide)]
        unfold memByte
        rw [hf14]
        refine (byte14 (E.load 0 0 4)).trans ?_
        rw [byteOf_load (env := E) (r := 0) (off := 0) (by decide) (by decide), Env.base_eq (b := twOf m) (n := 10) rfl]
        rfl
      · show (st1.data.dmem.get? (Fr m + BitVec.ofNat 64 15)).getD 0 = _
        rw [hm1.mem 1 (Fr m) 408 rfl 15 (by decide)]
        unfold memByte
        rw [hf15]
        refine (byte15 (E.regs .rcx) (E.load 0 9 1) (E.load 0 8 1)).trans ?_
        rw [byteOf_load (env := E) (r := 0) (off := 8) (by decide) (by decide),
          byteOf_load (env := E) (r := 0) (off := 9) (by decide) (by decide), Env.base_eq (b := twOf m) (n := 10) rfl]
        rfl
    · have hfw := beq_iff_eq.mp (List.all_eq_true.mp hall (i - 8) (List.mem_range.mpr (by omega)))
      rw [hm1.mem 1 (Fr m) 408 rfl (8 + i) (by omega)]
      unfold memByte
      rw [show 8 + i = 16 + (i - 8) by omega, hfw]
      show byteOf (BitVec.ofNat 64 0) (i - 8) = _
      rw [show byteOf (BitVec.ofNat 64 0) (i - 8) = 0 by simp [byteOf]]
      rcases (show i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 by omega) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have had : bytesOf st1.data.dmem (adr m) 16 = addrB m := by
    apply List.ext_getElem (by rw [bytesOf_length]; rfl)
    intro i h1 h2
    rw [bytesOf_length] at h1
    simp only [bytesOf, List.getElem_map, List.getElem_range]
    rw [adr_eq, hbyte i h1, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some]
  exact memset_step hms hpre hpc1.1 hpc1.2 hM had ((hm1.regs .rdi _ hdi).trans (eval_ptr rfl 24))
    (hm1.regs .rsi _ hsi) (hm1.regs .rdx _ hdx)

/-- **The parameter's `update`**. -/
theorem stepB {k : Nat} (hp : Placed code k) (hup : Spec (Labels.label updL) HasherUpdate.Pre HasherUpdate.Post)
    {m : MachineData} (hpre : Pre m) {st : MachineState} (hP : Pt k m 25 zeroState [] st) :
    Eventually (step1 Host.exe) (Pt k m 29 (updM zeroState [] (ppB m)).1 (updM zeroState [] (ppB m)).2) st := by
  obtain ⟨f0, _, frN⟩ := geo hpre
  have pF := hpre.pF
  have pL := hpre.pLt
  unfold Apart at pF
  let E := EM m st.data (Host.addrOf (k + 29)).toBitVec
  have hwf : E.WF := wf_EM hpre hP.mid.kept _
  refine walk_then hp wB hwf (by walk_ret) hP.pc (match_SM hP.mid) ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  obtain ⟨hM1, hv1, had1, hdi, hsi, hdx⟩ := midWalk hpre hP.mid hm1 hwf wB_ok hP.hv hP.addr
  have hpp : bytesOf st1.data.dmem (ppOf m) 16 = ppB m := bytesOf_congr hM1.frame fun j hj => by range_omega
  refine Eventually.mono (update_step hup hpre hpc1.1 hpc1.2 hM1 hv1 had1 (hdi.trans (eval_ptr rfl 24))
    (hsi.trans hP.mid.r14) hdx (by decide) (hpre.pMap.of_kept hM1.kept) hpre.pLt
    (by unfold Apart hsh; rw [toNat_add_ofNat _ _ (by omega)]; omega) (hpre.pF.mono (Nat.le_refl _) (by omega)))
    fun st2 h => by rw [hpp] at h; exact h

/-- **The address's `update`**. -/
theorem stepC {k : Nat} (hp : Placed code k) (hup : Spec (Labels.label updL) HasherUpdate.Pre HasherUpdate.Post)
    {m : MachineData} (hpre : Pre m) {S : KeccakState} {bs : List UInt8} {st : MachineState} (hP : Pt k m 29 S bs st) :
    Eventually (step1 Host.exe) (Pt k m 33 (updM S bs (addrB m)).1 (updM S bs (addrB m)).2) st := by
  obtain ⟨f0, _, frN⟩ := geo hpre
  let E := EM m st.data (Host.addrOf (k + 33)).toBitVec
  have hwf : E.WF := wf_EM hpre hP.mid.kept _
  refine walk_then hp wC hwf (by walk_ret) hP.pc (match_SM hP.mid) ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  obtain ⟨hM1, hv1, had1, hdi, hsi, hdx⟩ := midWalk hpre hP.mid hm1 hwf wC_ok hP.hv hP.addr
  refine Eventually.mono (update_step (p := adr m) hup hpre hpc1.1 hpc1.2 hM1 hv1 had1 (hdi.trans (eval_ptr rfl 24))
    (hsi.trans ((eval_ptr rfl 8).trans (fr_off m 8))) hdx (by decide)
    ((hpre.fMap.shift (by omega)).of_kept hM1.kept) (by unfold adr; rw [toNat_add_ofNat _ _ (by omega)]; omega)
    (by unfold Apart hsh adr; rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]; omega)
    (by unfold Apart adr; rw [toNat_add_ofNat _ _ (by omega)]; omega)) fun st2 h => by rw [had1] at h; exact h

/-- Back from `memcpy`: RSP 8 above the calls' return address, the saves, the frame, DF. -/
structure End (m : MachineData) (d : MachineData) : Prop where
  rsp : rspOf d = Fr m + BitVec.ofNat 64 8
  rbp : d.regs.get64 .rbp = m.regs.get64 .rbp
  r13 : d.regs.get64 .r13 = m.regs.get64 .r13
  s368 : word d.dmem (Fr m + BitVec.ofNat 64 368) = m.regs.get64 .rbx
  s376 : word d.dmem (Fr m + BitVec.ofNat 64 376) = m.regs.get64 .r12
  s384 : word d.dmem (Fr m + BitVec.ofNat 64 384) = m.regs.get64 .r14
  s392 : word d.dmem (Fr m + BitVec.ofNat 64 392) = m.regs.get64 .r15
  frame : SameOutside m.dmem d.dmem (fun p => InRange (outOf m) 344 p ∨ InRange (F m) 880 p)
  kept : Kept m.dmem d.dmem
  df : d.df = m.df

/-- **The hasher copied out** (`memcpy`). -/
theorem stepD {k : Nat} (hp : Placed code k) (hmc : Spec (Labels.label "memcpy") Memcpy.Pre Memcpy.Post)
    {m : MachineData} (hpre : Pre m) {S : KeccakState} {bs : List UInt8} {st : MachineState} (hP : Pt k m 33 S bs st) :
    Eventually (step1 Host.exe) (fun st' => st'.pc = Host.addrOf (k + 37) ∧ End m st'.data ∧
      HasherVal st'.data.dmem (outOf m) S bs ∧ st'.data.regs.get64 .rax = outOf m) st := by
  obtain ⟨f0, fr, frN⟩ := geo hpre
  have hal := hpre.al
  have o0 := hpre.oNw
  have oF := hpre.oF
  unfold NoWrap at o0
  unfold Apart at oF
  let E := EM m st.data (Host.addrOf (k + 37)).toBitVec
  have hwf : E.WF := wf_EM hpre hP.mid.kept _
  refine walk_then hp wD hwf (by walk_ret) hP.pc (match_SM hP.mid) ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  obtain ⟨hM1, hv1, _, hdi, hsi, hdx⟩ := midWalk hpre hP.mid hm1 hwf wD_ok hP.hv hP.addr
  have hd1 : Memcpy.dst st1.data = outOf m := hdi.trans hP.mid.rbx
  have hs1 : Memcpy.src st1.data = hsh m := hsi.trans ((eval_ptr rfl 24).trans (fr_off m 24))
  have hn1 : Memcpy.len st1.data = 344 := by unfold Memcpy.len reg; rw [hdx]; rfl
  have hz1 : Memcpy.zone st1.data = F m + BitVec.ofNat 64 440 := by
    unfold Memcpy.zone
    rw [hM1.rsp, BitVec.add_zero]
    unfold Fr
    rw [show BitVec.ofNat 64 480 = BitVec.ofNat 64 440 + BitVec.ofNat 64 40 from rfl, ← BitVec.add_assoc,
      BitVec.add_sub_cancel]
  have hmh : Mapped st1.data.dmem (hsh m) 344 := (hpre.fMap.shift (by omega)).of_kept hM1.kept
  have hpreM : Memcpy.Pre st1.data := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> try simp only [hd1, hs1, hn1, hz1]
    · exact hpre.oMap.of_kept hM1.kept
    · exact hpre.oNw
    · exact hmh
    · exact hpre.fNw.shift (by omega) (by omega)
    · unfold Apart hsh; rw [toNat_add_ofNat _ _ (by omega)]; omega
    · exact (hpre.fMap.shift (by omega)).of_kept hM1.kept
    · exact hpre.fNw.shift (by omega) (by omega)
    · unfold Apart; rw [toNat_add_ofNat _ _ (by omega)]; omega
    · unfold Apart hsh; rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]; omega
    · rw [hM1.rsp, BitVec.add_zero, frN]; omega
    · exact hM1.df.trans hpre.df
  refine call_leaf (env := E) hpc1 hmc hpreM fun st2 hpc2 hsp2 hQ => .done _ ?_
  obtain ⟨hbytes, hrax, hf2, hsv2⟩ := hQ
  simp only [hd1, hs1, hn1, hz1] at hbytes hf2 hrax
  have hsl : ∀ o, 368 ≤ o → o + 8 ≤ 400 → word st2.data.dmem (Fr m + BitVec.ofNat 64 o) =
      word st1.data.dmem (Fr m + BitVec.ofNat 64 o) := fun o h1 h2 =>
    hf2.word fun i hi => by unfold Fr; rintro (h | h) <;> revert h <;> range_omega
  refine ⟨hpc2, ⟨by rw [hsp2, hM1.rsp, BitVec.add_zero], (hsv2.1 .rbp rfl).trans hM1.rbp,
    (hsv2.1 .r13 rfl).trans hM1.r13, (hsl 368 (by omega) (by omega)).trans hM1.s368,
    (hsl 376 (by omega) (by omega)).trans hM1.s376, (hsl 384 (by omega) (by omega)).trans hM1.s384,
    (hsl 392 (by omega) (by omega)).trans hM1.s392, (hM1.frame.trans hf2).mono fun p h => ?_,
    hM1.kept.trans hsv2.2.1, hsv2.2.2.trans hM1.df⟩,
    hv1.ofBytes hbytes hmh (hpre.oMap.of_kept (hM1.kept.trans hsv2.2.1)), hrax⟩
  rcases h with h | h | h
  · exact .inr h
  · exact .inl h
  · exact .inr (h.widen (by omega) (hpre.fNw.mono (by omega)) (by decide))

/-- **The end**: the saves popped. -/
theorem finish {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {S : KeccakState} {bs : List UInt8}
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + 37)) (hE : End m st.data)
    (hv : HasherVal st.data.dmem (outOf m) S bs) (hax : st.data.regs.get64 .rax = outOf m) :
    Eventually (step1 Host.exe) (fun st' => st'.pc = retOf m ∧ rspOf st'.data = rspOf m + 8#64 ∧
      HasherVal st'.data.dmem (outOf m) S bs ∧ st'.data.regs.get64 .rax = outOf m ∧
      SameOutside m.dmem st'.data.dmem (fun p => InRange (outOf m) 344 p ∨ InRange (F m) 880 p) ∧
      Saved m st'.data) st := by
  obtain ⟨f0, fr, frN⟩ := geo hpre
  have o0 := hpre.oNw
  have oF := hpre.oF
  unfold NoWrap at o0
  unfold Apart at oF
  let E := EM m st.data 0
  have hwf : E.WF := wf_EM hpre hE.kept _
  have hm : Match E SE st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hE.rsp.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
  have hok := wE_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hsp, hbx⟩, h12⟩, h14⟩, h15⟩, hbp⟩, h13⟩, hax'⟩, hmem⟩ := hok
  refine walk_then hp wE hwf (by walk_ret) hpc hm ⟨fun st' ⟨hm', _, hpc'⟩ => .done _ ?_, trivial⟩
  have hd : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf hmem
  have hL : ∀ o, o + 8 ≤ 408 → (Sym.load 0 o 8).eval E = word st.data.dmem (Fr m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq (r := 0) rfl (by unfold Fr; exact (hpre.fMap.shift (by omega)).of_kept hE.kept) ho
  refine ⟨?_, ?_, hd ▸ hv, (hm'.regs .rax _ hax').trans hax, hd ▸ hE.frame, fun r hr => ?_, hd ▸ hE.kept,
    hm'.df.trans hE.df⟩
  · have hpc0 : st'.pc = Int64.ofBitVec ((Sym.load 0 400 8).eval E) := hpc'
    rw [hpc0, hL 400 (by decide), hE.frame.word fun i hi => by unfold Fr; rintro (h | h) <;> revert h <;> range_omega,
      fr_add]
    rfl
  · refine (hm'.regs .rsp _ hsp).trans ((eval_ptr rfl 408).trans ?_)
    rw [← fr_add m, ← add_ofNat_add]
  · have hcases : r = .rbx ∨ r = .r12 ∨ r = .r13 ∨ r = .r14 ∨ r = .r15 ∨ r = .rbp := by
      cases r <;> simp_all [calleeSaved]
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (hm'.regs .rbx _ hbx).trans ((hL 368 (by decide)).trans hE.s368)
    · exact (hm'.regs .r12 _ h12).trans ((hL 376 (by decide)).trans hE.s376)
    · exact (hm'.regs .r13 _ h13).trans hE.r13
    · exact (hm'.regs .r14 _ h14).trans ((hL 384 (by decide)).trans hE.s384)
    · exact (hm'.regs .r15 _ h15).trans ((hL 392 (by decide)).trans hE.s392)
    · exact (hm'.regs .rbp _ hbp).trans hE.rbp

/-- **The contract**: placed anywhere, `hasher` returns `prefixed_hasher(pp, address(tw))`. -/
theorem spec {k : Nat} (hp : Placed code k) (hms : Spec (Labels.label "memset") Memset.Pre Memset.Post)
    (hup : Spec (Labels.label updL) HasherUpdate.Pre HasherUpdate.Post)
    (hmc : Spec (Labels.label "memcpy") Memcpy.Pre Memcpy.Post) : Spec (Host.addrOf k) Pre Post := by
  intro m hpre
  refine Eventually.bind (entry hp hms hpre) fun st1 h1 => ?_
  refine Eventually.bind (stepB hp hup hpre h1) fun st2 h2 => ?_
  refine Eventually.bind (stepC hp hup hpre h2) fun st3 h3 => ?_
  refine Eventually.bind (stepD hp hmc hpre h3) fun st4 ⟨hpc4, hE4, hv4, hax4⟩ => ?_
  exact Eventually.mono (finish hp hpre hpc4 hE4 hv4 hax4) fun st5 ⟨hpc5, hsp5, hv5, hax5, hf5, hsv5⟩ =>
    ⟨hpc5, hsp5, hv5, hax5, hf5, hsv5⟩

end

end

end X86.Pilot.HashHasher
