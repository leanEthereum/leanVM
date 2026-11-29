module

public import X86.Pilot.XmssTh
public import X86.Sym.Copy
public import X86.Code.F.Wots_message_digest
public meta import X86.Code.F.Wots_message_digest
public meta import X86.Sym

/-!
# Pilot: `lean_xmss::wots::message_digest`, the digest a WOTS key signs

`message_digest(pp, layer, e, randomizer, message) = truncate(hasher(pp, &tweak(TWEAK_MSG, layer_hi(layer, 0), e))
.update(message).update(randomizer).finalize())` (`crates/lean_xmss/src/wots.rs`): the tweak built on the stack,
`hash::hasher` (`X86.Pilot.HashHasher`), two `update`s, `finalize`, the digest's first 16 bytes out. The output at RDI,
the parameter at RSI, the layer in RDX, `e` in ECX, the randomizer (16 bytes) at R8, the message at R9 with its length
the first stack argument. The contract: the output is the first two lanes of Keccak-256 of `pp | address(tweak) |
message | randomizer` (`HasherModel.keccak256L`); two `update`s are one over the joined input (`updM_append`).
-/

namespace X86.Pilot.WotsMessageDigest

open X86.Sym X86.Model.Keccak X86.Code.F.Wots_message_digest
open X86.Pilot.KeccakF (rcL rcBytes rcBytes_length tbl)
open X86.Pilot.HasherModel
open X86.Pilot.HashFromState (xorBlock)
open X86.Pilot.XmssTh (hshL updL finL bytesOf_congr)

@[expose] public section

/-! ## Two `update`s are one -/

theorem laneL_drop (T : List UInt8) (n t j : Nat) : laneL (T.drop (136 * n)) t j = laneL T (n + t) j := by
  unfold laneL
  refine congrArg (fun l => BitVec.ofNat 64 (Nat.ofBytes l)) (List.map_congr_left fun u _ => ?_)
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop,
    show 136 * n + (136 * t + 8 * j + u) = 136 * (n + t) + 8 * j + u by omega]

theorem absorbL_drop (S : KeccakState) (T : List UInt8) (n : Nat) :
    ∀ t, absorbL (absorbL S T n) (T.drop (136 * n)) t = absorbL S T (n + t)
  | 0 => rfl
  | t + 1 => by
    show keccakF1600 (xorBlock (absorbL (absorbL S T n) (T.drop (136 * n)) t) (laneL (T.drop (136 * n)) t)) =
      keccakF1600 (xorBlock (absorbL S T (n + t)) (laneL T (n + t)))
    rw [absorbL_drop S T n t, show laneL (T.drop (136 * n)) t = laneL T (n + t) from funext fun j => laneL_drop T n t j]

theorem absorbL_prefix (S : KeccakState) (T D : List UInt8) :
    ∀ t, 136 * t ≤ T.length → absorbL S (T ++ D) t = absorbL S T t
  | 0, _ => rfl
  | t + 1, h => by
    show keccakF1600 (xorBlock (absorbL S (T ++ D) t) (laneL (T ++ D) t)) =
      keccakF1600 (xorBlock (absorbL S T t) (laneL T t))
    rw [absorbL_prefix S T D t (by omega)]
    refine congrArg keccakF1600 (xorBlock_congr fun j hj => ?_)
    unfold laneL
    refine congrArg (fun l => BitVec.ofNat 64 (Nat.ofBytes l)) (List.map_congr_left fun u hu => ?_)
    have hu' := List.mem_range.mp hu
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega)]

/-- `update(D1)` then `update(D2)` is `update(D1 ++ D2)`. -/
theorem updM_append (S : KeccakState) (bs D1 D2 : List UInt8) :
    updM (updM S bs D1).1 (updM S bs D1).2 D2 = updM S bs (D1 ++ D2) := by
  have hq := Nat.div_mul_le_self (bs ++ D1).length 136
  have hT : bs ++ (D1 ++ D2) = (bs ++ D1) ++ D2 := (List.append_assoc _ _ _).symm
  have h1 : (bs ++ D1).drop (136 * ((bs ++ D1).length / 136)) ++ D2 =
      ((bs ++ D1) ++ D2).drop (136 * ((bs ++ D1).length / 136)) :=
    (List.drop_append_of_le_length (by omega)).symm
  have hl : (((bs ++ D1) ++ D2).drop (136 * ((bs ++ D1).length / 136))).length / 136 =
      ((bs ++ D1) ++ D2).length / 136 - (bs ++ D1).length / 136 := by
    rw [List.length_drop, List.length_append]
    omega
  have hq2 : ((bs ++ D1) ++ D2).length / 136 = (bs ++ D1).length / 136 +
      (((bs ++ D1) ++ D2).length / 136 - (bs ++ D1).length / 136) := by
    rw [List.length_append]
    omega
  unfold updM
  dsimp only
  rw [h1, hl, hT, ← absorbL_prefix S (bs ++ D1) D2 _ (by omega), absorbL_drop, ← hq2, List.drop_drop,
    show 136 * ((bs ++ D1).length / 136) + 136 * (((bs ++ D1) ++ D2).length / 136 - (bs ++ D1).length / 136) =
      136 * (((bs ++ D1) ++ D2).length / 136) by omega]

/-- `update` reads only the stream `bs ++ D`. -/
theorem updM_nil (S : KeccakState) (bs D : List UInt8) : updM S bs D = updM S [] (bs ++ D) := by
  unfold updM
  rw [List.nil_append]

/-! ## The walks -/

/-- The frame from the calls' return address up (region 0): the tweak at 20, the digest at 32, the hasher at 64, the
saves from 408, the return address at 448, the message's length at 456. -/
def SA : SState := init [464] [(.rsp, .ptr 0 448)]
/-- Between calls: the frame, the hasher in R13. -/
def SM : SState := init [464] [(.rsp, .ptr 0 8), (.r13, .ptr 0 64)]
/-- Back from `finalize`: the output (region 0), the frame (region 1), the digest in R14. -/
def SF : SState := init [16, 464] [(.rbx, .ptr 0 0), (.r14, .ptr 1 32), (.rsp, .ptr 1 8)]

sym_walk wA := run code jumps [] 0 SA
sym_walk wB := run code jumps [] 20 SM
sym_walk wC := run code jumps [] 24 SM
sym_walk wD := run code jumps [] 28 SM
sym_walk wE := run code jumps [] 32 SF

/-- The tweak's `hi`, `layer << 23` in 32 bits. -/
def hiS : Sym := .bin .shl .W32 (.reg .rdx) (.lit 23)
/-- The tweak's `lo`, `e`. -/
def loS : Sym := .un .trunc .W32 (.reg .rcx)

theorem wA_ok : (wA.S0.reg .rdi == some (.ptr 0 64) && wA.S0.reg .rsi == some (.reg .rsi) &&
    wA.S0.reg .rdx == some (.ptr 0 20) && wA.S0.reg .rsp == some (.ptr 0 0) && wA.S0.reg .rbx == some (.reg .rdi) &&
    wA.S0.reg .r12 == some (.load 0 456 8) && wA.S0.reg .r13 == some (.ptr 0 64) &&
    wA.S0.reg .r14 == some (.reg .r8) && wA.S0.reg .r15 == some (.reg .r9) && wA.S0.reg .rbp == some (.reg .rbp) &&
    loadSym wA.S0.mem 0 408 8 == .reg .rbx && loadSym wA.S0.mem 0 416 8 == .reg .r12 &&
    loadSym wA.S0.mem 0 424 8 == .reg .r13 && loadSym wA.S0.mem 0 432 8 == .reg .r14 &&
    loadSym wA.S0.mem 0 440 8 == .reg .r15 &&
    (List.range 4).all (fun i => findWrite 0 (20 + i) wA.S0.mem == some (hiS, i)) &&
    (List.range 4).all (fun i => findWrite 0 (24 + i) wA.S0.mem == some (loS, i)) &&
    findWrite 0 28 wA.S0.mem == some (.lit 12, 0) && findWrite 0 29 wA.S0.mem == some (.lit 12, 1) &&
    writesWithin wA.S0 [(0, 0, 448)] && wA.S0.regions == [464]) = true := by decide +kernel

/-- A walk between calls: to the call with these arguments, the hasher in R13, the output in RBX. -/
def midOk (S : SState) (rdi rsi rdx : Sym) : Bool :=
  S.reg .rsp == some (.ptr 0 0) && S.reg .rbx == some (.reg .rbx) && S.reg .r13 == some (.ptr 0 64) &&
    S.reg .rdi == some rdi && S.reg .rsi == some rsi && S.reg .rdx == some rdx &&
    S.reg .rbp == some (.reg .rbp) && writesWithin S [(0, 0, 8)] && S.regions == [464]

/-- The message's and the randomizer's pointers and the length kept. -/
def argOk (S : SState) : Bool := [Reg64.r12, .r14, .r15].all fun q => S.reg q == some (.reg q)

theorem wB_ok : (midOk wB.S0 (.ptr 0 64) (.reg .r15) (.reg .r12) && argOk wB.S0) = true := by decide +kernel
theorem wC_ok : (midOk wC.S0 (.ptr 0 64) (.reg .r14) (.lit 16) && argOk wC.S0) = true := by decide +kernel
theorem wD_ok : (midOk wD.S0 (.ptr 0 32) (.ptr 0 64) (.reg .rdx) && wD.S0.reg .r14 == some (.ptr 0 32)) = true := by
  decide +kernel
theorem wE_ok : (wE.S0.reg .rsp == some (.ptr 1 456) && wE.S0.reg .rbx == some (.load 1 408 8) &&
    wE.S0.reg .r12 == some (.load 1 416 8) && wE.S0.reg .r13 == some (.load 1 424 8) &&
    wE.S0.reg .r14 == some (.load 1 432 8) && wE.S0.reg .r15 == some (.load 1 440 8) &&
    wE.S0.reg .rbp == some (.reg .rbp) && loadSym wE.S0.mem 0 0 8 == .load 1 32 8 &&
    loadSym wE.S0.mem 0 8 8 == .load 1 40 8 && writesWithin wE.S0 [(0, 0, 16)] && wE.S0.regions == [16, 464]) =
    true := by decide +kernel

/-! ## The model -/

def outOf (m : MachineData) : BitVec 64 := m.regs.get64 .rdi
def layerOf (m : MachineData) : BitVec 64 := m.regs.get64 .rdx
def eOf (m : MachineData) : BitVec 64 := m.regs.get64 .rcx
def rdOf (m : MachineData) : BitVec 64 := m.regs.get64 .r8
def msOf (m : MachineData) : BitVec 64 := m.regs.get64 .r9
/-- The stack the function and its callees use: 1328 bytes below the return address. -/
def F (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 1328
/-- The message's length, the first stack argument. -/
def mlOf (m : MachineData) : Nat := (word m.dmem (rspOf m + BitVec.ofNat 64 8)).toNat
/-- The frame from the calls' return address up. -/
def Fr (m : MachineData) : BitVec 64 := F m + BitVec.ofNat 64 880
def hsh (m : MachineData) : BitVec 64 := F m + BitVec.ofNat 64 944
def dg (m : MachineData) : BitVec 64 := F m + BitVec.ofNat 64 912

/-- `layer_hi(layer, 0)`: `layer as u32 * TOP`, `TOP = 2^23`, wrapping. -/
def layerHi (layer : BitVec 64) : BitVec 64 := BitVec.ofNat 64 ((layer.toNat % 2 ^ 32) * 2 ^ 23 % 2 ^ 32)

/-- `address(&tweak(TWEAK_MSG, hi, e))`: `e`'s bytes, `hi`'s first three, `TWEAK_MSG | 0 << 5`, eight zeros. -/
def addrMsg (hi e : BitVec 64) : List UInt8 :=
  [byteOf e 0, byteOf e 1, byteOf e 2, byteOf e 3, byteOf hi 0, byteOf hi 1, byteOf hi 2, 12, 0, 0, 0, 0, 0, 0, 0, 0]

/-- The hash input `pp | address(tweak) | message | randomizer`. -/
def inp (m : MachineData) : List UInt8 :=
  HashHasher.ppB m ++ addrMsg (layerHi (layerOf m)) (eOf m) ++ bytesOf m.dmem (msOf m) (mlOf m) ++
    bytesOf m.dmem (rdOf m) 16

theorem hi_eq (x : BitVec 64) : BinOp.apply .shl .W32 x (BitVec.ofNat 64 23) = layerHi x := by
  apply BitVec.eq_of_toNat_eq
  rw [show BinOp.apply .shl .W32 x (BitVec.ofNat 64 23) =
      ext .W32 (low .W32 x <<< shiftCount .W32 (BitVec.ofNat 64 23)) from rfl,
    show shiftCount .W32 (BitVec.ofNat 64 23) = 23 from rfl]
  simp only [ext, low, layerHi, BitVec.toNat_setWidth, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Width.bits,
    Nat.shiftLeft_eq]

theorem lo_byte (x : BitVec 64) {j : Nat} (hj : j < 4) : byteOf (UnOp.apply .trunc .W32 x) j = byteOf x j := by
  apply byteOf_congr
  intro i hi
  simp only [UnOp.apply, ext, low, BitVec.getLsbD_setWidth]
  simp [Width.bits, show 8 * j + i < 32 by omega, show 8 * j + i < 64 by omega]

section
variable [Host]

/-- The precondition: the output, the parameter, the randomizer, the message and the stack (with the message's length
above the return address) data memory, each apart from the stack, the inputs' ends addresses; the stack aligned and DF
clear, as at a call; the round constants, apart from the stack. -/
structure Pre (m : MachineData) : Prop where
  sp : 1328 ≤ (rspOf m).toNat
  fMap : Mapped m.dmem (F m) 1344
  fNw : NoWrap (F m) 1344
  al : (rspOf m).toNat % 16 = 8
  df : m.df = false
  oMap : Mapped m.dmem (outOf m) 16
  oNw : NoWrap (outOf m) 16
  oF : Apart (outOf m) 16 (F m) 1344
  pMap : Mapped m.dmem (HashHasher.ppOf m) 16
  pLt : (HashHasher.ppOf m).toNat + 16 < 2 ^ 64
  pF : Apart (HashHasher.ppOf m) 16 (F m) 1344
  rMap : Mapped m.dmem (rdOf m) 16
  rLt : (rdOf m).toNat + 16 < 2 ^ 64
  rF : Apart (rdOf m) 16 (F m) 1344
  mMap : Mapped m.dmem (msOf m) (mlOf m)
  mLt : (msOf m).toNat + mlOf m < 2 ^ 64
  mF : Apart (msOf m) (mlOf m) (F m) 1344
  rcAt : BytesAt m.dmem (tbl rcL) rcBytes
  rcNw : NoWrap (tbl rcL) 192
  rcF : Apart (tbl rcL) 192 (F m) 1344

/-- The postcondition: the output the first two lanes of Keccak-256 of `pp | address(tweak) | message | randomizer`
(its first 16 bytes); every other byte as it was but the stack; the callee-saved registers kept. -/
def Post (m m' : MachineData) : Prop :=
  word m'.dmem (outOf m) = (lane (keccak256L (inp m)) 0).toBitVec ∧
    word m'.dmem (outOf m + BitVec.ofNat 64 8) = (lane (keccak256L (inp m)) 1).toBitVec ∧
    SameOutside m.dmem m'.dmem (fun p => InRange (outOf m) 16 p ∨ InRange (F m) 1328 p) ∧ Saved m m'

structure Geo (m : MachineData) : Prop where
  f0 : (F m).toNat + 1344 ≤ 2 ^ 64
  fr : (F m).toNat + 1328 = (rspOf m).toNat
  frN : (Fr m).toNat = (F m).toNat + 880

theorem geo {m : MachineData} (hpre : Pre m) : Geo m := by
  have hs := hpre.sp
  have f0 := hpre.fNw
  unfold NoWrap at f0
  have hF : (F m).toNat + 1328 = (rspOf m).toNat := by
    unfold F
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  exact ⟨f0, hF, by unfold Fr; rw [toNat_add_ofNat _ _ (by omega)]⟩

omit [Host] in
theorem fr_off (m : MachineData) (o : Nat) : Fr m + BitVec.ofNat 64 o = F m + BitVec.ofNat 64 (880 + o) := by
  unfold Fr
  rw [← add_ofNat_add]

omit [Host] in
theorem fr_add (m : MachineData) : Fr m + BitVec.ofNat 64 448 = rspOf m := by
  rw [fr_off]
  exact BitVec.sub_add_cancel _ _

/-- Between calls: RSP `o` above the calls' return address, the output in RBX, the hasher in R13, the saves, the
frame, RBP, DF. -/
structure Mid (m : MachineData) (o : Nat) (d : MachineData) : Prop where
  rsp : rspOf d = Fr m + BitVec.ofNat 64 o
  rbx : d.regs.get64 .rbx = outOf m
  r13 : d.regs.get64 .r13 = Fr m + BitVec.ofNat 64 64
  s408 : word d.dmem (Fr m + BitVec.ofNat 64 408) = m.regs.get64 .rbx
  s416 : word d.dmem (Fr m + BitVec.ofNat 64 416) = m.regs.get64 .r12
  s424 : word d.dmem (Fr m + BitVec.ofNat 64 424) = m.regs.get64 .r13
  s432 : word d.dmem (Fr m + BitVec.ofNat 64 432) = m.regs.get64 .r14
  s440 : word d.dmem (Fr m + BitVec.ofNat 64 440) = m.regs.get64 .r15
  rbp : d.regs.get64 .rbp = m.regs.get64 .rbp
  frame : SameOutside m.dmem d.dmem (InRange (F m) 1328)
  kept : Kept m.dmem d.dmem
  df : d.df = m.df

/-- The message's and the randomizer's pointers and the length in the callee-saved registers. -/
structure Args (m : MachineData) (d : MachineData) : Prop where
  r12 : d.regs.get64 .r12 = word m.dmem (rspOf m + BitVec.ofNat 64 8)
  r14 : d.regs.get64 .r14 = rdOf m
  r15 : d.regs.get64 .r15 = msOf m

omit [Host] in
theorem Args.of_saved {m d d' : MachineData} (h : Args m d) (hsv : Saved d d') : Args m d' :=
  ⟨(hsv.1 .r12 rfl).trans h.r12, (hsv.1 .r14 rfl).trans h.r14, (hsv.1 .r15 rfl).trans h.r15⟩

theorem mid_ret {m : MachineData} (hpre : Pre m) {d d' : MachineData} (hM : Mid m 0 d) (hsv : Saved d d')
    (hsp : rspOf d' = rspOf d + 8#64) {R : BitVec 64 → Prop} (hf : SameOutside d.dmem d'.dmem R)
    (hR : ∀ p, R p → InRange (F m) 1288 p) : Mid m 8 d' := by
  obtain ⟨f0, _, frN⟩ := geo hpre
  refine ⟨by rw [hsp, hM.rsp, BitVec.add_zero], (hsv.1 .rbx rfl).trans hM.rbx, (hsv.1 .r13 rfl).trans hM.r13,
    (hf.word fun i hi h => ?_).trans hM.s408, (hf.word fun i hi h => ?_).trans hM.s416,
    (hf.word fun i hi h => ?_).trans hM.s424, (hf.word fun i hi h => ?_).trans hM.s432,
    (hf.word fun i hi h => ?_).trans hM.s440, (hsv.1 .rbp rfl).trans hM.rbp,
    (hM.frame.trans hf).mono fun p h => h.elim id fun h => (hR p h).mono (by omega), hM.kept.trans hsv.2.1,
    hsv.2.2.trans hM.df⟩ <;>
  · have := hR _ h
    revert this
    range_omega

abbrev EM (m d : MachineData) (ret : BitVec 64) : Env := Env.ofMachine d [(Fr m, 464)] (fun _ => 0) ret

theorem wf_EM {m d : MachineData} (hpre : Pre m) (hk : Kept m.dmem d.dmem) (ret : BitVec 64) : (EM m d ret).WF := by
  obtain ⟨f0, _, frN⟩ := geo hpre
  exact Env.wf_of ⟨⟨by unfold Fr; exact (hpre.fMap.shift (by omega)).of_kept hk, by
    unfold Fr; exact hpre.fNw.shift (by omega) (by omega)⟩, trivial⟩ (by simp)

theorem match_SM {m d : MachineData} {ret : BitVec 64} (hM : Mid m 8 d) : Match (EM m d ret) SM d :=
  match_ofMachine ⟨rfl, trivial⟩ ⟨hM.rsp.trans (eval_ptr rfl 8).symm, hM.r13.trans (eval_ptr rfl 64).symm, trivial⟩
    trivial trivial trivial

theorem midWalk {m : MachineData} (hpre : Pre m) {d : MachineData} (hM : Mid m 8 d) {ret : BitVec 64} {S : SState}
    {st : MachineState} (hm : Match (EM m d ret) S st.data) (hwf : (EM m d ret).WF)
    (hsp : S.reg .rsp = some (.ptr 0 0)) (hbx : S.reg .rbx = some (.reg .rbx)) (h13 : S.reg .r13 = some (.ptr 0 64))
    (hbp : S.reg .rbp = some (.reg .rbp)) (hww : writesWithin S [(0, 0, 8)] = true) : Mid m 0 st.data := by
  obtain ⟨f0, _, frN⟩ := geo hpre
  have hf : SameOutside d.dmem st.data.dmem (InRange (Fr m + BitVec.ofNat 64 0) (8 - 0)) :=
    hm.sameOutside_range hwf hww (r := 0) (sz := 464) (lo := 0) (hi := 8) rfl
      (by unfold NoWrap; omega) (by decide)
  simp only [BitVec.add_zero, Nat.sub_zero] at hf
  refine ⟨(hm.regs .rsp _ hsp).trans (eval_ptr rfl 0), (hm.regs .rbx _ hbx).trans hM.rbx,
    (hm.regs .r13 _ h13).trans (eval_ptr rfl 64), (hf.word fun i hi => ?_).trans hM.s408,
    (hf.word fun i hi => ?_).trans hM.s416, (hf.word fun i hi => ?_).trans hM.s424,
    (hf.word fun i hi => ?_).trans hM.s432, (hf.word fun i hi => ?_).trans hM.s440,
    (hm.regs .rbp _ hbp).trans hM.rbp, (hM.frame.trans hf).mono fun p h => h.elim id fun h => ?_,
    hM.kept.trans (hm.kept hwf), hm.df.trans hM.df⟩
  all_goals try range_omega
  unfold Fr at h
  exact h.widen (by omega) (hpre.fNw.mono (by omega)) (by decide)

/-- **`hash::hasher`** with the tweak on the stack. -/
theorem hasher_step {k : Nat} (hhs : Spec (Labels.label hshL) HashHasher.Pre HashHasher.Post) {m : MachineData}
    (hpre : Pre m) {st : MachineState} (hpc : st.pc = Labels.label hshL)
    (hret : retOf st.data = Host.addrOf (k + 20)) (hM : Mid m 0 st.data)
    (hdi : st.data.regs.get64 .rdi = Fr m + BitVec.ofNat 64 64)
    (hsi : st.data.regs.get64 .rsi = HashHasher.ppOf m) (hdx : st.data.regs.get64 .rdx = Fr m + BitVec.ofNat 64 20) :
    Eventually (step1 Host.exe) (fun st' => st'.pc = Host.addrOf (k + 20) ∧ Mid m 8 st'.data ∧
      Saved st.data st'.data ∧
      HasherVal st'.data.dmem (hsh m) (HashHasher.hval st.data).1 (HashHasher.hval st.data).2) st := by
  obtain ⟨f0, fr, frN⟩ := geo hpre
  have hal := hpre.al
  have p0 := hpre.pLt; have r0 := hpre.rcNw
  have pF := hpre.pF; have rF := hpre.rcF
  unfold NoWrap at r0
  unfold Apart at pF rF
  have hs : HashHasher.outOf st.data = hsh m := hdi.trans (fr_off m 64)
  have hFh : HashHasher.F st.data = F m := by
    unfold HashHasher.F
    rw [hM.rsp, BitVec.add_zero]
    unfold Fr
    exact BitVec.add_sub_cancel _ _
  have hpp : HashHasher.ppOf st.data = HashHasher.ppOf m := hsi
  have htw : HashHasher.twOf st.data = F m + BitVec.ofNat 64 900 := hdx.trans (fr_off m 20)
  have hpreH : HashHasher.Pre st.data := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hpre.rcNw, ?_⟩ <;>
      try simp only [hs, hFh, hpp, htw]
    · rw [hM.rsp, BitVec.add_zero, frN]; omega
    · exact (hpre.fMap.mono (by omega)).of_kept hM.kept
    · exact hpre.fNw.mono (by omega)
    · rw [hM.rsp, BitVec.add_zero, frN]; omega
    · exact hM.df.trans hpre.df
    · exact (hpre.fMap.shift (by omega)).of_kept hM.kept
    · exact hpre.fNw.shift (by omega) (by omega)
    · unfold Apart hsh; rw [toNat_add_ofNat _ _ (by omega)]; omega
    · exact hpre.pMap.of_kept hM.kept
    · exact hpre.pLt
    · unfold Apart; omega
    · exact (hpre.fMap.shift (by omega)).of_kept hM.kept
    · exact hpre.fNw.shift (by omega) (by omega)
    · unfold Apart; rw [toNat_add_ofNat _ _ (by omega)]; omega
    · exact hpre.rcAt.of_sameOutside hM.frame fun i hi => by rw [rcBytes_length] at hi; range_omega
    · unfold Apart; omega
  refine call_leaf (env := EM m st.data 0) ⟨hpc, hret⟩ hhs hpreH fun st2 hpc2 hsp2 hQ => .done _ ?_
  obtain ⟨hv2, _, hf2, hsv2⟩ := hQ
  simp only [hs, hFh] at hv2 hf2
  refine ⟨hpc2, mid_ret hpre hM hsv2 hsp2 hf2 fun q h => ?_, hsv2, hv2⟩
  rcases h with h | h
  · unfold hsh at h
    exact h.widen (by omega) (hpre.fNw.mono (by omega)) (by decide)
  · exact h.mono (by omega)

/-- **`Hasher::update`** with `L` bytes at `p`. -/
theorem update_step {k i : Nat} (hup : Spec (Labels.label updL) HasherUpdate.Pre HasherUpdate.Post)
    {m : MachineData} (hpre : Pre m) {st : MachineState} (hpc : st.pc = Labels.label updL)
    (hret : retOf st.data = Host.addrOf (k + i)) (hM : Mid m 0 st.data) {S : KeccakState} {bs : List UInt8}
    (hv : HasherVal st.data.dmem (hsh m) S bs) {p : BitVec 64} {L : Nat}
    (hdi : st.data.regs.get64 .rdi = Fr m + BitVec.ofNat 64 64) (hsi : st.data.regs.get64 .rsi = p)
    (hdx : st.data.regs.get64 .rdx = BitVec.ofNat 64 L) (hL : L < 2 ^ 64) (hpm : Mapped m.dmem p L)
    (hpLt : p.toNat + L < 2 ^ 64) (hpF : Apart p L (F m) 1344) :
    Eventually (step1 Host.exe) (fun st' => st'.pc = Host.addrOf (k + i) ∧ Mid m 8 st'.data ∧
      Saved st.data st'.data ∧ HasherVal st'.data.dmem (hsh m) (updM S bs (bytesOf m.dmem p L)).1
        (updM S bs (bytesOf m.dmem p L)).2) st := by
  obtain ⟨f0, fr, frN⟩ := geo hpre
  have hal := hpre.al
  have r0 := hpre.rcNw
  have rF := hpre.rcF
  have pF := hpF
  unfold NoWrap at r0
  unfold Apart at rF pF
  have hs : HasherUpdate.selfOf st.data = hsh m := hdi.trans (fr_off m 64)
  have hd : HasherUpdate.dataOf st.data = p := hsi
  have hn : HasherUpdate.lenOf st.data = L := by
    unfold HasherUpdate.lenOf
    rw [hdx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hL]
  have hFu : HasherUpdate.F st.data = F m + BitVec.ofNat 64 400 := by
    unfold HasherUpdate.F
    rw [hM.rsp, BitVec.add_zero]
    unfold Fr
    rw [show BitVec.ofNat 64 880 = BitVec.ofNat 64 400 + BitVec.ofNat 64 480 from rfl, ← BitVec.add_assoc,
      BitVec.add_sub_cancel]
  have hlen := hv.len
  have hpreU : HasherUpdate.Pre st.data := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hpre.rcNw, ?_, ?_⟩ <;>
      try simp only [hs, hd, hn, hFu]
    · unfold HasherUpdate.nOf
      rw [hs, hv.blen, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      exact hlen
    · exact (hpre.fMap.shift (by omega)).of_kept hM.kept
    · exact hpre.fNw.shift (by omega) (by omega)
    · exact hpm.of_kept hM.kept
    · unfold NoWrap; omega
    · exact hpLt
    · rw [hM.rsp, BitVec.add_zero, frN]; omega
    · exact (hpre.fMap.shift (by omega)).of_kept hM.kept
    · exact hpre.fNw.shift (by omega) (by omega)
    · rw [hM.rsp, BitVec.add_zero, frN]; omega
    · exact hM.df.trans hpre.df
    · unfold Apart hsh; rw [toNat_add_ofNat _ _ (by omega)]; omega
    · unfold Apart hsh; rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]; omega
    · unfold Apart; rw [toNat_add_ofNat _ _ (by omega)]; omega
    · exact hpre.rcAt.of_sameOutside hM.frame fun i hi => by rw [rcBytes_length] at hi; range_omega
    · unfold Apart hsh; rw [toNat_add_ofNat _ _ (by omega)]; omega
    · unfold Apart; rw [toNat_add_ofNat _ _ (by omega)]; omega
  refine call_leaf (env := EM m st.data 0) ⟨hpc, hret⟩ hup hpreU fun st2 hpc2 hsp2 hQ => .done _ ?_
  have hv2 := update_val (hs ▸ hv) hQ
  obtain ⟨_, _, _, _, hf2, hsv2⟩ := hQ
  simp only [hs, hFu] at hf2
  have hdb : dataB st.data = bytesOf m.dmem p L := by
    unfold dataB
    rw [hd, hn]
    exact bytesOf_congr hM.frame fun j hj => by range_omega
  rw [hs, hdb] at hv2
  refine ⟨hpc2, mid_ret hpre hM hsv2 hsp2 hf2 fun q h => ?_, hsv2, hv2⟩
  rcases h with h | h
  · unfold hsh at h
    exact h.widen (by omega) (hpre.fNw.mono (by omega)) (by decide)
  · exact h.widen (by omega) (hpre.fNw.mono (by omega)) (by decide)

/-- **`Hasher::finalize`** into the digest on the stack. -/
theorem finalize_step {k : Nat} (hfin : Spec (Labels.label finL) Finalize.Pre Finalize.Post) {m : MachineData}
    (hpre : Pre m) {st : MachineState} (hpc : st.pc = Labels.label finL)
    (hret : retOf st.data = Host.addrOf (k + 32)) (hM : Mid m 0 st.data) {S : KeccakState} {bs : List UInt8}
    (hv : HasherVal st.data.dmem (hsh m) S bs) (hdi : st.data.regs.get64 .rdi = Fr m + BitVec.ofNat 64 32)
    (hsi : st.data.regs.get64 .rsi = Fr m + BitVec.ofNat 64 64) :
    Eventually (step1 Host.exe) (fun st' => st'.pc = Host.addrOf (k + 32) ∧ Mid m 8 st'.data ∧
      Saved st.data st'.data ∧
      ∀ j < 4, word st'.data.dmem (dg m + BitVec.ofNat 64 (8 * j)) = (lane (finM S bs) j).toBitVec) st := by
  obtain ⟨f0, fr, frN⟩ := geo hpre
  have hal := hpre.al
  have r0 := hpre.rcNw
  have rF := hpre.rcF
  unfold NoWrap at r0
  unfold Apart at rF
  have hs : Finalize.selfOf st.data = hsh m := hsi.trans (fr_off m 64)
  have ho : Finalize.outOf st.data = dg m := hdi.trans (fr_off m 32)
  have hFf : Finalize.F st.data = F m + BitVec.ofNat 64 224 := by
    unfold Finalize.F
    rw [hM.rsp, BitVec.add_zero]
    unfold Fr
    rw [show BitVec.ofNat 64 880 = BitVec.ofNat 64 224 + BitVec.ofNat 64 656 from rfl, ← BitVec.add_assoc,
      BitVec.add_sub_cancel]
  have hlen := hv.len
  have hpreF : Finalize.Pre st.data := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hpre.rcNw, ?_⟩ <;>
      try simp only [hs, ho, hFf]
    · unfold Finalize.nOf
      rw [hs, hv.blen, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      exact hlen
    · exact (hpre.fMap.shift (by omega)).of_kept hM.kept
    · exact hpre.fNw.shift (by omega) (by omega)
    · exact (hpre.fMap.shift (by omega)).of_kept hM.kept
    · exact hpre.fNw.shift (by omega) (by omega)
    · rw [hM.rsp, BitVec.add_zero, frN]; omega
    · exact (hpre.fMap.shift (by omega)).of_kept hM.kept
    · exact hpre.fNw.shift (by omega) (by omega)
    · rw [hM.rsp, BitVec.add_zero, frN]; omega
    · exact hM.df.trans hpre.df
    · unfold Apart hsh dg; rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]; omega
    · unfold Apart hsh; rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]; omega
    · unfold Apart dg; rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]; omega
    · exact hpre.rcAt.of_sameOutside hM.frame fun i hi => by rw [rcBytes_length] at hi; range_omega
    · unfold Apart; rw [toNat_add_ofNat _ _ (by omega)]; omega
  refine call_leaf (env := EM m st.data 0) ⟨hpc, hret⟩ hfin hpreF fun st2 hpc2 hsp2 hQ => .done _ ?_
  have hd2 := finalize_val (hs ▸ hv) hQ
  obtain ⟨_, hf2, hsv2⟩ := hQ
  simp only [ho, hFf] at hf2
  rw [ho] at hd2
  refine ⟨hpc2, mid_ret hpre hM hsv2 hsp2 hf2 fun q h => ?_, hsv2, hd2⟩
  rcases h with h | h
  · unfold dg at h
    exact h.widen (by omega) (hpre.fNw.mono (by omega)) (by decide)
  · exact h.widen (by omega) (hpre.fNw.mono (by omega)) (by decide)

/-- A point between calls, at directive `i`: the hasher `(S, bs)`. -/
structure Pt (k : Nat) (m : MachineData) (i : Nat) (S : KeccakState) (bs : List UInt8) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + i)
  mid : Mid m 8 st.data
  args : Args m st.data
  hv : HasherVal st.data.dmem (hsh m) S bs

/-- **A walk to `update`, and the call**. -/
theorem updWalk {k i0 i1 : Nat} (hp : Placed code k)
    (hup : Spec (Labels.label updL) HasherUpdate.Pre HasherUpdate.Post) {m : MachineData} (hpre : Pre m)
    {lf : Leaf} (hw : run code jumps [] i0 SM = some [lf]) (hstop : lf.stop = .call updL i1) {rsiS rdxS : Sym}
    (hok : (midOk lf.S (.ptr 0 64) rsiS rdxS && argOk lf.S) = true) {p : BitVec 64} {L : Nat}
    {S : KeccakState} {bs : List UInt8} {st : MachineState} (hP : Pt k m i0 S bs st)
    (hrsi : rsiS.eval (EM m st.data (Host.addrOf (k + i1)).toBitVec) = p)
    (hrdx : rdxS.eval (EM m st.data (Host.addrOf (k + i1)).toBitVec) = BitVec.ofNat 64 L) (hL : L < 2 ^ 64)
    (hpm : Mapped m.dmem p L) (hpLt : p.toNat + L < 2 ^ 64) (hpF : Apart p L (F m) 1344) :
    Eventually (step1 Host.exe) (Pt k m i1 (updM S bs (bytesOf m.dmem p L)).1 (updM S bs (bytesOf m.dmem p L)).2) st := by
  let E := EM m st.data (Host.addrOf (k + i1)).toBitVec
  have hwf : E.WF := wf_EM hpre hP.mid.kept _
  simp only [midOk, argOk, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hsp, hbx⟩, h13⟩, hdi⟩, hsi⟩, hdx⟩, hbp⟩, hww⟩, _⟩, h12, h14, h15⟩ := hok
  refine walk_then hp hw hwf ⟨show Stop.RetOk E k lf.stop by rw [hstop]; rfl, trivial⟩ hP.pc (match_SM hP.mid)
    ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  rw [hstop] at hpc1
  have hM1 := midWalk hpre hP.mid hm1 hwf hsp hbx h13 hbp hww
  have hA1 : Args m st1.data := ⟨(hm1.regs .r12 _ h12).trans hP.args.r12, (hm1.regs .r14 _ h14).trans hP.args.r14,
    (hm1.regs .r15 _ h15).trans hP.args.r15⟩
  have hv1 : HasherVal st1.data.dmem (hsh m) S bs := hP.hv.congr (hm1.sameOutside_range hwf hww (r := 0) (sz := 464)
      (lo := 0) (hi := 8) rfl (by obtain ⟨f0, _, frN⟩ := geo hpre; unfold NoWrap; omega) (by decide))
    fun j hj => by obtain ⟨f0, _, frN⟩ := geo hpre; unfold hsh; range_omega
  refine Eventually.mono (update_step hup hpre hpc1.1 hpc1.2 hM1 hv1 ((hm1.regs .rdi _ hdi).trans (eval_ptr rfl 64))
    ((hm1.regs .rsi _ hsi).trans hrsi) ((hm1.regs .rdx _ hdx).trans hrdx) hL hpm hpLt hpF)
    fun st2 ⟨hpc2, hM2, hsv2, hv2⟩ => ⟨hpc2, hM2, hA1.of_saved hsv2, hv2⟩

/-- The tweak's bytes the entry writes, as `address` reads them. -/
theorem addr_eq {k : Nat} {m : MachineData} {E : Env} (hE : E = EM m m (Host.addrOf (k + 20)).toBitVec) {st1 : MachineState}
    (hm1 : Match E wA.S0 st1.data) (hdx1 : HashHasher.twOf st1.data = Fr m + BitVec.ofNat 64 20)
    (h20 : ∀ i < 4, findWrite 0 (20 + i) wA.S0.mem = some (hiS, i))
    (h24 : ∀ i < 4, findWrite 0 (24 + i) wA.S0.mem = some (loS, i))
    (h28 : findWrite 0 28 wA.S0.mem = some (.lit 12, 0)) (h29 : findWrite 0 29 wA.S0.mem = some (.lit 12, 1)) :
    HashHasher.addrB st1.data = addrMsg (layerHi (layerOf m)) (eOf m) := by
  subst hE
  have hb : ∀ i, i < 10 → HashHasher.twB st1.data i =
      (memByte (EM m m (Host.addrOf (k + 20)).toBitVec) wA.S0.mem 0 (Fr m) (20 + i)).getD 0 := by
    intro i hi
    unfold HashHasher.twB
    rw [hdx1, ← add_ofNat_add, hm1.mem 0 (Fr m) 464 rfl (20 + i) (by omega)]
  have hhi : ∀ i < 4, HashHasher.twB st1.data i = byteOf (layerHi (layerOf m)) i := by
    intro i hi
    rw [hb i (by omega)]
    unfold memByte
    rw [h20 i hi]
    show byteOf (BinOp.apply .shl .W32 (m.regs.get64 .rdx) (BitVec.ofNat 64 23)) i = _
    rw [hi_eq]
    rfl
  have hlo : ∀ i < 4, HashHasher.twB st1.data (4 + i) = byteOf (eOf m) i := by
    intro i hi
    rw [hb (4 + i) (by omega)]
    unfold memByte
    rw [show 20 + (4 + i) = 24 + i by omega, h24 i hi]
    show byteOf (UnOp.apply .trunc .W32 (m.regs.get64 .rcx)) i = _
    rw [lo_byte _ hi]
    rfl
  have h8 : HashHasher.twB st1.data 8 = 12 := by
    rw [hb 8 (by decide)]
    unfold memByte
    rw [h28]
    simp [Sym.eval, byteOf]
  have h9 : HashHasher.twB st1.data 9 = 0 := by
    rw [hb 9 (by decide)]
    unfold memByte
    rw [h29]
    simp [Sym.eval, byteOf]
  unfold HashHasher.addrB addrMsg
  rw [hhi 0 (by decide), hhi 1 (by decide), hhi 2 (by decide), hlo 0 (by decide), hlo 1 (by decide),
    hlo 2 (by decide), hlo 3 (by decide), h8, h9]
  rfl

/-- **The entry**: the tweak and the saves on the stack, `hash::hasher`'s hasher. -/
theorem entry {k : Nat} (hp : Placed code k) (hhs : Spec (Labels.label hshL) HashHasher.Pre HashHasher.Post)
    {m : MachineData} (hpre : Pre m) :
    Eventually (step1 Host.exe) (Pt k m 20 zeroState (HashHasher.ppB m ++ addrMsg (layerHi (layerOf m)) (eOf m)))
      ⟨m, Host.addrOf k⟩ := by
  obtain ⟨f0, fr, frN⟩ := geo hpre
  have pF := hpre.pF
  unfold Apart at pF
  let E := EM m m (Host.addrOf (k + 20)).toBitVec
  have hwf : E.WF := wf_EM hpre (Kept.refl _) _
  have hm : Match E SA m :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨((eval_ptr rfl 448).trans (fr_add m)).symm, trivial⟩ trivial trivial trivial
  have hok := wA_ok
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hdi, hsi⟩, hdx⟩, hsp⟩, hbx⟩, h12⟩, h13⟩, h14⟩, h15⟩, hbp⟩, s408⟩, s416⟩, s424⟩,
    s432⟩, s440⟩, h20⟩, h24⟩, h28⟩, h29⟩, hww⟩, hr⟩ := hok
  refine walk_then hp wA hwf (by walk_ret) rfl hm ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  have hf : SameOutside m.dmem st1.data.dmem (InRange (Fr m + BitVec.ofNat 64 0) (448 - 0)) :=
    hm1.sameOutside_range hwf hww (r := 0) (sz := 464) (lo := 0) (hi := 448) rfl (by unfold NoWrap; omega)
      (by decide)
  simp only [BitVec.add_zero, Nat.sub_zero] at hf
  have hw : ∀ o, o + 8 ≤ 464 → word st1.data.dmem (Fr m + BitVec.ofNat 64 o) = (loadSym wA.S0.mem 0 o 8).eval E :=
    fun o ho => hm1.word hwf (r := 0) (sz := 464) (by rw [hr]; rfl) rfl ho
  have hM : Mid m 0 st1.data := ⟨(hm1.regs .rsp _ hsp).trans (eval_ptr rfl 0), hm1.regs .rbx _ hbx,
    (hm1.regs .r13 _ h13).trans (eval_ptr rfl 64), by rw [hw 408 (by decide), s408]; rfl,
    by rw [hw 416 (by decide), s416]; rfl, by rw [hw 424 (by decide), s424]; rfl,
    by rw [hw 432 (by decide), s432]; rfl, by rw [hw 440 (by decide), s440]; rfl, hm1.regs .rbp _ hbp,
    hf.mono fun p h => by
      unfold Fr at h
      exact h.widen (by omega) (hpre.fNw.mono (by omega)) (by decide), hm1.kept hwf, hm1.df⟩
  have hmF0 : Mapped m.dmem (Fr m) 464 := by unfold Fr; exact hpre.fMap.shift (by omega)
  have h456 : Fr m + BitVec.ofNat 64 456 = rspOf m + BitVec.ofNat 64 8 := by
    rw [show (456 : Nat) = 448 + 8 from rfl, add_ofNat_add, fr_add]
  have hA : Args m st1.data := ⟨(hm1.regs .r12 _ h12).trans ((load_eq (r := 0) rfl hmF0 (by decide)).trans
    (by rw [h456])), hm1.regs .r14 _ h14, hm1.regs .r15 _ h15⟩
  have hdx1 : HashHasher.twOf st1.data = Fr m + BitVec.ofNat 64 20 := (hm1.regs .rdx _ hdx).trans (eval_ptr rfl 20)
  have haddr := addr_eq rfl hm1 hdx1 h20 h24 h28 h29
  have hpp : HashHasher.ppB st1.data = HashHasher.ppB m := by
    unfold HashHasher.ppB
    rw [show HashHasher.ppOf st1.data = HashHasher.ppOf m from hm1.regs .rsi _ hsi]
    have p0 := hpre.pLt
    exact bytesOf_congr hf fun j hj => by unfold Fr; range_omega
  have hval : HashHasher.hval st1.data = (zeroState, HashHasher.ppB m ++ addrMsg (layerHi (layerOf m)) (eOf m)) := by
    have e1 := updM_small (S := zeroState) (bs := []) (D := HashHasher.ppB m)
      (by simp [HashHasher.ppB, bytesOf_length])
    have e2 := updM_small (S := zeroState) (bs := HashHasher.ppB m) (D := addrMsg (layerHi (layerOf m)) (eOf m))
      (by simp [HashHasher.ppB, bytesOf_length, addrMsg])
    unfold HashHasher.hval
    rw [hpp, haddr, e1]
    exact e2
  exact Eventually.mono (hasher_step hhs hpre hpc1.1 hpc1.2 hM ((hm1.regs .rdi _ hdi).trans (eval_ptr rfl 64))
    (hm1.regs .rsi _ hsi) hdx1) fun st2 ⟨hpc2, hM2, hsv2, hv2⟩ =>
      ⟨hpc2, hM2, hA.of_saved hsv2, by rw [hval] at hv2; exact hv2⟩

/-- **The walk to `finalize`, and the call**. -/
theorem finStep {k : Nat} (hp : Placed code k) (hfin : Spec (Labels.label finL) Finalize.Pre Finalize.Post)
    {m : MachineData} (hpre : Pre m) {S : KeccakState} {bs : List UInt8} {st : MachineState} (hP : Pt k m 28 S bs st) :
    Eventually (step1 Host.exe) (fun st' => st'.pc = Host.addrOf (k + 32) ∧ Mid m 8 st'.data ∧
      st'.data.regs.get64 .r14 = Fr m + BitVec.ofNat 64 32 ∧
      ∀ j < 4, word st'.data.dmem (dg m + BitVec.ofNat 64 (8 * j)) = (lane (finM S bs) j).toBitVec) st := by
  obtain ⟨f0, _, frN⟩ := geo hpre
  let E := EM m st.data (Host.addrOf (k + 32)).toBitVec
  have hwf : E.WF := wf_EM hpre hP.mid.kept _
  have hok := wD_ok
  simp only [midOk, Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hsp, hbx⟩, h13⟩, hdi⟩, hsi⟩, _⟩, hbp⟩, hww⟩, _⟩, h14⟩ := hok
  refine walk_then hp wD hwf (by walk_ret) hP.pc (match_SM hP.mid) ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  have hM1 := midWalk hpre hP.mid hm1 hwf hsp hbx h13 hbp hww
  have hv1 : HasherVal st1.data.dmem (hsh m) S bs := hP.hv.congr (hm1.sameOutside_range hwf hww (r := 0) (sz := 464)
      (lo := 0) (hi := 8) rfl (by unfold NoWrap; omega) (by decide))
    fun j hj => by unfold hsh; range_omega
  have h141 : st1.data.regs.get64 .r14 = Fr m + BitVec.ofNat 64 32 := (hm1.regs .r14 _ h14).trans (eval_ptr rfl 32)
  exact Eventually.mono (finalize_step hfin hpre hpc1.1 hpc1.2 hM1 hv1
    ((hm1.regs .rdi _ hdi).trans (eval_ptr rfl 32)) ((hm1.regs .rsi _ hsi).trans (eval_ptr rfl 64)))
    fun st2 ⟨hpc2, hM2, hsv2, hd2⟩ => ⟨hpc2, hM2, (hsv2.1 .r14 rfl).trans h141, hd2⟩

/-- **The end**: the digest's first 16 bytes out, the saves popped. -/
theorem finish {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {K : KeccakState} {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + 32)) (hM : Mid m 8 st.data)
    (h14 : st.data.regs.get64 .r14 = Fr m + BitVec.ofNat 64 32)
    (hd : ∀ j < 4, word st.data.dmem (dg m + BitVec.ofNat 64 (8 * j)) = (lane K j).toBitVec) :
    Eventually (step1 Host.exe) (fun st' => st'.pc = retOf m ∧ rspOf st'.data = rspOf m + 8#64 ∧
      word st'.data.dmem (outOf m) = (lane K 0).toBitVec ∧
      word st'.data.dmem (outOf m + BitVec.ofNat 64 8) = (lane K 1).toBitVec ∧
      SameOutside m.dmem st'.data.dmem (fun p => InRange (outOf m) 16 p ∨ InRange (F m) 1328 p) ∧
      Saved m st'.data) st := by
  obtain ⟨f0, fr, frN⟩ := geo hpre
  have o0 := hpre.oNw
  have oF := hpre.oF
  unfold NoWrap at o0
  unfold Apart at oF
  have hap : Apart (outOf m) 16 (Fr m) 464 := by unfold Apart; omega
  let E := Env.ofMachine st.data [(outOf m, 16), (Fr m, 464)] (fun _ => 0) 0
  have hmF : Mapped st.data.dmem (Fr m) 464 := by unfold Fr; exact (hpre.fMap.shift (by omega)).of_kept hM.kept
  have hnF : NoWrap (Fr m) 464 := by unfold Fr; exact hpre.fNw.shift (by omega) (by omega)
  have hwf : E.WF := Env.wf_of ⟨⟨hpre.oMap.of_kept hM.kept, hpre.oNw⟩, ⟨hmF, hnF⟩, trivial⟩ (by simp [E, hap])
  have hm : Match E SF st.data :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hM.rbx.trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm,
      h14.trans (eval_ptr rfl 32).symm, hM.rsp.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
  have hok := wE_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hsp, hbx⟩, h12⟩, h13⟩, h14'⟩, h15⟩, hbp⟩, hw0⟩, hw8⟩, hww⟩, hr⟩ := hok
  refine walk_then hp wE hwf (by walk_ret) hpc hm ⟨fun st' ⟨hm', _, hpc'⟩ => .done _ ?_, trivial⟩
  have hL : ∀ o, o + 8 ≤ 464 → (Sym.load 1 o 8).eval E = word st.data.dmem (Fr m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq (r := 1) rfl hmF ho
  have hwo : ∀ o, o + 8 ≤ 16 → word st'.data.dmem (outOf m + BitVec.ofNat 64 o) = (loadSym wE.S0.mem 0 o 8).eval E :=
    fun o ho => hm'.word hwf (r := 0) (sz := 16) (by rw [hr]; rfl) rfl ho
  have hf : SameOutside st.data.dmem st'.data.dmem (InRange (outOf m + BitVec.ofNat 64 0) (16 - 0)) :=
    hm'.sameOutside_range hwf hww (r := 0) (sz := 16) (lo := 0) (hi := 16) rfl hpre.oNw (by decide)
  simp only [BitVec.add_zero, Nat.sub_zero] at hf
  refine ⟨?_, ?_, ?_, ?_, (hM.frame.trans hf).mono fun p h => h.elim .inr .inl, fun r hr' => ?_,
    hM.kept.trans (hm'.kept hwf), hm'.df.trans hM.df⟩
  · have hpc0 : st'.pc = Int64.ofBitVec ((Sym.load 1 448 8).eval E) := hpc'
    rw [hpc0, hL 448 (by decide), hM.frame.word fun i hi => by unfold Fr; range_omega, fr_add]
    rfl
  · refine (hm'.regs .rsp _ hsp).trans ((eval_ptr rfl 456).trans ?_)
    rw [show (456 : Nat) = 448 + 8 from rfl, add_ofNat_add, fr_add]
  · rw [show outOf m = outOf m + BitVec.ofNat 64 0 from (BitVec.add_zero _).symm, hwo 0 (by decide), hw0,
      hL 32 (by decide), show Fr m + BitVec.ofNat 64 32 = dg m + BitVec.ofNat 64 (8 * 0) by
        rw [fr_off]; unfold dg; rw [← add_ofNat_add]]
    exact hd 0 (by decide)
  · rw [hwo 8 (by decide), hw8, hL 40 (by decide), show Fr m + BitVec.ofNat 64 40 = dg m + BitVec.ofNat 64 (8 * 1) by
        rw [fr_off]; unfold dg; rw [← add_ofNat_add]]
    exact hd 1 (by decide)
  · have hcases : r = .rbx ∨ r = .r12 ∨ r = .r13 ∨ r = .r14 ∨ r = .r15 ∨ r = .rbp := by
      cases r <;> simp_all [calleeSaved]
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (hm'.regs .rbx _ hbx).trans ((hL 408 (by decide)).trans hM.s408)
    · exact (hm'.regs .r12 _ h12).trans ((hL 416 (by decide)).trans hM.s416)
    · exact (hm'.regs .r13 _ h13).trans ((hL 424 (by decide)).trans hM.s424)
    · exact (hm'.regs .r14 _ h14').trans ((hL 432 (by decide)).trans hM.s432)
    · exact (hm'.regs .r15 _ h15).trans ((hL 440 (by decide)).trans hM.s440)
    · exact (hm'.regs .rbp _ hbp).trans hM.rbp

/-- **The contract**: placed anywhere, `message_digest` writes the first 16 bytes of Keccak-256 of
`pp | address(tweak(TWEAK_MSG, layer_hi(layer, 0), e)) | message | randomizer`. -/
theorem spec {k : Nat} (hp : Placed code k) (hhs : Spec (Labels.label hshL) HashHasher.Pre HashHasher.Post)
    (hup : Spec (Labels.label updL) HasherUpdate.Pre HasherUpdate.Post)
    (hfin : Spec (Labels.label finL) Finalize.Pre Finalize.Post) : Spec (Host.addrOf k) Pre Post := by
  intro m hpre
  have hl : mlOf m < 2 ^ 64 := (word m.dmem (rspOf m + BitVec.ofNat 64 8)).isLt
  have h12 : word m.dmem (rspOf m + BitVec.ofNat 64 8) = BitVec.ofNat 64 (mlOf m) :=
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hl]; rfl)
  refine Eventually.bind (entry hp hhs hpre) fun st1 h1 => ?_
  refine Eventually.bind (updWalk (p := msOf m) (L := mlOf m) hp hup hpre wB rfl wB_ok h1 h1.args.r15
    (h1.args.r12.trans h12) hl hpre.mMap hpre.mLt hpre.mF) fun st2 h2 => ?_
  refine Eventually.bind (updWalk (p := rdOf m) (L := 16) hp hup hpre wC rfl wC_ok h2 h2.args.r14 rfl (by decide)
    hpre.rMap hpre.rLt hpre.rF) fun st3 h3 => ?_
  refine Eventually.bind (finStep hp hfin hpre h3) fun st4 ⟨hpc4, hM4, h144, hd4⟩ => ?_
  rw [updM_append, updM_nil, List.append_assoc] at hd4
  exact Eventually.mono (finish hp hpre hpc4 hM4 h144 hd4) fun st5 ⟨hpc5, hsp5, hw0, hw8, hf5, hsv5⟩ =>
    ⟨hpc5, hsp5, hw0, hw8, hf5, hsv5⟩

end

end

end X86.Pilot.WotsMessageDigest
