module

public import X86.Pilot.DaDigestModel
public import X86.Pilot.SkipSamples
public import X86.Pilot.Memcpy
public import X86.Pilot.Partial16
public import X86.Code.F.Da_digest
public meta import X86.Code.F.Da_digest
public meta import X86.Sym

/-!
# Pilot: `verifier::da::digest`, LeanDA's root digest

`digest(root)` (`crates/verifier/src/da.rs`): zeros without a root; else `hash_pair(root, z)`, `z` the membership
challenge: a sponge seeded with `keccak_hash(LABEL)` and the root, ground with the smallest nonce whose duplex leaves the
third lane's low 10 bits zero, then sampled (`membership_challenge`, with `absorb_nonce` inlined). The output at RDI, the
`Option<[u8; 32]>` at RSI. One stack region from RSP - 2152 (the deepest callee, `keccak_hash`) to the return address:
B = RSP - 792 after the pushes, the output pointer at B, the saved ground tag and count at B + 8 and B + 16, the working
sponge at B + 24, the hash buffer at B + 352, the seeded sponge at B + 416, the pushes at B + 744. The sponge is the model's
(`SpongeModel`, `DaDigestModel`); the nonce loop's invariant: every nonce below fails, the seeded sponge kept.
-/

namespace X86.Pilot.DaDigest

open X86.Sym X86.Model.Keccak X86.Model.Sponge X86.Code.F.Da_digest
open X86.Pilot.KeccakF (rcL rhoL piL rcBytes rhoBytes piBytes rcBytes_length rhoBytes_length piBytes_length tbl)
open X86.Pilot.SpongeModel (spongeOf len_pending spongeOf_congr absorb_spec byte_even_of_word)
open X86.Pilot.DaDigestModel

@[expose] public section

def labL : Label := ".Lanon.3825c34f5a8ce124acc549245dc313b3.12"
def khL : Label := "_RNvNtCskJOmfFTGJj7_8verifier4hash11keccak_hash"
def newL : Label := "_RNvMNtCskJOmfFTGJj7_8verifier10transcriptNtB2_6Sponge3new"
def absL : Label := "_RNvMNtCskJOmfFTGJj7_8verifier10transcriptNtB2_6Sponge6absorb"
def dupL : Label := "_RNvMNtCskJOmfFTGJj7_8verifier10transcriptNtB2_6Sponge6duplex"
def smpL : Label := "_RNvMNtCskJOmfFTGJj7_8verifier10transcriptNtB2_6Sponge6sample"

/-- The stack (region 0, from RSP - 2152), the output (1), the root option (2), the label (3, at its label). -/
def SA : SState := init [2160, 32, 33, 23] [(.rsp, .ptr 0 2152), (.rdi, .ptr 1 0), (.rsi, .ptr 2 0)] [(labL, 3)]
def SB : SState := init [2160] [(.rsp, .ptr 0 1360), (.r14, .ptr 0 1384)]
def SC : SState := init [2160] [(.rsp, .ptr 0 1360), (.r15, .ptr 0 1776), (.r14, .ptr 0 1384)]
def SD : SState := init [2160] [(.rsp, .ptr 0 1360)]
def SE : SState := init [2160] [(.rsp, .ptr 0 1360), (.r15, .ptr 0 2000), (.rbx, .ptr 0 1608)]
def SF : SState := init [2160] [(.rsp, .ptr 0 1360), (.r12, .ptr 0 1384)]
def SH : SState := (init [2160] [(.rsp, .ptr 0 1360)]).withAlign 0 4

sym_walk wA := run code jumps [] 0 SA
sym_walk wB := run code jumps [] 21 SB
sym_walk wC := run code jumps [37] 26 SC
sym_walk wD := run code jumps [37] 37 SD
sym_walk wE := run code jumps [37] 42 SE
sym_walk wF := run code jumps [37] 61 SF
sym_walk wG := run code jumps [37] 63 SD
sym_walk wH := run code jumps [37] 79 SH
sym_walk wI := run code jumps [37] 87 SD

theorem wA_ok : (wA.S0.reg .rsp == some (.ptr 0 2160) && csOk wA.S0 &&
    (List.range 4).all (fun j => loadSym wA.S0.mem 1 (8 * j) 8 == SpongeNew.zS (.reg .mm0) j) &&
    writesWithin wA.S0 [(1, 0, 32)] && wA.S0.regions == [2160, 32, 33, 23] &&
    wA.S1.reg .rdi == some (.ptr 0 1384) && wA.S1.reg .rsi == some (.un .trunc .W32 (.label labL)) &&
    wA.S1.reg .rdx == some (.lit 23) && wA.S1.reg .rsp == some (.ptr 0 1352) && wA.S1.reg .r12 == some (.ptr 2 1) &&
    wA.S1.reg .r14 == some (.ptr 0 1384) && loadSym wA.S1.mem 0 1360 8 == .ptr 1 0 &&
    (List.range 4).all (fun i => loadSym wA.S1.mem 0 (1712 + 8 * i) 8 == .load 2 (1 + 8 * i) 8) &&
    loadSym wA.S1.mem 0 2104 8 == .reg .rbx && loadSym wA.S1.mem 0 2112 8 == .reg .r12 &&
    loadSym wA.S1.mem 0 2120 8 == .reg .r13 && loadSym wA.S1.mem 0 2128 8 == .reg .r14 &&
    loadSym wA.S1.mem 0 2136 8 == .reg .r15 && loadSym wA.S1.mem 0 2144 8 == .reg .rbp &&
    writesWithin wA.S1 [(0, 1352, 1368), (0, 1712, 1744), (0, 2104, 2152)] &&
    wA.S1.regions == [2160, 32, 33, 23]) = true := by decide +kernel

theorem wB_ok : (wB.S0.reg .rdi == some (.ptr 0 1776) && wB.S0.reg .rsi == some (.ptr 0 1384) &&
    wB.S0.reg .rdx == some (.reg .r12) && wB.S0.reg .rsp == some (.ptr 0 1352) &&
    wB.S0.reg .r15 == some (.ptr 0 1776) && wB.S0.reg .r14 == some (.ptr 0 1384) &&
    writesWithin wB.S0 [(0, 1352, 1360)] && wB.S0.regions == [2160]) = true := by decide +kernel

theorem wC_ok : (wC.S0.reg .rsp == some (.ptr 0 1360) && wC.S0.reg .r15 == some (.ptr 0 2000) &&
    wC.S0.reg .rbx == some (.ptr 0 1608) && wC.S0.reg .rbp == some (.lit 0) &&
    loadSym wC.S0.mem 0 1368 8 == .load 0 1776 8 && loadSym wC.S0.mem 0 1376 8 == .load 0 2096 8 &&
    writesWithin wC.S0 [(0, 1368, 1384)] && wC.S0.regions == [2160]) = true := by decide +kernel

theorem wD_ok : (wD.S0.reg .rdi == some (.ptr 0 1408) && wD.S0.reg .rsi == some (.ptr 0 1800) &&
    wD.S0.reg .rdx == some (.lit 200) && wD.S0.reg .rsp == some (.ptr 0 1352) && wD.S0.reg .rbp == some (.reg .rbp) &&
    wD.S0.reg .r15 == some (.reg .r15) && wD.S0.reg .rbx == some (.reg .rbx) &&
    writesWithin wD.S0 [(0, 1352, 1360)] && wD.S0.regions == [2160]) = true := by decide +kernel

theorem wE_ok : (wE.S0.reg .rdi == some (.ptr 0 1384) && wE.S0.reg .rsi == some (.reg .rbp) &&
    wE.S0.reg .rdx == some (.lit 0) && wE.S0.reg .rcx == some (.lit 4) && wE.S0.reg .rsp == some (.ptr 0 1352) &&
    wE.S0.reg .r12 == some (.ptr 0 1384) && wE.S0.reg .rbp == some (.reg .rbp) &&
    wE.S0.reg .r15 == some (.ptr 0 2000) && wE.S0.reg .rbx == some (.ptr 0 1608) &&
    loadSym wE.S0.mem 0 1384 8 == .load 0 1368 8 && loadSym wE.S0.mem 0 1704 8 == .load 0 1376 8 &&
    writesWithin wE.S0 [(0, 1352, 1360), (0, 1384, 1408), (0, 1608, 1712)] && wE.S0.regions == [2160]) = true := by
  decide +kernel

theorem wF_ok : (wF.S0.reg .rdi == some (.ptr 0 1384) && wF.S0.reg .rsp == some (.ptr 0 1352) &&
    wF.S0.reg .rbp == some (.reg .rbp) && wF.S0.reg .r15 == some (.reg .r15) && wF.S0.reg .rbx == some (.reg .rbx) &&
    writesWithin wF.S0 [(0, 1352, 1360)] && wF.S0.regions == [2160]) = true := by decide +kernel

/-- The test: the third lane's low 10 bits, read by a 16-bit load. -/
def testS : SBool := .cmp .eq .W32 (.bin .and .W32 (.un (.zext .W16) .W32 (.load 0 1424 2)) (.lit 1023)) (.lit 0)

theorem wG_ok : (wG.S0.reg .rdi == some (.ptr 0 1384) && wG.S0.reg .rsp == some (.ptr 0 1352) &&
    wG.S0.reg .rbp == some (.reg .rbp) && wG.S0.reg .r15 == some (.reg .r15) && wG.S0.reg .rbx == some (.reg .rbx) &&
    loadSym wG.S0.mem 0 1384 8 == .lit 1 &&
    loadSym wG.S0.mem 0 1392 8 == .load 0 1408 8 && loadSym wG.S0.mem 0 1400 8 == .load 0 1416 8 &&
    writesWithin wG.S0 [(0, 1352, 1360), (0, 1384, 1408)] && wG.S0.regions == [2160] &&
    wG.S1.reg .rsp == some (.ptr 0 1360) && wG.S1.reg .rbp == some (.bin .add .W64 (.reg .rbp) (.lit 1)) &&
    wG.S1.reg .r15 == some (.reg .r15) && wG.S1.reg .rbx == some (.reg .rbx) &&
    writesWithin wG.S1 [(0, 1384, 1408)] && wG.S1.regions == [2160]) = true := by decide +kernel

theorem wH_ok : (wH.S0.reg .rdi == some (.load 0 1360 8) && wH.S0.reg .rsi == some (.ptr 0 1712) &&
    wH.S0.reg .rdx == some (.lit 64) && wH.S0.reg .rsp == some (.ptr 0 1352) &&
    loadSym wH.S0.mem 0 1744 8 == .reg .rax && loadSym wH.S0.mem 0 1752 8 == .reg .rdx &&
    loadSym wH.S0.mem 0 1760 8 == Partial16.zS 0 && loadSym wH.S0.mem 0 1768 8 == Partial16.zS 1 &&
    writesWithin wH.S0 [(0, 1352, 1360), (0, 1744, 1776)] && wH.S0.regions == [2160]) = true := by decide +kernel

theorem wI_ok : (wI.S0.reg .rsp == some (.ptr 0 2160) && wI.S0.reg .rbx == some (.load 0 2104 8) &&
    wI.S0.reg .r12 == some (.load 0 2112 8) && wI.S0.reg .r13 == some (.load 0 2120 8) &&
    wI.S0.reg .r14 == some (.load 0 2128 8) && wI.S0.reg .r15 == some (.load 0 2136 8) &&
    wI.S0.reg .rbp == some (.load 0 2144 8) && wI.S0.mem == []) = true := by decide +kernel

section
variable [Host]

def outOf (m : MachineData) : BitVec 64 := m.regs.get64 .rdi
def rtOf (m : MachineData) : BitVec 64 := m.regs.get64 .rsi
/-- The stack's base, 2152 bytes below RSP. -/
def G (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 2152
def labT : BitVec 64 := (Labels.label labL).toBitVec
/-- The root's words and bytes, after the option's tag. -/
def rootW (m : MachineData) (j : Nat) : BitVec 64 := word m.dmem (rtOf m + BitVec.ofNat 64 (1 + 8 * j))
def rootB (m : MachineData) : List UInt8 := bytesAt m.dmem (rtOf m + BitVec.ofNat 64 1) 32
/-- The seeded sponge. -/
def S (m : MachineData) : Sponge := s0 (rootW m)
/-- A root is given: the option's tag byte is 1. -/
def hasRoot (m : MachineData) : Prop := (m.dmem.get? (rtOf m)).getD 0 = 1

/-- The precondition: the output, the root option, the label's bytes and the stack data memory, apart, not wrapping;
the label below `2 ^ 32` (a `movl` immediate); the stack aligned and DF clear, as at a call; `keccak_f`'s tables apart
from the stack; with a root, a nonce below `2 ^ 64` that passes (the Rust's search would not end otherwise). -/
structure Pre (m : MachineData) : Prop where
  oMap : Mapped m.dmem (outOf m) 32
  oNw : NoWrap (outOf m) 32
  rMap : Mapped m.dmem (rtOf m) 33
  rNw : NoWrap (rtOf m) 33
  lAt : BytesAt m.dmem labT label
  lNw : NoWrap labT 23
  lLo : labT.toNat < 2 ^ 32
  sp : 2152 ≤ (rspOf m).toNat
  kMap : Mapped m.dmem (G m) 2160
  kNw : NoWrap (G m) 2160
  al : (rspOf m).toNat % 16 = 8
  df : m.df = false
  oG : Apart (outOf m) 32 (G m) 2160
  rG : Apart (rtOf m) 33 (G m) 2160
  lG : Apart labT 23 (G m) 2160
  rcAt : BytesAt m.dmem (tbl rcL) rcBytes
  rcNw : NoWrap (tbl rcL) 192
  rcLo : (tbl rcL).toNat < 2 ^ 32
  rcG : Apart (tbl rcL) 192 (G m) 2160
  rhoAt : BytesAt m.dmem (tbl rhoL) rhoBytes
  rhoNw : NoWrap (tbl rhoL) 100
  rhoG : Apart (tbl rhoL) 100 (G m) 2160
  piAt : BytesAt m.dmem (tbl piL) piBytes
  piNw : NoWrap (tbl piL) 200
  piG : Apart (tbl piL) 200 (G m) 2160
  rhoPi : Apart (tbl rhoL) 100 (tbl piL) 200
  oR : Apart (outOf m) 32 (rtOf m) 33
  oL : Apart (outOf m) 32 labT 23
  rL : Apart (rtOf m) 33 labT 23
  found : hasRoot m → ∃ n < 2 ^ 64, okN (S m) n = true

/-- The postcondition: without a root, zeros; with one, the hash of the root and the challenge after the smallest
passing nonce; every byte but the output's and the stack's as it was; the callee-saved registers kept. -/
def Post (m m' : MachineData) : Prop :=
  (¬hasRoot m → ∀ j < 4, word m'.dmem (outOf m + BitVec.ofNat 64 (8 * j)) = 0) ∧
  (hasRoot m → ∃ n, n < 2 ^ 64 ∧ okN (S m) n = true ∧ (∀ i < n, okN (S m) i = false) ∧
    ∀ j < 4, word m'.dmem (outOf m + BitVec.ofNat 64 (8 * j)) = (lane (digestOf (rootB m) (S m) n) j).toBitVec) ∧
  SameOutside m.dmem m'.dmem (fun p => InRange (outOf m) 32 p ∨ InRange (G m) 2152 p) ∧ Saved m m'

def Ret (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post m st.data

omit [Host] in
theorem g_add (m : MachineData) : G m + BitVec.ofNat 64 2152 = rspOf m := BitVec.sub_add_cancel _ _

omit [Host] in
theorem g_nat {m : MachineData} (h : 2152 ≤ (rspOf m).toNat) : (G m).toNat = (rspOf m).toNat - 2152 := by
  unfold G
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

/-- The stack's environment, the return address the walk's call pushes `ret`. -/
abbrev EG (m d : MachineData) (ret : BitVec 64) : Env := Env.ofMachine d [(G m, 2160)] (fun _ => 0) ret

/-- `keccak_f`'s tables through a frame within the stack. -/
theorem tables {m : MachineData} (hpre : Pre m) {d : DataMem} (hf : SameOutside m.dmem d (InRange (G m) 2152)) :
    BytesAt d (tbl rcL) rcBytes ∧ BytesAt d (tbl rhoL) rhoBytes ∧ BytesAt d (tbl piL) piBytes := by
  have k0 := hpre.kNw; have r0 := hpre.rcNw; have rh0 := hpre.rhoNw; have pi0 := hpre.piNw
  have rG := hpre.rcG; have rhG := hpre.rhoG; have piG := hpre.piG
  unfold NoWrap at k0 r0 rh0 pi0
  unfold Apart at rG rhG piG
  refine ⟨hpre.rcAt.of_sameOutside hf fun i hi => ?_, hpre.rhoAt.of_sameOutside hf fun i hi => ?_,
    hpre.piAt.of_sameOutside hf fun i hi => ?_⟩
  · rw [rcBytes_length] at hi; range_omega
  · rw [rhoBytes_length] at hi; range_omega
  · rw [piBytes_length] at hi; range_omega

omit [Host] in
/-- The test's value: the word's low 10 bits zero. -/
theorem test_eq (x : BitVec 64) :
    CmpOp.apply .eq .W32 (BinOp.apply .and .W32 (UnOp.apply (.zext .W16) .W32 x) (BitVec.ofNat 64 1023))
      (BitVec.ofNat 64 0) = (x.toNat % 1024 == 0) := by
  have hand : ∀ n : Nat, n &&& 1023 = n % 1024 := fun n => Nat.and_two_pow_sub_one_eq_mod n 10
  simp only [CmpOp.apply, BinOp.apply, UnOp.apply, low, ext, Width.bits]
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
  constructor
  · intro h'
    have h2 := congrArg BitVec.toNat h'
    simp only [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat, Nat.reduceMod, Nat.reducePow, hand] at h2
    omega
  · intro h
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat, Nat.reduceMod, Nat.reducePow, hand]
    omega

omit [Host] in
/-- A 2-byte load of a mapped word: its low 16 bits. -/
theorem wordN2 {d : DataMem} {a : BitVec 64} (hm : Mapped d a 8) :
    (wordN d a 2).toNat = (word d a).toNat % 65536 := by
  have hget : ∀ i < 2, d.get? (a + BitVec.ofNat 64 i) = some ((d.get? (a + BitVec.ofNat 64 i)).getD 0) := by
    intro i hi
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (hm i (by omega))
    rw [hy]; rfl
  unfold wordN
  rw [loadInt_of_get? _ _ 2 _ hget, word_eq hm]
  simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil, List.cons_append,
    Int.ofBytes, Nat.ofBytes, List.foldr_cons, List.foldr_nil, Option.getD_some, BitVec.toNat_ofNat]
  have b0 := UInt8.toNat_lt ((d.get? (a + BitVec.ofNat 64 0)).getD 0)
  have b1 := UInt8.toNat_lt ((d.get? (a + BitVec.ofNat 64 1)).getD 0)
  simp only [Nat.reducePow] at b0 b1
  rw [BitVec.toNat_ofInt]
  omega


omit [Host] in
/-- The option's tag test. -/
theorem tag_test : ∀ b < 256, (low .W8 (BitVec.ofNat 64 b) == low .W8 (BitVec.ofNat 64 1)) = (b == 1) := by
  decide +kernel

/-- What every point after the entry walk keeps: the stack's frame, the output pointer, the root in the hash buffer,
the pushes. -/
structure Fix (m : MachineData) (d : DataMem) : Prop where
  fr : SameOutside m.dmem d (InRange (G m) 2152)
  kept : Kept m.dmem d
  op : word d (G m + BitVec.ofNat 64 1360) = outOf m
  buf : ∀ i < 4, word d (G m + BitVec.ofNat 64 (1712 + 8 * i)) = rootW m i
  s0 : word d (G m + BitVec.ofNat 64 2104) = m.regs.get64 .rbx
  s1 : word d (G m + BitVec.ofNat 64 2112) = m.regs.get64 .r12
  s2 : word d (G m + BitVec.ofNat 64 2120) = m.regs.get64 .r13
  s3 : word d (G m + BitVec.ofNat 64 2128) = m.regs.get64 .r14
  s4 : word d (G m + BitVec.ofNat 64 2136) = m.regs.get64 .r15
  s5 : word d (G m + BitVec.ofNat 64 2144) = m.regs.get64 .rbp

/-- Where the callees and the later walks write: the stack but `Fix`'s words. -/
def Safe (m : MachineData) (p : BitVec 64) : Prop :=
  InRange (G m) 1360 p ∨ InRange (G m + BitVec.ofNat 64 1368) 344 p ∨ InRange (G m + BitVec.ofNat 64 1744) 360 p

theorem safe_g {m : MachineData} (hpre : Pre m) {p : BitVec 64} (h : Safe m p) : InRange (G m) 2152 p := by
  have k0 := hpre.kNw
  rcases h with h | h | h
  · exact h.mono (by omega)
  · exact h.widen (by omega) (k0.mono (by omega)) (by omega)
  · exact h.widen (by omega) (k0.mono (by omega)) (by omega)

theorem fix_keep {m : MachineData} (hpre : Pre m) {d d' : DataMem} {R : BitVec 64 → Prop} (hs : SameOutside d d' R)
    (hR : ∀ p, R p → Safe m p) {o : Nat}
    (ho : (1360 ≤ o ∧ o + 8 ≤ 1368) ∨ (1712 ≤ o ∧ o + 8 ≤ 1744) ∨ (2104 ≤ o ∧ o + 8 ≤ 2160)) :
    word d' (G m + BitVec.ofNat 64 o) = word d (G m + BitVec.ofNat 64 o) := by
  have k0 := hpre.kNw
  unfold NoWrap at k0
  exact hs.word fun i hi hp => by
    have h := hR _ hp
    unfold Safe at h
    rcases ho with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases h with h | h | h <;> revert h <;> range_omega

theorem Fix.step {m : MachineData} (hpre : Pre m) {d d' : DataMem} (h : Fix m d) {R : BitVec 64 → Prop}
    (hs : SameOutside d d' R) (hk : Kept d d') (hR : ∀ p, R p → Safe m p) : Fix m d' := by
  have kp := fun o ho => fix_keep hpre hs hR (o := o) ho
  refine ⟨(h.fr.trans hs).mono fun p hp => hp.elim id fun hp => safe_g hpre (hR p hp), h.kept.trans hk, ?_,
    fun i hi => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [kp 1360 (by omega)]; exact h.op
  · rw [kp (1712 + 8 * i) (by omega)]; exact h.buf i hi
  · rw [kp 2104 (by omega)]; exact h.s0
  · rw [kp 2112 (by omega)]; exact h.s1
  · rw [kp 2120 (by omega)]; exact h.s2
  · rw [kp 2128 (by omega)]; exact h.s3
  · rw [kp 2136 (by omega)]; exact h.s4
  · rw [kp 2144 (by omega)]; exact h.s5

/-- Back from the first `keccak_hash`: the label's digest, the IV, at B + 24. -/
structure AtK1 (k : Nat) (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 21)
  root : hasRoot m
  rsp : rspOf st.data = G m + BitVec.ofNat 64 1360
  r14 : st.data.regs.get64 .r14 = G m + BitVec.ofNat 64 1384
  r12 : st.data.regs.get64 .r12 = rtOf m + BitVec.ofNat 64 1
  iv : ∀ j < 4, word st.data.dmem (G m + BitVec.ofNat 64 1384 + BitVec.ofNat 64 (8 * j)) = ivW j
  fix : Fix m st.data.dmem
  df : st.data.df = m.df

omit [Host] in
/-- A byte of part of a range at a base's offset is a byte of a larger range at a nearer offset. -/
theorem inRange_shift {a p : BitVec 64} {o n o' n' : Nat} (h : InRange (a + BitVec.ofNat 64 o) n p) (h1 : o' ≤ o)
    (h2 : o + n ≤ o' + n') (hw : a.toNat + o' + n' ≤ 2 ^ 64) : InRange (a + BitVec.ofNat 64 o') n' p := by
  revert h
  range_omega

omit [Host] in
theorem inRange_shift0 {a p : BitVec 64} {o n n' : Nat} (h : InRange (a + BitVec.ofNat 64 o) n p) (h2 : o + n ≤ n')
    (hw : a.toNat + n' ≤ 2 ^ 64) : InRange a n' p := by
  have h' := inRange_shift (o' := 0) (n' := n') h (Nat.zero_le _) (by omega) (by omega)
  rwa [BitVec.add_zero] at h'


omit [Host] in
/-- `newS` reads four IV words and four root words. -/
theorem newS_congr {iv iv' pu pu' : Nat → BitVec 64} (hi : ∀ j < 4, iv j = iv' j) (hp : ∀ j < 4, pu j = pu' j) :
    newS iv pu = newS iv' pu' := by
  unfold newS
  have hv : (Vector.ofFn fun j : Fin 25 => UInt64.ofBitVec (if j.val < 4 then iv j.val else if j.val < 8 then
      pu (j.val - 4) else 0)) = Vector.ofFn fun j : Fin 25 => UInt64.ofBitVec (if j.val < 4 then iv' j.val else
      if j.val < 8 then pu' (j.val - 4) else 0) := by
    refine congrArg Vector.ofFn (funext fun j => congrArg UInt64.ofBitVec ?_)
    by_cases h4 : j.val < 4
    · simp only [h4, ↓reduceIte, hi _ h4]
    · by_cases h8 : j.val < 8
      · simp only [h4, h8, ↓reduceIte, hp (j.val - 4) (by omega)]
      · simp only [h4, h8, ↓reduceIte]
  rw [hv]

/-- At the nonce loop's head: the seeded sponge at B + 416, its tag and count saved at B + 8 and B + 16. -/
structure L0 (m : MachineData) (d : DataMem) : Prop where
  fix : Fix m d
  w1368 : word d (G m + BitVec.ofNat 64 1368) = 0
  w1376 : word d (G m + BitVec.ofNat 64 1376) = 0
  osp : spongeOf d (G m + BitVec.ofNat 64 1776) = S m
  ocnt : word d (G m + BitVec.ofNat 64 1776 + BitVec.ofNat 64 320) = 0
  root : hasRoot m

/-- Where the loop writes: below B and the working sponge. -/
def LSafe (m : MachineData) (p : BitVec 64) : Prop :=
  InRange (G m) 1360 p ∨ InRange (G m + BitVec.ofNat 64 1384) 328 p

/-- The loop's head, nonce `t`: every nonce below fails; a passing one ahead; the loop's writes in `LSafe` since
`d0`. -/
structure LHead (k : Nat) (m : MachineData) (d0 : DataMem) (t : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 37)
  fail : ∀ i < t, okN (S m) i = false
  ahead : ∃ n, t ≤ n ∧ n < 2 ^ 64 ∧ okN (S m) n = true
  rsp : rspOf st.data = G m + BitVec.ofNat 64 1360
  r15 : st.data.regs.get64 .r15 = G m + BitVec.ofNat 64 2000
  rbx : st.data.regs.get64 .rbx = G m + BitVec.ofNat 64 1608
  rbp : st.data.regs.get64 .rbp = BitVec.ofNat 64 t
  l0 : L0 m d0
  frame : SameOutside d0 st.data.dmem (LSafe m)
  kept : Kept d0 st.data.dmem
  df : st.data.df = m.df

/-- At `Sponge::new`'s call: the seeded sponge's address, the IV, the root's words. -/
structure AtNC (k : Nat) (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Labels.label newL
  ret : retOf st.data = Host.addrOf (k + 26)
  rsp : rspOf st.data = G m + BitVec.ofNat 64 1352
  rdi : st.data.regs.get64 .rdi = G m + BitVec.ofNat 64 1776
  rsi : st.data.regs.get64 .rsi = G m + BitVec.ofNat 64 1384
  rdx : st.data.regs.get64 .rdx = rtOf m + BitVec.ofNat 64 1
  r15 : st.data.regs.get64 .r15 = G m + BitVec.ofNat 64 1776
  r14 : st.data.regs.get64 .r14 = G m + BitVec.ofNat 64 1384
  iv : ∀ j < 4, word st.data.dmem (G m + BitVec.ofNat 64 1384 + BitVec.ofNat 64 (8 * j)) = ivW j
  fix : Fix m st.data.dmem
  df : st.data.df = m.df
  root : hasRoot m

theorem toNC {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) (st : MachineState) (h : AtK1 k m st)
    {R : MachineState → Prop} (cont : ∀ st', AtNC k m st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hsp := hpre.sp
  have hG := g_nat hsp
  have k0 := hpre.kNw
  unfold NoWrap at k0
  have hk := h.fix.kept
  have hwf : (EG m st.data (Host.addrOf (k + 26)).toBitVec).WF :=
    Env.wf_of ⟨⟨hpre.kMap.of_kept hk, hpre.kNw⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match (EG m st.data (Host.addrOf (k + 26)).toBitVec) SB st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨h.rsp.trans (eval_ptr rfl 1360).symm, h.r14.trans (eval_ptr rfl 1384).symm,
      trivial⟩ trivial trivial trivial
  have hok := wB_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨hdi, hsi⟩, hdx⟩, hsp1⟩, h151⟩, h141⟩, hww⟩, hr⟩ := hok
  refine walk_then hp wB hwf (by walk_ret) h.pc hm ⟨fun st1 ⟨hm1, _, hpc1⟩ => cont st1 ?_, trivial⟩
  have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (G m + BitVec.ofNat 64 1352) (1360 - 1352)) :=
    hm1.sameOutside_range hwf hww (r := 0) (sz := 2160) (lo := 1352) (hi := 1360) rfl (hpre.kNw.mono (by omega))
      (by decide)
  exact ⟨hpc1.1, hpc1.2, (hm1.regs .rsp _ hsp1).trans (eval_ptr rfl 1352),
    (hm1.regs .rdi _ hdi).trans (eval_ptr rfl 1776), (hm1.regs .rsi _ hsi).trans (eval_ptr rfl 1384),
    (hm1.regs .rdx _ hdx).trans h.r12, (hm1.regs .r15 _ h151).trans (eval_ptr rfl 1776),
    (hm1.regs .r14 _ h141).trans (eval_ptr rfl 1384),
    fun j hj => (hf1.word fun i hi => by range_omega).trans (h.iv j hj),
    h.fix.step hpre hf1 (hm1.kept hwf) fun p hp => .inl (inRange_shift0 hp (by omega) (by omega)),
    hm1.df.trans h.df, h.root⟩

theorem nF {m : MachineData} (hpre : Pre m) {d : MachineData} (hsp : rspOf d = G m + BitVec.ofNat 64 1352) :
    SpongeNew.F d = G m + BitVec.ofNat 64 432 := by
  have h := hpre.sp
  have hG := g_nat h
  have k0 := hpre.kNw
  unfold NoWrap at k0
  unfold SpongeNew.F; rw [hsp]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem nPre {k : Nat} {m : MachineData} (hpre : Pre m) {st : MachineState} (h : AtNC k m st) :
    SpongeNew.Pre st.data := by
  have hsp := hpre.sp
  have hG := g_nat hsp
  have k0 := hpre.kNw; have r0 := hpre.rNw; have hal := hpre.al; have rG := hpre.rG
  unfold NoWrap at k0 r0
  unfold Apart at rG
  have hk1 := h.fix.kept
  have hO : SpongeNew.outOf st.data = G m + BitVec.ofNat 64 1776 := h.rdi
  have hI : SpongeNew.ivOf st.data = G m + BitVec.ofNat 64 1384 := h.rsi
  have hP : SpongeNew.puOf st.data = rtOf m + BitVec.ofNat 64 1 := h.rdx
  have hNF := nF hpre h.rsp
  obtain ⟨t1, t2, t3⟩ := tables hpre h.fix.fr
  have apG : ∀ {o n : Nat}, o + n ≤ 2160 → 0 < n →
      Apart (rtOf m + BitVec.ofNat 64 1) 32 (G m + BitVec.ofNat 64 o) n :=
    fun ho hn => by unfold Apart; rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]; omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, h.df.trans hpre.df, ?_, ?_, ?_, ?_, ?_, ?_, t1,
    hpre.rcNw, hpre.rcLo, ?_, t2, hpre.rhoNw, ?_, t3, hpre.piNw, ?_, hpre.rhoPi⟩
  · rw [hO]; exact (hpre.kMap.shift (by omega)).of_kept hk1
  · rw [hO]; exact hpre.kNw.shift (by omega) (by omega)
  · rw [hI]; exact (hpre.kMap.shift (by omega)).of_kept hk1
  · rw [hI]; exact hpre.kNw.shift (by omega) (by omega)
  · rw [hP]; exact (hpre.rMap.shift (by omega)).of_kept hk1
  · rw [hP]; exact hpre.rNw.shift (by omega) (by omega)
  · rw [h.rsp, toNat_add_ofNat _ _ (by omega)]; omega
  · rw [hNF]; exact (hpre.kMap.shift (by omega)).of_kept hk1
  · rw [hNF]; exact hpre.kNw.shift (by omega) (by omega)
  · rw [h.rsp, toNat_add_ofNat _ _ (by omega)]; omega
  · rw [hO, hI]; unfold Apart; rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]; omega
  · rw [hO, hP]; exact (apG (by omega) (by omega)).symm
  · rw [hI, hP]; exact (apG (by omega) (by omega)).symm
  · rw [hO, hNF]; unfold Apart; rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]; omega
  · rw [hI, hNF]; unfold Apart; rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]; omega
  · rw [hP, hNF]; exact apG (by omega) (by omega)
  · rw [hNF]; exact (hpre.rcG.part hpre.rcNw hpre.kNw (o := 432) (by omega) (by omega) (by omega))
  · rw [hNF]; exact (hpre.rhoG.part hpre.rhoNw hpre.kNw (o := 432) (by omega) (by omega) (by omega))
  · rw [hNF]; exact (hpre.piG.part hpre.piNw hpre.kNw (o := 432) (by omega) (by omega) (by omega))

/-- Back from `Sponge::new`: the seeded sponge at B + 416. -/
structure AtN (k : Nat) (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 26)
  rsp : rspOf st.data = G m + BitVec.ofNat 64 1360
  r15 : st.data.regs.get64 .r15 = G m + BitVec.ofNat 64 1776
  r14 : st.data.regs.get64 .r14 = G m + BitVec.ofNat 64 1384
  fix : Fix m st.data.dmem
  osp : spongeOf st.data.dmem (G m + BitVec.ofNat 64 1776) = S m
  o0 : word st.data.dmem (G m + BitVec.ofNat 64 1776 + BitVec.ofNat 64 0) = 0
  ocnt : word st.data.dmem (G m + BitVec.ofNat 64 1776 + BitVec.ofNat 64 320) = 0
  df : st.data.df = m.df
  root : hasRoot m

theorem atN_of {k : Nat} {m : MachineData} (hpre : Pre m) {st1 st2 : MachineState} (h : AtNC k m st1)
    (hpc2 : st2.pc = Host.addrOf (k + 26)) (hsp2 : rspOf st2.data = rspOf st1.data + 8#64)
    (hQ : SpongeNew.Post st1.data st2.data) : AtN k m st2 := by
  have hsp := hpre.sp
  have hG := g_nat hsp
  have k0 := hpre.kNw; have r0 := hpre.rNw; have rG := hpre.rG
  unfold NoWrap at k0 r0
  unfold Apart at rG
  have hO : SpongeNew.outOf st1.data = G m + BitVec.ofNat 64 1776 := h.rdi
  have hI : SpongeNew.ivOf st1.data = G m + BitVec.ofNat 64 1384 := h.rsi
  have hP : SpongeNew.puOf st1.data = rtOf m + BitVec.ofNat 64 1 := h.rdx
  have hQ' := hQ
  obtain ⟨-, hz, h0, hf2, hsv2⟩ := hQ'
  rw [hO, nF hpre h.rsp] at hf2
  rw [hO] at hz h0
  have hk2 : Kept m.dmem st2.data.dmem := h.fix.kept.trans hsv2.2.1
  have hsg := new_spec hQ (by rw [hO]; exact (hpre.kMap.shift (by omega)).of_kept hk2)
  rw [hO, hI, hP] at hsg
  have hroot : ∀ i < 33, st1.data.dmem.get? (rtOf m + BitVec.ofNat 64 i) = m.dmem.get? (rtOf m + BitVec.ofNat 64 i) :=
    fun i hi => h.fix.fr _ (by range_omega)
  refine ⟨hpc2, hsp2.trans (by rw [h.rsp, BitVec.add_assoc, ← BitVec.ofNat_add]), (hsv2.1 .r15 rfl).trans h.r15,
    (hsv2.1 .r14 rfl).trans h.r14, h.fix.step hpre hf2 hsv2.2.1 fun p hp => ?_, ?_, ?_, ?_,
    hsv2.2.2.trans h.df, h.root⟩
  · rcases hp with hp | hp
    · exact .inr (.inr (inRange_shift hp (by omega) (by omega) (by omega)))
    · exact .inl (inRange_shift0 hp (by omega) (by omega))
  · rw [hsg]
    unfold S s0
    refine newS_congr (fun j hj => h.iv j hj) fun j hj => ?_
    unfold rootW
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact word_congr fun i hi => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hroot _ (by omega)
  · rw [BitVec.add_zero]; exact h0
  · have h12 := hz 12 (by decide)
    exact h12

theorem toL0 {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) (st : MachineState) (h : AtN k m st)
    {R : MachineState → Prop} (cont : ∀ d0 st', LHead k m d0 0 st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hsp := hpre.sp
  have hG := g_nat hsp
  have k0 := hpre.kNw
  unfold NoWrap at k0
  have hk2 := h.fix.kept
  have hwf3 : (EG m st.data 0).WF :=
    Env.wf_of ⟨⟨hpre.kMap.of_kept hk2, hpre.kNw⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm3 : Match (EG m st.data 0) SC st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨h.rsp.trans (eval_ptr rfl 1360).symm, h.r15.trans (eval_ptr rfl 1776).symm,
      h.r14.trans (eval_ptr rfl 1384).symm, trivial⟩ trivial trivial trivial
  have hok := wC_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨hsp3, h153⟩, hbx3⟩, hbp3⟩, hw68⟩, hw76⟩, hww3⟩, hr3⟩ := hok
  refine walk_then hp wC hwf3 (by walk_ret) h.pc hm3 ⟨fun st3 ⟨hm3', _, hpc3⟩ => cont st3.data.dmem st3 ?_, trivial⟩
  have hf3 : SameOutside st.data.dmem st3.data.dmem (InRange (G m + BitVec.ofNat 64 1368) (1384 - 1368)) :=
    hm3'.sameOutside_range hwf3 hww3 (r := 0) (sz := 2160) (lo := 1368) (hi := 1384) rfl (hpre.kNw.mono (by omega))
      (by decide)
  have hw3 : ∀ o, o + 8 ≤ 2160 → word st3.data.dmem (G m + BitVec.ofNat 64 o) = (loadSym wC.S0.mem 0 o 8).eval
      (EG m st.data 0) := fun o ho => hm3'.word hwf3 (r := 0) (by rw [hr3]; rfl) rfl ho
  have hL : ∀ o, o + 8 ≤ 2160 → (Sym.load 0 o 8).eval (EG m st.data 0) = word st.data.dmem (G m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq (r := 0) rfl (hpre.kMap.of_kept hk2) ho
  have hO3 : ∀ i < 328, st3.data.dmem.get? (G m + BitVec.ofNat 64 1776 + BitVec.ofNat 64 i) =
      st.data.dmem.get? (G m + BitVec.ofNat 64 1776 + BitVec.ofNat 64 i) := fun i hi => hf3 _ (by range_omega)
  have hcnt3 : word st3.data.dmem (G m + BitVec.ofNat 64 1776 + BitVec.ofNat 64 320) = 0 := by
    rw [← h.ocnt]; exact word_congr fun i hi => by
      rw [BitVec.add_assoc (G m + _), ← BitVec.ofNat_add]
      exact hO3 _ (by omega)
  refine ⟨hpc3, fun i hi => absurd hi (Nat.not_lt_zero _), ?_, (hm3'.regs .rsp _ hsp3).trans (eval_ptr rfl 1360),
    (hm3'.regs .r15 _ h153).trans (eval_ptr rfl 2000), (hm3'.regs .rbx _ hbx3).trans (eval_ptr rfl 1608),
    (hm3'.regs .rbp _ hbp3).trans rfl, ⟨h.fix.step hpre hf3 (hm3'.kept hwf3) fun p hp =>
      .inr (.inl (inRange_shift hp (by omega) (by omega) (by omega))), ?_, ?_, ?_, hcnt3, h.root⟩, fun _ _ => rfl,
    Kept.refl _, hm3'.df.trans h.df⟩
  · obtain ⟨n, hn, hok⟩ := hpre.found h.root
    exact ⟨n, Nat.zero_le _, hn, hok⟩
  · rw [hw3 1368 (by omega), hw68, hL 1776 (by omega)]
    rw [show G m + BitVec.ofNat 64 1776 = G m + BitVec.ofNat 64 1776 + BitVec.ofNat 64 0 from (BitVec.add_zero _).symm]
    exact h.o0
  · rw [hw3 1376 (by omega), hw76, hL 2096 (by omega)]
    have hc := h.ocnt
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hc
    exact hc
  · rw [spongeOf_congr (by rw [h.ocnt]; decide) hO3]
    exact h.osp


theorem lsafe_safe {m : MachineData} (hpre : Pre m) {p : BitVec 64} (h : LSafe m p) : Safe m p := by
  have k0 := hpre.kNw
  unfold NoWrap at k0
  rcases h with h | h
  · exact .inl h
  · exact .inr (.inl (inRange_shift h (by omega) (by omega) (by omega)))

/-- What every point of the loop keeps, nonce `t`. -/
structure LP (m : MachineData) (d0 : DataMem) (t : Nat) (st : MachineState) : Prop where
  fail : ∀ i < t, okN (S m) i = false
  ahead : ∃ n, t ≤ n ∧ n < 2 ^ 64 ∧ okN (S m) n = true
  rbp : st.data.regs.get64 .rbp = BitVec.ofNat 64 t
  r15 : st.data.regs.get64 .r15 = G m + BitVec.ofNat 64 2000
  rbx : st.data.regs.get64 .rbx = G m + BitVec.ofNat 64 1608
  l0 : L0 m d0
  frame : SameOutside d0 st.data.dmem (LSafe m)
  kept : Kept d0 st.data.dmem
  df : st.data.df = m.df

omit [Host] in
theorem LP.step {m : MachineData} {d0 : DataMem} {t : Nat} {st st' : MachineState} (h : LP m d0 t st)
    (h1 : st'.data.regs.get64 .rbp = st.data.regs.get64 .rbp) (h2 : st'.data.regs.get64 .r15 = st.data.regs.get64 .r15)
    (h3 : st'.data.regs.get64 .rbx = st.data.regs.get64 .rbx) {R : BitVec 64 → Prop}
    (hs : SameOutside st.data.dmem st'.data.dmem R) (hR : ∀ p, R p → LSafe m p) (hk : Kept st.data.dmem st'.data.dmem)
    (hdf : st'.data.df = st.data.df) : LP m d0 t st' :=
  ⟨h.fail, h.ahead, h1.trans h.rbp, h2.trans h.r15, h3.trans h.rbx, h.l0,
    (h.frame.trans hs).mono fun p hp => hp.elim id (hR p), h.kept.trans hk, hdf.trans h.df⟩

theorem LP.fix {m : MachineData} (hpre : Pre m) {d0 : DataMem} {t : Nat} {st : MachineState} (h : LP m d0 t st) :
    Fix m st.data.dmem :=
  h.l0.fix.step hpre h.frame h.kept fun _ hp => lsafe_safe hpre hp

theorem LP.word {m : MachineData} (hpre : Pre m) {d0 : DataMem} {t : Nat} {st : MachineState} (h : LP m d0 t st)
    {o : Nat} (ho : (1360 ≤ o ∧ o + 8 ≤ 1384) ∨ (1712 ≤ o ∧ o + 8 ≤ 2160)) :
    word st.data.dmem (G m + BitVec.ofNat 64 o) = word d0 (G m + BitVec.ofNat 64 o) := by
  have k0 := hpre.kNw
  unfold NoWrap at k0
  exact h.frame.word fun i hi hp => by
    rcases ho with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hp with hp | hp <;> revert hp <;> range_omega

theorem LP.osp {m : MachineData} (hpre : Pre m) {d0 : DataMem} {t : Nat} {st : MachineState} (h : LP m d0 t st) :
    spongeOf st.data.dmem (G m + BitVec.ofNat 64 1776) = S m := by
  have k0 := hpre.kNw
  unfold NoWrap at k0
  rw [spongeOf_congr (by rw [h.l0.ocnt]; decide) fun i hi => h.frame _ fun hp => by
    rcases hp with hp | hp <;> revert hp <;> range_omega]
  exact h.l0.osp

omit [Host] in
/-- A state word of a sponge in memory: its lane. -/
theorem lane_word {d : DataMem} {a : BitVec 64} {s : Sponge} (h : spongeOf d a = s) {j : Nat} (hj : j < 25) :
    word d (a + BitVec.ofNat 64 (24 + 8 * j)) = (lane s.state j).toBitVec := by
  rw [← h]
  simp only [spongeOf, X86.Pilot.SpongeModel.lane_ofFn _ hj, UInt64.toBitVec_ofBitVec]

omit [Host] in
/-- A sponge with no challenge and nothing pending, its state's words given. -/
theorem sponge_of_words {d : DataMem} {a : BitVec 64} {s : Sponge} (hp : s.pending = []) (hg : s.ground = none)
    (hw : ∀ j < 25, word d (a + BitVec.ofNat 64 (24 + 8 * j)) = (lane s.state j).toBitVec)
    (hc : word d (a + BitVec.ofNat 64 320) = 0) (hm : Mapped d a 8) (h0 : word d a = 0) : spongeOf d a = s := by
  refine Sponge.ext ?_ ?_ ?_
  · refine Vector.ext fun j hj => ?_
    simp only [spongeOf, Vector.getElem_ofFn]
    rw [hw j hj]
    simp [lane, hj]
  · show List.map _ (List.range (word d (a + BitVec.ofNat 64 320)).toNat) = _
    rw [hc, hp]
    rfl
  · show (if ((d.get? a).getD 0).toNat % 2 = 1 then _ else none) = _
    simp only [byte_even_of_word hm h0, Nat.zero_ne_one, ↓reduceIte, hg]

/-- At `memcpy`'s call: the seeded state copied into the working sponge. -/
structure AtMC (k : Nat) (m : MachineData) (d0 : DataMem) (t : Nat) (st : MachineState) : Prop where
  pc : st.pc = Labels.label "memcpy"
  ret : retOf st.data = Host.addrOf (k + 42)
  rsp : rspOf st.data = G m + BitVec.ofNat 64 1352
  rdi : st.data.regs.get64 .rdi = G m + BitVec.ofNat 64 1408
  rsi : st.data.regs.get64 .rsi = G m + BitVec.ofNat 64 1800
  rdx : st.data.regs.get64 .rdx = BitVec.ofNat 64 200
  lp : LP m d0 t st

theorem toMC {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {d0 : DataMem} {t : Nat}
    (st : MachineState) (h : LHead k m d0 t st) {R : MachineState → Prop}
    (cont : ∀ st', AtMC k m d0 t st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hsp := hpre.sp
  have hG := g_nat hsp
  have k0 := hpre.kNw
  unfold NoWrap at k0
  have hlp : LP m d0 t st := ⟨h.fail, h.ahead, h.rbp, h.r15, h.rbx, h.l0, h.frame, h.kept, h.df⟩
  have hk := h.l0.fix.kept.trans h.kept
  have hwf : (EG m st.data (Host.addrOf (k + 42)).toBitVec).WF :=
    Env.wf_of ⟨⟨hpre.kMap.of_kept hk, hpre.kNw⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match (EG m st.data (Host.addrOf (k + 42)).toBitVec) SD st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨h.rsp.trans (eval_ptr rfl 1360).symm, trivial⟩ trivial trivial trivial
  have hok := wD_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hdi, hsi⟩, hdx⟩, hsp1⟩, hbp⟩, h15⟩, hbx⟩, hww⟩, hr⟩ := hok
  refine walk_then hp wD hwf (by walk_ret) h.pc hm ⟨fun st1 ⟨hm1, _, hpc1⟩ => cont st1 ?_, trivial⟩
  have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (G m + BitVec.ofNat 64 1352) (1360 - 1352)) :=
    hm1.sameOutside_range hwf hww (r := 0) (sz := 2160) (lo := 1352) (hi := 1360) rfl (hpre.kNw.mono (by omega))
      (by decide)
  exact ⟨hpc1.1, hpc1.2, (hm1.regs .rsp _ hsp1).trans (eval_ptr rfl 1352), (hm1.regs .rdi _ hdi).trans (eval_ptr rfl 1408),
    (hm1.regs .rsi _ hsi).trans (eval_ptr rfl 1800), (hm1.regs .rdx _ hdx).trans rfl,
    hlp.step (hm1.regs .rbp _ hbp) (hm1.regs .r15 _ h15) (hm1.regs .rbx _ hbx) hf1
      (fun p hp => .inl (inRange_shift0 hp (by omega) (by omega))) (hm1.kept hwf) hm1.df⟩

theorem mcPre {k : Nat} {m : MachineData} (hpre : Pre m) {d0 : DataMem} {t : Nat} {st : MachineState}
    (h : AtMC k m d0 t st) : Memcpy.Pre st.data := by
  have hsp := hpre.sp
  have hG := g_nat hsp
  have k0 := hpre.kNw; have hal := hpre.al
  unfold NoWrap at k0
  have hk := h.lp.l0.fix.kept.trans h.lp.kept
  have hd : Memcpy.dst st.data = G m + BitVec.ofNat 64 1408 := h.rdi
  have hs : Memcpy.src st.data = G m + BitVec.ofNat 64 1800 := h.rsi
  have hl : Memcpy.len st.data = 200 := by show (st.data.regs.get64 .rdx).toNat = 200; rw [h.rdx]; rfl
  have hz : Memcpy.zone st.data = G m + BitVec.ofNat 64 1312 := by
    unfold Memcpy.zone; rw [h.rsp]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, h.lp.df.trans hpre.df⟩
  · rw [hd, hl]; exact (hpre.kMap.shift (by omega)).of_kept hk
  · rw [hd, hl]; exact hpre.kNw.shift (by omega) (by omega)
  · rw [hs, hl]; exact (hpre.kMap.shift (by omega)).of_kept hk
  · rw [hs, hl]; exact hpre.kNw.shift (by omega) (by omega)
  · rw [hd, hs, hl]; unfold Apart; rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]; omega
  · rw [hz]; exact (hpre.kMap.shift (by omega)).of_kept hk
  · rw [hz]; exact hpre.kNw.shift (by omega) (by omega)
  · rw [hd, hz, hl]; unfold Apart; rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]; omega
  · rw [hs, hz, hl]; unfold Apart; rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]; omega
  · rw [h.rsp, toNat_add_ofNat _ _ (by omega)]; omega

/-- Back from `memcpy`: the working sponge's state is the seeded one's. -/
structure AtM (k : Nat) (m : MachineData) (d0 : DataMem) (t : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 42)
  rsp : rspOf st.data = G m + BitVec.ofNat 64 1360
  lp : LP m d0 t st
  sw : ∀ j < 25, word st.data.dmem (G m + BitVec.ofNat 64 1384 + BitVec.ofNat 64 (24 + 8 * j)) =
    (lane (S m).state j).toBitVec

theorem atM_of {k : Nat} {m : MachineData} (hpre : Pre m) {d0 : DataMem} {t : Nat} {st1 st2 : MachineState}
    (h : AtMC k m d0 t st1) (hpc2 : st2.pc = Host.addrOf (k + 42)) (hsp2 : rspOf st2.data = rspOf st1.data + 8#64)
    (hQ : Memcpy.Post st1.data st2.data) : AtM k m d0 t st2 := by
  have hsp := hpre.sp
  have hG := g_nat hsp
  have k0 := hpre.kNw
  unfold NoWrap at k0
  have hk := h.lp.l0.fix.kept.trans h.lp.kept
  have hd : Memcpy.dst st1.data = G m + BitVec.ofNat 64 1408 := h.rdi
  have hs : Memcpy.src st1.data = G m + BitVec.ofNat 64 1800 := h.rsi
  have hl : Memcpy.len st1.data = 200 := by show (st1.data.regs.get64 .rdx).toNat = 200; rw [h.rdx]; rfl
  have hz : Memcpy.zone st1.data = G m + BitVec.ofNat 64 1312 := by
    unfold Memcpy.zone; rw [h.rsp]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  obtain ⟨hb, -, hf, hsv⟩ := hQ
  rw [hd, hs, hl] at hb
  rw [hd, hl, hz] at hf
  have hk2 : Kept m.dmem st2.data.dmem := hk.trans hsv.2.1
  have hO := h.lp.osp hpre
  refine ⟨hpc2, hsp2.trans (by rw [h.rsp, BitVec.add_assoc, ← BitVec.ofNat_add]),
    h.lp.step (hsv.1 .rbp rfl) (hsv.1 .r15 rfl) (hsv.1 .rbx rfl) hf (fun p hp => ?_) hsv.2.1 hsv.2.2,
    fun j hj => ?_⟩
  · rcases hp with hp | hp
    · exact .inr (inRange_shift hp (by omega) (by omega) (by omega))
    · exact .inl (inRange_shift0 hp (by omega) (by omega))
  · rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 1384 + (24 + 8 * j) = 1408 + 8 * j by omega, add_ofNat_add,
      word_of_bytesOf hb ((hpre.kMap.shift (by omega)).of_kept hk) ((hpre.kMap.shift (by omega)).of_kept hk2)
        (by omega), ← add_ofNat_add, show 1800 + 8 * j = 1776 + (24 + 8 * j) by omega, add_ofNat_add]
    exact lane_word hO hj


theorem lp_fr {m : MachineData} (hpre : Pre m) {d0 : DataMem} {t : Nat} {st : MachineState} (h : LP m d0 t st) :
    SameOutside m.dmem st.data.dmem (InRange (G m) 2152) :=
  (h.fix hpre).fr

omit [Host] in
theorem lp_kept {m : MachineData} {d0 : DataMem} {t : Nat} {st : MachineState} (h : LP m d0 t st) :
    Kept m.dmem st.data.dmem :=
  h.l0.fix.kept.trans h.kept

/-- At `Sponge::absorb`'s call: the working sponge is the seeded one, the nonce the scalar. -/
structure AtAC (k : Nat) (m : MachineData) (d0 : DataMem) (t : Nat) (st : MachineState) : Prop where
  pc : st.pc = Labels.label absL
  ret : retOf st.data = Host.addrOf (k + 61)
  rsp : rspOf st.data = G m + BitVec.ofNat 64 1352
  rdi : st.data.regs.get64 .rdi = G m + BitVec.ofNat 64 1384
  rsi : st.data.regs.get64 .rsi = BitVec.ofNat 64 t
  rdx : st.data.regs.get64 .rdx = 0
  rcx : st.data.regs.get64 .rcx = 4
  r12 : st.data.regs.get64 .r12 = G m + BitVec.ofNat 64 1384
  lp : LP m d0 t st
  sp : spongeOf st.data.dmem (G m + BitVec.ofNat 64 1384) = S m
  gnd : word st.data.dmem (G m + BitVec.ofNat 64 1384) = 0

theorem toAC {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {d0 : DataMem} {t : Nat}
    (st : MachineState) (h : AtM k m d0 t st) {R : MachineState → Prop}
    (cont : ∀ st', AtAC k m d0 t st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hsp := hpre.sp
  have hG := g_nat hsp
  have k0 := hpre.kNw
  unfold NoWrap at k0
  have hk := lp_kept h.lp
  have hwf : (EG m st.data (Host.addrOf (k + 61)).toBitVec).WF :=
    Env.wf_of ⟨⟨hpre.kMap.of_kept hk, hpre.kNw⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match (EG m st.data (Host.addrOf (k + 61)).toBitVec) SE st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨h.rsp.trans (eval_ptr rfl 1360).symm, h.lp.r15.trans (eval_ptr rfl 2000).symm,
      h.lp.rbx.trans (eval_ptr rfl 1608).symm, trivial⟩ trivial trivial trivial
  have hok := wE_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hdi, hsi⟩, hdx⟩, hcx⟩, hsp1⟩, h12⟩, hbp⟩, h15⟩, hbx⟩, hw0⟩, hwc⟩, hww⟩, hr⟩ := hok
  refine walk_then hp wE hwf (by walk_ret) h.pc hm ⟨fun st1 ⟨hm1, _, hpc1⟩ => cont st1 ?_, trivial⟩
  have hw1 : ∀ o, o + 8 ≤ 2160 → word st1.data.dmem (G m + BitVec.ofNat 64 o) = (loadSym wE.S0.mem 0 o 8).eval
      (EG m st.data (Host.addrOf (k + 61)).toBitVec) := fun o ho => hm1.word hwf (r := 0) (by rw [hr]; rfl) rfl ho
  have hL : ∀ o, o + 8 ≤ 2160 → (Sym.load 0 o 8).eval (EG m st.data (Host.addrOf (k + 61)).toBitVec) =
      word st.data.dmem (G m + BitVec.ofNat 64 o) := fun o ho => load_eq (r := 0) rfl (hpre.kMap.of_kept hk) ho
  have hfw := hm1.sameOutside_within hwf hww
  have hk1 : Kept m.dmem st1.data.dmem := hk.trans (hm1.kept hwf)
  have hfr : SameOutside st.data.dmem st1.data.dmem (fun p => InRange (G m + BitVec.ofNat 64 1352) 8 p ∨
      InRange (G m + BitVec.ofNat 64 1384) 24 p ∨ InRange (G m + BitVec.ofNat 64 1608) 104 p) :=
    hfw.mono fun q ⟨p, hq, b, sz, hb, h1, h2⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl <;>
        simp only [EG, Env.ofMachine_regions, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb <;>
        obtain ⟨rfl, rfl⟩ := hb <;> dsimp only at h1 h2
      · exact .inl ((inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega)).mpr
          ⟨by rw [toNat_add_ofNat _ _ (by omega)]; omega, by rw [toNat_add_ofNat _ _ (by omega)]; omega⟩)
      · exact .inr (.inl ((inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega)).mpr
          ⟨by rw [toNat_add_ofNat _ _ (by omega)]; omega, by rw [toNat_add_ofNat _ _ (by omega)]; omega⟩))
      · exact .inr (.inr ((inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega)).mpr
          ⟨by rw [toNat_add_ofNat _ _ (by omega)]; omega, by rw [toNat_add_ofNat _ _ (by omega)]; omega⟩))
  have hst : ∀ j < 25, word st1.data.dmem (G m + BitVec.ofNat 64 1384 + BitVec.ofNat 64 (24 + 8 * j)) =
      word st.data.dmem (G m + BitVec.ofNat 64 1384 + BitVec.ofNat 64 (24 + 8 * j)) := fun j hj =>
    hfr.word fun i hi hp => by rcases hp with hp | hp | hp <;> revert hp <;> range_omega
  have hlp1 : LP m d0 t st1 := h.lp.step (hm1.regs .rbp _ hbp)
    ((hm1.regs .r15 _ h15).trans ((eval_ptr rfl 2000).trans h.lp.r15.symm))
    ((hm1.regs .rbx _ hbx).trans ((eval_ptr rfl 1608).trans h.lp.rbx.symm)) hfr (fun p hp => by
      rcases hp with hp | hp | hp
      · exact .inl (inRange_shift0 hp (by omega) (by omega))
      · exact .inr (inRange_shift hp (by omega) (by omega) (by omega))
      · exact .inr (inRange_shift hp (by omega) (by omega) (by omega))) (hm1.kept hwf) hm1.df
  have hg : word st1.data.dmem (G m + BitVec.ofNat 64 1384) = 0 := by
    rw [hw1 1384 (by omega), hw0, hL 1368 (by omega), h.lp.word hpre (by omega)]; exact h.lp.l0.w1368
  refine ⟨hpc1.1, hpc1.2, (hm1.regs .rsp _ hsp1).trans (eval_ptr rfl 1352), (hm1.regs .rdi _ hdi).trans
    (eval_ptr rfl 1384), (hm1.regs .rsi _ hsi).trans h.lp.rbp, (hm1.regs .rdx _ hdx).trans rfl,
    (hm1.regs .rcx _ hcx).trans rfl, (hm1.regs .r12 _ h12).trans (eval_ptr rfl 1384), hlp1, ?_, hg⟩
  refine sponge_of_words rfl rfl (fun j hj => (hst j hj).trans (h.sw j hj)) ?_
    ((hpre.kMap.shift (by omega)).of_kept hk1) hg
  rw [← add_ofNat_add, hw1 1704 (by omega), hwc, hL 1376 (by omega), h.lp.word hpre (by omega)]
  exact h.lp.l0.w1376

theorem absF {m : MachineData} (hpre : Pre m) {d : MachineData} (hsp : rspOf d = G m + BitVec.ofNat 64 1352) (c : Nat)
    (hc : c ≤ 1352) : rspOf d - BitVec.ofNat 64 c = G m + BitVec.ofNat 64 (1352 - c) := by
  have h := hpre.sp
  have hG := g_nat h
  have k0 := hpre.kNw
  unfold NoWrap at k0
  rw [hsp]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem absPre {k : Nat} {m : MachineData} (hpre : Pre m) {d0 : DataMem} {t : Nat} {st : MachineState}
    (h : AtAC k m d0 t st) : SpongeAbsorb.Pre st.data := by
  have hsp := hpre.sp
  have hG := g_nat hsp
  have k0 := hpre.kNw; have hal := hpre.al
  unfold NoWrap at k0
  have hk := lp_kept h.lp
  have hs : X86.Pilot.Duplex.selfOf st.data = G m + BitVec.ofNat 64 1384 := h.rdi
  have hF : SpongeAbsorb.F st.data = G m + BitVec.ofNat 64 384 := absF hpre h.rsp 968 (by omega)
  obtain ⟨t1, t2, t3⟩ := tables hpre (lp_fr hpre h.lp)
  have hn : X86.Pilot.Duplex.nOf st.data = 0 := by
    unfold X86.Pilot.Duplex.nOf
    rw [hs, ← len_pending, h.sp]
    rfl
  refine ⟨by rw [hs]; exact h.gnd, by rw [hn]; decide, ?_, ?_, ?_, ?_, ?_, ?_, h.lp.df.trans hpre.df, ?_, t1,
    hpre.rcNw, hpre.rcLo, ?_, t2, hpre.rhoNw, ?_, t3, hpre.piNw, ?_, hpre.rhoPi⟩
  · rw [hs]; exact (hpre.kMap.shift (by omega)).of_kept hk
  · rw [hs]; exact hpre.kNw.shift (by omega) (by omega)
  · rw [h.rsp, toNat_add_ofNat _ _ (by omega)]; omega
  · rw [hF]; exact (hpre.kMap.shift (by omega)).of_kept hk
  · rw [hF]; exact hpre.kNw.shift (by omega) (by omega)
  · rw [h.rsp, toNat_add_ofNat _ _ (by omega)]; omega
  · rw [hs, hF]; unfold Apart; rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]; omega
  · rw [hF]; exact hpre.rcG.part hpre.rcNw hpre.kNw (by omega) (by omega) (by omega)
  · rw [hF]; exact hpre.rhoG.part hpre.rhoNw hpre.kNw (by omega) (by omega) (by omega)
  · rw [hF]; exact hpre.piG.part hpre.piNw hpre.kNw (by omega) (by omega) (by omega)

/-- Back from `absorb`. -/
structure AtA (k : Nat) (m : MachineData) (d0 : DataMem) (t : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 61)
  rsp : rspOf st.data = G m + BitVec.ofNat 64 1360
  r12 : st.data.regs.get64 .r12 = G m + BitVec.ofNat 64 1384
  lp : LP m d0 t st
  sp : spongeOf st.data.dmem (G m + BitVec.ofNat 64 1384) = absorb (S m) (BitVec.ofNat 64 t) 0 4

theorem atA_of {k : Nat} {m : MachineData} (hpre : Pre m) {d0 : DataMem} {t : Nat} {st1 st2 : MachineState}
    (h : AtAC k m d0 t st1) (hpc2 : st2.pc = Host.addrOf (k + 61)) (hsp2 : rspOf st2.data = rspOf st1.data + 8#64)
    (hQ : SpongeAbsorb.Post st1.data st2.data) : AtA k m d0 t st2 := by
  have hsp := hpre.sp
  have hG := g_nat hsp
  have k0 := hpre.kNw
  unfold NoWrap at k0
  have hs : X86.Pilot.Duplex.selfOf st1.data = G m + BitVec.ofNat 64 1384 := h.rdi
  have hspec := absorb_spec (absPre hpre h) hQ
  obtain ⟨-, -, hf, hsv⟩ := hQ
  rw [hs, show SpongeAbsorb.F st1.data = _ from absF hpre h.rsp 968 (by omega)] at hf
  rw [hs, h.sp, show SpongeAbsorb.c0Of st1.data = BitVec.ofNat 64 t from h.rsi,
    show SpongeAbsorb.c1Of st1.data = 0 from h.rdx, show SpongeAbsorb.tagOf st1.data = 4 from h.rcx] at hspec
  refine ⟨hpc2, hsp2.trans (by rw [h.rsp, BitVec.add_assoc, ← BitVec.ofNat_add]), (hsv.1 .r12 rfl).trans h.r12,
    h.lp.step (hsv.1 .rbp rfl) (hsv.1 .r15 rfl) (hsv.1 .rbx rfl) hf (fun p hp => ?_) hsv.2.1 hsv.2.2, hspec⟩
  rcases hp with hp | hp
  · exact .inr hp
  · exact .inl (inRange_shift0 hp (by omega) (by omega))

omit [Host] in
theorem absorb_len (s : Sponge) (hs : s.pending = []) (c0 c1 tg : BitVec 64) : (absorb s c0 c1 tg).pending.length = 1 := by
  simp [absorb, hs]

/-- At `duplex`'s call. -/
structure AtDC (k : Nat) (m : MachineData) (d0 : DataMem) (t : Nat) (st : MachineState) : Prop where
  pc : st.pc = Labels.label dupL
  ret : retOf st.data = Host.addrOf (k + 63)
  rsp : rspOf st.data = G m + BitVec.ofNat 64 1352
  rdi : st.data.regs.get64 .rdi = G m + BitVec.ofNat 64 1384
  lp : LP m d0 t st
  sp : spongeOf st.data.dmem (G m + BitVec.ofNat 64 1384) = absorb (S m) (BitVec.ofNat 64 t) 0 4

theorem toDC {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {d0 : DataMem} {t : Nat}
    (st : MachineState) (h : AtA k m d0 t st) {R : MachineState → Prop}
    (cont : ∀ st', AtDC k m d0 t st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hsp := hpre.sp
  have hG := g_nat hsp
  have k0 := hpre.kNw
  unfold NoWrap at k0
  have hk := lp_kept h.lp
  have hwf : (EG m st.data (Host.addrOf (k + 63)).toBitVec).WF :=
    Env.wf_of ⟨⟨hpre.kMap.of_kept hk, hpre.kNw⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match (EG m st.data (Host.addrOf (k + 63)).toBitVec) SF st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨h.rsp.trans (eval_ptr rfl 1360).symm, h.r12.trans (eval_ptr rfl 1384).symm,
      trivial⟩ trivial trivial trivial
  have hok := wF_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨hdi, hsp1⟩, hbp⟩, h15⟩, hbx⟩, hww⟩, hr⟩ := hok
  refine walk_then hp wF hwf (by walk_ret) h.pc hm ⟨fun st1 ⟨hm1, _, hpc1⟩ => cont st1 ?_, trivial⟩
  have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (G m + BitVec.ofNat 64 1352) (1360 - 1352)) :=
    hm1.sameOutside_range hwf hww (r := 0) (sz := 2160) (lo := 1352) (hi := 1360) rfl (hpre.kNw.mono (by omega))
      (by decide)
  have hc : (word st.data.dmem (G m + BitVec.ofNat 64 1384 + BitVec.ofNat 64 320)).toNat ≤ 4 := by
    rw [← len_pending, h.sp, absorb_len _ rfl]; decide
  refine ⟨hpc1.1, hpc1.2, (hm1.regs .rsp _ hsp1).trans (eval_ptr rfl 1352), (hm1.regs .rdi _ hdi).trans
    (eval_ptr rfl 1384), h.lp.step (hm1.regs .rbp _ hbp) (hm1.regs .r15 _ h15) (hm1.regs .rbx _ hbx) hf1
      (fun p hp => .inl (inRange_shift0 hp (by omega) (by omega))) (hm1.kept hwf) hm1.df, ?_⟩
  rw [spongeOf_congr hc fun i hi => hf1 _ (by range_omega)]
  exact h.sp

theorem dupPre {k : Nat} {m : MachineData} (hpre : Pre m) {d0 : DataMem} {t : Nat} {st : MachineState}
    (h : AtDC k m d0 t st) : X86.Pilot.Duplex.Pre st.data := by
  have hsp := hpre.sp
  have hG := g_nat hsp
  have k0 := hpre.kNw; have hal := hpre.al
  unfold NoWrap at k0
  have hk := lp_kept h.lp
  have hs : X86.Pilot.Duplex.selfOf st.data = G m + BitVec.ofNat 64 1384 := h.rdi
  have hF : X86.Pilot.Duplex.F st.data = G m + BitVec.ofNat 64 432 := absF hpre h.rsp 920 (by omega)
  obtain ⟨t1, t2, t3⟩ := tables hpre (lp_fr hpre h.lp)
  have hn : X86.Pilot.Duplex.nOf st.data = 1 := by
    unfold X86.Pilot.Duplex.nOf
    rw [hs, ← len_pending, h.sp, absorb_len _ rfl]
  refine ⟨by rw [hn]; decide, ?_, ?_, ?_, ?_, ?_, ?_, h.lp.df.trans hpre.df, ?_, t1, hpre.rcNw, hpre.rcLo, ?_, t2,
    hpre.rhoNw, ?_, t3, hpre.piNw, ?_, hpre.rhoPi⟩
  · rw [hs]; exact (hpre.kMap.shift (by omega)).of_kept hk
  · rw [hs]; exact hpre.kNw.shift (by omega) (by omega)
  · rw [h.rsp, toNat_add_ofNat _ _ (by omega)]; omega
  · rw [hF]; exact (hpre.kMap.shift (by omega)).of_kept hk
  · rw [hF]; exact hpre.kNw.shift (by omega) (by omega)
  · rw [h.rsp, toNat_add_ofNat _ _ (by omega)]; omega
  · rw [hs, hF]; unfold Apart; rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]; omega
  · rw [hF]; exact hpre.rcG.part hpre.rcNw hpre.kNw (by omega) (by omega) (by omega)
  · rw [hF]; exact hpre.rhoG.part hpre.rhoNw hpre.kNw (by omega) (by omega) (by omega)
  · rw [hF]; exact hpre.piG.part hpre.piNw hpre.kNw (by omega) (by omega) (by omega)

/-- Back from `duplex`: nonce `t`'s ground sponge. -/
structure AtD (k : Nat) (m : MachineData) (d0 : DataMem) (t : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 63)
  rsp : rspOf st.data = G m + BitVec.ofNat 64 1360
  lp : LP m d0 t st
  sp : spongeOf st.data.dmem (G m + BitVec.ofNat 64 1384) = dN (S m) t
  cnt : word st.data.dmem (G m + BitVec.ofNat 64 1384 + BitVec.ofNat 64 320) = 0

theorem atD_of {k : Nat} {m : MachineData} (hpre : Pre m) {d0 : DataMem} {t : Nat} {st1 st2 : MachineState}
    (h : AtDC k m d0 t st1) (hpc2 : st2.pc = Host.addrOf (k + 63)) (hsp2 : rspOf st2.data = rspOf st1.data + 8#64)
    (hQ : X86.Pilot.Duplex.Post st1.data st2.data) : AtD k m d0 t st2 := by
  have hsp := hpre.sp
  have hG := g_nat hsp
  have k0 := hpre.kNw
  unfold NoWrap at k0
  have hs : X86.Pilot.Duplex.selfOf st1.data = G m + BitVec.ofNat 64 1384 := h.rdi
  have hspec := duplex_spec (dupPre hpre h) hQ
  obtain ⟨-, hc, hf, hsv⟩ := hQ
  rw [hs, show X86.Pilot.Duplex.F st1.data = _ from absF hpre h.rsp 920 (by omega)] at hf
  rw [hs] at hc
  rw [hs, h.sp] at hspec
  refine ⟨hpc2, hsp2.trans (by rw [h.rsp, BitVec.add_assoc, ← BitVec.ofNat_add]),
    h.lp.step (hsv.1 .rbp rfl) (hsv.1 .r15 rfl) (hsv.1 .rbx rfl) hf (fun p hp => ?_) hsv.2.1 hsv.2.2, hspec, hc⟩
  have hw : (G m + BitVec.ofNat 64 1384).toNat + 328 ≤ 2 ^ 64 := by rw [toNat_add_ofNat _ _ (by omega)]; omega
  rcases hp with hp | hp | hp
  · exact .inr (inRange_shift0 hp (by omega) hw)
  · exact .inr (inRange_shift0 hp (by omega) hw)
  · exact .inl (inRange_shift0 hp (by omega) (by omega))


/-- At `sample`'s call, nonce `t` passing: the challenge held in the working sponge. -/
structure AtSC (k : Nat) (m : MachineData) (d0 : DataMem) (t : Nat) (st : MachineState) : Prop where
  pc : st.pc = Labels.label smpL
  ret : retOf st.data = Host.addrOf (k + 79)
  rsp : rspOf st.data = G m + BitVec.ofNat 64 1352
  rdi : st.data.regs.get64 .rdi = G m + BitVec.ofNat 64 1384
  lp : LP m d0 t st
  ok : okN (S m) t = true
  w0 : word st.data.dmem (G m + BitVec.ofNat 64 1384) = 1
  w8 : word st.data.dmem (G m + BitVec.ofNat 64 1384 + BitVec.ofNat 64 8) = (lane (dN (S m) t).state 0).toBitVec
  w16 : word st.data.dmem (G m + BitVec.ofNat 64 1384 + BitVec.ofNat 64 16) = (lane (dN (S m) t).state 1).toBitVec
  cnt : word st.data.dmem (G m + BitVec.ofNat 64 1384 + BitVec.ofNat 64 320) = 0

/-- **The test**: nonce `t` passes, `sample`'s call; or the head with `t + 1`. -/
theorem gStep {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {d0 : DataMem} {t : Nat}
    (st : MachineState) (h : AtD k m d0 t st) {R : MachineState → Prop}
    (pass : ∀ st', AtSC k m d0 t st' → Eventually (step1 Host.exe) R st')
    (fail : ∀ st', LHead k m d0 (t + 1) st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hsp := hpre.sp
  have hG := g_nat hsp
  have k0 := hpre.kNw
  unfold NoWrap at k0
  have hk := lp_kept h.lp
  let E := EG m st.data (Host.addrOf (k + 79)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨hpre.kMap.of_kept hk, hpre.kNw⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E SD st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨h.rsp.trans (eval_ptr rfl 1360).symm, trivial⟩ trivial trivial trivial
  have hok := wG_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hdi, hsp1⟩, hbp⟩, h151⟩, hbx1⟩, hw0⟩, hw8⟩, hw16⟩, hww⟩, hr⟩, hsp2⟩, hbp2⟩, h152⟩, hbx2⟩,
    hww2⟩, hr2⟩ := hok
  have hL : ∀ o, o + 8 ≤ 2160 → (Sym.load 0 o 8).eval E = word st.data.dmem (G m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq (r := 0) rfl (hpre.kMap.of_kept hk) ho
  have hlane : ∀ j < 25, word st.data.dmem (G m + BitVec.ofNat 64 (1408 + 8 * j)) =
      (lane (dN (S m) t).state j).toBitVec := fun j hj => by
    rw [show 1408 + 8 * j = 1384 + (24 + 8 * j) by omega, add_ofNat_add]
    exact lane_word h.sp hj
  have htest : testS.eval E = okN (S m) t := by
    show CmpOp.apply .eq .W32 (BinOp.apply .and .W32 (UnOp.apply (.zext .W16) .W32 (E.load 0 1424 2))
      (BitVec.ofNat 64 1023)) (BitVec.ofNat 64 0) = _
    rw [test_eq]
    have hx : (E.load 0 1424 2).toNat % 1024 = (lane (dN (S m) t).state 2).toNat % 1024 := by
      rw [load_eqN (r := 0) rfl (hpre.kMap.of_kept hk) (by omega),
        wordN2 ((hpre.kMap.shift (by omega)).of_kept hk), show (1424 : Nat) = 1408 + 8 * 2 from rfl, hlane 2 (by omega),
        UInt64.toNat_toBitVec]
      omega
    rw [hx]
    rfl
  have hstep : ∀ (S' : SState) (st1 : MachineState), Match E S' st1.data → writesWithin S' [(0, 1352, 1360),
      (0, 1384, 1408)] = true → S'.regions = [2160] →
      SameOutside st.data.dmem st1.data.dmem (fun p => InRange (G m + BitVec.ofNat 64 1352) 8 p ∨
        InRange (G m + BitVec.ofNat 64 1384) 24 p) := by
    intro S' st1 hm1 hww' hr'
    refine (hm1.sameOutside_within hwf hww').mono fun q ⟨p, hq, b, sz, hb, h1, h2⟩ => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> obtain ⟨rfl, rfl⟩ := hb <;> dsimp only at h1 h2
    · exact .inl ((inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega)).mpr
        ⟨by rw [toNat_add_ofNat _ _ (by omega)]; omega, by rw [toNat_add_ofNat _ _ (by omega)]; omega⟩)
    · exact .inr ((inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega)).mpr
        ⟨by rw [toNat_add_ofNat _ _ (by omega)]; omega, by rw [toNat_add_ofNat _ _ (by omega)]; omega⟩)
  have hR : ∀ p, (InRange (G m + BitVec.ofNat 64 1352) 8 p ∨ InRange (G m + BitVec.ofNat 64 1384) 24 p) →
      LSafe m p := fun p hp => by
    rcases hp with hp | hp
    · exact .inl (inRange_shift0 hp (by omega) (by omega))
    · exact .inr (inRange_shift hp (by omega) (by omega) (by omega))
  refine walk_then hp wG hwf (by walk_ret) h.pc hm ⟨fun st1 ⟨hm1, hc, hpc1⟩ => pass st1 ?_,
    fun st1 ⟨hm1, hc, hpc1⟩ => fail st1 ?_, trivial⟩
  · have hok : okN (S m) t = true := by rw [← htest]; exact hc.1
    have hf := hstep _ st1 hm1 hww hr
    have hw1 : ∀ o, o + 8 ≤ 2160 → word st1.data.dmem (G m + BitVec.ofNat 64 o) = (loadSym wG.S0.mem 0 o 8).eval E :=
      fun o ho => hm1.word hwf (r := 0) (by rw [hr]; rfl) rfl ho
    refine ⟨hpc1.1, hpc1.2, (hm1.regs .rsp _ hsp1).trans (eval_ptr rfl 1352), (hm1.regs .rdi _ hdi).trans
      (eval_ptr rfl 1384), h.lp.step (hm1.regs .rbp _ hbp) (hm1.regs .r15 _ h151)
      (hm1.regs .rbx _ hbx1) hf hR (hm1.kept hwf) hm1.df, hok, ?_, ?_, ?_, ?_⟩
    · rw [hw1 1384 (by omega), hw0]; rfl
    · rw [← add_ofNat_add, hw1 1392 (by omega), hw8, hL 1408 (by omega)]
      exact hlane 0 (by omega)
    · rw [← add_ofNat_add, hw1 1400 (by omega), hw16, hL 1416 (by omega)]
      exact hlane 1 (by omega)
    · rw [hf.word fun i hi hp => by rcases hp with hp | hp <;> revert hp <;> range_omega]
      exact h.cnt
  · have hno : okN (S m) t = false := by rw [← htest]; exact hc.1
    have hf := hstep _ st1 hm1 hww2 hr2
    obtain ⟨n, hn1, hn2, hn3⟩ := h.lp.ahead
    have hne : t ≠ n := fun he => by rw [he] at hno; rw [hno] at hn3; exact Bool.false_ne_true hn3
    refine ⟨hpc1, fun i hi => ?_, ⟨n, by omega, hn2, hn3⟩, (hm1.regs .rsp _ hsp2).trans (eval_ptr rfl 1360),
      (hm1.regs .r15 _ h152).trans h.lp.r15, (hm1.regs .rbx _ hbx2).trans h.lp.rbx, ?_, h.lp.l0,
      (h.lp.frame.trans hf).mono fun p hp => hp.elim id (hR p), h.lp.kept.trans (hm1.kept hwf),
      hm1.df.trans h.lp.df⟩
    · rcases Nat.lt_or_ge i t with h1 | h1
      · exact h.lp.fail i h1
      · rw [show i = t by omega]; exact hno
    · rw [hm1.regs .rbp _ hbp2]
      show BinOp.apply .add .W64 (st.data.regs.get64 .rbp) (BitVec.ofNat 64 1) = _
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [h.lp.rbp, ← BitVec.ofNat_add]


theorem sPre {k : Nat} {m : MachineData} (hpre : Pre m) {d0 : DataMem} {t : Nat} {st : MachineState}
    (h : AtSC k m d0 t st) : SpongeSample.Pre st.data := by
  have hsp := hpre.sp
  have hG := g_nat hsp
  have k0 := hpre.kNw; have hal := hpre.al
  unfold NoWrap at k0
  have hk := lp_kept h.lp
  have hs : X86.Pilot.Duplex.selfOf st.data = G m + BitVec.ofNat 64 1384 := h.rdi
  have hF : SpongeSample.F st.data = G m + BitVec.ofNat 64 416 := absF hpre h.rsp 936 (by omega)
  obtain ⟨t1, t2, t3⟩ := tables hpre (lp_fr hpre h.lp)
  have apW : ∀ {a : BitVec 64} {n : Nat}, Apart a n (G m) 2160 → NoWrap a n → 0 < n →
      Apart a n (X86.Pilot.Duplex.selfOf st.data) 328 := fun ha hn hp => by
    rw [hs]; exact ha.part hn hpre.kNw (by omega) hp (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, h.lp.df.trans hpre.df, ?_, t1, hpre.rcNw, hpre.rcLo, ?_, t2, hpre.rhoNw, ?_, t3,
    hpre.piNw, ?_, hpre.rhoPi, apW hpre.rcG hpre.rcNw (by omega), apW hpre.rhoG hpre.rhoNw (by omega),
    apW hpre.piG hpre.piNw (by omega)⟩
  · unfold X86.Pilot.Duplex.nOf; rw [hs, h.cnt]; decide
  · rw [hs]; exact (hpre.kMap.shift (by omega)).of_kept hk
  · rw [hs]; exact hpre.kNw.shift (by omega) (by omega)
  · rw [h.rsp, toNat_add_ofNat _ _ (by omega)]; omega
  · rw [hF]; exact (hpre.kMap.shift (by omega)).of_kept hk
  · rw [hF]; exact hpre.kNw.shift (by omega) (by omega)
  · rw [h.rsp, toNat_add_ofNat _ _ (by omega)]; omega
  · rw [hs, hF]; unfold Apart; rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]; omega
  · rw [hF]; exact hpre.rcG.part hpre.rcNw hpre.kNw (by omega) (by omega) (by omega)
  · rw [hF]; exact hpre.rhoG.part hpre.rhoNw hpre.kNw (by omega) (by omega) (by omega)
  · rw [hF]; exact hpre.piG.part hpre.piNw hpre.kNw (by omega) (by omega) (by omega)

/-- Back from `sample`: the challenge in RAX:RDX. -/
structure AtS (k : Nat) (m : MachineData) (t : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 79)
  rsp : rspOf st.data = G m + BitVec.ofNat 64 1360
  rax : st.data.regs.get64 .rax = (lane (dN (S m) t).state 0).toBitVec
  rdx : st.data.regs.get64 .rdx = (lane (dN (S m) t).state 1).toBitVec
  fix : Fix m st.data.dmem
  ok : okN (S m) t = true
  fail : ∀ i < t, okN (S m) i = false
  lt : t < 2 ^ 64
  root : hasRoot m
  df : st.data.df = m.df

theorem atS_of {k : Nat} {m : MachineData} (hpre : Pre m) {d0 : DataMem} {t : Nat} {st1 st2 : MachineState}
    (h : AtSC k m d0 t st1) (hpc2 : st2.pc = Host.addrOf (k + 79)) (hsp2 : rspOf st2.data = rspOf st1.data + 8#64)
    (hQ : SpongeSample.Post st1.data st2.data) : AtS k m t st2 := by
  have hsp := hpre.sp
  have hG := g_nat hsp
  have k0 := hpre.kNw
  unfold NoWrap at k0
  have hk := lp_kept h.lp
  have hs : X86.Pilot.Duplex.selfOf st1.data = G m + BitVec.ofNat 64 1384 := h.rdi
  obtain ⟨-, hodd, -, hsv⟩ := hQ
  have ht : SpongeSample.tagOf st1.data % 2 = 1 := by
    unfold SpongeSample.tagOf
    have hb := byte_of_word ((hpre.kMap.shift (by omega)).of_kept hk) h.w0 (i := 0) (by decide)
    rw [BitVec.add_zero] at hb
    rw [hs, hb]
    rfl
  obtain ⟨hax, hdx, hf⟩ := hodd ht
  rw [hs] at hax hdx hf
  obtain ⟨n, hn1, hn2, hn3⟩ := h.lp.ahead
  have hlp := h.lp.step (hsv.1 .rbp rfl) (hsv.1 .r15 rfl) (hsv.1 .rbx rfl) hf
    (fun p hp => .inr (inRange_shift hp (by omega) (by omega) (by omega))) hsv.2.1 hsv.2.2
  exact ⟨hpc2, hsp2.trans (by rw [h.rsp, BitVec.add_assoc, ← BitVec.ofNat_add]), hax.trans h.w8, hdx.trans h.w16,
    hlp.fix hpre, h.ok, h.lp.fail, by omega, h.lp.l0.root, hlp.df⟩

/-- At the last `keccak_hash`'s call: the root, the challenge's limbs and two zero words at B + 352. -/
structure AtKC (k : Nat) (m : MachineData) (t : Nat) (st : MachineState) : Prop where
  pc : st.pc = Labels.label khL
  ret : retOf st.data = Host.addrOf (k + 87)
  rsp : rspOf st.data = G m + BitVec.ofNat 64 1352
  rdi : st.data.regs.get64 .rdi = outOf m
  rsi : st.data.regs.get64 .rsi = G m + BitVec.ofNat 64 1712
  rdx : st.data.regs.get64 .rdx = BitVec.ofNat 64 64
  fix : Fix m st.data.dmem
  b4 : word st.data.dmem (G m + BitVec.ofNat 64 1744) = (lane (dN (S m) t).state 0).toBitVec
  b5 : word st.data.dmem (G m + BitVec.ofNat 64 1752) = (lane (dN (S m) t).state 1).toBitVec
  b6 : word st.data.dmem (G m + BitVec.ofNat 64 1760) = 0
  b7 : word st.data.dmem (G m + BitVec.ofNat 64 1768) = 0
  ok : okN (S m) t = true
  fail : ∀ i < t, okN (S m) i = false
  lt : t < 2 ^ 64
  root : hasRoot m
  df : st.data.df = m.df

theorem toKC {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {t : Nat} (st : MachineState)
    (h : AtS k m t st) {R : MachineState → Prop} (cont : ∀ st', AtKC k m t st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hsp := hpre.sp
  have hG := g_nat hsp
  have k0 := hpre.kNw; have hal := hpre.al
  unfold NoWrap at k0
  have hk := h.fix.kept
  let E := EG m st.data (Host.addrOf (k + 87)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨hpre.kMap.of_kept hk, hpre.kNw⟩, trivial⟩ (List.pairwise_singleton _ _)
  have h0 : Match E (init [2160] [(.rsp, .ptr 0 1360)]) st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨h.rsp.trans (eval_ptr rfl 1360).symm, trivial⟩ trivial trivial trivial
  have hm : Match E SH st.data :=
    h0.withAlign (r := 0) (k := 4) (by rw [Env.base_eq (b := G m) (n := 2160) rfl]; omega)
  have hok := wH_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hdi, hsi⟩, hdx⟩, hsp1⟩, hw4⟩, hw5⟩, hw6⟩, hw7⟩, hww⟩, hr⟩ := hok
  refine walk_then hp wH hwf (by walk_ret) h.pc hm ⟨fun st1 ⟨hm1, _, hpc1⟩ => cont st1 ?_, trivial⟩
  have hw1 : ∀ o, o + 8 ≤ 2160 → word st1.data.dmem (G m + BitVec.ofNat 64 o) = (loadSym wH.S0.mem 0 o 8).eval E :=
    fun o ho => hm1.word hwf (r := 0) (by rw [hr]; rfl) rfl ho
  have hf : SameOutside st.data.dmem st1.data.dmem (fun p => InRange (G m + BitVec.ofNat 64 1352) 8 p ∨
      InRange (G m + BitVec.ofNat 64 1744) 32 p) :=
    (hm1.sameOutside_within hwf hww).mono fun q ⟨p, hq, b, sz, hb, h1, h2⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl <;> obtain ⟨rfl, rfl⟩ := hb <;> dsimp only at h1 h2
      · exact .inl ((inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega)).mpr
          ⟨by rw [toNat_add_ofNat _ _ (by omega)]; omega, by rw [toNat_add_ofNat _ _ (by omega)]; omega⟩)
      · exact .inr ((inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega)).mpr
          ⟨by rw [toNat_add_ofNat _ _ (by omega)]; omega, by rw [toNat_add_ofNat _ _ (by omega)]; omega⟩)
  have hfix := h.fix.step hpre hf (hm1.kept hwf) fun p hp => by
    rcases hp with hp | hp
    · exact .inl (inRange_shift0 hp (by omega) (by omega))
    · exact .inr (.inr (inRange_shift hp (by omega) (by omega) (by omega)))
  refine ⟨hpc1.1, hpc1.2, (hm1.regs .rsp _ hsp1).trans (eval_ptr rfl 1352), ?_,
    (hm1.regs .rsi _ hsi).trans (eval_ptr rfl 1712), (hm1.regs .rdx _ hdx).trans rfl, hfix, ?_, ?_, ?_, ?_, h.ok,
    h.fail, h.lt, h.root, hm1.df.trans h.df⟩
  · rw [hm1.regs .rdi _ hdi]
    show E.load 0 1360 8 = _
    rw [load_eq (r := 0) rfl (hpre.kMap.of_kept hk) (by omega)]
    exact h.fix.op
  · rw [hw1 1744 (by omega), hw4]; exact h.rax
  · rw [hw1 1752 (by omega), hw5]; exact h.rdx
  · rw [hw1 1760 (by omega), hw6, Partial16.zS_eval]
  · rw [hw1 1768 (by omega), hw7, Partial16.zS_eval]

theorem khPre2 {k : Nat} {m : MachineData} (hpre : Pre m) {t : Nat} {st : MachineState} (h : AtKC k m t st) :
    KeccakHash.Pre st.data := by
  have hsp := hpre.sp
  have hG := g_nat hsp
  have k0 := hpre.kNw; have hal := hpre.al
  unfold NoWrap at k0
  have hk := h.fix.kept
  have hO : HashFromState.outOf st.data = outOf m := h.rdi
  have hD : HashFromState.dataOf st.data = G m + BitVec.ofNat 64 1712 := h.rsi
  have hL : HashFromState.lenOf st.data = 64 := by
    show (st.data.regs.get64 .rdx).toNat = 64; rw [h.rdx]; rfl
  have hF : KeccakHash.F st.data = G m := by unfold KeccakHash.F; rw [h.rsp, BitVec.add_sub_cancel]
  obtain ⟨t1, t2, t3⟩ := tables hpre h.fix.fr
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, h.df.trans hpre.df, ?_, ?_, t1, hpre.rcNw, hpre.rcLo, ?_, t2,
    hpre.rhoNw, ?_, t3, hpre.piNw, ?_, hpre.rhoPi⟩
  · rw [hD, hL]; exact (hpre.kMap.shift (by omega)).of_kept hk
  · rw [hD, hL]; exact hpre.kNw.shift (by omega) (by omega)
  · rw [hD, hL, toNat_add_ofNat _ _ (by omega)]; omega
  · rw [hO]; exact hpre.oMap.of_kept hk
  · rw [hO]; exact hpre.oNw
  · rw [h.rsp, toNat_add_ofNat _ _ (by omega)]; omega
  · rw [hF]; exact (hpre.kMap.mono (by omega)).of_kept hk
  · rw [hF]; exact hpre.kNw.mono (by omega)
  · rw [h.rsp, toNat_add_ofNat _ _ (by omega)]; omega
  · rw [hD, hL, hF]; unfold Apart; rw [toNat_add_ofNat _ _ (by omega)]; omega
  · rw [hO, hF]; exact hpre.oG.mono (Nat.le_refl _) (by omega)
  · rw [hF]; exact hpre.rcG.mono (Nat.le_refl _) (by omega)
  · rw [hF]; exact hpre.rhoG.mono (Nat.le_refl _) (by omega)
  · rw [hF]; exact hpre.piG.mono (Nat.le_refl _) (by omega)

omit [Host] in
theorem le8_getElem (w : BitVec 64) {i : Nat} (h : i < (le8 w).length) :
    (le8 w)[i] = UInt8.ofNat (w.toNat / 256 ^ i) := by
  simp [le8]

omit [Host] in
/-- The hash buffer's 64 bytes: the root's, the limbs' little-endian bytes, sixteen zeros. -/
theorem buf_bytes {d dr : DataMem} {a r c0 c1 : BitVec 64} (hm : Mapped d a 64) (hmr : Mapped dr r 32)
    (hb : ∀ i < 4, word d (a + BitVec.ofNat 64 (8 * i)) = word dr (r + BitVec.ofNat 64 (8 * i)))
    (h4 : word d (a + BitVec.ofNat 64 32) = c0) (h5 : word d (a + BitVec.ofNat 64 40) = c1)
    (h6 : word d (a + BitVec.ofNat 64 48) = 0) (h7 : word d (a + BitVec.ofNat 64 56) = 0) :
    bytesAt d a 64 = bytesAt dr r 32 ++ le8 c0 ++ le8 c1 ++ List.replicate 16 0 := by
  have bd : ∀ (b c : Nat) (v : BitVec 64), b + 8 ≤ 64 → c < 8 → word d (a + BitVec.ofNat 64 b) = v →
      (d.get? (a + BitVec.ofNat 64 (b + c))).getD 0 = UInt8.ofNat (v.toNat / 256 ^ c) := fun b c v hb hc hv => by
    rw [add_ofNat_add]; exact byte_of_word (hm.shift (by omega)) hv hc
  have br : ∀ (b c : Nat) (v : BitVec 64), b + 8 ≤ 32 → c < 8 → word dr (r + BitVec.ofNat 64 b) = v →
      (dr.get? (r + BitVec.ofNat 64 (b + c))).getD 0 = UInt8.ofNat (v.toNat / 256 ^ c) := fun b c v hb hc hv => by
    rw [add_ofNat_add]; exact byte_of_word (hmr.shift (by omega)) hv hc
  have hl8 : ∀ w : BitVec 64, (le8 w).length = 8 := fun w => by simp [le8]
  refine List.ext_getElem (by simp only [bytesAt_length, List.length_append, hl8, List.length_replicate])
    fun i h1 h2 => ?_
  rw [bytesAt_length] at h1
  obtain ⟨b, c, hc, rfl⟩ : ∃ b c, c < 8 ∧ i = 8 * b + c := ⟨i / 8, i % 8, Nat.mod_lt _ (by decide), by omega⟩
  rw [show (bytesAt d a 64)[8 * b + c] = (d.get? (a + BitVec.ofNat 64 (8 * b + c))).getD 0 by simp [bytesAt]]
  by_cases hA : 8 * b + c < 32
  · rw [List.getElem_append_left (by simp only [List.length_append, bytesAt_length, hl8]; omega),
      List.getElem_append_left (by simp only [List.length_append, bytesAt_length, hl8]; omega),
      List.getElem_append_left (by simp only [bytesAt_length]; omega),
      show (bytesAt dr r 32)[8 * b + c] = (dr.get? (r + BitVec.ofNat 64 (8 * b + c))).getD 0 by simp [bytesAt],
      bd (8 * b) c _ (by omega) hc (hb b (by omega)), br (8 * b) c _ (by omega) hc rfl]
  · by_cases hB : 8 * b + c < 40
    · rw [List.getElem_append_left (by simp only [List.length_append, bytesAt_length, hl8]; omega),
        List.getElem_append_left (by simp only [List.length_append, bytesAt_length, hl8]; omega),
        List.getElem_append_right (by simp only [bytesAt_length]; omega)]
      obtain rfl : b = 4 := by omega
      simp only [bytesAt_length, show 8 * 4 + c - 32 = c by omega, le8_getElem]
      rw [bd 32 c _ (by omega) hc h4]
    · by_cases hC : 8 * b + c < 48
      · rw [List.getElem_append_left (by simp only [List.length_append, bytesAt_length, hl8]; omega),
          List.getElem_append_right (by simp only [List.length_append, bytesAt_length, hl8]; omega)]
        obtain rfl : b = 5 := by omega
        simp only [List.length_append, bytesAt_length, hl8, show 8 * 5 + c - (32 + 8) = c by omega, le8_getElem]
        rw [bd 40 c _ (by omega) hc h5]
      · rw [List.getElem_append_right (by simp only [List.length_append, bytesAt_length, hl8]; omega),
          List.getElem_replicate]
        rcases (show b = 6 ∨ b = 7 by omega) with rfl | rfl
        · rw [bd 48 c _ (by omega) hc h6]; simp
        · rw [bd 56 c _ (by omega) hc h7]; simp

/-- Back from the last `keccak_hash`: the digest written. -/
structure AtK2 (k : Nat) (m : MachineData) (t : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 87)
  rsp : rspOf st.data = G m + BitVec.ofNat 64 1360
  out : ∀ j < 4, word st.data.dmem (outOf m + BitVec.ofNat 64 (8 * j)) =
    (lane (digestOf (rootB m) (S m) t) j).toBitVec
  fr : SameOutside m.dmem st.data.dmem (fun p => InRange (outOf m) 32 p ∨ InRange (G m) 2152 p)
  kept : Kept m.dmem st.data.dmem
  s0 : word st.data.dmem (G m + BitVec.ofNat 64 2104) = m.regs.get64 .rbx
  s1 : word st.data.dmem (G m + BitVec.ofNat 64 2112) = m.regs.get64 .r12
  s2 : word st.data.dmem (G m + BitVec.ofNat 64 2120) = m.regs.get64 .r13
  s3 : word st.data.dmem (G m + BitVec.ofNat 64 2128) = m.regs.get64 .r14
  s4 : word st.data.dmem (G m + BitVec.ofNat 64 2136) = m.regs.get64 .r15
  s5 : word st.data.dmem (G m + BitVec.ofNat 64 2144) = m.regs.get64 .rbp
  ret : word st.data.dmem (G m + BitVec.ofNat 64 2152) = word m.dmem (rspOf m)
  ok : okN (S m) t = true
  fail : ∀ i < t, okN (S m) i = false
  lt : t < 2 ^ 64
  root : hasRoot m
  df : st.data.df = m.df

theorem atK2_of {k : Nat} {m : MachineData} (hpre : Pre m) {t : Nat} {st1 st2 : MachineState} (h : AtKC k m t st1)
    (hpc2 : st2.pc = Host.addrOf (k + 87)) (hsp2 : rspOf st2.data = rspOf st1.data + 8#64)
    (hQ : KeccakHash.Post st1.data st2.data) : AtK2 k m t st2 := by
  have hsp := hpre.sp
  have hG := g_nat hsp
  have k0 := hpre.kNw; have r0 := hpre.rNw; have oG := hpre.oG; have o0 := hpre.oNw
  unfold NoWrap at k0 r0 o0
  unfold Apart at oG
  have hk := h.fix.kept
  have hO : HashFromState.outOf st1.data = outOf m := h.rdi
  have hD : HashFromState.dataOf st1.data = G m + BitVec.ofNat 64 1712 := h.rsi
  have hL : HashFromState.lenOf st1.data = 64 := by
    show (st1.data.regs.get64 .rdx).toNat = 64; rw [h.rdx]; rfl
  have hF : KeccakHash.F st1.data = G m := by unfold KeccakHash.F; rw [h.rsp, BitVec.add_sub_cancel]
  obtain ⟨hout, hf, hsv⟩ := hQ
  rw [hO, hF] at hf
  rw [hO, final_short _ (by rw [hL]; decide), hD, hL] at hout
  have hbytes : bytesAt st1.data.dmem (G m + BitVec.ofNat 64 1712) 64 = rootB m ++
      le8 (lane (dN (S m) t).state 0).toBitVec ++ le8 (lane (dN (S m) t).state 1).toBitVec ++ List.replicate 16 0 := by
    refine buf_bytes ((hpre.kMap.shift (by omega)).of_kept hk) (hpre.rMap.shift (by omega)) (fun i hi => ?_)
      ?_ ?_ ?_ ?_
    · rw [← add_ofNat_add, h.fix.buf i hi]
      unfold rootW
      rw [add_ofNat_add]
    · rw [← add_ofNat_add]; exact h.b4
    · rw [← add_ofNat_add]; exact h.b5
    · rw [← add_ofNat_add]; exact h.b6
    · rw [← add_ofNat_add]; exact h.b7
  rw [hbytes] at hout
  have kp : ∀ o, 2104 ≤ o → o + 8 ≤ 2160 → word st2.data.dmem (G m + BitVec.ofNat 64 o) =
      word st1.data.dmem (G m + BitVec.ofNat 64 o) := fun o h1 h2 =>
    hf.word fun i hi hp => by rcases hp with hp | hp <;> revert hp <;> range_omega
  refine ⟨hpc2, hsp2.trans (by rw [h.rsp, BitVec.add_assoc, ← BitVec.ofNat_add]), fun j hj => ?_,
    (h.fix.fr.trans hf).mono fun p hp => ?_, hk.trans hsv.2.1, by rw [kp 2104 (by omega) (by omega)]; exact h.fix.s0,
    by rw [kp 2112 (by omega) (by omega)]; exact h.fix.s1, by rw [kp 2120 (by omega) (by omega)]; exact h.fix.s2,
    by rw [kp 2128 (by omega) (by omega)]; exact h.fix.s3, by rw [kp 2136 (by omega) (by omega)]; exact h.fix.s4,
    by rw [kp 2144 (by omega) (by omega)]; exact h.fix.s5, ?_, h.ok, h.fail, h.lt, h.root, hsv.2.2.trans h.df⟩
  · unfold digestOf; exact hout j hj
  · rcases hp with hp | hp | hp
    · exact .inr hp
    · exact .inl hp
    · exact .inr (hp.mono (by omega))
  · rw [kp 2152 (by omega) (by omega), h.fix.fr.word fun i hi hp => by revert hp; range_omega, g_add]

/-- **The return**: the pushes popped. -/
theorem toRet {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {t : Nat} (st : MachineState)
    (h : AtK2 k m t st) : Eventually (step1 Host.exe) (Ret m) st := by
  have hsp := hpre.sp
  have hG := g_nat hsp
  have hk := h.kept
  let E := EG m st.data 0
  have hwf : E.WF := Env.wf_of ⟨⟨hpre.kMap.of_kept hk, hpre.kNw⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E SD st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨h.rsp.trans (eval_ptr rfl 1360).symm, trivial⟩ trivial trivial trivial
  have hok := wI_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨hsp1, hbx⟩, h12⟩, h13⟩, h14⟩, h15⟩, hbp⟩, hmem⟩ := hok
  have hL : ∀ o, o + 8 ≤ 2160 → (Sym.load 0 o 8).eval E = word st.data.dmem (G m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq (r := 0) rfl (hpre.kMap.of_kept hk) ho
  refine walk_then hp wI hwf (by walk_ret) h.pc hm ⟨fun st1 ⟨hm1, _, hpc1⟩ => .done _ ?_, trivial⟩
  have hd : st1.data.dmem = st.data.dmem := Match.dmem_eq hm1 hwf hmem
  have hpc1' : st1.pc = Int64.ofBitVec ((Sym.load 0 2152 8).eval E) := hpc1
  refine ⟨by rw [hpc1', hL 2152 (by omega), h.ret]; rfl, (hm1.regs .rsp _ hsp1).trans ((eval_ptr rfl 2160).trans
    (by rw [← g_add m, BitVec.add_assoc, ← BitVec.ofNat_add])), fun hn => absurd h.root hn,
    fun _ => ⟨t, h.lt, h.ok, h.fail, fun j hj => by rw [hd]; exact h.out j hj⟩, by rw [hd]; exact h.fr,
    fun r hr => ?_, hd ▸ hk, hm1.df.trans h.df⟩
  have hcases : r = .rbx ∨ r = .r12 ∨ r = .r13 ∨ r = .r14 ∨ r = .r15 ∨ r = .rbp := by
    cases r <;> simp_all [calleeSaved]
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [hm1.regs .rbx _ hbx, hL 2104 (by omega)]; exact h.s0
  · rw [hm1.regs .r12 _ h12, hL 2112 (by omega)]; exact h.s1
  · rw [hm1.regs .r13 _ h13, hL 2120 (by omega)]; exact h.s2
  · rw [hm1.regs .r14 _ h14, hL 2128 (by omega)]; exact h.s3
  · rw [hm1.regs .r15 _ h15, hL 2136 (by omega)]; exact h.s4
  · rw [hm1.regs .rbp _ hbp, hL 2144 (by omega)]; exact h.s5

omit [Host] in
theorem trunc_lab (x : BitVec 64) (h : x.toNat < 2 ^ 32) : UnOp.apply .trunc .W32 x = x := by
  apply BitVec.eq_of_toNat_eq
  simp only [UnOp.apply, low, ext, Width.bits, BitVec.toNat_setWidth]
  omega

/-- **The entry**: without a root, zeros; with one, the label hashed to B + 24. -/
theorem entry {k : Nat} (hp : Placed code k) (hkh : Spec (Labels.label khL) KeccakHash.Pre KeccakHash.Post)
    {m : MachineData} (hpre : Pre m) (cont : ∀ st, AtK1 k m st → Eventually (step1 Host.exe) (Ret m) st) :
    Eventually (step1 Host.exe) (Ret m) ⟨m, Host.addrOf k⟩ := by
  have hsp := hpre.sp
  have hG := g_nat hsp
  have k0 := hpre.kNw; have o0 := hpre.oNw; have r0 := hpre.rNw; have l0 := hpre.lNw; have hal := hpre.al
  have lLo := hpre.lLo
  have oG := hpre.oG; have rG := hpre.rG; have lG := hpre.lG
  unfold NoWrap at k0 o0 r0 l0
  unfold Apart at oG rG lG
  have hlM : Mapped m.dmem labT 23 := fun i hi => by
    rw [hpre.lAt i hi]
    rfl
  let E := Env.ofMachine m [(G m, 2160), (outOf m, 32), (rtOf m, 33), (labT, 23)] (fun _ => 0)
    (Host.addrOf (k + 21)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨hpre.kMap, hpre.kNw⟩, ⟨hpre.oMap, hpre.oNw⟩, ⟨hpre.rMap, hpre.rNw⟩, ⟨hlM, hpre.lNw⟩,
    trivial⟩ (by simp [E, hpre.oG.symm, hpre.rG.symm, hpre.lG.symm, hpre.oR, hpre.oL, hpre.rL])
  have hm : Match E SA m :=
    match_ofMachine ⟨rfl, rfl, rfl, rfl, trivial⟩ ⟨((eval_ptr rfl 2152).trans (g_add m)).symm,
      ((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm, ((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm, trivial⟩
      ⟨rfl, trivial⟩ trivial trivial
  have hok := wA_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hsp0, hcs0⟩, hz0⟩, hww0⟩, hr0⟩, hdi1⟩, hsi1⟩, hdx1⟩, hsp1⟩, h121⟩, h141⟩, hop1⟩, hbuf1⟩,
    hs0⟩, hs1⟩, hs2⟩, hs3⟩, hs4⟩, hs5⟩, hww1⟩, hr1⟩ := hok
  have htag : ∀ b : Bool, (SBool.not (SBool.cmp .eq .W8 (.load 2 0 1) (.lit 1))).eval E = b →
      (b = true ↔ ¬hasRoot m) := by
    intro b hb
    simp only [SBool.eval, CmpOp.apply] at hb
    rw [eval_load1 (r := 2) rfl, BitVec.add_zero, show (Sym.lit 1).eval E = BitVec.ofNat 64 1 from rfl,
      tag_test _ (UInt8.toNat_lt _)] at hb
    rw [← hb]
    unfold hasRoot
    simp only [Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq]
    constructor
    · intro h h'; exact h (by rw [h']; rfl)
    · intro h h'; exact h (UInt8.toNat_inj.mp (h'.trans rfl))
  refine walk_then hp wA hwf (by walk_ret) rfl hm ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ ?_,
    fun st1 ⟨hm1, hc, hpc1⟩ => ?_, trivial⟩
  · -- No root: zeros.
    have hnr := (htag _ hc.1).mp rfl
    have hf : SameOutside m.dmem st'.data.dmem (InRange (outOf m + BitVec.ofNat 64 0) (32 - 0)) :=
      hm'.sameOutside_range hwf hww0 (r := 1) (sz := 32) (lo := 0) (hi := 32) rfl hpre.oNw (by decide)
    simp only [BitVec.add_zero, Nat.sub_zero] at hf
    have hpc0 : st'.pc = Int64.ofBitVec ((Sym.load 0 2152 8).eval E) := hpc'
    refine ⟨?_, (hm'.regs .rsp _ hsp0).trans ((eval_ptr rfl 2160).trans ?_), ⟨fun _ j hj => ?_,
      fun h => absurd h hnr, hf.mono fun _ h => .inl h, hm'.calleeSaved hcs0, hm'.kept hwf, hm'.df⟩⟩
    · rw [hpc0, show (Sym.load 0 2152 8).eval E = E.load 0 2152 8 from rfl,
        load_eq (r := 0) rfl hpre.kMap (by decide), g_add]
      rfl
    · rw [← g_add m, BitVec.add_assoc, ← BitVec.ofNat_add]
    · rw [hm'.word hwf (r := 1) (sz := 32) (by rw [hr0]; rfl) rfl (by omega),
        beq_iff_eq.mp (List.all_eq_true.mp hz0 j (List.mem_range.mpr hj)), SpongeNew.zS_eval]
  · -- A root: the label hashed.
    have hroot : hasRoot m := by
      have h := htag _ hc.1
      simp only [Bool.false_eq_true, false_iff] at h
      exact Classical.not_not.mp h
    have hf1 : SameOutside m.dmem st1.data.dmem (InRange (G m + BitVec.ofNat 64 1352) (2152 - 1352)) :=
      hm1.sameOutside_range hwf hww1 (r := 0) (sz := 2160) (lo := 1352) (hi := 2152) rfl (hpre.kNw.mono (by omega))
        (by decide)
    have hw1 : ∀ o, o + 8 ≤ 2160 → word st1.data.dmem (G m + BitVec.ofNat 64 o) =
        (loadSym wA.S1.mem 0 o 8).eval E := fun o ho => hm1.word hwf (r := 0) (by rw [hr1]; rfl) rfl ho
    have hk1 : Kept m.dmem st1.data.dmem := hm1.kept hwf
    have hfr1 : SameOutside m.dmem st1.data.dmem (InRange (G m) 2152) :=
      hf1.mono fun p h => h.widen (by omega) (hpre.kNw.mono (by omega)) (by omega)
    have hfix1 : Fix m st1.data.dmem := by
      refine ⟨hfr1, hk1, ?_, fun i hi => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hw1 1360 (by omega), hop1]; exact (eval_ptr (r := 1) rfl 0).trans (BitVec.add_zero _)
      · rw [hw1 _ (by omega), beq_iff_eq.mp (List.all_eq_true.mp hbuf1 i (List.mem_range.mpr hi))]
        exact load_eq (r := 2) rfl hpre.rMap (by omega)
      · rw [hw1 2104 (by omega), hs0]; rfl
      · rw [hw1 2112 (by omega), hs1]; rfl
      · rw [hw1 2120 (by omega), hs2]; rfl
      · rw [hw1 2128 (by omega), hs3]; rfl
      · rw [hw1 2136 (by omega), hs4]; rfl
      · rw [hw1 2144 (by omega), hs5]; rfl
    have hsp1' : rspOf st1.data = G m + BitVec.ofNat 64 1352 := (hm1.regs .rsp _ hsp1).trans (eval_ptr rfl 1352)
    have hdi : HashFromState.outOf st1.data = G m + BitVec.ofNat 64 1384 := (hm1.regs .rdi _ hdi1).trans (eval_ptr rfl 1384)
    have hsi : HashFromState.dataOf st1.data = labT := by
      show st1.data.regs.get64 .rsi = labT
      rw [hm1.regs .rsi _ hsi1]
      exact trunc_lab _ hpre.lLo
    have hdx : HashFromState.lenOf st1.data = 23 := by
      show (st1.data.regs.get64 .rdx).toNat = 23
      rw [hm1.regs .rdx _ hdx1]; rfl
    have hKF : KeccakHash.F st1.data = G m := by
      unfold KeccakHash.F; rw [hsp1', BitVec.add_sub_cancel]
    have hlab : ∀ i < 23, st1.data.dmem.get? (labT + BitVec.ofNat 64 i) = m.dmem.get? (labT + BitVec.ofNat 64 i) :=
      fun i hi => hfr1 _ (by range_omega)
    obtain ⟨t1, t2, t3⟩ := tables hpre hfr1
    have hpreK : KeccakHash.Pre st1.data := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hm1.df.trans hpre.df, ?_, ?_, t1, hpre.rcNw, hpre.rcLo, ?_, t2,
        hpre.rhoNw, ?_, t3, hpre.piNw, ?_, hpre.rhoPi⟩
      · rw [hsi, hdx]; exact hlM.of_kept hk1
      · rw [hsi, hdx]; exact hpre.lNw
      · rw [hsi, hdx]; omega
      · rw [hdi]; exact (hpre.kMap.shift (by omega)).of_kept hk1
      · rw [hdi]; exact hpre.kNw.shift (by omega) (by omega)
      · rw [hsp1', toNat_add_ofNat _ _ (by omega)]; omega
      · rw [hKF]; exact (hpre.kMap.mono (by omega)).of_kept hk1
      · rw [hKF]; exact hpre.kNw.mono (by omega)
      · rw [hsp1', toNat_add_ofNat _ _ (by omega)]; omega
      · rw [hsi, hdx, hKF]; exact hpre.lG.mono (Nat.le_refl _) (by omega)
      · rw [hdi, hKF]; unfold Apart; rw [toNat_add_ofNat _ _ (by omega)]; omega
      · rw [hKF]; exact hpre.rcG.mono (Nat.le_refl _) (by omega)
      · rw [hKF]; exact hpre.rhoG.mono (Nat.le_refl _) (by omega)
      · rw [hKF]; exact hpre.piG.mono (Nat.le_refl _) (by omega)
    refine call_leaf hpc1 hkh hpreK fun st2 hpc2 hsp2 hQ => cont st2 ?_
    obtain ⟨hout, hf2, hsv2⟩ := hQ
    rw [hdi, hKF] at hf2
    rw [hdi, final_short _ (by rw [hdx]; decide), hsi, hdx] at hout
    have hbl : bytesAt st1.data.dmem labT 23 = DaDigestModel.label := by
      refine List.ext_getElem (by rw [bytesAt_length]; rfl) fun i h1 h2 => ?_
      simp only [bytesAt, List.getElem_map, List.getElem_range]
      rw [hlab i (by rw [bytesAt_length] at h1; exact h1), hpre.lAt i h2]
      rfl
    rw [hbl] at hout
    have hiv : ∀ j < 4, word st2.data.dmem (G m + BitVec.ofNat 64 1384 + BitVec.ofNat 64 (8 * j)) = ivW j :=
      fun j hj => by unfold ivW; exact hout j hj
    refine ⟨hpc2, hroot, hsp2.trans (by rw [hsp1', BitVec.add_assoc, ← BitVec.ofNat_add]),
      (hsv2.1 .r14 rfl).trans ((hm1.regs .r14 _ h141).trans (eval_ptr rfl 1384)),
      (hsv2.1 .r12 rfl).trans ((hm1.regs .r12 _ h121).trans (eval_ptr rfl 1)), hiv,
      hfix1.step hpre hf2 hsv2.2.1 fun p hp => ?_, hsv2.2.2.trans (hm1.df)⟩
    rcases hp with h | h
    · exact .inr (.inl (inRange_shift h (by omega) (by omega) (by omega)))
    · exact .inl (h.mono (by omega))

/-- **The end**: `sample`, the root and the challenge hashed into the output, the pushes popped. -/
theorem finish {k : Nat} (hp : Placed code k) (hkh : Spec (Labels.label khL) KeccakHash.Pre KeccakHash.Post)
    (hsm : Spec (Labels.label smpL) SpongeSample.Pre SpongeSample.Post) {m : MachineData} (hpre : Pre m)
    {d0 : DataMem} {t : Nat} (st : MachineState) (h : AtSC k m d0 t st) : Eventually (step1 Host.exe) (Ret m) st :=
  call_leaf (env := Env.ofMachine st.data [] (fun _ => 0) 0) (k := k) (i := 79) ⟨h.pc, h.ret⟩ hsm (sPre hpre h)
    fun st2 hpc2 hsp2 hQ => toKC hp hpre st2 (atS_of hpre h hpc2 hsp2 hQ) fun st3 h3 =>
      call_leaf (env := Env.ofMachine st3.data [] (fun _ => 0) 0) (k := k) (i := 87) ⟨h3.pc, h3.ret⟩ hkh (khPre2 hpre h3)
        fun st4 hpc4 hsp4 hQ4 => toRet hp hpre st4 (atK2_of hpre h3 hpc4 hsp4 hQ4)

/-- **A nonce**: the seeded sponge cloned, the nonce absorbed and duplexed, the test; the end, or the next nonce. -/
theorem turn {k : Nat} (hp : Placed code k) (hkh : Spec (Labels.label khL) KeccakHash.Pre KeccakHash.Post)
    (hmc : Spec (Labels.label "memcpy") Memcpy.Pre Memcpy.Post)
    (hab : Spec (Labels.label absL) SpongeAbsorb.Pre SpongeAbsorb.Post)
    (hdp : Spec (Labels.label dupL) X86.Pilot.Duplex.Pre X86.Pilot.Duplex.Post)
    (hsm : Spec (Labels.label smpL) SpongeSample.Pre SpongeSample.Post) {m : MachineData} (hpre : Pre m)
    {d0 : DataMem} {t : Nat} (st : MachineState) (h : LHead k m d0 t st) :
    Eventually (step1 Host.exe) (fun st' => Ret m st' ∨ LHead k m d0 (t + 1) st') st :=
  toMC hp hpre st h fun st1 h1 =>
    call_leaf (env := Env.ofMachine st1.data [] (fun _ => 0) 0) (k := k) (i := 42) ⟨h1.pc, h1.ret⟩ hmc (mcPre hpre h1)
      fun st2 hpc2 hsp2 hQ2 => toAC hp hpre st2 (atM_of hpre h1 hpc2 hsp2 hQ2) fun st3 h3 =>
    call_leaf (env := Env.ofMachine st3.data [] (fun _ => 0) 0) (k := k) (i := 61) ⟨h3.pc, h3.ret⟩ hab (absPre hpre h3)
      fun st4 hpc4 hsp4 hQ4 => toDC hp hpre st4 (atA_of hpre h3 hpc4 hsp4 hQ4) fun st5 h5 =>
    call_leaf (env := Env.ofMachine st5.data [] (fun _ => 0) 0) (k := k) (i := 63) ⟨h5.pc, h5.ret⟩ hdp (dupPre hpre h5)
      fun st6 hpc6 hsp6 hQ6 => gStep hp hpre st6 (atD_of hpre h5 hpc6 hsp6 hQ6)
        (fun st7 h7 => Eventually.mono (finish hp hkh hsm hpre st7 h7) fun _ h => .inl h)
        (fun _ h7 => .done _ (.inr h7))

/-- **The contract**: placed anywhere, `digest` returns zeros without a root, else the hash of the root and the
challenge after the smallest passing nonce. -/
theorem spec {k : Nat} (hp : Placed code k) (hkh : Spec (Labels.label khL) KeccakHash.Pre KeccakHash.Post)
    (hnw : Spec (Labels.label newL) SpongeNew.Pre SpongeNew.Post)
    (hmc : Spec (Labels.label "memcpy") Memcpy.Pre Memcpy.Post)
    (hab : Spec (Labels.label absL) SpongeAbsorb.Pre SpongeAbsorb.Post)
    (hdp : Spec (Labels.label dupL) X86.Pilot.Duplex.Pre X86.Pilot.Duplex.Post)
    (hsm : Spec (Labels.label smpL) SpongeSample.Pre SpongeSample.Post) : Spec (Host.addrOf k) Pre Post := by
  intro m hpre
  refine entry hp hkh hpre fun st h => toNC hp hpre st h fun st1 h1 =>
    call_leaf (env := Env.ofMachine st1.data [] (fun _ => 0) 0) (k := k) (i := 26) ⟨h1.pc, h1.ret⟩ hnw (nPre hpre h1)
      fun st2 hpc2 hsp2 hQ => toL0 hp hpre st2 (atN_of hpre h1 hpc2 hsp2 hQ) fun d0 st3 h3 => ?_
  obtain ⟨n0, -, -, hok0⟩ := h3.ahead
  exact Sym.loop (Q := Ret m) (fun n st => ∃ t, n = n0 + 1 - t ∧ t ≤ n0 ∧ LHead k m d0 t st)
    (fun _ st ⟨t, hn, ht, hH⟩ => Eventually.mono (turn hp hkh hmc hab hdp hsm hpre st hH) fun st' h =>
      h.elim .inl fun hH' => by
        have ht1 : t + 1 ≤ n0 := by
          rcases Nat.lt_or_ge n0 (t + 1) with h1 | h1
          · have := hH'.fail n0 h1; rw [hok0] at this; exact absurd this (by decide)
          · exact h1
        exact .inr ⟨n0 + 1 - (t + 1), by omega, t + 1, rfl, ht1, hH'⟩)
    ⟨0, rfl, Nat.zero_le _, h3⟩

end

end

end X86.Pilot.DaDigest
