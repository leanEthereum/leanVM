module

public import X86.Pilot.KeccakOutputs
public import X86.Pilot.Memcpy
public import X86.Code.F.Lanes_first_nonce_b25aaf49
public meta import X86.Code.F.Lanes_first_nonce_b25aaf49
public meta import X86.Sym
public meta import X86.Pilot.KeccakOutputs

/-!
# Pilot: `keccak256::lanes::first_nonce`, the prover's grinding search

`first_nonce(template, at, nonces, mask)` (`crates/keccak256/src/lanes.rs`, AVX2 lanes, the tested lane 2 fixed by the
compiler): the first nonce of the range that, written into lane `at` of the template, leaves lane 2 of the permuted
state zero under `mask`. It splats the template into four states, then for four nonces at a time copies the splat,
writes the nonces into lane `at`, runs `lanes::permute::<Avx2>` and tests lane 2 of each state.

The nonces' address depends on `at`: the walk that writes them is one per `at < 25`, decided together. The test loop
reads its state's lane by an index below 4, a bound in the walk's state.
-/

namespace X86.Pilot.FirstNonce

open X86.Sym X86.Model.Keccak X86.Code.F.Lanes_first_nonce_b25aaf49
open X86.Pilot.KeccakF (rcL rcBytes rcBytes_length tbl lanesAt)
open X86.Pilot.PermuteAvx2 (m0L m1L maskBytes)
open X86.Pilot.KeccakOutputs (SP1 SP3 add_ofNat ofNat_mul_ofNat ofNat_sub_ofNat ofNat_toNat64 and_m32 permL SA saves)

@[expose] public section

/-- After the alignment: the frame from 1024 below RSP (region 0), the template (region 1). -/
def S10 : SState := (init [2752, 200] [(.rsp, .ptr 0 1024), (.rdi, .ptr 1 0)]).withAlign 0 5

/-- Back from `memset`: R13 the template, R15 zero. -/
def S20 : SState := (init [2752, 200] [(.rsp, .ptr 0 1024), (.r13, .ptr 1 0), (.r15, .lit 0)]).withAlign 0 5

/-- At the search loop's head: the work buffer at RSP + 896, the splat at RSP + 96. -/
def S39 : SState := (init [2752] [(.rsp, .ptr 0 1024), (.rdi, .ptr 0 1920), (.rsi, .ptr 0 1120)]).withAlign 0 5

/-- Back from `memcpy`, lane `a`'s address in its slot. -/
def S44 (a : Nat) : SState :=
  ((init [2752] [(.rsp, .ptr 0 1024), (.r13, .ptr 0 1920)]).withAlign 0 5).withKnownList
    [⟨0, 1040, 8, .ptr 0 (1920 + 32 * a)⟩]

/-- Back from `permute`. -/
def S62 : SState := (init [2752] [(.rsp, .ptr 0 1024), (.r13, .ptr 0 1920)]).withAlign 0 5

/-- The test loop's head: state RDX next, below 4. -/
def S75 : SState := ((init [2752] [(.rsp, .ptr 0 1024), (.r13, .ptr 0 1920)]).withAlign 0 5).withBound (.reg .rdx) 4

/-- Past an empty range. -/
def S89 : SState := init [2752] [(.rsp, .ptr 0 1024)]

-- The pushes and the alignment.
sym_walk fA := run code jumps [10] 0 SP1
-- To `memset`'s call.
sym_walk fB := run code jumps [39, 89, 106] 10 S10
-- The splat, to the loop's head, past it (an empty range) or to the bound check's trap.
sym_walk fC := run code jumps [39, 89, 106] 20 S20
-- To `memcpy`'s call.
sym_walk fD := run code jumps [39, 95] 39 S39
-- To `permute`'s call: the nonces written into lane `a`, one walk per `a`.
def fE (a : Nat) : Option (List Leaf) := run code jumps [39, 95] 44 (S44 a)
-- The tested lanes and the count, to the test loop's head.
sym_walk fF := run code jumps [75] 62 S62
-- A test: found, or the next state, or past the four to the loop's head or past it.
sym_walk fI := run code jumps [39, 75, 95] 75 S75
-- An empty range: no nonce.
sym_walk fJ := run code jumps [95] 89 S89
-- The pops and the return.
sym_walk fH := run code jumps [] 95 SP3

/-- RSP after the alignment, from the saves' area. -/
def alS : Sym := .bin .sub .W64 (.bin .and .W64 (.ptr 0 0) (.lit 18446744073709551584)) (.lit 1728)

theorem fA_ok : (fA.S0.reg .rsp == some alS && fA.S0.reg .rbp == some (.ptr 0 40) &&
    fA.S0.reg .rdi == some (.reg .rdi) && fA.S0.reg .rsi == some (.reg .rsi) && fA.S0.reg .rdx == some (.reg .rdx) &&
    fA.S0.reg .rcx == some (.reg .rcx) && fA.S0.reg .r8 == some (.reg .r8) &&
    loadSym fA.S0.mem 0 0 8 == .reg .rbx && loadSym fA.S0.mem 0 8 8 == .reg .r12 &&
    loadSym fA.S0.mem 0 16 8 == .reg .r13 && loadSym fA.S0.mem 0 24 8 == .reg .r14 &&
    loadSym fA.S0.mem 0 32 8 == .reg .r15 && loadSym fA.S0.mem 0 40 8 == .reg .rbp) = true := by decide +kernel

theorem fA_ww : writesWithin fA.S0 [(0, 0, 48)] = true := by decide +kernel

theorem fB_ok : (fB.S0.reg .rdi == some (.ptr 0 1120) && fB.S0.reg .rsi == some (.lit 0) &&
    fB.S0.reg .rdx == some (.lit 800) && fB.S0.reg .rsp == some (.ptr 0 1016) &&
    fB.S0.reg .r13 == some (.ptr 1 0) && fB.S0.reg .rbx == some (.reg .rdx) && fB.S0.reg .r12 == some (.reg .rsi) &&
    fB.S0.reg .r14 == some (.reg .r8) && fB.S0.reg .r15 == some (.lit 0) && fB.S0.reg .rbp == some (.reg .rbp) &&
    loadSym fB.S0.mem 0 1048 8 == .reg .rcx) = true := by decide +kernel

theorem fB_ww : writesWithin fB.S0 [(0, 1016, 1024), (0, 1048, 1056)] = true := by decide +kernel

/-- Lane `at`'s address in the work buffer, as the prologue computes it. -/
def atS : Sym := .bin .add .W64 (.lit 896) (.bin .add .W64 (.ptr 0 1024) (.bin .shl .W64 (.reg .r12) (.lit 5)))

theorem fC_ok : (fC.S2.reg .rdi == some (.ptr 0 1920) && fC.S2.reg .rsi == some (.ptr 0 1120) &&
    fC.S2.reg .r12 == some (.lit 0) && fC.S2.reg .r15 == some (.load 0 1048 8) && fC.S2.reg .rbx == some (.reg .rbx) &&
    fC.S2.reg .r14 == some (.reg .r14) && fC.S2.reg .rsp == some (.ptr 0 1024) && fC.S2.reg .rbp == some (.reg .rbp) &&
    loadSym fC.S2.mem 0 1040 8 == atS && fC.S0.reg .rsp == some (.ptr 0 1024) &&
    fC.S0.reg .rbp == some (.reg .rbp)) = true := by decide +kernel

theorem fC_splat : ((List.range 25).all fun j => (List.range 4).all fun s =>
    loadSym fC.S2.mem 0 (1120 + (32 * j + 8 * s)) 8 == .load 1 (8 * j) 8) = true := by decide +kernel

theorem fC_ww : (writesWithin fC.S0 [(0, 1040, 1048), (0, 1120, 1920)] &&
    writesWithin fC.S1 [(0, 1040, 1048), (0, 1120, 1920)] &&
    writesWithin fC.S2 [(0, 1040, 1048), (0, 1120, 1920)]) = true := by decide +kernel

theorem fD_ok : (fD.S0.reg .rdi == some (.ptr 0 1920) && fD.S0.reg .rsi == some (.ptr 0 1120) &&
    fD.S0.reg .rdx == some (.lit 800) && fD.S0.reg .rsp == some (.ptr 0 1016) && fD.S0.reg .r13 == some (.ptr 0 1920) &&
    fD.S0.reg .rbx == some (.reg .rbx) && fD.S0.reg .r12 == some (.reg .r12) && fD.S0.reg .r14 == some (.reg .r14) &&
    fD.S0.reg .r15 == some (.reg .r15) && fD.S0.reg .rbp == some (.reg .rbp)) = true := by decide +kernel

theorem fD_ww : writesWithin fD.S0 [(0, 1016, 1024)] = true := by decide +kernel

/-- Nonce `s` of the four, from RBX. -/
def nonceS (s : Nat) : Sym := if s = 0 then .reg .rbx else .bin .add .W64 (.reg .rbx) (.lit s)

/-- The leaf of the nonces' walk for lane `a`: at `permute`'s call, the nonces in lane `a`, nothing else changed but
the slots. -/
def fELeaf (a : Nat) (lf : Leaf) : Bool :=
  lf.stop == .call permL 62 && lf.S.regions == [2752] && lf.S.reg .rdi == some (.ptr 0 1920) &&
    lf.S.reg .rsp == some (.ptr 0 1016) && lf.S.reg .r13 == some (.ptr 0 1920) &&
    ([.rbx, .r12, .r14, .r15, .rbp] : List Reg64).all (fun q => lf.S.reg q == some (.reg q)) &&
    ((List.range 4).all fun s => loadSym lf.S.mem 0 (1920 + 32 * a + 8 * s) 8 == nonceS s) &&
    writesWithin lf.S [(0, 1016, 1024), (0, 1056, 1120), (0, 1920 + 32 * a, 1952 + 32 * a)]

/-- The nonces' walk for lane `a` has one leaf, `fELeaf`'s. -/
def fEOk (a : Nat) : Bool :=
  match fE a with
  | some [lf] => fELeaf a lf
  | _ => false

theorem fE_ok : ∀ a < 25, fEOk a = true := by decide +kernel

theorem fE_some {a : Nat} (ha : a < 25) : ∃ lf, fE a = some [lf] ∧ fELeaf a lf = true := by
  have h := fE_ok a ha
  unfold fEOk at h
  split at h
  next lf hlf => exact ⟨lf, hlf, h⟩
  next => exact absurd h Bool.false_ne_true

/-- The count of states to test: four, or fewer at the range's end. -/
def minS : Sym := .ite (.not (.cmp .ult .W64 (.bin .sub .W64 (.reg .r15) (.reg .rbx)) (.lit 4)))
  (.lit 4) (.bin .sub .W64 (.reg .r15) (.reg .rbx))

/-- The count of states to test, times 8. -/
def cntS : Sym := .bin .shl .W32 minS (.lit 3)

theorem fF_ok : (fF.S0.reg .rax == some cntS && fF.S0.reg .rdx == some (.lit 0) &&
    ([.rbx, .r12, .r14, .r15, .rbp] : List Reg64).all (fun q => fF.S0.reg q == some (.reg q)) &&
    fF.S0.reg .rsp == some (.ptr 0 1024) && fF.S0.reg .r13 == some (.ptr 0 1920) &&
    ((List.range 4).all fun s => loadSym fF.S0.mem 0 (1056 + 8 * s) 8 == .load 0 (1984 + 8 * s) 8)) = true := by
  decide +kernel

theorem fF_ww : writesWithin fF.S0 [(0, 1056, 1120)] = true := by decide +kernel

theorem fF_reg : fF.S0.regions[0]? = some 2752 := by decide +kernel

theorem fA_reg : fA.S0.regions[0]? = some 56 := by decide +kernel

theorem fB_reg : fB.S0.regions[0]? = some 2752 := by decide +kernel

theorem fC_reg : fC.S2.regions[0]? = some 2752 := by decide +kernel

theorem fJ_bp : fJ.S0.reg .rbp = some (.reg .rbp) := by decide +kernel

/-- The test of state RDX's lane against the mask. -/
def testS : SBool := .cmp .eq .W64 (.bin .and .W64 (.loadx 0 1056 (.bin .mul .W64 (.reg .rdx) (.lit 8)) 8) (.reg .r14))
  (.lit 0)

/-- RBX four up, saturating. -/
def nextS : Sym := .ite (.cmp .addC .W64 (.lit 4) (.reg .rbx)) (.lit 18446744073709551615)
  (.bin .add .W64 (.lit 4) (.reg .rbx))

/-- RAX eight down. -/
def downS : Sym := .bin .add .W64 (.lit 18446744073709551608) (.reg .rax)

theorem fI_ok : (fI.S0.reg .r12 == some (.lit 1) && fI.S0.reg .rdx == some (.bin .add .W64 (.reg .rbx) (.reg .rdx)) &&
    fI.S1.reg .rdx == some (.bin .add .W64 (.reg .rdx) (.lit 1)) && fI.S1.reg .rax == some downS &&
    fI.S2.reg .rbx == some nextS && fI.S2.reg .rdi == some (.ptr 0 1920) && fI.S2.reg .rsi == some (.ptr 0 1120) &&
    ([fI.S0, fI.S1, fI.S2].all fun S => S.mem == [] && S.reg .rsp == some (.ptr 0 1024) &&
      ([.r14, .r15, .rbp] : List Reg64).all (fun q => S.reg q == some (.reg q))) &&
    fI.S1.reg .rbx == some (.reg .rbx) && fI.S1.reg .r12 == some (.reg .r12) && fI.S2.reg .r12 == some (.reg .r12) &&
    fI.S1.reg .r13 == some (.ptr 0 1920)) = true := by decide +kernel

theorem fJ_ok : (fJ.S0.reg .r12 == some (.lit 0) && fJ.S0.mem == []) = true := by decide +kernel

theorem fH_ok : (fH.S0.reg .rsp == some (.ptr 0 56) && fH.S0.reg .rbp == some (.load 0 40 8) &&
    fH.S0.reg .rbx == some (.load 0 0 8) && fH.S0.reg .r12 == some (.load 0 8 8) &&
    fH.S0.reg .r13 == some (.load 0 16 8) && fH.S0.reg .r14 == some (.load 0 24 8) &&
    fH.S0.reg .r15 == some (.load 0 32 8) && fH.S0.reg .rax == some (.reg .r12) &&
    fH.S0.reg .rdx == some (.reg .rdx) && fH.S0.mem == []) = true := by decide +kernel

/-! ## The search -/

section
variable [XHostV]

/-- The template with lane `a` replaced by `v`. -/
def setLane (T : KeccakState) (a : Nat) (v : UInt64) : KeccakState :=
  Vector.ofFn fun j => if j.val = a then v else lane T j.val

/-- Lane 2 of the permuted template with nonce `g` in lane `a`. -/
def lane2 (T : KeccakState) (a g : Nat) : BitVec 64 :=
  (lane (keccakF1600 (setLane T a (UInt64.ofBitVec (BitVec.ofNat 64 g)))) 2).toBitVec

/-- Nonce `g` passes: lane 2 zero under the mask. -/
abbrev good (T : KeccakState) (a : Nat) (mask : BitVec 64) (g : Nat) : Prop := lane2 T a g &&& mask = 0

/-- What the search needs of the frame `F`, the saves' area `S` and the tables, in memory `d`. -/
structure MemF (F S : BitVec 64) (d : DataMem) : Prop where
  fMap : Mapped d F 2752
  fNw : NoWrap F 2752
  fAl : F.toNat % 2 ^ 5 = 0
  sMap : Mapped d S 56
  sNw : NoWrap S 56
  fS : Apart F 2752 S 56
  rcAt : BytesAt d (tbl rcL) rcBytes
  rcNw : NoWrap (tbl rcL) 192
  m0At : BytesAt d (tbl m0L) (maskBytes 1)
  m0Nw : NoWrap (tbl m0L) 32
  m0Al : (tbl m0L).toNat % 2 ^ 5 = 0
  m1At : BytesAt d (tbl m1L) (maskBytes 7)
  m1Nw : NoWrap (tbl m1L) 32
  m1Al : (tbl m1L).toNat % 2 ^ 5 = 0
  fRc : Apart F 2752 (tbl rcL) 192
  fM0 : Apart F 2752 (tbl m0L) 32
  fM1 : Apart F 2752 (tbl m1L) 32
  rcM0 : Apart (tbl rcL) 192 (tbl m0L) 32
  rcM1 : Apart (tbl rcL) 192 (tbl m1L) 32
  m0M1 : Apart (tbl m0L) 32 (tbl m1L) 32

theorem MemF.of_frame {F S : BitVec 64} {d d' : DataMem} (hM : MemF F S d) (hs : SameOutside d d' (InRange F 2752))
    (hk : Kept d d') : MemF F S d' := by
  have f0 := hM.fNw
  have r0 := hM.rcNw
  have h0 := hM.m0Nw
  have h1 := hM.m1Nw
  have a4 := hM.fRc
  have a5 := hM.fM0
  have a6 := hM.fM1
  unfold NoWrap at f0 r0 h0 h1
  unfold Apart at a4 a5 a6
  refine { hM with fMap := hM.fMap.of_kept hk, sMap := hM.sMap.of_kept hk, rcAt := ?_, m0At := ?_, m1At := ?_ }
  · exact hM.rcAt.of_sameOutside hs fun i hi => by rw [rcBytes_length] at hi; range_omega
  · exact hM.m0At.of_sameOutside hs fun i hi => by rw [show (maskBytes 1).length = 32 by decide] at hi; range_omega
  · exact hM.m1At.of_sameOutside hs fun i hi => by rw [show (maskBytes 7).length = 32 by decide] at hi; range_omega

/-- What every point of the search keeps, against the entry machine `m`: the registers the search does not change,
the splat, lane `a`'s address, the saves and the return address, memory but the frame. -/
structure SFix (m : MachineData) (F : BitVec 64) (T : KeccakState) (a : Nat) (mask : BitVec 64) (e : Nat)
    (d : MachineData) : Prop where
  r15 : d.regs.get64 .r15 = BitVec.ofNat 64 e
  r14 : d.regs.get64 .r14 = mask
  rsp : rspOf d = F + BitVec.ofNat 64 1024
  rbp : d.regs.get64 .rbp = SA m + BitVec.ofNat 64 40
  df : d.df = false
  splat : ∀ j < 25, ∀ s < 4, word d.dmem (F + BitVec.ofNat 64 (1120 + (32 * j + 8 * s))) = (lane T j).toBitVec
  sl16 : word d.dmem (F + BitVec.ofNat 64 1040) = F + BitVec.ofNat 64 (1920 + 32 * a)
  saves : ∀ p ∈ saves, word d.dmem (SA m + BitVec.ofNat 64 p.2) = m.regs.get64 p.1
  ret : word d.dmem (SA m + BitVec.ofNat 64 48) = word m.dmem (rspOf m)
  mem : MemF F (SA m) d.dmem
  frame : SameOutside m.dmem d.dmem fun p => InRange F 2752 p ∨ InRange (SA m) 48 p
  kept : Kept m.dmem d.dmem

/-- The search loop's head, nonce `f` next. -/
structure LHead (k : Nat) (m : MachineData) (F : BitVec 64) (T : KeccakState) (a : Nat) (mask : BitVec 64)
    (s e f : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 39)
  ge : s ≤ f
  lt : f < e
  e64 : e < 2 ^ 64
  a25 : a < 25
  rbx : st.data.regs.get64 .rbx = BitVec.ofNat 64 f
  r12 : st.data.regs.get64 .r12 = 0
  rdi : st.data.regs.get64 .rdi = F + BitVec.ofNat 64 1920
  rsi : st.data.regs.get64 .rsi = F + BitVec.ofNat 64 1120
  fix : SFix m F T a mask e st.data
  none : ∀ g, s ≤ g → g < f → ¬good T a mask g

/-- The test loop's head, state `i` of `n` next, the four lanes 2 in the slots. -/
structure IHead (k : Nat) (m : MachineData) (F : BitVec 64) (T : KeccakState) (a : Nat) (mask : BitVec 64)
    (s e f i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 75)
  ge : s ≤ f
  lt : f < e
  e64 : e < 2 ^ 64
  a25 : a < 25
  ilt : i < min (e - f) 4
  rbx : st.data.regs.get64 .rbx = BitVec.ofNat 64 f
  r12 : st.data.regs.get64 .r12 = 0
  r13 : st.data.regs.get64 .r13 = F + BitVec.ofNat 64 1920
  rdx : st.data.regs.get64 .rdx = BitVec.ofNat 64 i
  rax : st.data.regs.get64 .rax = BitVec.ofNat 64 (8 * (min (e - f) 4 - i))
  fix : SFix m F T a mask e st.data
  lanes : ∀ j < 4, word st.data.dmem (F + BitVec.ofNat 64 (1056 + 8 * j)) = lane2 T a (f + j)
  none : ∀ g, s ≤ g → g < f + i → ¬good T a mask g

/-- At the return: the result, the saves, the return address. -/
structure Ret (k : Nat) (m : MachineData) (F : BitVec 64) (T : KeccakState) (a : Nat) (mask : BitVec 64)
    (s e : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 95)
  rbp : st.data.regs.get64 .rbp = SA m + BitVec.ofNat 64 40
  saves : ∀ p ∈ saves, word st.data.dmem (SA m + BitVec.ofNat 64 p.2) = m.regs.get64 p.1
  ret : word st.data.dmem (SA m + BitVec.ofNat 64 48) = word m.dmem (rspOf m)
  mem : MemF F (SA m) st.data.dmem
  frame : SameOutside m.dmem st.data.dmem fun p => InRange F 2752 p ∨ InRange (SA m) 48 p
  kept : Kept m.dmem st.data.dmem
  df : st.data.df = false
  res : (st.data.regs.get64 .r12 = 1 ∧ ∃ g, st.data.regs.get64 .rdx = BitVec.ofNat 64 g ∧ s ≤ g ∧ g < e ∧
      good T a mask g ∧ ∀ g', s ≤ g' → g' < g → ¬good T a mask g') ∨
    (st.data.regs.get64 .r12 = 0 ∧ ∀ g, s ≤ g → g < e → ¬good T a mask g)

/-- The search's environment: the frame. -/
abbrev EF (F : BitVec 64) (d : MachineData) (ret : BitVec 64) : Env := Env.ofMachine d [(F, 2752)] (fun _ => 0) ret

theorem wf_EF {F S : BitVec 64} {d : MachineData} (hM : MemF F S d.dmem) (ret : BitVec 64) : (EF F d ret).WF :=
  Env.wf_of ⟨⟨hM.fMap, hM.fNw⟩, trivial⟩ (List.pairwise_singleton _ _)

omit [XHostV] in
theorem ofNat_add_ofNat (a b : Nat) : BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) :=
  (BitVec.ofNat_add a b).symm

theorem SFix.of_same {m : MachineData} {F : BitVec 64} {T : KeccakState} {a : Nat} {mask : BitVec 64} {e : Nat}
    {d d' : MachineData} (h : SFix m F T a mask e d) (hd : d'.dmem = d.dmem) (h15 : d'.regs.get64 .r15 = d.regs.get64 .r15)
    (h14 : d'.regs.get64 .r14 = d.regs.get64 .r14) (hsp : rspOf d' = rspOf d)
    (hbp : d'.regs.get64 .rbp = d.regs.get64 .rbp) (hdf : d'.df = d.df) : SFix m F T a mask e d' :=
  ⟨h15.trans h.r15, h14.trans h.r14, hsp.trans h.rsp, hbp.trans h.rbp, hdf.trans h.df, hd ▸ h.splat, hd ▸ h.sl16,
    hd ▸ h.saves, hd ▸ h.ret, hd ▸ h.mem, hd ▸ h.frame, hd ▸ h.kept⟩

/-- The next nonces' first: four up, saturating. -/
theorem nextS_eval {E : Env} {f : Nat} (hf : f < 2 ^ 64) (hb : E.regs .rbx = BitVec.ofNat 64 f) :
    nextS.eval E = BitVec.ofNat 64 (if f + 4 < 2 ^ 64 then f + 4 else 2 ^ 64 - 1) := by
  simp only [nextS, Sym.eval, SBool.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64, hb]
  have hc : (BitVec.unsigned (4#64 + BitVec.ofNat 64 f) != (4#64).unsigned + (BitVec.ofNat 64 f).unsigned) =
      decide (¬f + 4 < 2 ^ 64) := by
    simp only [BitVec.unsigned, BitVec.toNat_add, BitVec.toNat_ofNat]
    by_cases h : f + 4 < 2 ^ 64
    · simp only [h, not_true_eq_false, decide_false, bne_eq_false_iff_eq]
      omega
    · simp only [h, not_false_eq_true, decide_true, bne_iff_ne, ne_eq]
      omega
  rw [hc]
  by_cases h : f + 4 < 2 ^ 64
  · simp only [h, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte, ofNat_add_ofNat, Nat.add_comm]
  · simp only [h, not_false_eq_true, decide_true, ↓reduceIte]

/-- **A test**: state `i` passes, or the next state, or past the four. -/
theorem test_turn {k : Nat} (hp : Placed code k) {m : MachineData} {F : BitVec 64} {T : KeccakState} {a : Nat}
    {mask : BitVec 64} {s e f i : Nat} (st : MachineState) (hH : IHead k m F T a mask s e f i st) :
    Eventually (stepX) (fun st' => (i + 1 < min (e - f) 4 ∧ IHead k m F T a mask s e f (i + 1) st') ∨
      Ret k m F T a mask s e st' ∨ LHead k m F T a mask s e (f + 4) st') st := by
  have hfx := hH.fix
  have hM := hfx.mem
  have f0 := hM.fNw
  unfold NoWrap at f0
  have hi := hH.ilt
  have he := hH.lt
  have he64 := hH.e64
  have hge := hH.ge
  have hwf := wf_EF hM 0
  have hm : Match (EF F st.data 0) S75 st.data := by
    have h0 : Match (EF F st.data 0) (init [2752] [(.rsp, .ptr 0 1024), (.r13, .ptr 0 1920)]) st.data :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨hfx.rsp.trans (eval_ptr rfl 1024).symm, hH.r13.trans (eval_ptr rfl 1920).symm,
        trivial⟩ trivial trivial trivial
    refine (h0.withAlign (r := 0) (k := 5) hM.fAl).withBound ?_
    show (st.data.regs.get64 .rdx).toNat < 4
    rw [hH.rdx, BitVec.toNat_ofNat]
    exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (by omega)
  have hld : (Sym.loadx 0 1056 (.bin .mul .W64 (.reg .rdx) (.lit 8)) 8).eval (EF F st.data 0) = lane2 T a (f + i) := by
    show (EF F st.data 0).load 0 (1056 + (BinOp.apply .mul .W64 (st.data.regs.get64 .rdx) (BitVec.ofNat 64 8)).toNat) 8 = _
    simp only [BinOp.apply, low_W64, ext_W64, hH.rdx]
    rw [ofNat_mul_ofNat (by omega) (by decide), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      show 1056 + i * 8 = 1056 + 8 * i by omega, load_eq (r := 0) rfl hM.fMap (by omega)]
    exact hH.lanes i (by omega)
  have hok := fI_ok
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_cons, List.all_nil, Bool.and_true] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hr12, hrdx0⟩, hrdx1⟩, hrax1⟩, hrbx2⟩, hrdi2⟩, hrsi2⟩, ⟨⟨⟨hm0, hsp0⟩, h140, h150, hbp0⟩,
    ⟨⟨hm1, hsp1⟩, h141, h151, hbp1⟩, ⟨⟨hm2, hsp2⟩, h142, h152, hbp2⟩⟩⟩, hrbx1⟩, h121⟩, h122⟩, h131⟩ := hok
  have hb : (Sym.bin .and .W64 (.loadx 0 1056 (.bin .mul .W64 (.reg .rdx) (.lit 8)) 8) (.reg .r14)).eval
      (EF F st.data 0) = lane2 T a (f + i) &&& mask := by
    show BinOp.apply .and .W64 ((Sym.loadx 0 1056 (.bin .mul .W64 (.reg .rdx) (.lit 8)) 8).eval _)
      ((Sym.reg .r14).eval (EF F st.data 0)) = _
    rw [hld, show (Sym.reg .r14).eval (EF F st.data 0) = mask from hfx.r14]
    simp only [BinOp.apply, low_W64, ext_W64]
  have htest : testS.eval (EF F st.data 0) = decide (good T a mask (f + i)) := by
    simp only [testS, SBool.eval, CmpOp.apply, low_W64, hb, good]
    rw [show (Sym.lit 0).eval (EF F st.data 0) = 0 from rfl]
    by_cases h : lane2 T a (f + i) &&& mask = 0#64 <;> simp [h]
  have hrsp : ∀ d : MachineData, rspOf d = (Sym.ptr 0 1024).eval (EF F st.data 0) → rspOf d = rspOf st.data :=
    fun d h => h.trans ((eval_ptr rfl 1024).trans hfx.rsp.symm)
  refine walk_then hp fI hwf (by walk_ret) hH.pc hm ⟨fun st1 ⟨hm1', hcc, hpc1⟩ => .done _ (.inr (.inl ?_)),
    fun st1 ⟨hm1', hcc, hpc1⟩ => .done _ (.inl ?_), fun st1 ⟨hm1', hcc, hpc1⟩ => .done _ (.inr (.inr ?_)),
    fun st1 ⟨hm1', hcc, hpc1⟩ => .done _ (.inr (.inl ?_)), trivial⟩
  · -- State `i` passes.
    have hd : st1.data.dmem = st.data.dmem := Match.dmem_eq hm1' hwf hm0
    have hc : testS.eval (EF F st.data 0) = true := hcc.1
    rw [htest, decide_eq_true_eq] at hc
    refine ⟨hpc1, (hm1'.regs .rbp _ hbp0).trans hfx.rbp, hd ▸ hfx.saves, hd ▸ hfx.ret, hd ▸ hfx.mem, hd ▸ hfx.frame, hd ▸ hfx.kept,
      hm1'.df.trans hfx.df, .inl ⟨(hm1'.regs .r12 _ hr12).trans rfl, f + i, ?_, by omega, by omega, hc,
      fun g' h1 h2 => hH.none g' h1 h2⟩⟩
    rw [hm1'.regs .rdx _ hrdx0]
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
    rw [show (EF F st.data 0).regs .rbx = _ from hH.rbx, show (EF F st.data 0).regs .rdx = _ from hH.rdx,
      ofNat_add_ofNat]
  · -- The next state.
    have hd : st1.data.dmem = st.data.dmem := Match.dmem_eq hm1' hwf hm1
    have hc1 : (SBool.not (SBool.cmp .eq .W64 downS (.lit 0))).eval (EF F st.data 0) = true := hcc.1
    have hc2 : testS.eval (EF F st.data 0) = false := hcc.2.1
    rw [htest, decide_eq_false_iff_not] at hc2
    have hdown : downS.eval (EF F st.data 0) = BitVec.ofNat 64 (8 * (min (e - f) 4 - (i + 1))) := by
      simp only [downS, Sym.eval, BinOp.apply, low_W64, ext_W64]
      rw [show (EF F st.data 0).regs .rax = _ from hH.rax]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Width.bits]
      omega
    simp only [SBool.eval, CmpOp.apply, low_W64, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq, hdown] at hc1
    have hi1 : i + 1 < min (e - f) 4 := by
      rcases Nat.lt_or_ge (i + 1) (min (e - f) 4) with h | h
      · exact h
      · exact absurd (by rw [show min (e - f) 4 - (i + 1) = 0 by omega]; rfl) hc1
    refine ⟨hi1, hpc1, hH.ge, hH.lt, hH.e64, hH.a25, hi1, (hm1'.regs .rbx _ hrbx1).trans hH.rbx,
      (hm1'.regs .r12 _ h121).trans hH.r12, (hm1'.regs .r13 _ h131).trans (eval_ptr rfl 1920), ?_,
      (hm1'.regs .rax _ hrax1).trans hdown,
      hfx.of_same hd (hm1'.regs .r15 _ h151) (hm1'.regs .r14 _ h141) (hrsp _ (hm1'.regs .rsp _ hsp1))
        (hm1'.regs .rbp _ hbp1) hm1'.df, hd ▸ hH.lanes, fun g h1 h2 => ?_⟩
    · rw [hm1'.regs .rdx _ hrdx1]
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
      rw [show (EF F st.data 0).regs .rdx = _ from hH.rdx, ofNat_add_ofNat]
    · rcases Nat.lt_or_ge g (f + i) with h | h
      · exact hH.none g h1 h
      · obtain rfl : g = f + i := by omega
        exact hc2
  · -- Past the four, to the loop's head.
    have hd : st1.data.dmem = st.data.dmem := Match.dmem_eq hm1' hwf hm2
    have hc1 : (SBool.cmp .ult .W64 nextS (.reg .r15)).eval (EF F st.data 0) = true := hcc.1
    have hc2 : (SBool.not (SBool.cmp .eq .W64 downS (.lit 0))).eval (EF F st.data 0) = false := hcc.2.1
    have hc3 : testS.eval (EF F st.data 0) = false := hcc.2.2.1
    rw [htest, decide_eq_false_iff_not] at hc3
    have hnext := nextS_eval (E := EF F st.data 0) (by omega) hH.rbx
    simp only [SBool.eval, CmpOp.apply, low_W64, BitVec.ult, decide_eq_true_eq, hnext] at hc1
    rw [show (Sym.reg .r15).eval (EF F st.data 0) = _ from hfx.r15] at hc1
    simp only [BitVec.toNat_ofNat, Width.bits, Nat.mod_eq_of_lt he64] at hc1
    have h4 : f + 4 < 2 ^ 64 ∧ f + 4 < e := by
      by_cases h : f + 4 < 2 ^ 64
      · simp only [h, ↓reduceIte, Nat.mod_eq_of_lt h] at hc1; exact ⟨h, hc1⟩
      · simp only [h, ↓reduceIte] at hc1; omega
    have hdz : downS.eval (EF F st.data 0) = 0 := by
      simp only [SBool.eval, Bool.not_eq_false', beq_iff_eq, CmpOp.apply, low_W64] at hc2
      exact hc2
    have hn : i + 1 = min (e - f) 4 := by
      simp only [downS, Sym.eval, BinOp.apply, low_W64, ext_W64] at hdz
      rw [show (EF F st.data 0).regs .rax = _ from hH.rax] at hdz
      have := congrArg BitVec.toNat hdz
      rw [show (0 : BitVec 64).toNat = 0 from rfl] at this
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Width.bits] at this
      omega
    refine ⟨hpc1, by omega, h4.2, hH.e64, hH.a25, ?_, (hm1'.regs .r12 _ h122).trans hH.r12,
      (hm1'.regs .rdi _ hrdi2).trans (eval_ptr rfl 1920), (hm1'.regs .rsi _ hrsi2).trans (eval_ptr rfl 1120),
      hfx.of_same hd (hm1'.regs .r15 _ h152) (hm1'.regs .r14 _ h142) (hrsp _ (hm1'.regs .rsp _ hsp2))
        (hm1'.regs .rbp _ hbp2) hm1'.df, fun g h1 h2 => ?_⟩
    · rw [hm1'.regs .rbx _ hrbx2, hnext]
      simp only [h4.1, ↓reduceIte]
    · rcases Nat.lt_or_ge g (f + i) with h | h
      · exact hH.none g h1 h
      · obtain rfl : g = f + i := by omega
        exact hc3
  · -- Past the four and the range.
    have hd : st1.data.dmem = st.data.dmem := Match.dmem_eq hm1' hwf hm2
    have hc1 : (SBool.cmp .ult .W64 nextS (.reg .r15)).eval (EF F st.data 0) = false := hcc.1
    have hc2 : (SBool.not (SBool.cmp .eq .W64 downS (.lit 0))).eval (EF F st.data 0) = false := hcc.2.1
    have hc3 : testS.eval (EF F st.data 0) = false := hcc.2.2.1
    rw [htest, decide_eq_false_iff_not] at hc3
    have hnext := nextS_eval (E := EF F st.data 0) (by omega) hH.rbx
    simp only [SBool.eval, CmpOp.apply, low_W64, BitVec.ult, decide_eq_false_iff_not, hnext] at hc1
    rw [show (Sym.reg .r15).eval (EF F st.data 0) = _ from hfx.r15] at hc1
    simp only [BitVec.toNat_ofNat, Width.bits, Nat.mod_eq_of_lt he64] at hc1
    have h4 : e ≤ f + 4 := by
      by_cases h : f + 4 < 2 ^ 64
      · simp only [h, ↓reduceIte, Nat.mod_eq_of_lt h] at hc1; omega
      · omega
    have hdz : downS.eval (EF F st.data 0) = 0 := by
      simp only [SBool.eval, Bool.not_eq_false', beq_iff_eq, CmpOp.apply, low_W64] at hc2
      exact hc2
    have hn : i + 1 = min (e - f) 4 := by
      simp only [downS, Sym.eval, BinOp.apply, low_W64, ext_W64] at hdz
      rw [show (EF F st.data 0).regs .rax = _ from hH.rax] at hdz
      have := congrArg BitVec.toNat hdz
      rw [show (0 : BitVec 64).toNat = 0 from rfl] at this
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Width.bits] at this
      omega
    refine ⟨hpc1, (hm1'.regs .rbp _ hbp2).trans hfx.rbp, hd ▸ hfx.saves, hd ▸ hfx.ret, hd ▸ hfx.mem, hd ▸ hfx.frame, hd ▸ hfx.kept,
      hm1'.df.trans hfx.df, .inr ⟨(hm1'.regs .r12 _ h122).trans hH.r12, fun g h1 h2 => ?_⟩⟩
    rcases Nat.lt_or_ge g (f + i) with h | h
    · exact hH.none g h1 h
    · obtain rfl : g = f + i := by omega
      exact hc3

omit [XHostV] in
/-- A word of a copy is the source's word. -/
theorem word_of_copy {d d' : DataMem} {x y : BitVec 64} {n : Nat} (h : bytesOf d' x n = bytesOf d y n)
    (hx : Mapped d' x n) (hy : Mapped d y n) {o : Nat} (ho : o + 8 ≤ n) :
    word d' (x + BitVec.ofNat 64 o) = word d (y + BitVec.ofNat 64 o) := by
  have hb : ∀ i < n, (d'.get? (x + BitVec.ofNat 64 i)).getD 0 = (d.get? (y + BitVec.ofNat 64 i)).getD 0 :=
    fun i hi => by
      have := congrArg (fun l => l[i]?) h
      simpa [bytesOf, hi] using this
  have hsome : ∀ (d : DataMem) (z : BitVec 64), Mapped d z n → ∀ i < n,
      d.get? (z + BitVec.ofNat 64 i) = some ((d.get? (z + BitVec.ofNat 64 i)).getD 0) := fun d z hz i hi => by
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hz i hi)
    rw [hv]; rfl
  unfold word
  rw [loadInt_of_get? d' _ 8 (fun i => (d.get? (y + BitVec.ofNat 64 (o + i))).getD 0) fun i hi => by
      rw [add_ofNat, hsome d' x hx (o + i) (by omega), hb (o + i) (by omega)],
    loadInt_of_get? d _ 8 (fun i => (d.get? (y + BitVec.ofNat 64 (o + i))).getD 0) fun i hi => by
      rw [add_ofNat]; exact hsome d y hy (o + i) (by omega)]

end

end

end X86.Pilot.FirstNonce
