module

public import X86.Pilot.KeccakOutputs
public import X86.Pilot.Memcpy
public import X86.Code.F.Lanes_first_nonce
public meta import X86.Code.F.Lanes_first_nonce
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

open X86.Sym X86.Model.Keccak X86.Code.F.Lanes_first_nonce
open X86.Pilot.KeccakF (rcL rcBytes rcBytes_length tbl lanesAt)
open X86.Pilot.PermuteAvx2 (m0L m1L maskBytes)
open X86.Pilot.KeccakOutputs (SP1 SP3 alS add_ofNat ofNat_mul_ofNat ofNat_sub_ofNat ofNat_toNat64 and_m32 permL)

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

/-- The nonces' walk for lane `a`: to `permute`'s call, the nonces in lane `a`, nothing else changed but the slots. -/
def fEOk (a : Nat) : Bool :=
  match fE a with
  | some [lf] => lf.stop == .call permL 62 && lf.S.reg .rdi == some (.ptr 0 1920) &&
      lf.S.reg .rsp == some (.ptr 0 1016) && lf.S.reg .r13 == some (.ptr 0 1920) &&
      ([.rbx, .r12, .r14, .r15, .rbp] : List Reg64).all (fun q => lf.S.reg q == some (.reg q)) &&
      ((List.range 4).all fun s => loadSym lf.S.mem 0 (1920 + 32 * a + 8 * s) 8 == nonceS s) &&
      writesWithin lf.S [(0, 1016, 1024), (0, 1056, 1120), (0, 1920 + 32 * a, 1952 + 32 * a)]
  | _ => false

theorem fE_ok : ∀ a < 25, fEOk a = true := by decide +kernel

/-- The count of states to test, times 8. -/
def cntS : Sym := .bin .shl .W32 (.ite (.not (.cmp .ult .W64 (.bin .sub .W64 (.reg .r15) (.reg .rbx)) (.lit 4)))
  (.lit 4) (.bin .sub .W64 (.reg .r15) (.reg .rbx))) (.lit 3)

theorem fF_ok : (fF.S0.reg .rax == some cntS && fF.S0.reg .rdx == some (.lit 0) &&
    ([.rbx, .r12, .r14, .r15, .rbp] : List Reg64).all (fun q => fF.S0.reg q == some (.reg q)) &&
    fF.S0.reg .rsp == some (.ptr 0 1024) && fF.S0.reg .r13 == some (.ptr 0 1920) &&
    ((List.range 4).all fun s => loadSym fF.S0.mem 0 (1056 + 8 * s) 8 == .load 0 (1984 + 8 * s) 8)) = true := by
  decide +kernel

theorem fF_ww : writesWithin fF.S0 [(0, 1056, 1120)] = true := by decide +kernel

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

end

end X86.Pilot.FirstNonce
