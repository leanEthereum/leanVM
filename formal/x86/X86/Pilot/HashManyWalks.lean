module

public import X86.Pilot.HashManyModel
public import X86.Code.F.Lanes_hash_many_from_state_uninit_ef7f690a
public meta import X86.Code.F.Lanes_hash_many_from_state_uninit_ef7f690a
public meta import X86.Sym

/-!
# Pilot: `hash_many_from_state_uninit`'s walks

The frame is region 0 from `G` (1024 below the aligned RSP, so that the calls' return addresses are in it; 2112 bytes
up to the state's lanes, 2944 with them), the pushes region 1. A walk reading a lane word at a computed address has it
as a region of its own, by an alias: the absorbed words (`laneA`), lane `i` of the state (`stA`), the digest's slot.
The partial words' loop runs with its index concrete (`wU`), the padding with the tail's word count (`wV`).
-/

namespace X86.Pilot.HashMany

open X86.Sym X86.Code.F.Lanes_hash_many_from_state_uninit_ef7f690a
open X86.Pilot.HashFromState (hiS blkS)

@[expose] public section

/-- The `END_BIT` constant, region 2 of the setup's walk. -/
def endW : List Write := [⟨2, 0, 8, .lit 9223372036854775808⟩]
theorem endW_ok : knownOk 2 endBytes endW = true := by decide

def z4 : VSym := .lanes4 (.lit 0) (.lit 0) (.lit 0) (.lit 0)

/-- The callee-saved registers but `ex`, untouched. -/
def keepR (S : SState) (l : List Reg64) : Bool := l.all fun q => S.reg q == some (.reg q)

/-- At the entry: the pushes and the return address, 56 bytes from RSP - 48 (region 0). -/
def SE : SState := init [56] [(.rsp, .ptr 0 48)]
/-- After the alignment: the frame, the pushes, the `END_BIT` constant. -/
def SP : SState := ((init [2112, 56, 8] [(.rsp, .ptr 0 1024)] [(endL, 2)]).withAlign 0 5).withKnownList endW
/-- The frame below the state's lanes and the pushes. -/
def SF : SState := (init [2112, 56] [(.rsp, .ptr 0 1024)]).withAlign 0 5
/-- The broadcast: the state at R15 (region 2). -/
def SS : SState := (init [2112, 56, 200] [(.rsp, .ptr 0 1024), (.r15, .ptr 2 0)]).withAlign 0 5
/-- The padding: the whole frame, lane `w` of the state at R14, lane `w` with the partial words in YMM0. -/
def SV (w : Nat) : SState := ((init [2944, 56] [(.rsp, .ptr 0 1024), (.r14, .ptr 0 (2112 + 32 * w))]).withAlign 0
  5).setVReg .mm0 (some (.lanes4 (.var 0) (.var 1) (.var 2) (.var 3)))
/-- The scatter: the whole frame, the group's digests at RBX (region 2). -/
def SO : SState := (init [2944, 56, 128] [(.rsp, .ptr 0 1024), (.rbx, .ptr 2 0)]).withAlign 0 5
/-- A remaining input's digest: its slot, read from the frame's word 16 (region 2). -/
def SD : SState := ((init [2112, 56, 32] [(.rsp, .ptr 0 1024)]).withAlias (.load 0 1040 8) 2 0).withAlign 0 5
/-- The epilogue: the pushes from RBP - 40. -/
def SX : SState := init [56] [(.rbp, .ptr 0 40)]
/-- A partial word's slot at 288 + 8 l: the loop's index at the frame's words 48 and 16. -/
def SU (l : Nat) : SState := ((init [2112, 56] [(.rsp, .ptr 0 1024)]).withAlign 0 5).withKnownList
  [⟨0, 1072, 8, .lit (8 * l)⟩, ⟨0, 1040, 8, .lit (8 * l + 8)⟩]

-- The pushes and the alignment.
sym_walk wE := run code jumps [10] 0 SE
-- The asserts and the frame's words, to the groups or past them.
sym_walk wP := run code jumps [72, 304] 10 SP
-- A group's head, to `memset`.
sym_walk wG := run code jumps [72, 304] 72 SF
-- The broadcast, to `memcpy`.
sym_walk wS := run code jumps [] 92 SS
-- To the first block or past the blocks.
sym_walk wM := run code jumps [207, 107] 105 SF
-- Back from a block's permutation, to the next or past the blocks.
sym_walk wK2 := run code jumps [207, 107] 240 SF
-- To the tail's words or past them.
sym_walk wC := run code jumps [117, 147] 107 SF
-- The scatter, to the next group or past the groups.
sym_walk wF := run code jumps [72, 304] 260 SO
-- To the remaining inputs or the epilogue.
sym_walk wR := run code jumps [356, 324] 304 SF
-- A remaining input, to `hash_from_state`.
sym_walk wQ := run code jumps [356, 324] 324 SF
-- Its digest copied, to the next or the epilogue.
sym_walk wQ2 := run code jumps [356, 324] 349 SD
-- The epilogue.
sym_walk wX := run code jumps [] 356 SX
-- A partial word's `memcpy`.
sym_walk wT := run code jumps [160, 251] 160 SF
-- The last partial word stored, to the padding.
sym_walk wU3 := run code jumps [160, 251] 177 (SU 3)

/-- A partial word stored, `l < 3`. -/
def wU (l : Nat) : Option (List Leaf) := run code jumps [160, 251] 177 (SU l)
/-- The padding and the last permutation's call. -/
def wV (w : Nat) : Option (List Leaf) := run code jumps [] 251 (SV w)

/-! ## The setup -/

def alS : Sym := .bin .sub .W64 (.bin .and .W64 (.ptr 0 0) (.lit 18446744073709551584)) (.lit 1920)

theorem wE_ok : (wE.S0.reg .rsp == some alS && wE.S0.reg .rbp == some (.ptr 0 40) &&
    keepR wE.S0 [.rdi, .rsi, .rdx, .rcx, .r8, .r9, .rbx, .r12, .r13, .r14, .r15] &&
    loadSym wE.S0.mem 0 0 8 == .reg .rbx && loadSym wE.S0.mem 0 8 8 == .reg .r12 &&
    loadSym wE.S0.mem 0 16 8 == .reg .r13 && loadSym wE.S0.mem 0 24 8 == .reg .r14 &&
    loadSym wE.S0.mem 0 32 8 == .reg .r15 && loadSym wE.S0.mem 0 40 8 == .reg .rbp &&
    writesWithin wE.S0 [(0, 0, 48)] && wE.S0.regions == [56]) = true := by decide +kernel

def tlS : Sym := .bin .sub .W64 (.reg .rdx) blkS
def ptS : Sym := .bin .and .W32 (.un .trunc .W32 tlS) (.lit 7)
def w32S : Sym := .bin .and .W32 (.un .trunc .W32 (.bin .mul .W64 tlS (.lit 4))) (.lit 992)
def w8S : Sym := .bin .and .W32 tlS (.lit 248)
def l5S : Sym := .bin .add .W64 (.reg .rdx) (.bin .mul .W64 (.reg .rdx) (.lit 4))
def l5R : Sym := .bin .add .W64 (.reg .r12) (.bin .mul .W64 (.reg .r12) (.lit 4))
def padS : Sym := .bin .shl .W64 (.lit 1) (.un .trunc .W32 (.bin .mul .W64 ptS (.lit 8)))
def endS : Sym := .lit 9223372036854775808

/-- The frame's words the setup writes, from `G`. -/
def slotsP : List (Nat × Sym) :=
  [(1048, ptS), (1088, .bin .add .W64 (.lit 1088) (.bin .add .W64 (.ptr 0 1024) w32S)), (1096, .reg .r9),
    (1104, .bin .shr .W64 (.reg .r9) (.lit 5)), (1112, .reg .rsi), (1120, .reg .rdi), (1128, .reg .r8),
    (1144, .bin .sub .W64 (.bin .sub .W64 l5S w8S) blkS), (1152, .bin .add .W64 blkS w8S),
    (1160, .bin .sub .W64 l5S blkS), (1168, blkS), (1176, w32S), (1208, .bin .shr .W64 hiS (.lit 7)),
    (1248, endS), (1256, endS), (1264, endS), (1272, endS), (1280, padS), (1288, padS), (1296, padS), (1304, padS),
    (1064, .reg .rdi), (1080, .bin .add .W64 (.reg .rdi) blkS)]

/-- The groups' bytes of digests, `out.len()` rounded down to 128. -/
def maskS : Sym := .bin .and .W64 (.lit 9223372036854775680) (.reg .r9)

theorem wP_0 : wP.S0.mem.length = 2 := by decide +kernel

theorem wP_2 : (wP.S2.reg .rsp == some (.ptr 0 1024) && wP.S2.reg .r12 == some (.reg .rdx) &&
    wP.S2.reg .r15 == some (.reg .rcx) && wP.S2.reg .rsi == some (.reg .rsi) &&
    keepR wP.S2 [.rbx, .rbp, .r13, .r14] && loadSym wP.S2.mem 0 1096 8 == .reg .r9 &&
    loadSym wP.S2.mem 0 1104 8 == .bin .shr .W64 (.reg .r9) (.lit 5) && loadSym wP.S2.mem 0 1112 8 == .reg .rsi &&
    loadSym wP.S2.mem 0 1120 8 == .reg .rdi && loadSym wP.S2.mem 0 1128 8 == .reg .r8 &&
    writesWithin wP.S2 [(0, 1096, 1136)] && wP.S2.regions == [2112, 56, 8]) = true := by decide +kernel

theorem wP_3 : (wP.S3.reg .rsp == some (.ptr 0 1024) && wP.S3.reg .rdx == some (.lit 0) &&
    wP.S3.reg .rdi == some maskS && wP.S3.reg .rbx == some (.reg .r8) && wP.S3.reg .r12 == some (.reg .rdx) &&
    wP.S3.reg .r13 == some (.bin .mul .W64 (.reg .rdx) (.lit 4)) && wP.S3.reg .r15 == some (.reg .rcx) &&
    wP.S3.reg .rsi == some (.reg .rsi) && keepR wP.S3 [.rbp] &&
    slotsP.all (fun p => loadSym wP.S3.mem 0 p.1 8 == p.2) &&
    writesWithin wP.S3 [(0, 1048, 1312)] && wP.S3.regions == [2112, 56, 8]) = true := by decide +kernel

/-! ## A group -/

theorem wG_2 : (wG.S2.reg .rdi == some (.ptr 0 1312) && wG.S2.reg .rsi == some (.lit 0) &&
    wG.S2.reg .rdx == some (.lit 800) && wG.S2.reg .rsp == some (.ptr 0 1016) &&
    keepR wG.S2 [.rbx, .rbp, .r12, .r13, .r14, .r15] &&
    loadSym wG.S2.mem 0 1192 8 == .bin .add .W64 (.reg .rdx) (.lit 1) &&
    loadSym wG.S2.mem 0 1200 8 == .bin .add .W64 (.lit 18446744073709551488) (.reg .rdi) &&
    loadSym wG.S2.mem 0 1184 8 == .bin .add .W64 (.reg .rbx) (.lit 128) &&
    writesWithin wG.S2 [(0, 1016, 1024), (0, 1184, 1208)] && wG.S2.regions == [2112, 56]) = true := by
  decide +kernel

theorem wG_mem : (wG.S0.mem == [] && wG.S1.mem == []) = true := by decide +kernel

theorem wS_ok : (wS.S0.reg .rdi == some (.ptr 0 2112) && wS.S0.reg .rsi == some (.ptr 0 1312) &&
    wS.S0.reg .rdx == some (.lit 800) && wS.S0.reg .rsp == some (.ptr 0 1016) &&
    keepR wS.S0 [.rbx, .rbp, .r12, .r13, .r14] && wS.S0.reg .r15 == some (.ptr 2 0) &&
    ((List.range 25).all fun j => (List.range 4).all fun s =>
      loadSym wS.S0.mem 0 (1312 + 32 * j + 8 * s) 8 == .load 2 (8 * j) 8) &&
    writesWithin wS.S0 [(0, 1016, 1024), (0, 1312, 2112)] && wS.S0.regions == [2112, 56, 200]) = true := by
  decide +kernel

theorem wM_0 : (wM.S0.reg .rax == some (.lit 0) && wM.S0.reg .rcx == some l5R &&
    wM.S0.reg .rdx == some (.load 0 1064 8) && wM.S0.reg .rdi == some (.lit 0) &&
    wM.S0.reg .r14 == some (.load 0 1064 8) && wM.S0.reg .rsp == some (.ptr 0 1024) &&
    keepR wM.S0 [.rbx, .rbp, .r12, .r13, .r15] && wM.S0.vreg .mm1 == some z4 &&
    loadSym wM.S0.mem 0 1072 8 == l5R && loadSym wM.S0.mem 0 1040 8 == .lit 0 &&
    loadSym wM.S0.mem 0 1216 8 == .lit 1 &&
    writesWithin wM.S0 [(0, 1040, 1048), (0, 1072, 1080), (0, 1216, 1224)] &&
    wM.S0.regions == [2112, 56]) = true := by decide +kernel

theorem wM_1 : (wM.S1.mem == [] && wM.S1.reg .rsp == some (.ptr 0 1024) &&
    keepR wM.S1 [.rbx, .rbp, .r12, .r13, .r14, .r15]) = true := by decide +kernel

theorem wK2_0 : (wK2.S0.reg .rax == some (.bin .add .W64 (.lit 136) (.load 0 1040 8)) &&
    wK2.S0.reg .rcx == some (.bin .add .W64 (.lit 18446744073709551480) (.load 0 1072 8)) &&
    wK2.S0.reg .rdx == some (.bin .add .W64 (.lit 136) (.reg .r14)) && wK2.S0.reg .rdi == some (.lit 0) &&
    wK2.S0.reg .r14 == some (.bin .add .W64 (.lit 136) (.reg .r14)) && wK2.S0.reg .rsp == some (.ptr 0 1024) &&
    keepR wK2.S0 [.rbx, .rbp, .r12, .r13, .r15] && wK2.S0.vreg .mm1 == some z4 &&
    loadSym wK2.S0.mem 0 1072 8 == .bin .add .W64 (.lit 18446744073709551480) (.load 0 1072 8) &&
    loadSym wK2.S0.mem 0 1040 8 == .bin .add .W64 (.lit 136) (.load 0 1040 8) &&
    loadSym wK2.S0.mem 0 1216 8 == .bin .add .W64 (.load 0 1216 8) (.lit 1) &&
    writesWithin wK2.S0 [(0, 1040, 1048), (0, 1072, 1080), (0, 1216, 1224)] &&
    wK2.S0.regions == [2112, 56]) = true := by decide +kernel

theorem wK2_1 : (wK2.S1.mem == [] && wK2.S1.reg .rsp == some (.ptr 0 1024) &&
    keepR wK2.S1 [.rbx, .rbp, .r12, .r13, .r15]) = true := by decide +kernel

theorem wC_0 : (wC.S0.mem == [] && wC.S0.reg .rsp == some (.ptr 0 1024) &&
    wC.S0.reg .r14 == some (.load 0 1088 8) &&
    keepR wC.S0 [.rbx, .rbp, .r12, .r13, .r15] && wC.S0.vreg .mm1 == some z4) = true := by decide +kernel

theorem wC_1 : (wC.S1.mem == [] && wC.S1.reg .rsp == some (.ptr 0 1024) &&
    wC.S1.reg .r14 == some (.load 0 1088 8) && wC.S1.reg .rax == some (.load 0 1168 8) &&
    wC.S1.reg .rcx == some (.load 0 1160 8) && wC.S1.reg .rdx == some (.load 0 1080 8) &&
    wC.S1.reg .rdi == some (.ptr 0 2112) && keepR wC.S1 [.rbx, .rbp, .r12, .r13, .r15] &&
    wC.S1.vreg .mm1 == some z4) = true := by decide +kernel

/-! ## The partial words -/

theorem wT_2 : (wT.S2.reg .rdi == some (.ptr 0 1136) &&
    wT.S2.reg .rsi == some (.bin .add .W64 (.load 0 1064 8) (.reg .r15)) &&
    wT.S2.reg .rdx == some (.load 0 1048 8) && wT.S2.reg .rsp == some (.ptr 0 1016) &&
    wT.S2.reg .r14 == some (.bin .sub .W64 (.reg .r14) (.reg .r12)) &&
    wT.S2.reg .r15 == some (.bin .add .W64 (.reg .r12) (.reg .r15)) && keepR wT.S2 [.rbx, .rbp, .r12, .r13] &&
    loadSym wT.S2.mem 0 1072 8 == .reg .rax && loadSym wT.S2.mem 0 1040 8 == .bin .add .W64 (.reg .rax) (.lit 8) &&
    loadSym wT.S2.mem 0 1136 8 == .lit 0 &&
    writesWithin wT.S2 [(0, 1016, 1024), (0, 1040, 1048), (0, 1072, 1080), (0, 1136, 1144)] &&
    wT.S2.regions == [2112, 56]) = true := by decide +kernel

/-- The leaf of partial word `l < 3`'s store: back at the loop's head, the word at 288 + 8 l. -/
def uLeaf (l : Nat) (lf : Leaf) : Bool :=
  lf.stop == .at 160 && lf.S.regions == [2112, 56] && lf.S.reg .rsp == some (.ptr 0 1024) &&
    lf.S.reg .rax == some (.lit (8 * l + 8)) && lf.S.reg .rcx == some (.load 0 1048 8) &&
    keepR lf.S [.rbx, .rbp, .r12, .r13, .r14, .r15] && loadSym lf.S.mem 0 (1312 + 8 * l) 8 == .load 0 1136 8 &&
    writesWithin lf.S [(0, 1312 + 8 * l, 1320 + 8 * l)]

def uOk (l : Nat) : Bool :=
  match wU l with
  | some [lf] => uLeaf l lf
  | _ => false

theorem u_ok : ∀ l < 3, uOk l = true := by decide +kernel

theorem wU_some {l : Nat} (hl : l < 3) : ∃ lf, wU l = some [lf] ∧ uLeaf l lf = true := by
  have h := u_ok l hl
  unfold uOk at h
  split at h
  next lf hlf => exact ⟨lf, hlf, h⟩
  next => exact absurd h Bool.false_ne_true

/-- The partial words XORed into lane `w`. -/
def xw : VSym := .lanes4 (.bin .xor .W64 (.load 0 1216 8) (.load 0 1312 8))
  (.bin .xor .W64 (.load 0 1224 8) (.load 0 1320 8)) (.bin .xor .W64 (.load 0 1232 8) (.load 0 1328 8))
  (.bin .xor .W64 (.load 0 1240 8) (.load 0 1136 8))

theorem wU3_ok : (wU3.S0.reg .rsp == some (.ptr 0 1024) && wU3.S0.reg .r14 == some (.load 0 1088 8) &&
    wU3.S0.reg .r15 == some (.load 0 1056 8) && keepR wU3.S0 [.rbx, .rbp, .r12, .r13] &&
    wU3.S0.vreg .mm0 == some xw && loadSym wU3.S0.mem 0 1336 8 == .load 0 1136 8 &&
    writesWithin wU3.S0 [(0, 1336, 1344)] && wU3.S0.regions == [2112, 56]) = true := by decide +kernel

/-- The padding's leaf for `w` words: lane `w` with the partial words and the padding byte, then `END_BIT` into
lane 16. -/
def vLeaf (w : Nat) (lf : Leaf) : Bool :=
  lf.conds == [] && lf.stop == .call permL 260 && lf.S.regions == [2944, 56] &&
    lf.S.reg .rdi == some (.ptr 0 2112) && lf.S.reg .rsp == some (.ptr 0 1016) &&
    keepR lf.S [.rbx, .rbp, .r12, .r13, .r15] &&
    ((List.range 4).all fun s => if w < 16 then
        loadSym lf.S.mem 0 (2112 + 32 * w + 8 * s) 8 == .bin .xor .W64 (.var s) (.load 0 (1280 + 8 * s) 8) &&
        loadSym lf.S.mem 0 (2624 + 8 * s) 8 == .bin .xor .W64 (.load 0 (1248 + 8 * s) 8) (.load 0 (2624 + 8 * s) 8)
      else loadSym lf.S.mem 0 (2624 + 8 * s) 8 ==
        .bin .xor .W64 (.load 0 (1248 + 8 * s) 8) (.bin .xor .W64 (.var s) (.load 0 (1280 + 8 * s) 8))) &&
    writesWithin lf.S [(0, 1016, 1024), (0, 2112 + 32 * w, 2144 + 32 * w), (0, 2624, 2656)]

def vOk (w : Nat) : Bool :=
  match wV w with
  | some [lf] => vLeaf w lf
  | _ => false

theorem v_ok : ∀ w < 17, vOk w = true := by decide +kernel

theorem wV_some {w : Nat} (hw : w < 17) : ∃ lf, wV w = some [lf] ∧ vLeaf w lf = true := by
  have h := v_ok w hw
  unfold vOk at h
  split at h
  next lf hlf => exact ⟨lf, hlf, h⟩
  next => exact absurd h Bool.false_ne_true

/-! ## The scatter -/

theorem wF_ok : (wF.S0.reg .rsp == some (.ptr 0 1024) && wF.S0.reg .rbx == some (.load 0 1184 8) &&
    wF.S0.reg .rdx == some (.load 0 1192 8) && wF.S0.reg .rdi == some (.load 0 1200 8) &&
    wF.S0.reg .rsi == some (.load 0 1112 8) && keepR wF.S0 [.rbp, .r12, .r13, .r15] &&
    loadSym wF.S0.mem 0 1064 8 == .bin .add .W64 (.reg .r13) (.load 0 1064 8) &&
    loadSym wF.S0.mem 0 1080 8 == .bin .add .W64 (.reg .r13) (.load 0 1080 8) &&
    ((List.range 4).all fun s => (List.range 4).all fun j =>
      loadSym wF.S0.mem 2 (32 * s + 8 * j) 8 == .load 0 (2112 + 32 * j + 8 * s) 8) &&
    writesWithin wF.S0 [(0, 1064, 1072), (0, 1080, 1088), (0, 1312, 1568), (2, 0, 128)] &&
    wF.S0.regions == [2944, 56, 128]) = true := by decide +kernel

/-! ## The remaining inputs -/

def nmS : Sym := .bin .and .W64 (.lit 288230376151711740) (.load 0 1104 8)

theorem wR_0 : (wR.S0.reg .rsp == some (.ptr 0 1024) && keepR wR.S0 [.rbp] &&
    loadSym wR.S0.mem 0 1056 8 == .reg .r15 &&
    writesWithin wR.S0 [(0, 1056, 1064)]) = true := by decide +kernel

theorem wR_1 : (wR.S1.reg .rsp == some (.ptr 0 1024) && keepR wR.S1 [.rbp, .r12] &&
    wR.S1.reg .rcx == some nmS && wR.S1.reg .rbx == some (.bin .and .W32 (.load 0 1096 8) (.lit 127)) &&
    wR.S1.reg .r13 == some (.bin .shl .W64 (.bin .mul .W64 (.bin .shr .W64 (.load 0 1096 8) (.lit 7)) (.reg .r12))
      (.lit 2)) &&
    wR.S1.reg .r14 == some (.bin .add .W64 (.reg .rsi) (.bin .mul .W64 (.bin .sub .W64 (.lit 1) nmS) (.reg .r12))) &&
    wR.S1.reg .r15 == some (.bin .and .W64 (.load 0 1096 8) (.lit 18446744073709551488)) &&
    wR.S1.reg .rsi == some (.reg .rsi) && loadSym wR.S1.mem 0 1056 8 == .reg .r15 &&
    writesWithin wR.S1 [(0, 1056, 1064)]) = true := by decide +kernel

theorem wQ_4 : (wQ.S4.reg .rdi == some (.ptr 0 1312) &&
    wQ.S4.reg .rsi == some (.bin .add .W64 (.load 0 1120 8) (.reg .r13)) &&
    wQ.S4.reg .rdx == some (.reg .r12) && wQ.S4.reg .rcx == some (.load 0 1056 8) &&
    wQ.S4.reg .rsp == some (.ptr 0 1016) && keepR wQ.S4 [.rbp, .r12] &&
    wQ.S4.reg .rbx == some (.bin .add .W64 (.lit 18446744073709551584) (.reg .rbx)) &&
    wQ.S4.reg .r13 == some (.bin .add .W64 (.reg .r12) (.reg .r13)) &&
    wQ.S4.reg .r14 == some (.bin .sub .W64 (.reg .r14) (.reg .r12)) &&
    wQ.S4.reg .r15 == some (.bin .add .W64 (.lit 32) (.reg .r15)) &&
    loadSym wQ.S4.mem 0 1048 8 == .bin .add .W64 (.reg .rcx) (.lit 1) &&
    loadSym wQ.S4.mem 0 1040 8 == .bin .add .W64 (.reg .r15) (.load 0 1128 8) &&
    writesWithin wQ.S4 [(0, 1016, 1024), (0, 1040, 1056)] && wQ.S4.regions == [2112, 56]) = true := by
  decide +kernel

theorem wQ2_ok : (wQ2.S0.reg .rsp == some (.ptr 0 1024) && wQ2.S0.reg .rcx == some (.load 0 1048 8) &&
    wQ2.S0.reg .rsi == some (.load 0 1112 8) && keepR wQ2.S0 [.rbx, .rbp, .r12, .r13, .r14, .r15] &&
    ((List.range 4).all fun j => loadSym wQ2.S0.mem 2 (8 * j) 8 == .load 0 (1312 + 8 * j) 8) &&
    writesWithin wQ2.S0 [(2, 0, 32)] && wQ2.S0.regions == [2112, 56, 32]) = true := by decide +kernel

theorem wX_ok : (wX.S0.reg .rsp == some (.ptr 0 56) &&
    popsOk wX.S0 0 [(.rbx, 0), (.r12, 8), (.r13, 16), (.r14, 24), (.r15, 32), (.rbp, 40)] &&
    wX.S0.mem == []) = true := by
  decide +kernel

/-! ## The words' turns -/

/-- Lane `l`'s offset `l * len`, as the turn computes it. -/
def r9S : Nat → Sym
  | 0 => .lit 0
  | 1 => .reg .r12
  | l + 1 => .bin .add .W64 (.reg .r12) (r9S l)

/-- Input `4 g + l`'s word, region `3 + l`. -/
def laneS (l : Nat) : Sym := if l = 0 then .reg .rdx else .bin .add .W64 (.reg .rdx) (r9S l)
def laneAs : List (Sym × Nat × Int) := (List.range 4).map fun l => (laneS l, 3 + l, 0)

/-- Lane `i` of the state at RSP + 1088 + RDI (region 2). -/
def stA : Sym := .bin .add .W64 (.ptr 0 1024) (.reg .rdi)

/-- A block's word turn: the frame, the pushes, lane `i` of the state, the four inputs' words. -/
def SK : SState := (((init [2112, 56, 32, 8, 8, 8, 8] [(.rsp, .ptr 0 1024)] [] [] ((stA, 2, -1088) :: laneAs)).withAlign
  0 5).withAlign 2 5).setVReg .mm1 (some z4)
/-- A tail word's turn: lane `i` of the state at RDI. -/
def SW : SState := (((init [2112, 56, 32, 8, 8, 8, 8] [(.rsp, .ptr 0 1024), (.rdi, .ptr 2 0)] [] [] laneAs).withAlign
  0 5).withAlign 2 5).setVReg .mm1 (some z4)
/-- Past the tail's words: lane `w` of the state at R14. -/
def SB : SState := (((init [2112, 56, 32] [(.rsp, .ptr 0 1024)] [] [] [(.reg .r14, 2, 0)]).withAlign 0 5).withAlign
  2 5).setVReg .mm1 (some z4)

-- A block's word: to the next word or to `permute`.
sym_walk wK := run code jumps [207] 207 SK
-- A tail word: to the next or past the tail's words.
sym_walk wW := run code jumps [117, 147] 117 SW
-- Lane `w` saved, to the partial words or to the padding.
sym_walk wB := run code jumps [160, 251] 147 SB

/-- The word XORed into lane `i` of each state. -/
def xorOk (S : SState) : Bool :=
  (List.range 4).all fun s => loadSym S.mem 2 (8 * s) 8 == .bin .xor .W64 (.load 2 (8 * s) 8) (.load (3 + s) 0 8)

theorem wK_8 : (wK.S8.reg .rax == some (.bin .add .W64 (.lit 8) (.reg .rax)) &&
    wK.S8.reg .rcx == some (.bin .add .W64 (.lit 18446744073709551608) (.reg .rcx)) &&
    wK.S8.reg .rdx == some (.bin .add .W64 (.lit 8) (.reg .rdx)) &&
    wK.S8.reg .rdi == some (.bin .add .W64 (.reg .rdi) (.lit 32)) && wK.S8.reg .rsp == some (.ptr 0 1024) &&
    keepR wK.S8 [.rbx, .rbp, .r12, .r13, .r14, .r15] && wK.S8.vreg .mm1 == some z4 && xorOk wK.S8 &&
    writesWithin wK.S8 [(0, 1312, 1376), (2, 0, 32)] && wK.S8.regions == [2112, 56, 32, 8, 8, 8, 8]) = true := by
  decide +kernel

theorem wK_9 : (wK.S9.reg .rdi == some (.ptr 0 2112) && wK.S9.reg .rsp == some (.ptr 0 1016) &&
    keepR wK.S9 [.rbx, .rbp, .r12, .r13, .r14, .r15] && xorOk wK.S9 &&
    writesWithin wK.S9 [(0, 1016, 1024), (0, 1312, 1376), (2, 0, 32)] &&
    wK.S9.regions == [2112, 56, 32, 8, 8, 8, 8]) = true := by decide +kernel

theorem wW_8 : (wW.S8.reg .rax == some (.bin .add .W64 (.lit 8) (.reg .rax)) &&
    wW.S8.reg .rcx == some (.bin .add .W64 (.lit 18446744073709551608) (.reg .rcx)) &&
    wW.S8.reg .rdx == some (.bin .add .W64 (.lit 8) (.reg .rdx)) &&
    wW.S8.reg .rdi == some (.ptr 2 32) && wW.S8.reg .rsp == some (.ptr 0 1024) &&
    keepR wW.S8 [.rbx, .rbp, .r12, .r13, .r14, .r15] && wW.S8.vreg .mm1 == some z4 && xorOk wW.S8 &&
    writesWithin wW.S8 [(0, 1312, 1376), (2, 0, 32)] && wW.S8.regions == [2112, 56, 32, 8, 8, 8, 8]) = true := by
  decide +kernel

theorem wB_0 : (wB.S0.reg .rsp == some (.ptr 0 1024) && keepR wB.S0 [.rbx, .rbp, .r12, .r13, .r14, .r15] &&
    wB.S0.vreg .mm0 == some (.lanes4 (.load 2 0 8) (.load 2 8 8) (.load 2 16 8) (.load 2 24 8)) &&
    ((List.range 4).all fun s => loadSym wB.S0.mem 0 (1216 + 8 * s) 8 == .load 2 (8 * s) 8) &&
    writesWithin wB.S0 [(0, 1216, 1248)] && wB.S0.regions == [2112, 56, 32]) = true := by decide +kernel

theorem wB_1 : (wB.S1.reg .rsp == some (.ptr 0 1024) && keepR wB.S1 [.rbx, .rbp, .r12, .r13] &&
    wB.S1.reg .rax == some (.lit 0) && wB.S1.reg .rcx == some (.load 0 1048 8) &&
    wB.S1.reg .r14 == some (.load 0 1144 8) && wB.S1.reg .r15 == some (.load 0 1152 8) &&
    loadSym wB.S1.mem 0 1056 8 == .reg .r15 &&
    ((List.range 4).all fun s => loadSym wB.S1.mem 0 (1216 + 8 * s) 8 == .load 2 (8 * s) 8) &&
    writesWithin wB.S1 [(0, 1056, 1064), (0, 1216, 1248), (0, 1312, 1376)] &&
    wB.S1.regions == [2112, 56, 32]) = true := by decide +kernel

end

end X86.Pilot.HashMany
