module

public import X86.Pilot.ReduceMap
public import X86.Pilot.XmulXAtF128
public import X86.Code.F.New_call_20
public meta import X86.Code.F.New_call_20
public meta import X86.Sym

/-!
# Pilot: the pool task of `StableProver::dot_rows` (`parallel::map_collect`)

`dot_rows(rows, weights)` (`crates/stable_prover/lean_vm_core/src/prover.rs`): row `i`'s dot product with the weights,
`sum ^ from_scalar(weight).mul_base_unreduced(F64(word))` over the row's first `min(width, weights.len())` words, each
limb's 128-bit sum reduced (`[u128; 2]::try_map(gf2_64::reduce)`, `ReduceMap`), into `out[i]`, for `i` in the task's
range `s..e`. The closure holds `rows` (pointer, length), `&width`, `&weights` and the output's base. Walks: the entry,
the row head (to the inner head or, for an empty dot, to `try_map`), a product turn (to the next turn or `try_map`), the
store after `try_map`. The frame is taken 16-aligned from 200 below RSP (the scratch the binary stores with `VMOVDQA`).
-/

namespace X86.Pilot.DotRowsTask

open X86.Sym X86.Code.F.New_call_20
open X86.Pilot.ReduceMap (red64)
open X86.Pilot.XmulXAtF128 (tmL pL pL_lane0 pL_lane1)

@[expose] public section

/-- The frame (region 0), the closure (1). -/
def SA : SState := init [208, 40] [(.rsp, .ptr 0 200), (.rdi, .ptr 1 0)]
/-- At the row head: the frame (0), `width` (1), the weights' header (2). -/
def SO : SState := ((init [208, 8, 16] [(.rsp, .ptr 0 32), (.rsi, .load 0 56 8), (.r12, .ptr 0 96), (.r13, .ptr 0 32)]).withAlias
  (.load 0 72 8) 1 0).withAlias (.load 0 56 8) 2 0
/-- Weight `j` and word `j` of the row. -/
def wS : Sym := .bin .add .W64 (.reg .r9) (.bin .shl .W64 (.reg .r10) (.lit 4))
def rS : Sym := .bin .add .W64 (.reg .r8) (.bin .mul .W64 (.reg .r10) (.lit 8))
/-- At a product turn: the frame (0, 16-aligned), the weight (1), the word (2). -/
def SI : SState := (((init [208, 16, 8] [(.rsp, .ptr 0 32), (.r12, .ptr 0 96), (.r13, .ptr 0 32)]).withAlias wS 1 0).withAlias
  rS 2 0).withAlign 0 4
/-- `out[i]`. -/
def outS : Sym := .bin .add .W64 (.load 0 64 8) (.reg .r14)
/-- After `try_map`: the frame (0), `out[i]` (1). -/
def SR : SState := (init [208, 16] [(.rsp, .ptr 0 32)]).withAlias outS 1 0

sym_walk wA := run code jumps [24] 0 SA
sym_walk wO := run code jumps [47] 24 SO
sym_walk wI := run code jumps [47] 47 SI
sym_walk wR := run code jumps [24] 89 SR

def regsAre (S : SState) (l : List (Reg64 × Sym)) : Bool := l.all fun p => S.reg p.1 == some p.2
def memIs (S : SState) (r : Nat) (l : List (Nat × Sym)) : Bool := l.all fun p => loadSym S.mem r p.1 8 == p.2

/-- The pushes' slots. -/
def pushL : List (Reg64 × Nat) := [(.rbx, 152), (.r12, 160), (.r13, 168), (.r14, 176), (.r15, 184), (.rbp, 192)]

def nS : Sym := .ite (.cmp .ult .W64 (.load 1 0 8) (.load 2 8 8)) (.load 1 0 8) (.load 2 8 8)
def r8S : Sym := .bin .add .W64 (.load 0 48 8) (.bin .mul .W64 (.bin .mul .W64 (.load 1 0 8) (.reg .r14)) (.lit 8))
def lane (a : Sym) (q : Nat) : Sym := .vlane (pL a (.load 2 0 8)) q

theorem wA_ok : (wA.S0.reg .rsp == some (.ptr 0 208) && csOk wA.S0 && writesWithin wA.S0 [(0, 88, 200)] &&
    wA.S0.regions == [208, 40] &&
    regsAre wA.S1 [(.rsi, .load 1 24 8), (.rsp, .ptr 0 32), (.r12, .ptr 0 96), (.r13, .ptr 0 32), (.r14, .reg .rsi)] &&
    memIs wA.S1 0 [(48, .load 1 0 8), (56, .load 1 24 8), (64, .load 1 32 8), (72, .load 1 16 8), (80, .load 1 8 8),
      (88, .reg .rdx)] && pushL.all (fun p => loadSym wA.S1.mem 0 p.2 8 == .reg p.1) &&
    writesWithin wA.S1 [(0, 48, 200)] && wA.S1.regions == [208, 40]) = true := by decide +kernel

theorem wO_ok : (regsAre wO.S2 [(.rsi, .ptr 0 96), (.rdi, .ptr 0 32), (.rsp, .ptr 0 24),
      (.rbx, .bin .add .W64 (.reg .r14) (.lit 1)), (.r14, .bin .shl .W64 (.reg .r14) (.lit 4)), (.r12, .ptr 0 96),
      (.r13, .ptr 0 32)] &&
    memIs wO.S2 0 [(96, .lit 0), (104, .lit 0), (112, .lit 0), (120, .lit 0)] &&
    writesWithin wO.S2 [(0, 24, 32), (0, 96, 128)] && wO.S2.regions == [208, 8, 16] &&
    regsAre wO.S3 [(.rax, .lit 0), (.rcx, .lit 0), (.rsi, .lit 0), (.rdi, .lit 0), (.rdx, nS), (.r8, r8S),
      (.r9, .load 2 0 8), (.r10, .lit 0), (.rsp, .ptr 0 32), (.r12, .ptr 0 96), (.r13, .ptr 0 32), (.r14, .reg .r14)] &&
    wO.S3.mem == []) = true := by decide +kernel

theorem wI_ok : (regsAre wI.S0 [(.rax, .bin .xor .W64 (.reg .rax) (lane (.load 1 8 8) 0)),
      (.rcx, .bin .xor .W64 (.reg .rcx) (lane (.load 1 8 8) 1)), (.rsi, .bin .xor .W64 (.reg .rsi) (lane (.load 1 0 8) 0)),
      (.rdi, .bin .xor .W64 (.reg .rdi) (lane (.load 1 0 8) 1)), (.rdx, .reg .rdx), (.r8, .reg .r8), (.r9, .reg .r9),
      (.r10, .bin .add .W64 (.reg .r10) (.lit 1)), (.rsp, .ptr 0 32), (.r12, .ptr 0 96), (.r13, .ptr 0 32),
      (.r14, .reg .r14)] &&
    writesWithin wI.S0 [(0, 32, 48), (0, 96, 112), (0, 136, 152)] && wI.S0.regions == [208, 16, 8] &&
    regsAre wI.S1 [(.rsi, .ptr 0 96), (.rdi, .ptr 0 32), (.rsp, .ptr 0 24),
      (.rbx, .bin .add .W64 (.reg .r14) (.lit 1)), (.r14, .bin .shl .W64 (.reg .r14) (.lit 4)), (.r12, .ptr 0 96),
      (.r13, .ptr 0 32)] &&
    memIs wI.S1 0 [(96, .bin .xor .W64 (.reg .rsi) (lane (.load 1 0 8) 0)),
      (104, .bin .xor .W64 (.reg .rdi) (lane (.load 1 0 8) 1)), (112, .bin .xor .W64 (.reg .rax) (lane (.load 1 8 8) 0)),
      (120, .bin .xor .W64 (.reg .rcx) (lane (.load 1 8 8) 1))] &&
    writesWithin wI.S1 [(0, 24, 48), (0, 96, 128), (0, 136, 152)] && wI.S1.regions == [208, 16, 8]) = true := by
  decide +kernel

theorem wR_ok : (regsAre wR.S0 [(.rsi, .load 0 56 8), (.rsp, .ptr 0 32), (.r12, .reg .r12), (.r13, .reg .r13),
      (.r14, .reg .rbx)] &&
    memIs wR.S0 1 [(0, .load 0 32 8), (8, .load 0 40 8)] && writesWithin wR.S0 [(1, 0, 16)] && wR.S0.regions == [208, 16] &&
    regsAre wR.S1 [(.rsp, .ptr 0 208), (.rbx, .load 0 152 8), (.r12, .load 0 160 8), (.r13, .load 0 168 8),
      (.r14, .load 0 176 8), (.r15, .load 0 184 8), (.rbp, .load 0 192 8)] &&
    memIs wR.S1 1 [(0, .load 0 32 8), (8, .load 0 40 8)] && writesWithin wR.S1 [(1, 0, 16)] &&
    wR.S1.regions == [208, 16]) = true := by decide +kernel

/-- The flag test of the two-limb loop's first turn. -/
def flagC : SBool :=
  (SBool.cmp .eq .W8 (.bin .and .W8 (.un .trunc .W32 (.bin .merge .W8 (.reg .rbx) (.lit 1))) (.lit 1)) (.lit 0)).not

/-- The flag of the two-limb loop is set on its first turn. -/
theorem flag_set [Labels] (E : Env) : flagC.eval E = true := by
  show (!(low .W8 (BinOp.apply .and .W8 (UnOp.apply .trunc .W32 (BinOp.apply .merge .W8 (E.regs .rbx)
    (BitVec.ofNat 64 1))) (BitVec.ofNat 64 1)) == low .W8 (BitVec.ofNat 64 0))) = true
  rw [Bool.not_eq_true', beq_eq_false_iff_ne]
  intro h
  have := congrArg (fun v => v.getLsbD 0) h
  simp [BinOp.apply, UnOp.apply, low, ext, BitVec.replaceLow, Width.bits] at this
  rw [BitVec.getElem_append] at this
  simp at this

/-! ## The model -/

def G (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 200
def clOf (m : MachineData) : BitVec 64 := m.regs.get64 .rdi
def sOf (m : MachineData) : Nat := (m.regs.get64 .rsi).toNat
def eOf (m : MachineData) : Nat := (m.regs.get64 .rdx).toNat
def rowsOf (m : MachineData) : BitVec 64 := word m.dmem (clOf m)
def rlenOf (m : MachineData) : BitVec 64 := word m.dmem (clOf m + BitVec.ofNat 64 8)
def wpOf (m : MachineData) : BitVec 64 := word m.dmem (clOf m + BitVec.ofNat 64 16)
def hdrOf (m : MachineData) : BitVec 64 := word m.dmem (clOf m + BitVec.ofNat 64 24)
def outBOf (m : MachineData) : BitVec 64 := word m.dmem (clOf m + BitVec.ofNat 64 32)
/-- `width`, the weights' pointer and length. -/
def wOf (m : MachineData) : BitVec 64 := word m.dmem (wpOf m)
def wtpOf (m : MachineData) : BitVec 64 := word m.dmem (hdrOf m)
def wlOf (m : MachineData) : BitVec 64 := word m.dmem (hdrOf m + BitVec.ofNat 64 8)
/-- The words a dot reads: `min(width, weights.len())`. -/
def nOf (m : MachineData) : Nat := min (wOf m).toNat (wlOf m).toNat
/-- Limb `c` of weight `j`, word `j` of row `i`. -/
def wt (m : MachineData) (c j : Nat) : BitVec 64 := word m.dmem (wtpOf m + BitVec.ofNat 64 (16 * j + 8 * c))
def rowW (m : MachineData) (i j : Nat) : BitVec 64 :=
  word m.dmem (rowsOf m + BitVec.ofNat 64 (8 * ((wOf m).toNat * i + j)))
/-- The halves of `weight.c * word`. -/
def pLo (m : MachineData) (c i j : Nat) : BitVec 64 := (BitVec.clmul (wt m c j) (rowW m i j)).extractLsb' 0 64
def pHi (m : MachineData) (c i j : Nat) : BitVec 64 := (BitVec.clmul (wt m c j) (rowW m i j)).extractLsb' 64 64
/-- Limb `c`'s unreduced sum over the first `k` words. -/
def aLo (m : MachineData) (c i : Nat) : Nat → BitVec 64
  | 0 => 0
  | k + 1 => aLo m c i k ^^^ pLo m c i k
def aHi (m : MachineData) (c i : Nat) : Nat → BitVec 64
  | 0 => 0
  | k + 1 => aHi m c i k ^^^ pHi m c i k
/-- Limb `c` of row `i`'s dot product. -/
def dotOf (m : MachineData) (i c : Nat) : BitVec 64 := red64 (aLo m c i (nOf m)) (aHi m c i (nOf m))
def outAt (m : MachineData) (i : Nat) : BitVec 64 := outBOf m + BitVec.ofNat 64 (16 * i)
def outR (m : MachineData) : BitVec 64 := outAt m (sOf m)
def oN (m : MachineData) : Nat := 16 * (eOf m - sOf m)

section
variable [Host]

/-- The precondition: each row of the range within `rows`; the frame (16-aligned below RSP), the closure, `width`, the
weights' header and words, the rows, the range's slots data memory, apart, not wrapping. -/
structure Pre (m : MachineData) : Prop where
  bnd : ∀ i, sOf m ≤ i → i < eOf m → (wOf m).toNat * i + (wOf m).toNat ≤ (rlenOf m).toNat
  kLo : 200 ≤ (rspOf m).toNat
  al : (rspOf m).toNat % 16 = 8
  kMap : Mapped m.dmem (G m) 208
  kNw : NoWrap (G m) 208
  cMap : Mapped m.dmem (clOf m) 40
  cNw : NoWrap (clOf m) 40
  kc : Apart (G m) 208 (clOf m) 40
  pMap : Mapped m.dmem (wpOf m) 8
  pNw : NoWrap (wpOf m) 8
  kp : Apart (G m) 208 (wpOf m) 8
  hMap : Mapped m.dmem (hdrOf m) 16
  hNw : NoWrap (hdrOf m) 16
  kh : Apart (G m) 208 (hdrOf m) 16
  ph : Apart (wpOf m) 8 (hdrOf m) 16
  wMap : Mapped m.dmem (wtpOf m) (16 * nOf m)
  wNw : NoWrap (wtpOf m) (16 * nOf m)
  kw : Apart (G m) 208 (wtpOf m) (16 * nOf m)
  rMap : Mapped m.dmem (rowsOf m) (8 * (rlenOf m).toNat)
  rNw : NoWrap (rowsOf m) (8 * (rlenOf m).toNat)
  kr : Apart (G m) 208 (rowsOf m) (8 * (rlenOf m).toNat)
  wr : Apart (wtpOf m) (16 * nOf m) (rowsOf m) (8 * (rlenOf m).toNat)
  oMap : Mapped m.dmem (outR m) (oN m)
  oNw : NoWrap (outR m) (oN m)
  ko : Apart (G m) 208 (outR m) (oN m)
  op : Apart (outR m) (oN m) (wpOf m) 8
  oh : Apart (outR m) (oN m) (hdrOf m) 16
  ow : Apart (outR m) (oN m) (wtpOf m) (16 * nOf m)
  orr : Apart (outR m) (oN m) (rowsOf m) (8 * (rlenOf m).toNat)

/-- The postcondition: each slot of the range holds its row's dot product; nothing else written but the range's slots
and the frame; the callee-saved registers kept. -/
def Post (m m' : MachineData) : Prop :=
  (∀ i, sOf m ≤ i → i < eOf m → word m'.dmem (outAt m i) = dotOf m i 0 ∧
    word m'.dmem (outAt m i + BitVec.ofNat 64 8) = dotOf m i 1) ∧
  SameOutside m.dmem m'.dmem (fun p => InRange (outR m) (oN m) p ∨ InRange (G m) 200 p) ∧ Saved m m'

/-- What every point keeps: the locals, the pushes, the return address, memory's domain, the direction flag. -/
structure Fix (m d : MachineData) : Prop where
  s48 : word d.dmem (G m + BitVec.ofNat 64 48) = rowsOf m
  s56 : word d.dmem (G m + BitVec.ofNat 64 56) = hdrOf m
  s64 : word d.dmem (G m + BitVec.ofNat 64 64) = outBOf m
  s72 : word d.dmem (G m + BitVec.ofNat 64 72) = wpOf m
  s80 : word d.dmem (G m + BitVec.ofNat 64 80) = rlenOf m
  s88 : word d.dmem (G m + BitVec.ofNat 64 88) = m.regs.get64 .rdx
  push : ∀ p ∈ pushL, word d.dmem (G m + BitVec.ofNat 64 p.2) = m.regs.get64 p.1
  retS : word d.dmem (G m + BitVec.ofNat 64 200) = word m.dmem (rspOf m)
  kept : Kept m.dmem d.dmem
  df : d.df = m.df

/-- Rows `s..i` written, nothing else but the frame. -/
structure Prog (m : MachineData) (d : DataMem) (i : Nat) : Prop where
  done : ∀ t, sOf m ≤ t → t < i → word d (outAt m t) = dotOf m t 0 ∧
    word d (outAt m t + BitVec.ofNat 64 8) = dotOf m t 1
  frame : SameOutside m.dmem d (fun p => InRange (outR m) (16 * (i - sOf m)) p ∨ InRange (G m) 200 p)

/-- At the row head, row `i`. -/
structure OHead (k : Nat) (m : MachineData) (i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 24)
  ge : sOf m ≤ i
  lt : i < eOf m
  r14 : st.data.regs.get64 .r14 = BitVec.ofNat 64 i
  rsi : st.data.regs.get64 .rsi = hdrOf m
  r12 : st.data.regs.get64 .r12 = G m + BitVec.ofNat 64 96
  r13 : st.data.regs.get64 .r13 = G m + BitVec.ofNat 64 32
  rsp : rspOf st.data = G m + BitVec.ofNat 64 32
  fix : Fix m st.data
  prog : Prog m st.data.dmem i

/-- At a product turn, word `j` of row `i`. -/
structure IHead (k : Nat) (m : MachineData) (i j : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 47)
  ge : sOf m ≤ i
  lt : i < eOf m
  jn : j < nOf m
  r8 : st.data.regs.get64 .r8 = rowsOf m + BitVec.ofNat 64 (8 * ((wOf m).toNat * i))
  r9 : st.data.regs.get64 .r9 = wtpOf m
  r10 : st.data.regs.get64 .r10 = BitVec.ofNat 64 j
  rdx : st.data.regs.get64 .rdx = BitVec.ofNat 64 (nOf m)
  rsi : st.data.regs.get64 .rsi = aLo m 0 i j
  rdi : st.data.regs.get64 .rdi = aHi m 0 i j
  rax : st.data.regs.get64 .rax = aLo m 1 i j
  rcx : st.data.regs.get64 .rcx = aHi m 1 i j
  r14 : st.data.regs.get64 .r14 = BitVec.ofNat 64 i
  r12 : st.data.regs.get64 .r12 = G m + BitVec.ofNat 64 96
  r13 : st.data.regs.get64 .r13 = G m + BitVec.ofNat 64 32
  rsp : rspOf st.data = G m + BitVec.ofNat 64 32
  fix : Fix m st.data
  prog : Prog m st.data.dmem i

/-- At `try_map`'s entry for row `i`, its sums at RSI. -/
structure AtCall (k : Nat) (m : MachineData) (i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Labels.label tmL
  ret : retOf st.data = Host.addrOf (k + 89)
  ge : sOf m ≤ i
  lt : i < eOf m
  rdi : st.data.regs.get64 .rdi = G m + BitVec.ofNat 64 32
  rsi : st.data.regs.get64 .rsi = G m + BitVec.ofNat 64 96
  rsp : rspOf st.data = G m + BitVec.ofNat 64 24
  w96 : word st.data.dmem (G m + BitVec.ofNat 64 96) = aLo m 0 i (nOf m)
  w104 : word st.data.dmem (G m + BitVec.ofNat 64 104) = aHi m 0 i (nOf m)
  w112 : word st.data.dmem (G m + BitVec.ofNat 64 112) = aLo m 1 i (nOf m)
  w120 : word st.data.dmem (G m + BitVec.ofNat 64 120) = aHi m 1 i (nOf m)
  rbx : st.data.regs.get64 .rbx = BitVec.ofNat 64 i + 1
  r14 : st.data.regs.get64 .r14 = BitVec.ofNat 64 i <<< 4
  r12 : st.data.regs.get64 .r12 = G m + BitVec.ofNat 64 96
  r13 : st.data.regs.get64 .r13 = G m + BitVec.ofNat 64 32
  fix : Fix m st.data
  prog : Prog m st.data.dmem i

/-- Back from `try_map`: row `i`'s dot product at RSP. -/
structure A89 (k : Nat) (m : MachineData) (i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 89)
  ge : sOf m ≤ i
  lt : i < eOf m
  w32 : word st.data.dmem (G m + BitVec.ofNat 64 32) = dotOf m i 0
  w40 : word st.data.dmem (G m + BitVec.ofNat 64 40) = dotOf m i 1
  rbx : st.data.regs.get64 .rbx = BitVec.ofNat 64 i + 1
  r14 : st.data.regs.get64 .r14 = BitVec.ofNat 64 i <<< 4
  r12 : st.data.regs.get64 .r12 = G m + BitVec.ofNat 64 96
  r13 : st.data.regs.get64 .r13 = G m + BitVec.ofNat 64 32
  rsp : rspOf st.data = G m + BitVec.ofNat 64 32
  fix : Fix m st.data
  prog : Prog m st.data.dmem i

def Ret (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post m st.data

/-! ## Helpers -/

omit [Host] in
theorem g_add (m : MachineData) : G m + BitVec.ofNat 64 200 = rspOf m := BitVec.sub_add_cancel _ _

omit [Host] in
theorem g_nat {m : MachineData} (hpre : Pre m) : (G m).toNat + 200 = (rspOf m).toNat ∧ (G m).toNat % 16 = 0 := by
  have h := hpre.kLo
  have ha := hpre.al
  unfold G
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

omit [Host] in
theorem outAt_nat {m : MachineData} (hpre : Pre m) {i : Nat} (h1 : sOf m ≤ i) (h2 : i < eOf m) :
    (outAt m i).toNat = (outR m).toNat + 16 * (i - sOf m) := by
  have hn := hpre.oNw
  unfold NoWrap oN at hn
  unfold outR outAt at *
  rw [show 16 * i = 16 * sOf m + 16 * (i - sOf m) by omega, BitVec.ofNat_add, ← BitVec.add_assoc,
    toNat_add_ofNat _ _ (by omega)]

omit [Host] in
/-- A read outside the range's slots and the frame keeps its word. -/
theorem rdw {m : MachineData} {d : DataMem} (hpre : Pre m) {i : Nat} (hi : i ≤ eOf m)
    (hf : SameOutside m.dmem d (fun p => InRange (outR m) (16 * (i - sOf m)) p ∨ InRange (G m) 200 p))
    {a : BitVec 64} {n o : Nat} (hao : Apart (outR m) (oN m) a n) (hag : Apart (G m) 208 a n) (han : NoWrap a n)
    (ho : o + 8 ≤ n) : word d (a + BitVec.ofNat 64 o) = word m.dmem (a + BitVec.ofNat 64 o) :=
  hf.word fun j hj => not_or.mpr ⟨hao.notIn hpre.oNw han (by unfold oN; omega) ho hj,
    hag.notIn hpre.kNw han (by decide) ho hj⟩

omit [Host] in
/-- Writes in the frame below the locals or in the scratch keep what every point keeps. -/
theorem fix_of {m d d' : MachineData} (h : Fix m d) {R : BitVec 64 → Prop}
    (hf : SameOutside d.dmem d'.dmem R)
    (hR : ∀ o, (48 ≤ o ∧ o + 8 ≤ 96) ∨ (152 ≤ o ∧ o + 8 ≤ 208) → ∀ j < 8, ¬R (G m + BitVec.ofNat 64 o + BitVec.ofNat 64 j))
    (hk : Kept d.dmem d'.dmem) (hdf : d'.df = d.df) : Fix m d' := by
  have hs : ∀ o, (48 ≤ o ∧ o + 8 ≤ 96) ∨ (152 ≤ o ∧ o + 8 ≤ 208) →
      word d'.dmem (G m + BitVec.ofNat 64 o) = word d.dmem (G m + BitVec.ofNat 64 o) :=
    fun o ho => hf.word (hR o ho)
  refine ⟨(hs 48 (.inl (by decide))).trans h.s48, (hs 56 (.inl (by decide))).trans h.s56,
    (hs 64 (.inl (by decide))).trans h.s64, (hs 72 (.inl (by decide))).trans h.s72,
    (hs 80 (.inl (by decide))).trans h.s80, (hs 88 (.inl (by decide))).trans h.s88, fun p hp => ?_,
    (hs 200 (.inr (by decide))).trans h.retS, h.kept.trans hk, hdf.trans h.df⟩
  have hb : 152 ≤ p.2 ∧ p.2 + 8 ≤ 208 := by
    simp only [pushL, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  exact (hs p.2 (.inr hb)).trans (h.push p hp)

omit [Host] in
/-- Writes in the frame keep the rows written. -/
theorem prog_of {m : MachineData} {d d' : DataMem} (hpre : Pre m) {i : Nat} (h : Prog m d i) (hi : i ≤ eOf m)
    {R : BitVec 64 → Prop} (hf : SameOutside d d' R) (hR : ∀ p, R p → InRange (G m) 200 p) : Prog m d' i := by
  have ko := hpre.ko
  have k0 := hpre.kNw
  have o0 := hpre.oNw
  unfold NoWrap at k0 o0
  unfold Apart at ko
  simp only [oN] at o0 ko
  have hwo : ∀ t, sOf m ≤ t → t < i → ∀ o, o + 8 ≤ 16 →
      word d' (outAt m t + BitVec.ofNat 64 o) = word d (outAt m t + BitVec.ofNat 64 o) := fun t h1 h2 o ho => by
    have he := outAt_nat hpre h1 (by omega)
    exact hf.word fun j hj hr => by have := hR _ hr; revert this; range_omega
  refine ⟨fun t h1 h2 => ?_, (h.frame.trans hf).mono fun p hp => ?_⟩
  · obtain ⟨d1, d2⟩ := h.done t h1 h2
    have e0 := hwo t h1 h2 0 (by decide)
    rw [BitVec.add_zero] at e0
    exact ⟨e0.trans d1, (hwo t h1 h2 8 (by decide)).trans d2⟩
  · rcases hp with (hp | hp) | hp
    · exact .inl hp
    · exact .inr hp
    · exact .inr (hR p hp)

/-! ## The entry -/

theorem entry {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) :
    Eventually (step1 Host.exe) (fun st => Ret m st ∨ OHead k m (sOf m) st) ⟨m, Host.addrOf k⟩ := by
  have k0 := hpre.kNw
  unfold NoWrap at k0
  let E := Env.ofMachine m [(G m, 208), (clOf m, 40)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨hpre.kMap, hpre.kNw⟩, ⟨hpre.cMap, hpre.cNw⟩, trivial⟩ (by simp [E, hpre.kc])
  have hm : Match E SA m :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨((eval_ptr rfl 200).trans (g_add m)).symm,
      ((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm, trivial⟩ trivial trivial trivial
  have hl1 : ∀ o, o + 8 ≤ 40 → E.load 1 o 8 = word m.dmem (clOf m + BitVec.ofNat 64 o) := fun o ho =>
    load_eq (r := 1) rfl hpre.cMap ho
  have hok := wA_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hsp0, hcs0⟩, hww0⟩, hr0⟩, hrg⟩, hmi⟩, hpush⟩, hww1⟩, hr1⟩ := hok
  simp only [regsAre, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq] at hrg
  obtain ⟨hsi, hsp1, h12, h13, h14⟩ := hrg
  simp only [memIs, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq] at hmi
  obtain ⟨m48, m56, m64, m72, m80, m88⟩ := hmi
  have hcond : ∀ b : Bool, (SBool.not (SBool.cmp .ult .W64 (.reg .rsi) (.reg .rdx))).eval E = b →
      (b = true ↔ eOf m ≤ sOf m) := by
    intro b hb
    simp only [SBool.eval, CmpOp.apply, low_W64, BitVec.ult] at hb
    rw [← hb]
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_lt]
    rfl
  refine walk_then hp wA hwf (by walk_ret) rfl hm ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl ?_),
    fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr ?_), trivial⟩
  · have hes := (hcond _ hc.1).mp rfl
    have hf := hm'.sameOutside_range hwf hww0 (r := 0) (sz := 208) (lo := 88) (hi := 200) rfl
      (hpre.kNw.mono (by decide)) (by decide)
    refine ⟨?_, ?_, fun i h1 h2 => absurd h2 (by omega), hf.mono fun p h => .inr (h.widen (by decide)
      (hpre.kNw.mono (by decide)) (by decide)), hm'.calleeSaved hcs0, hm'.kept hwf, hm'.df⟩
    · rw [hpc', show (Sym.load 0 200 8).eval E = E.load 0 200 8 from rfl,
        load_eq (r := 0) rfl hpre.kMap (by decide), g_add]
      rfl
    · rw [show rspOf st'.data = _ from hm'.regs .rsp _ hsp0]
      refine (eval_ptr (env := E) (sz := 208) rfl 208).trans ?_
      rw [← g_add m, BitVec.add_assoc, ← BitVec.ofNat_add]
  · have hlt : sOf m < eOf m := by
      have := hcond _ hc.1
      simp only [Bool.false_eq_true, false_iff, Nat.not_le] at this
      exact this
    have hw0 : ∀ o, o + 8 ≤ 208 → word st'.data.dmem (G m + BitVec.ofNat 64 o) = (loadSym wA.S1.mem 0 o 8).eval E :=
      fun o ho => hm'.word hwf (r := 0) (sz := 208) (by rw [hr1]; rfl) rfl ho
    have hf := hm'.sameOutside_range hwf hww1 (r := 0) (sz := 208) (lo := 48) (hi := 200) rfl
      (hpre.kNw.mono (by decide)) (by decide)
    refine ⟨hpc', Nat.le_refl _, hlt, (hm'.regs .r14 _ h14).trans (BitVec.eq_of_toNat_eq (by
        rw [BitVec.toNat_ofNat]; exact (Nat.mod_eq_of_lt (m.regs.get64 .rsi).isLt).symm)),
      (hm'.regs .rsi _ hsi).trans (hl1 24 (by decide)), (hm'.regs .r12 _ h12).trans (eval_ptr rfl 96),
      (hm'.regs .r13 _ h13).trans (eval_ptr rfl 32), (hm'.regs .rsp _ hsp1).trans (eval_ptr rfl 32),
      ⟨?_, ?_, ?_, ?_, ?_, ?_, fun p hp => ?_, ?_, hm'.kept hwf, hm'.df⟩,
      ⟨fun t h1 h2 => absurd h2 (by omega), hf.mono fun p h => .inr (h.widen (by decide)
        (hpre.kNw.mono (by decide)) (by decide))⟩⟩
    · rw [hw0 48 (by decide), m48]; exact (hl1 0 (by decide)).trans (by rw [BitVec.add_zero]; rfl)
    · rw [hw0 56 (by decide), m56]; exact hl1 24 (by decide)
    · rw [hw0 64 (by decide), m64]; exact hl1 32 (by decide)
    · rw [hw0 72 (by decide), m72]; exact hl1 16 (by decide)
    · rw [hw0 80 (by decide), m80]; exact hl1 8 (by decide)
    · rw [hw0 88 (by decide), m88]; rfl
    · have hb : p.2 + 8 ≤ 208 := by
        simp only [pushL, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      rw [hw0 _ hb, beq_iff_eq.mp (List.all_eq_true.mp hpush p hp)]
      rfl
    · rw [hf.word fun j hj => by range_omega, g_add]
      rfl

/-! ## Frames of walks in the frame region -/

omit [Host] in
/-- A walk whose writes lie in the frame below the locals or in the scratch misses what every point keeps. -/
theorem notW {m : MachineData} {env : Env} {lim : List (Nat × Nat × Nat)}
    (hall : lim.all (fun p => p.1 == 0 && (decide (p.2.2 ≤ 48) || (decide (96 ≤ p.2.1) && decide (p.2.2 ≤ 152)))) = true)
    (hb0 : env.regions[0]? = some (G m, 208)) (hk : NoWrap (G m) 208) :
    ∀ o, (48 ≤ o ∧ o + 8 ≤ 96) ∨ (152 ≤ o ∧ o + 8 ≤ 208) → ∀ j < 8, ¬(∃ p ∈ lim, ∃ b sz, env.regions[p.1]? = some (b, sz) ∧
      b.toNat + p.2.1 ≤ (G m + BitVec.ofNat 64 o + BitVec.ofNat 64 j).toNat ∧
      (G m + BitVec.ofNat 64 o + BitVec.ofNat 64 j).toNat < b.toNat + p.2.2) := by
  intro o ho j hj ⟨p, hp, b, sz, hb, h1, h2⟩
  have hq := List.all_eq_true.mp hall p hp
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, decide_eq_true_eq] at hq
  obtain ⟨h0, hr⟩ := hq
  rw [h0, hb0, Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, -⟩ := hb
  unfold NoWrap at hk
  rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at h1 h2
  omega

omit [Host] in
/-- A walk's writes in the frame region lie in the frame. -/
theorem inG {m : MachineData} {env : Env} {lim : List (Nat × Nat × Nat)}
    (hall : lim.all (fun p => p.1 == 0 && decide (p.2.2 ≤ 200)) = true)
    (hb0 : env.regions[0]? = some (G m, 208)) (hk : NoWrap (G m) 208) :
    ∀ q, (∃ p ∈ lim, ∃ b sz, env.regions[p.1]? = some (b, sz) ∧ b.toNat + p.2.1 ≤ q.toNat ∧ q.toNat < b.toNat + p.2.2) →
      InRange (G m) 200 q := by
  intro q ⟨p, hp, b, sz, hb, h1, h2⟩
  have hq := List.all_eq_true.mp hall p hp
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hq
  obtain ⟨h0, hr⟩ := hq
  rw [h0, hb0, Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, -⟩ := hb
  unfold NoWrap at hk
  exact (inRange_iff (by omega)).mpr ⟨by omega, by omega⟩

omit [Host] in
theorem bv_mul_nat {w : BitVec 64} {i : Nat} (h : w.toNat * i < 2 ^ 64) :
    (BinOp.apply .mul .W64 w (BitVec.ofNat 64 i)).toNat = w.toNat * i := by
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_mul, BitVec.toNat_ofNat]
  rcases Nat.eq_zero_or_pos w.toNat with h0 | h0
  · rw [h0]; simp
  · have : i < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left i h0) h
    rw [Nat.mod_eq_of_lt this, Nat.mod_eq_of_lt h]

/-! ## The call -/

/-- **`try_map`**: the two limbs reduced into the frame at RSP. -/
theorem callStep {k : Nat} (htm : Spec (Labels.label tmL) ReduceMap.Pre ReduceMap.Post) {m : MachineData}
    (hpre : Pre m) {i : Nat} (st : MachineState) (hA : AtCall k m i st) : Eventually (step1 Host.exe) (A89 k m i) st := by
  obtain ⟨hg, -⟩ := g_nat hpre
  have k0 := hpre.kNw
  unfold NoWrap at k0
  have hk : Kept m.dmem st.data.dmem := hA.fix.kept
  have hz : ReduceMap.zOf st.data = G m + BitVec.ofNat 64 8 := by
    unfold ReduceMap.zOf
    rw [hA.rsp]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have hpreR : ReduceMap.Pre st.data := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      try simp only [ReduceMap.outOf, ReduceMap.inOf, hA.rdi, hA.rsi, hz]
    · exact (hpre.kMap.shift (by decide)).of_kept hk
    · exact hpre.kNw.shift (by decide) (by decide)
    · exact (hpre.kMap.shift (by decide)).of_kept hk
    · exact hpre.kNw.shift (by decide) (by decide)
    · rw [hA.rsp, toNat_add_ofNat _ _ (by omega)]; omega
    · exact (hpre.kMap.shift (by decide)).of_kept hk
    · exact hpre.kNw.shift (by decide) (by decide)
    · unfold Apart; rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]; omega
    · unfold Apart; rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]; omega
    · unfold Apart; rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]; omega
  refine call_leaf (env := Env.ofMachine st.data [] (fun _ => 0) 0) (k := k) (i := 89) ⟨hA.pc, hA.ret⟩ htm hpreR
    fun st2 hpc2 hsp2 hQ => .done _ ?_
  obtain ⟨hout, hf, hsv⟩ := hQ
  simp only [ReduceMap.outOf, ReduceMap.inOf, hA.rdi, hA.rsi, hz] at hout hf
  have ho0 := hout 0 (by decide)
  have ho1 := hout 1 (by decide)
  simp only [Nat.mul_zero, Nat.zero_add, Nat.mul_one, BitVec.add_zero, BitVec.add_assoc, ← BitVec.ofNat_add,
    Nat.reduceAdd] at ho0 ho1
  rw [hA.w96, hA.w104] at ho0
  rw [hA.w112, hA.w120] at ho1
  have hR : ∀ q, (InRange (G m + BitVec.ofNat 64 32) 16 q ∨ InRange (G m + BitVec.ofNat 64 8) 16 q) →
      InRange (G m) 200 q := fun q h => by
    rcases h with h | h
    · exact h.widen (by decide) (hpre.kNw.mono (by decide)) (by decide)
    · exact h.widen (by decide) (hpre.kNw.mono (by decide)) (by decide)
  refine ⟨hpc2, hA.ge, hA.lt, ho0, ho1, (hsv.1 .rbx rfl).trans hA.rbx, (hsv.1 .r14 rfl).trans hA.r14,
    (hsv.1 .r12 rfl).trans hA.r12, (hsv.1 .r13 rfl).trans hA.r13,
    hsp2.trans (by rw [hA.rsp, BitVec.add_assoc, ← BitVec.ofNat_add]),
    fix_of hA.fix hf (fun o ho j hj => by rintro (h | h) <;> revert h <;> range_omega) hsv.2.1 hsv.2.2,
    prog_of hpre hA.prog (Nat.le_of_lt hA.lt) hf hR⟩

/-! ## The row head -/

theorem nS_eval {m : MachineData} {E : Env} (hW : (Sym.load 1 0 8).eval E = wOf m)
    (hWl : (Sym.load 2 8 8).eval E = wlOf m) : nS.eval E = BitVec.ofNat 64 (nOf m) := by
  show (if (SBool.cmp .ult .W64 (.load 1 0 8) (.load 2 8 8)).eval E then (Sym.load 1 0 8).eval E
    else (Sym.load 2 8 8).eval E) = _
  simp only [SBool.eval, CmpOp.apply, low_W64, BitVec.ult, hW, hWl]
  unfold nOf
  by_cases h : (wOf m).toNat < (wlOf m).toNat
  · simp only [h, decide_true, ↓reduceIte, Nat.min_eq_left (Nat.le_of_lt h)]
    exact ((BitVec.ofNat_toNat 64 _).trans (BitVec.setWidth_eq _)).symm
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.min_eq_right (Nat.le_of_not_lt h)]
    exact ((BitVec.ofNat_toNat 64 _).trans (BitVec.setWidth_eq _)).symm

/-- **The row head**: the bounds checks, then the products' head, or for an empty dot `try_map`. -/
theorem oturn {k : Nat} (hp : Placed code k) (htm : Spec (Labels.label tmL) ReduceMap.Pre ReduceMap.Post)
    {m : MachineData} (hpre : Pre m) {i : Nat} (st : MachineState) (hH : OHead k m i st) :
    Eventually (step1 Host.exe) (fun st' => IHead k m i 0 st' ∨ A89 k m i st') st := by
  obtain ⟨hg, hal⟩ := g_nat hpre
  have k0 := hpre.kNw
  unfold NoWrap at k0
  have hk := hH.fix.kept
  have hge := hH.ge
  have hlt := hH.lt
  have hb := hpre.bnd i hge hlt
  have hrl : (rlenOf m).toNat < 2 ^ 64 := (rlenOf m).isLt
  have hle : i ≤ eOf m := Nat.le_of_lt hlt
  let E := Env.ofMachine st.data [(G m, 208), (wpOf m, 8), (hdrOf m, 16)] (fun _ => 0) (Host.addrOf (k + 89)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨hpre.kMap.of_kept hk, hpre.kNw⟩, ⟨hpre.pMap.of_kept hk, hpre.pNw⟩,
    ⟨hpre.hMap.of_kept hk, hpre.hNw⟩, trivial⟩ (by simp [E, hpre.kp, hpre.kh, hpre.ph])
  have hl0 : ∀ o, o + 8 ≤ 208 → (Sym.load 0 o 8).eval E = word st.data.dmem (G m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq (r := 0) rfl (hpre.kMap.of_kept hk) ho
  have hW : (Sym.load 1 0 8).eval E = wOf m := by
    show E.load 1 0 8 = _
    rw [load_eq (r := 1) rfl (hpre.pMap.of_kept hk) (by decide), rdw hpre hle hH.prog.frame hpre.op hpre.kp hpre.pNw
      (by decide), BitVec.add_zero]
    rfl
  have hWp : (Sym.load 2 0 8).eval E = wtpOf m := by
    show E.load 2 0 8 = _
    rw [load_eq (r := 2) rfl (hpre.hMap.of_kept hk) (by decide), rdw hpre hle hH.prog.frame hpre.oh hpre.kh hpre.hNw
      (by decide), BitVec.add_zero]
    rfl
  have hWl : (Sym.load 2 8 8).eval E = wlOf m := by
    show E.load 2 8 8 = _
    rw [load_eq (r := 2) rfl (hpre.hMap.of_kept hk) (by decide), rdw hpre hle hH.prog.frame hpre.oh hpre.kh hpre.hNw
      (by decide)]
    rfl
  have hn := nS_eval hW hWl
  have hm : Match E SO st.data := by
    have h0 : Match E (init [208, 8, 16] [(.rsp, .ptr 0 32), (.rsi, .load 0 56 8), (.r12, .ptr 0 96),
        (.r13, .ptr 0 32)]) st.data :=
      match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨hH.rsp.trans (eval_ptr rfl 32).symm,
        hH.rsi.trans ((hl0 56 (by decide)).trans hH.fix.s56).symm, hH.r12.trans (eval_ptr rfl 96).symm,
        hH.r13.trans (eval_ptr rfl 32).symm, trivial⟩ trivial trivial trivial
    refine (h0.withAlias ?_).withAlias ?_
    · rw [hl0 72 (by decide), hH.fix.s72, Env.base_eq (b := wpOf m) (n := 8) rfl]
      exact (BitVec.add_zero _).symm
    · rw [hl0 56 (by decide), hH.fix.s56, Env.base_eq (b := hdrOf m) (n := 16) rfl]
      exact (BitVec.add_zero _).symm
  have hWi : (BinOp.apply .mul .W64 (wOf m) (BitVec.ofNat 64 i)).toNat = (wOf m).toNat * i := bv_mul_nat (by omega)
  have hi14 : (Sym.reg .r14).eval E = BitVec.ofNat 64 i := hH.r14
  have hrl' : (Sym.load 0 80 8).eval E = rlenOf m := (hl0 80 (by decide)).trans hH.fix.s80
  have hok := wO_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨hrg2, hmi2⟩, hww2⟩, hr2⟩, hrg3⟩, hm3⟩ := hok
  simp only [regsAre, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq] at hrg2 hrg3
  simp only [memIs, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq] at hmi2
  obtain ⟨si2, di2, sp2, bx2, r142, r122, r132⟩ := hrg2
  obtain ⟨m96, m104, m112, m120⟩ := hmi2
  obtain ⟨ax3, cx3, si3, di3, dx3, r83, r93, r103, sp3, r123, r133, r143⟩ := hrg3
  have hn0 : ∀ b : Bool, (SBool.cmp .eq .W64 (.bin .and .W64 nS nS) (.lit 0)).eval E = b → (b = true ↔ nOf m = 0) := by
    intro b hb
    simp only [SBool.eval, CmpOp.apply, low_W64, Sym.eval, BinOp.apply, ext_W64, BitVec.and_self] at hb
    rw [← hb, beq_iff_eq, show nS.eval E = _ from hn]
    have hn64 : nOf m < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.min_le_left _ _) (wOf m).isLt
    constructor
    · intro h
      have := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn64] at this
      exact this
    · intro h; rw [h]
  refine walk_then hp wO hwf (by walk_ret) hH.pc hm ⟨fun _ ⟨_, hc, _⟩ => ?_, fun _ ⟨_, hc, _⟩ => ?_,
    fun st1 ⟨hm1, hc, hpc1⟩ => ?_, fun st1 ⟨hm1, hc, hpc1⟩ => .done _ (.inl ?_), trivial⟩
  · exfalso
    have h : (SBool.cmp .ult .W64 (.load 0 80 8) (.bin .mul .W64 (.load 1 0 8) (.reg .r14))).eval E = true := hc.1
    simp only [SBool.eval, CmpOp.apply, low_W64, BitVec.ult, decide_eq_true_eq] at h
    rw [hrl', show (Sym.bin .mul .W64 (.load 1 0 8) (.reg .r14)).eval E = BinOp.apply .mul .W64
      ((Sym.load 1 0 8).eval E) ((Sym.reg .r14).eval E) from rfl, hW, hi14, hWi] at h
    omega
  · exfalso
    have h : ((SBool.cmp .ult .W64 (.load 1 0 8) (.bin .sub .W64 (.load 0 80 8) (.bin .mul .W64 (.load 1 0 8)
        (.reg .r14)))).not.and (SBool.cmp .eq .W64 (.load 1 0 8) (.bin .sub .W64 (.load 0 80 8) (.bin .mul .W64
        (.load 1 0 8) (.reg .r14)))).not).eval E = true := hc.1
    simp only [SBool.eval, CmpOp.apply, low_W64, BitVec.ult, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, beq_eq_false_iff_ne] at h
    rw [show (Sym.bin .sub .W64 (.load 0 80 8) (.bin .mul .W64 (.load 1 0 8) (.reg .r14))).eval E =
      BinOp.apply .sub .W64 (rlenOf m) (BinOp.apply .mul .W64 (wOf m) (BitVec.ofNat 64 i)) by
      rw [← hrl', ← hW, ← hi14]; rfl, hW] at h
    obtain ⟨h1, h2⟩ := h
    have e : (BinOp.apply .sub .W64 (rlenOf m) (BinOp.apply .mul .W64 (wOf m) (BitVec.ofNat 64 i))).toNat =
        (rlenOf m).toNat - (wOf m).toNat * i := by
      have hm' : BinOp.apply .mul .W64 (wOf m) (BitVec.ofNat 64 i) = wOf m * BitVec.ofNat 64 i := by
        simp only [BinOp.apply, low_W64, ext_W64]
      have hle' : (wOf m * BitVec.ofNat 64 i).toNat ≤ (rlenOf m).toNat := by rw [← hm', hWi]; omega
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr hle'), ← hm', hWi]
    rw [e] at h1
    exact h2 (BitVec.eq_of_toNat_eq (by rw [e]; omega))
  · -- An empty dot: `try_map` of zeros.
    have h0 := (hn0 _ hc.1).mp rfl
    simp only [Stop.Ok] at hpc1
    have hw1 : ∀ o, o + 8 ≤ 208 → word st1.data.dmem (G m + BitVec.ofNat 64 o) = (loadSym wO.S2.mem 0 o 8).eval E :=
      fun o ho => hm1.word hwf (r := 0) (sz := 208) (by rw [hr2]; rfl) rfl ho
    have hf := hm1.sameOutside_within hwf hww2
    refine Eventually.mono (callStep htm hpre st1 ⟨hpc1.1, hpc1.2, hge, hlt, (hm1.regs .rdi _ di2).trans (eval_ptr rfl 32),
      (hm1.regs .rsi _ si2).trans (eval_ptr rfl 96), (hm1.regs .rsp _ sp2).trans (eval_ptr rfl 24),
      by rw [hw1 96 (by decide), m96, h0]; rfl, by rw [hw1 104 (by decide), m104, h0]; rfl,
      by rw [hw1 112 (by decide), m112, h0]; rfl, by rw [hw1 120 (by decide), m120, h0]; rfl,
      by rw [hm1.regs .rbx _ bx2]; show BinOp.apply .add .W64 (st.data.regs.get64 .r14) (BitVec.ofNat 64 1) = _
         rw [hH.r14]; simp only [BinOp.apply, low_W64, ext_W64]; rfl,
      by rw [hm1.regs .r14 _ r142]; show BinOp.apply .shl .W64 (st.data.regs.get64 .r14) (BitVec.ofNat 64 4) = _
         rw [hH.r14]; simp only [BinOp.apply, low_W64, ext_W64]; rfl,
      (hm1.regs .r12 _ r122).trans (eval_ptr rfl 96), (hm1.regs .r13 _ r132).trans (eval_ptr rfl 32),
      fix_of hH.fix hf (notW (by decide) rfl hpre.kNw) (hm1.kept hwf) hm1.df,
      prog_of hpre hH.prog hle hf (inG (by decide) rfl hpre.kNw)⟩) fun _ h => .inr h
  · -- The products' head.
    have hnz : nOf m ≠ 0 := fun h => absurd ((hn0 _ hc.1).mpr h) (by decide)
    have hd : st1.data.dmem = st.data.dmem := Match.dmem_eq hm1 hwf hm3
    have hk1 : Kept m.dmem st1.data.dmem := hd ▸ hk
    refine ⟨hpc1, hge, hlt, by omega, ?_, (hm1.regs .r9 _ r93).trans hWp, (hm1.regs .r10 _ r103).trans rfl,
      (hm1.regs .rdx _ dx3).trans hn, (hm1.regs .rsi _ si3).trans rfl, (hm1.regs .rdi _ di3).trans rfl,
      (hm1.regs .rax _ ax3).trans rfl, (hm1.regs .rcx _ cx3).trans rfl, (hm1.regs .r14 _ r143).trans hH.r14,
      (hm1.regs .r12 _ r123).trans (eval_ptr rfl 96), (hm1.regs .r13 _ r133).trans (eval_ptr rfl 32),
      (hm1.regs .rsp _ sp3).trans (eval_ptr rfl 32), ?_, ?_⟩
    · rw [hm1.regs .r8 _ r83]
      show BinOp.apply .add .W64 ((Sym.load 0 48 8).eval E) (BinOp.apply .mul .W64 (BinOp.apply .mul .W64
        ((Sym.load 1 0 8).eval E) (st.data.regs.get64 .r14)) (BitVec.ofNat 64 8)) = _
      rw [hl0 48 (by decide), hH.fix.s48, hW, hH.r14]
      have hr0 := hpre.rNw
      unfold NoWrap at hr0
      apply BitVec.eq_of_toNat_eq
      rw [show BinOp.apply .add .W64 (rowsOf m) (BinOp.apply .mul .W64 (BinOp.apply .mul .W64 (wOf m)
          (BitVec.ofNat 64 i)) (BitVec.ofNat 64 8)) = rowsOf m + BinOp.apply .mul .W64 (wOf m) (BitVec.ofNat 64 i) *
          BitVec.ofNat 64 8 by simp only [BinOp.apply, low_W64, ext_W64],
        BitVec.toNat_add, BitVec.toNat_mul, hWi, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      omega
    · exact ⟨hd ▸ hH.fix.s48, hd ▸ hH.fix.s56, hd ▸ hH.fix.s64, hd ▸ hH.fix.s72, hd ▸ hH.fix.s80, hd ▸ hH.fix.s88,
        fun p hp => hd ▸ hH.fix.push p hp, hd ▸ hH.fix.retS, hk1, hm1.df.trans hH.fix.df⟩
    · exact hd ▸ hH.prog

/-! ## A product turn -/

/-- **A product turn**: weight `j` times word `j` into both limbs' sums; the next turn, or the last into `try_map`. -/
theorem iturn {k : Nat} (hp : Placed code k) (htm : Spec (Labels.label tmL) ReduceMap.Pre ReduceMap.Post)
    {m : MachineData} (hpre : Pre m) {i j : Nat} (st : MachineState) (hH : IHead k m i j st) :
    Eventually (step1 Host.exe) (fun st' => IHead k m i (j + 1) st' ∨ A89 k m i st') st := by
  obtain ⟨hg, hal⟩ := g_nat hpre
  have k0 := hpre.kNw
  have w0 := hpre.wNw
  have r0 := hpre.rNw
  unfold NoWrap at k0 w0 r0
  have hk := hH.fix.kept
  have hge := hH.ge
  have hlt := hH.lt
  have hjn := hH.jn
  have hb := hpre.bnd i hge hlt
  have hnW : nOf m ≤ (wOf m).toNat := Nat.min_le_left _ _
  have hle : i ≤ eOf m := Nat.le_of_lt hlt
  have hrw : 8 * ((wOf m).toNat * i + j) + 8 ≤ 8 * (rlenOf m).toNat := by
    have : (wOf m).toNat * i + j + 1 ≤ (rlenOf m).toNat := by omega
    omega
  let E := Env.ofMachine st.data [(G m, 208), (wtpOf m + BitVec.ofNat 64 (16 * j), 16),
    (rowsOf m + BitVec.ofNat 64 (8 * ((wOf m).toNat * i + j)), 8)] (fun _ => 0) (Host.addrOf (k + 89)).toBitVec
  have m1 : Mapped st.data.dmem (wtpOf m + BitVec.ofNat 64 (16 * j)) 16 :=
    (hpre.wMap.shift (o := 16 * j) (n' := 16) (by omega)).of_kept hk
  have m2 : Mapped st.data.dmem (rowsOf m + BitVec.ofNat 64 (8 * ((wOf m).toNat * i + j))) 8 :=
    (hpre.rMap.shift (o := 8 * ((wOf m).toNat * i + j)) (n' := 8) hrw).of_kept hk
  have a01 : Apart (G m) 208 (wtpOf m + BitVec.ofNat 64 (16 * j)) 16 :=
    hpre.kw.part hpre.kNw hpre.wNw (by omega) (by decide) (by decide)
  have a02 : Apart (G m) 208 (rowsOf m + BitVec.ofNat 64 (8 * ((wOf m).toNat * i + j))) 8 :=
    hpre.kr.part hpre.kNw hpre.rNw hrw (by decide) (by decide)
  have a12 : Apart (wtpOf m + BitVec.ofNat 64 (16 * j)) 16 (rowsOf m + BitVec.ofNat 64 (8 * ((wOf m).toNat * i + j))) 8 :=
    hpre.wr.shift hpre.wNw hpre.rNw (by omega) hrw (by decide) (by decide)
  have n1 : NoWrap (wtpOf m + BitVec.ofNat 64 (16 * j)) 16 := hpre.wNw.shift (o := 16 * j) (n' := 16) (by omega) (by decide)
  have n2 : NoWrap (rowsOf m + BitVec.ofNat 64 (8 * ((wOf m).toNat * i + j))) 8 :=
    hpre.rNw.shift (o := 8 * ((wOf m).toNat * i + j)) (n' := 8) hrw (by decide)
  have hwf : E.WF := Env.wf_of ⟨⟨hpre.kMap.of_kept hk, hpre.kNw⟩, ⟨m1, n1⟩, ⟨m2, n2⟩, trivial⟩ (by simp [E, a01, a02, a12])
  have hm : Match E SI st.data := by
    have h0 : Match E (init [208, 16, 8] [(.rsp, .ptr 0 32), (.r12, .ptr 0 96), (.r13, .ptr 0 32)]) st.data :=
      match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨hH.rsp.trans (eval_ptr rfl 32).symm, hH.r12.trans (eval_ptr rfl 96).symm,
        hH.r13.trans (eval_ptr rfl 32).symm, trivial⟩ trivial trivial trivial
    refine ((h0.withAlias ?_).withAlias ?_).withAlign (r := 0) (k := 4) ?_
    · show BinOp.apply .add .W64 (st.data.regs.get64 .r9) (BinOp.apply .shl .W64 (st.data.regs.get64 .r10)
        (BitVec.ofNat 64 4)) = _
      rw [Env.base_eq (b := wtpOf m + BitVec.ofNat 64 (16 * j)) (n := 16) rfl, hH.r9, hH.r10]
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [show shiftCount .W64 (BitVec.ofNat 64 4) = 4 from rfl]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofInt, Nat.shiftLeft_eq,
        Width.bits]
      omega
    · show BinOp.apply .add .W64 (st.data.regs.get64 .r8) (BinOp.apply .mul .W64 (st.data.regs.get64 .r10)
        (BitVec.ofNat 64 8)) = _
      rw [Env.base_eq (b := rowsOf m + BitVec.ofNat 64 (8 * ((wOf m).toNat * i + j))) (n := 8) rfl, hH.r8, hH.r10]
      simp only [BinOp.apply, low_W64, ext_W64]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofInt, Width.bits]
      omega
    · rw [Env.base_eq (b := G m) (n := 208) rfl]; omega
  have hw0 : (Sym.load 1 0 8).eval E = wt m 0 j := by
    show E.load 1 0 8 = _
    rw [load_eq (r := 1) rfl m1 (by decide), BitVec.add_zero, rdw hpre hle hH.prog.frame hpre.ow hpre.kw hpre.wNw
      (by omega)]
    unfold wt
    rw [Nat.mul_zero, Nat.add_zero]
  have hw1 : (Sym.load 1 8 8).eval E = wt m 1 j := by
    show E.load 1 8 8 = _
    rw [load_eq (r := 1) rfl m1 (by decide), BitVec.add_assoc, ← BitVec.ofNat_add,
      rdw hpre hle hH.prog.frame hpre.ow hpre.kw hpre.wNw (by omega)]
    unfold wt
    rw [Nat.mul_one]
  have hr : (Sym.load 2 0 8).eval E = rowW m i j := by
    show E.load 2 0 8 = _
    rw [load_eq (r := 2) rfl m2 (by decide), BitVec.add_zero, rdw hpre hle hH.prog.frame hpre.orr hpre.kr hpre.rNw hrw]
    rfl
  have hl : ∀ (c q : Nat) (a : Sym), a.eval E = wt m c j → (lane a q).eval E =
      (BitVec.clmul (wt m c j) (rowW m i j)).extractLsb' (64 * q) 64 → True := fun _ _ _ _ _ => trivial
  clear hl
  have l00 : (lane (.load 1 0 8) 0).eval E = pLo m 0 i j := by
    show (Sym.vlane (pL (.load 1 0 8) (.load 2 0 8)) 0).eval E = _
    rw [pL_lane0, hw0, hr]; rfl
  have l01 : (lane (.load 1 0 8) 1).eval E = pHi m 0 i j := by
    show (Sym.vlane (pL (.load 1 0 8) (.load 2 0 8)) 1).eval E = _
    rw [pL_lane1, hw0, hr]; rfl
  have l10 : (lane (.load 1 8 8) 0).eval E = pLo m 1 i j := by
    show (Sym.vlane (pL (.load 1 8 8) (.load 2 0 8)) 0).eval E = _
    rw [pL_lane0, hw1, hr]; rfl
  have l11 : (lane (.load 1 8 8) 1).eval E = pHi m 1 i j := by
    show (Sym.vlane (pL (.load 1 8 8) (.load 2 0 8)) 1).eval E = _
    rw [pL_lane1, hw1, hr]; rfl
  have hx : ∀ (r : Reg64) (a : Sym) (v w : BitVec 64), st.data.regs.get64 r = v → a.eval E = w →
      (Sym.bin .xor .W64 (.reg r) a).eval E = v ^^^ w := fun r a v w h1 h2 => by
    show BinOp.apply .xor .W64 (st.data.regs.get64 r) (a.eval E) = _
    rw [h1, h2]; simp only [BinOp.apply, low_W64, ext_W64]
  have hn64 : nOf m < 2 ^ 64 := Nat.lt_of_le_of_lt hnW (wOf m).isLt
  have hcond : ∀ b : Bool, (SBool.not (SBool.cmp .eq .W64 (.bin .add .W64 (.reg .r10) (.lit 1)) (.reg .rdx))).eval E =
      b → (b = true ↔ j + 1 ≠ nOf m) := by
    intro b hb
    simp only [SBool.eval, CmpOp.apply, low_W64, Sym.eval, BinOp.apply, ext_W64] at hb
    rw [← hb, show E.regs .r10 = _ from hH.r10, show E.regs .rdx = _ from hH.rdx, ← BitVec.ofNat_add]
    simp only [Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq]
    constructor
    · intro h h'; exact h (by rw [h'])
    · intro h h'
      apply h
      have := congrArg BitVec.toNat h'
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hn64] at this
      exact this
  have hok := wI_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨hrg0, hww0⟩, hr0⟩, hrg1⟩, hmi1⟩, hww1⟩, hr1⟩ := hok
  simp only [regsAre, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq] at hrg0 hrg1
  simp only [memIs, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq] at hmi1
  obtain ⟨ax0, cx0, si0, di0, dx0, r80, r90, r100, sp0, r120, r130, r140⟩ := hrg0
  obtain ⟨si1, di1, sp1, bx1, r141, r121, r131⟩ := hrg1
  obtain ⟨m96, m104, m112, m120⟩ := hmi1
  refine walk_then hp wI hwf ⟨trivial, rfl, trivial, rfl, trivial⟩ hH.pc hm ⟨fun st1 ⟨hm1, hc, hpc1⟩ => .done _ (.inl ?_),
    fun st1 ⟨hm1, hc, hpc1⟩ => ?_, fun _ ⟨_, hc, _⟩ => ?_, fun _ ⟨_, hc, _⟩ => ?_, trivial⟩
  · have hn1 := (hcond _ hc.1).mp rfl
    have hf := hm1.sameOutside_within hwf hww0
    refine ⟨hpc1, hge, hlt, by omega, (hm1.regs .r8 _ r80).trans hH.r8, (hm1.regs .r9 _ r90).trans hH.r9, ?_,
      (hm1.regs .rdx _ dx0).trans hH.rdx, (hm1.regs .rsi _ si0).trans (hx _ _ _ _ hH.rsi l00),
      (hm1.regs .rdi _ di0).trans (hx _ _ _ _ hH.rdi l01), (hm1.regs .rax _ ax0).trans (hx _ _ _ _ hH.rax l10),
      (hm1.regs .rcx _ cx0).trans (hx _ _ _ _ hH.rcx l11), (hm1.regs .r14 _ r140).trans hH.r14,
      (hm1.regs .r12 _ r120).trans (eval_ptr rfl 96), (hm1.regs .r13 _ r130).trans (eval_ptr rfl 32),
      (hm1.regs .rsp _ sp0).trans (eval_ptr rfl 32),
      fix_of hH.fix hf (notW (by decide) rfl hpre.kNw) (hm1.kept hwf) hm1.df,
      prog_of hpre hH.prog hle hf (inG (by decide) rfl hpre.kNw)⟩
    rw [hm1.regs .r10 _ r100]
    show BinOp.apply .add .W64 (st.data.regs.get64 .r10) (BitVec.ofNat 64 1) = _
    rw [hH.r10]; simp only [BinOp.apply, low_W64, ext_W64, ← BitVec.ofNat_add]
  · have hn1 : j + 1 = nOf m := by
      have := hcond _ hc.1
      simp only [Bool.false_eq_true, false_iff, ne_eq, Decidable.not_not] at this
      exact this
    simp only [Stop.Ok] at hpc1
    have hwd : ∀ o, o + 8 ≤ 208 → word st1.data.dmem (G m + BitVec.ofNat 64 o) = (loadSym wI.S1.mem 0 o 8).eval E :=
      fun o ho => hm1.word hwf (r := 0) (sz := 208) (by rw [hr1]; rfl) rfl ho
    have hf := hm1.sameOutside_within hwf hww1
    refine Eventually.mono (callStep htm hpre st1 ⟨hpc1.1, hpc1.2, hge, hlt,
      (hm1.regs .rdi _ di1).trans (eval_ptr rfl 32), (hm1.regs .rsi _ si1).trans (eval_ptr rfl 96),
      (hm1.regs .rsp _ sp1).trans (eval_ptr rfl 24),
      by rw [hwd 96 (by decide), m96, hx _ _ _ _ hH.rsi l00, ← hn1]; rfl,
      by rw [hwd 104 (by decide), m104, hx _ _ _ _ hH.rdi l01, ← hn1]; rfl,
      by rw [hwd 112 (by decide), m112, hx _ _ _ _ hH.rax l10, ← hn1]; rfl,
      by rw [hwd 120 (by decide), m120, hx _ _ _ _ hH.rcx l11, ← hn1]; rfl,
      by rw [hm1.regs .rbx _ bx1]; show BinOp.apply .add .W64 (st.data.regs.get64 .r14) (BitVec.ofNat 64 1) = _
         rw [hH.r14]; simp only [BinOp.apply, low_W64, ext_W64]; rfl,
      by rw [hm1.regs .r14 _ r141]; show BinOp.apply .shl .W64 (st.data.regs.get64 .r14) (BitVec.ofNat 64 4) = _
         rw [hH.r14]; simp only [BinOp.apply, low_W64, ext_W64]; rfl,
      (hm1.regs .r12 _ r121).trans (eval_ptr rfl 96), (hm1.regs .r13 _ r131).trans (eval_ptr rfl 32),
      fix_of hH.fix hf (notW (by decide) rfl hpre.kNw) (hm1.kept hwf) hm1.df,
      prog_of hpre hH.prog hle hf (inG (by decide) rfl hpre.kNw)⟩) fun _ h => .inr h
  · exfalso
    have h : flagC.eval E = false := hc.2.1
    rw [flag_set] at h
    exact absurd h (by decide)
  · exfalso
    have h : flagC.eval E = false := hc.2.1
    rw [flag_set] at h
    exact absurd h (by decide)

/-! ## The store after `try_map` -/

omit [Host] in
theorem outAt_eq {m : MachineData} {i : Nat} (h : sOf m ≤ i) :
    outAt m i = outR m + BitVec.ofNat 64 (16 * (i - sOf m)) := by
  unfold outR outAt
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 16 * sOf m + 16 * (i - sOf m) = 16 * i by omega]

/-- **The store**: the dot product into `out[i]`; the next row's head, or the return. -/
theorem rturn {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {i : Nat} (st : MachineState)
    (hA : A89 k m i st) : Eventually (step1 Host.exe) (fun st' => OHead k m (i + 1) st' ∨ Ret m st') st := by
  obtain ⟨hg, -⟩ := g_nat hpre
  have k0 := hpre.kNw
  have o0 := hpre.oNw
  have ko := hpre.ko
  unfold NoWrap at k0 o0
  unfold Apart at ko
  simp only [oN] at o0 ko
  have hk := hA.fix.kept
  have hge := hA.ge
  have hlt := hA.lt
  have he : eOf m < 2 ^ 64 := (m.regs.get64 .rdx).isLt
  have hoe := outAt_eq (m := m) hge
  have hmo : Mapped st.data.dmem (outAt m i) 16 := by
    rw [hoe]; exact (hpre.oMap.shift (by unfold oN; omega)).of_kept hk
  have hno : NoWrap (outAt m i) 16 := by rw [hoe]; exact hpre.oNw.shift (by unfold oN; omega) (by decide)
  have hgo : Apart (G m) 208 (outAt m i) 16 := by
    rw [hoe]; exact hpre.ko.part hpre.kNw hpre.oNw (by unfold oN; omega) (by decide) (by decide)
  let E := Env.ofMachine st.data [(G m, 208), (outAt m i, 16)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨hpre.kMap.of_kept hk, hpre.kNw⟩, ⟨hmo, hno⟩, trivial⟩ (by simp [E, hgo])
  have hl0 : ∀ o, o + 8 ≤ 208 → (Sym.load 0 o 8).eval E = word st.data.dmem (G m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq (r := 0) rfl (hpre.kMap.of_kept hk) ho
  have hm : Match E SR st.data := by
    have h0 : Match E (init [208, 16] [(.rsp, .ptr 0 32)]) st.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hA.rsp.trans (eval_ptr rfl 32).symm, trivial⟩ trivial trivial trivial
    refine h0.withAlias ?_
    show BinOp.apply .add .W64 ((Sym.load 0 64 8).eval E) (st.data.regs.get64 .r14) = _
    rw [Env.base_eq (b := outAt m i) (n := 16) rfl, hl0 64 (by decide), hA.fix.s64, hA.r14]
    simp only [BinOp.apply, low_W64, ext_W64]
    unfold outAt
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofInt, Nat.shiftLeft_eq,
      Width.bits]
    omega
  have hok := wR_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨hrg0, hmi0⟩, hww0⟩, hr0⟩, hrg1⟩, hmi1⟩, hww1⟩, hr1⟩ := hok
  simp only [regsAre, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq] at hrg0 hrg1
  simp only [memIs, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq] at hmi0 hmi1
  obtain ⟨si0, sp0, r120, r130, r140⟩ := hrg0
  obtain ⟨sp1, bx1, r121, r131, r141, r151, rbp1⟩ := hrg1
  obtain ⟨o00, o08⟩ := hmi0
  obtain ⟨o10, o18⟩ := hmi1
  -- What the store leaves.
  have after : ∀ (S : SState) (st' : MachineState), Match E S st'.data → writesWithin S [(1, 0, 16)] = true →
      S.regions = [208, 16] → loadSym S.mem 1 0 8 = .load 0 32 8 → loadSym S.mem 1 8 8 = .load 0 40 8 →
      Fix m st'.data ∧ Prog m st'.data.dmem (i + 1) := by
    intro S st' hm' hww hr ho0 ho8
    have hf : SameOutside st.data.dmem st'.data.dmem (InRange (outAt m i) 16) := by
      have h := hm'.sameOutside_range hwf hww (r := 1) (sz := 16) (lo := 0) (hi := 16) rfl hno (by decide)
      simp only [BitVec.add_zero, Nat.sub_zero] at h
      exact h
    have hwo : ∀ o, o + 8 ≤ 16 → word st'.data.dmem (outAt m i + BitVec.ofNat 64 o) = (loadSym S.mem 1 o 8).eval E :=
      fun o ho => hm'.word hwf (r := 1) (sz := 16) (by rw [hr]; rfl) rfl ho
    have hnw' : NoWrap (outR m) (16 * (i + 1 - sOf m)) := by unfold NoWrap; omega
    refine ⟨fix_of hA.fix hf (fun o ho j hj => hgo.symm.notIn hno hpre.kNw (by decide) (by omega) hj)
      (hm'.kept hwf) hm'.df, fun t h1 h2 => ?_, (hA.prog.frame.trans hf).mono fun p hp => ?_⟩
    · rcases Nat.lt_or_ge t i with h | h
      · have he1 := outAt_nat hpre h1 (by omega)
        have he2 := outAt_nat hpre hge hlt
        have hs : ∀ o, o + 8 ≤ 16 → word st'.data.dmem (outAt m t + BitVec.ofNat 64 o) =
            word st.data.dmem (outAt m t + BitVec.ofNat 64 o) := fun o ho => hf.word fun j hj => by range_omega
        obtain ⟨d1, d2⟩ := hA.prog.done t h1 h
        have e0 := hs 0 (by decide)
        rw [BitVec.add_zero] at e0
        exact ⟨e0.trans d1, (hs 8 (by decide)).trans d2⟩
      · obtain rfl : t = i := by omega
        have e0 := hwo 0 (by decide)
        rw [BitVec.add_zero, ho0, hl0 32 (by decide), hA.w32] at e0
        rw [hwo 8 (by decide), ho8, hl0 40 (by decide), hA.w40]
        exact ⟨e0, rfl⟩
    · rcases hp with (hp | hp) | hp
      · exact .inl (hp.mono (by omega))
      · exact .inr hp
      · rw [hoe] at hp
        exact .inl (hp.widen (by omega) hnw' (by decide))
  have hcond : ∀ b : Bool, (SBool.not (SBool.cmp .eq .W64 (.reg .rbx) (.load 0 88 8))).eval E = b →
      (b = true ↔ i + 1 ≠ eOf m) := by
    intro b hb
    simp only [SBool.eval, CmpOp.apply, low_W64] at hb
    rw [← hb, show (Sym.reg .rbx).eval E = _ from hA.rbx, show (Sym.load 0 88 8).eval E = _ from
      (hl0 88 (by decide)).trans hA.fix.s88, ← show BitVec.ofNat 64 (i + 1) = BitVec.ofNat 64 i + 1 from
      BitVec.ofNat_add _ _]
    simp only [Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq]
    unfold eOf
    constructor
    · intro h h'; exact h (BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact h'))
    · intro h h'
      apply h
      have := congrArg BitVec.toNat h'
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold eOf at he hlt; omega)] at this
      exact this
  refine walk_then hp wR hwf (by walk_ret) hA.pc hm ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl ?_),
    fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr ?_), trivial⟩
  · have hn := (hcond _ hc.1).mp rfl
    obtain ⟨hF, hP⟩ := after _ st' hm' hww0 hr0 o00 o08
    exact ⟨hpc', Nat.le_succ_of_le hge, by omega, (hm'.regs .r14 _ r140).trans (hA.rbx.trans (BitVec.ofNat_add _ _).symm),
      (hm'.regs .rsi _ si0).trans ((hl0 56 (by decide)).trans hA.fix.s56), (hm'.regs .r12 _ r120).trans hA.r12,
      (hm'.regs .r13 _ r130).trans hA.r13, (hm'.regs .rsp _ sp0).trans (eval_ptr rfl 32), hF, hP⟩
  · have hn : i + 1 = eOf m := by
      have := hcond _ hc.1
      simp only [Bool.false_eq_true, false_iff, ne_eq, Decidable.not_not] at this
      exact this
    obtain ⟨hF, hP⟩ := after _ st' hm' hww1 hr1 o10 o18
    have hpush : ∀ p ∈ pushL, word st.data.dmem (G m + BitVec.ofNat 64 p.2) = m.regs.get64 p.1 := hA.fix.push
    have hp1 := hpush (.rbx, 152) (by simp [pushL])
    have hp2 := hpush (.r12, 160) (by simp [pushL])
    have hp3 := hpush (.r13, 168) (by simp [pushL])
    have hp4 := hpush (.r14, 176) (by simp [pushL])
    have hp5 := hpush (.r15, 184) (by simp [pushL])
    have hp6 := hpush (.rbp, 192) (by simp [pushL])
    refine ⟨?_, ?_, fun t h1 h2 => hP.done t h1 (by omega), by rw [hn] at hP; exact hP.frame, fun r hr => ?_,
      hF.kept, hF.df⟩
    · rw [hpc', show (Sym.load 0 200 8).eval E = E.load 0 200 8 from rfl, load_eq (r := 0) rfl (hpre.kMap.of_kept hk)
        (by decide), hA.fix.retS]
      rfl
    · rw [show rspOf st'.data = _ from hm'.regs .rsp _ sp1]
      refine (eval_ptr (env := E) (sz := 208) rfl 208).trans ?_
      rw [← g_add m, BitVec.add_assoc, ← BitVec.ofNat_add]
    · cases r <;> simp only [calleeSaved, Bool.false_eq_true] at hr
      · exact (hm'.regs .rbx _ bx1).trans ((hl0 152 (by decide)).trans hp1)
      · exact (hm'.regs .rbp _ rbp1).trans ((hl0 192 (by decide)).trans hp6)
      · exact (hm'.regs .r12 _ r121).trans ((hl0 160 (by decide)).trans hp2)
      · exact (hm'.regs .r13 _ r131).trans ((hl0 168 (by decide)).trans hp3)
      · exact (hm'.regs .r14 _ r141).trans ((hl0 176 (by decide)).trans hp4)
      · exact (hm'.regs .r15 _ r151).trans ((hl0 184 (by decide)).trans hp5)

/-! ## The contract -/

/-- **The contract**: placed anywhere, the task writes each row's dot product into its slot. -/
theorem spec {k : Nat} (hp : Placed code k) (htm : Spec (Labels.label tmL) ReduceMap.Pre ReduceMap.Post) :
    Spec (Host.addrOf k) Pre Post := by
  intro m hpre
  have he : eOf m < 2 ^ 64 := (m.regs.get64 .rdx).isLt
  refine Eventually.bind (entry hp hpre) fun st h => h.elim (fun hR => .done _ ⟨hR.1, hR.2.1, hR.2.2⟩) fun hO => ?_
  refine Sym.loop (Q := Ret m) (fun n st => (∃ i, n = (eOf m - i) * 73786976294838206464 ∧ OHead k m i st) ∨
      (∃ i j, n = (eOf m - i) * 73786976294838206464 - 1 - j ∧ IHead k m i j st) ∨
      (∃ i, n = (eOf m - i) * 73786976294838206464 - 36893488147419103232 ∧ A89 k m i st)) (fun _ st hs => ?_)
      (.inl ⟨sOf m, rfl, hO⟩)
  rcases hs with ⟨i, hn, hH⟩ | ⟨i, j, hn, hH⟩ | ⟨i, hn, hA⟩
  · have hlt := hH.lt
    exact Eventually.mono (oturn hp htm hpre st hH) fun st' h => h.elim
      (fun h => .inr ⟨(eOf m - i) * 73786976294838206464 - 1 - 0, by omega, .inr (.inl ⟨i, 0, rfl, h⟩)⟩)
      fun h => .inr ⟨(eOf m - i) * 73786976294838206464 - 36893488147419103232, by omega, .inr (.inr ⟨i, rfl, h⟩)⟩
  · have hlt := hH.lt
    have hj : j < 18446744073709551616 :=
      Nat.lt_of_lt_of_le hH.jn (Nat.le_trans (Nat.min_le_left _ _) (Nat.le_of_lt (wOf m).isLt))
    exact Eventually.mono (iturn hp htm hpre st hH) fun st' h => h.elim
      (fun h => .inr ⟨(eOf m - i) * 73786976294838206464 - 1 - (j + 1), by omega, .inr (.inl ⟨i, j + 1, rfl, h⟩)⟩)
      fun h => .inr ⟨(eOf m - i) * 73786976294838206464 - 36893488147419103232, by omega, .inr (.inr ⟨i, rfl, h⟩)⟩
  · have hlt := hA.lt
    exact Eventually.mono (rturn hp hpre st hA) fun st' h => h.elim
      (fun h => .inr ⟨(eOf m - (i + 1)) * 73786976294838206464, by omega, .inl ⟨i + 1, rfl, h⟩⟩) fun h => .inl h

end

end

end X86.Pilot.DotRowsTask
