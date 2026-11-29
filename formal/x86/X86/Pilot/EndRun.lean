module

public import X86.Pilot.MulUnreduced
public import X86.Pilot.VecLanes
public import X86.Sym.ByteChain
public import X86.Code.F.End_run
public meta import X86.Code.F.End_run
public meta import X86.Sym

/-!
# Pilot: `stack_open::basis::Projection::end_run`, a loop of calls to `F128x8::mul_unreduced`

`end_run(&mut self)` (`crates/stable_prover/pcs/src/stack_open/basis.rs`): for each ring's run with a fold, each of
its eight `sigma` accumulators gains `fold[k].mul_unreduced(splat(mass))`; then every run's fold is `None` and its mass
zero. LTO passes the runs' address in RDI and their number in RSI. A run is 3136 bytes: the fold's tag byte at 0, its
eight `F128x8` from 32, the eight `Acc8` sums from 1056, the mass at 3104. The frame is aligned down to 32 bytes; the
splat and `mul_unreduced`'s output live there.
-/

namespace X86.Pilot.EndRun

open X86.Sym X86.Code.F.End_run
open X86.Pilot.MulUnreduced (kar)

@[expose] public section

def mulL : Label := "_RNvMs_NtNtNtCs6oLncNRssAI_17stable_primitives5field5lanes3x86NtB4_6F128x813mul_unreduced"

/-- At the entry: the saves' area and the return address, 56 bytes from RSP - 48 (region 0). -/
def SE : SState := init [56] [(.rsp, .ptr 0 48)]
/-- After the alignment: the frame from 32 below RSP (region 0, 32-byte aligned). -/
def SP : SState := init [512] [(.rsp, .ptr 0 32)]
/-- A run's head: the frame (region 0), the run (region 1), both 32-byte aligned. -/
def SO : SState := ((init [512, 3136] [(.rsp, .ptr 0 32), (.rbx, .ptr 1 0), (.r13, .ptr 1 32), (.r14, .ptr 0 224),
  (.r15, .ptr 0 96)]).withAlign 0 5).withAlign 1 5
/-- Accumulator `k`'s turn. -/
def SI (k : Nat) : SState := ((init [512, 3136] [(.rsp, .ptr 0 32), (.rbx, .ptr 1 0), (.r13, .ptr 1 32),
  (.r14, .ptr 0 224), (.r15, .ptr 0 96), (.r12, .lit (128 * k))]).withAlign 0 5).withAlign 1 5
/-- The exit: the saves' area, RBP 40 into it. -/
def SX : SState := init [56] [(.rbp, .ptr 0 40)]

sym_walk wE := run code jumps [12] 0 SE
sym_walk wP := run code jumps [19] 12 SP
sym_walk wO := run code jumps [19, 25, 71] 19 SO
def wI (k : Nat) : Option (List Leaf) := run code jumps [] 25 (SI k)
def wR (k : Nat) : Option (List Leaf) := run code jumps [19, 25, 71] 36 (SI k)
sym_walk wX := run code jumps [] 71 SX

def kept5 : List Reg64 := [.rbx, .r12, .r13, .r14, .r15]

/-- RSP after the alignment, from the saves' area. -/
def alS : Sym := .bin .sub .W64 (.bin .and .W64 (.ptr 0 0) (.lit 18446744073709551584)) (.lit 480)
/-- The runs' end, `rdi + 3136 rsi`. -/
def endS : Sym := .bin .add .W64 (.reg .rdi) (.bin .mul .W64 (.reg .rsi) (.lit 3136))
/-- A lane `k` of a `vxorps` of a value with itself: zero. -/
def isZ (s : Sym) (k : Nat) : Bool :=
  match s with
  | .vlane (.un .low .W128 (.bin .xor .W128 v v')) k' => v == v' && k' == k
  | _ => false
/-- The mass broadcast, lane `j`. -/
def splS (j : Nat) : Sym := .vlane (.un .low .W256 (.un .broadcast128 .W256 (.lanes4 (.load 1 3104 8) (.load 1 3112 8)
  (.lit 0) (.lit 0)))) j

theorem wE_ok : (wE.S0.reg .rsp == some (.ptr 0 56) && csOk wE.S0 && wE.S0.mem == [] &&
    wE.S1.reg .rsp == some alS && wE.S1.reg .rbp == some (.ptr 0 40) && wE.S1.reg .rdi == some (.reg .rdi) &&
    wE.S1.reg .rsi == some (.reg .rsi) &&
    [0, 1, 2, 3, 4, 5].all (fun i => loadSym wE.S1.mem 0 (8 * i) 8 ==
      .reg ([Reg64.rbx, .r12, .r13, .r14, .r15, .rbp].getD i .rax)) &&
    writesWithin wE.S1 [(0, 0, 48)] && wE.S1.regions == [56]) = true := by decide +kernel

theorem wP_ok : (wP.S0.reg .rbx == some (.reg .rdi) && wP.S0.reg .r13 == some (.bin .add .W64 (.reg .rdi) (.lit 32)) &&
    wP.S0.reg .r14 == some (.ptr 0 224) && wP.S0.reg .r15 == some (.ptr 0 96) && wP.S0.reg .rsp == some (.ptr 0 32) &&
    wP.S0.reg .rbp == some (.reg .rbp) && loadSym wP.S0.mem 0 56 8 == endS && writesWithin wP.S0 [(0, 56, 64)] &&
    wP.S0.regions == [512]) = true := by decide +kernel

/-- The registers a run's walks keep. -/
def keepO (S : SState) : Bool :=
  S.reg .r14 == some (.ptr 0 224) && S.reg .r15 == some (.ptr 0 96) && S.reg .rsp == some (.ptr 0 32) &&
    S.reg .rbp == some (.reg .rbp) && S.regions == [512, 3136]

/-- A run's end: its tag and mass cleared, the next run. -/
def endOk (S : SState) : Bool :=
  S.reg .rbx == some (.ptr 1 3136) && S.reg .r13 == some (.ptr 1 3168) && findWrite 1 0 S.mem == some (.lit 0, 0) &&
    isZ (loadSym S.mem 1 3104 8) 0 && isZ (loadSym S.mem 1 3112 8) 1 && keepO S

theorem wO_ok : (endOk wO.S0 && writesWithin wO.S0 [(1, 0, 1), (1, 3104, 3120)] &&
    wO.S1.reg .rbx == some (.ptr 1 0) && wO.S1.reg .r13 == some (.ptr 1 32) && wO.S1.reg .r12 == some (.lit 0) &&
    (List.range 4).all (fun j => loadSym wO.S1.mem 0 (64 + 8 * j) 8 == splS j) && writesWithin wO.S1 [(0, 64, 96)] &&
    keepO wO.S1) = true := by decide +kernel

/-- Turn `k` reaches `mul_unreduced` with the splat copied. -/
def iOk (k : Nat) : Bool :=
  match wI k with
  | some [lf] => lf.stop == .call mulL 36 && lf.S.reg .rdi == some (.ptr 0 224) &&
      lf.S.reg .rsi == some (.ptr 1 (32 + 128 * k)) && lf.S.reg .rdx == some (.ptr 0 96) &&
      lf.S.reg .rsp == some (.ptr 0 24) && lf.S.reg .rbx == some (.ptr 1 0) && lf.S.reg .r13 == some (.ptr 1 32) &&
      lf.S.reg .r14 == some (.ptr 0 224) && lf.S.reg .r15 == some (.ptr 0 96) && lf.S.reg .r12 == some (.lit (128 * k)) &&
      lf.S.reg .rbp == some (.reg .rbp) &&
      (List.range 16).all (fun i => loadSym lf.S.mem 0 (96 + 8 * i) 8 == .load 0 (64 + 8 * (i % 4)) 8) &&
      writesWithin lf.S [(0, 24, 32), (0, 96, 224)] && lf.S.regions == [512, 3136]
  | _ => false

theorem i_ok : ∀ k < 8, iOk k = true := by decide +kernel

/-- Accumulator `k`'s words: the output XORed in. -/
def sigOk (k : Nat) (S : SState) : Bool :=
  (List.range 32).all fun j => loadSym S.mem 1 (1056 + 256 * k + 8 * j) 8 ==
    .bin .xor .W64 (.load 0 (224 + 8 * j) 8) (.load 1 (1056 + 256 * k + 8 * j) 8)

/-- The test past a run: not the runs' end. -/
def endC : SBool := (SBool.cmp .eq .W64 (.ptr 1 3136) (.load 0 56 8)).not

/-- Back from turn `k`: the next turn, or past the run's last. -/
def rOk (k : Nat) : Bool :=
  match wR k with
  | some [lf] => k < 7 && lf.stop == .at 25 && lf.S.reg .r12 == some (.lit (128 * (k + 1))) &&
      lf.S.reg .rbx == some (.ptr 1 0) && lf.S.reg .r13 == some (.ptr 1 32) && sigOk k lf.S &&
      writesWithin lf.S [(1, 1056 + 256 * k, 1312 + 256 * k)] && keepO lf.S
  | some [l0, l1] => k == 7 && l0.stop == .at 19 && l1.stop == .at 71 && l0.conds == [(endC, true)] &&
      l1.conds == [(endC, false)] && endOk l0.S && endOk l1.S &&
      sigOk 7 l0.S && sigOk 7 l1.S &&
      writesWithin l0.S [(1, 0, 1), (1, 3104, 3120), (1, 2848, 3104)] &&
      writesWithin l1.S [(1, 0, 1), (1, 3104, 3120), (1, 2848, 3104)]
  | _ => false

theorem r_ok : ∀ k < 8, rOk k = true := by decide +kernel

theorem wX_ok : (wX.S0.reg .rsp == some (.ptr 0 56) &&
    [0, 1, 2, 3, 4, 5].all (fun i => wX.S0.reg ([Reg64.rbx, .r12, .r13, .r14, .r15, .rbp].getD i .rax) ==
      some (.load 0 (8 * i) 8)) && wX.S0.mem == []) = true := by decide +kernel

theorem isZ_eval [Labels] (E : Env) {s : Sym} {k : Nat} (h : isZ s k = true) : s.eval E = 0 := by
  unfold isZ at h
  split at h
  · rename_i v v' k'
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, -⟩ := h
    simp only [Sym.eval, VSym.eval, VBin.apply, VUn.apply, BitVec.xor_self, vext, vlow]
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.take]
  · exact absurd h (by decide)

theorem splS_eval [Labels] (E : Env) {j : Nat} (hj : j < 4) :
    (splS j).eval E = (Sym.load 1 (3104 + 8 * (j % 2)) 8).eval E := by
  obtain rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  all_goals simp only [splS, Sym.eval, VSym.eval, VUn.apply, BitVec.zeroExtend_eq_setWidth]
  all_goals lane_simp

/-- The runs' address and number. -/
def Pof (m : MachineData) : BitVec 64 := m.regs.get64 .rdi
def nOf (m : MachineData) : Nat := (m.regs.get64 .rsi).toNat
/-- Run `r`. -/
def R (m : MachineData) (r : Nat) : BitVec 64 := Pof m + BitVec.ofNat 64 (3136 * r)
/-- The saves' area, the frame (32 below the aligned RSP), the stack the function may use. -/
def SA (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 48
def G (m : MachineData) : BitVec 64 := (SA m &&& BitVec.ofNat 64 18446744073709551584) - BitVec.ofNat 64 512
def T (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 608

/-- A byte's value. -/
def byteAt (d : DataMem) (a : BitVec 64) : Nat := ((d.get? a).getD 0).toNat
/-- Word `q` of coefficient `c` of element `e` in an `Acc8`: register `e / 2`'s `d_c`, its 128-bit lane `e % 2`. -/
def offE (e c q : Nat) : Nat := 64 * (e / 2) + 32 * c + 16 * (e % 2) + 8 * q
/-- Run `r`'s fold `k`, element `e`, word `h`; its mass; its sum `k`'s word at `o`. -/
def foldW (m : MachineData) (r k e h : Nat) : BitVec 64 := word m.dmem (R m r + BitVec.ofNat 64 (32 + 128 * k + 16 * e + 8 * h))
def massW (m : MachineData) (r h : Nat) : BitVec 64 := word m.dmem (R m r + BitVec.ofNat 64 (3104 + 8 * h))
def sigW (m : MachineData) (r k o : Nat) : BitVec 64 := word m.dmem (R m r + BitVec.ofNat 64 (1056 + 256 * k + o))
/-- `fold[k].mul_unreduced(splat(mass))`'s word. -/
def prodW (m : MachineData) (r k e c q : Nat) : BitVec 64 :=
  (kar c (foldW m r k e 0) (foldW m r k e 1) (massW m r 0) (massW m r 1)).extractLsb' (64 * q) 64

/-- Run `r` after `end_run`: each sum gained the product if the fold was there, the fold `None`, the mass zero. -/
def RunDone (m : MachineData) (d : DataMem) (r : Nat) : Prop :=
  (∀ k < 8, ∀ e < 8, ∀ c < 2, ∀ q < 2, word d (R m r + BitVec.ofNat 64 (1056 + 256 * k + offE e c q)) =
    sigW m r k (offE e c q) ^^^ (if byteAt m.dmem (R m r) = 0 then 0 else prodW m r k e c q)) ∧
  d.get? (R m r) = some 0 ∧ word d (R m r + BitVec.ofNat 64 3104) = 0 ∧ word d (R m r + BitVec.ofNat 64 3112) = 0

/-- The precondition: the runs 32-byte aligned; the runs and 608 bytes of stack below the return address data memory,
apart, not wrapping. -/
structure Pre (m : MachineData) : Prop where
  pAl : (Pof m).toNat % 32 = 0
  pMap : Mapped m.dmem (Pof m) (3136 * nOf m)
  pNw : NoWrap (Pof m) (3136 * nOf m)
  kLo : 608 ≤ (rspOf m).toNat
  kMap : Mapped m.dmem (T m) 616
  kNw : NoWrap (T m) 616
  pK : Apart (Pof m) (3136 * nOf m) (T m) 616

/-- The postcondition: every run done; nothing written but the runs and the stack below the return address; the
callee-saved registers kept. -/
def Post (m m' : MachineData) : Prop :=
  (∀ r < nOf m, RunDone m m'.dmem r) ∧
    SameOutside m.dmem m'.dmem (fun p => InRange (Pof m) (3136 * nOf m) p ∨ InRange (T m) 608 p) ∧ Saved m m'

/-- The return. -/
def Ret (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post m st.data

/-- What every point after the prologue keeps: RBP, the saves, the return address, the runs' end in the frame. -/
structure Fix (m : MachineData) (st : MachineState) : Prop where
  rbp : st.data.regs.get64 .rbp = SA m + BitVec.ofNat 64 40
  sv : ∀ i < 6, word st.data.dmem (SA m + BitVec.ofNat 64 (8 * i)) =
    m.regs.get64 ([Reg64.rbx, .r12, .r13, .r14, .r15, .rbp].getD i .rax)
  ret : word st.data.dmem (SA m + BitVec.ofNat 64 48) = word m.dmem (rspOf m)
  endW : word st.data.dmem (G m + BitVec.ofNat 64 56) = Pof m + BitVec.ofNat 64 (3136 * nOf m)
  df : st.data.df = m.df
  kept : Kept m.dmem st.data.dmem

section
variable [Host]

/-- At run `r`'s head. -/
structure OH (k : Nat) (m : MachineData) (r : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 19)
  lt : r < nOf m
  rbx : st.data.regs.get64 .rbx = R m r
  r13 : st.data.regs.get64 .r13 = R m r + BitVec.ofNat 64 32
  r14 : st.data.regs.get64 .r14 = G m + BitVec.ofNat 64 224
  r15 : st.data.regs.get64 .r15 = G m + BitVec.ofNat 64 96
  rsp : rspOf st.data = G m + BitVec.ofNat 64 32
  fix : Fix m st
  frame : SameOutside m.dmem st.data.dmem (fun p => ((Pof m).toNat ≤ p.toNat ∧ p.toNat < (Pof m).toNat + 3136 * r) ∨
    ((T m).toNat ≤ p.toNat ∧ p.toNat < (T m).toNat + 608))
  done : ∀ r' < r, RunDone m st.data.dmem r'

/-- At accumulator `k`'s turn of run `r`, whose fold is there. -/
structure IH (k0 : Nat) (m : MachineData) (r k : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k0 + 25)
  lt : r < nOf m
  k8 : k < 8
  tag : byteAt m.dmem (R m r) ≠ 0
  rbx : st.data.regs.get64 .rbx = R m r
  r13 : st.data.regs.get64 .r13 = R m r + BitVec.ofNat 64 32
  r14 : st.data.regs.get64 .r14 = G m + BitVec.ofNat 64 224
  r15 : st.data.regs.get64 .r15 = G m + BitVec.ofNat 64 96
  r12 : st.data.regs.get64 .r12 = BitVec.ofNat 64 (128 * k)
  rsp : rspOf st.data = G m + BitVec.ofNat 64 32
  fix : Fix m st
  frame : SameOutside m.dmem st.data.dmem (fun p => ((Pof m).toNat ≤ p.toNat ∧ p.toNat < (Pof m).toNat + 3136 * r) ∨
    ((R m r).toNat + 1056 ≤ p.toNat ∧ p.toNat < (R m r).toNat + 1056 + 256 * k) ∨
    ((T m).toNat ≤ p.toNat ∧ p.toNat < (T m).toNat + 608))
  done : ∀ r' < r, RunDone m st.data.dmem r'
  spl : ∀ j < 4, word st.data.dmem (G m + BitVec.ofNat 64 (64 + 8 * j)) = massW m r (j % 2)
  sig : ∀ k' < k, ∀ e < 8, ∀ c < 2, ∀ q < 2, word st.data.dmem (R m r + BitVec.ofNat 64 (1056 + 256 * k' + offE e c q)) =
    sigW m r k' (offE e c q) ^^^ prodW m r k' e c q

/-- Past the last run. -/
structure EX (k : Nat) (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 71)
  fix : Fix m st
  frame : SameOutside m.dmem st.data.dmem (fun p => ((Pof m).toNat ≤ p.toNat ∧
    p.toNat < (Pof m).toNat + 3136 * nOf m) ∨ ((T m).toNat ≤ p.toNat ∧ p.toNat < (T m).toNat + 608))
  done : ∀ r' < nOf m, RunDone m st.data.dmem r'

end

/-- RSP aligned down to 32 bytes: `AND` with `-32`. -/
theorem and_m32 (x : BitVec 64) : (x &&& BitVec.ofNat 64 18446744073709551584).toNat = 32 * (x.toNat / 32) := by
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide)]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [show (18446744073709551584 : Nat) = (2 ^ 64 - 1) ^^^ (2 ^ 5 - 1) by decide, Nat.testBit_and, Nat.testBit_xor,
    Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow_sub_one,
    show 32 * (x.toNat / 32) = (x.toNat >>> 5) <<< 5 by rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]; omega,
    Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
  by_cases h5 : i < 5
  · simp [h5, show i < 64 by omega, show ¬(5 ≤ i) by omega]
  · by_cases h64 : i < 64
    · simp only [h5, h64, decide_true, decide_false, Bool.xor_false, Bool.and_true, ge_iff_le,
        show 5 ≤ i by omega, Bool.true_and]
      congr 1; omega
    · simp only [h5, h64, decide_false, Bool.xor_false, Bool.and_false, ge_iff_le, show 5 ≤ i by omega,
        decide_true, Bool.true_and]
      rw [show 5 + (i - 5) = i by omega, Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le x.isLt
        (Nat.pow_le_pow_right (by decide) (by omega)))]

/-- The frame's and the stack's places. -/
theorem geo {m : MachineData} (hpre : Pre m) :
    (SA m).toNat = (rspOf m).toNat - 48 ∧ (G m).toNat = 32 * (((rspOf m).toNat - 48) / 32) - 512 ∧
      (T m).toNat = (rspOf m).toNat - 608 := by
  have h := hpre.kLo
  have hsa : (SA m).toNat = (rspOf m).toNat - 48 := by
    unfold SA; rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  refine ⟨hsa, ?_, by unfold T; rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega⟩
  unfold G
  have ha := and_m32 (SA m)
  rw [hsa] at ha
  rw [BitVec.toNat_sub, ha, BitVec.toNat_ofNat]
  omega

theorem r_nat {m : MachineData} (hpre : Pre m) {r : Nat} (hr : r < nOf m) : (R m r).toNat = (Pof m).toNat + 3136 * r := by
  have h := hpre.pNw
  unfold NoWrap at h
  unfold R
  rw [toNat_add_ofNat _ _ (by omega)]

/-- A part of a mapped range is mapped. -/
theorem mapped_sub {d : DataMem} {a b : BitVec 64} {n n' : Nat} (h : Mapped d a n) (ha : NoWrap a n)
    (h1 : a.toNat ≤ b.toNat) (h2 : b.toNat + n' ≤ a.toNat + n) : Mapped d b n' := by
  unfold NoWrap at ha
  have e : b = a + BitVec.ofNat 64 (b.toNat - a.toNat) := by
    apply BitVec.eq_of_toNat_eq
    rw [toNat_add_ofNat _ _ (by have := b.isLt; omega)]
    omega
  rw [e]
  exact h.shift (by omega)

/-- A run's and the frame's environment. -/
abbrev EO (m d : MachineData) (r : Nat) (ret : BitVec 64) : Env :=
  Env.ofMachine d [(G m, 512), (R m r, 3136)] (fun _ => 0) ret

theorem wf_EO {m : MachineData} (hpre : Pre m) {r : Nat} (hr : r < nOf m) {d : MachineData}
    (hk : Kept m.dmem d.dmem) (ret : BitVec 64) : (EO m d r ret).WF := by
  obtain ⟨hsa, hg, ht⟩ := geo hpre
  have hR := r_nat hpre hr
  have k0 := hpre.kNw
  have p0 := hpre.pNw
  have pK := hpre.pK
  unfold NoWrap at k0 p0
  unfold Apart at pK
  have hap : Apart (G m) 512 (R m r) 3136 := by unfold Apart; omega
  have hm0 : Mapped d.dmem (G m) 512 := (mapped_sub hpre.kMap hpre.kNw (by omega) (by omega)).of_kept hk
  have hn0 : NoWrap (G m) 512 := by unfold NoWrap; omega
  have hm1 : Mapped d.dmem (R m r) 3136 := (mapped_sub hpre.pMap hpre.pNw (by omega) (by omega)).of_kept hk
  have hn1 : NoWrap (R m r) 3136 := by unfold NoWrap; omega
  exact Env.wf_of ⟨⟨hm0, hn0⟩, ⟨hm1, hn1⟩, trivial⟩ (by simp [hap])

section
variable [Host]

theorem match_EO {m : MachineData} (hpre : Pre m) {r : Nat} (hr : r < nOf m) {d : MachineData} (ret : BitVec 64)
    (hsp : rspOf d = G m + BitVec.ofNat 64 32) (hbx : d.regs.get64 .rbx = R m r)
    (h13 : d.regs.get64 .r13 = R m r + BitVec.ofNat 64 32) (h14 : d.regs.get64 .r14 = G m + BitVec.ofNat 64 224)
    (h15 : d.regs.get64 .r15 = G m + BitVec.ofNat 64 96) : Match (EO m d r ret) SO d := by
  obtain ⟨hsa, hg, ht⟩ := geo hpre
  have hR := r_nat hpre hr
  have pa := hpre.pAl
  have h0 : Match (EO m d r ret) (init [512, 3136] [(.rsp, .ptr 0 32), (.rbx, .ptr 1 0), (.r13, .ptr 1 32),
      (.r14, .ptr 0 224), (.r15, .ptr 0 96)]) d :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hsp.trans (eval_ptr rfl 32).symm,
      hbx.trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm, h13.trans (eval_ptr rfl 32).symm,
      h14.trans (eval_ptr rfl 224).symm, h15.trans (eval_ptr rfl 96).symm, trivial⟩ trivial trivial trivial
  refine (h0.withAlign (r := 0) (k := 5) ?_).withAlign (r := 1) (k := 5) ?_
  · rw [Env.base_eq (b := G m) (n := 512) rfl, hg]; omega
  · rw [Env.base_eq (b := R m r) (n := 3136) rfl, hR]; omega

theorem match_EI {m : MachineData} (hpre : Pre m) {r k : Nat} (hr : r < nOf m) {d : MachineData} (ret : BitVec 64)
    (hsp : rspOf d = G m + BitVec.ofNat 64 32) (hbx : d.regs.get64 .rbx = R m r)
    (h13 : d.regs.get64 .r13 = R m r + BitVec.ofNat 64 32) (h14 : d.regs.get64 .r14 = G m + BitVec.ofNat 64 224)
    (h15 : d.regs.get64 .r15 = G m + BitVec.ofNat 64 96) (h12 : d.regs.get64 .r12 = BitVec.ofNat 64 (128 * k)) :
    Match (EO m d r ret) (SI k) d := by
  obtain ⟨hsa, hg, ht⟩ := geo hpre
  have hR := r_nat hpre hr
  have pa := hpre.pAl
  have h0 : Match (EO m d r ret) (init [512, 3136] [(.rsp, .ptr 0 32), (.rbx, .ptr 1 0), (.r13, .ptr 1 32),
      (.r14, .ptr 0 224), (.r15, .ptr 0 96), (.r12, .lit (128 * k))]) d :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hsp.trans (eval_ptr rfl 32).symm,
      hbx.trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm, h13.trans (eval_ptr rfl 32).symm,
      h14.trans (eval_ptr rfl 224).symm, h15.trans (eval_ptr rfl 96).symm, h12.trans rfl, trivial⟩ trivial trivial
      trivial
  refine (h0.withAlign (r := 0) (k := 5) ?_).withAlign (r := 1) (k := 5) ?_
  · rw [Env.base_eq (b := G m) (n := 512) rfl, hg]; omega
  · rw [Env.base_eq (b := R m r) (n := 3136) rfl, hR]; omega

/-- A walk's writes, as intervals of the frame (region 0) or the run (region 1). -/
theorem frO {m d : MachineData} {r : Nat} {ret : BitVec 64} {S : SState} {st' : MachineState}
    (hm : Match (EO m d r ret) S st'.data) (hwf : (EO m d r ret).WF) {lim : List (Nat × Nat × Nat)}
    (hw : writesWithin S lim = true) :
    SameOutside d.dmem st'.data.dmem (fun q => ∃ p ∈ lim,
      (p.1 = 0 ∧ (G m).toNat + p.2.1 ≤ q.toNat ∧ q.toNat < (G m).toNat + p.2.2) ∨
      (p.1 = 1 ∧ (R m r).toNat + p.2.1 ≤ q.toNat ∧ q.toNat < (R m r).toNat + p.2.2)) :=
  (hm.sameOutside_within hwf hw).mono fun q ⟨⟨i, lo, hi⟩, hp, b, sz, hbq, h1, h2⟩ => ⟨⟨i, lo, hi⟩, hp, by
    simp only [EO, Env.ofMachine_regions] at hbq
    match i, hbq with
    | 0, hbq =>
      simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hbq
      obtain ⟨rfl, rfl⟩ := hbq
      exact .inl ⟨rfl, h1, h2⟩
    | 1, hbq =>
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hbq
      obtain ⟨rfl, rfl⟩ := hbq
      exact .inr ⟨rfl, h1, h2⟩
    | i + 2, hbq => simp at hbq⟩

/-- What the saves and the runs' end avoid: writes in the frame past its first 64 bytes, its call slot, or the runs. -/
def Avoid (m : MachineData) (p : BitVec 64) : Prop :=
  ((G m).toNat + 64 ≤ p.toNat ∧ p.toNat < (G m).toNat + 512) ∨
    ((G m).toNat + 24 ≤ p.toNat ∧ p.toNat < (G m).toNat + 32) ∨
    ((Pof m).toNat ≤ p.toNat ∧ p.toNat < (Pof m).toNat + 3136 * nOf m)

omit [Host] in
theorem fix_keep {m : MachineData} (hpre : Pre m) {st st' : MachineState} (hF : Fix m st) {X : BitVec 64 → Prop}
    (hf : SameOutside st.data.dmem st'.data.dmem X) (hX : ∀ p, X p → Avoid m p)
    (hrbp : st'.data.regs.get64 .rbp = st.data.regs.get64 .rbp) (hdf : st'.data.df = st.data.df)
    (hk : Kept st.data.dmem st'.data.dmem) : Fix m st' := by
  obtain ⟨hsa, hg, ht⟩ := geo hpre
  have k0 := hpre.kNw
  have pK := hpre.pK
  have hl := hpre.kLo
  unfold NoWrap at k0
  unfold Apart at pK
  have hw : ∀ o, o + 8 ≤ 56 → word st'.data.dmem (SA m + BitVec.ofNat 64 o) = word st.data.dmem (SA m + BitVec.ofNat 64 o) :=
    fun o ho => hf.word fun i hi h => by
      have := hX _ h
      unfold Avoid at this
      rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at this
      omega
  refine ⟨hrbp.trans hF.rbp, fun i hi => (hw _ (by omega)).trans (hF.sv i hi), (hw 48 (by decide)).trans hF.ret,
    ?_, hdf.trans hF.df, hF.kept.trans hk⟩
  rw [hf.word fun i hi h => by
    have := hX _ h
    unfold Avoid at this
    rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at this
    omega]
  exact hF.endW

omit [Host] in
theorem done_keep {m : MachineData} (hpre : Pre m) {r : Nat} (hr : r ≤ nOf m) {d d' : DataMem}
    (hD : ∀ r' < r, RunDone m d r') {X : BitVec 64 → Prop} (hf : SameOutside d d' X)
    (hX : ∀ p, X p → (Pof m).toNat + 3136 * r ≤ p.toNat ∨ ((T m).toNat ≤ p.toNat ∧ p.toNat < (T m).toNat + 616)) :
    ∀ r' < r, RunDone m d' r' := by
  intro r' hr'
  obtain ⟨hs, ht0, hm0, hm1⟩ := hD r' hr'
  have hR := r_nat hpre (show r' < nOf m by omega)
  have p0 := hpre.pNw
  have pK := hpre.pK
  unfold NoWrap at p0
  unfold Apart at pK
  have hw : ∀ o, o + 8 ≤ 3136 → word d' (R m r' + BitVec.ofNat 64 o) = word d (R m r' + BitVec.ofNat 64 o) :=
    fun o ho => hf.word fun i hi h => by
      have := hX _ h
      rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at this
      omega
  refine ⟨fun k hk e he c hc q hq => ?_, ?_, (hw 3104 (by decide)).trans hm0, (hw 3112 (by decide)).trans hm1⟩
  · rw [hw _ (by unfold offE; omega)]
    exact hs k hk e he c hc q hq
  · rw [hf _ fun h => by have := hX _ h; omega]
    exact ht0

omit [Host] in
theorem tag_cmp : ∀ x < 256, CmpOp.apply .eq .W8 (BitVec.ofNat 64 x) (BitVec.ofNat 64 0) = decide (x = 0) := by
  decide +kernel

omit [Host] in
theorem end_eq {m : MachineData} (hpre : Pre m) {r : Nat} (hr : r < nOf m) :
    (R m r + BitVec.ofNat 64 3136 = Pof m + BitVec.ofNat 64 (3136 * nOf m)) ↔ r + 1 = nOf m := by
  have p0 := hpre.pNw
  unfold NoWrap at p0
  unfold R
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  constructor
  · intro h
    have hY : 3136 * nOf m < 2 ^ 64 := by omega
    have e1 : 3136 * r + 3136 < 2 ^ 64 := by omega
    rw [BitVec.add_comm (Pof m), BitVec.add_comm (Pof m)] at h
    have h1 := congrArg (· - Pof m) h
    simp only [BitVec.add_sub_cancel] at h1
    have h2 := congrArg BitVec.toNat h1
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt e1, Nat.mod_eq_of_lt hY] at h2
    omega
  · intro h
    exact congrArg (Pof m + ·) (congrArg (BitVec.ofNat 64) (by omega : 3136 * r + 3136 = 3136 * nOf m))

omit [Host] in
theorem r_succ (m : MachineData) (r : Nat) : R m r + BitVec.ofNat 64 3136 = R m (r + 1) := by
  unfold R
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 3136 * r + 3136 = 3136 * (r + 1) by omega]

omit [Host] in
theorem r_succ32 (m : MachineData) (r : Nat) :
    R m r + BitVec.ofNat 64 3168 = R m (r + 1) + BitVec.ofNat 64 32 := by
  unfold R
  rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add,
    show 3136 * r + 3168 = 3136 * (r + 1) + 32 by omega]

/-- The facts a run's walks share: its loads, its tag. -/
structure RunEnv (m : MachineData) (st : MachineState) (r : Nat) (ret : BitVec 64) : Prop where
  wf : (EO m st.data r ret).WF
  ld0 : ∀ o, o + 8 ≤ 512 → (Sym.load 0 o 8).eval (EO m st.data r ret) = word st.data.dmem (G m + BitVec.ofNat 64 o)
  ld1 : ∀ o, o + 8 ≤ 3136 → (Sym.load 1 o 8).eval (EO m st.data r ret) = word st.data.dmem (R m r + BitVec.ofNat 64 o)

theorem runEnv {m : MachineData} (hpre : Pre m) {r : Nat} (hr : r < nOf m) {st : MachineState}
    (hk : Kept m.dmem st.data.dmem) (ret : BitVec 64) : RunEnv m st r ret := by
  obtain ⟨hsa, hg, ht⟩ := geo hpre
  have hR := r_nat hpre hr
  have k0 := hpre.kNw
  have p0 := hpre.pNw
  unfold NoWrap at k0 p0
  have hm0 : Mapped st.data.dmem (G m) 512 := (mapped_sub hpre.kMap hpre.kNw (by omega) (by omega)).of_kept hk
  have hm1 : Mapped st.data.dmem (R m r) 3136 := (mapped_sub hpre.pMap hpre.pNw (by omega) (by omega)).of_kept hk
  exact ⟨wf_EO hpre hr hk ret, fun o ho => load_eq (r := 0) rfl hm0 ho, fun o ho => load_eq (r := 1) rfl hm1 ho⟩

/-- A run's end: from the walk's facts, the run done and the next head or the exit. -/
theorem run_end {k : Nat} {m : MachineData} (hpre : Pre m) {r : Nat} (hr : r < nOf m) {st st' : MachineState}
    {S : SState} {ret : BitVec 64} (hE : RunEnv m st r ret) (hm' : Match (EO m st.data r ret) S st'.data)
    (hF : Fix m st) (hok : endOk S = true) {lim : List (Nat × Nat × Nat)} (hw : writesWithin S lim = true)
    (hlim : ∀ p ∈ lim, p.1 = 1 ∧ (p.2.2 ≤ 3136))
    (hfr : SameOutside m.dmem st.data.dmem (fun p => ((Pof m).toNat ≤ p.toNat ∧ p.toNat < (Pof m).toNat + 3136 * r) ∨
      ((R m r).toNat + 1056 ≤ p.toNat ∧ p.toNat < (R m r).toNat + 3104) ∨
      ((T m).toNat ≤ p.toNat ∧ p.toNat < (T m).toNat + 608)))
    (hD : ∀ r' < r, RunDone m st.data.dmem r')
    (hsig : ∀ k < 8, ∀ e < 8, ∀ c < 2, ∀ q < 2, word st'.data.dmem (R m r + BitVec.ofNat 64 (1056 + 256 * k + offE e c q)) =
      sigW m r k (offE e c q) ^^^ (if byteAt m.dmem (R m r) = 0 then 0 else prodW m r k e c q))
    {b : Bool} (hb : (SBool.not (SBool.cmp .eq .W64 (.ptr 1 3136) (.load 0 56 8))).eval (EO m st.data r ret) = b)
    (hpc : st'.pc = Host.addrOf (k + (if b then 19 else 71))) :
    (if b then OH k m (r + 1) st' else EX k m st') := by
  obtain ⟨hsa, hg, ht⟩ := geo hpre
  have hR := r_nat hpre hr
  have k0 := hpre.kNw
  have p0 := hpre.pNw
  have pK := hpre.pK
  have hl := hpre.kLo
  unfold NoWrap at k0 p0
  unfold Apart at pK
  simp only [endOk, keepO, Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨hbx, h13⟩, hfw⟩, hz0⟩, hz1⟩, ⟨⟨⟨⟨h14, h15⟩, hsp⟩, hbp⟩, hrg⟩⟩ := hok
  have hf := frO hm' hE.wf hw
  have hX : ∀ p : BitVec 64, (∃ q ∈ lim, (q.1 = 0 ∧ (G m).toNat + q.2.1 ≤ p.toNat ∧ p.toNat < (G m).toNat + q.2.2) ∨
      (q.1 = 1 ∧ (R m r).toNat + q.2.1 ≤ p.toNat ∧ p.toNat < (R m r).toNat + q.2.2)) →
      (R m r).toNat ≤ p.toNat ∧ p.toNat < (R m r).toNat + 3136 := by
    rintro p ⟨q, hq, h | h⟩
    · have := (hlim q hq).1; omega
    · have := (hlim q hq).2; omega
  have hk' : Kept st.data.dmem st'.data.dmem := hm'.kept hE.wf
  have hbt : st'.data.dmem.get? (R m r) = some 0 := by
    have h := hm'.mem 1 (R m r) 3136 rfl 0 (by decide)
    rw [BitVec.add_zero] at h
    rw [h]
    unfold memByte
    rw [hfw]
    simp [byteOf, Sym.eval]
  have hmass : ∀ h < 2, word st'.data.dmem (R m r + BitVec.ofNat 64 (3104 + 8 * h)) = 0 := by
    intro h hh
    rw [hm'.word hE.wf (r := 1) (o := 3104 + 8 * h) (sz := 3136) (by rw [hrg]; rfl) rfl (by omega)]
    obtain rfl | rfl : h = 0 ∨ h = 1 := by omega
    · exact isZ_eval _ hz0
    · exact isZ_eval _ hz1
  have hdone : ∀ r' < r + 1, RunDone m st'.data.dmem r' := by
    intro r' hr'
    rcases Nat.lt_or_ge r' r with h | h
    · exact done_keep hpre (by omega) hD hf (fun p hp => by have := hX p hp; omega) r' h
    · obtain rfl : r' = r := by omega
      exact ⟨hsig, hbt, hmass 0 (by decide), hmass 1 (by decide)⟩
  have hfix : Fix m st' := fix_keep hpre hF hf (fun p hp => by have := hX p hp; unfold Avoid; omega)
    ((hm'.regs .rbp _ hbp).trans rfl) hm'.df hk'
  have hfr' : SameOutside m.dmem st'.data.dmem (fun p => ((Pof m).toNat ≤ p.toNat ∧
      p.toNat < (Pof m).toNat + 3136 * (r + 1)) ∨ ((T m).toNat ≤ p.toNat ∧ p.toNat < (T m).toNat + 608)) :=
    (hfr.trans hf).mono fun p h => by
      rcases h with (h | h | h) | h
      · exact .inl ⟨h.1, by omega⟩
      · exact .inl ⟨by omega, by omega⟩
      · exact .inr h
      · have := hX p h; exact .inl ⟨by omega, by omega⟩
  have hb' : b = true ↔ r + 1 ≠ nOf m := by
    rw [← hb]
    simp only [SBool.eval, CmpOp.apply, low_W64, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq]
    rw [show (Sym.ptr 1 3136).eval (EO m st.data r ret) = R m r + BitVec.ofNat 64 3136 from eval_ptr rfl 3136,
      hE.ld0 56 (by decide), hF.endW, end_eq hpre hr]
  cases b with
  | true =>
    have hlt : r + 1 < nOf m := by have := hb'.mp rfl; omega
    simp only [↓reduceIte] at hpc ⊢
    exact ⟨hpc, hlt, (hm'.regs .rbx _ hbx).trans ((eval_ptr rfl 3136).trans (r_succ m r)),
      (hm'.regs .r13 _ h13).trans ((eval_ptr rfl 3168).trans (r_succ32 m r)),
      (hm'.regs .r14 _ h14).trans (eval_ptr rfl 224), (hm'.regs .r15 _ h15).trans (eval_ptr rfl 96),
      (hm'.regs .rsp _ hsp).trans (eval_ptr rfl 32), hfix, hfr', hdone⟩
  | false =>
    have heq : r + 1 = nOf m := Classical.byContradiction fun hne => absurd (hb'.mpr hne) (by decide)
    simp only [Bool.false_eq_true, ↓reduceIte] at hpc ⊢
    refine ⟨hpc, hfix, heq ▸ hfr', fun r' hr' => hdone r' (by omega)⟩

/-- Run `r`'s tag test over the machine at its head. -/
theorem tag_iff {m : MachineData} {r : Nat} {st : MachineState} {ret : BitVec 64}
    (hbyte : st.data.dmem.get? (R m r) = m.dmem.get? (R m r)) (b : Bool)
    (hb : (SBool.cmp .eq .W8 (.load 1 0 1) (.lit 0)).eval (EO m st.data r ret) = b) :
    b = true ↔ byteAt m.dmem (R m r) = 0 := by
  rw [← hb]
  show CmpOp.apply .eq .W8 ((Sym.load 1 0 1).eval (EO m st.data r ret)) (BitVec.ofNat 64 0) = true ↔ _
  rw [eval_load1 (r := 1) rfl 0, BitVec.add_zero, hbyte, tag_cmp _ (UInt8.toNat_lt _)]
  simp [byteAt]

/-- **A run's head**: its tag tested; a fold-less run done and the next head or the exit, or the first turn. -/
theorem oturn {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {r : Nat} (st : MachineState)
    (hH : OH k m r st) :
    Eventually (step1 Host.exe) (fun st' => EX k m st' ∨ OH k m (r + 1) st' ∨ IH k m r 0 st') st := by
  obtain ⟨hsa, hg, ht⟩ := geo hpre
  have hr := hH.lt
  have hR := r_nat hpre hr
  have k0 := hpre.kNw
  have p0 := hpre.pNw
  have pK := hpre.pK
  have hl := hpre.kLo
  unfold NoWrap at k0 p0
  unfold Apart at pK
  have hE := runEnv hpre hr hH.fix.kept 0
  have hm := match_EO hpre hr 0 hH.rsp hH.rbx hH.r13 hH.r14 hH.r15
  have hok := wO_ok
  simp only [Bool.and_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨hend0, hww0⟩, hbx1⟩, h131⟩, h121⟩, hspl1⟩, hww1⟩, hkeep1⟩ := hok
  have hbyte : st.data.dmem.get? (R m r) = m.dmem.get? (R m r) := hH.frame _ fun h => by omega
  have hwm : ∀ o, 1056 ≤ o → o + 8 ≤ 3136 → word st.data.dmem (R m r + BitVec.ofNat 64 o) =
      word m.dmem (R m r + BitVec.ofNat 64 o) := fun o h1 h2 => hH.frame.word fun i hi h => by
    rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at h
    omega
  have hfr : SameOutside m.dmem st.data.dmem (fun p => ((Pof m).toNat ≤ p.toNat ∧ p.toNat < (Pof m).toNat + 3136 * r) ∨
      ((R m r).toNat + 1056 ≤ p.toNat ∧ p.toNat < (R m r).toNat + 3104) ∨
      ((T m).toNat ≤ p.toNat ∧ p.toNat < (T m).toNat + 608)) :=
    hH.frame.mono fun p h => h.elim .inl fun h => .inr (.inr h)
  -- A fold-less run: its sums kept.
  have zero : ∀ (st' : MachineState), Match (EO m st.data r 0) wO.S0 st'.data →
      byteAt m.dmem (R m r) = 0 → ∀ k < 8, ∀ e < 8, ∀ c < 2, ∀ q < 2,
      word st'.data.dmem (R m r + BitVec.ofNat 64 (1056 + 256 * k + offE e c q)) =
        sigW m r k (offE e c q) ^^^ (if byteAt m.dmem (R m r) = 0 then 0 else prodW m r k e c q) := by
    intro st' hm' h0 k hk e he c hc q hq
    have hoff : offE e c q + 8 ≤ 256 := by unfold offE; omega
    have hf := frO hm' hE.wf hww0
    rw [hf.word fun i hi h => by
      rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      obtain ⟨p, hp, hq⟩ := h
      rcases hp with rfl | rfl <;> simp only at hq <;> omega,
      hwm _ (by omega) (by omega), h0]
    exact BitVec.xor_zero.symm
  refine walk_then hp wO hE.wf (by walk_ret) hH.pc hm ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ ?_,
    fun st' ⟨hm', hc, hpc'⟩ => .done _ ?_, fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr (.inr ?_)), trivial⟩
  · have h0 := (tag_iff hbyte _ hc.2.1).mp rfl
    have h := run_end (b := true) hpre hr hE hm' hH.fix hend0 hww0 (by simp) hfr hH.done (zero st' hm' h0) hc.1 hpc'
    simp only [↓reduceIte] at h
    exact .inr (.inl h)
  · have h0 := (tag_iff hbyte _ hc.2.1).mp rfl
    have h := run_end (b := false) hpre hr hE hm' hH.fix hend0 hww0 (by simp) hfr hH.done (zero st' hm' h0) hc.1 hpc'
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    exact .inl h
  · have h0 : byteAt m.dmem (R m r) ≠ 0 := fun h => absurd ((tag_iff hbyte _ hc.1).mpr h) (by decide)
    simp only [keepO, Bool.and_eq_true, beq_iff_eq] at hkeep1 hbx1 h131 h121
    obtain ⟨⟨⟨⟨h14, h15⟩, hsp⟩, hbp⟩, hrg⟩ := hkeep1
    have hf := frO hm' hE.wf hww1
    have hX : ∀ p : BitVec 64, (∃ q ∈ [(0, 64, 96)], (q.1 = 0 ∧ (G m).toNat + q.2.1 ≤ p.toNat ∧
        p.toNat < (G m).toNat + q.2.2) ∨ (q.1 = 1 ∧ (R m r).toNat + q.2.1 ≤ p.toNat ∧
        p.toNat < (R m r).toNat + q.2.2)) → (G m).toNat + 64 ≤ p.toNat ∧ p.toNat < (G m).toNat + 96 := by
      rintro p ⟨q, hq, h⟩
      simp only [List.mem_singleton] at hq
      subst hq
      simp only at h
      omega
    refine ⟨hpc', hr, by decide, h0, (hm'.regs .rbx _ hbx1).trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)),
      (hm'.regs .r13 _ h131).trans (eval_ptr rfl 32), (hm'.regs .r14 _ h14).trans (eval_ptr rfl 224),
      (hm'.regs .r15 _ h15).trans (eval_ptr rfl 96), (hm'.regs .r12 _ h121).trans rfl,
      (hm'.regs .rsp _ hsp).trans (eval_ptr rfl 32),
      fix_keep hpre hH.fix hf (fun p hp => by have := hX p hp; unfold Avoid; omega) ((hm'.regs .rbp _ hbp).trans rfl)
        hm'.df (hm'.kept hE.wf),
      (hH.frame.trans hf).mono fun p h => ?_,
      done_keep hpre (by omega) hH.done hf (fun p hp => by have := hX p hp; omega), fun j hj => ?_,
      fun k' hk' => absurd hk' (by omega)⟩
    · rcases h with h | h
      · exact h.elim .inl fun h => .inr (.inr h)
      · have := hX p h; exact .inr (.inr ⟨by omega, by omega⟩)
    · rw [hm'.word hE.wf (r := 0) (o := 64 + 8 * j) (sz := 512) (by rw [hrg]; rfl) rfl (by omega),
        beq_iff_eq.mp (List.all_eq_true.mp hspl1 j (List.mem_range.mpr hj)), splS_eval _ hj,
        hE.ld1 _ (by omega), hwm _ (by omega) (by omega)]
      rfl

/-- Back from accumulator `k`'s `mul_unreduced`: the product in the frame. -/
structure AtR (k0 : Nat) (m : MachineData) (r k : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k0 + 36)
  lt : r < nOf m
  k8 : k < 8
  tag : byteAt m.dmem (R m r) ≠ 0
  rbx : st.data.regs.get64 .rbx = R m r
  r13 : st.data.regs.get64 .r13 = R m r + BitVec.ofNat 64 32
  r14 : st.data.regs.get64 .r14 = G m + BitVec.ofNat 64 224
  r15 : st.data.regs.get64 .r15 = G m + BitVec.ofNat 64 96
  r12 : st.data.regs.get64 .r12 = BitVec.ofNat 64 (128 * k)
  rsp : rspOf st.data = G m + BitVec.ofNat 64 32
  fix : Fix m st
  frame : SameOutside m.dmem st.data.dmem (fun p => ((Pof m).toNat ≤ p.toNat ∧ p.toNat < (Pof m).toNat + 3136 * r) ∨
    ((R m r).toNat + 1056 ≤ p.toNat ∧ p.toNat < (R m r).toNat + 1056 + 256 * k) ∨
    ((T m).toNat ≤ p.toNat ∧ p.toNat < (T m).toNat + 608))
  done : ∀ r' < r, RunDone m st.data.dmem r'
  spl : ∀ j < 4, word st.data.dmem (G m + BitVec.ofNat 64 (64 + 8 * j)) = massW m r (j % 2)
  sig : ∀ k' < k, ∀ e < 8, ∀ c < 2, ∀ q < 2, word st.data.dmem (R m r + BitVec.ofNat 64 (1056 + 256 * k' + offE e c q)) =
    sigW m r k' (offE e c q) ^^^ prodW m r k' e c q
  out : ∀ e < 8, ∀ c < 2, ∀ q < 2, word st.data.dmem (G m + BitVec.ofNat 64 (224 + offE e c q)) = prodW m r k e c q

omit [Host] in
theorem g_add {m : MachineData} (hpre : Pre m) {o : Nat} (ho : o ≤ 512) : (G m + BitVec.ofNat 64 o).toNat = (G m).toNat + o := by
  obtain ⟨hsa, hg, ht⟩ := geo hpre
  have hl := hpre.kLo
  have := (rspOf m).isLt
  rw [toNat_add_ofNat _ _ (by omega)]

omit [Host] in
theorem r_add {m : MachineData} (hpre : Pre m) {r : Nat} (hr : r < nOf m) {o : Nat} (ho : o < 3136) :
    (R m r + BitVec.ofNat 64 o).toNat = (R m r).toNat + o := by
  have hR := r_nat hpre hr
  have p0 := hpre.pNw
  unfold NoWrap at p0
  rw [toNat_add_ofNat _ _ (by omega)]

/-- **A turn's call**: the splat copied, `mul_unreduced` of fold `k` and it. -/
theorem icall {k0 : Nat} (hp : Placed code k0) (hmul : Spec (Labels.label mulL) MulUnreduced.Pre MulUnreduced.Post)
    {m : MachineData} (hpre : Pre m) {r k : Nat} (st : MachineState) (hH : IH k0 m r k st) :
    Eventually (step1 Host.exe) (AtR k0 m r k) st := by
  obtain ⟨hsa, hg, ht⟩ := geo hpre
  have hr := hH.lt
  have hk := hH.k8
  have hR := r_nat hpre hr
  have k0' := hpre.kNw
  have p0 := hpre.pNw
  have pK := hpre.pK
  have hl := hpre.kLo
  have pa := hpre.pAl
  unfold NoWrap at k0' p0
  unfold Apart at pK
  have hE := runEnv hpre hr hH.fix.kept (Host.addrOf (k0 + 36)).toBitVec
  have hm := match_EI hpre hr (Host.addrOf (k0 + 36)).toBitVec hH.rsp hH.rbx hH.r13 hH.r14 hH.r15 hH.r12
  have hok := i_ok k hk
  unfold iOk at hok
  split at hok
  next lf hlf =>
    simp only [Bool.and_eq_true, beq_iff_eq] at hok
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hstop, hdi⟩, hsi⟩, hdx⟩, hsp⟩, hbx⟩, h13⟩, h14⟩, h15⟩, h12⟩, hbp⟩, hcp⟩, hww⟩, hrg⟩ := hok
    refine walk_then hp hlf hE.wf ⟨show Stop.RetOk _ k0 lf.stop by rw [hstop]; rfl, trivial⟩ hH.pc hm
      ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
    rw [hstop] at hpc1
    have hf1 := frO hm1 hE.wf hww
    have hX1 : ∀ p : BitVec 64, (∃ q ∈ [(0, 24, 32), (0, 96, 224)], (q.1 = 0 ∧ (G m).toNat + q.2.1 ≤ p.toNat ∧
        p.toNat < (G m).toNat + q.2.2) ∨ (q.1 = 1 ∧ (R m r).toNat + q.2.1 ≤ p.toNat ∧
        p.toNat < (R m r).toNat + q.2.2)) →
        ((G m).toNat + 24 ≤ p.toNat ∧ p.toNat < (G m).toNat + 32) ∨
        ((G m).toNat + 96 ≤ p.toNat ∧ p.toNat < (G m).toNat + 224) := by
      rintro p ⟨q, hq, h⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl <;> simp only at h <;> omega
    have hk1 : Kept m.dmem st1.data.dmem := hH.fix.kept.trans (hm1.kept hE.wf)
    have hs1 : MulUnreduced.selfOf st1.data = R m r + BitVec.ofNat 64 (32 + 128 * k) := (hm1.regs .rsi _ hsi).trans
      (eval_ptr rfl _)
    have hr1 : MulUnreduced.rhsOf st1.data = G m + BitVec.ofNat 64 96 := (hm1.regs .rdx _ hdx).trans (eval_ptr rfl 96)
    have ho1 : MulUnreduced.outOf st1.data = G m + BitVec.ofNat 64 224 := (hm1.regs .rdi _ hdi).trans (eval_ptr rfl 224)
    have hk1' : rspOf st1.data = G m + BitVec.ofNat 64 24 := (hm1.regs .rsp _ hsp).trans (eval_ptr rfl 24)
    have gs := g_add hpre (o := 96) (by decide)
    have go := g_add hpre (o := 224) (by decide)
    have gk := g_add hpre (o := 24) (by decide)
    have rs := r_add hpre hr (o := 32 + 128 * k) (by omega)
    have hmT : ∀ o n', o + n' ≤ 512 → Mapped st1.data.dmem (G m + BitVec.ofNat 64 o) n' := fun o n' h =>
      (mapped_sub hpre.kMap hpre.kNw (by rw [g_add hpre (by omega)]; omega)
        (by rw [g_add hpre (by omega)]; omega)).of_kept hk1
    have hpreM : MulUnreduced.Pre st1.data := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hs1]; exact (mapped_sub hpre.pMap hpre.pNw (by omega) (by omega)).of_kept hk1
      · rw [hs1]; unfold NoWrap; omega
      · rw [hr1]; exact hmT 96 128 (by decide)
      · rw [hr1]; unfold NoWrap; omega
      · rw [ho1]; exact hmT 224 256 (by decide)
      · rw [ho1]; unfold NoWrap; omega
      · rw [hk1']; exact hmT 24 8 (by decide)
      · rw [hk1']; unfold NoWrap; omega
      · rw [hs1, rs, hR]; omega
      · rw [hr1, gs, hg]; omega
      · rw [ho1, go, hg]; omega
      · rw [hs1, hr1]; unfold Apart; omega
      · rw [hs1, ho1]; unfold Apart; omega
      · rw [hs1, hk1']; unfold Apart; omega
      · rw [hr1, ho1]; unfold Apart; omega
      · rw [hr1, hk1']; unfold Apart; omega
      · rw [ho1, hk1']; unfold Apart; omega
    refine call_leaf hpc1 hmul hpreM fun st2 hpc2 hsp2 hQ => .done _ ?_
    obtain ⟨hout, hfQ, hsvQ⟩ := hQ
    rw [ho1] at hfQ
    have hfQ' : SameOutside st1.data.dmem st2.data.dmem (fun p => (G m).toNat + 224 ≤ p.toNat ∧
        p.toNat < (G m).toNat + 480) :=
      hfQ.mono fun p h => by
        rw [inRange_iff (show NoWrap (G m + BitVec.ofNat 64 224) 256 by unfold NoWrap; omega), go] at h
        exact ⟨h.1, by omega⟩
    have hf12 := hf1.trans hfQ'
    have hX : ∀ p : BitVec 64, (∃ q ∈ [(0, 24, 32), (0, 96, 224)], (q.1 = 0 ∧ (G m).toNat + q.2.1 ≤ p.toNat ∧
        p.toNat < (G m).toNat + q.2.2) ∨ (q.1 = 1 ∧ (R m r).toNat + q.2.1 ≤ p.toNat ∧
        p.toNat < (R m r).toNat + q.2.2)) ∨ ((G m).toNat + 224 ≤ p.toNat ∧ p.toNat < (G m).toNat + 480) →
        ((G m).toNat + 24 ≤ p.toNat ∧ p.toNat < (G m).toNat + 32) ∨
        ((G m).toNat + 96 ≤ p.toNat ∧ p.toNat < (G m).toNat + 480) := by
      rintro p (h | h)
      · have := hX1 p h; omega
      · exact .inr ⟨by omega, h.2⟩
    have hwr : ∀ o, o + 8 ≤ 3136 → word st2.data.dmem (R m r + BitVec.ofNat 64 o) =
        word st.data.dmem (R m r + BitVec.ofNat 64 o) := fun o ho => hf12.word fun i hi h => by
      have := hX _ h
      clear h
      rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at this
      omega
    have hwm : ∀ o, o + 8 ≤ 3136 → (o + 8 ≤ 1056 ∨ 1056 + 256 * k ≤ o) →
        word st.data.dmem (R m r + BitVec.ofNat 64 o) = word m.dmem (R m r + BitVec.ofNat 64 o) :=
      fun o ho h2 => hH.frame.word fun i hi h => by
        rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at h
        omega
    have hcs : ∀ q, calleeSaved q = true → st2.data.regs.get64 q = st1.data.regs.get64 q := hsvQ.1
    refine ⟨hpc2, hr, hk, hH.tag, (hcs .rbx rfl).trans ((hm1.regs .rbx _ hbx).trans
        ((eval_ptr rfl 0).trans (BitVec.add_zero _))), (hcs .r13 rfl).trans ((hm1.regs .r13 _ h13).trans (eval_ptr rfl 32)),
      (hcs .r14 rfl).trans ((hm1.regs .r14 _ h14).trans (eval_ptr rfl 224)),
      (hcs .r15 rfl).trans ((hm1.regs .r15 _ h15).trans (eval_ptr rfl 96)),
      (hcs .r12 rfl).trans ((hm1.regs .r12 _ h12).trans rfl),
      hsp2.trans (by rw [hk1', BitVec.add_assoc]; rfl),
      fix_keep hpre hH.fix hf12 (fun p hp => by have := hX p hp; clear hp; unfold Avoid; omega)
        ((hcs .rbp rfl).trans ((hm1.regs .rbp _ hbp).trans rfl)) (hsvQ.2.2.trans hm1.df) ((hm1.kept hE.wf).trans hsvQ.2.1),
      (hH.frame.trans hf12).mono fun p h => ?_,
      done_keep hpre (by omega) hH.done hf12 (fun p hp => by have := hX p hp; clear hp; omega), fun j hj => ?_,
      fun k' hk' e he c hc q hq => ?_, fun e he c hc q hq => ?_⟩
    · rcases h with h | h
      · exact h
      · have := hX p h; clear h; exact .inr (.inr ⟨by omega, by omega⟩)
    · rw [hf12.word fun i hi h => by
        have := hX _ h
        clear h
        rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at this
        omega]
      exact hH.spl j hj
    · rw [hwr _ (by unfold offE; omega)]
      exact hH.sig k' hk' e he c hc q hq
    · have h0 := hout e he c hc q hq
      rw [ho1, BitVec.add_assoc, ← BitVec.ofNat_add] at h0
      rw [show 224 + offE e c q = 224 + (64 * (e / 2) + 32 * c + 16 * (e % 2) + 8 * q) from rfl, h0]
      have hA : ∀ h < 2, MulUnreduced.aW st1.data e h = foldW m r k e h := fun h hh => by
        unfold MulUnreduced.aW foldW
        rw [hs1, BitVec.add_assoc, ← BitVec.ofNat_add,
          show 32 + 128 * k + (16 * e + 8 * h) = 32 + 128 * k + 16 * e + 8 * h by omega]
        rw [hf1.word fun i hi h' => by
          have := hX1 _ h'
          rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at this
          omega, hwm _ (by omega) (.inl (by omega))]
      have hB : ∀ h < 2, MulUnreduced.bW st1.data e h = massW m r h := fun h hh => by
        unfold MulUnreduced.bW
        rw [hr1, BitVec.add_assoc, ← BitVec.ofNat_add,
          show 96 + (16 * e + 8 * h) = 96 + 8 * (2 * e + h) by omega,
          hm1.word hE.wf (r := 0) (o := 96 + 8 * (2 * e + h)) (sz := 512) (by rw [hrg]; rfl) rfl (by omega),
          beq_iff_eq.mp (List.all_eq_true.mp hcp (2 * e + h) (List.mem_range.mpr (by omega))),
          hE.ld0 _ (by omega), hH.spl _ (by omega), show (2 * e + h) % 4 % 2 = h by omega]
      unfold prodW
      rw [hA 0 (by decide), hA 1 (by decide), hB 0 (by decide), hB 1 (by decide)]
  next => exact absurd hok Bool.false_ne_true

/-- **A turn's end**: the product XORed into accumulator `k`; the next turn, or the run's end. -/
theorem iback {k0 : Nat} (hp : Placed code k0) {m : MachineData} (hpre : Pre m) {r k : Nat} (st : MachineState)
    (hA : AtR k0 m r k st) :
    Eventually (step1 Host.exe) (fun st' => IH k0 m r (k + 1) st' ∨ OH k0 m (r + 1) st' ∨ EX k0 m st') st := by
  obtain ⟨hsa, hg, ht⟩ := geo hpre
  have hr := hA.lt
  have hk := hA.k8
  have hR := r_nat hpre hr
  have k0' := hpre.kNw
  have p0 := hpre.pNw
  have pK := hpre.pK
  have hl := hpre.kLo
  unfold NoWrap at k0' p0
  unfold Apart at pK
  have hE := runEnv hpre hr hA.fix.kept 0
  have hm := match_EI hpre hr 0 hA.rsp hA.rbx hA.r13 hA.r14 hA.r15 hA.r12
  have hsm : ∀ o, o + 8 ≤ 256 → word st.data.dmem (R m r + BitVec.ofNat 64 (1056 + 256 * k + o)) =
      word m.dmem (R m r + BitVec.ofNat 64 (1056 + 256 * k + o)) := fun o ho => hA.frame.word fun i hi h => by
    rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at h
    omega
  -- Accumulator `k`'s new words.
  have hnew : ∀ (S : SState) (st' : MachineState), Match (EO m st.data r 0) S st'.data → sigOk k S = true →
      S.regions = [512, 3136] → ∀ e < 8, ∀ c < 2, ∀ q < 2,
      word st'.data.dmem (R m r + BitVec.ofNat 64 (1056 + 256 * k + offE e c q)) =
        sigW m r k (offE e c q) ^^^ prodW m r k e c q := by
    intro S st' hm' hs hrg e he c hc q hq
    have h8 : offE e c q = 8 * (offE e c q / 8) := by unfold offE; omega
    have hj : offE e c q / 8 < 32 := by unfold offE; omega
    rw [hm'.word hE.wf (r := 1) (o := 1056 + 256 * k + offE e c q) (sz := 3136) (by rw [hrg]; rfl) rfl
      (by unfold offE; omega), h8,
      beq_iff_eq.mp (List.all_eq_true.mp hs _ (List.mem_range.mpr hj))]
    show BinOp.apply .xor .W64 ((Sym.load 0 (224 + 8 * (offE e c q / 8)) 8).eval (EO m st.data r 0))
      ((Sym.load 1 (1056 + 256 * k + 8 * (offE e c q / 8)) 8).eval (EO m st.data r 0)) = _
    rw [hE.ld0 _ (by omega), hE.ld1 _ (by omega), ← h8, hA.out e he c hc q hq, hsm _ (by unfold offE; omega)]
    simp only [BinOp.apply, low_W64, ext_W64]
    exact BitVec.xor_comm _ _
  have hfr : SameOutside m.dmem st.data.dmem (fun p => ((Pof m).toNat ≤ p.toNat ∧ p.toNat < (Pof m).toNat + 3136 * r) ∨
      ((R m r).toNat + 1056 ≤ p.toNat ∧ p.toNat < (R m r).toNat + 3104) ∨
      ((T m).toNat ≤ p.toNat ∧ p.toNat < (T m).toNat + 608)) :=
    hA.frame.mono fun p h => by
      rcases h with h | h | h
      · exact .inl h
      · exact .inr (.inl ⟨h.1, by omega⟩)
      · exact .inr (.inr h)
  have hok := r_ok k hk
  unfold rOk at hok
  split at hok
  next lf hlf =>
    simp only [keepO, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hok
    obtain ⟨⟨⟨⟨⟨⟨⟨hk7, hstop⟩, h12⟩, hbx⟩, h13⟩, hsg⟩, hww⟩, ⟨⟨⟨⟨h14, h15⟩, hsp⟩, hbp⟩, hrg⟩⟩ := hok
    refine walk_then hp hlf hE.wf ⟨show Stop.RetOk _ k0 lf.stop by rw [hstop]; trivial, trivial⟩ hA.pc hm
      ⟨fun st' ⟨hm', _, hpc'⟩ => .done _ (.inl ?_), trivial⟩
    rw [hstop] at hpc'
    have hf := frO hm' hE.wf hww
    have hX : ∀ p : BitVec 64, (∃ q ∈ [(1, 1056 + 256 * k, 1312 + 256 * k)], (q.1 = 0 ∧ (G m).toNat + q.2.1 ≤ p.toNat ∧
        p.toNat < (G m).toNat + q.2.2) ∨ (q.1 = 1 ∧ (R m r).toNat + q.2.1 ≤ p.toNat ∧
        p.toNat < (R m r).toNat + q.2.2)) →
        (R m r).toNat + 1056 + 256 * k ≤ p.toNat ∧ p.toNat < (R m r).toNat + 1312 + 256 * k := by
      rintro p ⟨q, hq, h⟩
      simp only [List.mem_singleton] at hq
      subst hq
      simp only at h
      omega
    refine ⟨hpc', hr, by omega, hA.tag, (hm'.regs .rbx _ hbx).trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)),
      (hm'.regs .r13 _ h13).trans (eval_ptr rfl 32), (hm'.regs .r14 _ h14).trans (eval_ptr rfl 224),
      (hm'.regs .r15 _ h15).trans (eval_ptr rfl 96), (hm'.regs .r12 _ h12).trans rfl,
      (hm'.regs .rsp _ hsp).trans (eval_ptr rfl 32),
      fix_keep hpre hA.fix hf (fun p hp => by have := hX p hp; clear hp; unfold Avoid; omega)
        ((hm'.regs .rbp _ hbp).trans rfl) hm'.df (hm'.kept hE.wf),
      (hA.frame.trans hf).mono fun p h => ?_,
      done_keep hpre (by omega) hA.done hf (fun p hp => by have := hX p hp; clear hp; omega), fun j hj => ?_,
      fun k' hk' e he c hc q hq => ?_⟩
    · rcases h with (h | h | h) | h
      · exact .inl h
      · exact .inr (.inl ⟨h.1, by omega⟩)
      · exact .inr (.inr h)
      · have := hX p h; clear h; exact .inr (.inl ⟨by omega, by omega⟩)
    · rw [hf.word fun i hi h => by
        have := hX _ h
        clear h
        rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at this
        omega]
      exact hA.spl j hj
    · have hoff : offE e c q + 8 ≤ 256 := by unfold offE; omega
      rcases Nat.lt_or_ge k' k with h | h
      · rw [hf.word fun i hi h' => by
          have := hX _ h'
          clear h'
          rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)]
            at this
          omega]
        exact hA.sig k' h e he c hc q hq
      · obtain rfl : k' = k := by omega
        exact hnew _ st' hm' hsg hrg e he c hc q hq
  next l0 l1 hlf =>
    simp only [Bool.and_eq_true, beq_iff_eq] at hok
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hk7, hs0⟩, hs1⟩, hcd0⟩, hcd1⟩, he0⟩, he1⟩, hg0⟩, hg1⟩, hw0⟩, hw1⟩ := hok
    obtain rfl : k = 7 := hk7
    have hlim : ∀ p ∈ [(1, 0, 1), (1, 3104, 3120), (1, 2848, 3104)], p.1 = 1 ∧ p.2.2 ≤ 3136 := by decide
    -- The sums of a fold's run, after the last turn.
    have hsig : ∀ (S : SState) (st' : MachineState), Match (EO m st.data r 0) S st'.data → sigOk 7 S = true →
        writesWithin S [(1, 0, 1), (1, 3104, 3120), (1, 2848, 3104)] = true → S.regions = [512, 3136] →
        ∀ k < 8, ∀ e < 8, ∀ c < 2, ∀ q < 2, word st'.data.dmem (R m r + BitVec.ofNat 64 (1056 + 256 * k + offE e c q)) =
          sigW m r k (offE e c q) ^^^ (if byteAt m.dmem (R m r) = 0 then 0 else prodW m r k e c q) := by
      intro S st' hm' hs hw hrg k' hk' e he c hc q hq
      simp only [hA.tag, ↓reduceIte]
      rcases Nat.lt_or_ge k' 7 with h | h
      · have hf := frO hm' hE.wf hw
        rw [hf.word fun i hi h' => by
          rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by unfold offE; omega)]; unfold offE; omega),
            toNat_add_ofNat _ _ (by unfold offE; omega)] at h'
          simp only [List.mem_cons, List.not_mem_nil, or_false] at h'
          obtain ⟨p, hp, hq'⟩ := h'
          unfold offE at hq'
          rcases hp with rfl | rfl | rfl <;> simp only at hq' <;> omega]
        exact hA.sig k' h e he c hc q hq
      · obtain rfl : k' = 7 := by omega
        exact hnew S st' hm' hs hrg e he c hc q hq
    have hreg : ∀ S : SState, endOk S = true → S.regions = [512, 3136] := fun S h => by
      simp only [endOk, keepO, Bool.and_eq_true, beq_iff_eq] at h
      exact h.2.2
    refine walk_cases hp hlf hE.wf (fun lf hlf' => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf'
      rcases hlf' with rfl | rfl
      · rw [hs0]; trivial
      · rw [hs1]; trivial) hA.pc hm fun lf hlf' st' ⟨hm', hc, hpc'⟩ => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf'
    rcases hlf' with rfl | rfl
    · rw [hs0] at hpc'
      rw [hcd0] at hc
      have h := run_end (b := true) hpre hr hE hm' hA.fix he0 hw0 hlim hfr hA.done
        (hsig _ st' hm' hg0 hw0 (hreg _ he0)) hc.1 hpc'
      simp only [↓reduceIte] at h
      exact .done _ (.inr (.inl h))
    · rw [hs1] at hpc'
      rw [hcd1] at hc
      have h := run_end (b := false) hpre hr hE hm' hA.fix he1 hw1 hlim hfr hA.done
        (hsig _ st' hm' hg1 hw1 (hreg _ he1)) hc.1 hpc'
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      exact .done _ (.inr (.inr h))
  next => exact absurd hok Bool.false_ne_true

omit [Host] in
theorem sa48 (m : MachineData) : SA m + BitVec.ofNat 64 48 = rspOf m := BitVec.sub_add_cancel _ _

/-- **The exit**: the saves popped, the return. -/
theorem exit {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) (st : MachineState) (hX : EX k m st) :
    Eventually (step1 Host.exe) (Ret m) st := by
  obtain ⟨hsa, hg, ht⟩ := geo hpre
  have k0 := hpre.kNw
  have p0 := hpre.pNw
  have hl := hpre.kLo
  unfold NoWrap at k0 p0
  have hmS : Mapped st.data.dmem (SA m) 56 :=
    (mapped_sub hpre.kMap hpre.kNw (by omega) (by omega)).of_kept hX.fix.kept
  let E := Env.ofMachine st.data [(SA m, 56)] (fun _ => 0) 0
  have hnS : NoWrap (SA m) 56 := by unfold NoWrap; omega
  have hwf : E.WF := Env.wf_of ⟨⟨hmS, hnS⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E SX st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hX.fix.rbp.trans (eval_ptr rfl 40).symm, trivial⟩ trivial trivial trivial
  have hok := wX_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨hsp, hsv⟩, hmem⟩ := hok
  have hld : ∀ o, o + 8 ≤ 56 → (Sym.load 0 o 8).eval E = word st.data.dmem (SA m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq (r := 0) rfl hmS ho
  refine walk_then hp wX hwf (by walk_ret) hX.pc hm ⟨fun st' ⟨hm', _, hpc'⟩ => .done _ ?_, trivial⟩
  have hd : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf hmem
  have hreg : ∀ i < 6, st'.data.regs.get64 ([Reg64.rbx, .r12, .r13, .r14, .r15, .rbp].getD i .rax) =
      m.regs.get64 ([Reg64.rbx, .r12, .r13, .r14, .r15, .rbp].getD i .rax) := fun i hi =>
    (hm'.regs _ _ (beq_iff_eq.mp (List.all_eq_true.mp hsv i (by simp; omega)))).trans
      ((hld _ (by omega)).trans (hX.fix.sv i hi))
  refine ⟨?_, ?_, ⟨fun r hr => hd ▸ hX.done r hr, hd ▸ hX.frame.mono fun p h => ?_, fun q hq => ?_,
    hd ▸ hX.fix.kept, hm'.df.trans hX.fix.df⟩⟩
  · have hpc0 : st'.pc = Int64.ofBitVec ((Sym.load 0 48 8).eval E) := hpc'
    rw [hpc0, hld 48 (by decide), hX.fix.ret]
    rfl
  · rw [show rspOf st'.data = _ from hm'.regs .rsp _ hsp]
    refine (eval_ptr (env := E) (r := 0) (sz := 56) rfl 56).trans ?_
    rw [← sa48 m, BitVec.add_assoc]
    rfl
  · rcases h with h | h
    · exact .inl ((inRange_iff (show NoWrap (Pof m) (3136 * nOf m) by unfold NoWrap; omega)).mpr ⟨h.1, h.2⟩)
    · exact .inr ((inRange_iff (show NoWrap (T m) 608 by unfold NoWrap; omega)).mpr ⟨h.1, h.2⟩)
  · have hc : q = .rbx ∨ q = .r12 ∨ q = .r13 ∨ q = .r14 ∨ q = .r15 ∨ q = .rbp := by
      cases q <;> simp_all [calleeSaved]
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hreg 0 (by decide)
    · exact hreg 1 (by decide)
    · exact hreg 2 (by decide)
    · exact hreg 3 (by decide)
    · exact hreg 4 (by decide)
    · exact hreg 5 (by decide)

/-- **The entry**: no runs and the return, or the prologue and the first run's head. -/
theorem entry {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) :
    Eventually (step1 Host.exe) (fun st => Ret m st ∨ OH k m 0 st) ⟨m, Host.addrOf k⟩ := by
  obtain ⟨hsa, hg, ht⟩ := geo hpre
  have k0 := hpre.kNw
  have p0 := hpre.pNw
  have pK := hpre.pK
  have hl := hpre.kLo
  unfold NoWrap at k0 p0
  unfold Apart at pK
  have hmS : Mapped m.dmem (SA m) 56 := mapped_sub hpre.kMap hpre.kNw (by omega) (by omega)
  have hnS : NoWrap (SA m) 56 := by unfold NoWrap; omega
  let E := Env.ofMachine m [(SA m, 56)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨hmS, hnS⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E SE m :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨((eval_ptr rfl 48).trans (sa48 m)).symm, trivial⟩ trivial trivial trivial
  have hok := wE_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hsp0, hcs0⟩, hm0⟩, hsp1⟩, hbp1⟩, hdi1⟩, hsi1⟩, hsv1⟩, hww1⟩, hrg1⟩ := hok
  have hld : ∀ o, o + 8 ≤ 56 → (Sym.load 0 o 8).eval E = word m.dmem (SA m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq (r := 0) rfl hmS ho
  have hz : ∀ b : Bool, (SBool.cmp .eq .W64 (.bin .and .W64 (.reg .rsi) (.reg .rsi)) (.lit 0)).eval E = b →
      (b = true ↔ nOf m = 0) := by
    intro b hb
    simp only [SBool.eval, CmpOp.apply, low_W64, Sym.eval, BinOp.apply, ext_W64, BitVec.and_self] at hb
    rw [← hb, beq_iff_eq]
    unfold nOf
    constructor
    · intro h; rw [show E.regs .rsi = m.regs.get64 .rsi from rfl] at h; rw [h]; rfl
    · intro h; exact BitVec.eq_of_toNat_eq (by rw [show E.regs .rsi = m.regs.get64 .rsi from rfl, h]; rfl)
  refine walk_then hp wE hwf (by walk_ret) rfl hm ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl ?_),
    fun st1 ⟨hm1, hc, hpc1⟩ => ?_, trivial⟩
  · -- No runs.
    have h0 := (hz _ hc.1).mp rfl
    have hd : st'.data.dmem = m.dmem := Match.dmem_eq hm' hwf hm0
    have hpc0 : st'.pc = Int64.ofBitVec ((Sym.load 0 48 8).eval E) := hpc'
    refine ⟨by rw [hpc0, hld 48 (by decide), sa48]; rfl, ?_, fun r hr => absurd hr (by omega),
      fun p _ => by rw [hd], hm'.calleeSaved hcs0, hd ▸ Kept.refl _, hm'.df⟩
    rw [show rspOf st'.data = _ from hm'.regs .rsp _ hsp0]
    refine (eval_ptr (env := E) (r := 0) (sz := 56) rfl 56).trans ?_
    rw [← sa48 m, BitVec.add_assoc]
    rfl
  · -- The prologue.
    have hn0 : nOf m ≠ 0 := fun h => absurd ((hz _ hc.1).mpr h) (by decide)
    have hf1 := hm1.sameOutside_range hwf hww1 (r := 0) (sz := 56) (lo := 0) (hi := 48) rfl (hnS.mono (by decide))
      (by decide)
    simp only [BitVec.add_zero, Nat.sub_zero] at hf1
    have hk1 : Kept m.dmem st1.data.dmem := hm1.kept hwf
    have hsp1' : rspOf st1.data = G m + BitVec.ofNat 64 32 := by
      rw [show rspOf st1.data = _ from hm1.regs .rsp _ hsp1]
      show BinOp.apply .sub .W64 (BinOp.apply .and .W64 ((Sym.ptr 0 0).eval E) (BitVec.ofNat 64 18446744073709551584))
        (BitVec.ofNat 64 480) = _
      rw [show (Sym.ptr 0 0).eval E = SA m from (eval_ptr rfl 0).trans (BitVec.add_zero _)]
      simp only [BinOp.apply, low_W64, ext_W64]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub, and_m32, g_add hpre (by decide), hg, hsa, BitVec.toNat_ofNat]
      simp only [Width.bits]
      omega
    have hmG : Mapped st1.data.dmem (G m) 512 := (mapped_sub hpre.kMap hpre.kNw (by omega) (by omega)).of_kept hk1
    have hnG : NoWrap (G m) 512 := by unfold NoWrap; omega
    let EP := Env.ofMachine st1.data [(G m, 512)] (fun _ => 0) 0
    have hwf2 : EP.WF := Env.wf_of ⟨⟨hmG, hnG⟩, trivial⟩ (List.pairwise_singleton _ _)
    have hm2 : Match EP SP st1.data :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨hsp1'.trans (eval_ptr rfl 32).symm, trivial⟩ trivial trivial trivial
    have hok := wP_ok
    simp only [Bool.and_eq_true, beq_iff_eq] at hok
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨hbx2, h132⟩, h142⟩, h152⟩, hsp2⟩, hbp2⟩, hend2⟩, hww2⟩, hrg2⟩ := hok
    refine walk_then hp wP hwf2 (by walk_ret) hpc1 hm2 ⟨fun st2 ⟨hm2', _, hpc2⟩ => .done _ (.inr ?_), trivial⟩
    have hf2 := hm2'.sameOutside_range hwf2 hww2 (r := 0) (sz := 512) (lo := 56) (hi := 64) rfl (hnG.mono (by decide))
      (by decide)
    have hdi : st1.data.regs.get64 .rdi = Pof m := hm1.regs .rdi _ hdi1
    have hsi : st1.data.regs.get64 .rsi = m.regs.get64 .rsi := hm1.regs .rsi _ hsi1
    have hgs : (G m + BitVec.ofNat 64 56).toNat = (G m).toNat + 56 := g_add hpre (by decide)
    have hsv : ∀ o, o + 8 ≤ 56 → word st2.data.dmem (SA m + BitVec.ofNat 64 o) =
        word st1.data.dmem (SA m + BitVec.ofNat 64 o) := fun o ho => hf2.word fun i hi h => by
      rw [inRange_iff (show NoWrap (G m + BitVec.ofNat 64 56) (64 - 56) by unfold NoWrap; omega), hgs,
        toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at h
      omega
    have hR0 : R m 0 = Pof m := by unfold R; rw [Nat.mul_zero, BitVec.add_zero]
    refine ⟨hpc2, by omega, (hm2'.regs .rbx _ hbx2).trans (hdi.trans hR0.symm), ?_,
      (hm2'.regs .r14 _ h142).trans (eval_ptr rfl 224), (hm2'.regs .r15 _ h152).trans (eval_ptr rfl 96),
      (hm2'.regs .rsp _ hsp2).trans (eval_ptr rfl 32),
      ⟨(hm2'.regs .rbp _ hbp2).trans ((hm1.regs .rbp _ hbp1).trans (eval_ptr rfl 40)), fun i hi => ?_, ?_, ?_,
        hm2'.df.trans hm1.df, hk1.trans (hm2'.kept hwf2)⟩,
      (hf1.trans hf2).mono fun p h => .inr ?_, fun r' hr' => absurd hr' (by omega)⟩
    · rw [hm2'.regs .r13 _ h132]
      show BinOp.apply .add .W64 (st1.data.regs.get64 .rdi) (BitVec.ofNat 64 32) = _
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [hdi, hR0]
    · rw [hsv _ (by omega), hm1.word hwf (r := 0) (o := 8 * i) (sz := 56) (by rw [hrg1]; rfl) rfl (by omega),
        beq_iff_eq.mp (List.all_eq_true.mp hsv1 i (by simp; omega))]
      rfl
    · rw [hsv 48 (by decide)]
      rw [hf1.word fun j hj h => by
        rw [inRange_iff (show NoWrap (SA m) 48 by unfold NoWrap; omega),
          toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at h
        omega, sa48]
      rfl
    · rw [show G m + BitVec.ofNat 64 56 = G m + BitVec.ofNat 64 56 from rfl,
        hm2'.word hwf2 (r := 0) (o := 56) (sz := 512) (by rw [hrg2]; rfl) rfl (by decide), hend2]
      show BinOp.apply .add .W64 (st1.data.regs.get64 .rdi) (BinOp.apply .mul .W64 (st1.data.regs.get64 .rsi)
        (BitVec.ofNat 64 3136)) = _
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [hdi, hsi]
      refine congrArg (Pof m + ·) (BitVec.eq_of_toNat_eq ?_)
      rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mul_comm]
      rfl
    · rcases h with h | h
      · rw [inRange_iff (show NoWrap (SA m) 48 by unfold NoWrap; omega)] at h
        omega
      · rw [inRange_iff (show NoWrap (G m + BitVec.ofNat 64 56) (64 - 56) by unfold NoWrap; omega), hgs] at h
        omega

/-- The loop's measure and invariant. -/
def Inv (k0 : Nat) (m : MachineData) (n : Nat) (st : MachineState) : Prop :=
  ∃ r, r < nOf m ∧ ((OH k0 m r st ∧ n = (nOf m - r) * 20 + 19) ∨
    ∃ k, (IH k0 m r k st ∧ n = (nOf m - r) * 20 + 18 - 2 * k) ∨ (AtR k0 m r k st ∧ n = (nOf m - r) * 20 + 17 - 2 * k))

/-- **The contract**: placed anywhere, `end_run` adds each run's products and clears its fold and mass. -/
theorem spec {k : Nat} (hp : Placed code k) (hmul : Spec (Labels.label mulL) MulUnreduced.Pre MulUnreduced.Post) :
    Spec (Host.addrOf k) Pre Post := by
  intro m hpre
  refine Eventually.bind (entry hp hpre) fun st h => h.elim (fun h => .done _ ⟨h.1, h.2.1, h.2.2⟩) fun hH => ?_
  have step : ∀ n st, Inv k m n st →
      Eventually (step1 Host.exe) (fun s' => Ret m s' ∨ ∃ n' < n, Inv k m n' s') st := fun n st ⟨r, hr, h⟩ => by
    rcases h with ⟨hH, rfl⟩ | ⟨kk, ⟨hI, rfl⟩ | ⟨hA, rfl⟩⟩
    · refine Eventually.bind (oturn hp hpre st hH) fun st' h => ?_
      rcases h with h | h | h
      · exact Eventually.mono (exit hp hpre st' h) fun _ h => .inl h
      · exact .done _ (.inr ⟨_, by have := h.lt; omega, r + 1, h.lt, .inl ⟨h, rfl⟩⟩)
      · exact .done _ (.inr ⟨_, by omega, r, hr, .inr ⟨0, .inl ⟨h, rfl⟩⟩⟩)
    · refine Eventually.mono (icall hp hmul hpre st hI) fun st' h => .inr ⟨_, by have := hI.k8; omega, r, hr,
        .inr ⟨kk, .inr ⟨h, rfl⟩⟩⟩
    · refine Eventually.bind (iback hp hpre st hA) fun st' h => ?_
      rcases h with h | h | h
      · exact .done _ (.inr ⟨_, by have := hA.k8; have := h.k8; omega, r, hr, .inr ⟨kk + 1, .inl ⟨h, rfl⟩⟩⟩)
      · exact .done _ (.inr ⟨_, by have := hA.k8; have := h.lt; omega, r + 1, h.lt, .inl ⟨h, rfl⟩⟩)
      · exact Eventually.mono (exit hp hpre st' h) fun _ h => .inl h
  exact Eventually.mono (Sym.loop (Q := Ret m) (Inv k m) step (⟨0, hH.lt, .inl ⟨hH, rfl⟩⟩ : Inv k m _ st))
    fun _ h => ⟨h.1, h.2.1, h.2.2⟩

end

end

end X86.Pilot.EndRun
