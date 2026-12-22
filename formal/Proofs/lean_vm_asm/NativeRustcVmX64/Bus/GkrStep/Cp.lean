module

public import NativeRustcVmX64.Bus.GkrStep.Tl
public meta import Bridge.NativeRustcVmX64.Code.Vm.GkrStep
public meta import NativeRustcVmX64.Sumcheck.Common

/-! # Write the sampled coordinates and copy the sumcheck challenges on x86-64

The state buffer receives the length and one or two sampled coordinates. The
sumcheck challenge suffix is copied in pairs of 24-byte slots, followed by one
slot if the length is odd. The existing values are preserved.
-/

namespace NativeRustcVmX64.Bus.GkrStep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.GkrStep
open NativeRustcVmX64.Transcript NativeRustcVmX64.Sumcheck NativeRustcVmX64.Bus.Gkr
open NativeVm.Model NativeRustcVm.Transcript NativeRustcVm.Bus

@[expose] public section

abbrev keepCopy : List Reg64 := .r10 :: cs6

def times3S (x : Sym) : Sym := .bin .add .W64 x (.bin .mul .W64 x (.lit 2))
def prefixS : Sym := .bin .add .W64 (.reg .r10) (.bin .mul .W64 (.reg .rax) (.lit 8))
def tailIndexS : Sym := times3S (.bin .shl .W64 (.reg .rcx) (.lit 3))

def pairS : SState :=
  init [48, 48] [] [] [] [(.bin .add .W64 (.reg .rsi) (.reg .rdi), 0, 0),
    (.bin .add .W64 (.reg .rsp) (.reg .rdi), 1, -96)]

def tailS : SState :=
  init [24, 24] [] [] [] [(.bin .add .W64 prefixS tailIndexS, 0, 0),
    (.bin .add .W64 (.reg .rsp) tailIndexS, 1, -176)]

def zeroLenS : SBool := .cmp .eq .W64 (.bin .and .W64 (.reg .r12) (.reg .r12)) (.lit 0)
def oneLenS : SBool := (SBool.cmp .eq .W64 (.reg .r12) (.lit 1)).not
def evenLenS : SBool := .cmp .eq .W8 (.bin .and .W8 (.reg .r12) (.lit 1)) (.lit 0)
def nextPairS : Sym := .bin .add .W64 (.lit 2) (.reg .rcx)
def pairCondS : SBool := (SBool.cmp .eq .W64 (.reg .rdx) nextPairS).not

end

set_option Elab.async false

sym_block run_b23 := exec b23 sS
sym_block run_b24 := exec b24 sS
sym_block run_b25 := exec b25 headS
sym_block run_b26 := exec b26 headS
sym_block run_b27 := exec b27 headS
sym_block run_b30 := exec b30 headS
sym_block run_b31 := exec b31 pairS
sym_block run_b32 := exec b32 headS
sym_block run_b33 := exec b33 tailS
sym_block run_b34 := exec b34 headS

public section

theorem exit_b23 : exec b23 sS = some (after b23 sS,
    .cond (.cmp .eq .W64 (.reg .r14) (.lit 1)) NativeRustcVmX64.Vm.GkrStep.label_10) :=
  run_b23.trans (by rw [after_eq run_b23])
theorem ok_b23 : MidOk 2096 24 slots (after b23 sS) = true ∧ W01 (after b23 sS) [] 72 104 = true ∧
    WordW 1 72 (.reg .rax) (after b23 sS) ∧
    WordW 1 80 (.load 0 32 8) (after b23 sS) ∧
    WordW 1 88 (.load 0 40 8) (after b23 sS) ∧
    WordW 1 96 (.load 0 48 8) (after b23 sS) ∧
    (after b23 sS).reg .r10 = some (.ptr 1 80) ∧
    (after b23 sS).reg .rbx = some (.ptr 1 0) ∧
    Keeps (after b23 sS) [.rbp, .r12, .r13, .r14, .r15] = true := by native_decide

theorem exit_b24 : exec b24 sS = some (after b24 sS, .fall) :=
  run_b24.trans (by rw [after_eq run_b24])
theorem ok_b24 : MidOk 2096 24 slots (after b24 sS) = true ∧ W01 (after b24 sS) [] 104 128 = true ∧
    WordW 1 104 (.load 0 56 8) (after b24 sS) ∧
    WordW 1 112 (.load 0 64 8) (after b24 sS) ∧
    WordW 1 120 (.load 0 72 8) (after b24 sS) ∧
    (after b24 sS).reg .rbx = some (.ptr 1 0) ∧
    Keeps (after b24 sS) [.r10, .rbp, .r12, .r13, .r14, .r15] = true := by native_decide

theorem exit_b25 : exec b25 headS = some (after b25 headS,
    .cond zeroLenS NativeRustcVmX64.Vm.GkrStep.label_20) :=
  run_b25.trans (by rw [after_eq run_b25]; rfl)
theorem ok_b25 : MidOk 2096 24 slots (after b25 headS) = true ∧ (after b25 headS).mem = [] ∧
    Keeps (after b25 headS) keepCopy = true := by native_decide

theorem exit_b26 : exec b26 headS = some (after b26 headS,
    .cond oneLenS NativeRustcVmX64.Vm.GkrStep.label_16) :=
  run_b26.trans (by rw [after_eq run_b26]; rfl)
theorem ok_b26 : MidOk 2096 24 slots (after b26 headS) = true ∧ (after b26 headS).mem = [] ∧
    (after b26 headS).reg .rax = some (times3S (.reg .r14)) ∧
    Keeps (after b26 headS) keepCopy = true := by native_decide

theorem exit_b27 : exec b27 headS = some (after b27 headS,
    .jump NativeRustcVmX64.Vm.GkrStep.label_19) :=
  run_b27.trans (by rw [after_eq run_b27])
theorem ok_b27 : MidOk 2096 24 slots (after b27 headS) = true ∧ (after b27 headS).mem = [] ∧
    (after b27 headS).reg .rcx = some (.lit 0) ∧
    Keeps (after b27 headS) (.rax :: keepCopy) = true := by native_decide

theorem exit_b30 : exec b30 headS = some (after b30 headS, .fall) :=
  run_b30.trans (by rw [after_eq run_b30])
theorem ok_b30 : MidOk 2096 24 slots (after b30 headS) = true ∧ (after b30 headS).mem = [] ∧
    (after b30 headS).reg .rdx = some (.bin .and .W32 (.un .trunc .W32 (.reg .r12)) (.lit 62)) ∧
    (after b30 headS).reg .rsi = some (.bin .add .W64 (.reg .rbx) (.bin .mul .W64 (.reg .rax) (.lit 8))) ∧
    (after b30 headS).reg .rdi = some (.lit 80) ∧ (after b30 headS).reg .rcx = some (.lit 0) ∧
    Keeps (after b30 headS) (.rax :: keepCopy) = true := by native_decide

theorem exit_b31 : exec b31 pairS = some (after b31 pairS,
    .cond pairCondS NativeRustcVmX64.Vm.GkrStep.label_17) :=
  run_b31.trans (by rw [after_eq run_b31]; rfl)
theorem ok_b31 : (∀ w ∈ (after b31 pairS).mem, w.r = 0 ∧ w.off + w.n ≤ 48) ∧
    WordW 0 0 (.load 1 0 8) (after b31 pairS) ∧
    WordW 0 8 (.load 1 8 8) (after b31 pairS) ∧
    WordW 0 16 (.load 1 16 8) (after b31 pairS) ∧
    WordW 0 24 (.load 1 24 8) (after b31 pairS) ∧
    WordW 0 32 (.load 1 32 8) (after b31 pairS) ∧
    WordW 0 40 (.load 1 40 8) (after b31 pairS) ∧
    (after b31 pairS).reg .rcx = some nextPairS ∧
    (after b31 pairS).reg .rdi = some (.bin .add .W64 (.lit 48) (.reg .rdi)) ∧
    Keeps (after b31 pairS) (.rsp :: .rax :: .rdx :: .rsi :: keepCopy) = true := by native_decide

theorem exit_b32 : exec b32 headS = some (after b32 headS,
    .cond evenLenS NativeRustcVmX64.Vm.GkrStep.label_20) :=
  run_b32.trans (by rw [after_eq run_b32]; rfl)
theorem ok_b32 : MidOk 2096 24 slots (after b32 headS) = true ∧ (after b32 headS).mem = [] ∧
    Keeps (after b32 headS) (.rax :: .rcx :: keepCopy) = true := by native_decide

theorem exit_b33 : exec b33 tailS = some (after b33 tailS, .fall) :=
  run_b33.trans (by rw [after_eq run_b33])
theorem ok_b33 : (∀ w ∈ (after b33 tailS).mem, w.r = 0 ∧ w.off + w.n ≤ 24) ∧
    WordW 0 0 (.load 1 0 8) (after b33 tailS) ∧
    WordW 0 8 (.load 1 8 8) (after b33 tailS) ∧
    WordW 0 16 (.load 1 16 8) (after b33 tailS) ∧
    Keeps (after b33 tailS) (.rsp :: keepCopy) = true := by native_decide

theorem exit_b34 : exec b34 headS = some (after b34 headS,
    .jump NativeRustcVmX64.Vm.GkrStep.label_15) :=
  run_b34.trans (by rw [after_eq run_b34])
theorem ok_b34 : MidOk 2096 24 slots (after b34 headS) = true ∧ (after b34 headS).mem = [] ∧
    (after b34 headS).reg .rax = some (.bin .merge .W8 (.reg .rax) (.lit 1)) := by native_decide

/-! ## The addresses and the three words of a field element -/

private theorem copy_even : ∀ n < 64, CmpOp.apply .eq .W8
    (BinOp.apply .and .W8 (BitVec.ofNat 64 n) 1#64) 0#64 = decide (n % 2 = 0) := by
  native_decide

private theorem copy_count : ∀ n < 64, BinOp.apply .and .W32
    (UnOp.apply .trunc .W32 (BitVec.ofNat 64 n)) 62#64 = BitVec.ofNat 64 (2 * (n / 2)) := by
  native_decide

private theorem index_bytes : ∀ n < 64,
    let b := BinOp.apply .shl .W64 (BitVec.ofNat 64 n) 3#64
    BinOp.apply .add .W64 b (BinOp.apply .mul .W64 b 2#64) = BitVec.ofNat 64 (24 * n) := by
  native_decide

private theorem step_words : ∀ n < 3,
    BinOp.apply .add .W64 (BitVec.ofNat 64 n) (BinOp.apply .mul .W64 (BitVec.ofNat 64 n) 2#64) =
      BitVec.ofNat 64 (3 * n) := by native_decide

private theorem scale_words : ∀ n < 7,
    BinOp.apply .mul .W64 (BitVec.ofNat 64 n) 8#64 = BitVec.ofNat 64 (8 * n) := by native_decide

private theorem copy_bv {x : BitVec 64} {n : Nat} (h : x.toNat = n) (hn : n < 2 ^ 64) :
    x = BitVec.ofNat 64 n :=
  BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn, h])

private theorem addW64 (x y : BitVec 64) : BinOp.apply .add .W64 x y = x + y := by
  simp only [BinOp.apply, low_W64, ext_W64]

private theorem eqW64 (x : BitVec 64) (v : Nat) (hv : v < 2 ^ 64) :
    CmpOp.apply .eq .W64 x (BitVec.ofNat 64 v) = decide (x.toNat = v) := by
  simp only [CmpOp.apply, low_W64]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hv]

private theorem alias_addr (x : BitVec 64) (n i : Nat) :
    off x i = off x (i + n) + BitVec.ofInt 64 (-(n : Int)) := by
  rw [← off_off, BitVec.ofInt_neg, BitVec.ofInt_natCast, off, ← BitVec.sub_eq_add_neg, BitVec.add_sub_cancel]

private theorem al_one (x : BitVec 64) :
    (BinOp.apply .merge .W8 x 1#64).toNat % 256 = 1 := by
  have e : low .W8 (x.replaceLow (low .W8 1#64)) = low .W8 1#64 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have hi8 : i < 8 := hi
    simp only [low, BitVec.replaceLow, BitVec.getLsbD_setWidth]
    change (decide (i < 8) && (decide (i < 64) &&
      ((x.drop 8) ++ low .W8 1#64).getLsbD i)) = _
    rw [BitVec.getLsbD_append]
    simp [hi8, show i < 64 by omega]
  have he := congrArg BitVec.toNat e
  rw [toNat_low] at he
  exact he.trans (by native_decide)

private abbrev statePtr (m0 : MachineData) := reg m0 .rdx
private abbrev stepN (m0 : MachineData) := (reg m0 .rsi).toNat
private abbrev pointOff (m0 : MachineData) (i : Nat) : Nat := 80 + 24 * stepN m0 + 24 * i

private theorem point_range [Labels] {a s0 g0 m0} (h : GkrStepPre a s0 g0 m0)
    {lo n : Nat} (hle : lo + n ≤ 1592) {q : BitVec 64}
    (hq : NativeRustcVm.InRange (off (statePtr m0) lo) n q) :
    NativeRustcVm.InRange (statePtr m0) gkrStateBytes q :=
  inRange_of_off (pre_gk h).2.1 hle hq

private theorem keep_point [Labels] {a s0 g0 m0} (h : GkrStepPre a s0 g0 m0)
    {d d' : Mem 64} {lo n : Nat} (hle : lo + n ≤ 1592) (hn : 0 < n)
    (hs : NativeRustcVm.SameOutside d d' (NativeRustcVm.InRange (off (statePtr m0) lo) n))
    {o : Nat} {bs : List UInt8} (ho : o + bs.length ≤ lo)
    (hb : NativeRustcVm.BytesAt d (off (statePtr m0) o) bs) :
    NativeRustcVm.BytesAt d' (off (statePtr m0) o) bs := by
  have hp : (statePtr m0).toNat + 1592 ≤ 2 ^ 64 := (pre_gk h).2.1
  refine NativeRustcVm.BytesAt.of_sameOutside hb hs fun i hi hq ↦ ?_
  rw [off_add, inRange_toNat (by rw [toNat_off (by omega)]; omega),
    toNat_off (by omega), toNat_off (by omega)] at hq
  omega

private theorem keep_source [Labels] {a s0 g0 m0} (h : GkrStepPre a s0 g0 m0)
    {d d' : Mem 64} {lo n : Nat} (hle : lo + n ≤ 1592)
    (hs : NativeRustcVm.SameOutside d d' (NativeRustcVm.InRange (off (statePtr m0) lo) n))
    {o : Nat} {bs : List UInt8} (ho : o + bs.length ≤ 2096)
    (hb : NativeRustcVm.BytesAt d (off (fb m0) o) bs) :
    NativeRustcVm.BytesAt d' (off (fb m0) o) bs :=
  NativeRustcVm.BytesAt.of_sameOutside hb hs fun i hi hq ↦ by
    rw [off_add] at hq
    exact fb_not_outs h (by omega) (.inr (point_range h hle hq))

/-- Local writes to the GKR output do not touch the stack frame or its saved slots. -/
private theorem point_frame [Labels] {a s0 g0 m0} (h : GkrStepPre a s0 g0 m0)
    {d d' : MachineData} (fr : FR m0 24 d) (hsp : rspOf d' = rspOf d)
    (hk : ∀ r, calleeSaved r = true → reg d' r = reg d r) (hkp : Kept d.dmem d'.dmem)
    {lo n : Nat} (hle : lo + n ≤ 1592)
    (hs : NativeRustcVm.SameOutside d.dmem d'.dmem (NativeRustcVm.InRange (off (statePtr m0) lo) n)) :
    FR m0 24 d' := by
  have hnot : ∀ j < 2104, ¬ NativeRustcVm.InRange (off (statePtr m0) lo) n (off (fb m0) j) :=
    fun _ hj hq ↦ fb_not_outs h hj (.inr (point_range h hle hq))
  refine ⟨⟨hsp.trans fr.frame.sp, fun p hp ↦ ?_, fun j hj ↦ ?_, kept_trans fr.frame.kept hkp,
    fun r hr hsl ↦ (hk r hr).trans (fr.frame.regs r hr hsl)⟩,
    NativeRustcVm.SameOutside.mono (fr.same.trans hs) fun _ hq ↦ hq.elim id
      fun hq ↦ .inr (.inr (point_range h hle hq))⟩
  · refine bytesAt_congr (fr.frame.slot p hp) fun i hi ↦ ?_
    have hi' : i < 8 := by simpa [LeanVM.Protocol.KeccakHash.wordBytes] using hi
    have := slots_le p hp
    rw [off_add]
    exact hs _ (hnot _ (by omega))
  · rw [hs _ (hnot _ (by omega))]
    exact fr.frame.ret j hj

private abbrev copyRegions (m0 : MachineData) (lo src width : Nat) : List (BitVec 64 × Nat) :=
  [(off (statePtr m0) lo, width), (off (fb m0) src, width)]

private theorem wf_copy [Labels] {a s0 g0 m0} (h : GkrStepPre a s0 g0 m0)
    {d : MachineData} (fr : FR m0 24 d) {lo src width : Nat} (hp : lo + width ≤ 1592)
    (hf : src + width ≤ 2096) (hw : 0 < width) :
    (Env.ofMachine d (copyRegions m0 lo src width)).WF := by
  have cx := ctxF h 2096 N_ge
  have hpa : NativeRustcVm.Apart (statePtr m0) 1592 (fb m0) 2104 :=
    apart_frame (pre_gk h).2.2.2.2.1 cx.spN N_ge
  have hpn : (statePtr m0).toNat + 1592 ≤ 2 ^ 64 := (pre_gk h).2.1
  have hfn : (fb m0).toNat + 2104 ≤ 2 ^ 64 := cx.noWrap_frame
  have hdst := toNat_off (b := statePtr m0) (j := lo) (by omega)
  have hsrc := toNat_off (b := fb m0) (j := src) (by omega)
  refine Env.wf_of ⟨⟨mapped_off (Mapped.keeps (pre_gk h).1 fr.frame.kept) hp, ?_⟩,
    ⟨mapped_off (cx.mapped_frame fr.frame.kept) (by omega), ?_⟩, trivial⟩
    (List.pairwise_pair.mpr ?_)
  · show (off (statePtr m0) lo).toNat + width ≤ 2 ^ 64
    rw [hdst]; omega
  · show (off (fb m0) src).toNat + width ≤ 2 ^ 64
    rw [hsrc]; omega
  · show NativeRustcVm.Apart (off (statePtr m0) lo) width (off (fb m0) src) width
    unfold NativeRustcVm.Apart at hpa ⊢
    rw [hdst, hsrc]; omega

private theorem array_ew {d : Mem 64} {b : BitVec 64} {xs : Array EW} (h : NativeRustcVm.EWsAt d b xs.toList)
    {j : Nat} (hj : j < xs.size) : NativeRustcVm.EWAt d (off b (24 * j)) xs[j] := by
  have e := NativeRustcVm.Transcript.ewsAt_iff.mp h j (by rwa [Array.length_toList])
  rwa [Array.getElem_toList] at e

/-- All three words are copied in their original order, independent of instruction order. -/
private theorem copy_ew [Labels] {d : MachineData} {env : Env} {S : SState} (hm : Match env S d)
    {r r' o o' n n' : Nat} {b b' : BitVec 64} {x : EW}
    (hb : env.regions[r]? = some (b, n)) (hb' : env.regions[r']? = some (b', n'))
    (hlo : o' + 24 ≤ n') (hv : NativeRustcVm.EWAt env.mem0 (off b o) x)
    (h0 : WordW r' o' (.load r o 8) S)
    (h1 : WordW r' (o' + 8) (.load r (o + 8) 8) S)
    (h2 : WordW r' (o' + 16) (.load r (o + 16) 8) S) :
    NativeRustcVm.EWAt d.dmem (off b' o') x := by
  obtain ⟨w0, w1, w2⟩ := ewAt_iff.mp hv
  rw [off_off] at w1 w2
  have load {j : Nat} {w : UInt64} (h : NativeRustcVm.WordAt env.mem0 (off b j) w) :
      (Sym.load r j 8).eval env = w.toBitVec := by
    exact load_of_wordAt (by rw [Env.base_eq hb]; exact h)
  refine ewAt_iff.mpr ⟨?_, ?_, ?_⟩
  · simpa only [load w0, UInt64.ofBitVec_toBitVec] using wordAt_write hm hb' (by omega) h0
  · simpa only [load w1, UInt64.ofBitVec_toBitVec, off_off] using wordAt_write hm hb' (by omega) h1
  · simpa only [load w2, UInt64.ofBitVec_toBitVec, off_off] using wordAt_write hm hb' (by omega) h2

/-! ## The copy invariant -/

/-- The first `i` sumcheck challenges follow the already written sampled coordinates. -/
private structure CopyS (a : NativeRustcVm.Region) (m0 : MachineData) (xs y vs : Array EW)
    (s : TState) (i : Nat) (d : MachineData) : Prop where
  fr : FR m0 24 d
  rbx : reg d .rbx = statePtr m0
  r12 : (reg d .r12).toNat = xs.size
  r14 : reg d .r14 = reg m0 .rsi
  r10 : reg d .r10 = off (statePtr m0) 80
  vals : NativeRustcVm.EWsAt d.dmem (statePtr m0) vs.toList
  len : NativeRustcVm.WordAt d.dmem (off (statePtr m0) 72) (xs.size + y.size).toUInt64
  yAt : NativeRustcVm.EWsAt d.dmem (off (statePtr m0) 80) y.toList
  xAt : NativeRustcVm.EWsAt d.dmem (off (fb m0) 200) xs.toList
  ts : TStateAt d.dmem (reg m0 .rdi) a s
  size : xs.size + stepN m0 ≤ 63
  ysz : y.size = stepN m0
  vsz : vs.size = 3
  copied : ∀ j (hj : j < xs.size), j < i →
    NativeRustcVm.EWAt d.dmem (off (statePtr m0) (pointOff m0 j)) xs[j]

private theorem CopyS.block [Labels] {a m0 xs y vs s i d d'} (h : CopyS a m0 xs y vs s i d)
    (fr : FR m0 24 d') (hmem : d'.dmem = d.dmem) {env S}
    (hm : Match env S d') (hreg : ∀ r, env.regs r = reg d r)
    (hk : Keeps S keepCopy = true) : CopyS a m0 xs y vs s i d' := by
  have eq {r : Reg64} (hr : r ∈ keepCopy) : reg d' r = reg d r :=
    (hm.regs _ _ (keeps_reg hk hr)).trans (hreg _)
  refine ⟨fr, (eq (by simp : .rbx ∈ _)).trans h.rbx, ?_, (eq (by simp : .r14 ∈ _)).trans h.r14,
    (eq (by simp : .r10 ∈ _)).trans h.r10, ?_, ?_, ?_, ?_, ?_, h.size, h.ysz, h.vsz, ?_⟩
  · rw [eq (by simp : .r12 ∈ _)]; exact h.r12
  · rw [hmem]; exact h.vals
  · rw [hmem]; exact h.len
  · rw [hmem]; exact h.yAt
  · rw [hmem]; exact h.xAt
  · rw [hmem]; exact h.ts
  · rw [hmem]; exact h.copied

/-- A contiguous window of challenge slots was written, preserving the prefix and other regions. -/
private theorem CopyS.advance [Labels] {a s0 g0 m0 xs y vs s i d d' width}
    (h : GkrStepPre a s0 g0 m0) (cs : CopyS a m0 xs y vs s i d)
    (hw : 0 < width) (hi : i + width ≤ xs.size)
    (hsp : rspOf d' = rspOf d) (hkp : Kept d.dmem d'.dmem)
    (hk : ∀ r ∈ keepCopy, reg d' r = reg d r)
    (hs : NativeRustcVm.SameOutside d.dmem d'.dmem
      (NativeRustcVm.InRange (off (statePtr m0) (pointOff m0 i)) (24 * width)))
    (hnew : ∀ j (hj : j < xs.size), i ≤ j → j < i + width →
      NativeRustcVm.EWAt d'.dmem (off (statePtr m0) (pointOff m0 j)) xs[j]) :
    CopyS a m0 xs y vs s (i + width) d' := by
  have hsz := cs.size
  have hys := cs.ysz
  have hv := cs.vsz
  have hw' : pointOff m0 i + 24 * width ≤ 1592 := by dsimp [pointOff]; omega
  have kp {o : Nat} {bs : List UInt8} (ho : o + bs.length ≤ pointOff m0 i)
      (hb : NativeRustcVm.BytesAt d.dmem (off (statePtr m0) o) bs) :
      NativeRustcVm.BytesAt d'.dmem (off (statePtr m0) o) bs :=
    keep_point h hw' (by omega : 0 < 24 * width) hs ho hb
  have hx : NativeRustcVm.EWsAt d'.dmem (off (fb m0) 200) xs.toList :=
    keep_source h hw' hs (by rw [NativeRustcVm.length_ewsBytes, Array.length_toList]; omega) cs.xAt
  have hval : NativeRustcVm.EWsAt d'.dmem (statePtr m0) vs.toList := by
    rw [← off_zero (statePtr m0)] at ⊢
    exact kp (o := 0) (bs := vs.toList.flatMap NativeRustcVm.ewBytes)
      (by rw [NativeRustcVm.length_ewsBytes, Array.length_toList, hv]; dsimp [pointOff]; omega)
      (by rw [off_zero]; exact cs.vals)
  refine ⟨point_frame h cs.fr hsp (fun r hr ↦ hk r (.tail _ (cs_mem hr))) hkp hw' hs,
    (hk .rbx (by simp)).trans cs.rbx, ?_, (hk .r14 (by simp)).trans cs.r14,
    (hk .r10 (by simp)).trans cs.r10, hval,
    kp (bs := NativeRustcVm.wordBytes _) (by rw [NativeRustcVm.length_wordBytes]; dsimp [pointOff]; omega) cs.len,
    kp (bs := y.toList.flatMap NativeRustcVm.ewBytes)
      (by rw [NativeRustcVm.length_ewsBytes, Array.length_toList, hys]; dsimp [pointOff]; omega) cs.yAt,
    hx, tsKeep h hkp hs (fun _ hq ↦ .inr (point_range h hw' hq)) cs.ts, hsz, hys, hv, ?_⟩
  · rw [hk .r12 (by simp)]; exact cs.r12
  · intro j hj hj'
    by_cases hjn : j < i
    · exact kp (bs := NativeRustcVm.ewBytes _)
        (by rw [NativeRustcVm.length_ewBytes]; dsimp [pointOff]; omega) (cs.copied j hj hjn)
    · exact hnew j hj (by omega) hj'

/-- Register invariants for the pair loop after `i` iterations. -/
private structure CopyLoop (a : NativeRustcVm.Region) (m0 : MachineData) (xs y vs : Array EW)
    (s : TState) (i : Nat) (d : MachineData) : Prop where
  copy : CopyS a m0 xs y vs s (2 * i) d
  rcx : reg d .rcx = BitVec.ofNat 64 (2 * i)
  rdi : reg d .rdi = BitVec.ofNat 64 (80 + 48 * i)
  rdx : reg d .rdx = BitVec.ofNat 64 (2 * (xs.size / 2))
  rsi : reg d .rsi = off (statePtr m0) (24 * stepN m0)
  rax : reg d .rax = BitVec.ofNat 64 (3 * stepN m0)

section
variable [Host] {a : NativeRustcVm.Region} {s0 : TState} {g0 : GkrStateW} {m0 : MachineData} {k : Nat}
  {xs y vs : Array EW} {s : TState}

private theorem copy_done (hp : Placed code k) (h : GkrStepPre a s0 g0 m0) {d : MachineData}
    (cs : CopyS a m0 xs y vs s xs.size d)
    (hrun : run0 s0 g0 m0 = some (⟨vs, y ++ xs⟩, s)) :
    Eventually (step1 Host.exe) (Goal a s0 g0 m0) ⟨d, Host.addrOf (k + b34Offset)⟩ := by
  have hwf := wf0 h cs.fr.frame.kept 0
  obtain ⟨hmid, hmem, hax⟩ := ok_b34
  refine exec_then (infix_of b34_in_code (by simp [b34]) hp) exit_b34 hwf nofun (match_head cs.fr 0)
    fun st hm hpc ↦ ?_
  obtain ⟨fr', hd⟩ := FR.block_nil h cs.fr hwf hm hmid hmem
  simp only [PcOk] at hpc
  refine at_pc (hpc.trans (hp.label label_15_at)) (exit_spec hp h fr' ?_ ?_)
  · unfold OkAl boolRet
    rw [hrun, rv hm hax]
    exact al_one _
  · intro g' s' hr
    rw [hrun] at hr
    cases hr
    rw [hd]
    refine ⟨cs.ts, cs.vsz, cs.vals, ?_, ?_, ?_⟩
    · have hsize := cs.size
      have hys := cs.ysz
      simp only [Array.toList_append, List.length_append, Array.length_toList, busPointCap]
      omega
    · simpa only [Array.toList_append, List.length_append, Array.length_toList, Nat.add_comm] using cs.len
    · rw [Array.toList_append, show off (statePtr m0) 72 + 8#64 = off (statePtr m0) 80 from off_add _ _ _,
        NativeRustcVm.ewsAt_append_iff, off_add, Array.length_toList, cs.ysz]
      refine ⟨cs.yAt, NativeRustcVm.Transcript.ewsAt_iff.mpr fun j hj ↦ ?_⟩
      rw [Array.length_toList] at hj
      rw [off_off, Array.getElem_toList]
      exact cs.copied j hj hj

private theorem copy_pair (hp : Placed code k) (h : GkrStepPre a s0 g0 m0) {d : MachineData} {i : Nat}
    (cs : CopyLoop a m0 xs y vs s i d) (hi : 2 * i + 2 ≤ 2 * (xs.size / 2)) :
    Eventually (step1 Host.exe) (fun st ↦
      (i + 1 = xs.size / 2 ∧ st.pc = Host.addrOf (k + b32Offset) ∧ CopyLoop a m0 xs y vs s (i+1) st.data) ∨
      (i + 1 < xs.size / 2 ∧ st.pc = Host.addrOf (k + b31Offset) ∧ CopyLoop a m0 xs y vs s (i+1) st.data))
        ⟨d, Host.addrOf (k + b31Offset)⟩ := by
  have hsize := cs.copy.size
  let lo := pointOff m0 (2*i)
  let src := 200 + 48*i
  let R := copyRegions m0 lo src 48
  have hwf : (Env.ofMachine d R).WF := wf_copy h cs.copy.fr
    (by change 80 + 24 * stepN m0 + 24 * (2*i) + 48 ≤ 1592; omega)
    (by change 200 + 48*i + 48 ≤ 2096; omega) (by native_decide)
  have hsp : reg d .rsp = off (fb m0) 24 := cs.copy.fr.frame.sp
  have hmatch : Match (Env.ofMachine d R) pairS d := by
    refine match_ofMachine ⟨rfl, rfl, trivial⟩ trivial trivial trivial ⟨?_, ?_, trivial⟩
    · show BinOp.apply .add .W64 (reg d .rsi) (reg d .rdi) = off (statePtr m0) lo + BitVec.ofInt 64 0
      rw [addW64, cs.rsi, cs.rdi, off_add, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
      congr 1
      dsimp [lo, pointOff]
      omega
    · show BinOp.apply .add .W64 (reg d .rsp) (reg d .rdi) = off (fb m0) src + BitVec.ofInt 64 (-96)
      rw [addW64, hsp, cs.rdi, off_add, alias_addr (fb m0) 96 (24 + (80 + 48*i))]
      rw [show 24 + (80 + 48*i) + 96 = src by dsimp [src]; omega]
      rfl
  refine exec_then (infix_of b31_in_code (by simp [b31]) hp) exit_b31 hwf nofun hmatch fun st hm hpc ↦ ?_
  obtain ⟨hw, w0, w8, w16, w24, w32, w40, hcx, hdi, hk⟩ := ok_b31
  have hs : NativeRustcVm.SameOutside d.dmem st.data.dmem
      (NativeRustcVm.InRange (off (statePtr m0) lo) 48) :=
    sameOutside_region hwf hm (r := 0) rfl fun w hw' ↦ ⟨(hw w hw').1, Nat.zero_le _, (hw w hw').2⟩
  have kr' : ∀ r ∈ (.rsp :: .rax :: .rdx :: .rsi :: keepCopy : List Reg64),
      reg st.data r = reg d r := fun r hr ↦ kr hm hk hr
  have x0 : NativeRustcVm.EWAt d.dmem (off (off (fb m0) src) 0) xs[2*i] := by
    rw [off_zero, show src = 200 + 24*(2*i) by dsimp [src]; omega, ← off_off]
    exact array_ew cs.copy.xAt (by omega)
  have x1 : NativeRustcVm.EWAt d.dmem (off (off (fb m0) src) 24) xs[2*i+1] := by
    rw [off_off, show src + 24 = 200 + 24*(2*i+1) by dsimp [src]; omega, ← off_off]
    exact array_ew cs.copy.xAt (by omega)
  have h0 := copy_ew hm (r := 1) (r' := 0) (o := 0) (o' := 0) rfl rfl (by native_decide) x0 w0 w8 w16
  have h1 := copy_ew hm (r := 1) (r' := 0) (o := 24) (o' := 24) rfl rfl (by native_decide) x1 w24 w32 w40
  have advance := cs.copy.advance h (width := 2) (by native_decide) (by omega) (kr' .rsp (by simp))
    (hm.kept hwf) (fun r hr ↦ kr' r (.tail _ (.tail _ (.tail _ (.tail _ hr))))) hs (by
      intro j hj hjlo hjhi
      rcases (show j = 2*i ∨ j = 2*i+1 by omega) with rfl | rfl
      · simpa only [off_zero] using h0
      · rw [off_off, show lo + 24 = pointOff m0 (2*i+1) by dsimp [lo, pointOff]; omega] at h1
        exact h1)
  have hcx' : reg st.data .rcx = BitVec.ofNat 64 (2 * (i+1)) := by
    rw [rv hm hcx]
    change BinOp.apply .add .W64 2#64 (reg d .rcx) = _
    rw [addW64, cs.rcx, ← BitVec.ofNat_add]
    congr 1; omega
  have hdi' : reg st.data .rdi = BitVec.ofNat 64 (80 + 48 * (i+1)) := by
    rw [rv hm hdi]
    change BinOp.apply .add .W64 48#64 (reg d .rdi) = _
    rw [addW64, cs.rdi, ← BitVec.ofNat_add]
    congr 1; omega
  have cs' : CopyLoop a m0 xs y vs s (i+1) st.data :=
    ⟨by simpa only [show 2*i+2 = 2*(i+1) by omega] using advance, hcx', hdi',
      (kr' .rdx (by simp)).trans cs.rdx, (kr' .rsi (by simp)).trans cs.rsi, (kr' .rax (by simp)).trans cs.rax⟩
  have hc : SBool.eval (Env.ofMachine d R) pairCondS = !decide (i+1 = xs.size/2) := by
    change (!CmpOp.apply .eq .W64 (reg d .rdx) (BinOp.apply .add .W64 2#64 (reg d .rcx))) = _
    rw [cs.rdx, cs.rcx, addW64, ← BitVec.ofNat_add, eqW64 _ _ (by omega),
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    congr 1
    by_cases he : i+1 = xs.size/2
    · simp [he, show 2 * (xs.size / 2) = 2 + 2*i by omega]
    · simp [he, show 2 * (xs.size / 2) ≠ 2 + 2*i by omega]
  simp only [PcOk, hc] at hpc
  by_cases he : i+1 = xs.size/2
  · simp only [he, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpc
    exact .done _ (.inl ⟨he, hpc.trans (next_pc b31_next), cs'⟩)
  · simp only [he, decide_false, Bool.not_false, ↓reduceIte] at hpc
    exact .done _ (.inr ⟨by omega, hpc.trans (hp.label label_17_at), cs'⟩)

private theorem copy_loop (hp : Placed code k) (h : GkrStepPre a s0 g0 m0) {d : MachineData}
    (hs : 2 ≤ xs.size) (cs : CopyLoop a m0 xs y vs s 0 d) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = Host.addrOf (k + b32Offset) ∧
      CopyLoop a m0 xs y vs s (xs.size / 2) st.data) ⟨d, Host.addrOf (k + b31Offset)⟩ := by
  refine loop (I := fun m st ↦ ∃ i, m = xs.size / 2 - i ∧ 2*i + 2 ≤ 2 * (xs.size / 2) ∧
    st.pc = Host.addrOf (k + b31Offset) ∧ CopyLoop a m0 xs y vs s i st.data)
    (fun m st ⟨i, hm, hi, hpc, hinv⟩ ↦ at_pc hpc (Eventually.mono (copy_pair hp h hinv hi)
      fun st' hs ↦ ?_)) ⟨0, rfl, by omega, rfl, cs⟩
  rcases hs with ⟨he, hpc', hinv'⟩ | ⟨hlt, hpc', hinv'⟩
  · exact .inl ⟨hpc', he ▸ hinv'⟩
  · exact .inr ⟨xs.size / 2 - (i+1), by omega, i+1, rfl, by omega, hpc', hinv'⟩

private theorem copy_last (hp : Placed code k) (h : GkrStepPre a s0 g0 m0)
    {d : MachineData} {i : Nat} (cs : CopyS a m0 xs y vs s i d) (hi : i+1 = xs.size)
    (hax : reg d .rax = BitVec.ofNat 64 (3 * stepN m0)) (hcx : reg d .rcx = BitVec.ofNat 64 i)
    (hrun : run0 s0 g0 m0 = some (⟨vs, y ++ xs⟩, s)) :
    Eventually (step1 Host.exe) (Goal a s0 g0 m0) ⟨d, Host.addrOf (k + b33Offset)⟩ := by
  have hsize := cs.size
  have hs := pre_step h
  change stepN m0 = 1 ∨ stepN m0 = 2 at hs
  let lo := pointOff m0 i
  let src := 200 + 24*i
  let R := copyRegions m0 lo src 24
  have hwf : (Env.ofMachine d R).WF := wf_copy h cs.fr
    (by change 80 + 24 * stepN m0 + 24 * i + 24 ≤ 1592; omega)
    (by change 200 + 24*i + 24 ≤ 2096; omega) (by native_decide)
  have hsp : reg d .rsp = off (fb m0) 24 := cs.fr.frame.sp
  have hidx : tailIndexS.eval (Env.ofMachine d R) = BitVec.ofNat 64 (24*i) := by
    change BinOp.apply .add .W64 (BinOp.apply .shl .W64 (reg d .rcx) 3#64)
      (BinOp.apply .mul .W64 (BinOp.apply .shl .W64 (reg d .rcx) 3#64) 2#64) = _
    rw [hcx]
    exact index_bytes i (by omega)
  have hpfx : prefixS.eval (Env.ofMachine d R) = off (statePtr m0) (80 + 24*stepN m0) := by
    change BinOp.apply .add .W64 (reg d .r10) (BinOp.apply .mul .W64 (reg d .rax) 8#64) = _
    rw [cs.r10, hax, scale_words _ (by omega), addW64, off_add]
    congr 1
    omega
  have hmatch : Match (Env.ofMachine d R) tailS d := by
    refine match_ofMachine ⟨rfl, rfl, trivial⟩ trivial trivial trivial ⟨?_, ?_, trivial⟩
    · show BinOp.apply .add .W64 (prefixS.eval (Env.ofMachine d R)) (tailIndexS.eval (Env.ofMachine d R)) =
        off (statePtr m0) lo + BitVec.ofInt 64 0
      rw [hpfx, hidx, addW64, off_add, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    · show BinOp.apply .add .W64 (reg d .rsp) (tailIndexS.eval (Env.ofMachine d R)) =
        off (fb m0) src + BitVec.ofInt 64 (-176)
      rw [hsp, hidx, addW64, off_add, alias_addr (fb m0) 176 (24 + 24*i)]
      rw [show 24 + 24*i + 176 = src by dsimp [src]; omega]
      rfl
  refine exec_then (infix_of b33_in_code (by simp [b33]) hp) exit_b33 hwf nofun hmatch fun st hm hpc ↦ ?_
  obtain ⟨hw, w0, w8, w16, hk⟩ := ok_b33
  have hsame : NativeRustcVm.SameOutside d.dmem st.data.dmem (NativeRustcVm.InRange (off (statePtr m0) lo) 24) :=
    sameOutside_region hwf hm (r := 0) rfl fun w hw' ↦ ⟨(hw w hw').1, Nat.zero_le _, (hw w hw').2⟩
  have x0 : NativeRustcVm.EWAt d.dmem (off (off (fb m0) src) 0) xs[i] := by
    rw [off_zero, show src = 200 + 24*i from rfl, ← off_off]
    exact array_ew cs.xAt (by omega)
  have hew := copy_ew hm (r := 1) (r' := 0) (o := 0) (o' := 0) rfl rfl (by native_decide) x0 w0 w8 w16
  have cs' := cs.advance h (width := 1) (by native_decide) (by omega)
    (kr hm hk (by simp : Reg64.rsp ∈ (.rsp :: keepCopy)))
    (hm.kept hwf) (fun r hr ↦ kr hm hk (.tail _ hr)) hsame (by
      intro j hj hjlo hjhi
      obtain rfl : j = i := by omega
      simpa only [off_zero] using hew)
  simp only [PcOk] at hpc
  exact at_pc (hpc.trans (next_pc b33_next)) (copy_done hp h (hi ▸ cs') hrun)

omit [Host] in
private theorem keep_restrict {S : SState} {rs rs' : List Reg64} (hk : Keeps S rs = true)
    (hs : ∀ r ∈ rs', r ∈ rs) : Keeps S rs' = true := by
  unfold Keeps
  rw [List.all_eq_true]
  intro r hr
  simp only [keeps_reg hk (hs r hr), beq_self_eq_true]

private theorem copy_body (hp : Placed code k) (h : GkrStepPre a s0 g0 m0) {d : MachineData}
    (cs : CopyS a m0 xs y vs s 0 d) (hrun : run0 s0 g0 m0 = some (⟨vs, y ++ xs⟩, s)) :
    Eventually (step1 Host.exe) (Goal a s0 g0 m0) ⟨d, Host.addrOf (k + b25Offset)⟩ := by
  have hsize := cs.size
  have hstep := pre_step h
  change stepN m0 = 1 ∨ stepN m0 = 2 at hstep
  have wf := wf0 h cs.fr.frame.kept 0
  refine exec_then (infix_of b25_in_code (by simp [b25]) hp) exit_b25 wf nofun (match_head cs.fr 0)
    fun st hm hpc ↦ ?_
  obtain ⟨hmid, hmem, hk⟩ := ok_b25
  obtain ⟨fr1, hm1⟩ := FR.block_nil h cs.fr wf hm hmid hmem
  have cs1 := cs.block fr1 hm1 hm (fun _ ↦ rfl) hk
  have hz : SBool.eval (frameEnv m0 d 2096 [] (fun _ ↦ 0) 0) zeroLenS = decide (xs.size = 0) := by
    change CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (reg d .r12) (reg d .r12)) 0#64 = _
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.and_self]
    rw [eqW64 _ _ (by native_decide), cs.r12]
  simp only [PcOk, hz] at hpc
  by_cases hn0 : xs.size = 0
  · simp only [hn0, decide_true, ↓reduceIte] at hpc
    exact at_pc (hpc.trans (hp.label label_20_at)) (copy_done hp h (hn0.symm ▸ cs1) hrun)
  simp only [hn0, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc
  have wf1 := wf0 h fr1.frame.kept 0
  refine exec_at (infix_of b26_in_code (by simp [b26]) hp) exit_b26 wf1 nofun
    (hpc.trans (next_pc b25_next)) (match_head fr1 0) fun st2 hm2 pc2 ↦ ?_
  obtain ⟨hmid2, hmem2, hax2, hk2⟩ := ok_b26
  obtain ⟨fr2, hmem2'⟩ := FR.block_nil h fr1 wf1 hm2 hmid2 hmem2
  have cs2 := cs1.block fr2 hmem2' hm2 (fun _ ↦ rfl) hk2
  have hax : reg st2.data .rax = BitVec.ofNat 64 (3 * stepN m0) := by
    rw [rv hm2 hax2]
    change BinOp.apply .add .W64 (reg st.data .r14) (BinOp.apply .mul .W64 (reg st.data .r14) 2#64) = _
    rw [cs1.r14, copy_bv (n := stepN m0) rfl (by omega)]
    exact step_words _ (by omega)
  have hOne : SBool.eval (frameEnv m0 st.data 2096 [] (fun _ ↦ 0) 0) oneLenS = !decide (xs.size = 1) := by
    change (!CmpOp.apply .eq .W64 (reg st.data .r12) 1#64) = _
    rw [eqW64 _ _ (by native_decide), cs1.r12]
  simp only [PcOk, hOne] at pc2
  have wf2 := wf0 h fr2.frame.kept 0
  by_cases hn1 : xs.size = 1
  · simp only [hn1, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at pc2
    refine exec_at (infix_of b27_in_code (by simp [b27]) hp) exit_b27 wf2 nofun
      (pc2.trans (next_pc b26_next)) (match_head fr2 0) fun st3 hm3 pc3 ↦ ?_
    obtain ⟨hmid3, hmem3, hcx3, hk3⟩ := ok_b27
    obtain ⟨fr3, hmem3'⟩ := FR.block_nil h fr2 wf2 hm3 hmid3 hmem3
    have cs3 := cs2.block fr3 hmem3' hm3 (fun _ ↦ rfl) (keep_restrict hk3 (fun r hr ↦ .tail _ hr))
    simp only [PcOk] at pc3
    exact at_pc (pc3.trans (hp.label label_19_at)) (copy_last hp h cs3 (i := 0) (by omega)
      ((kr hm3 hk3 (by simp : .rax ∈ _)).trans hax) (rv hm3 hcx3) hrun)
  simp only [hn1, decide_false, Bool.not_false, ↓reduceIte] at pc2
  refine exec_at (infix_of b30_in_code (by simp [b30]) hp) exit_b30 wf2 nofun
    (pc2.trans (hp.label label_16_at)) (match_head fr2 0) fun st4 hm4 pc4 ↦ ?_
  obtain ⟨hmid4, hmem4, hdx4, hsi4, hdi4, hcx4, hk4⟩ := ok_b30
  obtain ⟨fr4, hmem4'⟩ := FR.block_nil h fr2 wf2 hm4 hmid4 hmem4
  have cs4 := cs2.block fr4 hmem4' hm4 (fun _ ↦ rfl) (keep_restrict hk4 (fun r hr ↦ .tail _ hr))
  have hsip : reg st4.data .rsi = off (statePtr m0) (24 * stepN m0) := by
    rw [rv hm4 hsi4]
    change BinOp.apply .add .W64 (reg st2.data .rbx) (BinOp.apply .mul .W64 (reg st2.data .rax) 8#64) = _
    rw [cs2.rbx, hax, scale_words _ (by omega), addW64]
    change off (statePtr m0) (8 * (3 * stepN m0)) = off (statePtr m0) (24 * stepN m0)
    rw [show 8 * (3 * stepN m0) = 24 * stepN m0 by omega]
  have hdxp : reg st4.data .rdx = BitVec.ofNat 64 (2 * (xs.size / 2)) := by
    rw [rv hm4 hdx4]
    change BinOp.apply .and .W32 (UnOp.apply .trunc .W32 (reg st2.data .r12)) 62#64 = _
    rw [copy_bv cs2.r12 (by omega)]
    exact copy_count xs.size (by omega)
  have inv : CopyLoop a m0 xs y vs s 0 st4.data :=
    ⟨cs4, rv hm4 hcx4, rv hm4 hdi4, hdxp, hsip, (kr hm4 hk4 (by simp : .rax ∈ _)).trans hax⟩
  simp only [PcOk] at pc4
  refine at_pc (pc4.trans (next_pc b30_next)) (Eventually.bind (copy_loop hp h (by omega) inv)
    fun st5 ⟨pc5, inv5⟩ ↦ ?_)
  have wf5 := wf0 h inv5.copy.fr.frame.kept 0
  refine exec_at (infix_of b32_in_code (by simp [b32]) hp) exit_b32 wf5 nofun pc5
    (match_head inv5.copy.fr 0) fun st6 hm6 pc6 ↦ ?_
  obtain ⟨hmid6, hmem6, hk6⟩ := ok_b32
  obtain ⟨fr6, hmem6'⟩ := FR.block_nil h inv5.copy.fr wf5 hm6 hmid6 hmem6
  have cs6' := inv5.copy.block fr6 hmem6' hm6 (fun _ ↦ rfl)
    (keep_restrict hk6 (fun r hr ↦ .tail _ (.tail _ hr)))
  have hEven : SBool.eval (frameEnv m0 st5.data 2096 [] (fun _ ↦ 0) 0) evenLenS = decide (xs.size % 2 = 0) := by
    change CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (reg st5.data .r12) 1#64) 0#64 = _
    rw [copy_bv inv5.copy.r12 (by omega)]
    exact copy_even xs.size (by omega)
  simp only [PcOk, hEven] at pc6
  by_cases he : xs.size % 2 = 0
  · simp only [he, decide_true, ↓reduceIte] at pc6
    have hcount : 2 * (xs.size / 2) = xs.size := by omega
    exact at_pc (pc6.trans (hp.label label_20_at)) (copy_done hp h (hcount ▸ cs6') hrun)
  · simp only [he, decide_false, Bool.false_eq_true, ↓reduceIte] at pc6
    exact at_pc (pc6.trans (next_pc b32_next)) (copy_last hp h cs6' (by omega)
      ((kr hm6 hk6 (by simp : .rax ∈ _)).trans inv5.rax)
      ((kr hm6 hk6 (by simp : .rcx ∈ _)).trans inv5.rcx) hrun)

/-- The sampled prefix stores only the indicated interval of the GKR output. -/
private theorem prefix_block {d d' : MachineData} {S : SState} {lo hi : Nat}
    (h : GkrStepPre a s0 g0 m0) (fr : FR m0 24 d)
    (wf : (frameEnv m0 d 2096 [(statePtr m0, 1592)] (fun _ ↦ 0) 0).WF)
    (hm : Match (frameEnv m0 d 2096 [(statePtr m0, 1592)] (fun _ ↦ 0) 0) S d')
    (hmid : MidOk 2096 24 slots S = true) (hw : W01 S [] lo hi = true) (hi' : hi ≤ 1592) :
    FR m0 24 d' ∧ NativeRustcVm.SameOutside d.dmem d'.dmem
      (NativeRustcVm.InRange (off (statePtr m0) lo) (hi-lo)) := by
  have hw' : ∀ w ∈ S.mem, w.r = 1 ∧ lo ≤ w.off ∧ w.off + w.n ≤ hi := by
    intro w hw'
    rcases W01_spec hw w hw' with ⟨_, _, hnil, _⟩ | he
    · cases hnil
    · exact he
  have ht := sameOutside_touch wf hm (r := 1) rfl hi' hw'
  refine ⟨(FR.block h fr wf hm hmid (.inr rfl) hw (by simp) hi').1,
    NativeRustcVm.SameOutside.mono ht fun q hq ↦ ?_⟩
  obtain ⟨j, hj, hj', rfl⟩ := hq
  have hn : (statePtr m0).toNat + 1592 ≤ 2 ^ 64 := (pre_gk h).2.1
  rw [inRange_toNat (by rw [toNat_off (by omega)]; omega), toNat_off (by omega), toNat_off (by omega)]
  exact ⟨by omega, by omega⟩

/-- Write the exact new point, preserving the already evaluated values and transcript. -/
theorem cp_spec (hp : Placed code k) (h : GkrStepPre a s0 g0 m0) {d : MachineData}
    (atCp : AtCp a s0 g0 m0 xs y vs s d) :
    Eventually (step1 Host.exe) (Goal a s0 g0 m0) ⟨d, Host.addrOf (k + b23Offset)⟩ := by
  have hsize : xs.size + stepN m0 ≤ 63 := atCp.size
  have hys : y.size = stepN m0 := atCp.ysz
  have hv := atCp.vsz
  have hs := pre_step h
  change stepN m0 = 1 ∨ stepN m0 = 2 at hs
  have hyn : 0 < y.size := by omega
  let rest := [(statePtr m0, 1592)]
  have wf := wfS h atCp.fr.frame.kept 0
  refine exec_then (infix_of b23_in_code (by simp [b23]) hp) exit_b23 wf nofun
    (match_sS atCp.fr atCp.rbx 0) fun st hm hpc ↦ ?_
  obtain ⟨hmid, hw, hw72, hw80, hw88, hw96, h10, hbx, hk⟩ := ok_b23
  obtain ⟨fr1, so1⟩ := prefix_block h atCp.fr wf hm hmid hw (by native_decide)
  have y0 : NativeRustcVm.EWAt d.dmem (off (fb m0) 32) y[0] := by
    simpa only [Nat.mul_zero, off_zero] using array_ew atCp.hy hyn
  have ey0 : NativeRustcVm.EWAt st.data.dmem (off (statePtr m0) 80) y[0] :=
    copy_ew hm (r := 0) (r' := 1) (o := 32) (o' := 80) rfl rfl (by native_decide) y0 hw80 hw88 hw96
  have hlen : NativeRustcVm.WordAt st.data.dmem (off (statePtr m0) 72) (xs.size + y.size).toUInt64 := by
    have hw := wordAt_write hm (r := 1) (o := 72) rfl (by native_decide) hw72
    have e : (Sym.reg .rax).eval (frameEnv m0 d 2096 rest (fun _ ↦ 0) 0) =
        BitVec.ofNat 64 (xs.size + y.size) :=
      copy_bv (atCp.rax.trans (by rw [hys])) (by omega)
    rw [e] at hw
    exact hw
  have regBX : reg st.data .rbx = statePtr m0 := (rv hm hbx).trans (eval_ptr rfl)
  have reg10 : reg st.data .r10 = off (statePtr m0) 80 := (rv hm h10).trans (by rfl)
  have reg12 : (reg st.data .r12).toNat = xs.size :=
    (congrArg BitVec.toNat (kr hm hk (by simp : .r12 ∈ _))).trans atCp.r12
  have reg14 : reg st.data .r14 = reg m0 .rsi := (kr hm hk (by simp : .r14 ∈ _)).trans atCp.r14
  have hvals : NativeRustcVm.EWsAt st.data.dmem (statePtr m0) vs.toList := by
    have hkeep := keep_point h (lo := 72) (n := 32) (by native_decide) (by native_decide) so1
      (o := 0) (bs := vs.toList.flatMap NativeRustcVm.ewBytes)
      (by rw [NativeRustcVm.length_ewsBytes, Array.length_toList, hv])
      (by rw [off_zero]; exact atCp.vals)
    rwa [off_zero] at hkeep
  have hx : NativeRustcVm.EWsAt st.data.dmem (off (fb m0) 200) xs.toList :=
    keep_source h (by native_decide) so1 (by rw [NativeRustcVm.length_ewsBytes, Array.length_toList]; omega) atCp.hxs
  have ht := tsKeep h (hm.kept wf) so1 (fun _ hw ↦ .inr (point_range h (by native_decide) hw)) atCp.ts
  have hcond : SBool.eval (frameEnv m0 d 2096 rest (fun _ ↦ 0) 0)
      (.cmp .eq .W64 (.reg .r14) (.lit 1)) = decide (stepN m0 = 1) := by
    change CmpOp.apply .eq .W64 (reg d .r14) 1#64 = _
    rw [eqW64 _ _ (by native_decide), atCp.r14]
  simp only [PcOk] at hpc
  rw [hcond] at hpc
  by_cases hs1 : stepN m0 = 1
  · simp only [hs1, decide_true, ↓reduceIte] at hpc
    have hY : NativeRustcVm.EWsAt st.data.dmem (off (statePtr m0) 80) y.toList := by
      refine NativeRustcVm.Transcript.ewsAt_iff.mpr fun j hj ↦ ?_
      rw [Array.length_toList] at hj
      obtain rfl : j = 0 := by omega
      simpa only [Array.getElem_toList, Nat.mul_zero, off_zero] using ey0
    exact at_pc (hpc.trans (hp.label label_10_at)) (copy_body hp h
      ⟨fr1, regBX, reg12, reg14, reg10, hvals, hlen, hY, hx, ht, hsize, hys, hv, fun _ _ hj ↦ absurd hj (by omega)⟩
      atCp.run)
  simp only [hs1, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc
  have wf1 := wfS h fr1.frame.kept 0
  refine exec_at (infix_of b24_in_code (by simp [b24]) hp) exit_b24 wf1 nofun
    (hpc.trans (next_pc b23_next)) (match_sS fr1 regBX 0) fun st2 hm2 pc2 ↦ ?_
  obtain ⟨hmid2, hw2, hw104, hw112, hw120, hbx2, hk2⟩ := ok_b24
  obtain ⟨fr2, so2⟩ := prefix_block h fr1 wf1 hm2 hmid2 hw2 (by native_decide)
  have hy2 : 1 < y.size := by omega
  have y1 : NativeRustcVm.EWAt d.dmem (off (fb m0) 56) y[1] := by
    have ho := array_ew atCp.hy hy2
    rwa [off_off] at ho
  have y1' : NativeRustcVm.EWAt st.data.dmem (off (fb m0) 56) y[1] :=
    keep_source h (by native_decide) so1 (by rw [NativeRustcVm.length_ewBytes]; native_decide) y1
  have ey1 : NativeRustcVm.EWAt st2.data.dmem (off (statePtr m0) 104) y[1] :=
    copy_ew hm2 (r := 0) (r' := 1) (o := 56) (o' := 104) rfl rfl (by native_decide) y1' hw104 hw112 hw120
  have kp {o : Nat} {bs : List UInt8} (ho : o + bs.length ≤ 104)
      (hb : NativeRustcVm.BytesAt st.data.dmem (off (statePtr m0) o) bs) :
      NativeRustcVm.BytesAt st2.data.dmem (off (statePtr m0) o) bs :=
    keep_point h (by native_decide) (by native_decide) so2 ho hb
  have ey0' : NativeRustcVm.EWAt st2.data.dmem (off (statePtr m0) 80) y[0] :=
    kp (bs := NativeRustcVm.ewBytes _) (by rw [NativeRustcVm.length_ewBytes]) ey0
  have hY : NativeRustcVm.EWsAt st2.data.dmem (off (statePtr m0) 80) y.toList := by
    refine NativeRustcVm.Transcript.ewsAt_iff.mpr fun j hj ↦ ?_
    rw [Array.length_toList] at hj
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
    · simpa only [Array.getElem_toList, Nat.mul_zero, off_zero] using ey0'
    · simpa only [Array.getElem_toList, off_off] using ey1
  have hvals2 : NativeRustcVm.EWsAt st2.data.dmem (statePtr m0) vs.toList := by
    have hkeep := kp (o := 0) (bs := vs.toList.flatMap NativeRustcVm.ewBytes)
      (by rw [NativeRustcVm.length_ewsBytes, Array.length_toList, hv]; native_decide)
      (by rw [off_zero]; exact hvals)
    rwa [off_zero] at hkeep
  simp only [PcOk] at pc2
  refine at_pc (pc2.trans (next_pc b24_next)) (copy_body hp h
    ⟨fr2, (rv hm2 hbx2).trans (eval_ptr rfl),
      (congrArg BitVec.toNat (kr hm2 hk2 (by simp : .r12 ∈ _))).trans reg12,
      (kr hm2 hk2 (by simp : .r14 ∈ _)).trans reg14, (kr hm2 hk2 (by simp : .r10 ∈ _)).trans reg10,
      hvals2, kp (bs := NativeRustcVm.wordBytes _) (by rw [NativeRustcVm.length_wordBytes]; native_decide) hlen,
      hY, keep_source h (by native_decide) so2 (by rw [NativeRustcVm.length_ewsBytes, Array.length_toList]; omega) hx,
      tsKeep h (hm2.kept wf1) so2 (fun _ hw ↦ .inr (point_range h (by native_decide) hw)) ht,
      hsize, hys, hv, fun _ _ hj ↦ absurd hj (by omega)⟩ atCp.run)

end

end
end NativeRustcVmX64.Bus.GkrStep
