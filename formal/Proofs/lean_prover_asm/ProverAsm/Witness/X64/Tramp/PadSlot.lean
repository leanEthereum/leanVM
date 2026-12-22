module

public import ProverAsm.Witness.X64.Tramp.PadLoop
public meta import ProverAsm.Witness.X64.Tramp.PadWalks
public meta import ProverAsm.Heavy
public import ProverX64V3Clmul.Pool.Basic
public import ProverAsm.Runtime.Bytes
public import Mathlib.Data.BitVec
import Std.Tactic.BVDecide
import Mathlib.Tactic.Ring

/-!
# A padding task's slot

One iteration of a padding task's slot loop (`.LBB213_84`, directive `slotAt`): the copy of the
padding lanes of slot `s` (`4096` bytes at `P s`) to block `t` of slot `s` of the column (at
`D s`), by `memcpy` of the `h` bytes up to `D s`'s next 64-byte boundary, the loop of non-temporal
stores (`padLoop_spec`) of the `B` bytes that follow, and `memcpy` of the rest.

- `PadCtx`: the task's values (the aligned RSP `f`, the padding's and the column's addresses and
  sizes, the task `t`, `memcpy`'s scratch `S`); `PadOk`: what the precondition says of them;
- `SlotHead x s d`: the machine state at the slot loop's head for slot `s`;
- `slot_step`: from the head, the machine copies slot `s`'s block and reaches the head for `s + 1`,
  or the task's end (directive `34`) after the last slot, or a stop entry.
-/

namespace ProverAsm.Witness.X64.Tramp

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.KeccakGkr.RunClosure1Closure0
open ProverAsm.Witness.X64.Lanes (Tpl Tpl.match_of Tpl.wf_of)
open ProverAsm.Runtime (WordAt wordOf MemcpySpec AtStop stopEntries)

/-- The slot loop's head, `.LBB213_84`. -/
@[expose] public def slotAt : Nat := 785

/-- The task's end, `.LBB213_3`. -/
@[expose] public def taskEnd : Nat := 34

/-- A padding task's values. -/
public structure PadCtx where
  f : BitVec 64
  pad : BitVec 64
  col : BitVec 64
  padLen : Nat
  n : Nat
  slots : Nat
  t : Nat
  S : Nat

namespace PadCtx

@[expose] public section

/-- The walks' frame region: the frame from the return slot 8 bytes below `f`. -/
def F (x : PadCtx) : BitVec 64 := x.f - 8#64

/-- Slot `s`'s block `t` of the column. -/
def D (x : PadCtx) (s : Nat) : BitVec 64 := x.col + BitVec.ofNat 64 (8 * (s * x.n + 512 * x.t))

/-- Slot `s`'s padding lanes. -/
def P (x : PadCtx) (s : Nat) : BitVec 64 := x.pad + BitVec.ofNat 64 (4096 * s)

/-- The bytes from `D s` to its next 64-byte boundary. -/
def h (x : PadCtx) (s : Nat) : Nat := (64 - (x.D s).toNat % 64) % 64

/-- The loop's bytes. -/
def B (x : PadCtx) (s : Nat) : Nat := (4096 - x.h s) / 64 * 64

/-- The bytes a slot writes besides its block: `memcpy`'s scratch stack, the return slot and the
frame's words `0` and `8`; the frame's words `160` to `224`. -/
def Fr (x : PadCtx) (p : BitVec 64) : Prop :=
  x.F.toNat - x.S ≤ p.toNat ∧ p.toNat < x.F.toNat + 24 ∨
    x.F.toNat + 168 ≤ p.toNat ∧ p.toNat < x.F.toNat + 240

/-- The frame's words that the task's start sets, at their offsets from `F`. -/
def heads (x : PadCtx) : List (Nat × BitVec 64) :=
  [(24, BitVec.ofNat 64 x.padLen), (32, x.pad), (40, BitVec.ofNat 64 x.n),
    (48, BitVec.ofNat 64 (x.padLen / 512)), (56, 4096#64 - BitVec.ofNat 64 (8 * x.n)),
    (64, BitVec.ofNat 64 (8 * x.n)), (72, x.col + BitVec.ofNat 64 (4096 * x.t)),
    (88, BitVec.ofNat 64 x.slots)]

end

end PadCtx

public section
variable [Kraken.Labels]

/-- **What the precondition says of a padding task's values.** -/
public structure PadOk (x : PadCtx) : Prop where
  fS : x.S + 8 ≤ x.f.toNat
  fN : x.f.toNat + 1312 ≤ 2 ^ 64
  tn : 512 * (x.t + 1) ≤ x.n
  colN : x.col.toNat + 8 * (x.slots * x.n) ≤ 2 ^ 64
  padN : x.pad.toNat + 8 * x.padLen ≤ 2 ^ 64
  colPad : Apart x.col (8 * (x.slots * x.n)) x.pad (8 * x.padLen)
  colStk : 0 < x.slots → Apart x.col (8 * (x.slots * x.n)) (x.f - BitVec.ofNat 64 (x.S + 8)) (x.S + 8 + 1312)
  padStk : 0 < x.padLen → Apart x.pad (8 * x.padLen) (x.f - BitVec.ofNat 64 (x.S + 8)) (x.S + 8 + 1312)
  gotN : NoWrap (gotAddr "memcpy") 8
  gotStk : Apart (gotAddr "memcpy") 8 (x.f - BitVec.ofNat 64 (x.S + 8)) (x.S + 8 + 1312)
  gotCol : Apart (gotAddr "memcpy") 8 x.col (8 * (x.slots * x.n))
  gotPad : Apart (gotAddr "memcpy") 8 x.pad (8 * x.padLen)
  padLenLt : x.padLen < 2 ^ 64
  nLt : x.n < 2 ^ 64
  slotsLt : x.slots < 2 ^ 64
  tLt : x.t < 2 ^ 64

/-- **The slot loop's head** for slot `s`: RSP `f`; RAX `s`, R14 `D s + 63`, RCX `P s - D s`; the
frame's words the task's start set; the frame, the stack below it, the column, the padding and
`memcpy`'s GOT slot. -/
public structure SlotHead (x : PadCtx) (s : Nat) (d : MachineData) : Prop where
  rsp : rspOf d = x.f
  df : d.df = false
  rax : reg d .rax = BitVec.ofNat 64 s
  r14 : reg d .r14 = x.D s + 63#64
  rcx : reg d .rcx = x.P s - x.D s
  words : ∀ w ∈ x.heads, WordAt d.dmem (x.F + BitVec.ofNat 64 w.1) 8 w.2.toNat
  slot : s < x.slots
  padOk : 512 * s ≤ x.padLen
  stk : Mapped d.dmem (x.f - BitVec.ofNat 64 (x.S + 8)) (x.S + 8 + 1312)
  colMap : Mapped d.dmem x.col (8 * (x.slots * x.n))
  padMap : Mapped d.dmem x.pad (8 * x.padLen)
  got : BytesAt d.dmem (gotAddr "memcpy")
    (Int.toBytes 8 (Kraken.Labels.label! "memcpy").toBitVec.toInt)

/-- **A slot's effect** from `d` to `d'`: slot `s`'s block copied; memory written only there and in
`Fr`, kept mapped; RSP, RBP and the direction flag. -/
public structure SlotStep (x : PadCtx) (s : Nat) (d d' : MachineData) : Prop where
  copied : Copied d.dmem d'.dmem (x.D s) (x.P s) 4096
  same : SameOutside d.dmem d'.dmem (fun p ↦ InRange (x.D s) 4096 p ∨ x.Fr p)
  kept : Kept d.dmem d'.dmem
  rsp : rspOf d' = x.f
  rbp : reg d' .rbp = reg d .rbp
  df : d'.df = false
  padOk : 512 * (s + 1) ≤ x.padLen

end

/-! ## Words and loads -/

public section
variable [Kraken.Labels]

/-- A load of a word that `WordAt` gives. -/
theorem load_of_wordAt {env : Env} {r o : Nat} {v : BitVec 64}
    (h : WordAt env.mem0 (env.base r + BitVec.ofNat 64 o) 8 v.toNat) : env.load r o 8 = v := by
  rw [ProverX64V3Clmul.Pool.load_eq_wordOf, h.2, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- A word a walk writes. -/
theorem wordAt_of_write {env : Env} {S : SState} {m : MachineData} (hm : Match env S m) {r o : Nat}
    {b : BitVec 64} {sz : Nat} (hb : env.regions[r]? = some (b, sz)) (hle : o + 8 ≤ sz) {v : Sym}
    (hw : ∀ i < 8, findWrite r (o + i) S.mem = some (v, i)) :
    WordAt m.dmem (b + BitVec.ofNat 64 o) 8 (v.eval env).toNat := by
  refine ProverAsm.Runtime.wordAt_of_digits (v.eval env).isLt fun i hi ↦ ?_
  have := hm.bytesAt_write hb hle hw i (by simp; exact hi)
  rw [this, List.getElem_map, List.getElem_range, Sym.byteOf, Nat.pow_mul]

end


/-! ## Arithmetic of the stream copy -/

/-- `-64`, the mask of a 64-byte boundary. -/
@[expose] public def m64 : Nat := 18446744073709551552

theorem and_m64 (y : BitVec 64) : (y &&& BitVec.ofNat 64 m64).toNat = y.toNat - y.toNat % 64 := by
  have e : y &&& BitVec.ofNat 64 m64 = y - (y &&& 63#64) := by unfold m64; bv_decide
  have h63 : (y &&& 63#64).toNat = y.toNat % 64 := by
    rw [BitVec.toNat_and, show (63#64).toNat = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  rw [e, BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [h63]; exact Nat.mod_le _ _)), h63]

/-- The next 64-byte boundary of `D`, `D` plus the bytes up to it. -/
theorem align_eq {D : BitVec 64} (hD : D.toNat + 63 < 2 ^ 64) :
    (BitVec.ofNat 64 63 + D) &&& BitVec.ofNat 64 m64 = D + BitVec.ofNat 64 ((64 - D.toNat % 64) % 64) := by
  apply BitVec.eq_of_toNat_eq
  rw [and_m64, BitVec.toNat_add_of_lt (by simp; omega), toNat_add_ofNat_of (by omega)]
  simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  omega

public theorem toNat_ofNat_lt {a : Nat} (h : a < 2 ^ 64) : (BitVec.ofNat 64 a).toNat = a := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

/-- The loop's bound: `4096 - h` with its low 6 bits cleared, as the code computes it in 32 bits. -/
theorem bound32 {r : BitVec 64} (hr : r.toNat < 2 ^ 32) :
    BinOp.apply .and .W32 (UnOp.apply .trunc .W32 r) (BitVec.ofNat 64 m64) =
      BitVec.ofNat 64 (r.toNat - r.toNat % 64) := by
  have hr' : r < BitVec.ofNat 64 4294967296 := BitVec.lt_def.mpr (by simpa using hr)
  have e : BinOp.apply .and .W32 (UnOp.apply .trunc .W32 r) (BitVec.ofNat 64 m64) =
      r &&& BitVec.ofNat 64 m64 := by
    simp only [BinOp.apply, UnOp.apply, low, ext, Width.bits, m64]
    bv_decide
  rw [e, ← and_m64, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- The tail: the low 6 bits of `4096 - h`, as the code computes them in 32 bits. -/
theorem tail32 {r : BitVec 64} (hr : r.toNat < 2 ^ 32) :
    BinOp.apply .and .W32 r (BitVec.ofNat 64 63) = BitVec.ofNat 64 (r.toNat % 64) := by
  have hr' : r < BitVec.ofNat 64 4294967296 := BitVec.lt_def.mpr (by simpa using hr)
  have e : BinOp.apply .and .W32 r (BitVec.ofNat 64 63) = r &&& 63#64 := by
    simp only [BinOp.apply, low, ext, Width.bits]
    bv_decide
  rw [e]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, show (63#64).toNat = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
    toNat_ofNat_lt (by omega)]

/-- `B ||| h` is `B + h` for `B` a multiple of 64 and `h < 64`. -/
theorem or_add {B h : Nat} (hB : B % 64 = 0) (hBl : B < 2 ^ 64) (hh : h < 64) :
    BitVec.ofNat 64 B ||| BitVec.ofNat 64 h = BitVec.ofNat 64 (h + B) := by
  have h1 : BitVec.ofNat 64 B &&& 63#64 = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show (63#64).toNat = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      toNat_ofNat_lt hBl, hB]
    rfl
  have h2 : BitVec.ofNat 64 h < 64#64 := BitVec.lt_def.mpr (by rw [toNat_ofNat_lt (by omega)]; simpa)
  rw [BitVec.ofNat_add, BitVec.add_comm]
  generalize BitVec.ofNat 64 B = b at h1 ⊢
  generalize BitVec.ofNat 64 h = c at h2 ⊢
  bv_decide

/-! ## A slot's numbers -/

public section
variable [Kraken.Labels] {x : PadCtx}

/-- The numbers of slot `s`: where its block and its padding lanes are, the three parts of the
copy. -/
structure SlotNums (x : PadCtx) (s : Nat) : Prop where
  dN : (x.D s).toNat = x.col.toNat + 8 * (s * x.n + 512 * x.t)
  dB : (x.D s).toNat + 4096 ≤ x.col.toNat + 8 * (x.slots * x.n)
  dC : x.col.toNat ≤ (x.D s).toNat
  pN : (x.P s).toNat = x.pad.toNat + 4096 * s
  pB : (x.P s).toNat + 4096 ≤ x.pad.toNat + 8 * x.padLen
  hlt : x.h s < 64
  hBmod : x.B s % 64 = 0
  hB : x.h s + x.B s + (4096 - x.h s) % 64 = 4096
  Bpos : 0 < x.B s
  hmod : ((x.D s).toNat + x.h s) % 64 = 0
  padPos : 0 < x.padLen
  slotPos : 0 < x.slots

theorem slotNums (hx : PadOk x) {s : Nat} (hs : s < x.slots) (hp : 512 * (s + 1) ≤ x.padLen) :
    SlotNums x s := by
  have hsn : s * x.n + x.n ≤ x.slots * x.n := (Nat.succ_mul s x.n) ▸ Nat.mul_le_mul_right x.n hs
  have := hx.tn
  have := hx.colN
  have := hx.padN
  have hd : (x.D s).toNat = x.col.toNat + 8 * (s * x.n + 512 * x.t) := by
    unfold PadCtx.D; rw [toNat_add_ofNat_of (by omega)]
  have hp' : (x.P s).toNat = x.pad.toNat + 4096 * s := by
    unfold PadCtx.P; rw [toNat_add_ofNat_of (by omega)]
  have hh : x.h s < 64 := by unfold PadCtx.h; omega
  refine ⟨hd, by omega, by omega, hp', by omega, hh, ?_, ?_, ?_, ?_, by omega, by omega⟩
  · unfold PadCtx.B; omega
  · unfold PadCtx.B; omega
  · unfold PadCtx.B; omega
  · unfold PadCtx.h; omega

end

/-! ## The walks' leaves -/

/-- The destination `D s` as the code forms it, the source `P s`, the bytes `h` to `D s`'s next
64-byte boundary, the boundary. -/
@[expose] public def dE : Sym :=
  .bin .add .W64 (.load 0 72 8) (.bin .mul .W64 (.bin .mul .W64 (.var 30) (.load 0 40 8)) (.lit 8))
@[expose] public def pE : Sym := .bin .add .W64 (.load 0 32 8) (.bin .mul .W64 (.var 33) (.lit 8))
@[expose] public def hE : Sym := .bin .sub .W64 (.bin .and .W64 (.bin .add .W64 (.lit 63) dE) (.lit m64)) dE
@[expose] public def aE : Sym := .bin .and .W64 (.var 31) (.lit m64)

theorem wH2_leaf : wH2.S0.reg .rsp = some (.ptr 0 0) ∧ wH2.S0.reg .rbp = some (.reg .rbp) ∧
    wH2.S0.reg .rdi = some dE ∧ wH2.S0.reg .rsi = some pE ∧ wH2.S0.reg .rdx = some hE ∧
    wH2.S0.reg .r13 = some hE ∧ wH2.S0.reg .r12 = some (.bin .sub .W64 (.lit 4096) hE) ∧
    wH2.S0.reg .r14 = some aE ∧ wH2.S0.reg .r15 = some (.bin .add .W64 (.var 32) aE) ∧
    wH2.S0.reg .rbx = some (.bin .and .W32 (.un .trunc .W32 (.bin .sub .W64 (.lit 4096) hE)) (.lit m64)) ∧
    writesWithin wH2.S0 [(0, 0, 24), (0, 168, 240)] = true ∧
    (∀ i < 8, findWrite 0 (8 + i) wH2.S0.mem = some (pE, i)) ∧
    (∀ i < 8, findWrite 0 (16 + i) wH2.S0.mem = some (dE, i)) ∧
    (∀ i < 8, findWrite 0 (168 + i) wH2.S0.mem = some (.var 31, i)) ∧
    (∀ i < 8, findWrite 0 (200 + i) wH2.S0.mem = some (.bin .add .W64 (.var 30) (.lit 1), i)) ∧
    (∀ i < 8, findWrite 0 (232 + i) wH2.S0.mem = some (.var 32, i)) := by
  heavy_decide

theorem wM1_leaf : wM1.S0.mem = [] ∧ wM1.S0.reg .rsp = some (.ptr 0 8) ∧
    wM1.S0.reg .rbp = some (.reg .rbp) ∧ wM1.S0.reg .rax = some (.lit 0) ∧
    wM1.S0.reg .r14 = some (.var 70) ∧ wM1.S0.reg .r15 = some (.var 72) ∧
    wM1.S0.reg .rbx = some (.var 61) ∧ wM1.S0.reg .r13 = some (.var 42) ∧
    wM1.S0.reg .r12 = some (.var 43) := by
  heavy_decide

/-- `B ||| h`, the bytes the first `memcpy` and the loop copied. -/
@[expose] public def bhE : Sym := .bin .or .W64 (.var 61) (.var 42)

theorem wX_leaf : wX.S0.reg .rsp = some (.ptr 0 0) ∧ wX.S0.reg .rbp = some (.reg .rbp) ∧
    wX.S0.reg .rdi = some (.bin .add .W64 bhE (.load 0 16 8)) ∧
    wX.S0.reg .rsi = some (.bin .add .W64 bhE (.load 0 8 8)) ∧
    wX.S0.reg .rdx = some (.bin .and .W32 (.var 43) (.lit 63)) ∧
    writesWithin wX.S0 [(0, 0, 8)] = true := by
  heavy_decide

theorem wM2_leaf : wM2.S0.mem = [] ∧ wM2.S0.reg .rsp = some (.ptr 0 8) ∧
    wM2.S0.reg .rbp = some (.reg .rbp) ∧ wM2.S0.reg .rax = some (.load 0 200 8) ∧
    wM2.S0.reg .rcx = some (.bin .add .W64 (.load 0 56 8) (.load 0 232 8)) ∧
    wM2.S0.reg .r14 = some (.bin .add .W64 (.load 0 64 8) (.load 0 168 8)) := by
  heavy_decide

/-! ## The walks' environments -/

/-- Ghosts from a list. -/
@[expose] public def vf (l : List (Nat × BitVec 64)) (j : Nat) : BitVec 64 := (l.lookup j).getD 0

/-- The regions of the walks that call `memcpy`: the frame from the return slot, the GOT slot. -/
@[expose] public def rGot [Kraken.Labels] (x : PadCtx) : List (BitVec 64 × Nat) :=
  [(x.F, 1320), (gotAddr "memcpy", 8)]

public section
variable [Kraken.Labels] {x : PadCtx}

theorem F_toNat (hx : PadOk x) : x.F.toNat = x.f.toNat - 8 := by
  have := hx.fS
  unfold PadCtx.F
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by simp; omega))]
  simp

theorem stk_toNat (hx : PadOk x) :
    (x.f - BitVec.ofNat 64 (x.S + 8)).toNat = x.f.toNat - (x.S + 8) := by
  have := hx.fS
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)),
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

/-- The frame region inside the stack's range. -/
theorem F_eq (hx : PadOk x) : x.F = (x.f - BitVec.ofNat 64 (x.S + 8)) + BitVec.ofNat 64 x.S := by
  apply BitVec.eq_of_toNat_eq
  have := hx.fS
  have := hx.fN
  rw [F_toNat hx, toNat_add_ofNat_of (by rw [stk_toNat hx]; omega), stk_toNat hx]
  omega

theorem rGot_wf {d : MachineData} (hx : PadOk x) (hstk : Mapped d.dmem (x.f - BitVec.ofNat 64 (x.S + 8)) (x.S + 8 + 1312))
    (hgot : BytesAt d.dmem (gotAddr "memcpy") (Int.toBytes 8 (Kraken.Labels.label! "memcpy").toBitVec.toInt))
    {t : Tpl} (hro : t.ro = [1]) {vars : Nat → BitVec 64} {ret : BitVec 64} :
    (t.env d (rGot x) vars ret).WFRo := by
  have hF := F_toNat hx
  have hS := stk_toNat hx
  have := hx.fS
  have := hx.fN
  have hg := hx.gotStk
  have hgn := hx.gotN
  unfold Apart at hg
  unfold NoWrap at hgn
  refine Tpl.wf_of (fun e he ↦ ?_) (fun r r' b b' n n' hr hne hb hb' ↦ ?_)
  · simp only [rGot, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · refine ⟨fun i hi ↦ ?_, show x.F.toNat + 1320 ≤ 2 ^ 64 by omega⟩
      rw [F_eq hx, add_ofNat_add]
      exact hstk _ (by omega)
    · exact ⟨fun i hi ↦ by
        have := hgot i (by simp [Int.toBytes_length]; exact hi)
        rw [this]; rfl, hgn⟩
  · rw [hro] at hr
    rcases r with _ | _ | r
    · rcases r' with _ | _ | r'
      · exact absurd rfl hne
      · simp only [rGot, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq,
          Prod.mk.injEq] at hb hb'
        obtain ⟨rfl, rfl⟩ := hb
        obtain ⟨rfl, rfl⟩ := hb'
        unfold Apart
        omega
      · simp [rGot] at hb'
    · exact absurd (by simp) hr
    · simp [rGot] at hb

/-- The GOT slot's word as the templates know it. -/
theorem got_known {d : MachineData} {t : Tpl} {vars : Nat → BitVec 64} {ret : BitVec 64}
    (hgot : BytesAt d.dmem (gotAddr "memcpy") (Int.toBytes 8 (Kraken.Labels.label! "memcpy").toBitVec.toInt))
    {i : Nat} (hi : i < 8) :
    d.dmem.get? ((t.env d (rGot x) vars ret).base 1 + BitVec.ofNat 64 (0 + i)) =
      some (byteOf ((Sym.label "memcpy").eval (t.env d (rGot x) vars ret)) i) := by
  rw [Nat.zero_add]
  have := hgot i (by simp [Int.toBytes_length]; exact hi)
  simp only [toBytes_byteOf, List.getElem_map, List.getElem_range] at this
  exact this

theorem got_alias {d : MachineData} {t : Tpl} {vars : Nat → BitVec 64} {ret : BitVec 64} :
    (Sym.label padGot).eval (t.env d (rGot x) vars ret) =
      (t.env d (rGot x) vars ret).base 1 + BitVec.ofInt 64 0 := by
  show (Kraken.Labels.label! (gotLabel "memcpy")).toBitVec = gotAddr "memcpy" + 0#64
  rw [BitVec.add_zero]; rfl

end

/-! ## Places -/

public section
variable [Kraken.Labels] {x : PadCtx}

/-- The address `a` is in the stack's range: `memcpy`'s scratch, the return slot and the frame. -/
@[expose] public def InStk (x : PadCtx) (a : BitVec 64) : Prop :=
  x.f.toNat - (x.S + 8) ≤ a.toNat ∧ a.toNat < x.f.toNat + 1312

omit [Kraken.Labels] in
theorem not_inRange {X a : BitVec 64} {n : Nat} (hX : X.toNat + n ≤ 2 ^ 64)
    (h : a.toNat < X.toNat ∨ X.toNat + n ≤ a.toNat) : ¬ InRange X n a := by
  rw [inRange_iff hX]; omega

/-- A part of the column misses the stack. -/
theorem notCol (hx : PadOk x) {X : BitVec 64} {len : Nat} (h1 : x.col.toNat ≤ X.toNat)
    (h2 : X.toNat + len ≤ x.col.toNat + 8 * (x.slots * x.n)) {a : BitVec 64} (ha : InStk x a) :
    ¬ InRange X len a := by
  intro h
  have hl : 0 < len := by unfold InRange at h; omega
  have hsl : 0 < x.slots := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0] at h2; simp at h2; omega
  have := hx.colStk hsl; have := hx.colN; have := stk_toNat hx; have := hx.fS
  unfold Apart at *; unfold InStk at ha
  exact not_inRange (by omega) (by omega) h

theorem frame_toNat (hx : PadOk x) {o : Nat} (ho : o < 1320) :
    (x.F + BitVec.ofNat 64 o).toNat = x.F.toNat + o := by
  have := F_toNat hx; have := hx.fN; have := hx.fS
  exact toNat_add_ofNat_of (by omega)

theorem frame_inStk (hx : PadOk x) {o : Nat} (ho : o < 1320) : InStk x (x.F + BitVec.ofNat 64 o) := by
  have := frame_toNat hx ho; have := F_toNat hx; have := hx.fS
  unfold InStk; omega

omit [Kraken.Labels] in
/-- A frame word survives a change of memory that misses its bytes. -/
theorem wordAt_keep {d d' : DataMem} {W : BitVec 64 → Prop} {o v : Nat}
    (h : WordAt d (x.F + BitVec.ofNat 64 o) 8 v) (hs : SameOutside d d' W)
    (hW : ∀ i < 8, ¬ W (x.F + BitVec.ofNat 64 (o + i))) : WordAt d' (x.F + BitVec.ofNat 64 o) 8 v :=
  h.of_agree fun i hi ↦ by rw [add_ofNat_add]; exact hs _ (hW i hi)

end

/-! ## The checks: slot `s` within the padding -/

public section
variable [Kraken.Labels] {x : PadCtx}

/-- The head's ghosts. -/
@[expose] public def hVars (x : PadCtx) (s : Nat) : Nat → BitVec 64 :=
  vf [(30, BitVec.ofNat 64 s), (31, x.D s + 63#64), (32, x.P s - x.D s)]

theorem base0 {d : MachineData} {t : Tpl} {vars : Nat → BitVec 64} {ret : BitVec 64} :
    (t.env d (rGot x) vars ret).base 0 = x.F := by
  simp only [Tpl.env, Env.base, Env.ofMachine, rGot, List.getElem?_cons_zero, Option.map_some,
    Option.getD_some]

omit [Kraken.Labels] in
theorem mem0_env {d : MachineData} {t : Tpl} {regions : List (BitVec 64 × Nat)}
    {vars : Nat → BitVec 64} {ret : BitVec 64} : (t.env d regions vars ret).mem0 = d.dmem := rfl

/-- A frame word of the head, loaded. -/
theorem head_load {s : Nat} {d : MachineData} (h : SlotHead x s d) {t : Tpl} {vars : Nat → BitVec 64}
    {ret : BitVec 64} {o : Nat} {v : BitVec 64} (hw : (o, v) ∈ x.heads) :
    (t.env d (rGot x) vars ret).load 0 o 8 = v :=
  load_of_wordAt (by rw [base0, mem0_env]; exact h.words (o, v) hw)

theorem rsp_eval {d : MachineData} {t : Tpl} {vars : Nat → BitVec 64} {ret : BitVec 64} :
    (Sym.ptr 0 8).eval (t.env d (rGot x) vars ret) = x.F + 8#64 := rfl

omit [Kraken.Labels] in
theorem F_add_8 : x.F + 8#64 = x.f := by
  unfold PadCtx.F; rw [BitVec.sub_add_cancel]

theorem head_match {s : Nat} {d : MachineData} (h : SlotHead x s d) {ret : BitVec 64} :
    Match (hT.env d (rGot x) (hVars x s) ret) hT.S d := by
  refine Tpl.match_of (by simp [RegionsOk, rGot, hT]) (fun p hp ↦ ?_) (fun p hp ↦ by simp [hT] at hp)
    (fun p hp ↦ by simp [hT] at hp) (fun p hp ↦ ?_) (fun w hw i hi ↦ ?_) (fun p hp ↦ by simp [hT] at hp)
  · simp only [hT, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact h.rsp.trans (by rw [rsp_eval, F_add_8])
    · exact h.rax
    · exact h.r14
    · exact h.rcx
  · simp only [hT, List.mem_singleton] at hp
    subst hp
    exact got_alias
  · simp only [hT, List.mem_singleton] at hw
    subst hw
    exact got_known h.got hi

end

public section
variable [Host] {k : Nat} {x : PadCtx}

omit [Host] in
theorem shl9 (s : Nat) : BitVec.ofNat 64 s <<< 9 = BitVec.ofNat 64 (512 * s) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
    Nat.mod_mul_mod, Nat.mul_comm]

omit [Host] in
theorem wH_S2 : wH.S2.mem = [] ∧ wH.S2.reg .rsp = some (.ptr 0 8) ∧
    wH.S2.reg .rax = some (.var 30) ∧ wH.S2.reg .r14 = some (.var 31) ∧
    wH.S2.reg .rcx = some (.var 32) ∧ wH.S2.reg .rbp = some (.reg .rbp) ∧
    wH.S2.reg .rdi = some (.bin .shl .W64 (.var 30) (.lit 9)) := by
  heavy_decide

/-- **The checks**: slot `s` of the padding exists (else a panic); then directive `792`, the state
unchanged but RDI `512·s`. -/
theorem slot_checks (hp : Placed code k) (hx : PadOk x) {s : Nat} {d : MachineData}
    (h : SlotHead x s d) :
    Eventually (step1 Host.exe) (fun st ↦ AtStop st ∨ (st.pc = Host.addrOf (k + 792) ∧
      SlotHead x s st.data ∧ reg st.data .rdi = BitVec.ofNat 64 (512 * s) ∧
      reg st.data .rbp = reg d .rbp ∧ 512 * (s + 1) ≤ x.padLen ∧ st.data.dmem = d.dmem))
      ⟨d, Host.addrOf (k + slotAt)⟩ := by
  have hwf := rGot_wf (t := hT) (vars := hVars x s) (ret := (Host.addrOf (k + 890)).toBitVec) hx h.stk h.got rfl
  refine walk_then hp wH hwf ⟨rfl, rfl, trivial, trivial⟩ rfl (head_match h)
    ⟨fun st hl ↦ .done _ (.inl ⟨_, by simp [stopEntries], hl.2.2.1⟩),
     fun st hl ↦ .done _ (.inl ⟨_, by simp [stopEntries], hl.2.2.1⟩), fun st hl ↦ ?_, trivial⟩
  obtain ⟨hm, hc, hpc⟩ := hl
  obtain ⟨hS0, hS1, hS2, hS3, hS4, hS5, hS6⟩ := wH_S2
  have hmem : st.data.dmem = d.dmem := hm.dmem_eq_ro hwf hS0
  have hc1 := hc.1
  simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64] at hc1
  rw [head_load h (o := 48) (v := BitVec.ofNat 64 (x.padLen / 512)) (by simp [PadCtx.heads]),
    show (hT.env d (rGot x) (hVars x s) (Host.addrOf (k + 890)).toBitVec).vars 30 =
      BitVec.ofNat 64 s from rfl] at hc1
  have hs : s ≠ x.padLen / 512 := by
    intro he
    rw [he] at hc1
    simp at hc1
  refine .done _ (.inr ⟨hpc, ?_, ?_, ?_, ?_, hmem⟩)
  · refine ⟨?_, ?_, ?_, ?_, ?_, fun w hw ↦ hmem ▸ h.words w hw, h.slot, h.padOk, hmem ▸ h.stk,
      hmem ▸ h.colMap, hmem ▸ h.padMap, hmem ▸ h.got⟩
    · exact (hm.regs .rsp _ hS1).trans (by rw [rsp_eval, F_add_8])
    · exact hm.df.trans h.df
    · exact hm.regs .rax _ hS2
    · exact hm.regs .r14 _ hS3
    · exact hm.regs .rcx _ hS4
  · show st.data.regs.get64 .rdi = _
    rw [hm.regs .rdi _ hS6]
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
    rw [show shiftCount .W64 (BitVec.ofNat 64 9) = 9 by decide]
    exact shl9 s
  · exact hm.regs .rbp _ hS5
  · have := h.padOk
    omega

end

/-! ## The copy's first part: `memcpy` to the boundary and the loop -/

public section
variable [Kraken.Labels] {x : PadCtx}

/-- The ghosts at directive `792`. -/
@[expose] public def h2Vars (x : PadCtx) (s : Nat) : Nat → BitVec 64 :=
  vf [(30, BitVec.ofNat 64 s), (31, x.D s + 63#64), (32, x.P s - x.D s),
    (33, BitVec.ofNat 64 (512 * s))]

theorem h2_match {s : Nat} {d : MachineData} (h : SlotHead x s d)
    (hrdi : reg d .rdi = BitVec.ofNat 64 (512 * s)) {ret : BitVec 64} :
    Match (h2T.env d (rGot x) (h2Vars x s) ret) h2T.S d := by
  refine Tpl.match_of (by simp [RegionsOk, rGot, h2T]) (fun p hp ↦ ?_) (fun p hp ↦ by simp [h2T] at hp)
    (fun p hp ↦ by simp [h2T] at hp) (fun p hp ↦ ?_) (fun w hw i hi ↦ ?_) (fun p hp ↦ by simp [h2T] at hp)
  · simp only [h2T, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact h.rsp.trans (by rw [rsp_eval, F_add_8])
    · exact h.rax
    · exact h.r14
    · exact h.rcx
    · exact hrdi
  · simp only [h2T, List.mem_singleton] at hp
    subst hp
    exact got_alias
  · simp only [h2T, List.mem_singleton] at hw
    subst hw
    exact got_known h.got hi

/-- The frame region alone. -/
@[expose] public def rF (x : PadCtx) : List (BitVec 64 × Nat) := [(x.F, 1320)]

theorem rF_wf (hx : PadOk x) {d : MachineData}
    (hstk : Mapped d.dmem (x.f - BitVec.ofNat 64 (x.S + 8)) (x.S + 8 + 1312)) {t : Tpl}
    {vars : Nat → BitVec 64} {ret : BitVec 64} : (t.env d (rF x) vars ret).WFRo := by
  have := F_toNat hx; have := hx.fN; have := hx.fS
  refine Tpl.wf_of (fun e he ↦ ?_) (fun r r' b b' n n' _ hne hb hb' ↦ ?_)
  · simp only [rF, List.mem_singleton] at he
    subst he
    refine ⟨fun i hi ↦ ?_, show x.F.toNat + 1320 ≤ 2 ^ 64 by omega⟩
    rw [F_eq hx, add_ofNat_add]
    exact hstk _ (by omega)
  · rcases r with _ | r
    · rcases r' with _ | r'
      · exact absurd rfl hne
      · simp [rF] at hb'
    · simp [rF] at hb

theorem rsp_evalF {d : MachineData} {t : Tpl} {vars : Nat → BitVec 64} {ret : BitVec 64} :
    (Sym.ptr 0 8).eval (t.env d (rF x) vars ret) = x.F + 8#64 := rfl

/-- The ghosts at directive `815`. -/
@[expose] public def m1Vars (x : PadCtx) (s : Nat) : Nat → BitVec 64 :=
  vf [(70, x.D s + BitVec.ofNat 64 (x.h s)), (72, x.P s + BitVec.ofNat 64 (x.h s)),
    (42, BitVec.ofNat 64 (x.h s)), (43, 4096#64 - BitVec.ofNat 64 (x.h s)),
    (61, BitVec.ofNat 64 (x.B s))]

omit [Kraken.Labels] in
theorem rF_base {d : MachineData} {t : Tpl} {vars : Nat → BitVec 64} {ret : BitVec 64} :
    (t.env d (rF x) vars ret).base 0 = x.F := by
  simp only [Tpl.env, Env.base, Env.ofMachine, rF, List.getElem?_cons_zero, Option.map_some,
    Option.getD_some]

omit [Kraken.Labels] in
/-- A walk's writes in the frame region, by offsets. -/
theorem within_frame {env : Env} (hr : env.regions[0]? = some (x.F, 1320)) {lim : List (Nat × Nat × Nat)}
    (hl : ∀ q ∈ lim, q.1 = 0) {a : BitVec 64}
    (h : ∃ q ∈ lim, ∃ b sz, env.regions[q.1]? = some (b, sz) ∧ b.toNat + q.2.1 ≤ a.toNat ∧
      a.toNat < b.toNat + q.2.2) :
    ∃ q ∈ lim, x.F.toNat + q.2.1 ≤ a.toNat ∧ a.toNat < x.F.toNat + q.2.2 := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  rw [hl q hq, hr, Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, -⟩ := hb
  exact ⟨q, hq, h1, h2⟩


/-- The bytes of the frame region from offset `o` miss the column's part `X` and the scratch. -/
theorem frame_off (hx : PadOk x) {X : BitVec 64} {len : Nat} (h1 : x.col.toNat ≤ X.toNat)
    (h2 : X.toNat + len ≤ x.col.toNat + 8 * (x.slots * x.n)) {o : Nat} (ho : o < 1320) :
    ¬ (InRange X len (x.F + BitVec.ofNat 64 o) ∨
      InRange (x.F - BitVec.ofNat 64 x.S) x.S (x.F + BitVec.ofNat 64 o)) := by
  have hF := F_toNat hx; have := hx.fS; have := hx.fN
  have hfo := frame_toNat hx ho
  rintro (h | h)
  · exact notCol hx h1 h2 (frame_inStk hx ho) h
  · have hFS : (x.F - BitVec.ofNat 64 x.S).toNat = x.F.toNat - x.S := by
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [toNat_ofNat_lt (by omega)]; omega)),
        toNat_ofNat_lt (by omega)]
    rw [inRange_iff (by omega), hFS, hfo] at h
    omega

omit [Kraken.Labels] in
theorem heads_off : ∀ w ∈ x.heads, 24 ≤ w.1 ∧ w.1 + 8 ≤ 96 := by
  simp [PadCtx.heads]

omit [Kraken.Labels] in
theorem scratch_eq : x.F - BitVec.ofNat 64 x.S = x.f - BitVec.ofNat 64 (x.S + 8) := by
  unfold PadCtx.F
  rw [BitVec.ofNat_add]
  ring

theorem scratch_toNat (hx : PadOk x) : (x.F - BitVec.ofNat 64 x.S).toNat = x.F.toNat - x.S := by
  rw [scratch_eq, stk_toNat hx, F_toNat hx]; omega

theorem frame_mapped (hx : PadOk x) {d : DataMem}
    (hstk : Mapped d (x.f - BitVec.ofNat 64 (x.S + 8)) (x.S + 8 + 1312)) : Mapped d x.F 1320 := by
  rw [F_eq hx]; exact hstk.shift (by omega)

/-! ## Slot `s`'s places, apart -/

theorem slot_noWrap (hx : PadOk x) {s : Nat} (N : SlotNums x s) :
    NoWrap (x.D s) (x.h s + x.B s) ∧ NoWrap (x.P s) (x.h s + x.B s) ∧
      Apart (x.D s) (x.h s + x.B s) (x.P s) (x.h s + x.B s) := by
  have := N.dB; have := N.dC; have := N.pB; have := N.pN; have := N.hB; have := hx.colPad
  have := hx.padN; have := hx.colN
  have : x.pad.toNat ≤ (x.P s).toNat := by omega
  unfold Apart at *; unfold NoWrap; omega

omit [Kraken.Labels] in
theorem slot_inCol {s : Nat} (N : SlotNums x s) :
    (x.D s).toNat + (x.h s + x.B s) ≤ x.col.toNat + 8 * (x.slots * x.n) := by
  have := N.dB; have := N.hB; omega

/-- The bytes of slot `s`'s copy miss `memcpy`'s scratch. -/
theorem slot_scratch (hx : PadOk x) {s : Nat} (N : SlotNums x s) :
    ∀ i < x.h s + x.B s, ¬ InRange (x.F - BitVec.ofNat 64 x.S) x.S (x.D s + BitVec.ofNat 64 i) ∧
      ¬ InRange (x.F - BitVec.ofNat 64 x.S) x.S (x.P s + BitVec.ofNat 64 i) := by
  intro i hi
  have := N.dB; have := N.dC; have := N.pB; have := N.pN; have := N.hB
  have hcs := hx.colStk N.slotPos; have hps := hx.padStk N.padPos; have := hx.colN; have := hx.padN
  have hsk := stk_toNat hx; have hsc := scratch_toNat hx; have hF := F_toNat hx; have := hx.fS
  unfold Apart at hcs hps
  have e1 : (x.D s + BitVec.ofNat 64 i).toNat = (x.D s).toNat + i := toNat_add_ofNat_of (by omega)
  have e2 : (x.P s + BitVec.ofNat 64 i).toNat = (x.P s).toNat + i := toNat_add_ofNat_of (by omega)
  exact ⟨not_inRange (by omega) (by rw [e1]; omega), not_inRange (by omega) (by rw [e2]; omega)⟩

/-- The source's bytes miss the frame's writes. -/
theorem slot_src_frame (hx : PadOk x) {s : Nat} (N : SlotNums x s) {n' : Nat} (hn : n' ≤ 4096) :
    ∀ i < n', ¬ (x.F.toNat ≤ (x.P s + BitVec.ofNat 64 i).toNat ∧
      (x.P s + BitVec.ofNat 64 i).toNat < x.F.toNat + 24 ∨
      x.F.toNat + 168 ≤ (x.P s + BitVec.ofNat 64 i).toNat ∧
      (x.P s + BitVec.ofNat 64 i).toNat < x.F.toNat + 240) := by
  intro i hi
  have := N.pB; have := N.pN; have hps := hx.padStk N.padPos; have := hx.padN
  have hsk := stk_toNat hx; have hF := F_toNat hx; have := hx.fS
  unfold Apart at hps
  have e2 : (x.P s + BitVec.ofNat 64 i).toNat = (x.P s).toNat + i := toNat_add_ofNat_of (by omega)
  rw [e2]; omega

/-- What the slot writes, in `Fr` or slot `s`'s block. -/
theorem slot_writes (hx : PadOk x) {s : Nat} {p : BitVec 64}
    (hp : (x.F.toNat ≤ p.toNat ∧ p.toNat < x.F.toNat + 24 ∨
      x.F.toNat + 168 ≤ p.toNat ∧ p.toNat < x.F.toNat + 240) ∨
      InRange (x.D s) (x.h s + x.B s) p ∨ InRange (x.F - BitVec.ofNat 64 x.S) x.S p) :
    InRange (x.D s) (x.h s + x.B s) p ∨ x.Fr p := by
  have hsc := scratch_toNat hx; have hF := F_toNat hx; have := hx.fS; have := hx.fN
  rcases hp with hp | hp | hp
  · right; unfold PadCtx.Fr; omega
  · left; exact hp
  · right
    rw [inRange_iff (by omega), hsc] at hp
    unfold PadCtx.Fr; omega

/-- The head's words miss the walk's writes at directive `792`. -/
theorem heads_miss (hx : PadOk x) {w : Nat × BitVec 64} (hw : w ∈ x.heads) {i : Nat} (hi : i < 8) :
    ¬ (x.F.toNat ≤ (x.F + BitVec.ofNat 64 (w.1 + i)).toNat ∧
      (x.F + BitVec.ofNat 64 (w.1 + i)).toNat < x.F.toNat + 24 ∨
      x.F.toNat + 168 ≤ (x.F + BitVec.ofNat 64 (w.1 + i)).toNat ∧
      (x.F + BitVec.ofNat 64 (w.1 + i)).toNat < x.F.toNat + 240) := by
  have := heads_off w hw
  rw [frame_toNat hx (o := w.1 + i) (by omega)]
  omega

/-- **At the loop's exit** (directive `828`), from directive `792` at `d`: the first `h + B`
bytes of slot `s`'s block copied; R13 `h`, R12 `4096 - h`, RBX `B`; the frame's words `8` and `16`
the source and the destination, those at `168`, `200`, `232` the head's R14, `s + 1` and RCX. -/
public structure Mid (x : PadCtx) (s : Nat) (d d4 : MachineData) : Prop where
  copied : Copied d.dmem d4.dmem (x.D s) (x.P s) (x.h s + x.B s)
  same : SameOutside d.dmem d4.dmem (fun p ↦ InRange (x.D s) (x.h s + x.B s) p ∨ x.Fr p)
  kept : Kept d.dmem d4.dmem
  rsp : rspOf d4 = x.f
  rbp : reg d4 .rbp = reg d .rbp
  df : d4.df = false
  r13 : reg d4 .r13 = BitVec.ofNat 64 (x.h s)
  r12 : reg d4 .r12 = 4096#64 - BitVec.ofNat 64 (x.h s)
  rbx : reg d4 .rbx = BitVec.ofNat 64 (x.B s)
  w8 : WordAt d4.dmem (x.F + BitVec.ofNat 64 8) 8 (x.P s).toNat
  w16 : WordAt d4.dmem (x.F + BitVec.ofNat 64 16) 8 (x.D s).toNat
  w168 : WordAt d4.dmem (x.F + BitVec.ofNat 64 168) 8 (x.D s + 63#64).toNat
  w200 : WordAt d4.dmem (x.F + BitVec.ofNat 64 200) 8 (BitVec.ofNat 64 s + 1#64).toNat
  w232 : WordAt d4.dmem (x.F + BitVec.ofNat 64 232) 8 (x.P s - x.D s).toNat
  words : ∀ w ∈ x.heads, WordAt d4.dmem (x.F + BitVec.ofNat 64 w.1) 8 w.2.toNat

end

/-! ## The copy's tail and the next slot -/

public section
variable [Kraken.Labels] {x : PadCtx}

/-- The tail's bytes. -/
@[expose] public def PadCtx.tl (x : PadCtx) (s : Nat) : Nat := (4096 - x.h s) % 64

/-- The ghosts at the loop's exit. -/
@[expose] public def xVars (x : PadCtx) (s : Nat) : Nat → BitVec 64 :=
  vf [(42, BitVec.ofNat 64 (x.h s)), (43, 4096#64 - BitVec.ofNat 64 (x.h s)),
    (61, BitVec.ofNat 64 (x.B s))]

/-- What the tail writes: its bytes, `memcpy`'s scratch and the return slot. -/
@[expose] public def W2 (x : PadCtx) (s : Nat) (p : BitVec 64) : Prop :=
  InRange (x.D s + BitVec.ofNat 64 (x.h s + x.B s)) (x.tl s) p ∨
    x.F.toNat - x.S ≤ p.toNat ∧ p.toNat < x.F.toNat + 8

omit [Kraken.Labels] in
theorem tl_add {s : Nat} (N : SlotNums x s) : x.h s + x.B s + x.tl s = 4096 := N.hB

omit [Kraken.Labels] in
theorem tl_lt (s : Nat) : x.tl s < 64 := Nat.mod_lt _ (by decide)

/-- Slot `s`'s block and padding lanes miss `Fr`. -/
theorem slot_Fr (hx : PadOk x) {s : Nat} (N : SlotNums x s) :
    ∀ i < 4096, ¬ x.Fr (x.D s + BitVec.ofNat 64 i) ∧ ¬ x.Fr (x.P s + BitVec.ofNat 64 i) := by
  intro i hi
  have := N.dB; have := N.dC; have := N.pB; have := N.pN
  have hcs := hx.colStk N.slotPos; have hps := hx.padStk N.padPos; have := hx.colN; have := hx.padN
  have hsk := stk_toNat hx; have hF := F_toNat hx; have := hx.fS
  unfold Apart at hcs hps
  have e1 : (x.D s + BitVec.ofNat 64 i).toNat = (x.D s).toNat + i := toNat_add_ofNat_of (by omega)
  have e2 : (x.P s + BitVec.ofNat 64 i).toNat = (x.P s).toNat + i := toNat_add_ofNat_of (by omega)
  unfold PadCtx.Fr
  rw [e1, e2]
  omega

/-- The tail's writes are the slot's. -/
theorem W2_sub (hx : PadOk x) {s : Nat} {p : BitVec 64} (hp : W2 x s p) :
    InRange (x.D s + BitVec.ofNat 64 (x.h s + x.B s)) (x.tl s) p ∨ x.Fr p := by
  rcases hp with hp | hp
  · exact .inl hp
  · right; unfold PadCtx.Fr; have := F_toNat hx; omega

/-- The frame's words from offset `8` miss the tail's writes. -/
theorem W2_frame (hx : PadOk x) {s : Nat} (N : SlotNums x s) {o : Nat} (h8 : 8 ≤ o) (ho : o < 1320) :
    ¬ W2 x s (x.F + BitVec.ofNat 64 o) := by
  have := slot_inCol N; have := tl_add N; have := N.dC; have := N.dB
  have hfo := frame_toNat hx ho
  rintro (h | h)
  · by_cases h0 : x.tl s = 0
    · rw [h0] at h; unfold InRange at h; omega
    have hD : (x.D s + BitVec.ofNat 64 (x.h s + x.B s)).toNat = (x.D s).toNat + (x.h s + x.B s) :=
      toNat_add_ofNat_of (by have := hx.colN; omega)
    refine notCol hx (X := x.D s + BitVec.ofNat 64 (x.h s + x.B s)) (len := x.tl s) (by omega)
      (by omega) (frame_inStk hx ho) h
  · omega

/-- The GOT slot misses the slot's writes. -/
theorem got_miss (hx : PadOk x) {s : Nat} (N : SlotNums x s) :
    ∀ i < 8, ¬ (InRange (x.D s) 4096 (gotAddr "memcpy" + BitVec.ofNat 64 i) ∨
      x.Fr (gotAddr "memcpy" + BitVec.ofNat 64 i)) := by
  intro i hi
  have := N.dB; have := N.dC
  have hgc := hx.gotCol; have hgs := hx.gotStk; have hgn := hx.gotN; have := hx.colN
  have hsk := stk_toNat hx; have hF := F_toNat hx; have := hx.fS; have := hx.fN
  unfold Apart at hgc hgs; unfold NoWrap at hgn
  have e : (gotAddr "memcpy" + BitVec.ofNat 64 i).toNat = (gotAddr "memcpy").toNat + i :=
    toNat_add_ofNat_of (by omega)
  rintro (h | h)
  · rw [inRange_iff (by omega), e] at h; omega
  · unfold PadCtx.Fr at h; rw [e] at h; omega

/-- The head's words miss the slot's writes. -/
theorem heads_miss2 (hx : PadOk x) {s : Nat} (N : SlotNums x s) {w : Nat × BitVec 64} (hw : w ∈ x.heads)
    {i : Nat} (hi : i < 8) :
    ¬ (InRange (x.D s) 4096 (x.F + BitVec.ofNat 64 (w.1 + i)) ∨ x.Fr (x.F + BitVec.ofNat 64 (w.1 + i))) := by
  have := heads_off w hw
  have hl : w.1 + i < 1320 := by omega
  have := frame_toNat hx hl
  rintro (h | h)
  · exact notCol hx N.dC N.dB (frame_inStk hx hl) h
  · unfold PadCtx.Fr at h; have := hx.fS; have := F_toNat hx; omega

omit [Kraken.Labels] in
theorem inRange_le {a p : BitVec 64} {n n' : Nat} (h : InRange a n p) (hn : n ≤ n') : InRange a n' p := by
  unfold InRange at *; omega

/-- The tail's destination `D'` and source `P'`: where they are. -/
theorem tail_geo (hx : PadOk x) {s : Nat} (N : SlotNums x s) :
    let D' := x.D s + BitVec.ofNat 64 (x.h s + x.B s)
    let P' := x.P s + BitVec.ofNat 64 (x.h s + x.B s)
    NoWrap D' (x.tl s) ∧ NoWrap P' (x.tl s) ∧ Apart D' (x.tl s) P' (x.tl s) ∧
      Apart D' (x.tl s) x.F 8 ∧
      (∀ i < x.tl s, ¬ InRange (x.F - BitVec.ofNat 64 x.S) x.S (D' + BitVec.ofNat 64 i)) ∧
      (∀ i < x.tl s, ¬ (x.F.toNat ≤ (P' + BitVec.ofNat 64 i).toNat ∧
        (P' + BitVec.ofNat 64 i).toNat < x.F.toNat + 8)) ∧
      (∀ p, InRange D' (x.tl s) p → InRange (x.D s) 4096 p) := by
  intro D' P'
  have := N.dB; have := N.dC; have := N.pB; have := N.pN; have hab := tl_add N
  have hcs := hx.colStk N.slotPos; have hps := hx.padStk N.padPos; have := hx.colN; have := hx.padN
  have hcp := hx.colPad
  have hsk := stk_toNat hx; have hsc := scratch_toNat hx; have hF := F_toNat hx; have := hx.fS
  have := hx.fN
  unfold Apart at hcs hps hcp
  have hl : x.h s + x.B s < 2 ^ 64 := by omega
  have eD : D'.toNat = ((x.D s).toNat + (x.h s + x.B s)) % 2 ^ 64 := by
    show (x.D s + _).toNat = _; rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := x.h s + x.B s) hl]
  have eP : P'.toNat = ((x.P s).toNat + (x.h s + x.B s)) % 2 ^ 64 := by
    show (x.P s + _).toNat = _; rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := x.h s + x.B s) hl]
  by_cases h0 : x.tl s = 0
  · rw [h0]
    refine ⟨by unfold NoWrap; omega, by unfold NoWrap; omega, by unfold Apart; omega, ?_,
      fun i hi ↦ absurd hi (Nat.not_lt_zero _), fun i hi ↦ absurd hi (Nat.not_lt_zero _),
      fun p hp ↦ by unfold InRange at hp; omega⟩
    unfold Apart; omega
  have eD' : D'.toNat = (x.D s).toNat + (x.h s + x.B s) := by rw [eD]; omega
  have eP' : P'.toNat = (x.P s).toNat + (x.h s + x.B s) := by rw [eP]; omega
  refine ⟨by unfold NoWrap; omega, by unfold NoWrap; omega, by unfold Apart; omega,
    by unfold Apart; omega, fun i hi ↦ ?_, fun i hi ↦ ?_, fun p hp ↦ ?_⟩
  · have e : (D' + BitVec.ofNat 64 i).toNat = D'.toNat + i := toNat_add_ofNat_of (by omega)
    exact not_inRange (by omega) (by rw [e]; omega)
  · have e : (P' + BitVec.ofNat 64 i).toNat = P'.toNat + i := toNat_add_ofNat_of (by omega)
    rw [e]; omega
  · rw [inRange_iff (by omega)] at hp ⊢; omega

theorem slot_noWrap4096 (hx : PadOk x) {s : Nat} (N : SlotNums x s) :
    NoWrap (x.D s) 4096 ∧ NoWrap (x.P s) 4096 ∧ Apart (x.D s) 4096 (x.P s) 4096 := by
  have := N.dB; have := N.dC; have := N.pB; have := N.pN; have := hx.colPad
  have := hx.padN; have := hx.colN
  unfold Apart at *; unfold NoWrap; omega

omit [Kraken.Labels] in
/-- Slot `s`'s padding lanes from offset `o` are mapped. -/
theorem P_mapped {s : Nat} (N : SlotNums x s) {dd : DataMem} (h : Mapped dd x.pad (8 * x.padLen))
    {o n' : Nat} (hle : o + n' ≤ 4096) : Mapped dd (x.P s + BitVec.ofNat 64 o) n' := by
  have h1 := N.pN; have h2 := N.pB
  unfold PadCtx.P
  rw [add_ofNat_add]
  exact h.shift (by omega)

omit [Kraken.Labels] in
/-- `s + 1` as the code compares it with the slot count. -/
theorem succ_beq {s n : Nat} (hs : s < n) (hn : n < 2 ^ 64) :
    (BitVec.ofNat 64 s + 1#64 == BitVec.ofNat 64 n) = decide (s + 1 = n) := by
  rw [show BitVec.ofNat 64 s + 1#64 = BitVec.ofNat 64 (s + 1) by rw [BitVec.ofNat_add]]
  by_cases h : s + 1 = n
  · subst h; simp
  · simp only [h, decide_false, beq_eq_false_iff_ne, ne_eq]
    intro he
    have := congrArg BitVec.toNat he
    rw [toNat_ofNat_lt (by omega), toNat_ofNat_lt hn] at this
    exact h this

/-- The stack at RSP `F`. -/
theorem stack_F (hx : PadOk x) {m : MachineData} (hr : rspOf m = x.F)
    (hstk : Mapped m.dmem (x.f - BitVec.ofNat 64 (x.S + 8)) (x.S + 8 + 1312)) :
    StackOk m 0 ∧ StackOk m x.S := by
  have hF := F_toNat hx; have := hx.fS; have := hx.fN
  refine ⟨⟨Nat.zero_le _, by rw [hr]; omega, fun i hi ↦ ?_⟩, ⟨by rw [hr]; omega, by rw [hr]; omega, ?_⟩⟩
  · rw [hr, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.sub_zero]
    exact frame_mapped hx hstk i (by omega)
  · rw [hr, scratch_eq]
    exact fun i hi ↦ hstk i (by omega)

omit [Kraken.Labels] in
/-- The next slot's places. -/
theorem D_succ (s : Nat) : x.D (s + 1) = x.D s + BitVec.ofNat 64 (8 * x.n) := by
  unfold PadCtx.D
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  congr 2
  ring

omit [Kraken.Labels] in
theorem P_succ (s : Nat) : x.P (s + 1) = x.P s + 4096#64 := by
  unfold PadCtx.P
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  congr 2

end

public section
variable [Host] {k : Nat} {x : PadCtx}

theorem slot_copy1 (hp : Placed code k) (hmc : MemcpySpec x.S) (hx : PadOk x) {s : Nat}
    {d : MachineData} (h : SlotHead x s d) (hrdi : reg d .rdi = BitVec.ofNat 64 (512 * s))
    (hpad : 512 * (s + 1) ≤ x.padLen) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = Host.addrOf (k + padLoopOut) ∧ Mid x s d st.data)
      ⟨d, Host.addrOf (k + 792)⟩ := by
  have N := slotNums hx h.slot hpad
  have hwf := rGot_wf (t := h2T) (vars := h2Vars x s) (ret := (Host.addrOf (k + 815)).toBitVec) hx
    h.stk h.got rfl
  refine walk_then hp wH2 hwf ⟨rfl, trivial⟩ rfl (h2_match h hrdi) ⟨fun st1 hl ↦ ?_, trivial⟩
  obtain ⟨hm, -, hpc⟩ := hl
  obtain ⟨L1, L2, L3, L4, L5, L6, L7, L8, L9, L10, L11, L12, L13, L14, L15, L16⟩ := wH2_leaf
  have hF := F_toNat hx; have := hx.fN; have := hx.fS; have := hx.colN; have := hx.padN
  have hsk := stk_toNat hx
  -- The leaf's values.
  have e72 := head_load h (t := h2T) (vars := h2Vars x s) (ret := (Host.addrOf (k + 815)).toBitVec)
    (o := 72) (v := x.col + BitVec.ofNat 64 (4096 * x.t)) (by simp [PadCtx.heads])
  have e40 := head_load h (t := h2T) (vars := h2Vars x s) (ret := (Host.addrOf (k + 815)).toBitVec)
    (o := 40) (v := BitVec.ofNat 64 x.n) (by simp [PadCtx.heads])
  have e32 := head_load h (t := h2T) (vars := h2Vars x s) (ret := (Host.addrOf (k + 815)).toBitVec)
    (o := 32) (v := x.pad) (by simp [PadCtx.heads])
  set env := h2T.env d (rGot x) (h2Vars x s) (Host.addrOf (k + 815)).toBitVec with henv
  have v30 : env.vars 30 = BitVec.ofNat 64 s := rfl
  have v31 : env.vars 31 = x.D s + 63#64 := rfl
  have v32 : env.vars 32 = x.P s - x.D s := rfl
  have v33 : env.vars 33 = BitVec.ofNat 64 (512 * s) := rfl
  have hd : dE.eval env = x.D s := by
    simp only [dE, Sym.eval, BinOp.apply, low_W64, ext_W64, e72, e40, v30]
    unfold PadCtx.D
    rw [show 8 * (s * x.n + 512 * x.t) = 4096 * x.t + s * x.n * 8 by ring, BitVec.ofNat_add,
      BitVec.ofNat_mul (s * x.n), BitVec.ofNat_mul s]
    ring
  have hpe : pE.eval env = x.P s := by
    simp only [pE, Sym.eval, BinOp.apply, low_W64, ext_W64, e32, v33]
    unfold PadCtx.P
    rw [show 4096 * s = 512 * s * 8 by ring, BitVec.ofNat_mul (512 * s)]
  have hD63 : (x.D s).toNat + 63 < 2 ^ 64 := by have := N.dB; omega
  have hal := align_eq hD63
  have hh : hE.eval env = BitVec.ofNat 64 (x.h s) := by
    simp only [hE, Sym.eval, BinOp.apply, low_W64, ext_W64]
    rw [hd, hal]
    unfold PadCtx.h
    ring
  have ha : aE.eval env = x.D s + BitVec.ofNat 64 (x.h s) := by
    simp only [aE, Sym.eval, BinOp.apply, low_W64, ext_W64, v31]
    rw [BitVec.add_comm (x.D s), show (63#64 : BitVec 64) = BitVec.ofNat 64 63 from rfl, hal]
    rfl
  have h4096 : (4096#64 - BitVec.ofNat 64 (x.h s)).toNat = 4096 - x.h s := by
    have := N.hlt
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by simp; omega)),
      toNat_ofNat_lt (a := x.h s) (by omega)]
    rfl
  have hb : (Sym.bin .and .W32 (.un .trunc .W32 (.bin .sub .W64 (.lit 4096) hE)) (.lit m64)).eval env =
      BitVec.ofNat 64 (x.B s) := by
    simp only [Sym.eval]
    rw [show BinOp.apply .sub .W64 (BitVec.ofNat 64 4096) (hE.eval env) =
      4096#64 - BitVec.ofNat 64 (x.h s) by simp only [BinOp.apply, low_W64, ext_W64, hh],
      bound32 (r := 4096#64 - BitVec.ofNat 64 (x.h s)) (by rw [h4096]; omega), h4096,
      show 4096 - x.h s - (4096 - x.h s) % 64 = x.B s by unfold PadCtx.B; omega]
  -- The state at `memcpy`'s entry.
  have r1 : ∀ {r : Reg64} {e : Sym}, wH2.S0.reg r = some e → reg st1.data r = e.eval env :=
    fun he ↦ hm.regs _ _ he
  have hrsp1 : rspOf st1.data = x.F := (r1 L1).trans (by show x.F + BitVec.ofInt 64 0 = x.F; simp)
  have hk1 : Kept d.dmem st1.data.dmem := hm.kept_ro hwf
  have hs01 := hm.sameOutside_within hwf L11
  have hrdi1 : reg st1.data .rdi = x.D s := (r1 L3).trans hd
  have hrsi1 : reg st1.data .rsi = x.P s := (r1 L4).trans hpe
  have hlen : (reg st1.data .rdx).toNat = x.h s := by
    rw [r1 L5, hh, toNat_ofNat_lt (by have := N.hlt; omega)]
  have s01 : SameOutside d.dmem st1.data.dmem (fun a ↦ x.F.toNat ≤ a.toNat ∧ a.toNat < x.F.toNat + 24 ∨
      x.F.toNat + 168 ≤ a.toNat ∧ a.toNat < x.F.toNat + 240) := hs01.mono fun a ha ↦ by
    obtain ⟨q, hq, h1, h2⟩ := within_frame (x := x) rfl (by simp) ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> simp only at h1 h2 <;> omega
  have hdN := N.dN; have hdB := N.dB; have hpN := N.pN; have hpB := N.pB; have hhl := N.hlt
  have hcp := hx.colPad; have hcs := hx.colStk N.slotPos
  unfold Apart at hcp hcs
  have hDmap : ∀ {dd : DataMem}, Kept d.dmem dd → ∀ {o n' : Nat}, 8 * (s * x.n + 512 * x.t) + o + n' ≤
      8 * (x.slots * x.n) → Mapped dd (x.D s + BitVec.ofNat 64 o) n' := fun hk o n' hle ↦ by
    unfold PadCtx.D; rw [add_ofNat_add]; exact (h.colMap.shift (by omega)).of_kept hk
  have hPmap : ∀ {dd : DataMem}, Kept d.dmem dd → ∀ {o n' : Nat}, 4096 * s + o + n' ≤ 8 * x.padLen →
      Mapped dd (x.P s + BitVec.ofNat 64 o) n' := fun hk o n' hle ↦ by
    unfold PadCtx.P; rw [add_ofNat_add]; exact (h.padMap.shift (by omega)).of_kept hk
  have hFm1 : Mapped st1.data.dmem x.F 1320 := (frame_mapped hx h.stk).of_kept hk1
  have hpre : MemcpyPre st1.data := by
    show StackOk st1.data 0 ∧ Mapped st1.data.dmem (reg st1.data .rdi) (reg st1.data .rdx).toNat ∧
      Mapped st1.data.dmem (reg st1.data .rsi) (reg st1.data .rdx).toNat ∧
      NoWrap (reg st1.data .rdi) (reg st1.data .rdx).toNat ∧
      NoWrap (reg st1.data .rsi) (reg st1.data .rdx).toNat ∧
      Apart (reg st1.data .rdi) (reg st1.data .rdx).toNat (reg st1.data .rsi) (reg st1.data .rdx).toNat ∧
      Apart (reg st1.data .rdi) (reg st1.data .rdx).toNat (rspOf st1.data) 8
    have hst0 : StackOk st1.data 0 := by
      refine ⟨Nat.zero_le _, by rw [hrsp1]; omega, fun i hi ↦ ?_⟩
      rw [hrsp1, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.sub_zero]; exact hFm1 i (by omega)
    rw [hrdi1, hrsi1, hlen, hrsp1]
    refine ⟨hst0, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa using hDmap hk1 (o := 0) (n' := x.h s) (by omega)
    · simpa using hPmap hk1 (o := 0) (n' := x.h s) (by omega)
    · unfold NoWrap; omega
    · unfold NoWrap; omega
    · unfold Apart; omega
    · unfold Apart; omega
  have hstk1 : StackOk st1.data x.S := by
    refine ⟨by rw [hrsp1]; omega, by rw [hrsp1]; omega, ?_⟩
    rw [hrsp1, scratch_eq]
    exact fun i hi ↦ hk1 _ (h.stk i (by omega))
  refine call_leaf hpc hmc ⟨hpre, hstk1, hm.df.trans h.df⟩ fun st2 hpc2 hrsp2 ⟨hut, hdf2⟩ ↦ ?_
  obtain ⟨c12, s12, k12, sv12⟩ := Copied.of_memcpy hut
    (by rw [hrsi1, hlen]; simpa using hPmap hk1 (o := 0) (n' := x.h s) (by omega))
    (fun i hi ↦ by
      rw [hlen] at hi
      rw [hrdi1]
      show ¬ InRange (rspOf st1.data - BitVec.ofNat 64 x.S) x.S _
      rw [hrsp1]
      have hdi : (x.D s + BitVec.ofNat 64 i).toNat = (x.D s).toNat + i := toNat_add_ofNat_of (by omega)
      have := scratch_toNat hx
      exact not_inRange (by omega) (by rw [hdi]; omega))
  rw [hrdi1, hrsi1, hlen] at c12
  rw [hrdi1, hlen] at s12
  simp only [ProverAsm.Runtime.scratch, hrsp1] at s12
  -- Directive 815: the template of `memcpy`'s return.
  have hk2 : Kept d.dmem st2.data.dmem := hk1.trans k12
  have hrsp2' : rspOf st2.data = x.F + 8#64 := by rw [hrsp2, hrsp1]
  have hA : x.D s + BitVec.ofNat 64 (x.h s) = aE.eval env := ha.symm
  have hr14 : reg st2.data .r14 = x.D s + BitVec.ofNat 64 (x.h s) := (sv12 .r14 rfl).trans ((r1 L8).trans ha)
  have hr15 : reg st2.data .r15 = x.P s + BitVec.ofNat 64 (x.h s) := by
    rw [sv12 .r15 rfl, r1 L9]
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, v32, ha]
    ring
  have hr13 : reg st2.data .r13 = BitVec.ofNat 64 (x.h s) := (sv12 .r13 rfl).trans ((r1 L6).trans hh)
  have hr12 : reg st2.data .r12 = 4096#64 - BitVec.ofNat 64 (x.h s) := by
    rw [sv12 .r12 rfl, r1 L7]
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, hh]
  have hrbx : reg st2.data .rbx = BitVec.ofNat 64 (x.B s) := (sv12 .rbx rfl).trans ((r1 L10).trans hb)
  have hrbp : reg st2.data .rbp = reg d .rbp := (sv12 .rbp rfl).trans (r1 L2)
  have hwf2 := rF_wf hx (d := st2.data) (fun i hi ↦ hk2 _ (h.stk i hi)) (t := m1T) (vars := m1Vars x s)
    (ret := 0)
  have hm2 : Match (m1T.env st2.data (rF x) (m1Vars x s) 0) m1T.S st2.data := by
    refine Tpl.match_of (by simp [RegionsOk, rF, m1T]) (fun p hp ↦ ?_) (fun p hp ↦ by simp [m1T] at hp)
      (fun p hp ↦ by simp [m1T] at hp) (fun p hp ↦ by simp [m1T] at hp) (fun w hw ↦ by simp [m1T] at hw)
      (fun p hp ↦ by simp [m1T] at hp)
    simp only [m1T, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hrsp2'.trans rsp_evalF.symm
    · exact hr14
    · exact hr15
    · exact hr13
    · exact hr12
    · exact hrbx
  refine walk_then hp wM1 hwf2 ⟨trivial, trivial⟩ hpc2 hm2 ⟨fun st3 hl ↦ ?_, trivial⟩
  obtain ⟨hm3, -, hpc3⟩ := hl
  obtain ⟨M0, M1, M2, M3, M4, M5, M6, M7, M8⟩ := wM1_leaf
  have hmem3 : st3.data.dmem = st2.data.dmem := hm3.dmem_eq_ro hwf2 M0
  have hk3 : Kept d.dmem st3.data.dmem := hmem3 ▸ hk2
  -- The loop.
  have hdh : (x.D s + BitVec.ofNat 64 (x.h s)).toNat = (x.D s).toNat + x.h s := toNat_add_ofNat_of (by omega)
  have hph : (x.P s + BitVec.ofNat 64 (x.h s)).toNat = (x.P s).toNat + x.h s := toNat_add_ofNat_of (by omega)
  have hB := N.hB; have hBm := N.hBmod
  have hlok : LOk (x.D s + BitVec.ofNat 64 (x.h s)) (x.P s + BitVec.ofNat 64 (x.h s)) (x.B s) :=
    ⟨by rw [hdh]; exact N.hmod, hBm, by unfold NoWrap; omega, by unfold NoWrap; omega,
      by unfold Apart; omega, by omega⟩
  have hhead : LHead (x.D s + BitVec.ofNat 64 (x.h s)) (x.P s + BitVec.ofNat 64 (x.h s)) (x.B s) 0
      st3.data :=
    ⟨hm3.regs _ _ M4, hm3.regs _ _ M3, hm3.regs _ _ M5, hm3.regs _ _ M6, rfl,
      hDmap hk3 (o := x.h s) (n' := x.B s) (by omega),
      hPmap hk3 (o := x.h s) (n' := x.B s) (by omega)⟩
  obtain ⟨d3, pc3⟩ := st3
  simp only [Stop.Ok] at hpc3
  subst hpc3
  refine (padLoop_spec hp hlok N.Bpos hhead).mono fun st4 ⟨hpc4, c34, s34, k34, kp34⟩ ↦ ⟨hpc4, ?_⟩
  -- The two copies joined.
  obtain ⟨nwD, nwP, apDP⟩ := slot_noWrap hx N
  rw [hmem3] at c34 s34
  obtain ⟨c14, s14⟩ := Copied.joinW c12 s12 c34 (s34.mono fun _ h ↦ .inl h) nwD nwP apDP
    (slot_scratch hx N)
  have c04 := Copied.pre s01 c14 (slot_src_frame hx N (by have := N.hB; omega))
  have keep14 : ∀ {o v : Nat}, o + 8 ≤ 1320 → WordAt st1.data.dmem (x.F + BitVec.ofNat 64 o) 8 v →
      WordAt st4.data.dmem (x.F + BitVec.ofNat 64 o) 8 v := fun ho hw ↦
    wordAt_keep hw s14 fun i hi ↦ frame_off hx N.dC (slot_inCol N)
      (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi _) ho)
  have wr : ∀ {o : Nat} {v : Sym}, o + 8 ≤ 1320 → (∀ i < 8, findWrite 0 (o + i) wH2.S0.mem = some (v, i)) →
      WordAt st4.data.dmem (x.F + BitVec.ofNat 64 o) 8 (v.eval env).toNat := fun ho hw ↦
    keep14 ho (wordAt_of_write hm (b := x.F) (sz := 1320) rfl ho hw)
  have hreg4 : ∀ r, r ≠ .rax → r ≠ .rcx → reg st4.data r = reg d3 r := fun r h1 h2 ↦ kp34.1 r h1 h2
  refine ⟨c04, (s01.trans s14).mono fun p hp ↦ slot_writes hx hp, hk3.trans k34, ?_, ?_, ?_, ?_,
    ?_, ?_, by rw [← hpe]; exact wr (by decide) L12, by rw [← hd]; exact wr (by decide) L13,
    by rw [← v31]; exact wr (by decide) L14, ?_, by rw [← v32]; exact wr (by decide) L16,
    fun w hw ↦ keep14 (Nat.le_trans (heads_off w hw).2 (by decide))
      (wordAt_keep (h.words w hw) s01 fun i hi ↦ heads_miss hx hw hi)⟩
  · exact (hreg4 .rsp (by decide) (by decide)).trans ((hm3.regs _ _ M1).trans (by rw [rsp_evalF, F_add_8]))
  · exact (hreg4 .rbp (by decide) (by decide)).trans ((hm3.regs _ _ M2).trans hrbp)
  · rw [kp34.2, hm3.df]; exact hdf2
  · exact (hreg4 .r13 (by decide) (by decide)).trans (hm3.regs _ _ M7)
  · refine (hreg4 .r12 (by decide) (by decide)).trans ((hm3.regs _ _ M8).trans ?_)
    show m1Vars x s 43 = _
    simp only [m1Vars, vf, List.lookup, Nat.reduceBEq, Option.getD_some]
  · exact (hreg4 .rbx (by decide) (by decide)).trans (hm3.regs _ _ M6)
  · have := wr (o := 200) (by decide) L15
    simpa only [Sym.eval, BinOp.apply, low_W64, ext_W64, v30] using this

/-- **A slot's tail**: from the loop's exit, `memcpy` of the tail, then the slot loop's head for
`s + 1`, or the task's end after the last slot. -/
theorem slot_tail (hp : Placed code k) (hmc : MemcpySpec x.S) (hx : PadOk x) {s : Nat}
    {d d4 : MachineData} (h : SlotHead x s d) (hpad : 512 * (s + 1) ≤ x.padLen) (M : Mid x s d d4) :
    Eventually (step1 Host.exe) (fun st ↦ SlotStep x s d st.data ∧
      ((s + 1 < x.slots ∧ st.pc = Host.addrOf (k + slotAt) ∧ SlotHead x (s + 1) st.data) ∨
        (s + 1 = x.slots ∧ st.pc = Host.addrOf (k + taskEnd))))
      ⟨d4, Host.addrOf (k + padLoopOut)⟩ := by
  have N := slotNums hx h.slot hpad
  obtain ⟨nwD', nwP', apDP', apDF, scD', retP', subD'⟩ := tail_geo hx N
  obtain ⟨nw4D, nw4P, ap4⟩ := slot_noWrap4096 hx N
  have hab := tl_add N
  have hsame4 : SameOutside d.dmem d4.dmem (fun p ↦ InRange (x.D s) 4096 p ∨ x.Fr p) :=
    M.same.mono fun p hp ↦ hp.imp_left fun h' ↦ inRange_le h' (by omega)
  have got4 : BytesAt d4.dmem (gotAddr "memcpy")
      (Int.toBytes 8 (Kraken.Labels.label! "memcpy").toBitVec.toInt) :=
    fun i hi ↦ (hsame4 _ (got_miss hx N i (by simpa [Int.toBytes_length] using hi))).trans (h.got i hi)
  have stk4 := fun i hi ↦ M.kept _ (h.stk i hi)
  set env := xT.env d4 (rGot x) (xVars x s) (Host.addrOf (k + 837)).toBitVec with henv
  have hwf : env.WFRo := rGot_wf hx stk4 got4 rfl
  have v42 : env.vars 42 = BitVec.ofNat 64 (x.h s) := by
    show xVars x s 42 = _; simp only [xVars, vf, List.lookup, Nat.reduceBEq, Option.getD_some]
  have v43 : env.vars 43 = 4096#64 - BitVec.ofNat 64 (x.h s) := by
    show xVars x s 43 = _; simp only [xVars, vf, List.lookup, Nat.reduceBEq, Option.getD_some]
  have v61 : env.vars 61 = BitVec.ofNat 64 (x.B s) := by
    show xVars x s 61 = _; simp only [xVars, vf, List.lookup, Nat.reduceBEq, Option.getD_some]
  have hm4 : Match env xT.S d4 := by
    refine Tpl.match_of (by simp [RegionsOk, rGot, xT]) (fun p hp ↦ ?_) (fun p hp ↦ by simp [xT] at hp)
      (fun p hp ↦ by simp [xT] at hp) (fun p hp ↦ ?_) (fun w hw i hi ↦ ?_) (fun p hp ↦ by simp [xT] at hp)
    · simp only [xT, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · exact M.rsp.trans (by rw [rsp_eval, F_add_8])
      · exact M.r13.trans v42.symm
      · exact M.r12.trans v43.symm
      · exact M.rbx.trans v61.symm
    · simp only [xT, List.mem_singleton] at hp
      subst hp
      exact got_alias
    · simp only [xT, List.mem_singleton] at hw
      subst hw
      exact got_known got4 hi
  refine walk_then hp wX hwf ⟨rfl, trivial⟩ rfl hm4 ⟨fun st5 hl ↦ ?_, trivial⟩
  obtain ⟨hm5, -, hpc5⟩ := hl
  obtain ⟨X1, X2, X3, X4, X5, X6⟩ := wX_leaf
  have e16 : env.load 0 16 8 = x.D s := load_of_wordAt (by rw [base0, mem0_env]; exact M.w16)
  have e8 : env.load 0 8 8 = x.P s := load_of_wordAt (by rw [base0, mem0_env]; exact M.w8)
  have hbh : bhE.eval env = BitVec.ofNat 64 (x.h s + x.B s) := by
    show BinOp.apply .or .W64 (env.vars 61) (env.vars 42) = _
    rw [v61, v42]
    simp only [BinOp.apply, low_W64, ext_W64]
    exact or_add N.hBmod (by have := nw4D; unfold NoWrap at this; have := N.hB; omega) N.hlt
  have hrdi5 : reg st5.data .rdi = x.D s + BitVec.ofNat 64 (x.h s + x.B s) := by
    refine (hm5.regs _ _ X3).trans ?_
    show BinOp.apply .add .W64 (bhE.eval env) (env.load 0 16 8) = _
    rw [hbh, e16]; simp only [BinOp.apply, low_W64, ext_W64]; exact BitVec.add_comm _ _
  have hrsi5 : reg st5.data .rsi = x.P s + BitVec.ofNat 64 (x.h s + x.B s) := by
    refine (hm5.regs _ _ X4).trans ?_
    show BinOp.apply .add .W64 (bhE.eval env) (env.load 0 8 8) = _
    rw [hbh, e8]; simp only [BinOp.apply, low_W64, ext_W64]; exact BitVec.add_comm _ _
  have h4096 : (4096#64 - BitVec.ofNat 64 (x.h s)).toNat = 4096 - x.h s := by
    have := N.hlt
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by simp; omega)),
      toNat_ofNat_lt (a := x.h s) (by omega)]
    rfl
  have hrdx5 : (reg st5.data .rdx).toNat = x.tl s := by
    show (st5.data.regs.get64 .rdx).toNat = _
    rw [hm5.regs _ _ X5]
    show (BinOp.apply .and .W32 (env.vars 43) (BitVec.ofNat 64 63)).toNat = _
    rw [v43, tail32 (r := 4096#64 - BitVec.ofNat 64 (x.h s)) (by rw [h4096]; omega), h4096,
      toNat_ofNat_lt (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide))]
    rfl
  have hrsp5 : rspOf st5.data = x.F := (hm5.regs _ _ X1).trans (by
    show x.F + BitVec.ofInt 64 0 = x.F; simp)
  have k45 : Kept d4.dmem st5.data.dmem := hm5.kept_ro hwf
  have s45 : SameOutside d4.dmem st5.data.dmem (fun a ↦ x.F.toNat ≤ a.toNat ∧ a.toNat < x.F.toNat + 8) :=
    (hm5.sameOutside_within hwf X6).mono fun a ha ↦ by
      obtain ⟨q, hq, h1, h2⟩ := within_frame (x := x) rfl (by simp) ha
      simp only [List.mem_singleton] at hq
      subst hq
      exact ⟨h1, h2⟩
  have kd5 : Kept d.dmem st5.data.dmem := M.kept.trans k45
  have ⟨st0, stS⟩ := stack_F hx hrsp5 (fun i hi ↦ kd5 _ (h.stk i hi))
  have srcMap : Mapped st5.data.dmem (x.P s + BitVec.ofNat 64 (x.h s + x.B s)) (x.tl s) :=
    P_mapped N (fun i hi ↦ kd5 _ (h.padMap i hi)) (by omega)
  have dstMap : Mapped st5.data.dmem (x.D s + BitVec.ofNat 64 (x.h s + x.B s)) (x.tl s) := by
    have hD := N.dN; have hdb := N.dB
    unfold PadCtx.D; rw [add_ofNat_add]
    exact (h.colMap.shift (by omega)).of_kept kd5
  have hpre : MemcpyPre st5.data := by
    show StackOk st5.data 0 ∧ Mapped st5.data.dmem (reg st5.data .rdi) (reg st5.data .rdx).toNat ∧
      Mapped st5.data.dmem (reg st5.data .rsi) (reg st5.data .rdx).toNat ∧
      NoWrap (reg st5.data .rdi) (reg st5.data .rdx).toNat ∧
      NoWrap (reg st5.data .rsi) (reg st5.data .rdx).toNat ∧
      Apart (reg st5.data .rdi) (reg st5.data .rdx).toNat (reg st5.data .rsi) (reg st5.data .rdx).toNat ∧
      Apart (reg st5.data .rdi) (reg st5.data .rdx).toNat (rspOf st5.data) 8
    rw [hrdi5, hrsi5, hrdx5, hrsp5]
    exact ⟨st0, dstMap, srcMap, nwD', nwP', apDP', apDF⟩
  refine call_leaf hpc5 hmc ⟨hpre, stS, hm5.df.trans M.df⟩ fun st6 hpc6 hrsp6 ⟨hut, hdf6⟩ ↦ ?_
  obtain ⟨c56, s56, k56, sv56⟩ := Copied.of_memcpy hut (by rw [hrsi5, hrdx5]; exact srcMap)
    (fun i hi ↦ by
      rw [hrdx5] at hi; rw [hrdi5]
      show ¬ InRange (rspOf st5.data - BitVec.ofNat 64 x.S) x.S _
      rw [hrsp5]; exact scD' i hi)
  rw [hrdi5, hrsi5, hrdx5] at c56
  rw [hrdi5, hrdx5] at s56
  simp only [ProverAsm.Runtime.scratch, hrsp5] at s56
  have s46 : SameOutside d4.dmem st6.data.dmem (W2 x s) := (s45.trans s56).mono fun p hp ↦ by
    have hsc := scratch_toNat hx; have hF := F_toNat hx; have := hx.fS; have := hx.fN
    rcases hp with hp | hp | hp
    · exact .inr ⟨by omega, hp.2⟩
    · exact .inl hp
    · right; rw [inRange_iff (by omega), hsc] at hp; omega
  have c46 := Copied.pre s45 c56 retP'
  have k46 : Kept d4.dmem st6.data.dmem := k45.trans k56
  -- Directive 837: back to the slot loop's head or out.
  have hrsp6' : rspOf st6.data = x.F + 8#64 := by rw [hrsp6, hrsp5]
  have stk6 : Mapped st6.data.dmem (x.f - BitVec.ofNat 64 (x.S + 8)) (x.S + 8 + 1312) :=
    fun i hi ↦ k46 _ (stk4 i hi)
  have hwf6 := rF_wf hx stk6 (t := m2T) (vars := fun _ ↦ 0) (ret := 0)
  have hm6 : Match (m2T.env st6.data (rF x) (fun _ ↦ 0) 0) m2T.S st6.data := by
    refine Tpl.match_of (by simp [RegionsOk, rF, m2T]) (fun p hp ↦ ?_) (fun p hp ↦ by simp [m2T] at hp)
      (fun p hp ↦ by simp [m2T] at hp) (fun p hp ↦ by simp [m2T] at hp) (fun w hw ↦ by simp [m2T] at hw)
      (fun p hp ↦ by simp [m2T] at hp)
    simp only [m2T, List.mem_singleton] at hp
    subst hp
    exact hrsp6'.trans rsp_evalF.symm
  -- The words at 837.
  have w6 : ∀ {o v : Nat}, 8 ≤ o → o + 8 ≤ 1320 → WordAt d4.dmem (x.F + BitVec.ofNat 64 o) 8 v →
      WordAt st6.data.dmem (x.F + BitVec.ofNat 64 o) 8 v := fun h8 ho hw ↦
    wordAt_keep hw s46 fun i hi ↦ W2_frame hx N (by omega) (by omega)
  set env6 := m2T.env st6.data (rF x) (fun _ ↦ 0) 0
  have ld : ∀ {o : Nat} {v : BitVec 64}, 8 ≤ o → o + 8 ≤ 1320 →
      WordAt d4.dmem (x.F + BitVec.ofNat 64 o) 8 v.toNat → env6.load 0 o 8 = v := fun h8 ho hw ↦
    load_of_wordAt (by rw [rF_base, mem0_env]; exact w6 h8 ho hw)
  have hd : ∀ {w : Nat × BitVec 64}, w ∈ x.heads → env6.load 0 w.1 8 = w.2 := fun hw ↦
    ld (by have := heads_off _ hw; omega) (by have := heads_off _ hw; omega) (M.words _ hw)
  -- The slot's copy.
  have s4' : SameOutside d4.dmem st6.data.dmem
      (fun p ↦ InRange (x.D s + BitVec.ofNat 64 (x.h s + x.B s)) (x.tl s) p ∨ x.Fr p) :=
    s46.mono fun p hp ↦ W2_sub hx hp
  obtain ⟨c06, s06⟩ := Copied.joinW M.copied M.same c46 s4' (by rw [hab]; exact nw4D)
    (by rw [hab]; exact nw4P) (by rw [hab]; exact ap4) (fun i hi ↦ slot_Fr hx N i (by omega))
  rw [hab] at c06 s06
  have k06 : Kept d.dmem st6.data.dmem := M.kept.trans k46
  have rbp6 : reg st6.data .rbp = reg d .rbp := (sv56 .rbp rfl).trans ((hm5.regs _ _ X2).trans M.rbp)
  have l200 : env6.load 0 200 8 = BitVec.ofNat 64 s + 1#64 := ld (by decide) (by decide) M.w200
  have l88 : env6.load 0 88 8 = BitVec.ofNat 64 x.slots := hd (w := (88, BitVec.ofNat 64 x.slots)) (by simp only [PadCtx.heads]; simp)
  have l56 : env6.load 0 56 8 = 4096#64 - BitVec.ofNat 64 (8 * x.n) :=
    hd (w := (56, 4096#64 - BitVec.ofNat 64 (8 * x.n))) (by simp only [PadCtx.heads]; simp)
  have l64 : env6.load 0 64 8 = BitVec.ofNat 64 (8 * x.n) := hd (w := (64, BitVec.ofNat 64 (8 * x.n))) (by simp only [PadCtx.heads]; simp)
  have l232 : env6.load 0 232 8 = x.P s - x.D s := ld (by decide) (by decide) M.w232
  have l168 : env6.load 0 168 8 = x.D s + 63#64 := ld (by decide) (by decide) M.w168
  have hbeq := succ_beq h.slot hx.slotsLt
  have got6 : BytesAt st6.data.dmem (gotAddr "memcpy")
      (Int.toBytes 8 (Kraken.Labels.label! "memcpy").toBitVec.toInt) :=
    fun i hi ↦ (s06 _ (got_miss hx N i (by simpa [Int.toBytes_length] using hi))).trans (h.got i hi)
  obtain ⟨Q0, Q1, Q2, Q3, Q4, Q5⟩ := wM2_leaf
  have common : ∀ st7 : MachineState, Match env6 wM2.S0 st7.data → SlotStep x s d st7.data ∧
      st7.data.dmem = st6.data.dmem := fun st7 hm7 ↦ by
    have hmem7 : st7.data.dmem = st6.data.dmem := hm7.dmem_eq_ro hwf6 Q0
    refine ⟨⟨hmem7 ▸ c06, hmem7 ▸ s06, hmem7 ▸ k06, (hm7.regs _ _ Q1).trans (rsp_evalF.trans F_add_8),
      (hm7.regs _ _ Q2).trans rbp6, hm7.df.trans hdf6, hpad⟩, hmem7⟩
  refine walk_then hp wM2 hwf6 ⟨trivial, trivial, trivial⟩ hpc6 hm6
    ⟨fun st7 ⟨hm7, hc7, hpc7⟩ ↦ ?_, fun st7 ⟨hm7, hc7, hpc7⟩ ↦ ?_, trivial⟩
  · obtain ⟨hstep, hmem7⟩ := common st7 hm7
    have hc1 := hc7.1
    simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64] at hc1
    rw [l200, l88, hbeq] at hc1
    have hlt : s + 1 < x.slots := by
      have := h.slot
      simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hc1
      omega
    refine .done _ ⟨hstep, .inl ⟨hlt, hpc7, ?_⟩⟩
    refine ⟨hstep.rsp, hstep.df, ?_, ?_, ?_, fun w hw ↦ hmem7 ▸ w6 (by have := heads_off _ hw; omega)
      (by have := heads_off _ hw; omega) (M.words w hw), hlt, hpad,
      hmem7 ▸ stk6, hmem7 ▸ fun i hi ↦ k06 _ (h.colMap i hi), hmem7 ▸ fun i hi ↦ k06 _ (h.padMap i hi),
      hmem7 ▸ got6⟩
    · refine (hm7.regs _ _ Q3).trans ?_
      show env6.load 0 200 8 = _
      rw [l200, BitVec.ofNat_add]
    · refine (hm7.regs _ _ Q5).trans ?_
      show BinOp.apply .add .W64 (env6.load 0 64 8) (env6.load 0 168 8) = _
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [l64, l168, D_succ]
      ring
    · refine (hm7.regs _ _ Q4).trans ?_
      show BinOp.apply .add .W64 (env6.load 0 56 8) (env6.load 0 232 8) = _
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [l56, l232, D_succ, P_succ]
      ring
  · obtain ⟨hstep, -⟩ := common st7 hm7
    have hc1 := hc7.1
    simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64] at hc1
    rw [l200, l88, hbeq] at hc1
    have heq : s + 1 = x.slots := by
      simpa only [Bool.not_eq_false', decide_eq_true_eq] using hc1
    exact .done _ ⟨hstep, .inr ⟨heq, hpc7⟩⟩

/-- **A slot**: from the slot loop's head for slot `s`, slot `s`'s block copied, then the head for
`s + 1` or the task's end, or a stop entry. -/
public theorem slot_step (hp : Placed code k) (hmc : MemcpySpec x.S) (hx : PadOk x) {s : Nat}
    {d : MachineData} (h : SlotHead x s d) :
    Eventually (step1 Host.exe) (fun st ↦ AtStop st ∨ (SlotStep x s d st.data ∧
      ((s + 1 < x.slots ∧ st.pc = Host.addrOf (k + slotAt) ∧ SlotHead x (s + 1) st.data) ∨
        (s + 1 = x.slots ∧ st.pc = Host.addrOf (k + taskEnd)))))
      ⟨d, Host.addrOf (k + slotAt)⟩ := by
  refine (slot_checks hp hx h).bind fun st1 h1 ↦ ?_
  rcases h1 with hs | ⟨hpc1, h1, hrdi, hrbp, hpad, hmem⟩
  · exact .done _ (.inl hs)
  obtain ⟨d1, pc1⟩ := st1
  simp only at hpc1
  subst hpc1
  refine (slot_copy1 hp hmc hx h1 hrdi hpad).bind fun st4 ⟨hpc4, M⟩ ↦ ?_
  obtain ⟨d4, pc4⟩ := st4
  simp only at hpc4
  subst hpc4
  refine (slot_tail hp hmc hx h1 hpad M).mono fun st ⟨hst, hnext⟩ ↦ .inr ⟨?_, hnext⟩
  simp only at hmem
  exact ⟨hmem ▸ hst.copied, hmem ▸ hst.same, hmem ▸ hst.kept, hst.rsp, hst.rbp.trans hrbp, hst.df,
    hst.padOk⟩

end

end ProverAsm.Witness.X64.Tramp
