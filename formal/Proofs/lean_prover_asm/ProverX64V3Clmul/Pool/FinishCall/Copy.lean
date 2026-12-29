module

public import ProverX64V3Clmul.Pool.FinishCall.ExecCopy
public import ProverX64V3Clmul.Pool.FinishCall.Scan

/-!
# The copy of the segments' count arrays' addresses in `segments::run` (x86-64)

Before the count pass's job, `run` copies output `i`'s count array's address (its word at `32`,
`outW base i`) to word `i` of a new buffer `b` of `8 L` bytes, by four loops: one word at a time
(`L631`), four (`L634`), and the vector loops, sixteen (`L623`) and four (`L627`) at a time.

`Copied b base L d0 d c`: the buffer's first `c` words hold the outputs', read in `d0`, every byte
off the buffer is `d0`'s, mapped memory kept. `copy_step`: a step of any of the loops, which copies
`n` words (`copyOk n`), takes `Copied … c` to `Copied … (c + n)`.
-/

namespace ProverX64V3Clmul.Pool.FinishCall.Cnt

open NativeRustcX64 NativeRustcX64.Sym
open ProverX64V3Clmul.Execute.SegmentsRun
open ProverX64V3Clmul.Runtime (wroteAt wroteAt_get inRange_add)
open ProverAsm.Runtime (WordAt wordOf)
open ProverX64V3Clmul.Pool.Fixups (keepsAll reg_of_keepsAll)

@[expose] public section

/-- Output `i`'s count array's address: its word at `32`. -/
def outW (base : BitVec 64) (i : Nat) : BitVec 64 := base + BitVec.ofNat 64 (584 * i + 32)

/-- The copy's fixed facts: the buffer of `8 L` bytes at `b` and the outputs' words mapped in `d0`
and not wrapping around, the outputs' words off the buffer. -/
structure CopyFix (b base : BitVec 64) (L : Nat) (d0 : DataMem) : Prop where
  bnw : b.toNat + 8 * L ≤ 2 ^ 64
  L64 : 8 * L < 2 ^ 64
  onw : base.toNat + 584 * L ≤ 2 ^ 64
  o64 : 584 * L < 2 ^ 64
  bm : Mapped d0 b (8 * L)
  om : Mapped d0 base (584 * L)
  apart : ∀ q, InRange base (584 * L) q → ¬ InRange b (8 * L) q

/-- The copy's context in `d0`, after `__rust_alloc`: `CopyFix`; `run`'s frame at `R` and the
`IN_TASK` byte at `it` (clear) mapped, not wrapping around and off the buffer; the frame's words `L`
(at `16`), `base` (at `24`) and `it` (at `64`). -/
structure CopyCtx (R it b base : BitVec 64) (L : Nat) (d0 : DataMem) : Prop where
  fix : CopyFix b base L d0
  fm : Mapped d0 (R - 8#64) 2456
  fnw : NoWrap (R - 8#64) 2456
  itm : WordAt d0 it 1 0
  itnw : NoWrap it 1
  bFrame : ∀ q, InRange (R - 8#64) 2456 q → ¬ InRange b (8 * L) q
  bIt : ¬ InRange b (8 * L) it
  wL : WordAt d0 (R + 16#64) 8 L
  wBase : WordAt d0 (R + 24#64) 8 base.toNat
  wIt : WordAt d0 (R + 64#64) 8 it.toNat

/-- The copy after `c` words, from `d0`. -/
def Copied (b base : BitVec 64) (L : Nat) (d0 d : DataMem) (c : Nat) : Prop :=
  (∀ i < c, WordAt d (b + BitVec.ofNat 64 (8 * i)) 8 (wordOf d0 (outW base i) 8)) ∧
    (∀ q, ¬ InRange b (8 * L) q → d.get? q = d0.get? q) ∧ Kept d0 d

end

public section

section
variable {b base : BitVec 64} {L : Nat} {d0 : DataMem}

theorem copied_zero : Copied b base L d0 d0 0 :=
  ⟨fun _ h ↦ absurd h (Nat.not_lt_zero _), fun _ _ ↦ rfl, fun _ h ↦ h⟩

/-- An output's word is `d0`'s in a copy. -/
theorem Copied.out (hf : CopyFix b base L d0) {d : DataMem} {c : Nat} (h : Copied b base L d0 d c)
    {i : Nat} (hi : i < L) : wordOf d (outW base i) 8 = wordOf d0 (outW base i) 8 :=
  ProverAsm.Runtime.wordOf_congr fun j hj ↦ h.2.1 _ (hf.apart _ (by
    rw [outW, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact inRange_add hf.o64 (by omega)))

theorem outW_add (base : BitVec 64) (c i : Nat) :
    outW base c + BitVec.ofNat 64 (584 * i) = outW base (c + i) := by
  rw [outW, outW, BitVec.add_assoc, ← BitVec.ofNat_add]
  congr 2
  omega

theorem env_base {env : Env} {r : Nat} {a : BitVec 64} {n : Nat} (h : env.regions[r]? = some (a, n)) :
    env.base r = a := by
  simp [Env.base, h]

/-- **A step of the copy**: `n` words copied from outputs `c` on (region 2) to the buffer's words `c`
on (region 3). -/
theorem copy_step [Kraken.Labels] (hf : CopyFix b base L d0) {env : Env} {S : SState}
    {m : MachineData} (hm : Match env S m) (hwf : env.WFRo) {c n Ns : Nat}
    (hb2 : env.regions[2]? = some (outW base c, Ns))
    (hb3 : env.regions[3]? = some (b + BitVec.ofNat 64 (8 * c), 8 * n)) (hok : copyOk n S = true)
    (hn : 0 < n) (hcn : c + n ≤ L) (h : Copied b base L d0 env.mem0 c) :
    Copied b base L d0 m.dmem (c + n) := by
  simp only [copyOk, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hok
  obtain ⟨hwi, hw⟩ := hok
  have hbnw := hf.bnw
  -- The bytes off region 3 are as before.
  have keep : ∀ q, ¬ InRange (b + BitVec.ofNat 64 (8 * c)) (8 * n) q → m.dmem.get? q = env.mem0.get? q :=
    fun q hq ↦ ProverX64V3Clmul.Trace.get?_of_unwritten hm hwf hwi fun r hr b' sz hb hin ↦ by
      rw [List.mem_singleton] at hr; subst hr; rw [hb3] at hb; cases hb; exact hq hin
  have h3 : ∀ q, InRange (b + BitVec.ofNat 64 (8 * c)) (8 * n) q → InRange b (8 * L) q := fun q hq ↦
    inRange_sub hq (by omega) hf.L64
  refine ⟨fun i hi ↦ ?_, fun q hq ↦ (keep q fun h' ↦ hq (h3 q h')).trans (h.2.1 q hq),
    fun q hq ↦ hm.kept_ro hwf q (h.2.2 q hq)⟩
  by_cases hic : i < c
  · refine (h.1 i hic).of_agree fun j hj ↦ keep _ fun hin ↦ ?_
    have hbi : (b + BitVec.ofNat 64 (8 * i)).toNat = b.toNat + 8 * i := toNat_add_ofNat _ _ (by omega)
    have hbij : (b + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 j).toNat = b.toNat + 8 * i + j := by
      rw [toNat_add_ofNat _ _ (by rw [hbi]; omega), hbi]
    have hbc : (b + BitVec.ofNat 64 (8 * c)).toNat = b.toNat + 8 * c := toNat_add_ofNat _ _ (by omega)
    rw [inRange_iff (by rw [hbc]; omega), hbij, hbc] at hin
    omega
  · obtain ⟨i', rfl⟩ : ∃ i', i = c + i' := ⟨i - c, by omega⟩
    have hwr := hm.bytesAt_write hb3 (o := 8 * i') (n := 8) (by omega) (wroteAt_get (hw i' (by omega)))
    have hw' := ProverX64V3Clmul.Trace.wordAt_of_bytesAt hwr
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 8 * c + 8 * i' = 8 * (c + i') by omega] at hw'
    rw [show (Sym.load 2 (584 * i') 8).eval env = env.load 2 (584 * i') 8 from rfl,
      ProverX64V3Clmul.Trace.load_eq_wordOf', env_base hb2, outW_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show _ < 2 ^ 64 from ProverX64V3Clmul.Trace.wordOf_lt' _ _ 8)] at hw'
    rwa [h.out hf (by omega)] at hw'

end

section
variable {R it b base : BitVec 64} {L : Nat} {d0 : DataMem}

/-- A frame word during the copy. -/
theorem CopyCtx.word (h : CopyCtx R it b base L d0) {d : DataMem} {c : Nat}
    (hc : Copied b base L d0 d c) {o v : Nat} (ho : o + 8 ≤ 2448) (hw : WordAt d0 (R + BitVec.ofNat 64 o) 8 v) :
    WordAt d (R + BitVec.ofNat 64 o) 8 v :=
  hw.of_agree fun i hi ↦ hc.2.1 _ (h.bFrame _ (by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact frame_in R (by omega)))

/-- `IN_TASK`'s byte during the copy. -/
theorem CopyCtx.it0 (h : CopyCtx R it b base L d0) {d : DataMem} {c : Nat}
    (hc : Copied b base L d0 d c) : WordAt d it 1 0 :=
  h.itm.of_agree fun i hi ↦ by
    obtain rfl : i = 0 := by omega
    rw [BitVec.add_zero]
    exact hc.2.1 _ h.bIt

/-- The copy's walks' environment is well formed: the frame, `IN_TASK`, `Ns` bytes of the outputs
from output `s`'s word (read-only), and `Nd` bytes of the buffer from its word `t`. -/
theorem copy_wf [Kraken.Labels] (h : CopyCtx R it b base L d0) {m : MachineData} {c : Nat}
    (hc : Copied b base L d0 m.dmem c) {s Ns t Nd : Nat} (hs : 584 * s + 32 + Ns ≤ 584 * L)
    (hNs : 0 < Ns) (ht : 8 * t + Nd ≤ 8 * L) (hNd : 0 < Nd) (vars : Nat → BitVec 64 := fun _ ↦ 0) :
    (renv R m [(it, 1), (outW base s, Ns), (b + BitVec.ofNat 64 (8 * t), Nd)] [0, 1, 2] vars).WFRo := by
  have hf := h.fix
  have hk := hc.2.2
  have ho64 := hf.o64
  have hL64 := hf.L64
  have honw := hf.onw
  have hbnw := hf.bnw
  have hsT : (outW base s).toNat = base.toNat + (584 * s + 32) := toNat_add_ofNat _ _ (by omega)
  have htT : (b + BitVec.ofNat 64 (8 * t)).toNat = b.toNat + 8 * t := toNat_add_ofNat _ _ (by omega)
  have hsIn : ∀ q, InRange (outW base s) Ns q → InRange base (584 * L) q := fun q hq ↦
    inRange_sub hq (by omega) ho64
  have htIn : ∀ q, InRange (b + BitVec.ofNat 64 (8 * t)) Nd q → InRange b (8 * L) q := fun q hq ↦
    inRange_sub hq ht hL64
  have hsnw : (outW base s).toNat + Ns ≤ 2 ^ 64 := by rw [hsT]; omega
  have htnw : (b + BitVec.ofNat 64 (8 * t)).toNat + Nd ≤ 2 ^ 64 := by rw [htT]; omega
  refine Env.wf_of_ro ⟨⟨fun i hi ↦ hk _ (h.fm i hi), h.fnw⟩, ⟨fun i hi ↦ hk _ (h.itm.1 i hi), h.itnw⟩,
    ⟨fun i hi ↦ hk _ (by
      have := hf.om (584 * s + 32 + i) (by omega)
      rwa [outW, BitVec.add_assoc, ← BitVec.ofNat_add]), hsnw⟩,
    ⟨fun i hi ↦ hk _ (by
      have := hf.bm (8 * t + i) (by omega)
      rwa [BitVec.add_assoc, ← BitVec.ofNat_add]), htnw⟩, trivial⟩ ?_
  intro r r' b1 b2 n1 n2 hr hne h1 h2
  have hr4 : r < 4 := (List.getElem?_eq_some_iff.mp h1).1
  have hr4' : r' < 4 := (List.getElem?_eq_some_iff.mp h2).1
  have hr3 : r = 3 := by
    by_contra h3
    exact hr (show r ∈ [0, 1, 2] by simp; omega)
  subst hr3
  cases h1
  have hd : ∀ {a : BitVec 64} {n : Nat}, a.toNat + n ≤ 2 ^ 64 → 0 < n →
      (∀ p, InRange a n p → ¬ InRange b (8 * L) p) → Apart (b + BitVec.ofNat 64 (8 * t)) Nd a n :=
    fun ha hn hp ↦ ProverX64V3Clmul.Pool.FinishCounts.apart_of_inRange hNd hn htnw ha
      fun p h1 h2 ↦ hp p h2 (htIn p h1)
  rcases (show r' = 0 ∨ r' = 1 ∨ r' = 2 by omega) with rfl | rfl | rfl <;> cases h2
  · exact hd h.fnw (by decide) fun p hp ↦ h.bFrame p hp
  · exact hd h.itnw (by decide) fun p hp ↦ by
      have : p = it := ProverX64V3Clmul.Runtime.eq_of_inRange_one hp
      subst this; exact h.bIt
  · exact hd hsnw hNs fun p hp ↦ hf.apart p (hsIn p hp)

end

end

public section

section
variable [Kraken.Labels] {R it b base : BitVec 64} {L : Nat} {d0 : DataMem}

/-- The copy's walks' facts at a step from output `c`, `Ns` bytes of outputs and `Nd` of buffer. -/
theorem copy_env (h : CopyCtx R it b base L d0) {m : MachineData} {c : Nat}
    (hc : Copied b base L d0 m.dmem c) (rs : List (BitVec 64 × Nat)) (ro : List Nat) :
    (Sym.load 0 72 8).eval (renv R m rs ro) = it ∧
      (Sym.load 0 24 8).eval (renv R m rs ro) = BitVec.ofNat 64 L ∧
      (Sym.load 0 32 8).eval (renv R m rs ro) = base :=
  ⟨by rw [show (72 : Nat) = 64 + 8 from rfl, renv_word (h.word hc (o := 64) (by decide) h.wIt),
      ProverX64V3Clmul.Trace.ofNat_toNat'],
    by rw [show (24 : Nat) = 16 + 8 from rfl, renv_word (h.word hc (o := 16) (by decide) h.wL)],
    by rw [show (32 : Nat) = 24 + 8 from rfl, renv_word (h.word hc (o := 24) (by decide) h.wBase),
      ProverX64V3Clmul.Trace.ofNat_toNat']⟩

/-- `IN_TASK`'s byte, zero-extended, is `0` during the copy. -/
theorem copy_itByte (h : CopyCtx R it b base L d0) {m : MachineData} {c : Nat}
    (hc : Copied b base L d0 m.dmem c) {rs : List (BitVec 64 × Nat)} {ro : List Nat}
    (hb1 : (renv R m rs ro).regions[1]? = some (it, 1)) :
    itByte.eval (renv R m rs ro) = 0#64 := by
  show UnOp.apply (.zext .W8) .W32 ((renv R m rs ro).load 1 0 1) = _
  rw [ProverX64V3Clmul.Trace.eval_load (v := 0) (by rw [env_base hb1, BitVec.add_zero]; exact h.it0 hc)]
  decide

theorem addMul_eval {env : Env} {x y : Reg64} {a : BitVec 64} {c s : Nat} (hx : env.regs x = a)
    (hy : env.regs y = BitVec.ofNat 64 c) :
    (addMul x y s).eval env = a + BitVec.ofNat 64 (s * c) := by
  show BinOp.apply .add .W64 (env.regs x) (BinOp.apply .mul .W64 (env.regs y) (BitVec.ofNat 64 s)) = _
  rw [hx, hy, ProverX64V3Clmul.Trace.mul_apply, ProverX64V3Clmul.Trace.add_apply, Nat.mul_comm]

omit [Kraken.Labels] in
theorem sub_ofNat_lt {c L : Nat} (hc : c < L) (hL : L < 2 ^ 64) :
    BinOp.apply .sub .W64 (BitVec.ofNat 64 c) (BitVec.ofNat 64 L) = BitVec.ofNat 64 (2 ^ 64 - (L - c)) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

/-- Fewer than four outputs left from `c`, as `L632` tests it. -/
theorem rest_eval {env : Env} {c L : Nat} (hc : c < L) (hL : L < 2 ^ 64)
    (hrcx : env.regs .rcx = BitVec.ofNat 64 c) (hLv : (Sym.load 0 24 8).eval env = BitVec.ofNat 64 L) :
    cRest.eval env = decide (L - c < 4) := by
  show (!(CmpOp.apply .ult .W64 (BinOp.apply .sub .W64 (env.regs .rcx) ((Sym.load 0 24 8).eval env))
      (BitVec.ofNat 64 18446744073709551612)) &&
    !(CmpOp.apply .eq .W64 (BinOp.apply .sub .W64 (env.regs .rcx) ((Sym.load 0 24 8).eval env))
      (BitVec.ofNat 64 18446744073709551612))) = _
  rw [hrcx, hLv, sub_ofNat_lt hc hL, ProverX64V3Clmul.Trace.ult_apply (by omega) (by decide),
    ProverX64V3Clmul.Trace.eq_apply (by omega) (by decide)]
  by_cases h4 : L - c < 4
  · simp only [h4, decide_true]
    rw [decide_eq_false (by omega), decide_eq_false (by omega)]
    rfl
  · simp only [h4, decide_false]
    by_cases h5 : 2 ^ 64 - (L - c) < 18446744073709551612
    · rw [decide_eq_true h5]; rfl
    · rw [decide_eq_false h5, decide_eq_true (by omega)]; rfl

omit [Kraken.Labels] in
theorem and3_ofNat (L : Nat) (hL : L < 2 ^ 64) :
    BinOp.apply .and .W64 (BitVec.ofNat 64 L) (BitVec.ofNat 64 3) = BitVec.ofNat 64 (L % 4) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_and, BitVec.toNat_ofNat]
  have h3 : L &&& 3 = L % 4 := Nat.and_two_pow_sub_one_eq_mod L 2
  rw [Nat.mod_eq_of_lt hL, Nat.mod_eq_of_lt (show 3 < 2 ^ 64 by decide), h3,
    Nat.mod_eq_of_lt (show L % 4 < 2 ^ 64 by omega)]

omit [Kraken.Labels] in
/-- `L` with its low `j` bits clear, for `L < 2 ^ K`: the masks `run`'s vector copy uses. -/
theorem and_maskK {K L j : Nat} (hL : L < 2 ^ K) (hj : j ≤ K) :
    L &&& (2 ^ K - 2 ^ j) = 2 ^ j * (L / 2 ^ j) := by
  have hc : 2 ^ K - 2 ^ j = 2 ^ j * (2 ^ (K - j) - 1) := by
    rw [Nat.mul_sub, ← Nat.pow_add, Nat.add_sub_cancel' hj, Nat.mul_one]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, hc, Nat.testBit_two_pow_mul, Nat.testBit_two_pow_mul, Nat.testBit_two_pow_sub_one,
    Nat.testBit_div_two_pow]
  by_cases hi : j ≤ i
  · rw [Nat.sub_add_cancel hi]
    by_cases h55 : i < K
    · simp [hi, show i - j < K - j by omega]
    · have : L.testBit i = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hL (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [hi, this]
  · simp [hi]

omit [Kraken.Labels] in
theorem and_mask {L j : Nat} (hL : L < 2 ^ 55) (hj : j ≤ 55) :
    L &&& (2 ^ 55 - 2 ^ j) = 2 ^ j * (L / 2 ^ j) := and_maskK hL hj

omit [Kraken.Labels] in
/-- Bits `2` and `3` of a byte clear: fewer than `4` past a multiple of `16`. -/
theorem and12 (x : Nat) : x &&& 12 = 4 * (x % 16 / 4) := by
  have h1 : x &&& 12 = (x % 2 ^ 4) &&& (2 ^ 4 - 2 ^ 2) := by
    rw [← Nat.and_two_pow_sub_one_eq_mod, Nat.and_assoc,
      show (2 ^ 4 - 1 &&& 2 ^ 4 - 2 ^ 2 : Nat) = 12 by decide]
  rw [h1, and_maskK (Nat.mod_lt _ (by decide)) (by decide)]
  norm_num

omit [Kraken.Labels] in
theorem and_mask_apply {L j : Nat} (hL : L < 2 ^ 55) (hj : j ≤ 55) :
    BinOp.apply .and .W64 (BitVec.ofNat 64 L) (BitVec.ofNat 64 (2 ^ 55 - 2 ^ j)) =
      BitVec.ofNat 64 (2 ^ j * (L / 2 ^ j)) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_and, BitVec.toNat_ofNat]
  have hp : 2 ^ j ≤ 2 ^ 55 := Nat.pow_le_pow_right (by decide) hj
  have hm : 2 ^ j * (L / 2 ^ j) ≤ L := Nat.mul_div_le L (2 ^ j)
  rw [Nat.mod_eq_of_lt (show L < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show 2 ^ 55 - 2 ^ j < 2 ^ 64 from Nat.lt_of_le_of_lt (Nat.sub_le _ _) (by decide)),
    and_mask hL hj,
    Nat.mod_eq_of_lt (show 2 ^ j * (L / 2 ^ j) < 2 ^ 64 by omega)]

omit [Kraken.Labels] in
theorem outW_off (base : BitVec 64) (c o : Nat) :
    outW base c + BitVec.ofNat 64 o = base + BitVec.ofNat 64 (584 * c + 32 + o) := by
  rw [outW, BitVec.add_assoc, ← BitVec.ofNat_add]

end

section
variable [Host] {k : Nat}

/-- The copy's end, at `L636` (`3927`), from `st0`: RAX the buffer, RCX `IN_TASK`'s byte `0`, RSP
the frame, all `L` words copied, `copyKeep` and the direction flag kept. -/
@[expose] def CopyEnd (R b base : BitVec 64) (L : Nat) (d0 : DataMem) (st0 st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + 3927) ∧ reg st.data .rax = b ∧ reg st.data .rcx = 0#64 ∧
    reg st.data .rsp = R ∧ Copied b base L d0 st.data.dmem L ∧
    (∀ r ∈ copyKeep, reg st.data r = reg st0.data r) ∧ st.data.df = st0.data.df

variable {R it b base : BitVec 64} {L : Nat} {d0 : DataMem}

/-- **Four at a time** (`L634`): from output `c`, `L - c` a positive multiple of `4`, the rest. -/
theorem copy_r4 (hp : Placed code k) (h : CopyCtx R it b base L d0) {st0 : MachineState} :
    ∀ n c (st : MachineState), c + 4 * n = L → 0 < n → st.pc = Host.addrOf (k + 3907) →
      Copied b base L d0 st.data.dmem c → reg st.data .rax = b → reg st.data .rdx = BitVec.ofNat 64 c →
      reg st.data .rcx = outW base c + BitVec.ofNat 64 1752 → reg st.data .rsp = R →
      (∀ r ∈ copyKeep, reg st.data r = reg st0.data r) → st.data.df = st0.data.df →
      Eventually (step1 Host.exe) (CopyEnd (k := k) R b base L d0 st0) st
  | 0, _, _, _, hn, _, _, _, _, _, _, _, _ => absurd hn (Nat.lt_irrefl 0)
  | n + 1, c, st, hcn, _, hpc, hc, hrax, hrdx, hrcx, hrsp, hk, hdf => by
    have hL64 := h.fix.L64
    let env : Env := renv R st.data [(it, 1), (outW base c, 1760), (b + BitVec.ofNat 64 (8 * c), 32)] [0, 1, 2]
    have hwf : env.WFRo := copy_wf h hc (s := c) (t := c) (by omega) (by decide) (by omega) (by decide)
    obtain ⟨hIt, hLv, -⟩ := copy_env h hc [(it, 1), (outW base c, 1760), (b + BitVec.ofNat 64 (8 * c), 32)]
      [0, 1, 2]
    have hm : Match env copyR4 st.data := by
      refine match_ofMachine_ro ⟨rfl, rfl, rfl, rfl, trivial⟩ ⟨renv_rsp hrsp, ?_, trivial⟩ trivial trivial
        ⟨?_, ?_, trivial⟩
      · show reg st.data .rcx = outW base c + BitVec.ofInt 64 1752
        rw [hrcx]; rfl
      · show (Sym.load 0 72 8).eval env = it + BitVec.ofInt 64 0
        rw [hIt, ProverX64V3Clmul.Trace.add_ofInt_zero]
      · show (addMul .rax .rdx 8).eval env = b + BitVec.ofNat 64 (8 * c) + BitVec.ofInt 64 0
        rw [addMul_eval (show env.regs .rax = b from hrax) (show env.regs .rdx = _ from hrdx),
          ProverX64V3Clmul.Trace.add_ofInt_zero]
    have c_end : cR4End.eval env = !decide (L = 4 + c) := by
      show (!CmpOp.apply .eq .W64 ((Sym.load 0 24 8).eval env)
        (BinOp.apply .add .W64 (BitVec.ofNat 64 4) (reg st.data .rdx))) = _
      rw [hLv, hrdx, ProverX64V3Clmul.Trace.add_ofNat_apply,
        ProverX64V3Clmul.Trace.eq_apply (by omega) (by omega)]
    obtain ⟨hs0, hcx0, hdx0, hok0, hk0, hs1, hcx1, hok1, hk1⟩ := kR4_S
    have keep : ∀ {S : SState} {m : MachineData}, Match env S m → keepsAll S (.rax :: copyKeep) = true →
        ∀ r ∈ (Reg64.rax :: copyKeep), reg m r = reg st.data r :=
      fun hm' hk r hr ↦ reg_of_keepsAll (fun r v h ↦ hm'.regs r v h) hk hr
    refine walk_then hp kR4_eq hwf ⟨trivial, trivial, trivial⟩ hpc hm ⟨?_, ?_, trivial⟩
    · rintro st' ⟨hm', ⟨hc1, -⟩, hpc'⟩
      rw [c_end] at hc1
      have hn0 : n ≠ 0 := by simp at hc1; omega
      have hk' := keep hm' hk0
      refine copy_r4 hp h n (c + 4) st' (by omega) (by omega) hpc'
        (copy_step h.fix hm' hwf rfl rfl hok0 (by decide) (by omega) hc) ((hk' .rax (by simp)).trans hrax)
        ((hm'.regs .rdx _ hdx0).trans ?_) ((hm'.regs .rcx _ hcx0).trans ?_)
        ((hm'.regs .rsp _ hs0).trans (renv_rsp hrsp).symm |>.trans hrsp)
        (fun r hr ↦ (hk' r (List.mem_cons_of_mem _ hr)).trans (hk r hr)) (hm'.df.trans hdf)
      · show BinOp.apply .add .W64 (BitVec.ofNat 64 4) (reg st.data .rdx) = _
        rw [hrdx, ProverX64V3Clmul.Trace.add_ofNat_apply, Nat.add_comm]
      · show outW base c + BitVec.ofInt 64 4088 = _
        rw [show BitVec.ofInt 64 4088 = BitVec.ofNat 64 4088 from rfl, outW_off, outW_off]
        congr 2
    · rintro st' ⟨hm', ⟨hc1, -⟩, hpc'⟩
      rw [c_end] at hc1
      have hn0 : n = 0 := by simp at hc1; omega
      have hk' := keep hm' hk1
      refine .done _ ⟨hpc', (hk' .rax (by simp)).trans hrax, (hm'.regs .rcx _ hcx1).trans
        (copy_itByte h hc rfl), (hm'.regs .rsp _ hs1).trans (renv_rsp hrsp).symm |>.trans hrsp, ?_,
        fun r hr ↦ (hk' r (List.mem_cons_of_mem _ hr)).trans (hk r hr), hm'.df.trans hdf⟩
      have := copy_step h.fix hm' hwf rfl rfl hok1 (by decide) (by omega) hc
      rwa [show c + 4 = L by omega] at this


/-- **One at a time** (`L631`): the remainder, `rem = (L - c0) mod 4` outputs from `c0`, then the
rest four at a time or the end. -/
theorem copy_r1 (hp : Placed code k) (h : CopyCtx R it b base L d0) {st0 : MachineState} {c0 rem : Nat}
    (hc0 : c0 + rem ≤ L) (hrem : (L - c0) % 4 = rem) (hrem0 : 0 < rem) :
    ∀ n j (st : MachineState), j + n = rem → 0 < n → st.pc = Host.addrOf (k + 3892) →
      Copied b base L d0 st.data.dmem (c0 + j) → reg st.data .rax = b →
      reg st.data .rdx = BitVec.ofNat 64 (c0 + j) → reg st.data .rcx = BitVec.ofNat 64 c0 →
      reg st.data .rsi = outW base c0 → reg st.data .r8 = BitVec.ofNat 64 (73 * j) →
      reg st.data .rdi = BitVec.ofNat 64 (73 * rem) → reg st.data .rsp = R →
      (∀ r ∈ copyKeep, reg st.data r = reg st0.data r) → st.data.df = st0.data.df →
      Eventually (step1 Host.exe) (CopyEnd (k := k) R b base L d0 st0) st
  | 0, _, _, _, hn, _, _, _, _, _, _, _, _, _, _, _ => absurd hn (Nat.lt_irrefl 0)
  | n + 1, j, st, hjn, _, hpc, hc, hrax, hrdx, hrcx, hrsi, hr8, hrdi, hrsp, hk, hdf => by
    have hL64 := h.fix.L64
    let env : Env := renv R st.data [(it, 1), (outW base (c0 + j), 8),
      (b + BitVec.ofNat 64 (8 * (c0 + j)), 8)] [0, 1, 2]
    have hwf : env.WFRo := copy_wf h hc (s := c0 + j) (t := c0 + j) (by omega) (by decide) (by omega)
      (by decide)
    obtain ⟨hIt, hLv, hbv⟩ := copy_env h hc [(it, 1), (outW base (c0 + j), 8),
      (b + BitVec.ofNat 64 (8 * (c0 + j)), 8)] [0, 1, 2]
    have hm : Match env copyR1 st.data := by
      refine match_ofMachine_ro ⟨rfl, rfl, rfl, rfl, trivial⟩ ⟨renv_rsp hrsp, trivial⟩ trivial trivial
        ⟨?_, ?_, ?_, trivial⟩
      · show (Sym.load 0 72 8).eval env = it + BitVec.ofInt 64 0
        rw [hIt, ProverX64V3Clmul.Trace.add_ofInt_zero]
      · show (addMul .rsi .r8 8).eval env = outW base (c0 + j) + BitVec.ofInt 64 0
        rw [addMul_eval (show env.regs .rsi = _ from hrsi) (show env.regs .r8 = _ from hr8),
          ProverX64V3Clmul.Trace.add_ofInt_zero, show 8 * (73 * j) = 584 * j by omega, outW_add]
      · show (addMul .rax .rdx 8).eval env = b + BitVec.ofNat 64 (8 * (c0 + j)) + BitVec.ofInt 64 0
        rw [addMul_eval (show env.regs .rax = b from hrax) (show env.regs .rdx = _ from hrdx),
          ProverX64V3Clmul.Trace.add_ofInt_zero]
    have c_end : cR1End.eval env = !decide (rem = j + 1) := by
      show (!CmpOp.apply .eq .W64 (reg st.data .rdi)
        (BinOp.apply .add .W64 (BitVec.ofNat 64 73) (reg st.data .r8))) = _
      rw [hrdi, hr8, ProverX64V3Clmul.Trace.add_ofNat_apply,
        ProverX64V3Clmul.Trace.eq_apply (by omega) (by omega)]
      simp only [Bool.not_inj_iff, decide_eq_decide]
      omega
    have c_rest : cRest.eval env = decide (L - c0 < 4) :=
      rest_eval (by omega) (by omega) (show env.regs .rcx = _ from hrcx) hLv
    obtain ⟨hs0, hdx0, h80, hok0, hk0, hs1, hcx1, hok1, hk1, hs2, hcx2, hdx2, hok2, hk2⟩ := kR1_S
    have keep : ∀ {S : SState} {m : MachineData} {rs : List Reg64}, Match env S m → keepsAll S rs = true →
        ∀ r ∈ rs, reg m r = reg st.data r :=
      fun hm' hk r hr ↦ reg_of_keepsAll (fun r v h ↦ hm'.regs r v h) hk hr
    have hrdx1 : (Sym.bin .add .W64 (.reg .rdx) (.lit 1)).eval env = BitVec.ofNat 64 (c0 + (j + 1)) := by
      show BinOp.apply .add .W64 (reg st.data .rdx) (BitVec.ofNat 64 1) = _
      rw [hrdx, ProverX64V3Clmul.Trace.add_ofNat_apply, Nat.add_assoc]
    have hrsp' : ∀ {S : SState} {m : MachineData}, Match env S m → S.reg .rsp = some (.ptr 0 8) →
        reg m .rsp = R := fun hm' hs ↦ (hm'.regs .rsp _ hs).trans (renv_rsp hrsp).symm |>.trans hrsp
    refine walk_then hp kR1_eq hwf ⟨trivial, trivial, trivial, trivial⟩ hpc hm ⟨?_, ?_, ?_, trivial⟩
    · rintro st' ⟨hm', ⟨hc1, -⟩, hpc'⟩
      rw [c_end] at hc1
      have hn0 : n ≠ 0 := by simp at hc1; omega
      have hk' := keep hm' hk0
      refine copy_r1 hp h hc0 hrem hrem0 n (j + 1) st' (by omega) (by omega) hpc'
        (by rw [← Nat.add_assoc]; exact copy_step h.fix hm' hwf rfl rfl hok0 (by decide) (by omega) hc)
        ((hk' .rax (by simp)).trans hrax) ((hm'.regs .rdx _ hdx0).trans hrdx1)
        ((hk' .rcx (by simp)).trans hrcx) ((hk' .rsi (by simp)).trans hrsi) ((hm'.regs .r8 _ h80).trans ?_)
        ((hk' .rdi (by simp)).trans hrdi) (hrsp' hm' hs0)
        (fun r hr ↦ (hk' r (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ hr))))).trans (hk r hr))
        (hm'.df.trans hdf)
      show BinOp.apply .add .W64 (BitVec.ofNat 64 73) (reg st.data .r8) = _
      rw [hr8, ProverX64V3Clmul.Trace.add_ofNat_apply]
      congr 1
      omega
    · rintro st' ⟨hm', ⟨hc1, hc2, -⟩, hpc'⟩
      rw [c_rest] at hc1
      rw [c_end] at hc2
      have hn0 : j + 1 = rem := by simp at hc2; omega
      have hlt : L - c0 < 4 := of_decide_eq_true hc1
      have hk' := keep hm' hk1
      refine .done _ ⟨hpc', (hk' .rax (by simp)).trans hrax, (hm'.regs .rcx _ hcx1).trans
        (copy_itByte h hc rfl), hrsp' hm' hs1, ?_,
        fun r hr ↦ (hk' r (List.mem_cons_of_mem _ hr)).trans (hk r hr), hm'.df.trans hdf⟩
      have := copy_step h.fix hm' hwf rfl rfl hok1 (by decide) (by omega) hc
      rwa [show c0 + j + 1 = L by omega] at this
    · rintro st' ⟨hm', ⟨hc1, hc2, -⟩, hpc'⟩
      rw [c_rest] at hc1
      rw [c_end] at hc2
      have hn0 : j + 1 = rem := by simp at hc2; omega
      have hge : ¬ L - c0 < 4 := of_decide_eq_false hc1
      have hk' := keep hm' hk2
      refine copy_r4 hp h ((L - (c0 + j + 1)) / 4) (c0 + j + 1) st' (by omega) (by omega) hpc'
        (copy_step h.fix hm' hwf rfl rfl hok2 (by decide) (by omega) hc) ((hk' .rax (by simp)).trans hrax)
        ((hm'.regs .rdx _ hdx2).trans (by rw [hrdx1, Nat.add_assoc])) ((hm'.regs .rcx _ hcx2).trans ?_)
        (hrsp' hm' hs2) (fun r hr ↦ (hk' r (List.mem_cons_of_mem _ hr)).trans (hk r hr)) (hm'.df.trans hdf)
      show BinOp.apply .add .W64 (BitVec.ofNat 64 1784) (BinOp.apply .add .W64 ((Sym.load 0 32 8).eval env)
        (BinOp.apply .mul .W64 ((Sym.bin .add .W64 (.reg .rdx) (.lit 1)).eval env) (BitVec.ofNat 64 584))) = _
      rw [hbv, hrdx1, ProverX64V3Clmul.Trace.mul_apply, ProverX64V3Clmul.Trace.add_apply,
        ProverX64V3Clmul.Trace.add_apply, outW_off, BitVec.add_comm, BitVec.add_assoc, ← BitVec.ofNat_add]
      congr 2
      omega


/-- **The scalar copy's head** (`L629`): from output `c0`, a multiple of `4` below `L`, the
remainder one at a time, then the rest four at a time. -/
theorem copy_r (hp : Placed code k) (h : CopyCtx R it b base L d0) {st0 st : MachineState} {c0 : Nat}
    (hc0 : c0 < L) (h4 : c0 % 4 = 0) (hpc : st.pc = Host.addrOf (k + 3879))
    (hc : Copied b base L d0 st.data.dmem c0) (hrax : reg st.data .rax = b)
    (hrcx : reg st.data .rcx = BitVec.ofNat 64 c0) (hrsp : reg st.data .rsp = R)
    (hk : ∀ r ∈ copyKeep, reg st.data r = reg st0.data r) (hdf : st.data.df = st0.data.df) :
    Eventually (step1 Host.exe) (CopyEnd (k := k) R b base L d0 st0) st := by
  have hL64 := h.fix.L64
  let env : Env := renv R st.data [(it, 1)] [0, 1]
  have hwf : env.WFRo := by
    refine Env.wf_of_ro ⟨⟨fun i hi ↦ hc.2.2 _ (h.fm i hi), h.fnw⟩,
      ⟨fun i hi ↦ hc.2.2 _ (h.itm.1 i hi), h.itnw⟩, trivial⟩ ?_
    intro r r' b1 b2 n1 n2 hr hne h1 h2
    have hr2 : r < 2 := (List.getElem?_eq_some_iff.mp h1).1
    exact absurd (show r ∈ [0, 1] by simp; omega) hr
  obtain ⟨hIt, hLv, hbv⟩ := copy_env h hc [(it, 1)] [0, 1]
  have hm : Match env copyR st.data := by
    refine match_ofMachine_ro ⟨rfl, rfl, trivial⟩ ⟨renv_rsp hrsp, trivial⟩ trivial trivial ⟨?_, trivial⟩
    show (Sym.load 0 72 8).eval env = it + BitVec.ofInt 64 0
    rw [hIt, ProverX64V3Clmul.Trace.add_ofInt_zero]
  have hrem : (Sym.bin .and .W64 LS' (.lit 3)).eval env = BitVec.ofNat 64 (L % 4) := by
    show BinOp.apply .and .W64 ((Sym.load 0 24 8).eval env) (BitVec.ofNat 64 3) = _
    rw [hLv, and3_ofNat L (by omega)]
  have c_rem : cRem0'.eval env = decide (L % 4 = 0) := by
    show CmpOp.apply .eq .W64 ((Sym.bin .and .W64 LS' (.lit 3)).eval env) (BitVec.ofNat 64 0) = _
    rw [hrem, ProverX64V3Clmul.Trace.eq_apply (by omega) (by decide)]
  have c_rest : cRest.eval env = decide (L - c0 < 4) :=
    rest_eval hc0 (by omega) (show env.regs .rcx = _ from hrcx) hLv
  obtain ⟨hs1, hcx1, hdx1, hm1, hk1, hs2, hdx2, hsi2, hdi2, h82, hm2, hk2⟩ := kR_S
  have keep : ∀ {S : SState} {m : MachineData} {rs : List Reg64}, Match env S m → keepsAll S rs = true →
      ∀ r ∈ rs, reg m r = reg st.data r :=
    fun hm' hk r hr ↦ reg_of_keepsAll (fun r v h ↦ hm'.regs r v h) hk hr
  have hrsp' : ∀ {S : SState} {m : MachineData}, Match env S m → S.reg .rsp = some (.ptr 0 8) →
      reg m .rsp = R := fun hm' hs ↦ (hm'.regs .rsp _ hs).trans (renv_rsp hrsp).symm |>.trans hrsp
  have hrcxv : (Sym.reg .rcx).eval env = BitVec.ofNat 64 c0 := hrcx
  refine walk_then hp kR_eq hwf ⟨trivial, trivial, trivial, trivial⟩ hpc hm ⟨?_, ?_, ?_, trivial⟩
  · rintro st' ⟨-, ⟨hc1, hc2, -⟩, -⟩
    rw [c_rest] at hc1
    rw [c_rem] at hc2
    have := of_decide_eq_true hc1
    have := of_decide_eq_true hc2
    omega
  · rintro st' ⟨hm', ⟨hc1, hc2, -⟩, hpc'⟩
    rw [c_rest] at hc1
    rw [c_rem] at hc2
    have := of_decide_eq_false hc1
    have := of_decide_eq_true hc2
    have hk' := keep hm' hk1
    refine copy_r4 hp h ((L - c0) / 4) c0 st' (by omega) (by omega) hpc' (by rw [hm'.dmem_eq_ro hwf hm1]; exact hc)
      ((hk' .rax (by simp)).trans hrax) ((hm'.regs .rdx _ hdx1).trans hrcxv)
      ((hm'.regs .rcx _ hcx1).trans ?_) (hrsp' hm' hs1)
      (fun r hr ↦ (hk' r (List.mem_cons_of_mem _ hr)).trans (hk r hr)) (hm'.df.trans hdf)
    show BinOp.apply .add .W64 (BitVec.ofNat 64 1784) (BinOp.apply .add .W64 ((Sym.load 0 32 8).eval env)
      (BinOp.apply .mul .W64 (reg st.data .rcx) (BitVec.ofNat 64 584))) = _
    rw [hbv, hrcx, ProverX64V3Clmul.Trace.mul_apply, ProverX64V3Clmul.Trace.add_apply,
      ProverX64V3Clmul.Trace.add_apply, outW_off, BitVec.add_comm, BitVec.add_assoc, ← BitVec.ofNat_add]
    congr 2
    omega
  · rintro st' ⟨hm', ⟨hc2, -⟩, hpc'⟩
    rw [c_rem] at hc2
    have hr0 : L % 4 ≠ 0 := of_decide_eq_false hc2
    have hk' := keep hm' hk2
    refine copy_r1 hp h (c0 := c0) (rem := L % 4) (by omega) (by omega) (by omega) (L % 4) 0 st' (by omega)
      (by omega) hpc' (by rw [hm'.dmem_eq_ro hwf hm2]; exact hc) ((hk' .rax (by simp)).trans hrax)
      ((hm'.regs .rdx _ hdx2).trans hrcxv) ((hk' .rcx (by simp)).trans hrcx)
      ((hm'.regs .rsi _ hsi2).trans ?_) ((hm'.regs .r8 _ h82).trans rfl) ((hm'.regs .rdi _ hdi2).trans ?_)
      (hrsp' hm' hs2) (fun r hr ↦ (hk' r (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr))).trans (hk r hr))
      (hm'.df.trans hdf)
    · show BinOp.apply .add .W64 (BitVec.ofNat 64 32) (BinOp.apply .add .W64
        (BinOp.apply .mul .W64 (reg st.data .rcx) (BitVec.ofNat 64 584)) ((Sym.load 0 32 8).eval env)) = _
      rw [hbv, hrcx, ProverX64V3Clmul.Trace.mul_apply, ProverX64V3Clmul.Trace.add_apply,
        ProverX64V3Clmul.Trace.add_apply, outW, BitVec.add_comm, BitVec.add_comm _ base, BitVec.add_assoc,
        ← BitVec.ofNat_add]
      congr 2
      omega
    · show BinOp.apply .add .W64 ((Sym.bin .and .W64 LS' (.lit 3)).eval env) (BinOp.apply .mul .W64
        (BinOp.apply .add .W64 ((Sym.bin .and .W64 LS' (.lit 3)).eval env) (BinOp.apply .mul .W64
          ((Sym.bin .and .W64 LS' (.lit 3)).eval env) (BitVec.ofNat 64 8))) (BitVec.ofNat 64 8)) = _
      rw [hrem, ProverX64V3Clmul.Trace.mul_apply, ProverX64V3Clmul.Trace.add_ofNat_apply,
        ProverX64V3Clmul.Trace.mul_apply, ProverX64V3Clmul.Trace.add_ofNat_apply]
      congr 1
      omega


omit [Host] in
/-- The outputs fit below `2 ^ 55`. -/
theorem CopyFix.L55 (hf : CopyFix b base L d0) : L < 2 ^ 55 := by
  have := hf.o64; omega

/-- **Four at a time, by vectors** (`L627`): from output `c`, a multiple of `4`, to `M = 4 ⌊L / 4⌋`;
then the remainder. -/
theorem copy_v4 (hp : Placed code k) (h : CopyCtx R it b base L d0) {st0 : MachineState} :
    ∀ n c (st : MachineState), c + 4 * n = 4 * (L / 4) → 0 < n → st.pc = Host.addrOf (k + 4316) →
      Copied b base L d0 st.data.dmem c → reg st.data .rax = b → reg st.data .rdx = BitVec.ofNat 64 c →
      reg st.data .rcx = BitVec.ofNat 64 (4 * (L / 4)) →
      reg st.data .rsi = outW base c + BitVec.ofNat 64 1752 → reg st.data .rsp = R →
      (∀ r ∈ copyKeep, reg st.data r = reg st0.data r) → st.data.df = st0.data.df →
      Eventually (step1 Host.exe) (CopyEnd (k := k) R b base L d0 st0) st
  | 0, _, _, _, hn, _, _, _, _, _, _, _, _, _ => absurd hn (Nat.lt_irrefl 0)
  | n + 1, c, st, hcn, _, hpc, hc, hrax, hrdx, hrcx, hrsi, hrsp, hk, hdf => by
    have hL64 := h.fix.L64
    let env : Env := renv R st.data [(it, 1), (outW base c, 1760), (b + BitVec.ofNat 64 (8 * c), 32)] [0, 1, 2]
    have hwf : env.WFRo := copy_wf h hc (s := c) (t := c) (by omega) (by decide) (by omega) (by decide)
    obtain ⟨hIt, hLv, -⟩ := copy_env h hc [(it, 1), (outW base c, 1760), (b + BitVec.ofNat 64 (8 * c), 32)]
      [0, 1, 2]
    have hm : Match env copyV4 st.data := by
      refine match_ofMachine_ro ⟨rfl, rfl, rfl, rfl, trivial⟩ ⟨renv_rsp hrsp, ?_, trivial⟩ trivial trivial
        ⟨?_, ?_, trivial⟩
      · show reg st.data .rsi = outW base c + BitVec.ofInt 64 1752
        rw [hrsi]; rfl
      · show (Sym.load 0 72 8).eval env = it + BitVec.ofInt 64 0
        rw [hIt, ProverX64V3Clmul.Trace.add_ofInt_zero]
      · show (addMul .rax .rdx 8).eval env = b + BitVec.ofNat 64 (8 * c) + BitVec.ofInt 64 0
        rw [addMul_eval (show env.regs .rax = b from hrax) (show env.regs .rdx = _ from hrdx),
          ProverX64V3Clmul.Trace.add_ofInt_zero]
    have c_end : cV4End.eval env = !decide (4 * (L / 4) = 4 + c) := by
      show (!CmpOp.apply .eq .W64 (reg st.data .rcx)
        (BinOp.apply .add .W64 (BitVec.ofNat 64 4) (reg st.data .rdx))) = _
      rw [hrcx, hrdx, ProverX64V3Clmul.Trace.add_ofNat_apply,
        ProverX64V3Clmul.Trace.eq_apply (by omega) (by omega)]
    have c_all : cAll.eval env = decide (L = 4 * (L / 4)) := by
      show CmpOp.apply .eq .W64 ((Sym.load 0 24 8).eval env) (reg st.data .rcx) = _
      rw [hLv, hrcx, ProverX64V3Clmul.Trace.eq_apply (by omega) (by omega)]
    obtain ⟨hs0, hsi0, hdx0, hok0, hk0, hs1, hcx1, hok1, hk1, hs2, hok2, hk2⟩ := kV4_S
    have keep : ∀ {S : SState} {m : MachineData} {rs : List Reg64}, Match env S m → keepsAll S rs = true →
        ∀ r ∈ rs, reg m r = reg st.data r :=
      fun hm' hk r hr ↦ reg_of_keepsAll (fun r v h ↦ hm'.regs r v h) hk hr
    have hrsp' : ∀ {S : SState} {m : MachineData}, Match env S m → S.reg .rsp = some (.ptr 0 8) →
        reg m .rsp = R := fun hm' hs ↦ (hm'.regs .rsp _ hs).trans (renv_rsp hrsp).symm |>.trans hrsp
    refine walk_then hp kV4_eq hwf ⟨trivial, trivial, trivial, trivial⟩ hpc hm ⟨?_, ?_, ?_, trivial⟩
    · rintro st' ⟨hm', ⟨hc1, -⟩, hpc'⟩
      rw [c_end] at hc1
      have hn0 : n ≠ 0 := by simp at hc1; omega
      have hk' := keep hm' hk0
      refine copy_v4 hp h n (c + 4) st' (by omega) (by omega) hpc'
        (copy_step h.fix hm' hwf rfl rfl hok0 (by decide) (by omega) hc) ((hk' .rax (by simp)).trans hrax)
        ((hm'.regs .rdx _ hdx0).trans ?_) ((hk' .rcx (by simp)).trans hrcx) ((hm'.regs .rsi _ hsi0).trans ?_)
        (hrsp' hm' hs0) (fun r hr ↦ (hk' r (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr))).trans (hk r hr))
        (hm'.df.trans hdf)
      · show BinOp.apply .add .W64 (BitVec.ofNat 64 4) (reg st.data .rdx) = _
        rw [hrdx, ProverX64V3Clmul.Trace.add_ofNat_apply, Nat.add_comm]
      · show outW base c + BitVec.ofInt 64 4088 = _
        rw [show BitVec.ofInt 64 4088 = BitVec.ofNat 64 4088 from rfl, outW_off, outW_off]
        congr 2
    · rintro st' ⟨hm', ⟨hc1, hc2, -⟩, hpc'⟩
      rw [c_all] at hc1
      rw [c_end] at hc2
      have hn0 : n = 0 := by simp at hc2; omega
      have hL4 : L = 4 * (L / 4) := of_decide_eq_true hc1
      have hk' := keep hm' hk1
      refine .done _ ⟨hpc', (hk' .rax (by simp)).trans hrax, (hm'.regs .rcx _ hcx1).trans
        (copy_itByte h hc rfl), hrsp' hm' hs1, ?_,
        fun r hr ↦ (hk' r (List.mem_cons_of_mem _ hr)).trans (hk r hr), hm'.df.trans hdf⟩
      have := copy_step h.fix hm' hwf rfl rfl hok1 (by decide) (by omega) hc
      rwa [show c + 4 = L by omega] at this
    · rintro st' ⟨hm', ⟨hc1, hc2, -⟩, hpc'⟩
      rw [c_all] at hc1
      rw [c_end] at hc2
      have hn0 : n = 0 := by simp at hc2; omega
      have hL4 : L ≠ 4 * (L / 4) := of_decide_eq_false hc1
      have hk' := keep hm' hk2
      refine copy_r hp h (c0 := c + 4) (by omega) (by omega) hpc'
        (copy_step h.fix hm' hwf rfl rfl hok2 (by decide) (by omega) hc) ((hk' .rax (by simp)).trans hrax)
        ((hk' .rcx (by simp)).trans (hrcx.trans (by rw [show 4 * (L / 4) = c + 4 by omega])))
        (hrsp' hm' hs2) (fun r hr ↦ (hk' r (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr))).trans (hk r hr))
        (hm'.df.trans hdf)

omit [Host] in
/-- `L`'s low byte, `L`'s word in the frame at `16` read one byte. -/
theorem low_byte {d : DataMem} {a : BitVec 64} {L : Nat} (h : WordAt d a 8 L) : wordOf d a 1 = L % 256 := by
  have e := h.2
  rw [show 8 = 1 + 7 from rfl, ProverX64V3Clmul.Pool.GPowers.wordOf_add] at e
  have := ProverX64V3Clmul.Pool.GPowers.wordOf_lt d a 1
  rw [← e]
  simp only [pow_one] at this ⊢
  omega

/-- **Sixteen at a time, by vectors** (`L623`): from output `c`, a multiple of `16`, to
`M = 16 ⌊L / 16⌋`; then four at a time or the remainder. -/
theorem copy_v16 (hp : Placed code k) (h : CopyCtx R it b base L d0) {st0 : MachineState} :
    ∀ n c (st : MachineState), c + 16 * n = 16 * (L / 16) → 0 < n → st.pc = Host.addrOf (k + 4265) →
      Copied b base L d0 st.data.dmem c → reg st.data .rax = b →
      reg st.data .rcx = BitVec.ofNat 64 (16 * (L / 16)) →
      reg st.data .rdx = BitVec.ofNat 64 (1168 * (L / 16)) → reg st.data .rdi = BitVec.ofNat 64 (73 * c) →
      reg st.data .rsi = b + BitVec.ofNat 64 (8 * c + 96) → reg st.data .rsp = R →
      (∀ r ∈ copyKeep, reg st.data r = reg st0.data r) → st.data.df = st0.data.df →
      Eventually (step1 Host.exe) (CopyEnd (k := k) R b base L d0 st0) st
  | 0, _, _, _, hn, _, _, _, _, _, _, _, _, _, _ => absurd hn (Nat.lt_irrefl 0)
  | n + 1, c, st, hcn, _, hpc, hc, hrax, hrcx, hrdx, hrdi, hrsi, hrsp, hk, hdf => by
    have hL64 := h.fix.L64
    have hL55 := h.fix.L55
    let env : Env := renv R st.data [(it, 1), (outW base c, 8768), (b + BitVec.ofNat 64 (8 * c), 128)]
      [0, 1, 2]
    have hwf : env.WFRo := copy_wf h hc (s := c) (t := c) (by omega) (by decide) (by omega) (by decide)
    obtain ⟨hIt, hLv, hbv⟩ := copy_env h hc [(it, 1), (outW base c, 8768),
      (b + BitVec.ofNat 64 (8 * c), 128)] [0, 1, 2]
    have hm : Match env copyV16 st.data := by
      refine match_ofMachine_ro ⟨rfl, rfl, rfl, rfl, trivial⟩ ⟨renv_rsp hrsp, ?_, trivial⟩ trivial trivial
        ⟨?_, ?_, trivial⟩
      · show reg st.data .rsi = b + BitVec.ofNat 64 (8 * c) + BitVec.ofInt 64 96
        rw [hrsi, show BitVec.ofInt 64 96 = BitVec.ofNat 64 96 from rfl, BitVec.add_assoc, ← BitVec.ofNat_add]
      · show (Sym.load 0 72 8).eval env = it + BitVec.ofInt 64 0
        rw [hIt, ProverX64V3Clmul.Trace.add_ofInt_zero]
      · show BinOp.apply .add .W64 ((Sym.load 0 32 8).eval env)
          (BinOp.apply .mul .W64 (reg st.data .rdi) (BitVec.ofNat 64 8)) = outW base c + BitVec.ofInt 64 (-32)
        have e : BitVec.ofNat 64 (584 * c + 32) + BitVec.ofInt 64 (-32) = BitVec.ofNat 64 (73 * c * 8) := by
          rw [show BitVec.ofInt 64 (-32) = -BitVec.ofNat 64 32 from rfl, ← BitVec.sub_eq_add_neg,
            show 584 * c + 32 = 73 * c * 8 + 32 by omega, BitVec.ofNat_add, BitVec.add_sub_cancel]
        rw [hbv, hrdi, ProverX64V3Clmul.Trace.mul_apply, ProverX64V3Clmul.Trace.add_apply, outW,
          BitVec.add_assoc, e]
    have c_end : cV16End.eval env = !decide (1168 * (L / 16) = 1168 + 73 * c) := by
      show (!CmpOp.apply .eq .W64 (reg st.data .rdx)
        (BinOp.apply .add .W64 (BitVec.ofNat 64 1168) (reg st.data .rdi))) = _
      rw [hrdx, hrdi, ProverX64V3Clmul.Trace.add_ofNat_apply,
        ProverX64V3Clmul.Trace.eq_apply (by omega) (by omega)]
    have c_all : cAll.eval env = decide (L = 16 * (L / 16)) := by
      show CmpOp.apply .eq .W64 ((Sym.load 0 24 8).eval env) (reg st.data .rcx) = _
      rw [hLv, hrcx, ProverX64V3Clmul.Trace.eq_apply (by omega) (by omega)]
    have c_low : cLow4.eval env = decide (L % 16 < 4) := by
      have hb : env.load 0 24 1 = BitVec.ofNat 64 (L % 256) := by
        rw [ProverX64V3Clmul.Trace.load_eq_wordOf', show env.base 0 + BitVec.ofNat 64 24 =
          R + BitVec.ofNat 64 16 from fr_add R 16]
        exact congrArg _ (low_byte (h.word hc (o := 16) (by decide) h.wL))
      show CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (env.load 0 24 1) (BitVec.ofNat 64 12))
        (BitVec.ofNat 64 0) = _
      rw [hb]
      simp only [CmpOp.apply, BinOp.apply, low, ext, Width.bits]
      rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj]
      simp only [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat]
      have e1 : L % 256 % 2 ^ 64 % 2 ^ 8 = L % 256 := by omega
      have e2 : (12 : Nat) % 2 ^ 64 % 2 ^ 8 = 12 := by decide
      rw [e1, e2, and12, show L % 256 % 16 = L % 16 by omega]
      have : 4 * (L % 16 / 4) < 256 := by omega
      rw [Nat.mod_eq_of_lt (show 4 * (L % 16 / 4) < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show 4 * (L % 16 / 4) < 2 ^ 8 by omega)]
      constructor <;> intro h' <;> omega
    obtain ⟨hs0, hsi0, hdi0, hok0, hk0, hs1, hcx1, hok1, hk1, hs2, hok2, hk2, hs3, hcx3, hdx3, hsi3, hok3,
      hk3⟩ := kV16_S
    have keep : ∀ {S : SState} {m : MachineData} {rs : List Reg64}, Match env S m → keepsAll S rs = true →
        ∀ r ∈ rs, reg m r = reg st.data r :=
      fun hm' hk r hr ↦ reg_of_keepsAll (fun r v h ↦ hm'.regs r v h) hk hr
    have hrsp' : ∀ {S : SState} {m : MachineData}, Match env S m → S.reg .rsp = some (.ptr 0 8) →
        reg m .rsp = R := fun hm' hs ↦ (hm'.regs .rsp _ hs).trans (renv_rsp hrsp).symm |>.trans hrsp
    have step : ∀ {S : SState} {m : MachineData}, Match env S m → copyOk 16 S = true →
        Copied b base L d0 m.dmem (c + 16) := fun hm' hok ↦
      copy_step h.fix hm' hwf rfl rfl hok (by decide) (by omega) hc
    refine walk_then hp kV16_eq hwf ⟨trivial, trivial, trivial, trivial, trivial⟩ hpc hm
      ⟨?_, ?_, ?_, ?_, trivial⟩
    · rintro st' ⟨hm', ⟨hc1, -⟩, hpc'⟩
      rw [c_end] at hc1
      have hn0 : n ≠ 0 := by simp at hc1; omega
      have hk' := keep hm' hk0
      refine copy_v16 hp h n (c + 16) st' (by omega) (by omega) hpc' (step hm' hok0)
        ((hk' .rax (by simp)).trans hrax) ((hk' .rcx (by simp)).trans hrcx) ((hk' .rdx (by simp)).trans hrdx)
        ((hm'.regs .rdi _ hdi0).trans ?_) ((hm'.regs .rsi _ hsi0).trans ?_) (hrsp' hm' hs0)
        (fun r hr ↦ (hk' r (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr)))).trans
          (hk r hr)) (hm'.df.trans hdf)
      · show BinOp.apply .add .W64 (BitVec.ofNat 64 1168) (reg st.data .rdi) = _
        rw [hrdi, ProverX64V3Clmul.Trace.add_ofNat_apply]
        congr 1; omega
      · show b + BitVec.ofNat 64 (8 * c) + BitVec.ofInt 64 224 = _
        rw [show BitVec.ofInt 64 224 = BitVec.ofNat 64 224 from rfl, BitVec.add_assoc, ← BitVec.ofNat_add]
        congr 2
    · rintro st' ⟨hm', ⟨hc1, hc2, -⟩, hpc'⟩
      rw [c_all] at hc1
      rw [c_end] at hc2
      have hn0 : n = 0 := by simp at hc2; omega
      have hL16 : L = 16 * (L / 16) := of_decide_eq_true hc1
      have hk' := keep hm' hk1
      refine .done _ ⟨hpc', (hk' .rax (by simp)).trans hrax, (hm'.regs .rcx _ hcx1).trans
        (copy_itByte h hc rfl), hrsp' hm' hs1, ?_,
        fun r hr ↦ (hk' r (List.mem_cons_of_mem _ hr)).trans (hk r hr), hm'.df.trans hdf⟩
      have := step hm' hok1
      rwa [show c + 16 = L by omega] at this
    · rintro st' ⟨hm', ⟨hc1, hc2, hc3, -⟩, hpc'⟩
      rw [c_low] at hc1
      rw [c_all] at hc2
      rw [c_end] at hc3
      have hn0 : n = 0 := by simp at hc3; omega
      have hne : L ≠ 16 * (L / 16) := of_decide_eq_false hc2
      have hk' := keep hm' hk2
      refine copy_r hp h (c0 := c + 16) (by omega) (by omega) hpc' (step hm' hok2)
        ((hk' .rax (by simp)).trans hrax)
        ((hk' .rcx (by simp)).trans (hrcx.trans (by rw [show 16 * (L / 16) = c + 16 by omega])))
        (hrsp' hm' hs2) (fun r hr ↦ (hk' r (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr))).trans (hk r hr))
        (hm'.df.trans hdf)
    · rintro st' ⟨hm', ⟨hc1, hc2, hc3, -⟩, hpc'⟩
      rw [c_low] at hc1
      rw [c_all] at hc2
      rw [c_end] at hc3
      have hn0 : n = 0 := by simp at hc3; omega
      have hlow : ¬ L % 16 < 4 := of_decide_eq_false hc1
      have hk' := keep hm' hk3
      refine copy_v4 hp h ((4 * (L / 4) - (c + 16)) / 4) (c + 16) st' (by omega) (by omega) hpc'
        (step hm' hok3) ((hk' .rax (by simp)).trans hrax) ((hm'.regs .rdx _ hdx3).trans ?_)
        ((hm'.regs .rcx _ hcx3).trans ?_) ((hm'.regs .rsi _ hsi3).trans ?_) (hrsp' hm' hs3)
        (fun r hr ↦ (hk' r (List.mem_cons_of_mem _ hr)).trans (hk r hr)) (hm'.df.trans hdf)
      · rw [show (Sym.reg .rcx).eval env = reg st.data .rcx from rfl, hrcx]
        congr 1; omega
      · show BinOp.apply .and .W64 (BitVec.ofNat 64 36028797018963964) ((Sym.load 0 24 8).eval env) = _
        rw [hLv]
        apply BitVec.eq_of_toNat_eq
        simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_and, BitVec.toNat_ofNat]
        rw [Nat.and_comm, Nat.mod_eq_of_lt (show L < 2 ^ 64 by omega),
          Nat.mod_eq_of_lt (show 36028797018963964 < 2 ^ 64 by decide),
          show (36028797018963964 : Nat) = 2 ^ 55 - 2 ^ 2 from rfl, and_mask hL55 (by decide)]
        rw [Nat.mod_eq_of_lt (by have := Nat.mul_div_le L 4; omega)]
        rfl
      · show BinOp.apply .add .W64 (BitVec.ofNat 64 1784) (BinOp.apply .add .W64 ((Sym.load 0 32 8).eval env)
          (BinOp.apply .mul .W64 (reg st.data .rcx) (BitVec.ofNat 64 584))) = _
        rw [hbv, hrcx, ProverX64V3Clmul.Trace.mul_apply, ProverX64V3Clmul.Trace.add_apply,
          ProverX64V3Clmul.Trace.add_apply, outW_off, BitVec.add_comm, BitVec.add_assoc, ← BitVec.ofNat_add]
        congr 2
        omega


/-- **The copy** (`3860`, after `__rust_alloc`): a null block, to `handle_alloc_error` (a stop);
else the `L ≥ 1` outputs' words copied to the block, by whichever loops `run` picks, to `L636`. -/
theorem copy_spec (hp : Placed code k) {st : MachineState} (hpc : st.pc = Host.addrOf (k + 3860))
    (hrsp : reg st.data .rsp = R) (hL : 0 < L)
    (hctx : reg st.data .rax ≠ 0 → CopyCtx R it (reg st.data .rax) base L st.data.dmem)
    (hfm : Mapped st.data.dmem (R - 8#64) 2456) (hfnw : NoWrap (R - 8#64) 2456)
    (hwL : WordAt st.data.dmem (R + 16#64) 8 L) (hwB : WordAt st.data.dmem (R + 24#64) 8 base.toNat)
    (hL55 : L < 2 ^ 55) :
    Eventually (step1 Host.exe) (fun st' ↦ ProverAsm.Runtime.AtStop st' ∨
      (reg st.data .rax ≠ 0 ∧
        CopyEnd (k := k) R (reg st.data .rax) base L st.data.dmem st st')) st := by
  set b := reg st.data .rax with hb
  let env : Env := renv R st.data [] [0]
  have hwf : env.WFRo := by
    refine Env.wf_of_ro ⟨⟨hfm, hfnw⟩, trivial⟩ ?_
    intro r r' b1 b2 n1 n2 hr hne h1 h2
    have : r < 1 := by simpa [env] using (List.getElem?_eq_some_iff.mp h1).1
    exact absurd (show r ∈ [0] by simp; omega) hr
  have hm : Match env copyA st.data :=
    match_ofMachine_ro ⟨rfl, trivial⟩ ⟨renv_rsp hrsp, trivial⟩ trivial trivial trivial
  have hLv : (Sym.load 0 24 8).eval env = BitVec.ofNat 64 L :=
    renv_word (o := 16) hwL
  have c_null : cNull.eval env = decide (b = 0) := by
    show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 b b) (BitVec.ofNat 64 0) = _
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.and_self, CmpOp.apply]
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
    rfl
  have c_lt4 : cLt4'.eval env = decide (L < 4) := by
    show CmpOp.apply .ult .W64 ((Sym.load 0 24 8).eval env) (BitVec.ofNat 64 4) = _
    rw [hLv, ProverX64V3Clmul.Trace.ult_apply (by omega) (by decide)]
  have c_ge16 : cGe16.eval env = !decide (L < 16) := by
    show (!CmpOp.apply .ult .W64 ((Sym.load 0 24 8).eval env) (BitVec.ofNat 64 16)) = _
    rw [hLv, ProverX64V3Clmul.Trace.ult_apply (by omega) (by decide)]
  obtain ⟨hs0, hm0, hs1, hcx1, hm1, hk1, hs2, hcx2, hdx2, hsi2, hdi2, hm2, hk2, hs3, hcx3, hdx3, hsi3,
    hm3, hk3, hs4, hcx4, hm4, hk4⟩ := kA_S
  have keep : ∀ {S : SState} {m : MachineData}, Match env S m → keepsAll S (.rax :: copyKeep) = true →
      ∀ r ∈ (Reg64.rax :: copyKeep), reg m r = reg st.data r :=
    fun hm' hk r hr ↦ reg_of_keepsAll (fun r v h ↦ hm'.regs r v h) hk hr
  have hrsp' : ∀ {S : SState} {m : MachineData}, Match env S m → S.reg .rsp = some (.ptr 0 8) →
      reg m .rsp = R := fun hm' hs ↦ (hm'.regs .rsp _ hs).trans (renv_rsp hrsp).symm |>.trans hrsp
  -- On from a loop's head, the memory and the registers as at the start.
  have go : ∀ {S : SState} {st' : MachineState}, Match env S st'.data → S.mem = [] →
      keepsAll S (.rax :: copyKeep) = true → b ≠ 0 →
      (CopyCtx R it b base L st'.data.dmem → Copied b base L st'.data.dmem st'.data.dmem 0 →
        reg st'.data .rax = b → (∀ r ∈ copyKeep, reg st'.data r = reg st.data r) →
        st'.data.df = st.data.df →
        Eventually (step1 Host.exe) (CopyEnd (k := k) R b base L st'.data.dmem st) st') →
      Eventually (step1 Host.exe) (fun st'' ↦ ProverAsm.Runtime.AtStop st'' ∨
        (b ≠ 0 ∧ CopyEnd (k := k) R b base L st.data.dmem st st'')) st' := by
    intro S st' hm' hmem hk hb0 cont
    have hd : st'.data.dmem = st.data.dmem := hm'.dmem_eq_ro hwf hmem
    have hk' := keep hm' hk
    refine (cont (hd ▸ hctx hb0) copied_zero ((hk' .rax (by simp)).trans rfl)
      (fun r hr ↦ hk' r (List.mem_cons_of_mem _ hr)) hm'.df).mono fun s h ↦ .inr ⟨hb0, ?_⟩
    rwa [hd] at h
  have e16 : mask16.eval env = BitVec.ofNat 64 (16 * (L / 16)) := by
    show BinOp.apply .and .W64 ((Sym.load 0 24 8).eval env) (BitVec.ofNat 64 36028797018963952) = _
    rw [hLv, show (36028797018963952 : Nat) = 2 ^ 55 - 2 ^ 4 from rfl, and_mask_apply hL55 (by decide)]
    rfl
  have e4 : mask4.eval env = BitVec.ofNat 64 (4 * (L / 4)) := by
    show BinOp.apply .and .W64 (BitVec.ofNat 64 36028797018963964) ((Sym.load 0 24 8).eval env) = _
    rw [hLv]
    have := and_mask_apply (L := L) (j := 2) hL55 (by decide)
    simp only [BinOp.apply, low_W64, ext_W64] at this ⊢
    rw [BitVec.and_comm]
    exact this
  have edx : (Sym.bin .mul .W64 (.bin .shr .W64 LS' (.lit 4)) (.lit 1168)).eval env =
      BitVec.ofNat 64 (1168 * (L / 16)) := by
    show BinOp.apply .mul .W64 (BinOp.apply .shr .W64 ((Sym.load 0 24 8).eval env) (BitVec.ofNat 64 4))
      (BitVec.ofNat 64 1168) = _
    rw [hLv, ProverX64V3Clmul.Trace.shr_apply (by omega) 4 (by decide), ProverX64V3Clmul.Trace.mul_apply]
    congr 1
    omega
  have esi : (Sym.bin .add .W64 (.lit 96) (.reg .rax)).eval env = b + BitVec.ofNat 64 (8 * 0 + 96) := by
    show BinOp.apply .add .W64 (BitVec.ofNat 64 96) b = _
    rw [ProverX64V3Clmul.Trace.add_apply, BitVec.add_comm]
  have e1784 : (Sym.bin .add .W64 (.lit 1784) baseS).eval env = outW base 0 + BitVec.ofNat 64 1752 := by
    show BinOp.apply .add .W64 (BitVec.ofNat 64 1784) ((Sym.load 0 (24 + 8) 8).eval env) = _
    rw [renv_word hwB, ProverX64V3Clmul.Trace.ofNat_toNat', ProverX64V3Clmul.Trace.add_apply, outW_off,
      BitVec.add_comm]
  refine walk_then hp kA_eq hwf ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩ hpc hm
    ⟨?_, ?_, ?_, ?_, ?_, trivial⟩
  · -- A null block: `handle_alloc_error`.
    rintro st1 ⟨hm', -, hpc1⟩
    have hfm1 : Mapped st1.data.dmem (R - 8#64) 2456 := by rw [hm'.dmem_eq_ro hwf hm0]; exact hfm
    let env1 : Env := Env.ofMachine st1.data [(R - 8#64, 2456)] (fun _ ↦ 0) (Host.addrOf (k + 4971)).toBitVec
    have hwf1 : env1.WF := Env.wf_of ⟨⟨hfm1, hfnw⟩, trivial⟩ (List.pairwise_singleton _ _)
    have hm1 : Match env1 scanFr st1.data := by
      refine match_ofMachine ⟨rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial trivial
      show reg st1.data .rsp = R - 8#64 + BitVec.ofInt 64 8
      rw [hrsp' hm' hs0, show BitVec.ofInt 64 8 = 8#64 from rfl, BitVec.sub_add_cancel]
    refine walk_then hp kE_eq hwf1.toWFRo ⟨rfl, trivial⟩ hpc1 hm1 ⟨?_, trivial⟩
    rintro st2 ⟨-, -, hpc2, -⟩
    exact .done _ (.inl ⟨_, by decide, hpc2⟩)
  · rintro st1 ⟨hm', ⟨hc1, hc2, -⟩, hpc1⟩
    rw [c_null] at hc2
    have hb0 : b ≠ 0 := of_decide_eq_false hc2
    exact go hm' hm1 hk1 hb0 fun hc hcp hax hkk hdf ↦ copy_r hp hc hL rfl hpc1 hcp hax
      ((hm'.regs .rcx _ hcx1).trans rfl) (hrsp' hm' hs1) (fun r hr ↦ rfl) rfl |>.mono fun s h ↦ by
        obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := h
        exact ⟨g1, g2, g3, g4, g5, fun r hr ↦ (g6 r hr).trans (hkk r hr), g7.trans hdf⟩
  · rintro st1 ⟨hm', ⟨hc1, -, hc3, hc4, -⟩, hpc1⟩
    rw [c_null] at hc4
    rw [c_ge16] at hc1
    have hb0 : b ≠ 0 := of_decide_eq_false hc4
    have h16 : ¬ L < 16 := by simpa using hc1
    exact go hm' hm2 hk2 hb0 fun hc hcp hax hkk hdf ↦ (copy_v16 hp hc (L / 16) 0 st1 (by omega) (by omega)
      hpc1 hcp hax ((hm'.regs .rcx _ hcx2).trans e16) ((hm'.regs .rdx _ hdx2).trans edx)
      ((hm'.regs .rdi _ hdi2).trans rfl) ((hm'.regs .rsi _ hsi2).trans esi) (hrsp' hm' hs2)
      (fun r hr ↦ rfl) rfl).mono fun s h ↦ by
        obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := h
        exact ⟨g1, g2, g3, g4, g5, fun r hr ↦ (g6 r hr).trans (hkk r hr), g7.trans hdf⟩
  · rintro st1 ⟨hm', ⟨hc1, -, hc3, hc4, -⟩, hpc1⟩
    rw [c_null] at hc4
    rw [c_ge16] at hc1
    rw [c_lt4] at hc3
    have hb0 : b ≠ 0 := of_decide_eq_false hc4
    have h16 : L < 16 := by simpa using hc1
    have h4 : ¬ L < 4 := of_decide_eq_false hc3
    exact go hm' hm3 hk3 hb0 fun hc hcp hax hkk hdf ↦ (copy_v4 hp hc (L / 4) 0 st1 (by omega) (by omega)
      hpc1 hcp hax ((hm'.regs .rdx _ hdx3).trans rfl) ((hm'.regs .rcx _ hcx3).trans e4)
      ((hm'.regs .rsi _ hsi3).trans e1784) (hrsp' hm' hs3) (fun r hr ↦ rfl) rfl).mono fun s h ↦ by
        obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := h
        exact ⟨g1, g2, g3, g4, g5, fun r hr ↦ (g6 r hr).trans (hkk r hr), g7.trans hdf⟩
  · rintro st1 ⟨hm', ⟨-, -, hc4, -⟩, hpc1⟩
    rw [c_null] at hc4
    have hb0 : b ≠ 0 := of_decide_eq_false hc4
    exact go hm' hm4 hk4 hb0 fun hc hcp hax hkk hdf ↦ copy_r hp hc hL rfl hpc1 hcp hax
      ((hm'.regs .rcx _ hcx4).trans rfl) (hrsp' hm' hs4) (fun r hr ↦ rfl) rfl |>.mono fun s h ↦ by
        obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := h
        exact ⟨g1, g2, g3, g4, g5, fun r hr ↦ (g6 r hr).trans (hkk r hr), g7.trans hdf⟩

end

end

end ProverX64V3Clmul.Pool.FinishCall.Cnt
