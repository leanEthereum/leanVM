module

public import ProverAsm.Layout.FillJob.Jump.StepKit
public import ProverAsm.Layout.FillJob.Block.Next
public import ProverAsm.Bus.X64.LayoutTables.Leaf
public meta import ProverAsm.Bus.X64.LayoutTables.Leaf
public meta import ProverAsm.Layout.FillJob.Jump.StepKit
public meta import ProverAsm.Layout.FillJob.Block.Buf

/-!
# `JUMP`'s block closure: the backward pass

`cV` (after `F64::inv` of the product) reaches the backward pass's head `cB` with RSI the block's row count
(`cV_step`). Each turn from `cB` (RSI `i`) handles row `i - 1`: its condition `c` (column `5`) zero, the hint
`0` and RAX kept; else the hint `W · RAX` (column `W` holds the product of the conditions before the row, RAX the
inverse of the product up to it), RAX times `c`. It goes back to `cB` (RSI `i - 1`) or, at row `0`, to the end
`cE` with the block in the buffer (`cB_step`).

The turn's stores are 33 slots from region-0 offset `3416`, indexed by RSI (`back_buf`); the rest of the buffer
is untouched.
-/

namespace ProverAsm.Layout.FillJob.Jump

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64 (gPowTablesLabel)
open ProverAsm.Model.Witness.Tables
open ProverAsm.Layout.FillJob.Block
open ProverAsm.Bus.X64.LayoutTables (untouched untouched_same)
open ProverAsm.Contract.Layout.FillJobJump (code frameSize bufOff FrameAt)
open LeanVM.Parameters (K)

set_option Elab.async false

@[expose] public section

/-! ## The model -/

section
variable {a : FillArgs} {t i : Nat}

theorem cellOf_get {N : Nat} (buf : Buf N) {c k : Nat} (hc : c < N) (hk : k < runRows) :
    cellOf buf c k = buf[c][k] := by
  simp [cellOf, hc, hk]

/-- Column `5` of row `i - 1`, past the forward pass: the row's condition. -/
theorem bwd_cond (h1 : 1 ≤ i) (hl : i ≤ blen a t) : cellOf (bwd a t i) 5 (i - 1) = cond a t (i - 1) := by
  have hb := blen_le a t
  rw [cellOf_get _ (by decide) (by unfold runRows at *; omega), bwd_get a t i 5 (by decide) _
    (by unfold runRows at *; omega), ite_eq_right (by simp [jumpW]), fwd_get a t _ 5 (by decide) _
    (by unfold runRows at *; omega), ite_eq_left (by omega), jumpRow_getD, ite_eq_right (by simp [jumpW])]
  rfl

/-- Column `W` of row `i - 1`, past the forward pass: the product of the conditions before it. -/
theorem bwd_W (h1 : 1 ≤ i) (hl : i ≤ blen a t) :
    cellOf (bwd a t i) 12 (i - 1) = prefProd (cond a t) (i - 1) := by
  have hb := blen_le a t
  rw [cellOf_get _ (by decide) (by unfold runRows at *; omega), bwd_get a t i 12 (by decide) _
    (by unfold runRows at *; omega), ite_eq_right (by omega), fwd_get a t _ 12 (by decide) _
    (by unfold runRows at *; omega), ite_eq_left (by omega), jumpRow_getD, ite_eq_left (show 12 = jumpW from rfl)]

/-- **A turn of the backward pass**: row `i - 1`'s hint written. -/
theorem bwd_step (h1 : 1 ≤ i) (hl : i ≤ blen a t) {c k : Nat} (hc : c < 14) (hk : k < 32) :
    cellOf (bwd a t (i - 1)) c k =
      if c = 12 ∧ k = i - 1 then invOrZero (cond a t (i - 1)) else cellOf (bwd a t i) c k := by
  have hk' : k < runRows := hk
  rw [cellOf_get _ hc hk', cellOf_get _ hc hk', bwd_get a t _ c hc k hk', bwd_get a t _ c hc k hk']
  by_cases h : c = 12 ∧ k = i - 1
  · rw [ite_eq_left (by simp only [jumpW]; omega), ite_eq_left h, h.2]
  · rw [ite_eq_right h]
    by_cases h' : c = jumpW ∧ i - 1 ≤ k ∧ k < blen a t
    · rw [ite_eq_left h', ite_eq_left (by simp only [jumpW] at h' ⊢; omega)]
    · rw [ite_eq_right h', ite_eq_right (by simp only [jumpW] at h' ⊢; omega)]

theorem bwd_len : bwd a t (blen a t) = fwd a t (blen a t) := by
  apply Vector.ext
  intro c hc
  apply Vector.ext
  intro k hk
  rw [bwd_get a t _ c hc k hk, ite_eq_right (by omega)]

end

/-! ## The stores -/

section
variable [Kraken.Labels] {m0 : MachineData}

omit [Kraken.Labels] in
theorem buf_addr (n : Nat) :
    rspOf m0 + BitVec.ofNat 64 bufOff + BitVec.ofNat 64 n = Fragment.fragBase m0 + BitVec.ofNat 64 (352 + n) := by
  unfold Fragment.fragBase
  rw [show 352 + n = 8 + (bufOff + n) from by simp only [bufOff]; omega, BitVec.ofNat_add, ← BitVec.add_assoc,
    BitVec.sub_add_cancel, BitVec.ofNat_add, BitVec.add_assoc]

/-- A buffer word's load from region 0. -/
theorem buf_load {E : Env} (hr0 : E.regions[0]? = some (Fragment.fragBase m0, frameSize + 8)) {buf : Buf 14}
    (hbuf : BufB E.mem0 (rspOf m0 + BitVec.ofNat 64 bufOff) buf) {c k : Nat} (hc : c < 14) (hk : k < 32) :
    E.load 0 (352 + 256 * c + 8 * k) 8 = kWord (cellOf buf c k) :=
  load8_of_bytes fun u hu => by
    rw [Env.base_eq hr0, show 352 + 256 * c + 8 * k + u = 352 + (256 * c + 8 * k + u) by omega, ← buf_addr]
    exact hbuf c hc k hk u hu

/-- **The backward pass's stores**: 33 slots from offset `3416` indexed by `x = j + 1`, `v` (the word of `w`) at
row `j`'s cell of column `W`; the rest of the buffer untouched. -/
theorem back_buf {E : Env} {Sy : SState} {d : MachineData} (hm : Match E Sy d)
    (hr0 : E.regions[0]? = some (Fragment.fragBase m0, frameSize + 8)) {buf buf' : Buf 14}
    (hbuf : BufB E.mem0 (rspOf m0 + BitVec.ofNat 64 bufOff) buf) {x v : Sym}
    (hs : (List.range 33).all (slotOk Sy.mem 0 3416 x v) = true) (hu1 : untouched Sy 0 352 3064 = true)
    (hu2 : untouched Sy 0 3680 256 = true) {j : Nat} (hj : j < 32) (hx : x.eval E = BitVec.ofNat 64 (j + 1))
    {w : K} (hv : v.eval E = kWord w)
    (hnew : ∀ c < 14, ∀ k < 32, cellOf buf' c k = if c = 12 ∧ k = j then w else cellOf buf c k) :
    BufB d.dmem (rspOf m0 + BitVec.ofNat 64 bufOff) buf' := by
  intro c hc k hk u hu
  have hk' : k < 32 := hk
  have hsl : ∀ s < 33, ∀ u < 8, d.dmem.get? (Fragment.fragBase m0 + BitVec.ofNat 64 (3416 + 8 * s + u)) =
      some (Sym.byteOf (if x.eval E = BitVec.ofNat 64 s then v.eval E else E.load 0 (3416 + 8 * s) 8) u) :=
    fun s hs' u hu => slotStore_byte hm hr0 (List.all_eq_true.mp hs s (List.mem_range.mpr hs')) hu
      (by simp only [frameSize]; omega)
  have hne : ∀ s < 33, s ≠ j + 1 → x.eval E ≠ BitVec.ofNat 64 s := fun s hs' hsj h => by
    rw [hx] at h
    have := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat] at this
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
    omega
  rw [buf_addr, hnew c hc k hk']
  by_cases h12 : c = 12
  · subst h12
    rw [show 352 + (256 * 12 + 8 * k + u) = 3416 + 8 * (k + 1) + u by omega, hsl (k + 1) (by omega) u hu]
    by_cases hkj : k = j
    · subst hkj
      rw [ite_eq_left hx, ite_eq_left ⟨rfl, rfl⟩, hv]
    · rw [ite_eq_right (hne _ (by omega) (by omega)), ite_eq_right (fun h => hkj h.2),
        show 3416 + 8 * (k + 1) = 352 + 256 * 12 + 8 * k by omega, buf_load hr0 hbuf (by decide) hk']
  rw [ite_eq_right (fun h => h12 h.1)]
  by_cases h11 : c = 11 ∧ k = 31
  · obtain ⟨rfl, rfl⟩ := h11
    rw [show 352 + (256 * 11 + 8 * 31 + u) = 3416 + 8 * 0 + u by omega, hsl 0 (by omega) u hu,
      ite_eq_right (hne 0 (by omega) (by omega)), show 3416 + 8 * 0 = 352 + 256 * 11 + 8 * 31 by omega,
      buf_load hr0 hbuf (by decide) (by decide)]
  have hold := hbuf c hc k hk u hu
  rw [buf_addr] at hold
  by_cases hlo : c < 12
  · have hs := untouched_same hm hr0 (o := 352) (n := 3064) (by simp only [frameSize]; omega) hu1
      (256 * c + 8 * k + u) (by omega)
    rw [addr_add] at hs
    rw [hs, ← hold]
  · have hs := untouched_same hm hr0 (o := 3680) (n := 256) (by simp only [frameSize]; omega) hu2
      (256 * c + 8 * k + u - 3328) (by omega)
    rw [addr_add, show 3680 + (256 * c + 8 * k + u - 3328) = 352 + (256 * c + 8 * k + u) by omega] at hs
    rw [hs, ← hold]

/-- **A buffer untouched by a leaf.** -/
theorem buf_same {E : Env} {Sy : SState} {d : MachineData} (hm : Match E Sy d)
    (hr0 : E.regions[0]? = some (Fragment.fragBase m0, frameSize + 8)) {buf : Buf 14}
    (hbuf : BufB E.mem0 (rspOf m0 + BitVec.ofNat 64 bufOff) buf) (hu : untouched Sy 0 352 3584 = true) :
    BufB d.dmem (rspOf m0 + BitVec.ofNat 64 bufOff) buf := by
  intro c hc k hk u hu'
  have hk' : k < 32 := hk
  have hold := hbuf c hc k hk u hu'
  rw [buf_addr] at hold ⊢
  have hs := untouched_same hm hr0 (o := 352) (n := 3584) (by simp only [frameSize]; omega) hu
    (256 * c + 8 * k + u) (by omega)
  rw [addr_add] at hs
  rw [hs, ← hold]

end

/-! ## The conditions -/

section
variable [Kraken.Labels] (E : Env)

theorem eval_rsi (h : 1 ≤ (E.vars 106).toNat) : (rsiS.eval E).toNat = (E.vars 106).toNat - 1 := by
  show (BinOp.apply .sub .W64 (E.vars 106) (BitVec.ofNat 64 1)).toNat = _
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_sub, BitVec.toNat_ofNat]
  have := (E.vars 106).isLt
  omega

theorem eval_rsiC (h : 1 ≤ (E.vars 106).toNat) :
    (SBool.cmp .eq .W64 rsiS (.lit 0)).eval E = decide ((E.vars 106).toNat = 1) := by
  show CmpOp.apply .eq .W64 (rsiS.eval E) (BitVec.ofNat 64 0) = _
  have hr := eval_rsi E h
  simp only [CmpOp.apply, low_W64]
  by_cases h1 : (E.vars 106).toNat = 1
  · rw [decide_eq_true h1, beq_iff_eq]
    exact BitVec.eq_of_toNat_eq (by rw [hr, h1]; rfl)
  · rw [decide_eq_false h1, beq_eq_false_iff_ne]
    intro he
    have := congrArg BitVec.toNat he
    rw [hr] at this
    simp only [BitVec.toNat_ofNat] at this
    omega

theorem eval_cz :
    (SBool.cmp .eq .W64 (.bin .and .W64 xC xC) (.lit 0)).eval E = decide (xC.eval E = 0) := by
  show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (xC.eval E) (xC.eval E)) (BitVec.ofNat 64 0) = _
  simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self]
  by_cases h : xC.eval E = 0
  · rw [decide_eq_true h, h]
    rfl
  · rw [decide_eq_false h, beq_eq_false_iff_ne]
    exact h

theorem eval_idx (h : (E.vars 106).toNat < 33) :
    ((Sym.bin .mul .W64 (.var 106) (.lit 8)).eval E).toNat = 8 * (E.vars 106).toNat := by
  show (BinOp.apply .mul .W64 (E.vars 106) (BitVec.ofNat 64 8)).toNat = _
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_mul, BitVec.toNat_ofNat]
  omega

end

theorem kWord_zero : kWord 0 = 0#64 := rfl

theorem prefProd_succ (cs : Nat → K) (j : Nat) :
    prefProd cs (j + 1) = if cs j = 0 then prefProd cs j else prefProd cs j * cs j := rfl

/-! ## The steps -/

section
variable [Host] {k : Nat} {J : Job} {Fresh : BitVec 64 → Prop} {d0 : DataMem}

/-- **`cB`'s bounds**: RSI below `33`, the reduction's constant at `240(%rsp)` and the lookup 16-byte aligned. -/
theorem cB_bounds
    (hJ : FillBlockPre J.rt J.S frameSize bufOff .jump FrameAt J.T J.tbs J.off J.y J.a Fresh d0 J.σ0 J.lines J.t J.m0)
    (hS8 : 8 ≤ J.S) {g' : Nat → BitVec 64} {d : MachineData} (h17 : g' 17 = Fragment.fragBase J.m0)
    (h26 : g' 26 = addrOf ".LCPI426_0") (h106 : (g' 106).toNat < 33) :
    ∀ q ∈ cB.bounds, (q.1.eval (cB.envAt k g' d)).toNat < q.2 := by
  have hb0 : (cB.envAt k g' d).base 0 = g' 17 := Env.base_eq (n := 3936) (by
    show (cB.regions g')[0]? = _
    rw [Cut.regions_get]
    rfl)
  have hb9 : (cB.envAt k g' d).base 9 = g' 26 := Env.base_eq (n := 16) (by
    show (cB.regions g')[9]? = _
    rw [Cut.regions_get]
    rfl)
  have hstk := hJ.2.2.2.2.1
  have hnw : NoWrap (rspOf J.m0) frameSize := hJ.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h16 : (rspOf J.m0).toNat % 16 = 0 := hJ.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hinv := hJ.2.1
  have hal : (addrOf ".LCPI426_0").toNat % 16 = 0 := by
    have := (hinv.2.2.2.2.2.1 _ (List.mem_append_left _ (List.mem_append_left _ lut_mem))).2
    rwa [show ProverAsm.Statement.tableAlign ".LCPI426_0" = 16 by decide] at this
  have hand : ∀ x : BitVec 64, (BinOp.apply .and .W64 x (BitVec.ofNat 64 15)).toNat = x.toNat % 16 := fun x => by
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_and, BitVec.toNat_ofNat]
    rw [show (15 : Nat) % 2 ^ 64 = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  intro q hq
  simp only [cB, alignFactAt, alignFact, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact h106
  · show (BinOp.apply .and .W64 ((cB.envAt k g' d).base 0 + BitVec.ofInt 64 248) (BitVec.ofNat 64 (16 - 1))).toNat < 1
    rw [hand, hb0, h17, show BitVec.ofInt 64 248 = BitVec.ofNat 64 248 from rfl]
    have hS0 := hstk.1
    have hfb := Fragment.fragBase_toNat (m := J.m0) (by omega)
    unfold NoWrap at hnw
    rw [BitVec.toNat_add, hfb, BitVec.toNat_ofNat]
    simp only [frameSize] at hnw
    rw [Nat.mod_eq_of_lt (a := 248) (by decide),
      Nat.mod_eq_of_lt (a := (rspOf J.m0).toNat - 8 + 248) (b := 2 ^ 64) (by omega)]
    omega
  · show (BinOp.apply .and .W64 ((cB.envAt k g' d).base 9 + BitVec.ofInt 64 0) (BitVec.ofNat 64 (16 - 1))).toNat < 1
    rw [hand, hb9, h26, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, hal]
    decide

/-- **A leaf from a cut with the backward pass's regions at one with them** (`cB`, `cE`): `next_same` with the
frame's and `TABLES`' bases kept. -/
theorem back_at {A B : Cut2} {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st st' : MachineState} (hA : At2 k J.m0 8 J.Out H0 A P g st) {Sy : SState}
    (hm : Match (A.envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + B.i)) {σ : List (Nat × Sym)}
    (hok : edgeOk2 σ A B 10 Sy dirtyAll = true) (hAr : A.rs = cB.rs) (hBr : B.rs = cB.rs)
    (hdA : A.dirty = dirtyAll) (hdB : B.dirty = dirtyAll) (hal : B.aliases = [])
    (h17 : sv σ 17 = .var 17) (h22 : sv σ 22 = .var 22)
    (hbd : ∀ q ∈ B.bounds, (q.1.eval (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data)).toNat < q.2)
    (hP : P' (gOf σ (A.envAt k g st.data)) st'.data) :
    At2 k J.m0 8 J.Out H0 B P' (gOf σ (A.envAt k g st.data)) st' :=
  next_same hA hm hpc hok (by rw [hBr]; decide) hdA hdB (fun q hq => by
    simp only [dirtyAll, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact ⟨17, 3936, by rw [hAr]; rfl, by rw [hBr]; rfl, h17⟩
    · exact ⟨22, 56, by rw [hAr]; rfl, by rw [hBr]; rfl, h22⟩)
    (by rw [hal]; nofun) hbd hP

omit [Host] in
theorem keep17 {σ : List (Nat × Sym)} (h : keepOk σ = true) : sv σ 17 = .var 17 :=
  beq_iff_eq.mp (List.all_eq_true.mp h 17 (by decide))

omit [Host] in
theorem keep22 {σ : List (Nat × Sym)} (h : keepOk σ = true) : sv σ 22 = .var 22 :=
  beq_iff_eq.mp (List.all_eq_true.mp h 22 (by decide))

omit [Host] in
/-- The trace has rows from block `t`'s first when the block has one. -/
theorem trace_lt {a : FillArgs} {t : Nat} (h : 0 < blen a t) : t * runRows < a.trace.jump.size := by
  unfold blen at h
  omega

/-- **The backward pass's head** `cB`: one turn, to `cB` again or, after row `0`, to the end. -/
theorem cB_step (hp : Placed code k)
    (hJ : FillBlockPre J.rt J.S frameSize bufOff .jump FrameAt J.T J.tbs J.off J.y J.a Fresh d0 J.σ0 J.lines J.t J.m0)
    (hS8 : 8 ≤ J.S) : StepOk k J 54 := by
  intro g st hA
  change At2 k J.m0 8 J.Out H0 cB (BAt J) g st at hA
  obtain ⟨hc, h1, hle, hbuf, h100⟩ := hA.p
  set E := cB.envAt k g st.data with hE
  have hlen := blen_le J.a J.t
  have hlen' : J.len ≤ 32 := hlen
  have hr0 := Fragment.region0 hA (size := frameSize) rfl st.data
  have h17 : g 17 = Fragment.fragBase J.m0 := Fragment.base17 hA
  have h22 : g 22 = addrOf gPowTablesLabel := hc.2.2 22 (by decide)
  have h26 : g 26 = addrOf ".LCPI426_0" := hc.2.2 26 (by decide)
  obtain ⟨hl0, hl8⟩ := lut_loads hJ hS8 hA rfl rfl rfl rfl h22 h26
  have hbufE : BufB E.mem0 (rspOf J.m0 + BitVec.ofNat 64 bufOff) (bwd J.a J.t (g 106).toNat) := hbuf
  have hv106 : E.vars 106 = g 106 := rfl
  have hi33 : (E.vars 106).toNat < 33 := show (g 106).toNat < 33 by omega
  have hxC : xC.eval E = kWord (cond J.a J.t ((g 106).toNat - 1)) := by
    show E.load 0 (1624 + _) 8 = _
    rw [eval_idx E hi33, hv106, show 1624 + 8 * (g 106).toNat = 352 + 256 * 5 + 8 * ((g 106).toNat - 1) by omega,
      buf_load hr0 hbufE (by decide) (by omega), bwd_cond h1 hle]
  have hxW : xW.eval E = kWord (prefProd (cond J.a J.t) ((g 106).toNat - 1)) := by
    show E.load 0 (3416 + _) 8 = _
    rw [eval_idx E hi33, hv106,
      show 3416 + 8 * (g 106).toNat = 352 + 256 * 12 + 8 * ((g 106).toNat - 1) by omega,
      buf_load hr0 hbufE (by decide) (by omega), bwd_W h1 hle]
  have hx106 : (Sym.var 106).eval E = BitVec.ofNat 64 ((g 106).toNat - 1 + 1) := by
    rw [Nat.sub_add_cancel h1]
    show g 106 = _
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hmul : ∀ a b, (mulR 9 a b).eval E = ProverAsm.FieldE.mul64 (a.eval E) (b.eval E) := eval_mulR E hl0 hl8
  have hpp := ProverAsm.Model.Witness.Tables.prefProd_ne_zero (cond J.a J.t) ((g 106).toNat - 1)
  have hsucc := prefProd_succ (cond J.a J.t) ((g 106).toNat - 1)
  rw [Nat.sub_add_cancel h1] at hsucc
  obtain ⟨⟨hw0, hw1⟩, -⟩ := by simpa only [Bool.and_eq_true] using wB_writes
  obtain ⟨hs0, hs1⟩ := by simpa only [Bool.and_eq_true] using wB_slots
  obtain ⟨⟨⟨⟨hu01, hu02⟩, hu11⟩, hu12⟩, -⟩ := by simpa only [Bool.and_eq_true] using wB_untouched
  obtain ⟨⟨hkB0, hkE0⟩, hsv0⟩ := by simpa only [Bool.and_eq_true] using σB0
  obtain ⟨⟨hkB1, hkE1⟩, hsv1⟩ := by simpa only [Bool.and_eq_true] using σB1
  have hlt : J.t * runRows < J.a.trace.jump.size := trace_lt (show 0 < J.len by omega)
  -- the next head's facts, from a leaf with `σ` keeping the frame's and the start's ghosts
  have toB : ∀ {Sy : SState} {st1 : MachineState} {σ : List (Nat × Sym)}, Match E Sy st1.data →
      writesWithin Sy [(0, 0, frameSize + 8)] = true → st1.pc = Host.addrOf (k + cB.i) →
      edgeOk2 σ cB cB 10 Sy dirtyAll = true → keepOk σ = true → 2 ≤ (g 106).toNat →
      ((gOf σ E 106).toNat = (g 106).toNat - 1) →
      J.BufIs st1.data (bwd J.a J.t ((g 106).toNat - 1)) →
      gOf σ E 100 = kWord (prefProd (cond J.a J.t) ((g 106).toNat - 1))⁻¹ →
      Eventually (step1 Host.exe) (fun st' ↦ Q k J st' ∨ ∃ n' g',
        At2 k J.m0 8 J.Out H0 (node n') (fact J n') g' st' ∧ μ J n' g' st'.data < μ J 54 g st.data) st1 := by
    intro Sy st1 σ hm hw hpc hok hk h2 h106 hb h100'
    have h106' : (gOf σ (cB.envAt k g st.data) 106).toNat = (g 106).toNat - 1 := h106
    have hg : ∀ x ∈ 17 :: keepG, gOf σ E x = g x := fun x hx => gOf_keep hk hx
    refine .done _ (.inr ⟨54, _, back_at hA hm hpc hok rfl rfl rfl rfl rfl (keep17 hk) (keep22 hk)
      (cB_bounds hJ hS8 ((hg 17 (by decide)).trans h17) ((hg 26 (by decide)).trans h26) (by omega))
      ⟨common_leaf_pre hJ hS8 hA rfl hc hm hw fun x hx => hg x (List.mem_cons_of_mem _ hx), by omega, by omega,
        by rw [h106]; exact hb, by rw [h106]; exact h100'⟩, ?_⟩)
    show (gOf σ E 106).toNat + 2 < (g 106).toNat + 2
    omega
  -- the end, from a leaf at row `0`
  have toE : ∀ {Sy : SState} {st1 : MachineState} {σ : List (Nat × Sym)}, Match E Sy st1.data →
      writesWithin Sy [(0, 0, frameSize + 8)] = true → st1.pc = Host.addrOf (k + cE.i) →
      edgeOk2 σ cB cE 10 Sy dirtyAll = true → keepOk σ = true → (g 106).toNat = 1 →
      J.BufIs st1.data (bwd J.a J.t 0) →
      Eventually (step1 Host.exe) (fun st' ↦ Q k J st' ∨ ∃ n' g',
        At2 k J.m0 8 J.Out H0 (node n') (fact J n') g' st' ∧ μ J n' g' st'.data < μ J 54 g st.data) st1 := by
    intro Sy st1 σ hm hw hpc hok hk h106 hb
    have hg : ∀ x ∈ 17 :: keepG, gOf σ E x = g x := fun x hx => gOf_keep hk hx
    refine .done _ (.inr ⟨57, _, back_at hA hm hpc hok rfl rfl rfl rfl rfl (keep17 hk) (keep22 hk) (by nofun)
      ⟨common_leaf_pre hJ hS8 hA rfl hc hm hw fun x hx => hg x (List.mem_cons_of_mem _ hx), ?_⟩, ?_⟩)
    · rw [blockOut_lt hlt]
      exact hb
    · show 0 < (g 106).toNat + 2
      omega
  have h1' : 1 ≤ (E.vars 106).toNat := h1
  have hz : ∀ {b : Bool}, (SBool.cmp .eq .W64 (.bin .and .W64 xC xC) (.lit 0)).eval E = b →
      (cond J.a J.t ((g 106).toNat - 1) = 0 ↔ b = true) := fun {b} h => by
    rw [eval_cz E] at h
    rw [← h, decide_eq_true_iff, hxC]
    exact ⟨fun h0 => by rw [h0]; rfl, fun h0 => kWord_inj (h0.trans kWord_zero.symm)⟩
  have hr : ∀ {b : Bool}, (SBool.cmp .eq .W64 rsiS (.lit 0)).eval E = b → ((g 106).toNat = 1 ↔ b = true) :=
    fun {b} h => by
      rw [eval_rsiC E h1'] at h
      rw [← h, decide_eq_true_iff]
      rfl
  have hrn : ∀ {b : Bool}, (SBool.not (SBool.cmp .eq .W64 rsiS (.lit 0))).eval E = b →
      ((g 106).toNat = 1 ↔ b = false) := fun {b} h => by
    have h' : (SBool.cmp .eq .W64 rsiS (.lit 0)).eval E = !b := by
      rw [← h]
      show _ = !!_
      rw [Bool.not_not]
    rw [hr h']
    cases b <;> simp
  refine hA.walk hp wB ⟨trivial, trivial, trivial, trivial, trivial⟩
    ⟨fun st1 hl => ?_, fun st1 hl => ?_, fun st1 hl => ?_, fun st1 hl => ?_, trivial⟩
  · -- row `0`, condition zero
    obtain ⟨hm, ⟨hc1, hc2, -⟩, hpc⟩ := hl
    have hc0 := (hz hc2).mpr rfl
    have h106 := (hr hc1).mpr rfl
    refine toE hm hw0 hpc edge_cB_cE_0 hkE0 h106 ?_
    rw [show 0 = (g 106).toNat - 1 by omega]
    refine back_buf hm hr0 hbufE hs0 hu01 hu02 (by omega) hx106 (w := 0) kWord_zero.symm fun c hc k hk => ?_
    rw [bwd_step h1 hle hc hk, hc0]
    rfl
  · -- a row past `0`, condition zero
    obtain ⟨hm, ⟨hc1, hc2, -⟩, hpc⟩ := hl
    have hc0 := (hz hc2).mpr rfl
    have h106 : (g 106).toNat ≠ 1 := fun h => absurd ((hr hc1).mp h) (by decide)
    refine toB hm hw0 hpc edge_cB_cB_0 hkB0 (by omega)
      ((gOf_svIs hsv0 (List.mem_cons_self ..)).symm ▸ eval_rsi E h1') ?_ ?_
    · refine back_buf hm hr0 hbufE hs0 hu01 hu02 (by omega) hx106 (w := 0) kWord_zero.symm fun c hc k hk => ?_
      rw [bwd_step h1 hle hc hk, hc0]
      rfl
    · rw [gOf_svIs hsv0 (List.mem_cons_of_mem _ (List.mem_cons_self ..)), show (Sym.var 100).eval E = g 100 from rfl,
        h100, hsucc, ite_eq_left hc0]
  · -- a row past `0`, condition nonzero: the hint `W · RAX`, RAX times the condition
    obtain ⟨hm, ⟨hc1, hc2, -⟩, hpc⟩ := hl
    have hcn : cond J.a J.t ((g 106).toNat - 1) ≠ 0 := fun h0 => absurd ((hz hc2).mp h0) (by decide)
    have h106 : (g 106).toNat ≠ 1 := fun h => absurd ((hrn hc1).mp h) (by decide)
    rw [ite_eq_right hcn] at hsucc
    refine toB hm hw1 hpc edge_cB_cB_1 hkB1 (by omega)
      ((gOf_svIs hsv1 (List.mem_cons_self ..)).symm ▸ eval_rsi E h1') ?_ ?_
    · refine back_buf hm hr0 hbufE hs1 hu11 hu12 (by omega) hx106
        (w := invOrZero (cond J.a J.t ((g 106).toNat - 1))) ?_ fun c hc k hk => bwd_step h1 hle hc hk
      rw [hmul, hxW, show (Sym.var 100).eval E = g 100 from rfl, h100, mul64_kWord, hsucc, mul_inv,
        ← mul_assoc, mul_inv_cancel₀ hpp, one_mul, invOrZero, ite_eq_right hcn]
    · rw [gOf_svIs hsv1 (List.mem_cons_of_mem _ (List.mem_cons_self ..)), hmul,
        show (Sym.var 100).eval E = g 100 from rfl, h100, hxC, mul64_kWord, hsucc, mul_inv, mul_assoc,
        inv_mul_cancel₀ hcn, mul_one]
  · -- row `0`, condition nonzero
    obtain ⟨hm, ⟨hc1, hc2, -⟩, hpc⟩ := hl
    have hcn : cond J.a J.t ((g 106).toNat - 1) ≠ 0 := fun h0 => absurd ((hz hc2).mp h0) (by decide)
    have h106 : (g 106).toNat = 1 := (hrn hc1).mpr rfl
    rw [ite_eq_right hcn] at hsucc
    refine toE hm hw1 hpc edge_cB_cE_1 hkE1 h106 ?_
    rw [show 0 = (g 106).toNat - 1 by omega]
    refine back_buf hm hr0 hbufE hs1 hu11 hu12 (by omega) hx106
      (w := invOrZero (cond J.a J.t ((g 106).toNat - 1))) ?_ fun c hc k hk => bwd_step h1 hle hc hk
    rw [hmul, hxW, show (Sym.var 100).eval E = g 100 from rfl, h100, mul64_kWord, hsucc, mul_inv,
      ← mul_assoc, mul_inv_cancel₀ hpp, one_mul, invOrZero, ite_eq_right hcn]

/-- RBX's ghost and the windows' array's frame word (`136(%rsp)`) agree at the start. -/
theorem g217 (hJ : FillBlockPre J.rt J.S frameSize bufOff .jump FrameAt J.T J.tbs J.off J.y J.a Fresh d0 J.σ0 J.lines J.t
    J.m0) {g : Nat → BitVec 64} (hkg : ∀ x ∈ keepG, g x = startG J.y J.m0 x) : g 217 = g 103 := by
  have hfr := hJ.1
  have hw : wordOf J.m0.dmem (rspOf J.m0 + BitVec.ofNat 64 136) 8 = J.y.wo.toNat := hfr.2.2.2.2.2.2.2.2.2.1.2
  rw [hkg 217 (by decide), hkg 103 (by decide), startG_word _ _ (by decide),
    show 8 * (217 - 200) = 136 from rfl, hw, BitVec.ofNat_toNat, BitVec.setWidth_eq, ← hfr.1]
  rfl

/-- **After `F64::inv` of the product** (`cV`): the backward pass's head, RSI the block's row count. -/
theorem cV_step (hp : Placed code k)
    (hJ : FillBlockPre J.rt J.S frameSize bufOff .jump FrameAt J.T J.tbs J.off J.y J.a Fresh d0 J.σ0 J.lines J.t J.m0)
    (hS8 : 8 ≤ J.S) : StepOk k J 53 := by
  intro g st hA
  change At2 k J.m0 8 J.Out H0 cV (VAt J) g st at hA
  obtain ⟨hc, hl0, h220, hbuf, h100⟩ := hA.p
  have hlen : J.len ≤ 32 := blen_le J.a J.t
  have hr0 := Fragment.region0 hA (size := frameSize) rfl st.data
  have h17 : g 17 = Fragment.fragBase J.m0 := Fragment.base17 hA
  have h26 : g 26 = addrOf ".LCPI426_0" := hc.2.2 26 (by decide)
  have h103 := g217 hJ hc.2.2
  obtain ⟨-, hwV⟩ := by simpa only [Bool.and_eq_true] using wB_writes
  obtain ⟨-, huV⟩ := by simpa only [Bool.and_eq_true] using wB_untouched
  have hl : (BitVec.ofNat 64 J.len).toNat = J.len := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  -- the leaf at `cB`, its ghosts `σ` abstract
  have go : ∀ {σ : List (Nat × Sym)}, edgeOk2 σ cV cB 10 wV.S0 dirtyAll = true →
      svIs σ (((17 :: keepG).erase 103).map (fun x => (x, Sym.var x)) ++
        [(103, Sym.var 217), (106, Sym.var 220), (100, Sym.var 100)]) = true →
      ∀ st1 : MachineState, Match (cV.envAt k g st.data) wV.S0 st1.data → st1.pc = Host.addrOf (k + cB.i) →
      At2 k J.m0 8 J.Out H0 cB (BAt J) (gOf σ (cV.envAt k g st.data)) st1 ∧
        μ J 54 (gOf σ (cV.envAt k g st.data)) st1.data < μ J 53 g st.data := by
    intro σ hok hsv st1 hm hpc
    have hmem : ∀ x ∈ 17 :: keepG, x ≠ 103 →
        ((x, Sym.var x) ∈ ((17 :: keepG).erase 103).map (fun x => (x, Sym.var x)) ++
          [(103, Sym.var 217), (106, Sym.var 220), (100, Sym.var 100)]) := fun x hx hne =>
      List.mem_append_left _ (List.mem_map.mpr ⟨x, (List.mem_erase_of_ne hne).mpr hx, rfl⟩)
    have hk : ∀ x ∈ 17 :: keepG, gOf σ (cV.envAt k g st.data) x = g x := by
      intro x hx
      by_cases hne : x = 103
      · subst hne
        rw [gOf_svIs hsv (List.mem_append_right _ (List.mem_cons_self ..))]
        exact h103
      · rw [gOf_svIs hsv (hmem x hx hne)]
        rfl
    have h106 : gOf σ (cV.envAt k g st.data) 106 = BitVec.ofNat 64 J.len := by
      rw [gOf_svIs hsv (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))]
      exact h220
    refine ⟨back_at hA hm hpc hok rfl rfl rfl rfl rfl
      (sv_of_svIs hsv (hmem 17 (by decide) (by decide))) (sv_of_svIs hsv (hmem 22 (by decide) (by decide)))
      (cB_bounds hJ hS8 ((hk 17 (by decide)).trans h17) ((hk 26 (by decide)).trans h26)
        (by rw [h106, hl]; omega))
      ⟨common_leaf_pre hJ hS8 hA rfl hc hm hwV fun x hx => hk x (List.mem_cons_of_mem _ hx), by rw [h106, hl]; omega,
        by rw [h106, hl], ?_, ?_⟩, ?_⟩
    · rw [h106, hl, bwd_len]
      exact buf_same hm hr0 hbuf huV
    · rw [h106, hl, gOf_svIs hsv (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_self ..))))]
      exact h100
    · show (gOf σ (cV.envAt k g st.data) 106).toNat + 2 < 40
      rw [h106, hl]
      omega
  refine hA.walk hp wV ⟨trivial, trivial⟩ ⟨fun st1 hl1 => ?_, trivial⟩
  obtain ⟨hB, hμ⟩ := go edge_cV_cB_0 σV st1 hl1.1 hl1.2.2
  exact .done _ (.inr ⟨54, _, hB, hμ⟩)
end

end

end ProverAsm.Layout.FillJob.Jump
