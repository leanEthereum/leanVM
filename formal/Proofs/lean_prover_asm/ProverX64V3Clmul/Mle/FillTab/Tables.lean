module

public import ProverX64V3Clmul.Mle.FillTab.Mid
public meta import ProverX64V3Clmul.Mle.FillTab.Exec

/-!
# `fill_eq_table`'s two tables (x86-64)

From `malloc(24 · 2^10)` for `low` (`AtLow`):

- `low_spec`: `low` handed out (else `handle_error`, a stop), `fill_eq_doubling(r, 10, low, 1024)`
  fills it with `eq(r[..10], ·)` (`AtFilled`);
- `high_spec`: `low`'s `Vec` written at `F + 40`, `malloc(24 · 2^(n - 10))` for `high` (else
  `handle_error`), and the recursive `fill_eq_table(r[10..], high)` under the contract for shorter
  points, to the rows (`AtRows`).

A table (`Table`) is a live block made of bytes `Born` at the entry, off the scratches' lines,
holding `eq(rr, ·)`.
-/

namespace ProverX64V3Clmul.Mle.FillTab

open NativeRustcX64 NativeRustcX64.Sym LeanVM.Parameters ProverAsm.Runtime ProverX64V3Clmul.Runtime
  ProverX64V3Clmul.Field.MultilinearFillEqTable
open ProverX64V3Clmul.Mle.EqEval (EAt EsAt)
open ProverX64V3Clmul.Mle.FillDbl (FillDblPre FillDblPost oneConst spill32 spill16 eAt_of_agree)
open ProverX64V3Clmul.KeccakGkr (Frame scratch_iff inRange_num)
open ProverX64V3Clmul.Mle.EqTabSer (toNat_add toNat_sub_of eq_add_of_inRange)

@[expose] public section

/-- **A table the run allocated**: `2^rr.length` entries of 24 bytes at `a`, live in `σc`, made of
bytes `Born` at `m0`, off the scratches' lines `linesc`, holding `eq(rr, ·)` in `d`. -/
structure Table [Kraken.Labels] (σ : RtState) (m0 : MachineData) (X : Disp) (σc : RtState)
    (linesc : Nat → BitVec 64 × Nat) (d : DataMem) (a : BitVec 64) (rr : List E) : Prop where
  live : (a, 24 * 2 ^ rr.length) ∈ σc.live
  born : ∀ i < 24 * 2 ^ rr.length, Born σ m0 (a + BitVec.ofNat 64 i)
  offLines : ∀ i < X.T, ∀ j < 24 * 2 ^ rr.length,
    ¬ InRange (lineBlock (linesc i)).1 (lineBlock (linesc i)).2 (a + BitVec.ofNat 64 j)
  val : ∀ x < 2 ^ rr.length, EAt d (a + BitVec.ofNat 64 (24 * x)) (ProverAsm.Mle.eqWeight rr x)

/-- **After `low`'s fill** (directive 44): RSP `F`, `len` in RBX, `n` in RBP, `r` in R12, `low` in
R14, `out` at `F + 8`. -/
structure AtFilled [Host] (k : Nat) (rt : Runtime) (S : Nat) (σ : RtState) (X : Disp)
    (lines : Nat → BitVec 64 × Nat) (r : List E) (m0 : MachineData) (σc : RtState) (lo : BitVec 64)
    (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 44)
  rsp : rspOf st.data = fb m0 + 8#64
  df : st.data.df = false
  rbx : reg st.data .rbx = BitVec.ofNat 64 (2 ^ r.length)
  rbp : reg st.data .rbp = BitVec.ofNat 64 r.length
  r12 : reg st.data .r12 = reg m0 .rdi
  r14 : reg st.data .r14 = lo
  n16 : 16 ≤ r.length
  mid : Mid rt S σ X lines r m0 σc lines st.data
  /-- No dispatch yet: the runtime owns only bytes `Born` at the entry. -/
  own : ∀ q, σc.own q → Born σ m0 q
  low : Table σ m0 X σc lines st.data.dmem lo (r.take 10)
  out : WordAt st.data.dmem (fb m0 + BitVec.ofNat 64 16) 8 (reg m0 .rdx).toNat
  /-- No block newly live but `low`'s. -/
  fresh : NewLiveIn σ σc X.T lines lines [(lo, 24 * 2 ^ (r.take 10).length)]

/-- The blocks of the two tables, `low` (`eq(r[..10], ·)`) at `lo` and `high` (`eq(r[10..], ·)`)
at `hi`. -/
def tableBlocks (r : List E) (lo hi : BitVec 64) : List (BitVec 64 × Nat) :=
  [(lo, 24 * 2 ^ (r.take 10).length), (hi, 24 * 2 ^ (r.drop 10).length)]

/-- **After the recursive call** (directive 73): RSP `F`, `len` in RBX, `n - 10` in R15, `high` in
R13, `2^(n - 10)` in R14; `out` at `F + 8`, `low`'s `Vec` at `F + 40`; both tables. -/
structure AtRows [Host] (k : Nat) (rt : Runtime) (S : Nat) (σ : RtState) (X : Disp)
    (lines : Nat → BitVec 64 × Nat) (r : List E) (m0 : MachineData) (σc : RtState)
    (linesc : Nat → BitVec 64 × Nat) (lo hi : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 73)
  rsp : rspOf st.data = fb m0 + 8#64
  df : st.data.df = false
  rbx : reg st.data .rbx = BitVec.ofNat 64 (2 ^ r.length)
  r13 : reg st.data .r13 = hi
  r14 : reg st.data .r14 = BitVec.ofNat 64 (2 ^ (r.length - 10))
  n16 : 16 ≤ r.length
  mid : Mid rt S σ X lines r m0 σc linesc st.data
  low : Table σ m0 X σc linesc st.data.dmem lo (r.take 10)
  high : Table σ m0 X σc linesc st.data.dmem hi (r.drop 10)
  out : WordAt st.data.dmem (fb m0 + BitVec.ofNat 64 16) 8 (reg m0 .rdx).toNat
  lowCap : WordAt st.data.dmem (fb m0 + BitVec.ofNat 64 48) 8 1024
  lowPtr : WordAt st.data.dmem (fb m0 + BitVec.ofNat 64 56) 8 lo.toNat
  lowLen : WordAt st.data.dmem (fb m0 + BitVec.ofNat 64 64) 8 1024
  distinct : lo ≠ hi
  /-- No block newly live but the tables' and the scratches' lines. -/
  fresh : NewLiveIn σ σc X.T lines linesc (tableBlocks r lo hi)

end

/-! ## Evaluating the walks' values -/

public section

theorem and64_self_apply (a : BitVec 64) : BinOp.apply .and .W64 a a = a := by
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.and_self]

theorem ne_zero_of_cond {a : BitVec 64}
    (h : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 a a) (BitVec.ofNat 64 0) = false) : a ≠ 0 := by
  rw [and64_self_apply] at h
  intro ha
  subst ha
  simp [CmpOp.apply] at h

/-- `n - 10`, for `10 ≤ n`. -/
theorem nHi_apply {n : Nat} (h : 10 ≤ n) (hn : n < 2 ^ 64) :
    BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551606) (BitVec.ofNat 64 n) =
      BitVec.ofNat 64 (n - 10) := by
  rw [Trace.add_ofNat_apply]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat]
  omega

/-- `(x & 63)` of a 32-bit truncation, for `x < 64`. -/
theorem sh_apply : ∀ x < 64, BinOp.apply .and .W32 (UnOp.apply .trunc .W32 (BitVec.ofNat 64 x))
    (BitVec.ofNat 64 63) = BitVec.ofNat 64 x := by
  decide

end

/-! ## The entry's areas, unwritten -/

public section

variable [Kraken.Labels] {rt : Runtime} {S Sc : Nat} {σ : RtState} {X : Disp}
  {lines : Nat → BitVec 64 × Nat} {r : List E} {m0 : MachineData} {σc : RtState}
  {linesc : Nat → BitVec 64 × Nat} {m : MachineData}

/-- **An area apart from `out` keeps its bytes**: the run writes none of them. -/
theorem Mid.area_keep (h : Mid rt S σ X lines r m0 σc linesc m)
    (hpre : FillTabPre rt S Sc σ X lines r m0) {a : BitVec 64} {n : Nat}
    (ha : Area S σ X lines m0 a n) (hap : Apart (reg m0 .rdx) (24 * 2 ^ r.length) a n) :
    ∀ i < n, m.dmem.get? (a + BitVec.ofNat 64 i) = m0.dmem.get? (a + BitVec.ofNat 64 i) := by
  intro i hi
  obtain ⟨h1, h2, h3⟩ := ha.off hi
  refine h.keep h1 h2 fun hw ↦ ?_
  rcases hw with hw | hw | hw | hw
  · exact (ha.byte hpre hi).2 (by unfold scratch at hw; unfold scratchRet InRange at *; omega)
  · exact not_inRange_of_apart hap hpre.out.2.1 ha.2.1 (EqTabSer.inRange_add ha.2.1 hi) hw
  · exact h3 (.inl hw)
  · exact hw.elim h2 (KeccakGkr.not_isNone_of_isSome h1)

/-- An area's word, apart from `out`, as at `m0`. -/
theorem Mid.area_word (h : Mid rt S σ X lines r m0 σc linesc m)
    (hpre : FillTabPre rt S Sc σ X lines r m0) {a : BitVec 64} {n v : Nat}
    (ha : Area S σ X lines m0 a n) (hap : Apart (reg m0 .rdx) (24 * 2 ^ r.length) a n)
    (hw : WordAt m0.dmem a n v) : WordAt m.dmem a n v :=
  hw.of_agree (h.area_keep hpre ha hap)

/-- **A read-only area apart from `out` keeps its bytes**: the run writes none of them. Only `¬ X.W` is needed:
the run writes the stack, `out`, what the dispatch writes and `Born` bytes (`Wf`). -/
theorem Mid.areaRo_keep (h : Mid rt S σ X lines r m0 σc linesc m)
    (hpre : FillTabPre rt S Sc σ X lines r m0) {a : BitVec 64} {n : Nat}
    (ha : AreaRo S σ X lines m0 a n) (hap : Apart (reg m0 .rdx) (24 * 2 ^ r.length) a n) :
    ∀ i < n, m.dmem.get? (a + BitVec.ofNat 64 i) = m0.dmem.get? (a + BitVec.ofNat 64 i) := by
  intro i hi
  obtain ⟨h1, h2, h3⟩ := ha.off hi
  refine h.keep h1 h2 fun hw ↦ ?_
  rcases hw with hw | hw | hw | hw
  · exact (ha.byte hpre hi).2 (by unfold scratch at hw; unfold scratchRet InRange at *; omega)
  · exact not_inRange_of_apart hap hpre.out.2.1 ha.2.1 (EqTabSer.inRange_add ha.2.1 hi) hw
  · exact h3 hw
  · exact hw.elim h2 (KeccakGkr.not_isNone_of_isSome h1)

/-- A read-only area's word, apart from `out`, as at `m0`. -/
theorem Mid.areaRo_word (h : Mid rt S σ X lines r m0 σc linesc m)
    (hpre : FillTabPre rt S Sc σ X lines r m0) {a : BitVec 64} {n v : Nat}
    (ha : AreaRo S σ X lines m0 a n) (hap : Apart (reg m0 .rdx) (24 * 2 ^ r.length) a n)
    (hw : WordAt m0.dmem a n v) : WordAt m.dmem a n v :=
  hw.of_agree (h.areaRo_keep hpre ha hap)

/-- `r`'s first `j` coordinates, as at `m0`. -/
theorem Mid.rAt (h : Mid rt S σ X lines r m0 σc linesc m)
    (hpre : FillTabPre rt S Sc σ X lines r m0) (hn : 0 < r.length) :
    EsAt m.dmem (reg m0 .rdi) r := fun i hi ↦
  eAt_of_agree (hpre.rAt i hi) fun t ht ↦ by
    rw [FillDbl.addr_ofNat_add]
    exact h.area_keep hpre hpre.rA (hpre.apOR hn) _ (by omega)

/-- A `Born` byte is none of the stack's. -/
theorem FillTabPre.born_not_stack (hpre : FillTabPre rt S Sc σ X lines r m0) {q : BitVec 64}
    (hb : Born σ m0 q) : ¬ scratchRet m0 S q := fun hs ↦ by
  obtain ⟨h1, h2, -, -⟩ := hpre.stack_byte hs
  exact hb.elim h2 (KeccakGkr.not_isNone_of_isSome h1)

/-- **An area, as the recursive call sees it**: `n'` of its bytes from `o`, from the frame's base
with `S - 240` bytes of stack. -/
theorem Mid.area_inner (h : Mid rt S σ X lines r m0 σc lines m)
    (hpre : FillTabPre rt S Sc σ X lines r m0) (hrsp : rspOf m = fb m0) {a : BitVec 64} {n : Nat}
    (ha : Area S σ X lines m0 a n) {o n' : Nat} (hon : o + n' ≤ n) (hn' : 0 < n') :
    Area (S - levelBytes) σc X lines m (a + BitVec.ofNat 64 o) n' := by
  obtain ⟨hS, -, hR, hR8, hfb, hsb⟩ := hpre.geo
  unfold levelBytes at hS ⊢
  have h240 : 240 ≤ 240 * (r.length / 10 + 1) := Nat.le_mul_of_pos_right _ (by omega)
  obtain ⟨-, hnw, -, hgot, -⟩ := id ha
  unfold NoWrap at hnw
  have hao : (a + BitVec.ofNat 64 o).toNat = a.toNat + o := toNat_add (by omega)
  refine ⟨fun i hi ↦ by
      obtain ⟨h1, h2, h3⟩ := Area.off ha (i := o + i) (by omega)
      rw [FillDbl.addr_ofNat_add]; exact h.kept_at h1 h2 h3,
    by unfold NoWrap; omega, ?_, fun l hl i hi hin ↦ hgot l hl i hi ?_, fun i hi ↦ ?_⟩
  · -- the inner call's stack lies inside the outer one's
    intro i hi hs
    have hb := ha.byte hpre (i := o + i) (by omega)
    rw [FillDbl.addr_ofNat_add] at hs
    refine hb.2 ?_
    unfold scratchRet at hs
    rw [hrsp, Runtime.inRange_iff (by rw [toNat_sub_of (by rw [hfb]; omega), hfb]; omega),
      toNat_sub_of (by rw [hfb]; omega), hfb, hb.1] at hs
    rw [hpre.scratchRet_iff, hb.1]
    omega
  · rw [Runtime.inRange_iff (by omega), hao] at hin
    rw [Runtime.inRange_iff (by omega)]
    omega
  · rw [FillDbl.addr_ofNat_add]
    obtain ⟨h1, h2, h3⟩ := Area.off ha (i := o + i) (by omega)
    exact ⟨h.not_own h1 h2 h3, h.not_shared h1 h2 h3⟩

/-- **A read-only area, as the recursive call sees it**: `n'` of its bytes from `o`, from the frame's base with
`S - 240` bytes of stack. Only `¬ X.W` carries over (`Mid.not_W`, `Mid.not_ownW`). -/
theorem Mid.areaRo_inner (h : Mid rt S σ X lines r m0 σc lines m)
    (hpre : FillTabPre rt S Sc σ X lines r m0) (hrsp : rspOf m = fb m0) {a : BitVec 64} {n : Nat}
    (ha : AreaRo S σ X lines m0 a n) {o n' : Nat} (hon : o + n' ≤ n) (hn' : 0 < n') :
    AreaRo (S - levelBytes) σc X lines m (a + BitVec.ofNat 64 o) n' := by
  obtain ⟨hS, -, hR, hR8, hfb, hsb⟩ := hpre.geo
  unfold levelBytes at hS ⊢
  have h240 : 240 ≤ 240 * (r.length / 10 + 1) := Nat.le_mul_of_pos_right _ (by omega)
  obtain ⟨-, hnw, -, hgot, -⟩ := id ha
  unfold NoWrap at hnw
  have hao : (a + BitVec.ofNat 64 o).toNat = a.toNat + o := toNat_add (by omega)
  refine ⟨fun i hi ↦ by
      obtain ⟨h1, h2, h3⟩ := AreaRo.off ha (i := o + i) (by omega)
      rw [FillDbl.addr_ofNat_add]; exact h.kept_atW h1 h2 h3,
    by unfold NoWrap; omega, ?_, fun l hl i hi hin ↦ hgot l hl i hi ?_, fun i hi ↦ ?_⟩
  · intro i hi hs
    have hb := ha.byte hpre (i := o + i) (by omega)
    rw [FillDbl.addr_ofNat_add] at hs
    refine hb.2 ?_
    unfold scratchRet at hs
    rw [hrsp, Runtime.inRange_iff (by rw [toNat_sub_of (by rw [hfb]; omega), hfb]; omega),
      toNat_sub_of (by rw [hfb]; omega), hfb, hb.1] at hs
    rw [hpre.scratchRet_iff, hb.1]
    omega
  · rw [Runtime.inRange_iff (by omega), hao] at hin
    rw [Runtime.inRange_iff (by omega)]
    omega
  · rw [FillDbl.addr_ofNat_add]
    obtain ⟨h1, h2, h3⟩ := AreaRo.off ha (i := o + i) (by omega)
    exact ⟨h.not_ownW h1 h2 h3, h.not_W h1 h2 h3⟩

omit [Kraken.Labels] in
/-- **Apart, smaller.** -/
theorem Apart.shrink {a b : BitVec 64} {n m n' m' : Nat} (h : Apart a n b m) (ha : n' ≤ n)
    (hb : m' ≤ m) : Apart a n' b m' := by
  unfold Apart at *
  omega

omit [Kraken.Labels] in
/-- `malloc`'s size `24 · 2^n`, for `n ≤ 49`, is positive. -/
theorem size_pos {x : BitVec 64} {n : Nat} (h : x = BitVec.ofNat 64 (24 * 2 ^ n)) (hn : n ≤ 49) :
    0 < x.toNat := by
  have hlt : 24 * 2 ^ n < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 24 (Nat.pow_le_pow_right (by decide) hn)) (by decide)
  rw [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  exact Nat.mul_pos (by decide) (Nat.two_pow_pos _)

end

/-! ## `low` -/

public section

variable [Host] {k kf : Nat} {rt : Runtime} {S Sc : Nat} {σ : RtState} {X : Disp}
  {lines : Nat → BitVec 64 × Nat} {r : List E} {m0 : MachineData}

/-- **`low` filled**: from `malloc` for `low`, `handle_error` (a stop) or `AtFilled`. -/
theorem low_spec (hp : Placed code k) (hpF : Placed Field.MultilinearFillEqDoubling.code kf)
    (hmal : MallocSpec rt Sc) (hpre : FillTabPre rt S Sc σ X lines r m0)
    {st : MachineState} (h : AtLow k r m0 st)
    (cont : ∀ st σc lo, AtFilled k rt S σ X lines r m0 σc lo st →
      Eventually (step1 Host.exe) (Goal rt S σ X lines r m0) st) :
    Eventually (step1 Host.exe) (Goal rt S σ X lines r m0) st := by
  obtain ⟨hS, hSc, hR, hR8, hfb, hsb⟩ := hpre.geo
  unfold levelBytes at hS
  have h240 : 240 ≤ 240 * (r.length / 10 + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have hFnw : NoWrap (fb m0) 248 := by unfold NoWrap; rw [hfb]; omega
  have hn60 := hpre.len_lt
  have hn16 := h.n16
  have hT : Sc + levelBytes ≤ S := by unfold levelBytes; omega
  have hmid0 := Mid.start hpre h.kept h.same h.saves
  refine Eventually.bind (Spec.apply (hmal σ) h.pc ⟨hmid0.rtPre hpre h.rsp hT, by rw [h.rdi]; decide, h.df⟩)
    fun st1 ⟨hpc1, hrsp1, ⟨σ1, hal⟩, hdf1⟩ ↦ ?_
  have hll : ∀ i < X.T, 0 < (lines i).2 → lineBlock (lines i) ∈ σ1.live := fun i hi hpos ↦ by
    have := (hpre.disp.tls i hi).2.1 hpos
    rcases hal.2 with ⟨-, he⟩ | ⟨-, -, -, he⟩ <;> rw [he] <;> simp [this]
  have hmid1 : Mid rt S σ X lines r m0 σ1 lines st1.data :=
    hmid0.call hpre h.rsp hal.1 hal.2.2 (fun _ h ↦ h.elim) (fun b hb _ _ ↦ by
      rcases hal.2 with ⟨-, he⟩ | ⟨-, -, -, he⟩ <;> rw [he] <;> simp [hb]) hll (allocated_fresh hal)
  have hrsp1' : rspOf st1.data = fb m0 + 8#64 := by rw [hrsp1, h.rsp]
  have hsv1 := hal.1.1
  -- The walk to `fill_eq_doubling`.
  refine fr_then hp wLow (by rw [hpc1, h.ret]) hrsp1' (hmid1.fb_mapped hpre) hFnw (fun _ ↦ 0)
    (Host.addrOf (k + 44)).toBitVec (by simp [AllOf, Stop.RetOk]) ⟨fun st2 h2 hk12 hu12 ↦ ?_, fun st2 h2 hk12 hu12 ↦ ?_, trivial⟩
  · -- `malloc` failed: `handle_error`.
    obtain ⟨hm, -, hpc⟩ := h2
    have hr : reg st2.data .rsp - 8#64 = fb m0 := by
      show st2.data.regs.get64 .rsp - 8#64 = fb m0
      rw [hm.regs _ _ lowFacts.2.2.2.2.2.2.2.2.2.2]
      show fb m0 + BitVec.ofInt 64 8 - 8#64 = fb m0
      rw [show BitVec.ofInt 64 8 = 8#64 from rfl, BitVec.add_sub_cancel]
    have hk := hm.kept_ro (Env.wf_of (env := Env.ofMachine st1.data [(fb m0, 248)] (fun _ ↦ 0)
      (Host.addrOf (k + 44)).toBitVec) ⟨⟨hmid1.fb_mapped hpre, hFnw⟩, trivial⟩
      (List.pairwise_singleton _ _)).toWFRo
    have hmap : Mapped st2.data.dmem (fb m0) 8 :=
      EqTabSer.Mapped.sub (fun i hi ↦ hk _ (hmid1.fb_mapped hpre i hi)) le_rfl (by omega)
        (by rw [hfb]; omega)
    rw [← hr] at hmap
    exact stop_of_walk hp wStop445 (by simp [stopEntries]) hpc hmap
      (by rw [hr]; unfold NoWrap; rw [hfb]; omega) fun st h ↦ .inr h
  · -- `low` handed out: `fill_eq_doubling(r, 10, low, 1024)`.
    obtain ⟨hm, hc, hpc, hret2⟩ := h2
    set env := Env.ofMachine st1.data [(fb m0, 248)] (fun _ ↦ 0) (Host.addrOf (k + 44)).toBitVec
    have hwf : env.WFRo := (Env.wf_of (env := env) ⟨⟨hmid1.fb_mapped hpre, hFnw⟩, trivial⟩
      (List.pairwise_singleton _ _)).toWFRo
    have hlo0 : reg st1.data .rax ≠ 0 := ne_zero_of_cond hc.1
    obtain ⟨hlo, hrsi, hrcx, hrdx, hr14, hrsp2, hmem2, hrbx2, hrbp2, hr12, -⟩ := lowFacts
    have hrdi : reg st.data .rdi = BitVec.ofNat 64 24576 := h.rdi
    rcases hal.2 with ⟨h0, -⟩ | ⟨-, hha, -, hlive1⟩
    · exact absurd h0 hlo0
    set lo := reg st1.data .rax with hlo_def
    rw [hrdi, show (BitVec.ofNat 64 24576).toNat = 24 * 2 ^ (r.take 10).length by
      simp only [List.length_take]; rw [Nat.min_eq_left (by omega)]; rfl] at hha
    have hk12 := hm.kept_ro hwf
    have hs8 : SameOutside st1.data.dmem st2.data.dmem (InRange (fb m0) 8) := fun q hq ↦
      hm.get?_mem0_ro hwf (not_written_below (N := 8) rfl (by rw [hmem2]; decide) (by decide)
        (by rw [hfb]; omega) hq)
    have hs12 : SameOutside st1.data.dmem st2.data.dmem (InRange (fb m0) 192) := fun q hq ↦
      hs8 q fun hin ↦ hq (by unfold InRange at hin ⊢; omega)
    have hmid2 := hmid1.frame_writes hpre hk12 hs12
    have hrsp2' : rspOf st2.data = fb m0 := by
      show st2.data.regs.get64 .rsp = _
      rw [hm.regs _ _ hrsp2]
      exact Trace.add_ofInt_zero _
    have hr12' : reg st2.data .rdi = reg m0 .rdi := (hm.regs _ _ hlo).trans
      ((hsv1.1 .r12 rfl).trans h.r12)
    have hrdx' : reg st2.data .rdx = lo := hm.regs _ _ hrdx
    have hlen : (r.take 10).length = 10 := by simp only [List.length_take]; omega
    have hlo_nw : NoWrap lo (24 * 2 ^ (r.take 10).length) := hha.2.1
    have hborn : ∀ i < 24 * 2 ^ (r.take 10).length, Born σ m0 (lo + BitVec.ofNat 64 i) := fun i hi ↦
      ((hha.2.2 i hi).1.elim (fun ho ↦ .inl ho) fun hx ↦ hx.elim
        (fun hn ↦ .inr (KeccakGkr.isNone_of_kept h.kept hn)) False.elim)
    have hpos : 0 < 24 * 2 ^ (r.take 10).length := by rw [hlen]; decide
    -- The stack below the frame, as `fill_eq_doubling` sees it.
    have hsb2 : stackBelow st2.data 152 = rspOf m0 - BitVec.ofNat 64 392 := by
      unfold stackBelow
      rw [hrsp2']
      unfold fb stackBelow levelBytes
      rw [BitVec.sub_sub, ← BitVec.ofNat_add]
    have h392 : (rspOf m0 - BitVec.ofNat 64 392).toNat = (rspOf m0).toNat - 392 := toNat_sub_of (by omega)
    have hstk : ∀ j < 160, (m0.dmem.get? (stackBelow st2.data 152 + BitVec.ofNat 64 j)).isSome ∧
        ¬ σ.own (stackBelow st2.data 152 + BitVec.ofNat 64 j) := fun j hj ↦ by
      have : scratchRet m0 S (stackBelow st2.data 152 + BitVec.ofNat 64 j) := by
        rw [hpre.scratchRet_iff, hsb2, toNat_add (by omega), h392]; omega
      exact ⟨(hpre.stack_byte this).1, (hpre.stack_byte this).2.1⟩
    have hareaOff : ∀ {a : BitVec 64} {n : Nat}, AreaRo S σ X lines m0 a n → ∀ j < n,
        (m0.dmem.get? (a + BitVec.ofNat 64 j)).isSome ∧ ¬ σ.own (a + BitVec.ofNat 64 j) :=
      fun ha j hj ↦ ⟨(ha.off hj).1, (ha.off hj).2.1⟩
    have hbelow : ∀ {a : BitVec 64} {n : Nat}, AreaRo S σ X lines m0 a n → 0 < n →
        Apart (stackBelow st2.data 152) 160 a n := fun ha hn ↦ by
      have := ha.apart_below hpre hn (j := 392) (by omega)
      rw [hsb2]
      exact Apart.shrink this (by omega) le_rfl
    have hfill : FillDblPre (r.take 10) st2.data := {
      rAt := by
        rw [hr12']
        exact fun i hi ↦ by
          have := hmid2.rAt hpre (by omega) i (by simp at hi; omega)
          simpa using this
      rsi := by rw [hlen]; exact hm.regs _ _ hrsi
      nwR := by rw [hr12', hlen]; have := hpre.rA.2.1; unfold NoWrap at this ⊢; omega
      rcx := by rw [hlen]; exact hm.regs _ _ hrcx
      out := by rw [hrdx']; exact Mapped.of_kept hha.1 hk12
      nwO := by rw [hrdx']; exact hlo_nw
      one := hmid2.areaRo_word hpre hpre.oneA hpre.apOConst.1 hpre.one
      nwOne := hpre.oneA.2.1
      s32 := hmid2.areaRo_word hpre hpre.s32A hpre.apOConst.2.1 hpre.s32
      s32A := hpre.s32Al
      nwS32 := hpre.s32A.2.1
      s16 := hmid2.areaRo_word hpre hpre.s16A hpre.apOConst.2.2 hpre.s16
      s16A := hpre.s16Al
      nwS16 := hpre.s16A.2.1
      stack := (hmid2.rtPre hpre hrsp2' (T := 152) (by unfold levelBytes; omega)).1
      apOF := by rw [hrdx']; exact born_apart hpos (by decide) hlo_nw hborn hstk
      apOR := fun _ ↦ by
        rw [hrdx', hr12']
        exact born_apart hpos (by rw [hlen]; decide) hlo_nw hborn fun j hj ↦
          hareaOff hpre.rA.ro j (by rw [hlen] at hj; omega)
      apFR := fun _ ↦ by
        rw [hr12', hlen]
        exact Apart.shrink (hbelow hpre.rA.ro (by omega)) le_rfl (by omega)
      apOOne := by rw [hrdx']; exact born_apart hpos (by decide) hlo_nw hborn (hareaOff hpre.oneA)
      apOS32 := by rw [hrdx']; exact born_apart hpos (by decide) hlo_nw hborn (hareaOff hpre.s32A)
      apOS16 := by rw [hrdx']; exact born_apart hpos (by decide) hlo_nw hborn (hareaOff hpre.s16A)
      apFOne := hbelow hpre.oneA (by decide)
      apFS32 := hbelow hpre.s32A (by decide)
      apFS16 := hbelow hpre.s16A (by decide) }
    have hdf2 : st2.data.df = false := hm.df.trans hdf1
    obtain ⟨d2, pc2⟩ := st2
    simp only at hpc
    subst hpc
    refine Eventually.bind (FillDbl.fill_eq_doubling_df hpF (r.take 10) d2 hfill)
      fun st3 ⟨hpc3, hrsp3, ⟨hval, hs23, hsv23⟩, hdf3⟩ ↦ ?_
    have hk23 := hsv23.2
    -- The fill writes `low` and the stack below the frame.
    have hmid3 : Mid rt S σ X lines r m0 σ1 lines st3.data := by
      refine hmid2.writes hk23 hs23 (fun q hq ↦ hq.elim (fun h' ↦ hfill.out.isSome_of_inRange h')
        fun h' ↦ by
          rw [hsb2] at h'
          rw [Runtime.inRange_iff (by rw [h392]; omega), h392] at h'
          exact (hmid2.stack hpre (q := q) (by rw [hpre.scratchRet_iff]; omega)).1) fun q hq ↦ ?_
      rcases hq with hq | hq
      · rw [hrdx'] at hq
        obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange hq
        have hb := hborn i hi
        have hlive : (lo, 24 * 2 ^ (r.take 10).length) ∈ σ1.live := by
          rw [hlive1, hrdi, hlen]; exact List.mem_cons_self
        exact ⟨.inr (.inr (.inr hb)), (hha.2.2 i hi).2.1,
          gotApart_byte ((hmid2.frame.2.2.2.2.2.1).2.1 _ hlive) hlo_nw hi,
          hmid2.born_not_shared hpre hb (hpre.born_not_line hb),
          fun hin ↦ hpre.born_not_stack hb (by
            rw [Runtime.inRange_iff (by rw [toNat_add (by omega), hfb]; omega), toNat_add (by omega),
              hfb] at hin
            rw [hpre.scratchRet_iff]; omega)⟩
      · rw [hsb2] at hq
        rw [Runtime.inRange_iff (by rw [h392]; omega), h392] at hq
        have hq0 : scratchRet m0 S q := by rw [hpre.scratchRet_iff]; omega
        obtain ⟨-, h2, h3, h4⟩ := hmid2.stack hpre hq0
        refine ⟨.inl (by rw [scratch_iff (by omega)]; omega), h2, h4, h3, fun hin ↦ ?_⟩
        rw [Runtime.inRange_iff (by rw [toNat_add (by omega), hfb]; omega), toNat_add (by omega),
          hfb] at hin
        omega
    -- `out`'s word at `F + 8` is kept: above the calls' stack.
    have hout : WordAt st3.data.dmem (fb m0 + BitVec.ofNat 64 16) 8 (reg m0 .rdx).toNat :=
      h.out.of_agree fun i hi ↦ by
        have hin : InRange (fb m0 + 8#64) 232 (fb m0 + BitVec.ofNat 64 16 + BitVec.ofNat 64 i) := by
          rw [FillDbl.addr_ofNat_add, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl,
            show 16 + i = 8 + (8 + i) by omega, ← FillDbl.addr_ofNat_add]
          exact Runtime.inRange_add (by decide) (by omega)
        have hq0 : scratchRet m0 S (fb m0 + BitVec.ofNat 64 16 + BitVec.ofNat 64 i) := by
          rw [hpre.scratchRet_iff, FillDbl.addr_ofNat_add, toNat_add (by omega), hfb]; omega
        rw [hs23 _ fun hq ↦ ?_, hs8 _ fun hq ↦ ?_, hmid0.frame_keep hpre h.rsp hT hal.1
          (fun _ h ↦ h.elim) hin]
        · rw [FillDbl.addr_ofNat_add] at hq
          rw [Runtime.inRange_iff (by rw [hfb]; omega), toNat_add (by omega), hfb] at hq
          omega
        · rcases hq with hq | hq
          · rw [hrdx'] at hq
            obtain ⟨j, hj, he⟩ := eq_add_of_inRange hq
            exact hpre.born_not_stack (he ▸ hborn j hj) hq0
          · rw [hsb2, Runtime.inRange_iff (by rw [h392]; omega), h392, FillDbl.addr_ofNat_add,
              toNat_add (by omega), hfb] at hq
            omega
    have hlive : (lo, 24 * 2 ^ (r.take 10).length) ∈ σ1.live := by
      rw [hlive1, hrdi, hlen]; exact List.mem_cons_self
    exact cont st3 σ1 lo {
      pc := by rw [hpc3]; exact hret2
      rsp := by rw [hrsp3, hrsp2']
      df := hdf3.trans hdf2
      rbx := (hsv23.1 .rbx rfl).trans ((hm.regs _ _ hrbx2).trans ((hsv1.1 .rbx rfl).trans h.rbx))
      rbp := (hsv23.1 .rbp rfl).trans ((hm.regs _ _ hrbp2).trans ((hsv1.1 .rbp rfl).trans h.rbp))
      r12 := (hsv23.1 .r12 rfl).trans ((hm.regs _ _ hr12).trans ((hsv1.1 .r12 rfl).trans h.r12))
      r14 := (hsv23.1 .r14 rfl).trans (hm.regs _ _ hr14)
      n16 := hn16
      mid := hmid3
      own := fun q hq ↦ (hal.1.2.2.2.2.1 q hq).elim (fun ho ↦ .inl ho) fun hx ↦ hx.elim
        (fun hn ↦ .inr (KeccakGkr.isNone_of_kept h.kept hn)) False.elim
      low := ⟨hlive, hborn, fun i hi j hj hin ↦ hpre.born_not_line (hborn j hj) ⟨i, hi, hin⟩,
        fun x hx ↦ by have := hval x hx; rwa [hrdx'] at this⟩
      out := hout
      fresh := .of_sub fun b hb ↦ by
        rw [hlive1, hrdi] at hb
        rcases List.mem_cons.mp hb with rfl | hb
        · exact .inr (by simp [hlen])
        · exact .inl hb }

/-- **`high` filled**: from `AtFilled`, `low`'s `Vec` written, `malloc` for `high` (else
`handle_error`), and the recursive call under `ih`, to `AtRows` (or a stop). -/
theorem high_spec (hp : Placed code k) (hmal : MallocSpec rt Sc)
    (hpre : FillTabPre rt S Sc σ X lines r m0)
    (ih : ∀ S' σ' lines' (r' : List E), r'.length < r.length →
      SpecOrStop (Kraken.label! entryLabel) (FillTabPre rt S' Sc σ' X lines' r')
        (FillTabPost rt S' σ' X lines' r'))
    {σc : RtState} {lo : BitVec 64} {st : MachineState} (h : AtFilled k rt S σ X lines r m0 σc lo st)
    (cont : ∀ st σc linesc hi, AtRows k rt S σ X lines r m0 σc linesc lo hi st →
      Eventually (step1 Host.exe) (Goal rt S σ X lines r m0) st) :
    Eventually (step1 Host.exe) (Goal rt S σ X lines r m0) st := by
  obtain ⟨hS, hSc, hR, hR8, hfb, hsb⟩ := hpre.geo
  unfold levelBytes at hS
  have h240 : 240 ≤ 240 * (r.length / 10 + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have hFnw : NoWrap (fb m0) 248 := by unfold NoWrap; rw [hfb]; omega
  have hn60 := hpre.len_lt
  have hn16 := h.n16
  have hT : Sc + levelBytes ≤ S := by unfold levelBytes; omega
  have hmid := h.mid
  obtain ⟨hgw, hgnw, -⟩ := (hmid.frame.2.2.2.2.2.1).1 "malloc" (by simp [runtimeSyms])
  have hgap : Apart (fb m0) 248 (gotAddr "malloc") 8 :=
    EqTabSer.apart_of_out (by decide) (by decide) hFnw fun j hj hin ↦
      hpre.rt.2.2.2.2.2 "malloc" (by simp [runtimeSyms]) j hj (hpre.fb_scratch hin)
  refine got_then "malloc" hp wHighA h.pc h.rsp (hmid.fb_mapped hpre) hFnw hgw hgnw hgap (fun _ ↦ 0)
    (Host.addrOf (k + 62)).toBitVec (by simp [AllOf, Stop.RetOk]) ⟨fun st4 h4 hk34 hu34 ↦ ?_, fun st4 h4 hk34 hu34 ↦ ?_, trivial⟩
  · -- `high`'s `malloc(24 · 2^(n - 10))`.
    obtain ⟨hm, -, hpc, hret4⟩ := h4
    obtain ⟨hrdi4, hrbp4, hr15_4, hrsp4, hrbx4, hr12_4, hmem4, -, -⟩ := highAFacts
    set env := { Env.ofMachine st.data [(fb m0, 248), (gotAddr "malloc", 8)] (fun _ ↦ 0)
      (Host.addrOf (k + 62)).toBitVec with roRegions := [1] }
    have hnhi : nHiS.eval env = BitVec.ofNat 64 (r.length - 10) := by
      show BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551606) (reg st.data .rbp) = _
      rw [h.rbp, nHi_apply (by omega) (by omega)]
    have hsh : shS.eval env = BitVec.ofNat 64 (r.length - 10) := by
      show BinOp.apply .and .W32 (UnOp.apply .trunc .W32 (nHiS.eval env)) (BitVec.ofNat 64 63) = _
      rw [hnhi, sh_apply _ (by omega)]
    have hrdi : reg st4.data .rdi = BitVec.ofNat 64 (24 * 2 ^ (r.length - 10)) := by
      show st4.data.regs.get64 .rdi = _
      rw [hm.regs _ _ hrdi4]
      show BinOp.apply .shl .W64 (BitVec.ofNat 64 24) (shS.eval env) = _
      rw [hsh, Trace.shl_apply _ _ (by omega), Nat.mul_comm]
    have hrsp4' : rspOf st4.data = fb m0 := by
      show st4.data.regs.get64 .rsp = _
      rw [hm.regs _ _ hrsp4]
      exact Trace.add_ofInt_zero _
    have hs4 : SameOutside st.data.dmem st4.data.dmem (InRange (fb m0) 72) := fun q hq ↦
      hu34 q (not_written_below (N := 72) rfl (by rw [hmem4]; decide) (by decide)
        (by rw [hfb]; omega) hq)
    have hmid4 := hmid.frame_writes hpre hk34 fun q hq ↦ hs4 q fun hin ↦ hq (by unfold InRange at hin ⊢; omega)
    have hword : ∀ {o : Nat} {v : Sym}, o + 8 ≤ 248 → (∀ t < 8, findWrite 0 (o + t) wHighA.S0.mem = some (v, t)) →
        WordAt st4.data.dmem (fb m0 + BitVec.ofNat 64 o) 8 (v.eval env).toNat :=
      fun ho hf ↦ FillDbl.wordAt_of_find hm rfl ho hf
    have hcap4 : WordAt st4.data.dmem (fb m0 + BitVec.ofNat 64 48) 8 1024 :=
      hword (o := 48) (v := .lit 1024) (by decide) (by rw [hmem4]; decide)
    have hlen4 : WordAt st4.data.dmem (fb m0 + BitVec.ofNat 64 64) 8 1024 :=
      hword (o := 64) (v := .lit 1024) (by decide) (by rw [hmem4]; decide)
    have hptr4 : WordAt st4.data.dmem (fb m0 + BitVec.ofNat 64 56) 8 lo.toNat := by
      have := hword (o := 56) (v := .reg .r14) (by decide) (by rw [hmem4]; decide)
      rwa [show (Sym.reg .r14).eval env = lo from h.r14] at this
    have hdf4 : st4.data.df = false := hm.df.trans h.df
    refine Eventually.bind (Spec.apply (hmal σc) hpc ⟨hmid4.rtPre hpre hrsp4' hT, size_pos hrdi (by omega), hdf4⟩)
      fun st5 ⟨hpc5, hrsp5, ⟨σ2, hal⟩, hdf5⟩ ↦ ?_
    have hll : ∀ i < X.T, 0 < (lines i).2 → lineBlock (lines i) ∈ σ2.live := fun i hi hpos ↦ by
      have := (hmid4.disp.tls i hi).2.1 hpos
      rcases hal.2 with ⟨-, he⟩ | ⟨-, -, -, he⟩ <;> rw [he] <;> simp [this]
    have hmid5 : Mid rt S σ X lines r m0 σ2 lines st5.data :=
      hmid4.call hpre hrsp4' hal.1 hal.2.2 (fun _ h ↦ h.elim) (fun b hb hpos hne ↦ by
        have := hmid4.live b hb hpos hne
        rcases hal.2 with ⟨-, he⟩ | ⟨-, -, -, he⟩ <;> rw [he] <;> simp [this]) hll (allocated_fresh hal)
    have hrsp5' : rspOf st5.data = fb m0 + 8#64 := by rw [hrsp5, hrsp4']
    have hsv5 := hal.1.1
    -- The frame's words above the return slot, kept by `malloc`.
    have hkeep5 : ∀ q, InRange (fb m0 + 8#64) 232 q → st5.data.dmem.get? q = st4.data.dmem.get? q :=
      fun q hq ↦ hmid4.frame_keep hpre hrsp4' hT hal.1 (fun _ h ↦ h.elim) hq
    -- The walk to the recursive call.
    refine fr_then hp wHigh (by rw [hpc5, hret4]) hrsp5' (hmid5.fb_mapped hpre) hFnw (fun _ ↦ 0)
      (Host.addrOf (k + 73)).toBitVec (by simp [AllOf, Stop.RetOk])
      ⟨fun st6 h6 hk56 hu56 ↦ ?_, fun st6 h6 hk56 hu56 ↦ ?_, trivial⟩
    · -- `malloc` failed: `handle_error`.
      obtain ⟨hm6, -, hpc6⟩ := h6
      have hr : reg st6.data .rsp - 8#64 = fb m0 := by
        show st6.data.regs.get64 .rsp - 8#64 = fb m0
        rw [hm6.regs _ _ highFacts.2.2.2.2.2.2.2.2.2.2.2.2]
        show fb m0 + BitVec.ofInt 64 8 - 8#64 = fb m0
        rw [show BitVec.ofInt 64 8 = 8#64 from rfl, BitVec.add_sub_cancel]
      have hmap : Mapped st6.data.dmem (fb m0) 8 :=
        EqTabSer.Mapped.sub (fun i hi ↦ hk56 _ (hmid5.fb_mapped hpre i hi)) le_rfl (by omega)
          (by rw [hfb]; omega)
      rw [← hr] at hmap
      exact stop_of_walk hp wStop449 (by simp [stopEntries]) hpc6 hmap
        (by rw [hr]; unfold NoWrap; rw [hfb]; omega) fun st h ↦ .inr h
    · -- `high` handed out: the recursive `fill_eq_table(r + 240, n - 10, high, 2^(n - 10))`.
      obtain ⟨hm6, hc6, hpc6, hret6⟩ := h6
      obtain ⟨hrdi6, hrsi6, hrdx6, hrcx6, hrsp6, hmem6, hr12_6, hr13_6, hr14_6, hrbx6, hrbp6, hr15_6,
        -⟩ := highFacts
      have hhi0 : reg st5.data .rax ≠ 0 := ne_zero_of_cond hc6.1
      rcases hal.2 with ⟨h0, -⟩ | ⟨-, hha, -, hlive2⟩
      · exact absurd h0 hhi0
      set hi := reg st5.data .rax with hhi_def
      have hdrop : (r.drop 10).length = r.length - 10 := by simp
      have hN : (reg st4.data .rdi).toNat = 24 * 2 ^ (r.drop 10).length := by
        rw [hrdi, hdrop, BitVec.toNat_ofNat]
        have : 2 ^ (r.length - 10) ≤ 2 ^ 49 := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      rw [hN] at hha hlive2
      have hpos : 0 < 24 * 2 ^ (r.drop 10).length := by positivity
      have hhi_nw : NoWrap hi (24 * 2 ^ (r.drop 10).length) := hha.2.1
      have hborn : ∀ i < 24 * 2 ^ (r.drop 10).length, Born σ m0 (hi + BitVec.ofNat 64 i) := fun i hi' ↦
        (hha.2.2 i hi').1.elim (h.own _) fun hx ↦ hx.elim
          (fun hn ↦ hmid.born_of_none (KeccakGkr.isNone_of_kept hk34 hn)) False.elim
      have hs8 : SameOutside st5.data.dmem st6.data.dmem (InRange (fb m0) 8) := fun q hq ↦
        hu56 q (not_written_below (N := 8) rfl (by rw [hmem6]; decide) (by decide)
          (by rw [hfb]; omega) hq)
      have hmid6 := hmid5.frame_writes hpre hk56 fun q hq ↦ hs8 q fun hin ↦ hq (by
        unfold InRange at hin ⊢; omega)
      have hrsp6' : rspOf st6.data = fb m0 := by
        show st6.data.regs.get64 .rsp = _
        rw [hm6.regs _ _ hrsp6]
        exact Trace.add_ofInt_zero _
      have hr12_5 : reg st5.data .r12 = reg m0 .rdi :=
        (hsv5.1 .r12 rfl).trans ((hm.regs _ _ hr12_4).trans h.r12)
      have hrbp5 : reg st5.data .rbp = BitVec.ofNat 64 (r.length - 10) :=
        (hsv5.1 .rbp rfl).trans ((hm.regs _ _ hrbp4).trans hnhi)
      have hr15_5 : reg st5.data .r15 = BitVec.ofNat 64 (r.length - 10) :=
        (hsv5.1 .r15 rfl).trans ((hm.regs _ _ hr15_4).trans hsh)
      have hpow : (BitVec.ofNat 64 (2 ^ (r.length - 10)) : BitVec 64) =
          BinOp.apply .shl .W64 (BitVec.ofNat 64 1) (BitVec.ofNat 64 (r.length - 10)) := by
        rw [Trace.shl_apply _ _ (by omega), Nat.mul_one]
      have hrdi6' : reg st6.data .rdi = reg m0 .rdi + BitVec.ofNat 64 240 := by
        show st6.data.regs.get64 .rdi = _
        rw [hm6.regs _ _ hrdi6]
        show BinOp.apply .add .W64 (BitVec.ofNat 64 240) (reg st5.data .r12) = _
        rw [hr12_5, Trace.add_apply, BitVec.add_comm]
      have hrcx6' : reg st6.data .rcx = BitVec.ofNat 64 (2 ^ (r.length - 10)) := by
        show st6.data.regs.get64 .rcx = _
        rw [hm6.regs _ _ hrcx6, hpow]
        show BinOp.apply .shl .W64 (BitVec.ofNat 64 1) (reg st5.data .r15) = _
        rw [hr15_5]
      have hrdx6' : reg st6.data .rdx = hi := hm6.regs _ _ hrdx6
      have hrsi6' : reg st6.data .rsi = BitVec.ofNat 64 (r.length - 10) :=
        (hm6.regs _ _ hrsi6).trans hrbp5
      have hhiLive : (hi, 24 * 2 ^ (r.drop 10).length) ∈ σ2.live := by
        rw [hlive2]; exact List.mem_cons_self
      have hhiOff : ∀ i < 24 * 2 ^ (r.drop 10).length, ¬ σ2.own (hi + BitVec.ofNat 64 i) ∧
          ¬ X.Shared lines st6.data.dmem (hi + BitVec.ofNat 64 i) := fun i hi' ↦
        ⟨(hha.2.2 i hi').2.1, hmid6.born_not_shared hpre (hborn i hi') (hpre.born_not_line (hborn i hi'))⟩
      have hareaOff : ∀ {a : BitVec 64} {n : Nat}, AreaRo S σ X lines m0 a n → ∀ j < n,
          (m0.dmem.get? (a + BitVec.ofNat 64 j)).isSome ∧ ¬ σ.own (a + BitVec.ofNat 64 j) :=
        fun ha j hj ↦ ⟨(ha.off hj).1, (ha.off hj).2.1⟩
      have harea : ∀ {a : BitVec 64} {n : Nat}, AreaRo S σ X lines m0 a n → 0 < n →
          AreaRo (S - levelBytes) σ2 X lines st6.data a n := fun ha hn ↦ by
        have := hmid6.areaRo_inner hpre hrsp6' ha (o := 0) (n' := _) (by omega) hn
        rwa [BitVec.add_zero] at this
      have hinner : FillTabPre rt (S - levelBytes) Sc σ2 X lines (r.drop 10) st6.data := {
        rt := hmid6.rtPre hpre hrsp6' (by unfold levelBytes; omega)
        df := hm6.df.trans hdf5
        rsp16 := by have := hpre.rsp16; rw [hrsp6', hfb]; omega
        hS := by unfold stackFor levelBytes at *; rw [hdrop]; omega
        hSc := hSc
        rsi := by rw [hrsi6', hdrop]
        rcx := by rw [hrcx6', hdrop]
        rAt := fun i hi' ↦ by
          rw [hrdi6']
          have := hmid6.rAt hpre (by omega) (i + 10) (by simp at hi'; omega)
          rw [FillDbl.addr_ofNat_add, show 240 + 24 * i = 24 * (i + 10) by omega]
          simpa [Nat.add_comm] using this
        rA := by
          rw [hrdi6', hdrop, show 24 * (r.length - 10) = 24 * (r.length - 10) from rfl]
          exact hmid6.area_inner hpre hrsp6' hpre.rA (o := 240) (by omega) (by omega)
        out := by
          rw [hrdx6']
          -- `hi`'s bytes were the runtime's or unmapped, so none of the entry's stack
          exact ⟨Mapped.of_kept hha.1 (fun q hq ↦ hk56 q hq), hhi_nw,
            fun i hi' hs ↦ hpre.born_not_stack (hborn i hi')
              (hpre.callee_scratchRet hrsp6' (by unfold levelBytes; omega) hs),
            (hmid6.frame.2.2.2.2.2.1).2.1 _ hhiLive, fun i hi' ↦ hhiOff i hi'⟩
        apOR := fun _ ↦ by
          rw [hrdx6', hrdi6']
          exact born_apart hpos (by rw [hdrop]; omega) hhi_nw hborn fun j hj ↦ by
            rw [hdrop] at hj
            rw [FillDbl.addr_ofNat_add]; exact hareaOff hpre.rA.ro _ (by omega)
        one := hmid6.areaRo_word hpre hpre.oneA hpre.apOConst.1 hpre.one
        oneA := harea hpre.oneA (by decide)
        s32 := hmid6.areaRo_word hpre hpre.s32A hpre.apOConst.2.1 hpre.s32
        s32Al := hpre.s32Al
        s32A := harea hpre.s32A (by decide)
        s16 := hmid6.areaRo_word hpre hpre.s16A hpre.apOConst.2.2 hpre.s16
        s16Al := hpre.s16Al
        s16A := harea hpre.s16A (by decide)
        apOConst := by
          rw [hrdx6']
          exact ⟨born_apart hpos (by decide) hhi_nw hborn (hareaOff hpre.oneA),
            born_apart hpos (by decide) hhi_nw hborn (hareaOff hpre.s32A),
            born_apart hpos (by decide) hhi_nw hborn (hareaOff hpre.s16A)⟩
        disp := hmid6.disp
        stack := fun q hq ↦ (hmid6.stack hpre (hpre.callee_scratchRet hrsp6'
          (T := S - levelBytes) (by unfold levelBytes; omega) hq)).2.2.1
        there := hmid6.there hpre }
      have hdf6 : st6.data.df = false := hm6.df.trans hdf5
      have hrbx6' : reg st6.data .rbx = BitVec.ofNat 64 (2 ^ r.length) :=
        (hm6.regs _ _ hrbx6).trans ((hsv5.1 .rbx rfl).trans ((hm.regs _ _ hrbx4).trans h.rbx))
      have hr13_6' : reg st6.data .r13 = hi := hm6.regs _ _ hr13_6
      have hr14_6' : reg st6.data .r14 = BitVec.ofNat 64 (2 ^ (r.length - 10)) := by
        show st6.data.regs.get64 .r14 = _
        rw [hm6.regs _ _ hr14_6, hpow]
        show BinOp.apply .shl .W64 (BitVec.ofNat 64 1) (reg st5.data .r15) = _
        rw [hr15_5]
      -- The frame above the return slot, and `low`, from `st` to `st6`.
      have hfr6 : ∀ q, InRange (fb m0 + 8#64) 232 q → ¬ InRange (fb m0) 72 q →
          st6.data.dmem.get? q = st.data.dmem.get? q := fun q hq hq' ↦ by
        rw [hs8 q fun hin ↦ by
            rw [Runtime.inRange_iff (by rw [hfb]; omega)] at hin
            rw [Runtime.inRange_iff (by rw [toNat_add (by omega), hfb]; omega),
              show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, toNat_add (by omega)] at hq
            omega,
          hkeep5 q hq, hs4 q hq']
      have hlo4 : ∀ i < 24 * 2 ^ (r.take 10).length, ¬ σc.own (lo + BitVec.ofNat 64 i) ∧
          (st4.data.dmem.get? (lo + BitVec.ofNat 64 i)).isSome := fun i hi' ↦
        ⟨(hmid4.frame.2.2.1).1 _ h.low.live i hi',
          ((hmid4.frame.2.2.1).2.2 _ h.low.live).1 i hi'⟩
      have hlo6 : ∀ i < 24 * 2 ^ (r.take 10).length,
          st6.data.dmem.get? (lo + BitVec.ofNat 64 i) = st.data.dmem.get? (lo + BitVec.ofNat 64 i) :=
        fun i hi' ↦ by
          have hb := h.low.born i hi'
          rw [hs8 _ fun hin ↦ hpre.born_not_stack hb (hpre.fb_scratch (by unfold InRange at hin ⊢; omega)),
            KeccakGkr.Frame.get_eq (KeccakGkr.Frame.of_post hal.1) (hlo4 i hi').1
              (fun hs ↦ hpre.born_not_stack hb (by
                have := (hpre.callee_scratch hrsp4' (q := lo + BitVec.ofNat 64 i)
                  (by unfold scratch at hs; unfold scratchRet InRange at *; omega)).1
                exact this)) (fun h ↦ h.elim) (hlo4 i hi').2,
            hs4 _ fun hin ↦ hpre.born_not_stack hb (hpre.fb_scratch (by unfold InRange at hin ⊢; omega))]
      obtain ⟨d6, pc6⟩ := st6
      simp only at hpc6 hret6
      subst hpc6
      refine Eventually.bind (ih (S - levelBytes) σ2 lines (r.drop 10) (by simp; omega) d6 hinner)
        fun st7 h7 ↦ ?_
      rcases h7 with ⟨hpc7, hrsp7, hpost⟩ | hstop
      swap
      · exact .done _ (.inr hstop)
      obtain ⟨hsv7, hdf7, hhk7, hval7, σ3, lines3, hfr7, hlive7, hnl7, hdisp7, hsi7, hnew7⟩ := hpost
      have hdisp6 := hmid6.disp
      have hrdx6'' : reg d6 .rdx = hi := hrdx6'
      have hrsp6'' : rspOf d6 = fb m0 := hrsp6'
      have hscr7 : ∀ q, scratch d6 (S - levelBytes) q → scratch m0 S q ∧ ¬ q.toNat ≥ (fb m0).toNat := by
        intro q hq
        unfold levelBytes at hq
        rw [scratch_iff (by rw [hrsp6'', hfb]; omega), hrsp6'', hfb] at hq
        rw [scratch_iff (by omega), hfb]
        omega
      -- The frame above the return slot is kept by the recursive call.
      have hfk7 : ∀ q, InRange (fb m0 + 8#64) 240 q → st7.data.dmem.get? q = d6.dmem.get? q := by
        intro q hq
        rw [Runtime.inRange_iff (by rw [toNat_add (by omega), hfb]; omega), show (8#64 : BitVec 64) =
          BitVec.ofNat 64 8 from rfl, toNat_add (by omega), hfb] at hq
        have hq0 : scratchRet m0 S q := by rw [hpre.scratchRet_iff]; omega
        obtain ⟨hmq, hoq, hsq, -⟩ := hmid6.stack hpre hq0
        refine KeccakGkr.Frame.get_eq hfr7 hoq (fun hw ↦ ?_) (fun hg ↦ hsq (.inl (.inr (.inr hg)))) hmq
        rcases hw with hw | hw | hw
        · have := (hscr7 q hw).2; rw [hfb] at this; omega
        · rw [hrdx6''] at hw
          obtain ⟨j, hj, he⟩ := eq_add_of_inRange hw
          exact hpre.born_not_stack (he ▸ hborn j hj) hq0
        · exact hsq (.inl hw)
      have htrans : ∀ q, InRange (fb m0 + 8#64) 232 q → st7.data.dmem.get? q = st4.data.dmem.get? q :=
        fun q hq ↦ by
          rw [hfk7 q (by unfold InRange at hq ⊢; omega), hs8 q fun hin ↦ by
              rw [Runtime.inRange_iff (by rw [hfb]; omega)] at hin
              rw [Runtime.inRange_iff (by rw [toNat_add (by omega), hfb]; omega),
                show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, toNat_add (by omega)] at hq
              omega, hkeep5 q hq]
      have hword7 : ∀ {o v : Nat}, 8 ≤ o → o + 8 ≤ 240 → WordAt st4.data.dmem (fb m0 + BitVec.ofNat 64 o) 8 v →
          WordAt st7.data.dmem (fb m0 + BitVec.ofNat 64 o) 8 v := fun {o v} h1 h2 hw ↦ hw.of_agree fun i hi' ↦
        htrans _ (by
          rw [FillDbl.addr_ofNat_add, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl,
            show o + i = 8 + (o - 8 + i) by omega, ← FillDbl.addr_ofNat_add]
          exact Runtime.inRange_add (by decide) (by omega))
      -- `out`'s word, not written by the walk to `high`'s `malloc`.
      have hout4 : WordAt st4.data.dmem (fb m0 + BitVec.ofNat 64 16) 8 (reg m0 .rdx).toNat :=
        h.out.of_agree fun i hi' ↦ hu34 _ fun ⟨w, hw, b, sz, hb', h1, h2⟩ ↦ by
          rw [hmem4] at hw
          have ha : (fb m0 + BitVec.ofNat 64 16 + BitVec.ofNat 64 i).toNat = (fb m0).toNat + 16 + i := by
            rw [FillDbl.addr_ofNat_add, toNat_add (by omega)]; omega
          rw [ha] at h1 h2
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw with rfl | rfl | rfl | rfl <;> cases hb' <;> simp at h1 h2 <;> omega
      -- A table's byte the call keeps: live in `σ2`, made of `Born` bytes off `m0`'s lines, apart from
      -- `high`.
      have hkeep7 : ∀ q, ¬ σ2.own q → (d6.dmem.get? q).isSome → Born σ m0 q →
          ¬ InRange hi (24 * 2 ^ (r.drop 10).length) q → st7.data.dmem.get? q = d6.dmem.get? q :=
        fun q ho hmq hb hnh ↦ KeccakGkr.Frame.get_eq hfr7 ho (fun hw ↦ by
            rcases hw with hw | hw | hw
            · have h1 := (hscr7 q hw).1
              unfold scratch at h1
              exact hpre.born_not_stack hb (by unfold scratchRet InRange at *; omega)
            · rw [hrdx6''] at hw; exact hnh hw
            · exact hmid6.born_not_shared hpre hb (hpre.born_not_line hb) (.inl hw))
          (fun hg ↦ hpre.born_not_line hb hg) hmq
      have hloLive2 : (lo, 24 * 2 ^ (r.take 10).length) ∈ σ2.live := by
        rw [hlive2]; exact List.mem_cons_of_mem _ h.low.live
      have hlapart : ∀ i < 24 * 2 ^ (r.take 10).length,
          ¬ InRange hi (24 * 2 ^ (r.drop 10).length) (lo + BitVec.ofNat 64 i) := fun i hi' hin ↦ by
        obtain ⟨j, hj, he⟩ := eq_add_of_inRange hin
        have := (hha.2.2 j hj).1
        rw [← he] at this
        rcases this with h1 | h1 | h1
        · exact (hlo4 i hi').1 h1
        · exact KeccakGkr.not_isNone_of_isSome (hlo4 i hi').2 h1
        · exact h1
      have hσ2live := hmid6.frame.2.2.1
      have hnotRt : ∀ {a : BitVec 64} {n : Nat}, (a, n) ∈ σ2.live → (∀ i < n, Born σ m0 (a + BitVec.ofNat 64 i)) →
          ∀ i < X.T, ∀ j < n, ¬ InRange (lineBlock (lines3 i)).1 (lineBlock (lines3 i)).2 (a + BitVec.ofNat 64 j) :=
        fun hl hb i hi' j hj hin ↦ by
          rcases hnl7 i hi' _ hin with h1 | h1 | h1
          · exact hσ2live.1 _ hl j hj h1
          · exact KeccakGkr.not_isNone_of_isSome ((hσ2live.2.2 _ hl).1 j hj) h1
          · exact hpre.born_not_line (hb j hj) h1
      have hmid7 : Mid rt S σ X lines r m0 σ3 lines3 st7.data := {
        frame := (hmid6.frame.trans hfr7).mono (fun q hq ↦ by
            rcases hq with hq | hq | hq | hq
            · exact hq
            · exact .inl (hscr7 q hq).1
            · rw [hrdx6''] at hq
              obtain ⟨j, hj, he⟩ := eq_add_of_inRange hq
              exact .inr (.inr (.inr (he ▸ hborn j hj)))
            · exact .inr (.inr (.inl (Disp.W_since hmid6.started hq))))
          fun q hq ↦ hq.elim id .inl
        live := fun b hb hpos hne ↦ hlive7 b (hmid6.live b hb hpos hne) hpos hne
        newLines := fun i hi' q hq ↦ by
          rcases hnl7 i hi' q hq with h1 | h1 | h1
          · rcases hmid6.frame.2.2.2.2.1 q h1 with h2 | h2 | h2
            · exact .inr (.inl h2)
            · exact .inr (.inr h2)
            · exact h2
          · exact hmid6.gf_of_none h1
          · exact .inl h1
        disp := hdisp7
        since := fun hT ↦ (hmid6.since hT).trans (hsi7 hT)
        saves := hmid6.saves.of_agree fun q hq ↦ hfk7 q (by
          rw [Runtime.inRange_iff (by rw [toNat_add (by omega), hfb]; omega), toNat_add (by omega),
            hfb] at hq
          rw [Runtime.inRange_iff (by rw [toNat_add (by omega), hfb]; omega),
            show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, toNat_add (by omega), hfb]
          omega)
        hole := hmid6.hole.trans hhk7 }
      exact cont st7 σ3 lines3 hi {
        pc := by rw [hpc7]; exact hret6
        rsp := by rw [hrsp7, hrsp6'']
        df := hdf7
        rbx := (hsv7.1 .rbx rfl).trans hrbx6'
        r13 := (hsv7.1 .r13 rfl).trans hr13_6'
        r14 := (hsv7.1 .r14 rfl).trans hr14_6'
        n16 := hn16
        mid := hmid7
        low := ⟨hlive7 _ hloLive2 (by positivity) fun i hi' he ↦ hpre.born_not_line
            (h.low.born 0 (by positivity)) ⟨i, hi', by rw [← he]; unfold InRange; simp⟩,
          h.low.born, hnotRt hloLive2 h.low.born,
          fun x hx ↦ eAt_of_agree (h.low.val x hx) fun t ht ↦ by
            have hlt : 24 * x + t < 24 * 2 ^ (r.take 10).length := by omega
            rw [FillDbl.addr_ofNat_add, hkeep7 _ ((hσ2live.1 _ hloLive2 _ hlt))
              (((hσ2live.2.2 _ hloLive2).1 _ hlt)) (h.low.born _ hlt) (hlapart _ hlt), hlo6 _ hlt]⟩
        high := ⟨hlive7 _ hhiLive hpos fun i hi' he ↦ hpre.born_not_line (hborn 0 hpos)
            ⟨i, hi', by rw [← he]; unfold InRange; simp⟩,
          hborn, hnotRt hhiLive hborn, fun x hx ↦ by have := hval7 x hx; rwa [hrdx6''] at this⟩
        out := hword7 (by decide) (by decide) hout4
        lowCap := hword7 (by decide) (by decide) hcap4
        lowPtr := hword7 (by decide) (by decide) hptr4
        lowLen := hword7 (by decide) (by decide) hlen4
        distinct := fun he ↦ by
          have hd := hmid6.frame.2.2.1.2.1
          unfold LiveDisjoint at hd
          rw [hlive2] at hd
          have hap := (List.pairwise_cons.mp hd).1 _ h.low.live
          subst he
          unfold Apart at hap
          simp only at hap
          have : 0 < 2 ^ (r.take 10).length := Nat.two_pow_pos _
          omega
        fresh := ((h.fresh.trans (NewLiveIn.of_sub (σ' := σ2)
            (e := [(hi, 24 * 2 ^ (r.drop 10).length)]) fun b hb ↦ by
              rw [hlive2] at hb
              exact (List.mem_cons.mp hb).symm.imp_right List.mem_singleton.mpr)).trans hnew7).weaken
          fun _ hb _ ↦ by simpa [tableBlocks] using hb }
  · -- `n - 10 > 58`: `handle_error`.
    obtain ⟨hm, -, hpc⟩ := h4
    have hr : reg st4.data .rsp - 8#64 = fb m0 := by
      show st4.data.regs.get64 .rsp - 8#64 = fb m0
      rw [hm.regs _ _ highAFacts.2.2.2.2.2.2.2.1]
      show fb m0 + BitVec.ofInt 64 8 - 8#64 = fb m0
      rw [show BitVec.ofInt 64 8 = 8#64 from rfl, BitVec.add_sub_cancel]
    have hmap : Mapped st4.data.dmem (fb m0) 8 :=
      EqTabSer.Mapped.sub (fun i hi ↦ hk34 _ (hmid.fb_mapped hpre i hi)) le_rfl (by omega)
        (by rw [hfb]; omega)
    rw [← hr] at hmap
    exact stop_of_walk hp wStop55 (by simp [stopEntries]) hpc hmap
      (by rw [hr]; unfold NoWrap; rw [hfb]; omega) fun st h ↦ .inr h

end

end ProverX64V3Clmul.Mle.FillTab
