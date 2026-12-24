module

import ProverAsm.Heavy
public import ProverX64V3Clmul.Mle.MleEval.CCall
public import ProverX64V3Clmul.Mle.MleEval.RowLoop

/-!
# `mle_eval` with three or more coordinates: the rows (x86-64)

From 35 (`AtC35`, back from `packed_eq`): `wC2` computes `R = |table| >> L` rows (none, to `L12`,
never) and calls `malloc(24 R)`; `wC3` from 48 goes to the stop at 309 on a null result (`L14`,
53, never: `2^L ≤ |table|`); `wC4` from `L18` (67) checks `8 |low| = 2^L` (to `L29`, 293, never),
no chunk (to `L27`, 234, never) and sets up the row loop (`RowPre`), which writes every row's
`dot_base` against `packed_eq`'s weights at `buf + 24 h` (`rows_run`, `rowVal_eq`). `rows_c` ends
at `L24` (247, `AtC247`).
-/

namespace ProverX64V3Clmul.Mle.MleEval

open NativeRustcX64 NativeRustcX64.Sym LeanVM.Parameters LeanVM.Prover ProverAsm.Runtime
  ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
  ProverX64V3Clmul.Field.MultilinearMleEval
open ProverAsm.Contract.Commit.MleEvalPar (MleEvalPre MleEvalParPost mleRegions mleValue length_flatMap_E)
open ProverX64V3Clmul.KeccakGkr (Frame)
open ProverX64V3Clmul.Mle.FillTab (Disp DispAt DispParts mleDisp Born Gf)
open ProverX64V3Clmul.Mle.EqEval (EAt)
open ProverX64V3Clmul.Pool.GPowers (reg_of_keepsAll)

@[expose] public section

/-- The rows: `2^(|point| - L)`. -/
abbrev rOf (n : Nat) : Nat := 2 ^ (n - lowOf n)

/-- Row `h`'s value: `dot_base` of `packed_eq`'s weights and the row's `2^L` words. -/
def rowsFn (table : List K) (point : List E) (h : Nat) : E :=
  ProverAsm.Mle.dotBase (ProverAsm.Mle.packedEq 0 (point.take (lowOf point.length)))
    fun l ↦ (padA table point.length).getD (h * 2 ^ lowOf point.length + l) 0

/-- **At `L24` (247), every row written**: RSP the frame's base plus `8`; `|point|` in RBX, `L` in
R13, `R` in RCX, the rows' block `buf` in RAX, the result in RDI; the pushes, the entry's return
address, the point at `16`, `R` at `56`, `packed_eq`'s `Vec` at `72` in the frame; the run's state
(`CRun`) with `p`'s and `buf`'s blocks live, newly; the rows' values at `buf`. -/
structure AtC247 [Host] (k : Nat) (rt : Runtime) (S : Nat) (σ : RtState) (X : Disp)
    (L0 : Nat → BitVec 64 × Nat) (table : List K) (point : List E) (m0 : MachineData) (σc : RtState)
    (Lc : Nat → BitVec 64 × Nat) (p buf : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 247)
  rsp : reg st.data .rsp = fb m0 + 8#64
  rbx : reg st.data .rbx = reg m0 .r8
  r13 : reg st.data .r13 = BitVec.ofNat 64 (lowOf (reg m0 .r8).toNat)
  rcx : reg st.data .rcx = BitVec.ofNat 64 (rOf (reg m0 .r8).toNat)
  rax : reg st.data .rax = buf
  rdi : reg st.data .rdi = reg m0 .rdi
  df : st.data.df = false
  push : ∀ j < 6, WordAt st.data.dmem (fb m0 + BitVec.ofNat 64 (112 + 8 * j)) 8
    (reg m0 (FoldLadder.pushedAt j)).toNat
  ret : ∀ j < 8, st.data.dmem.get? (rspOf m0 + BitVec.ofNat 64 j) = m0.dmem.get? (rspOf m0 + BitVec.ofNat 64 j)
  w16 : WordAt st.data.dmem (fb m0 + BitVec.ofNat 64 16) 8 (reg m0 .rcx).toNat
  w56 : WordAt st.data.dmem (fb m0 + BitVec.ofNat 64 56) 8 (rOf (reg m0 .r8).toNat)
  w72 : WordAt st.data.dmem (fb m0 + BitVec.ofNat 64 72) 8 (wOf (reg m0 .r8).toNat)
  w80 : WordAt st.data.dmem (fb m0 + BitVec.ofNat 64 80) 8 p.toNat
  run : CRun rt S σ X L0 m0 σc Lc st.data
  nl : NewLiveIn σ σc X.T L0 Lc [(p, 192 * wOf (reg m0 .r8).toNat), (buf, 24 * rOf (reg m0 .r8).toNat)]
  pLive : (p, 192 * wOf (reg m0 .r8).toNat) ∈ σc.live
  pBorn : ∀ i < 192 * wOf (reg m0 .r8).toNat, Gf σ X L0 m0 (p + BitVec.ofNat 64 i)
  pLines : ∀ i < X.T, ∀ q, InRange (lineBlock (Lc i)).1 (lineBlock (Lc i)).2 q →
    ¬ InRange p (192 * wOf (reg m0 .r8).toNat) q
  bufLive : (buf, 24 * rOf (reg m0 .r8).toNat) ∈ σc.live
  pBuf : (p, 192 * wOf (reg m0 .r8).toNat) ≠ (buf, 24 * rOf (reg m0 .r8).toNat)
  bufBorn : ∀ i < 24 * rOf (reg m0 .r8).toNat, Gf σ X L0 m0 (buf + BitVec.ofNat 64 i)
  bufLines : ∀ i < X.T, ∀ q, InRange (lineBlock (Lc i)).1 (lineBlock (Lc i)).2 q →
    ¬ InRange buf (24 * rOf (reg m0 .r8).toNat) q
  rows : ∀ x < rOf (reg m0 .r8).toNat, EAt st.data.dmem (buf + BitVec.ofNat 64 (24 * x)) (rowsFn table point x)

end

public section

/-- `1 << L`, `2^n & -(2^L)` and `2^n >> L`, for `L ≤ 10` and `L ≤ n < 64`. -/
theorem rows_bits : ∀ n < 64, ∀ L < 11, L ≤ n →
    BinOp.apply .shl .W64 (BitVec.ofNat 64 1) (BitVec.ofNat 64 L) = BitVec.ofNat 64 (2 ^ L) ∧
    BinOp.apply .and .W64 (BitVec.ofNat 64 (2 ^ n)) (UnOp.apply .neg .W64 (BitVec.ofNat 64 (2 ^ L))) =
      BitVec.ofNat 64 (2 ^ n) ∧
    BinOp.apply .shr .W64 (BitVec.ofNat 64 (2 ^ n)) (BitVec.ofNat 64 L) = BitVec.ofNat 64 (2 ^ (n - L)) := by
  decide +kernel

/-- `W << 6` for `W ≤ 128`. -/
theorem shl6_bits : ∀ W < 129,
    BinOp.apply .shl .W64 (BitVec.ofNat 64 W) (BitVec.ofNat 64 6) = BitVec.ofNat 64 (64 * W) := by
  decide +kernel

/-- `2^L >> 3` for `L ≤ 10`. -/
theorem shr3_bits : ∀ L < 11,
    BinOp.apply .shr .W64 (BitVec.ofNat 64 (2 ^ L)) (BitVec.ofNat 64 3) = BitVec.ofNat 64 (2 ^ L / 8) := by
  decide +kernel

end

public section

variable [Host] {k : Nat} {rt : Runtime} {S Sc : Nat} {σ σc : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {table : List K} {point : List E} {m0 : MachineData} {w0 : Nat}
  {Lc : Nat → BitVec 64 × Nat} {p : BitVec 64}

/-- **The rows**: from 35, `malloc(24 R)` and the row loop, to `L24` (`AtC247`) or a stop. -/
theorem rows_c (hp : Placed code k) (hmal : MallocSpec rt Sc) (hS : evalStack Sc ≤ S)
    (hpre : MleEvalPre rt S σ T pool wp cell sc table point m0)
    {st : MachineState}
    (H : AtC35 k rt S σ (mleDisp T pool wp cell w0 sc) sc.lines point m0 σc Lc p st)
    (hn3 : 3 ≤ (reg m0 .r8).toNat) {R : MachineState → Prop} (hR : ∀ st, AtStop st → R st)
    (cont : ∀ σc' buf st', AtC247 k rt S σ (mleDisp T pool wp cell w0 sc) sc.lines table point m0 σc' Lc
      p buf st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hP := hpre.parts
  have hpre0 := hpre
  obtain ⟨hdf0, hal, hrt, -, htab, hlen, hpt, hpl, hle, hmo, htabs, -, -, hrg, -, -, -, -, -, -, -⟩ := hpre0
  unfold evalStack at hS
  obtain ⟨⟨hS0, hR8, hsmap⟩, -, -, hsown, hgot, hgoff⟩ := id hrt
  set X := mleDisp T pool wp cell w0 sc with hX
  set Rs := (rspOf m0).toNat with hRs
  have hst160 : StackOk m0 160 := ⟨by omega, hR8, fun i hi ↦ by
    have := hsmap (S - 160 + i) (by omega)
    rwa [show rspOf m0 - BitVec.ofNat 64 S + BitVec.ofNat 64 (S - 160 + i) =
      rspOf m0 - BitVec.ofNat 64 160 + BitVec.ofNat 64 i by bv_omega] at this⟩
  have hfbN : (fb m0).toNat = Rs - 160 := ProverX64V3Clmul.Calib.stackBelow_toNat hst160.1
  have hfnw := ProverX64V3Clmul.Calib.frame_noWrap hst160
  have hsr : ∀ {q : BitVec 64}, scratchRet m0 S q ↔ Rs - S ≤ q.toNat ∧ q.toNat < Rs + 8 :=
    KeccakGkr.scratchRet_iff hS0 hR8
  have hfbo : ∀ o, o < 168 → (fb m0 + BitVec.ofNat 64 o).toNat = Rs - 160 + o := fun o ho ↦ by
    rw [EqTabSer.toNat_add (by rw [hfbN]; omega), hfbN]
  have hFsr : ∀ {q : BitVec 64}, InRange (fb m0) 168 q → scratchRet m0 S q := fun {q} h ↦ by
    rw [Runtime.inRange_iff (by rw [hfbN]; omega), hfbN] at h
    exact hsr.mpr ⟨by omega, by omega⟩
  have hshS : ∀ q, scratchRet m0 S q → ¬ X.Shared sc.lines m0.dmem q := fun q hq ↦ hP.stack q hq
  set n := (reg m0 .r8).toNat with hndef
  set L := lowOf n with hL
  have hL3 : 3 ≤ L := by simp [hL, lowOf]; omega
  have hL10 : L ≤ 10 := Nat.min_le_right _ _
  have hLn : L ≤ n := Nat.min_le_left _ _
  have hn63 : n ≤ 63 := by omega
  obtain ⟨hb1, hb2, hb3⟩ := rows_bits n (by omega) L (by omega) hLn
  have hRP : rOf n * 2 ^ L = 2 ^ n := by rw [rOf, ← pow_add]; congr 1; omega
  have hR1 : 1 ≤ rOf n := Nat.one_le_two_pow
  have h2L : 8 ≤ 2 ^ L := by have := Nat.pow_le_pow_right (n := 2) (by decide) hL3; simpa using this
  have hR8' : rOf n * 8 ≤ 2 ^ n := by rw [← hRP]; exact Nat.mul_le_mul_left _ h2L
  have hRle : rOf n ≤ 2 ^ n := by rw [← hRP]; exact Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
  have h2n : 2 ^ n ≤ 2 ^ 63 := Nat.pow_le_pow_right (by decide) hn63
  have hR64 : 24 * rOf n < 2 ^ 64 := by
    by_cases h10 : n < 10
    · have h0 : n - L = 0 := by simp [hL, lowOf]; omega
      unfold rOf
      rw [← hL, h0]
      norm_num
    · have hL' : L = 10 := by simp [hL, lowOf]; omega
      have := hRP
      rw [hL', show (2 : Nat) ^ 10 = 1024 by norm_num] at this
      omega
  have hW8 : 2 ^ L = 8 * wOf n := by
    have h8 : 8 ∣ 2 ^ L := by have := pow_dvd_pow 2 hL3; simpa using this
    unfold wOf
    rw [← hL]
    omega
  have hWpos := wOf_pos hn3
  have hlenT : table.length = 2 ^ n := by
    rw [← hlen]; exact H.len
  -- The walk from 35: `R`, `malloc(24 R)`.
  set d := st.data with hd
  have hmIn : "malloc" ∈ runtimeSyms := by simp [runtimeSyms]
  have hGd := H.run.frame.2.2.2.2.2
  obtain ⟨hGw, hGnw, -⟩ := hGd.1 "malloc" hmIn
  have hGoff : ∀ i < 8, ¬ scratchRet m0 S (gotAddr "malloc" + BitVec.ofNat 64 i) := hgoff "malloc" hmIn
  have hFm : Mapped d.dmem (fb m0) 168 := fun i hi ↦ H.run.frame.1 _ (hst160.2.2 i (by omega))
  let env1 : Env := { Env.ofMachine d [(fb m0, 168), (gotAddr "malloc", 8)] (fun _ ↦ 0)
    (Host.addrOf (k + 48)).toBitVec with roRegions := [1] }
  have hwf1 : env1.WFRo := by
    refine Env.wf_of_ro ⟨⟨hFm, hfnw⟩, ⟨hGw.1, hGnw⟩, trivial⟩ fun q q' b b' n' n'' hq hne h1 h2 ↦ ?_
    have hq2 := (List.getElem?_eq_some_iff.mp h1).1
    have hq2' := (List.getElem?_eq_some_iff.mp h2).1
    simp only [env1, Env.ofMachine, List.length_cons, List.length_nil] at hq2 hq2'
    have hq0 : q = 0 := by simp only [env1, List.mem_cons, List.not_mem_nil, or_false] at hq; omega
    subst hq0
    obtain rfl : q' = 1 := by omega
    simp only [env1, Env.ofMachine, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.some.injEq, Prod.mk.injEq] at h1 h2
    obtain ⟨rfl, rfl⟩ := h1
    obtain ⟨rfl, rfl⟩ := h2
    exact EqTabSer.apart_of_out (by omega) (by omega) hfnw fun j hj hin ↦ hGoff j hj (hFsr hin)
  have hm1 : Match env1 (gotS "malloc") d := by
    have h0 := match_ofMachine_ro (m := d) (regions := [(fb m0, 168), (gotAddr "malloc", 8)])
      (vars := fun _ ↦ 0) (ret := (Host.addrOf (k + 48)).toBitVec) (ro := [1])
      (sregions := [168, 8]) (known := [(.rsp, .ptr 0 8)]) (labels := [])
      (bounds := [alignFactAt 0 56 16]) (aliases := [(.label "malloc@GOTPCREL", 1, 0)])
      ⟨rfl, rfl, trivial⟩ ⟨?_, trivial⟩ trivial ⟨?_, trivial⟩ ⟨(BitVec.add_zero _).symm, trivial⟩
    · refine h0.withKnownBytes (r := 1) (off := 0) (n := 8) (v := .label "malloc") fun i hi ↦ ?_
      rw [show env1.mem0 = d.dmem from rfl, show env1.base 1 = gotAddr "malloc" from rfl, Nat.zero_add,
        hGw.byte hi]
      rw [Sym.eval, Sym.byteOf, Nat.pow_mul]
    · show reg d .rsp = fb m0 + BitVec.ofInt 64 8
      rw [H.rsp]; rfl
    · simp only [alignFactAt, Sym.eval, BinOp.apply, low_W64, ext_W64]
      show ((fb m0 + BitVec.ofInt 64 56) &&& BitVec.ofNat 64 15).toNat < 1
      rw [show BitVec.ofInt 64 56 = BitVec.ofNat 64 56 from rfl, BitVec.toNat_and,
        show (BitVec.ofNat 64 15).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
        hfbo 56 (by omega)]
      omega
  have hr15 : reg d .r15 = BitVec.ofNat 64 (2 ^ n) := by
    rw [H.r15, ← hlenT, ← hlen, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hr13 : reg d .r13 = BitVec.ofNat 64 L := H.r13
  have hrows : rowsS.eval env1 = BitVec.ofNat 64 (rOf n) := by
    show BinOp.apply .shr .W64 (BinOp.apply .and .W64 (reg d .r15) (UnOp.apply .neg .W64
      (BinOp.apply .shl .W64 (BitVec.ofNat 64 1) (reg d .r13)))) (reg d .r13) = _
    rw [hr15, hr13, hb1, hb2, hb3]
  obtain ⟨hmC2, hspC2, hdiC2, hbpC2, h14C2, h15C2, hkC2⟩ := c2_out
  refine walk_then hp wC2 hwf1 (by simp [AllOf, Stop.RetOk, env1]) H.pc hm1
    ⟨fun st1 h ↦ ?_, fun st1 h ↦ ?_, trivial⟩
  · -- No row: never.
    obtain ⟨-, hc, -⟩ := h
    have hc' : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (rowsS.eval env1) (rowsS.eval env1))
      (BitVec.ofNat 64 0) = true := hc.1
    rw [hrows] at hc'
    simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self, beq_iff_eq] at hc'
    have := congrArg BitVec.toNat hc'
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
    omega
  obtain ⟨hm2, -, hpc2⟩ := h
  set mc := st1.data with hmcdef
  have hreg2 : ∀ r v, wC2.S1.reg r = some v → reg mc r = v.eval env1 := fun r v hv ↦ hm2.regs r v hv
  have hrspc : rspOf mc = fb m0 := (hreg2 _ _ hspC2).trans (by
    show fb m0 + BitVec.ofInt 64 0 = fb m0
    rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero])
  have hcin : ∀ w ∈ wC2.S1.mem, w.r = 0 ∧ (w.off + w.n ≤ 8 ∨ 56 ≤ w.off ∧ w.off + w.n ≤ 64) := by
    rw [hmC2]; decide
  have hs2 : SameOutside d.dmem mc.dmem (fun q ↦ Rs - 160 ≤ q.toNat ∧ q.toNat < Rs - 152 ∨
      Rs - 104 ≤ q.toNat ∧ q.toNat < Rs - 96) := fun q hq ↦
    hm2.get?_mem0_ro hwf1 fun ⟨w, hw, b, sz, hb, h1, h2⟩ ↦ hq (by
      obtain ⟨hr, hwn⟩ := hcin w hw
      rw [hr] at hb
      simp only [env1, Env.ofMachine, List.getElem?_cons_zero, Option.some.injEq,
        Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      rw [hfbN] at h1 h2
      omega)
  have hkc : Kept d.dmem mc.dmem := hm2.kept_ro hwf1
  have C1 := H.run.walk hrt hshS hkc hs2 fun q hq ↦ by
    rw [KeccakGkr.scratch_iff hS0]
    omega
  have hrtc : RtPre rt Sc σc mc := C1.rtPre hrt hshS (d := 160) hrspc (by omega)
  have hrdic : (reg mc .rdi).toNat = 24 * rOf n := by
    rw [hreg2 _ _ hdiC2]
    simp only [x24, Sym.eval, BinOp.apply, low_W64, ext_W64]
    rw [hrows]
    have : 24 * rOf n < 2 ^ 64 := by omega
    rw [← BitVec.ofNat_mul, ← BitVec.ofNat_mul, ← BitVec.ofNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega)]
    omega
  refine call_leaf hpc2 (hmal σc) ⟨hrtc, by rw [hrdic]; omega, hm2.df.trans H.df⟩ fun st3 hpc3 hrsp3 hpost3 ↦ ?_
  obtain ⟨⟨σm, hal3⟩, hdf3⟩ := hpost3
  rw [hrdic] at hal3
  set m3 := st3.data with hm3def
  have Fm : Frame rt σc σm (scratch mc Sc) (fun _ ↦ False) mc m3 := Frame.of_post hal3.1
  have hscc : ∀ {q : BitVec 64}, scratch mc Sc q → scratch m0 S q := fun {q} hq ↦ by
    rw [KeccakGkr.scratch_iff (by rw [hrspc, hfbN]; omega), hrspc, hfbN] at hq
    rw [KeccakGkr.scratch_iff hS0]
    omega
  have hcs : ∀ q ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], calleeSaved q = true := by decide
  have hreg3 : ∀ q ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], reg m3 q = reg mc q :=
    fun q hq ↦ hal3.1.1.1 q (hcs q hq)
  have hrsp3 : rspOf m3 = fb m0 + 8#64 := by rw [hrsp3, hrspc]
  have hFm3 : Mapped m3.dmem (fb m0) 168 := fun i hi ↦ Fm.1 _ (hkc _ (hFm i hi))
  let env3 : Env := Env.ofMachine m3 [(fb m0, 168)] (fun _ ↦ 0) 0
  have hwf3 : env3.WFRo := Env.wf_of_ro ⟨⟨hFm3, hfnw⟩, trivial⟩ fun q q' _ _ _ _ _ hne h1 h2 ↦ by
    have := (List.getElem?_eq_some_iff.mp h1).1
    have := (List.getElem?_eq_some_iff.mp h2).1
    simp only [env3, Env.ofMachine, List.length_cons, List.length_nil] at *
    omega
  have hm3 : Match env3 callS m3 :=
    match_ofMachine (m := m3) (regions := [(fb m0, 168)]) (vars := fun _ ↦ 0)
      (ret := 0) (sregions := [168]) (known := [(.rsp, .ptr 0 8)])
      (labels := []) (bounds := [alignFactAt 0 56 16]) (aliases := []) ⟨rfl, trivial⟩
      ⟨by show rspOf m3 = fb m0 + BitVec.ofInt 64 8; rw [hrsp3]; rfl, trivial⟩ trivial
      ⟨by
        simp only [alignFactAt, Sym.eval, BinOp.apply, low_W64, ext_W64]
        show ((fb m0 + BitVec.ofInt 64 56) &&& BitVec.ofNat 64 15).toNat < 1
        rw [show BitVec.ofInt 64 56 = BitVec.ofNat 64 56 from rfl, BitVec.toNat_and,
          show (BitVec.ofNat 64 15).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
          hfbo 56 (by omega)]
        omega, trivial⟩ trivial
  obtain ⟨hmC3, hspC3, hdiC3, hkC3, hspC3'⟩ := c3_out
  -- The run's state after `malloc`.
  have C2 : CRun rt S σ X sc.lines m0 σm Lc m3 := C1.step Fm (fun q hq ↦ .inl (.inl (hscc hq)))
    (fun _ h ↦ h.elim) (fun q hq ↦ ⟨fun hs ↦ C1.shared_off hrt hshS hq
      (FillTab.scratchRet_of_scratch (hscc hs)), id⟩)
    (fun b hb hpos hl ↦ by
      have := C1.live b hb hpos hl
      rcases hal3.2 with ⟨-, hl3⟩ | ⟨-, -, -, hl3⟩ <;> rw [hl3] <;> simp [this])
    fun i hi hpos ↦ by
      have := (C1.disp.tls i hi).2.1 hpos
      rcases hal3.2 with ⟨-, hl3⟩ | ⟨-, -, -, hl3⟩ <;> rw [hl3] <;> simp [this]
  have hk03 : Kept m0.dmem m3.dmem := C2.frame.1
  have hr14 : reg m3 .r14 = BitVec.ofNat 64 (2 ^ L) := by
    rw [hreg3 .r14 (by simp), hreg2 _ _ h14C2]
    show BinOp.apply .shl .W64 (BitVec.ofNat 64 1) (reg d .r13) = _
    rw [hr13, hb1]
  have hr15' : reg m3 .r15 = BitVec.ofNat 64 (2 ^ n) := by
    rw [hreg3 .r15 (by simp), hreg2 _ _ h15C2]
    show BinOp.apply .and .W64 (reg d .r15) (UnOp.apply .neg .W64
      (BinOp.apply .shl .W64 (BitVec.ofNat 64 1) (reg d .r13))) = _
    rw [hr15, hr13, hb1, hb2]
  have h2Ln : 2 ^ L ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hLn
  refine walk_then hp wC3 hwf3 (by simp [AllOf, Stop.RetOk]) hpc3 hm3
    ⟨fun st4 h ↦ ?_, fun st4 h ↦ ?_, fun st4 h ↦ ?_, trivial⟩
  · -- A null result: `handle_error`.
    obtain ⟨hm4, -, hpc4⟩ := h
    exact stop_at_frame hp hst160 wP309 (by simp [stopEntries]) hpc4
      ((hm4.regs _ _ hspC3').trans rfl) (fun q hq ↦ hm4.kept_ro hwf3 q (hk03 q hq)) hR
  rotate_left
  · -- `2^L > |table|`: never.
    obtain ⟨-, hc4, -⟩ := h
    simp only [CondsOk, AllOf, and_true] at hc4
    obtain ⟨c2, -⟩ := hc4
    change (decide (reg m3 .r14 < reg m3 .r15) || (reg m3 .r14 == reg m3 .r15)) = false at c2
    rw [hr14, hr15'] at c2
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne, BitVec.lt_def,
      BitVec.toNat_ofNat] at c2
    have h1 : 2 ^ L % 2 ^ 64 = 2 ^ L := Nat.mod_eq_of_lt (by omega)
    have h2 : 2 ^ n % 2 ^ 64 = 2 ^ n := Nat.mod_eq_of_lt (by omega)
    rw [h1, h2] at c2
    rcases Nat.lt_or_eq_of_le h2Ln with h | h
    · exact (c2.1 h).elim
    · exact (c2.2 (by rw [h])).elim
  obtain ⟨hm4, hc4, hpc4⟩ := h
  set m4 := st4.data with hm4def
  have hd34 : m4.dmem = m3.dmem := hm4.dmem_eq_ro hwf3 hmC3
  have hreg4 : ∀ r v, wC3.S1.reg r = some v → reg m4 r = v.eval env3 := fun r v hv ↦ hm4.regs r v hv
  have hk4 : ∀ q ∈ [Reg64.rax, .rbx, .rbp, .r12, .r13, .r14, .r15], reg m4 q = reg m3 q := fun q hq ↦
    reg_of_keepsAll hreg4 hkC3 hq
  have C4 : CRun rt S σ X sc.lines m0 σm Lc m4 := { C2 with
    frame := C2.frame.congr hd34
    disp := by rw [hd34]; exact C2.disp
    arr := by rw [hd34]; exact C2.arr }
  -- The reduction's table.
  set rs := mleRegions m0 table.length point.length ++ [(sc.tbs 0 + addrOf inTaskDtpoffLabel, 1)] ++
    tlsIndexRegions [addrOf inTaskTlsIndexLabel] ++
    (tableRegions oodTables ++ vtableRegions (dispatchVtables fillEqVtables)) with hrs
  have hcR : (addrOf reduceConst, 16) ∈ rs := by
    simp only [hrs, List.mem_append]
    exact .inr (.inl (List.mem_map.mpr ⟨(".LCPI751_0", reduceShuffleBytes), by simp [oodTables], rfl⟩))
  have hcT := tableWord htabs (l := ".LCPI751_0") (bs := reduceShuffleBytes) (by simp [oodTables])
  rw [bytesVal_reduceShuffle] at hcT
  have hcA : FoldLadder.Area S σ m0 (addrOf reduceConst) 16 := areaOf hrg hcR hcT.1.1
  have hcF : Apart (fb m0) 168 (addrOf reduceConst) 16 := by
    have hap := hcA.2.2.1
    unfold Apart at hap ⊢
    rw [EqTabSer.toNat_sub_of hS0] at hap
    rw [hfbN]
    omega
  have hcM : Mapped m4.dmem (addrOf reduceConst) 16 := fun i hi ↦ by
    rw [hd34]; exact hk03 _ (hcT.1.1 i hi)
  have hFm4 : Mapped m4.dmem (fb m0) 168 := fun i hi ↦ by rw [hd34]; exact hFm3 i hi
  let env4 : Env := { Env.ofMachine m4 [(fb m0, 168), (addrOf reduceConst, 16)] (fun _ ↦ 0) 0 with
    roRegions := [1] }
  have hwf4 : env4.WFRo := by
    refine Env.wf_of_ro ⟨⟨hFm4, hfnw⟩, ⟨hcM, hcA.2.1⟩, trivial⟩
      fun q q' b b' n' n'' hq hne h1 h2 ↦ ?_
    have hq2 := (List.getElem?_eq_some_iff.mp h1).1
    have hq2' := (List.getElem?_eq_some_iff.mp h2).1
    simp only [env4, Env.ofMachine, List.length_cons, List.length_nil] at hq2 hq2'
    have hq0 : q = 0 := by simp only [env4, List.mem_cons, List.not_mem_nil, or_false] at hq; omega
    subst hq0
    obtain rfl : q' = 1 := by omega
    simp only [env4, Env.ofMachine, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.some.injEq, Prod.mk.injEq] at h1 h2
    obtain ⟨rfl, rfl⟩ := h1
    obtain ⟨rfl, rfl⟩ := h2
    exact hcF
  have hm4' : Match env4 c4S m4 := by
    have h0 := match_ofMachine_ro (m := m4) (regions := [(fb m0, 168), (addrOf reduceConst, 16)])
      (vars := fun _ ↦ 0) (ret := 0) (ro := [1]) (sregions := [168, 16]) (known := [(.rsp, .ptr 0 8)])
      (labels := [(reduceConst, 1)]) (bounds := [alignFactAt 0 56 16, alignFact 1 16]) (aliases := [])
      ⟨rfl, rfl, trivial⟩ ⟨?_, trivial⟩ ⟨rfl, trivial⟩ ⟨?_, ?_, trivial⟩ trivial
    · exact h0
    · show reg m4 .rsp = fb m0 + BitVec.ofInt 64 8
      exact (hm4.regs _ _ hspC3).trans rfl
    · simp only [alignFactAt, Sym.eval, BinOp.apply, low_W64, ext_W64]
      show ((fb m0 + BitVec.ofInt 64 56) &&& BitVec.ofNat 64 15).toNat < 1
      rw [show BitVec.ofInt 64 56 = BitVec.ofNat 64 56 from rfl, BitVec.toNat_and,
        show (BitVec.ofNat 64 15).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
        hfbo 56 (by omega)]
      omega
    · simp only [alignFact, Sym.eval, BinOp.apply, low_W64, ext_W64]
      show ((addrOf reduceConst + BitVec.ofInt 64 0) &&& BitVec.ofNat 64 15).toNat < 1
      rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, BitVec.toNat_and,
        show (BitVec.ofNat 64 15).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
      have := hcT.2.1
      simp only [show tableAlign ".LCPI751_0" = 16 by decide] at this
      exact Nat.lt_one_iff.mpr this
  -- `malloc`'s block.
  have hbuf0 : reg m3 .rax ≠ 0 := by
    simp only [CondsOk, AllOf, and_true] at hc4
    have hc : (SBool.cmp .eq .W64 (.bin .and .W64 (.reg .rax) (.reg .rax)) (.lit 0)).eval env3 = false :=
      hc4.2
    simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self,
      beq_eq_false_iff_ne] at hc
    exact hc
  set buf := reg m3 .rax with hbufdef
  obtain ⟨-, hh, -, hl3⟩ := hal3.2.1.resolve_left fun h ↦ hbuf0 h.1
  have hN : 0 < 24 * rOf n := by omega
  -- The frame's words, from the call of `malloc` on.
  have hstk : ∀ {q : BitVec 64}, Rs - 152 ≤ q.toNat → q.toNat < Rs + 8 → m4.dmem.get? q = mc.dmem.get? q :=
    fun {q} h1 h2 ↦ by
      have hq : scratchRet m0 S q := hsr.mpr ⟨by omega, h2⟩
      rw [hd34]
      refine KeccakGkr.Frame.get_eq Fm (C1.stack_own hrt hshS hq) (fun hs ↦ ?_) id
        (C1.frame.1 _ (stack_mapped hrt hq))
      rw [KeccakGkr.scratch_iff (by rw [hrspc, hfbN]; omega), hrspc, hfbN] at hs
      omega
  have fw : ∀ {o v : Nat}, 8 ≤ o → o + 8 ≤ 168 → WordAt mc.dmem (fb m0 + BitVec.ofNat 64 o) 8 v →
      WordAt m4.dmem (fb m0 + BitVec.ofNat 64 o) 8 v := fun {o v} h8 h168 hw ↦ hw.of_agree fun i hi ↦ by
    rw [FillDbl.addr_ofNat_add]
    have := hfbo (o + i) (by omega)
    exact hstk (by omega) (by omega)
  have dw : ∀ {o v : Nat}, 8 ≤ o → (o + 8 ≤ 56 ∨ 64 ≤ o) → o + 8 ≤ 168 → WordAt d.dmem (fb m0 + BitVec.ofNat 64 o) 8 v →
      WordAt m4.dmem (fb m0 + BitVec.ofNat 64 o) 8 v := fun {o v} h64 hno h168 hw ↦
    fw (by omega) h168 (hw.of_agree fun i hi ↦ by
      rw [FillDbl.addr_ofNat_add]
      refine hs2 _ fun hin ↦ ?_
      have := hfbo (o + i) (by omega)
      omega)
  have hload : ∀ {o v : Nat}, WordAt m4.dmem (fb m0 + BitVec.ofNat 64 o) 8 v →
      env4.load 0 o 8 = BitVec.ofNat 64 v := fun h ↦ EqEval.load_of_wordAt' h
  have w88 := dw (by omega) (by omega) (by omega) H.w88
  have w80 := dw (by omega) (by omega) (by omega) H.w80
  have w72 := dw (by omega) (by omega) (by omega) H.w72
  have w24 := dw (by omega) (by omega) (by omega) H.w24
  have w16 := dw (by omega) (by omega) (by omega) H.w16
  have wpush := fun j (hj : j < 6) ↦ dw (by omega) (by omega) (by omega) (H.push j hj)
  have hfind56 : ∀ t < 8, findWrite 0 (56 + t) wC2.S1.mem = some (rowsS, t) := by rw [hmC2]; decide
  have w56 : WordAt m4.dmem (fb m0 + BitVec.ofNat 64 56) 8 (rOf n) := by
    have := fw (by omega) (by omega)
      (FillDbl.wordAt_of_find (q := 0) (o := 56) hm2 rfl (by omega) hfind56)
    rwa [hrows, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
  have wret : ∀ j < 8, m4.dmem.get? (rspOf m0 + BitVec.ofNat 64 j) = m0.dmem.get? (rspOf m0 + BitVec.ofNat 64 j) :=
    fun j hj ↦ by
      have ht : (rspOf m0 + BitVec.ofNat 64 j).toNat = Rs + j := EqTabSer.toNat_add (by omega)
      rw [hstk (by omega) (by omega), ← H.ret j hj]
      exact hs2 _ fun h ↦ by omega
  have hW88 : env4.load 0 88 8 = BitVec.ofNat 64 (wOf n) := hload w88
  have hr14' : reg m4 .r14 = BitVec.ofNat 64 (2 ^ L) := (hk4 .r14 (by simp)).trans hr14
  have hWn : wOf n * 8 = 2 ^ L := by omega
  have hW64 : 64 * wOf n < 2 ^ 64 := by
    have : 2 ^ L ≤ 2 ^ 10 := Nat.pow_le_pow_right (by decide) hL10
    omega
  have hchunks : chunksS.eval env4 = BitVec.ofNat 64 (wOf n) := by
    show (if (!(CmpOp.apply .ult .W64 (BinOp.apply .shr .W64 (reg m4 .r14) (BitVec.ofNat 64 3))
      (env4.load 0 88 8))) = true then env4.load 0 88 8 else
      BinOp.apply .shr .W64 (reg m4 .r14) (BitVec.ofNat 64 3)) = _
    have hsh : BinOp.apply .shr .W64 (BitVec.ofNat 64 (2 ^ L)) (BitVec.ofNat 64 3) =
        BitVec.ofNat 64 (wOf n) := shr3_bits L (by omega)
    rw [hr14', hW88, hsh]
    split <;> rfl
  obtain ⟨hmC4, hcxC4, hdxC4, hsiC4, h8C4, hspC4, hkC4, hv0C4, hspC4'⟩ := c4_out
  refine walk_then hp wC4 hwf4 (by simp [AllOf, Stop.RetOk]) hpc4 hm4'
    ⟨fun st5 h ↦ ?_, fun st5 h ↦ ?_, fun st5 h ↦ ?_, trivial⟩
  · -- `8 |low| ≠ 2^L`: never.
    obtain ⟨-, hc5, -⟩ := h
    simp only [CondsOk, AllOf, and_true] at hc5
    change (!(CmpOp.apply .eq .W64 (reg m4 .r14) (BinOp.apply .mul .W64 (env4.load 0 88 8)
      (BitVec.ofNat 64 8)))) = true at hc5
    rw [hr14', hW88] at hc5
    simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, Bool.not_eq_true', beq_eq_false_iff_ne] at hc5
    exact (hc5 (by rw [← BitVec.ofNat_mul, hWn])).elim
  · -- No chunk: never.
    obtain ⟨-, hc5, -⟩ := h
    simp only [CondsOk, AllOf, and_true] at hc5
    have c1 : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (chunksS.eval env4) (chunksS.eval env4))
      (BitVec.ofNat 64 0) = true := hc5.1
    rw [hchunks] at c1
    simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self, beq_iff_eq] at c1
    have := congrArg BitVec.toNat c1
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
    omega
  obtain ⟨hm5, -, hpc5⟩ := h
  set m5 := st5.data with hm5def
  have hd45 : m5.dmem = m4.dmem := hm5.dmem_eq_ro hwf4 hmC4
  have hreg5 : ∀ r v, wC4.S2.reg r = some v → reg m5 r = v.eval env4 := fun r v hv ↦ hm5.regs r v hv
  have hk5 : ∀ q ∈ [Reg64.rax, .rbx, .rdi, .rbp, .r12, .r13, .r14, .r15], reg m5 q = reg m4 q :=
    fun q hq ↦ reg_of_keepsAll hreg5 hkC4 hq
  -- The regions of the entry the loop reads.
  have hrsP := List.pairwise_append.mp hP.regions.2
  have hrdi : (reg m0 .rdi, 24) ∈ rs := by simp [hrs, mleRegions]
  have htbR : (reg m0 .rsi, 8 * table.length) ∈ rs := by simp [hrs, mleRegions]
  have hTA : FillTab.Area S σ X sc.lines m0 (reg m0 .rsi) (8 * table.length) :=
    PackedEq.area_of_arg hP (by simp [tlsIndexRegions])
      (by simp only [List.mem_append]; exact .inr FillTab.vtMem_fillEq)
      (by simp only [List.mem_append]; exact .inl FillTab.constMem_tables)
      (r := (reg m0 .rsi, 8 * table.length)) (by simp [mleRegions]) (by show 0 < 8 * table.length; omega)
      le_rfl fun i hi ↦ by
        rw [htab.2 i (by rw [ProverAsm.Contract.Commit.MleEvalPar.length_flatMap_K]; exact hi)]; rfl
  have hcInA : (addrOf reduceConst, 16) ∈ tableRegions oodTables ++
      vtableRegions (dispatchVtables fillEqVtables) :=
    List.mem_append_left _ (List.mem_map.mpr ⟨(".LCPI751_0", reduceShuffleBytes), by simp [oodTables], rfl⟩)
  have hEA : FillTab.Area S σ X sc.lines m0 (addrOf reduceConst) 16 :=
    hP.area hcR (fun e ↦ by cases congrArg Prod.snd e)
      (PackedEq.ne_of_apart (FoldLadder.Apart.symm' (hrsP.2.2 _ (by simp [tlsIndexRegions]) _ hcInA))
        (by simp))
      (fun e ↦ by have := congrArg Prod.snd e; simp [vtableCall] at this)
      (fun e ↦ by cases congrArg Prod.snd e) le_rfl hcT.1.1
  have notRdi : ∀ {r : BitVec 64 × Nat}, r ∈ rs → r.2 ≠ 24 → ∀ {q : BitVec 64}, InRange r.1 r.2 q →
      ¬ InRange (reg m0 .rdi) 24 q := fun {_} hr h24 {_} hq hq' ↦
    hP.region_apart hr hrdi (fun e ↦ h24 (congrArg Prod.snd e)) hq hq'
  have agree4 : ∀ {r : BitVec 64 × Nat}, r ∈ rs → r.2 ≠ 24 → FillTab.Area S σ X sc.lines m0 r.1 r.2 →
      ∀ i < r.2, m4.dmem.get? (r.1 + BitVec.ofNat 64 i) = m0.dmem.get? (r.1 + BitVec.ofNat 64 i) :=
    fun hr h24 hA i hi ↦ C4.agree_area hA (fun j hj ↦ notRdi hr h24 (FillTab.inRange_add_of_lt hj)) hi
  have hcW4 : WordAt m4.dmem (addrOf reduceConst) 16 mleConstWord :=
    hcT.1.of_agree fun i hi ↦ agree4 hcR (by simp) hEA i hi
  have hxc := ProverX64V3Clmul.Pool.GPowers.wordAt16 hcW4
  -- A byte of an entry's area is none of the runtime's at `malloc`'s call.
  have ownA : ∀ {a : BitVec 64} {n' : Nat}, FillTab.Area S σ X sc.lines m0 a n' → ∀ i < n',
      ¬ σc.own (a + BitVec.ofNat 64 i) := fun hA i hi ↦
    FillTab.Frame.not_own C1.frame (hA.1 i hi) (hA.2.2.2.2 i hi).1 fun hg ↦ by
      rcases hg with hg | hg | hg
      · exact (hA.2.2.2.2 i hi).2 (.inl (.inr (.inr hg)))
      · exact (hA.2.2.2.2 i hi).1 hg
      · exact KeccakGkr.not_isNone_of_isSome (hA.1 i hi) hg
  have hlaC : LiveApart σc mc.dmem := C1.frame.2.2.1
  have hpM := (hlaC.2.2 _ H.pLive)
  have hlaM : LiveApart σm m3.dmem := C2.frame.2.2.1
  have hpLm : (p, 192 * wOf n) ∈ σm.live := by rw [hl3]; exact List.mem_cons_of_mem _ H.pLive
  have hpMm := hlaM.2.2 _ hpLm
  have hnT : table.length = rOf n * 2 ^ L := by rw [hlenT, hRP]
  set Xr : RowCtx := ⟨buf, reg m0 .rsi, p, rOf n, 2 ^ L, wOf n⟩ with hXr
  have hrpre : RowPre Xr m5 := {
    rax := by rw [hk5 .rax (by simp), hk4 .rax (by simp)]
    rdx := by
      rw [hreg5 _ _ hdxC4]
      show BinOp.apply .shl .W64 (chunksS.eval env4) (BitVec.ofNat 64 6) = _
      rw [hchunks]
      exact shl6_bits _ (by
        have : 2 ^ L ≤ 2 ^ 10 := Nat.pow_le_pow_right (by decide) hL10
        omega)
    rsi := by
      rw [hreg5 _ _ hsiC4]
      show BinOp.apply .add .W64 (BitVec.ofNat 64 160) (env4.load 0 80 8) = _
      rw [hload w80]
      simp only [BinOp.apply, low_W64, ext_W64, EqEval.ofNat_toNat_eq]
      exact BitVec.add_comm _ _
    r8 := by
      rw [hreg5 _ _ h8C4]
      show BinOp.apply .mul .W64 (reg m4 .r14) (BitVec.ofNat 64 8) = _
      rw [hr14']
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [← BitVec.ofNat_mul, Nat.mul_comm]
    r14 := (hk5 .r14 (by simp)).trans hr14'
    hP := hWn.symm.trans (Nat.mul_comm _ _)
    hW := hWpos
    bufM := fun i hi ↦ by rw [hd45, hd34]; exact hh.1 i hi
    bufNW := hh.2.1
    wpM := fun i hi ↦ by rw [hd45, hd34]; exact hpMm.1 i hi
    wpNW := hpMm.2.1
    tpM := fun i hi ↦ by
      rw [hd45, hd34]
      exact hk03 _ (hTA.1 i (by rw [hnT]; simp only [Xr] at hi; omega))
    tpNW := by have := hTA.2.1; unfold NoWrap at *; simp only [Xr]; rw [hnT] at this; omega
    bufWp := apart_handed (n := 192 * wOf n) hh hN (by omega) hpM.1 (hlaC.1 _ H.pLive)
    bufTp := by
      have := apart_handed hh hN (show 0 < 8 * table.length by omega)
        (fun j hj ↦ hkc _ (H.run.frame.1 _ (hTA.1 j hj)))
        (fun j hj ↦ ownA hTA j hj)
      simp only [Xr]
      rwa [hnT] at this }
  have hdf5 : m5.df = false := hm5.df.trans (hm4.df.trans hdf3)
  have hx0 : m5.zmms.get (AvxReg.xmm .mm0) = ProverAsm.FieldE.gSpill := by
    rw [FoldLadder.xmm_of_vreg hm5 hv0C4]
    show ProverAsm.FieldE.pair (env4.load 1 0 8) (env4.load 1 8 8) = _
    rw [EqEval.load_eq_wordOf', EqEval.load_eq_wordOf']
    show ProverAsm.FieldE.pair (BitVec.ofNat 64 (wordOf m4.dmem (addrOf reduceConst + BitVec.ofNat 64 0) 8))
      (BitVec.ofNat 64 (wordOf m4.dmem (addrOf reduceConst + BitVec.ofNat 64 8) 8)) = _
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, hxc.1,
      show BitVec.ofNat 64 8 = 8#64 from rfl, hxc.2, FoldLadder.pair_constWord]
  have hkd : ∀ q ∈ [Reg64.rbx, .r12, .r13], reg mc q = reg d q := fun q hq ↦ reg_of_keepsAll hreg2 hkC2 hq
  have hr12m : reg m5 .r12 = reg m0 .rsi := by
    rw [hk5 .r12 (by simp), hk4 .r12 (by simp), hreg3 .r12 (by simp), hkd .r12 (by simp), H.r12]
  refine Eventually.bind (rows_run hp hrpre (rOf n) 0 st5 (by simp [Xr])
    ⟨hpc5, ⟨fun _ _ ↦ rfl, hx0, hdf5, fun _ h ↦ h, fun _ _ ↦ rfl⟩, hreg5 _ _ hcxC4,
      by rw [hr12m]; simp [Xr], by rw [hk5 .r15 (by simp), hk4 .r15 (by simp), hr15']; simp [Xr, hRP],
      show 0 < rOf n by omega, fun x hx ↦ absurd hx (Nat.not_lt_zero _)⟩) fun st6 A ↦ ?_
  set m6 := st6.data with hm6def
  -- A byte the run gave the runtime or that was unmapped is off the entry's stack.
  have gfOff : ∀ {q : BitVec 64}, Gf σ X sc.lines m0 q → ¬ scratchRet m0 S q := fun {q} hg hs ↦ by
    rcases hg with hg | hg | hg
    · exact hshS q hs (.inl (.inr (.inr hg)))
    · exact hrt.2.2.2.1 q hs hg
    · exact KeccakGkr.not_isNone_of_isSome (stack_mapped hrt hs) hg
  have hbufGf : ∀ i < 24 * rOf n, Gf σ X sc.lines m0 (buf + BitVec.ofNat 64 i) := fun i hi ↦
    C1.gf (by
      rcases (hh.2.2 i hi).1 with h | h | h
      · exact .inl h
      · exact .inr h
      · exact h.elim)
  have hFbuf : Apart (fb m0) 168 buf (24 * rOf n) := FoldLadder.Apart.symm'
    (apart_handed hh hN (by omega) (fun j hj ↦ hkc _ (H.run.frame.1 _ (hst160.2.2 j (by omega))))
      fun j hj ↦ C1.stack_own hrt hshS (hFsr (FillTab.inRange_add_of_lt hj)))
  have f6 : ∀ {o v : Nat}, o + 8 ≤ 168 → WordAt m4.dmem (fb m0 + BitVec.ofNat 64 o) 8 v →
      WordAt m6.dmem (fb m0 + BitVec.ofNat 64 o) 8 v := fun {o v} ho hw ↦ hw.of_agree fun i hi ↦ by
    rw [A.base.same _ fun hin ↦ ?_, hd45]
    have hb := hh.2.1
    unfold Apart at hFbuf
    unfold NoWrap at hb
    rw [Runtime.inRange_iff hb, FillDbl.addr_ofNat_add, hfbo (o + i) (by omega)] at hin
    omega
  -- The run's state after the rows.
  have C5 : CRun rt S σ X sc.lines m0 σm Lc m5 := { C4 with
    frame := C4.frame.congr hd45
    disp := by rw [hd45]; exact C4.disp
    arr := by rw [hd45]; exact C4.arr }
  have hbLive : (buf, 24 * rOf n) ∈ σm.live := by rw [hl3]; exact List.mem_cons_self
  have hbufOwn : ∀ i < 24 * rOf n, ¬ σm.own (buf + BitVec.ofNat 64 i) := fun i hi ↦ (hh.2.2 i hi).2.1
  have hlineBuf : ∀ i < X.T, ∀ q, InRange (lineBlock (Lc i)).1 (lineBlock (Lc i)).2 q →
      ¬ InRange buf (24 * rOf n) q := fun i hi q hq hb ↦ by
    obtain ⟨j, hj, rfl⟩ := EqTabSer.eq_add_of_inRange hb
    have hsh : X.Shared Lc mc.dmem (buf + BitVec.ofNat 64 j) := .inl (.inr (.inr ⟨i, hi, hq⟩))
    rcases (hh.2.2 j hj).1 with h | h | h
    · exact (C1.disp.own _ hsh).1 h
    · exact KeccakGkr.not_isNone_of_isSome (C1.disp.mapped _ hsh) h
    · exact h
  have F6 : Frame rt σm σm (InRange buf (24 * rOf n)) (fun _ ↦ False) m5 m6 :=
    EqTab.frame_of_rtAt (EqTab.rtAt_of_frame C5.frame) A.base.kept A.base.same
      (fun q hq ↦ by obtain ⟨j, hj, rfl⟩ := EqTabSer.eq_add_of_inRange hq; exact hbufOwn j hj)
      fun l hl i hi hq ↦ (EqTab.rtAt_of_frame C5.frame).2.2.2.1 _ hbLive l hl i hi hq
  have C6 : CRun rt S σ X sc.lines m0 σm Lc m6 := C5.step F6
    (fun q hq ↦ by
      obtain ⟨j, hj, rfl⟩ := EqTabSer.eq_add_of_inRange hq
      exact .inl (wc_of_gf (hbufGf j hj)))
    (fun _ h ↦ h.elim)
    (fun q hq ↦ ⟨fun hb ↦ by
      obtain ⟨j, hj, rfl⟩ := EqTabSer.eq_add_of_inRange hb
      rcases Disp.shared_iff.mp hq with hf | ⟨i, hi, hl⟩
      · have hsh : X.Shared Lc mc.dmem (buf + BitVec.ofNat 64 j) := Disp.shared_iff.mpr (.inl
          ((Disp.fixed_congr (fun hT q hq ↦ (C5.arr hT q hq).trans (C1.arr hT q hq).symm) _).mp hf))
        rcases (hh.2.2 j hj).1 with h | h | h
        · exact (C1.disp.own _ hsh).1 h
        · exact KeccakGkr.not_isNone_of_isSome (C1.disp.mapped _ hsh) h
        · exact h
      · exact hlineBuf i hi _ hl (FillTab.inRange_add_of_lt hj), id⟩)
    C5.live fun i hi hpos ↦ (C5.disp.tls i hi).2.1 hpos
  -- The weights and the table at the loop's entry.
  have hpw : ∀ i < 192 * wOf n, m5.dmem.get? (p + BitVec.ofNat 64 i) = d.dmem.get? (p + BitVec.ofNat 64 i) :=
    fun i hi ↦ by
      have hoff := gfOff (H.pBorn i hi)
      rw [hd45, hd34, KeccakGkr.Frame.get_eq Fm (hlaC.1 _ H.pLive i hi)
        (fun hs ↦ hoff (FillTab.scratchRet_of_scratch (hscc hs))) id (hpM.1 i hi)]
      exact hs2 _ fun h ↦ by
        simp only at h
        rcases h with h | h <;> exact hoff (hsr.mpr ⟨by omega, by omega⟩)
  have hwts : weightsAt m5.dmem p (wOf n) = ProverAsm.Mle.packedEq 0 (point.take L) :=
    (weightsAt_congr hpw).trans H.wts
  have htw : ∀ i < 2 ^ n, word64 m5.dmem (reg m0 .rsi + BitVec.ofNat 64 (8 * i)) =
      ((padA table point.length).getD i 0).lane.toBitVec := fun i hi ↦ by
    rw [← hpl, padA_getD _ _ _ hi]
    have hw := (ksAt_word htab (i := i) (by omega)).of_agree (d' := m5.dmem) fun t ht ↦ by
      rw [hd45, FillDbl.addr_ofNat_add]
      exact agree4 htbR (by show 8 * table.length ≠ 24; omega) hTA _ (by omega)
    show BitVec.ofNat 64 (wordOf _ _ 8) = _
    rw [hw.2]
    exact EqEval.ofNat_toNat_eq _
  have hreg6 : ∀ r ∈ [Reg64.rax, .rbx, .rdx, .rsi, .rdi, .rsp, .rbp, .r8, .r13, .r14], reg m6 r = reg m5 r :=
    A.base.regs
  have hld24 : env3.load 0 24 8 = reg m0 .rdi := by
    rw [EqEval.load_of_wordAt' (env := env3) (r := 0) (show WordAt m3.dmem (fb m0 + BitVec.ofNat 64 24) 8 _
      from hd34 ▸ w24), EqEval.ofNat_toNat_eq]
  refine cont σm buf st6 {
    pc := A.pc
    rsp := by
      rw [hreg6 .rsp (by simp), hreg5 _ _ hspC4]
      show fb m0 + BitVec.ofInt 64 8 = _
      rfl
    rbx := by rw [hreg6 .rbx (by simp), hk5 .rbx (by simp), hk4 .rbx (by simp), hreg3 .rbx (by simp),
      hkd .rbx (by simp), H.rbx]
    r13 := by rw [hreg6 .r13 (by simp), hk5 .r13 (by simp), hk4 .r13 (by simp), hreg3 .r13 (by simp),
      hkd .r13 (by simp), H.r13]
    rcx := A.rcx
    rax := (hreg6 .rax (by simp)).trans hrpre.rax
    rdi := by rw [hreg6 .rdi (by simp), hk5 .rdi (by simp), hreg4 _ _ hdiC3]; exact hld24
    df := A.base.df
    push := fun j hj ↦ f6 (by omega) (wpush j hj)
    ret := fun j hj ↦ by
      rw [← ProverX64V3Clmul.Calib.frame_add 160 j, A.base.same _ fun hin ↦ ?_, hd45,
        ProverX64V3Clmul.Calib.frame_add 160 j]
      · exact wret j hj
      have hb := hh.2.1
      unfold Apart at hFbuf
      unfold NoWrap at hb
      rw [Runtime.inRange_iff hb, hfbo (160 + j) (by omega)] at hin
      omega
    w16 := f6 (by omega) w16
    w56 := f6 (by omega) w56
    w72 := f6 (by omega) w72
    w80 := f6 (by omega) w80
    run := C6
    nl := H.nl.trans (NewLiveIn.of_sub fun b hb ↦ by
      rw [hl3] at hb
      rcases List.mem_cons.mp hb with h | h
      · exact .inr (List.mem_singleton.mpr h)
      · exact .inl h)
    pLive := hpLm
    pBorn := H.pBorn
    pLines := H.pLines
    bufLive := hbLive
    pBuf := fun e ↦ by
      have hpw : (p, 192 * wOf n) ∈ σc.live := H.pLive
      have hdj : (σm.live).Pairwise fun b b' ↦ Apart b.1 b.2 b'.1 b'.2 := hlaM.2.1
      rw [hl3] at hdj
      have := (List.pairwise_cons.mp hdj).1 _ hpw
      rw [← e] at this
      unfold Apart at this
      simp only at this
      have : 0 < wOf (reg m0 .r8).toNat := hWpos
      omega
    bufBorn := hbufGf
    bufLines := hlineBuf
    rows := fun x hx ↦ by
      have hr := A.rows x hx
      rw [rowVal_eq (tab := fun i ↦ (padA table point.length).getD i 0) hwts fun c hc q hq ↦ ?_] at hr
      · have e : lowOf point.length = L := by rw [← hpl]
        unfold rowsFn
        rw [e]
        exact hr
      · simp only [Xr]
        apply htw
        have : x + 1 ≤ rOf n := hx
        have : (x + 1) * 2 ^ L ≤ rOf n * 2 ^ L := Nat.mul_le_mul_right _ this
        rw [Nat.succ_mul] at this
        omega }

end

end ProverX64V3Clmul.Mle.MleEval
