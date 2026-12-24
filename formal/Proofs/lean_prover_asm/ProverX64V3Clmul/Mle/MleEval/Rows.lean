module

import ProverAsm.Heavy
public import ProverX64V3Clmul.Mle.MleEval.Low
public import ProverX64V3Clmul.Pool.MleEvalPar.Eval

/-!
# `mle_eval`'s row loop (x86-64)

For three or more coordinates, `mle_eval` evaluates each of the `R` rows of `P = 2^L` words of the
table against the low `eq` table (`W8 = P / 8` blocks `Weights8` at `wp`, `packed_eq`'s): row `h`'s
value is `dot_base` of the weights and the row's chunks of eight words, reduced (`rowVal`), stored at
`buf + 24 h`.

- `AtL21 h`: at `L21` (85), `h < R` rows written; `wRow` zeroes the sums, to the chunk loop.
- `DotAt h c`: at `L22` (92) after `c < W8` chunks, the sums `accN … c` in XMM3, XMM2, XMM1 (the
  loop body of `mle_eval_par`'s row evaluation, `Eval.acc0L` …, so its `vecOk_bodyL` and
  `body_perm`); `dot_step` one chunk, `dot_run` the rest, to 129.
- From 129: `wFold` folds the sums' halves (to 139), `rowTail_spec` reduces them on Kraken's
  semantics (139 to 156), and `wRowEnd` stores the row and goes to the next row or to `L24` (247):
  `row_end`.
- `rows_run`: every row, to `L24`.

Every state keeps `RowBase`: the registers the loop does not write, `G_SPILL_256`'s lane in XMM0,
the direction flag, and memory: the loop's entry's (`m1`) but for the rows' `24 R` bytes.
-/

namespace ProverX64V3Clmul.Mle.MleEval

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Pool ProverX64V3Clmul.Field.MultilinearMleEval
open ProverAsm.Runtime ProverAsm.FieldE LeanVM.Parameters
open ProverX64V3Clmul.Mle.EqEval (EAt get_xmm regs_get_low lane_get_xmm load_of_wordAt' ofNat_toNat_eq)
open ProverX64V3Clmul.Mle.FillDbl (eAt_of_agree addr_ofNat_add wordAt_of_find)
open ProverX64V3Clmul.Pool.GPowers (reg_of_keepsAll)
open ProverX64V3Clmul.Mle.FoldLadder (match_withAtoms xmm_of_atoms toNat_add_of ofNat_inj)
open ProverX64V3Clmul.Pool.MleEvalPar.Eval (accN AccIn accN_succ body_perm vecOk_bodyL eval_eq_of_perm
  lane_fold get_xmm_of_vreg vlaneAt_zeroL lane64_zero256 xl_eval shr60_eval)

@[expose] public section

/-- Row `h`'s chunks of eight words, `P` words a row from `tp`. -/
def ksRow (d : DataMem) (tp : BitVec 64) (P h W8 : Nat) : List (Fin 8 → BitVec 64) :=
  (List.range W8).map fun c q ↦ word64 d (tp + BitVec.ofNat 64 (8 * (h * P + 8 * c + q.val)))

/-- Row `h`'s value: `dot_base` of the weights at `wp` and the row, reduced. -/
def rowVal (d : DataMem) (wp tp : BitVec 64) (P W8 h : Nat) : E :=
  (dotBaseYmm (weightsAt d wp W8) (ksRow d tp P h W8)).reduce.toE

/-- The row loop's fixed data: the rows' buffer `buf` (`R` rows), the table at `tp`, `P` words a
row, the weights at `wp`, `W8` blocks. -/
structure RowCtx where
  buf : BitVec 64
  tp : BitVec 64
  wp : BitVec 64
  R : Nat
  P : Nat
  W8 : Nat

/-- What the loop keeps from `m1`, its entry: the registers it does not write, `G_SPILL_256`'s
lane in XMM0, the direction flag; memory but the rows. -/
structure RowBase [Kraken.Labels] (X : RowCtx) (m1 d : MachineData) : Prop where
  regs : ∀ r ∈ [Reg64.rax, .rbx, .rdx, .rsi, .rdi, .rsp, .rbp, .r8, .r13, .r14], reg d r = reg m1 r
  x0 : d.zmms.get (AvxReg.xmm .mm0) = gSpill
  df : d.df = false
  kept : Kept m1.dmem d.dmem
  same : SameOutside m1.dmem d.dmem (InRange X.buf (24 * X.R))

/-- At `L21` (85), `h < R` rows written. -/
structure AtL21 [Host] (k : Nat) (X : RowCtx) (m1 : MachineData) (h : Nat) (st : MachineState) :
    Prop where
  pc : st.pc = Host.addrOf (k + 85)
  base : RowBase X m1 st.data
  rcx : reg st.data .rcx = BitVec.ofNat 64 h
  r12 : reg st.data .r12 = X.tp + BitVec.ofNat 64 (8 * (h * X.P))
  r15 : reg st.data .r15 = BitVec.ofNat 64 ((X.R - h) * X.P)
  lt : h < X.R
  rows : ∀ x < h, EAt st.data.dmem (X.buf + BitVec.ofNat 64 (24 * x))
    (rowVal m1.dmem X.wp X.tp X.P X.W8 x)

/-- At `L22` (92), row `h`, `c < W8` chunks summed. -/
structure DotAt [Host] (k : Nat) (X : RowCtx) (m1 : MachineData) (h c : Nat) (st : MachineState) :
    Prop where
  pc : st.pc = Host.addrOf (k + 92)
  base : RowBase X m1 st.data
  rcx : reg st.data .rcx = BitVec.ofNat 64 h
  r12 : reg st.data .r12 = X.tp + BitVec.ofNat 64 (8 * (h * X.P))
  r15 : reg st.data .r15 = BitVec.ofNat 64 ((X.R - h) * X.P)
  r9 : reg st.data .r9 = X.wp + BitVec.ofNat 64 (192 * c + 160)
  r10 : reg st.data .r10 = BitVec.ofNat 64 (64 * c)
  lt : h < X.R
  clt : c < X.W8
  acc : AccIn st.data.zmms (accN (weightsAt m1.dmem X.wp X.W8) (ksRow m1.dmem X.tp X.P h X.W8) c)
  rows : ∀ x < h, EAt st.data.dmem (X.buf + BitVec.ofNat 64 (24 * x))
    (rowVal m1.dmem X.wp X.tp X.P X.W8 x)

/-- At 129, row `h`'s chunks summed. -/
structure AtFold [Host] (k : Nat) (X : RowCtx) (m1 : MachineData) (h : Nat) (st : MachineState) :
    Prop where
  pc : st.pc = Host.addrOf (k + 129)
  base : RowBase X m1 st.data
  rcx : reg st.data .rcx = BitVec.ofNat 64 h
  r12 : reg st.data .r12 = X.tp + BitVec.ofNat 64 (8 * (h * X.P))
  r15 : reg st.data .r15 = BitVec.ofNat 64 ((X.R - h) * X.P)
  lt : h < X.R
  acc : AccIn st.data.zmms (accN (weightsAt m1.dmem X.wp X.W8) (ksRow m1.dmem X.tp X.P h X.W8) X.W8)
  rows : ∀ x < h, EAt st.data.dmem (X.buf + BitVec.ofNat 64 (24 * x))
    (rowVal m1.dmem X.wp X.tp X.P X.W8 x)

/-- What the loop's entry `m1` holds: the fixed registers, the regions apart and not wrapping,
the weights and the table data memory. -/
structure RowPre [Kraken.Labels] (X : RowCtx) (m1 : MachineData) : Prop where
  rax : reg m1 .rax = X.buf
  rdx : reg m1 .rdx = BitVec.ofNat 64 (64 * X.W8)
  rsi : reg m1 .rsi = X.wp + 160#64
  r8 : reg m1 .r8 = BitVec.ofNat 64 (8 * X.P)
  r14 : reg m1 .r14 = BitVec.ofNat 64 X.P
  hP : X.P = 8 * X.W8
  hW : 0 < X.W8
  bufM : Mapped m1.dmem X.buf (24 * X.R)
  bufNW : NoWrap X.buf (24 * X.R)
  wpM : Mapped m1.dmem X.wp (192 * X.W8)
  wpNW : NoWrap X.wp (192 * X.W8)
  tpM : Mapped m1.dmem X.tp (8 * (X.R * X.P))
  tpNW : NoWrap X.tp (8 * (X.R * X.P))
  bufWp : Apart X.buf (24 * X.R) X.wp (192 * X.W8)
  bufTp : Apart X.buf (24 * X.R) X.tp (8 * (X.R * X.P))

end

public section

theorem toNat_ofNat_lt {n : Nat} (h : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

variable [Kraken.Labels] {X : RowCtx} {m1 d : MachineData}

/-- A byte of a region apart from the rows is as at the entry. -/
theorem RowBase.agree (B : RowBase X m1 d) (hpre : RowPre X m1) {a : BitVec 64} {n i : Nat}
    (hap : Apart X.buf (24 * X.R) a n) (hnw : NoWrap a n) (hi : i < n) :
    d.dmem.get? (a + BitVec.ofNat 64 i) = m1.dmem.get? (a + BitVec.ofNat 64 i) :=
  B.same _ fun hin ↦ by
    have hb := hpre.bufNW
    unfold NoWrap at hb hnw
    unfold Apart at hap
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega), toNat_add_of (by omega)] at hin
    omega

/-- A walk that writes nothing and keeps the loop's registers and XMM0 keeps `RowBase`. -/
theorem RowBase.of_walk {env : Env} {S' : SState} {d' : MachineData} (B : RowBase X m1 d)
    (henv : ∀ r, env.zmms r = d.zmms.get512 r) (hwf : env.WFRo) (hm : Match env S' d')
    (hmem : S'.mem = []) (he : env.mem0 = d.dmem) (hdf : env.df = d.df)
    (hk : ProverX64V3Clmul.Pool.GPowers.keepsAll S' [.rax, .rbx, .rdx, .rsi, .rdi, .rsp, .rbp, .r8, .r13, .r14] = true)
    (hregs : ∀ r, env.regs r = reg d r)
    (hv0 : S'.vreg .mm0 = some (mkLanes 8 (.vreg .mm0))) : RowBase X m1 d' := by
  have hd : d'.dmem = d.dmem := (hm.dmem_eq_ro hwf hmem).trans he
  refine ⟨fun r hr ↦ ?_, ?_, ?_, ?_, ?_⟩
  · rw [reg_of_keepsAll (fun r v h ↦ hm.regs r v h) hk hr]
    exact (hregs r).trans (B.regs r hr)
  · rw [get_xmm, hm.vregs .mm0 _ hv0 0 (by decide), hm.vregs .mm0 _ hv0 1 (by decide)]
    simp only [vlaneAt, mkLanes, List.getD, List.map, List.range, List.range.loop,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Sym.eval, henv]
    rw [← get_xmm]
    exact B.x0
  · rw [hm.df, hdf]; exact B.df
  · rw [hd]; exact B.kept
  · rw [hd]; exact B.same

end

public section

variable [Host] {k : Nat} {X : RowCtx} {m1 : MachineData}

/-- **One chunk**: from `L22` after `c` chunks, `L22` after `c + 1`, or past the last 129. -/
theorem dot_step (hp : Placed code k) (hpre : RowPre X m1) {h c : Nat} {st : MachineState}
    (D : DotAt k X m1 h c st) :
    Eventually (step1 Host.exe) (fun st' ↦ DotAt k X m1 h (c + 1) st' ∨ AtFold k X m1 h st') st := by
  obtain ⟨hpc, B, hrcx, hr12, hr15, hr9, hr10, hlt, hc, hacc, hrows⟩ := D
  have hP := hpre.hP
  have hwnw : X.wp.toNat + 192 * X.W8 ≤ 2 ^ 64 := hpre.wpNW
  have htnw : X.tp.toNat + 8 * (X.R * X.P) ≤ 2 ^ 64 := hpre.tpNW
  have hhP : (h + 1) * X.P ≤ X.R * X.P := Nat.mul_le_mul_right _ hlt
  have hrow : 8 * (h * X.P) + 64 * c + 64 ≤ 8 * (X.R * X.P) := by
    rw [Nat.succ_mul] at hhP; omega
  set ws := weightsAt m1.dmem X.wp X.W8 with hwsdef
  set ks := ksRow m1.dmem X.tp X.P h X.W8 with hksdef
  let b0 := X.wp + BitVec.ofNat 64 (192 * c)
  let b1 := X.tp + BitVec.ofNat 64 (8 * (h * X.P) + 64 * c)
  set d := st.data with hd
  let env : Env := { Env.ofMachine d [(b0, 192), (b1, 64)] (fun _ ↦ 0) 0 with roRegions := [0, 1] }
  have hb0 : ∀ t < 192, d.dmem.get? (b0 + BitVec.ofNat 64 t) = m1.dmem.get? (b0 + BitVec.ofNat 64 t) :=
    fun t ht ↦ by
      show d.dmem.get? (X.wp + BitVec.ofNat 64 (192 * c) + BitVec.ofNat 64 t) = _
      rw [addr_ofNat_add]
      exact B.agree hpre hpre.bufWp hpre.wpNW (by omega)
  have hb1 : ∀ t < 64, d.dmem.get? (b1 + BitVec.ofNat 64 t) = m1.dmem.get? (b1 + BitVec.ofNat 64 t) :=
    fun t ht ↦ by
      show d.dmem.get? (X.tp + BitVec.ofNat 64 (8 * (h * X.P) + 64 * c) + BitVec.ofNat 64 t) = _
      rw [addr_ofNat_add]
      exact B.agree hpre hpre.bufTp hpre.tpNW (by omega)
  have hwf : env.WFRo := by
    refine Env.wf_of_ro ⟨⟨fun t ht ↦ ?_, ?_⟩, ⟨fun t ht ↦ ?_, ?_⟩, trivial⟩ ?_
    · show (d.dmem.get? (b0 + BitVec.ofNat 64 t)).isSome
      rw [hb0 t ht, show b0 = X.wp + BitVec.ofNat 64 (192 * c) from rfl, addr_ofNat_add]
      exact hpre.wpM _ (by omega)
    · show (X.wp + BitVec.ofNat 64 (192 * c)).toNat + 192 ≤ 2 ^ 64
      rw [toNat_add_of (by omega)]; omega
    · show (d.dmem.get? (b1 + BitVec.ofNat 64 t)).isSome
      rw [hb1 t ht, show b1 = X.tp + BitVec.ofNat 64 (8 * (h * X.P) + 64 * c) from rfl, addr_ofNat_add]
      exact hpre.tpM _ (by omega)
    · show (X.tp + BitVec.ofNat 64 (8 * (h * X.P) + 64 * c)).toNat + 64 ≤ 2 ^ 64
      rw [toNat_add_of (by omega)]; omega
    · intro r r' _ _ _ _ hro _ h1 _
      have : r < 2 := (List.getElem?_eq_some_iff.mp h1).1
      exact absurd (show r ∈ [0, 1] by simp; omega) hro
  have hm : Match env dotS d := by
    have h0 := match_ofMachine_ro (m := d) (regions := [(b0, 192), (b1, 64)])
      (vars := fun _ ↦ 0) (ret := 0) (ro := [0, 1]) (sregions := [192, 64])
      (known := []) (labels := []) (bounds := [])
      (aliases := [(.reg .r9, 0, 160), (.bin .add .W64 (.reg .r12) (.reg .r10), 1, 0)])
      ⟨rfl, rfl, trivial⟩ trivial trivial trivial ⟨?_, ?_, trivial⟩
    · exact match_withAtoms (fun _ ↦ rfl) _ h0
    · show reg d .r9 = b0 + BitVec.ofInt 64 160
      rw [hr9, show BitVec.ofInt 64 160 = BitVec.ofNat 64 160 from rfl, addr_ofNat_add]
    · simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
      show reg d .r12 + reg d .r10 = b1 + BitVec.ofInt 64 0
      rw [hr12, hr10, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, addr_ofNat_add]
  have hcw : c < ws.length := by simp [hwsdef, weightsAt]; omega
  have hck : c < ks.length := by simp [hksdef, ksRow]; omega
  -- The chunk's words, as the regions load them.
  have hld0 : ∀ o, o + 64 ≤ 192 → ∀ q : Fin 8,
      env.load 0 (o + 8 * q) 8 = word64 m1.dmem (X.wp + BitVec.ofNat 64 (192 * c + o + 8 * q)) := by
    intro o ho q
    rw [load_eq_wordOf, word64]
    congr 1
    rw [show env.base 0 + BitVec.ofNat 64 (o + 8 * q) = X.wp + BitVec.ofNat 64 (192 * c + o + 8 * q) by
      show X.wp + BitVec.ofNat 64 (192 * c) + _ = _
      rw [addr_ofNat_add]; congr 2; ring]
    refine wordOf_congr fun t ht ↦ ?_
    show d.dmem.get? _ = _
    rw [addr_ofNat_add]
    exact B.agree hpre hpre.bufWp hpre.wpNW (by have := q.isLt; omega)
  have hlo : ∀ q : Fin 8, env.load 0 (0 + 8 * q) 8 = (ws[c]'hcw).lo q := fun q ↦ by
    rw [hld0 0 (by norm_num) q]; simp [hwsdef, weightsAt]
  have hhi : ∀ q : Fin 8, env.load 0 (64 + 8 * q) 8 = (ws[c]'hcw).hi q := fun q ↦ by
    rw [hld0 64 (by norm_num) q]; simp [hwsdef, weightsAt]
  have hc2 : ∀ q : Fin 8, env.load 0 (128 + 8 * q) 8 = (ws[c]'hcw).c2 q := fun q ↦ by
    rw [hld0 128 (by norm_num) q]; simp [hwsdef, weightsAt]
  have hkq : ∀ q : Fin 8, env.load 1 (0 + 8 * q) 8 = (ks[c]'hck) q := fun q ↦ by
    have hkc : (ks[c]'hck) q = word64 m1.dmem (X.tp + BitVec.ofNat 64 (8 * (h * X.P + 8 * c + q.val))) := by
      show ((ksRow m1.dmem X.tp X.P h X.W8)[c]'(by simp [ksRow]; omega)) q = _
      unfold ksRow
      rw [List.getElem_map, List.getElem_range]
    rw [load_eq_wordOf, hkc, word64]
    congr 1
    rw [show X.tp + BitVec.ofNat 64 (8 * (h * X.P + 8 * c + q.val)) =
      b1 + BitVec.ofNat 64 (0 + 8 * q) by
        show _ = X.tp + BitVec.ofNat 64 (8 * (h * X.P) + 64 * c) + _
        rw [addr_ofNat_add]; congr 2; ring]
    refine wordOf_congr fun t ht ↦ ?_
    show d.dmem.get? (b1 + BitVec.ofNat 64 (0 + 8 * q) + BitVec.ofNat 64 t) =
      m1.dmem.get? (b1 + BitVec.ofNat 64 (0 + 8 * q) + BitVec.ofNat 64 t)
    rw [addr_ofNat_add]
    have hq8 : q.val < 8 := q.isLt
    exact hb1 (0 + 8 * q.val + t) (by omega)
  have hbody := vecOk_bodyL hlo hhi hc2 hkq (acc := accN ws ks c) fun j hj ↦ hacc j hj
  obtain ⟨hmem1, hr91, hr101, hkeep1, hv01, hv11, hv21, hv31⟩ := dot_out
  -- What the state after the body holds.
  have post : ∀ d' : MachineData, Match env wDot.S0 d' →
      RowBase X m1 d' ∧ reg d' .rcx = BitVec.ofNat 64 h ∧
      reg d' .r12 = X.tp + BitVec.ofNat 64 (8 * (h * X.P)) ∧
      reg d' .r15 = BitVec.ofNat 64 ((X.R - h) * X.P) ∧
      reg d' .r9 = X.wp + BitVec.ofNat 64 (192 * (c + 1) + 160) ∧
      reg d' .r10 = BitVec.ofNat 64 (64 * (c + 1)) ∧
      AccIn d'.zmms (accN ws ks (c + 1)) ∧
      ∀ x < h, EAt d'.dmem (X.buf + BitVec.ofNat 64 (24 * x)) (rowVal m1.dmem X.wp X.tp X.P X.W8 x) := by
    intro d' hmd
    have hreg : ∀ r v, wDot.S0.reg r = some v → reg d' r = v.eval env := fun r v hv ↦ hmd.regs r v hv
    have kreg : ∀ r ∈ [Reg64.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rsp, .rbp, .r8, .r12, .r13, .r14, .r15],
        reg d' r = reg d r := fun r hr ↦ reg_of_keepsAll hreg hkeep1 hr
    have hdd : d'.dmem = d.dmem := hmd.dmem_eq_ro hwf hmem1
    refine ⟨⟨fun r hr ↦ ?_, ?_, ?_, ?_, ?_⟩, (kreg .rcx (by simp)).trans hrcx,
      (kreg .r12 (by simp)).trans hr12, (kreg .r15 (by simp)).trans hr15, ?_, ?_, fun j hj ↦ ?_,
      fun x hx ↦ by rw [hdd]; exact hrows x hx⟩
    · refine (kreg r ?_).trans (B.regs r hr)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
      rcases hr with h' | h' | h' | h' | h' | h' | h' | h' | h' | h' <;> simp [h']
    · rw [xmm_of_atoms (fun _ ↦ rfl) hmd hv01]; exact B.x0
    · rw [hmd.df]; exact B.df
    · rw [hdd]; exact B.kept
    · rw [hdd]; exact B.same
    · rw [hreg _ _ hr91]
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
      show BitVec.ofNat 64 192 + reg d .r9 = _
      rw [hr9, BitVec.add_comm, BitVec.add_assoc, ← BitVec.ofNat_add,
        show 192 * c + 160 + 192 = 192 * (c + 1) + 160 by ring]
    · rw [hreg _ _ hr101]
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
      show BitVec.ofNat 64 64 + reg d .r10 = _
      rw [hr10, ← BitVec.ofNat_add, show 64 + 64 * c = 64 * (c + 1) by ring]
    · obtain ⟨p0, p1, p2⟩ := body_perm j hj
      rw [accN_succ _ _ hcw hck]
      refine ⟨?_, ?_, ?_⟩
      · rw [hmd.vregs .mm3 _ hv31 j (show 64 * j < 512 by omega), eval_eq_of_perm p0,
          ← hbody 0 j (show 64 * j < 256 by omega)]
      · rw [hmd.vregs .mm2 _ hv21 j (show 64 * j < 512 by omega), eval_eq_of_perm p1,
          ← hbody 1 j (show 64 * j < 256 by omega)]
      · rw [hmd.vregs .mm1 _ hv11 j (show 64 * j < 512 by omega), eval_eq_of_perm p2,
          ← hbody 2 j (show 64 * j < 256 by omega)]
  have hW64 : 64 * X.W8 < 2 ^ 64 := by omega
  have hcond : (SBool.not (.cmp .eq .W64 (.reg .rdx) (.bin .add .W64 (.lit 64) (.reg .r10)))).eval env =
      decide (c + 1 < X.W8) := by
    simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64]
    show (!(reg d .rdx == BitVec.ofNat 64 64 + reg d .r10)) = _
    rw [(B.regs .rdx (by simp)).trans hpre.rdx, hr10, ← BitVec.ofNat_add]
    by_cases hl : c + 1 < X.W8
    · rw [decide_eq_true hl]
      simp only [Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq]
      intro he
      have := ofNat_inj (by omega) (by omega) he
      omega
    · rw [decide_eq_false hl, show 64 + 64 * c = 64 * X.W8 by omega]
      simp
  refine walk_then hp wDot hwf ⟨trivial, trivial, trivial⟩ hpc hm
    ⟨fun st1 h1 ↦ ?_, fun st1 h1 ↦ ?_, trivial⟩
  · obtain ⟨hm1, hc1, hpc1⟩ := h1
    have hc' : (SBool.not (.cmp .eq .W64 (.reg .rdx) (.bin .add .W64 (.lit 64) (.reg .r10)))).eval env = true :=
      hc1.1
    rw [hcond] at hc'
    obtain ⟨B1, h1rcx, h1r12, h1r15, h1r9, h1r10, hacc1, hrows1⟩ := post st1.data hm1
    exact .done _ (.inl ⟨hpc1, B1, h1rcx, h1r12, h1r15, h1r9, h1r10, hlt, of_decide_eq_true hc', hacc1,
      hrows1⟩)
  · obtain ⟨hm1, hc1, hpc1⟩ := h1
    have hc' : (SBool.not (.cmp .eq .W64 (.reg .rdx) (.bin .add .W64 (.lit 64) (.reg .r10)))).eval env = false :=
      hc1.1
    rw [hcond] at hc'
    have he : c + 1 = X.W8 := by have := of_decide_eq_false hc'; omega
    obtain ⟨B1, h1rcx, h1r12, h1r15, -, -, hacc1, hrows1⟩ := post st1.data hm1
    rw [he] at hacc1
    exact .done _ (.inr ⟨hpc1, B1, h1rcx, h1r12, h1r15, hlt, hacc1, hrows1⟩)

/-- **The chunk loop**: from `L22` after `c` chunks, 129. -/
theorem dot_run (hp : Placed code k) (hpre : RowPre X m1) {h : Nat} :
    ∀ (e c : Nat) (st : MachineState), e = X.W8 - c → DotAt k X m1 h c st →
      Eventually (step1 Host.exe) (AtFold k X m1 h) st := by
  intro e
  induction e with
  | zero => intro c st he D; have := D.clt; omega
  | succ e ih =>
    intro c st he D
    refine Eventually.bind (dot_step hp hpre D) fun st' h' ↦ ?_
    rcases h' with D' | F
    · exact ih (c + 1) st' (by omega) D'
    · exact .done _ F

end

end ProverX64V3Clmul.Mle.MleEval
