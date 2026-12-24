module

import ProverAsm.Heavy
public import ProverX64V3Clmul.Mle.MleEval.Rows

/-!
# `mle_eval`'s row loop: a row's start and end, and every row (x86-64)

- `row_start`: from `L21` (`AtL21 h`), `wRow` zeroes the sums: `L22` after no chunk (`DotAt h 0`).
- `row_end`: from 129 (`AtFold h`), `wFold` folds the sums' halves, the reductions run on Kraken's
  semantics (`rowTail_spec`, directives 139 to 156), and `wRowEnd` stores row `h`'s value
  (`rowVal`) at `buf + 24 h`: `L21` for the next row, or `L24` (247) past the last (`AtL24`).
- `rows_run`: from `L21` with `h` rows written, `L24` with all `R`.
-/

namespace ProverX64V3Clmul.Mle.MleEval

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Pool ProverX64V3Clmul.Field.MultilinearMleEval
open ProverAsm.Runtime ProverAsm.FieldE LeanVM.Parameters
open ProverX64V3Clmul.Mle.EqEval (EAt get_xmm regs_get_low lane_get_xmm)
open ProverX64V3Clmul.Mle.FillDbl (addr_ofNat_add wordAt_of_find eAt_of_agree)
open ProverX64V3Clmul.Pool.GPowers (reg_of_keepsAll)
open ProverX64V3Clmul.Mle.FoldLadder (withAtoms match_withAtoms xmm_of_atoms toNat_add_of ofNat_inj)
open ProverX64V3Clmul.Pool.MleEvalPar.Eval (accN AccIn vlaneAt_zeroL lane64_zero256 xl_eval shr60_eval
  lane_fold get_xmm_of_vreg xl)

@[expose] public section

/-- At `L24` (247), every row written. -/
structure AtL24 [Host] (k : Nat) (X : RowCtx) (m1 : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 247)
  base : RowBase X m1 st.data
  rcx : reg st.data .rcx = BitVec.ofNat 64 X.R
  rows : ∀ x < X.R, EAt st.data.dmem (X.buf + BitVec.ofNat 64 (24 * x))
    (rowVal m1.dmem X.wp X.tp X.P X.W8 x)

end

public section

/-- `dot_base` is the sums after every chunk. -/
theorem dotBaseYmm_eq (ws : List Weights8) (ks : List (Fin 8 → BitVec 64)) {W : Nat}
    (hw : ws.length = W) : dotBaseYmm ws ks = accUnreduced (accN ws ks W) := by
  rw [accN, List.take_of_length_le (by simp; omega)]
  rfl

/-- A row's value, word by word: the reductions of the sums' coefficients. -/
theorem ofE_rowVal (d : DataMem) (wp tp : BitVec 64) (P W8 h : Nat) :
    ProverAsm.Mle.F192.ofE (rowVal d wp tp P W8 h) =
      let u := accUnreduced (accN (weightsAt d wp W8) (ksRow d tp P h W8) W8)
      ⟨ProverAsm.Field.reduceHalves (u.d0.lane 64 0) (u.d0.lane 64 1),
        ProverAsm.Field.reduceHalves (u.d1.lane 64 0) (u.d1.lane 64 1),
        ProverAsm.Field.reduceHalves (u.d2.lane 64 0) (u.d2.lane 64 1)⟩ := by
  rw [rowVal, EqEval.ofE_toE, dotBaseYmm_eq (W := W8) _ _ (by simp [weightsAt]),
    F192Unreduced.reduce_eq]
  simp only [reduce_eq_lanes]

end

public section

variable [Host] {k : Nat} {X : RowCtx} {m1 : MachineData}

/-- **A row's start**: the sums zero, `L22` after no chunk. -/
theorem row_start (hp : Placed code k) (hpre : RowPre X m1) {h : Nat} {st : MachineState}
    (A : AtL21 k X m1 h st) : Eventually (step1 Host.exe) (DotAt k X m1 h 0) st := by
  obtain ⟨hpc, B, hrcx, hr12, hr15, hlt, hrows⟩ := A
  set d := st.data
  let env : Env := Env.ofMachine d [] (fun _ ↦ 0) 0
  have hwf : env.WFRo := Env.wf_of_ro trivial fun _ _ _ _ _ _ _ _ h1 _ ↦ by
    simp [env, Env.ofMachine] at h1
  have hm : Match env (withAtoms (init [] []) [.mm0]) d := by
    have h0 := match_ofMachine (m := d) (regions := []) (vars := fun _ ↦ 0) (ret := 0)
      (sregions := []) (known := []) (labels := []) (bounds := []) (aliases := []) trivial trivial
      trivial trivial trivial
    exact match_withAtoms (fun _ ↦ rfl) _ h0
  obtain ⟨hmem, hr9, hr10, hkeep, hv0, hv1, hv2, hv3⟩ := row_out
  refine walk_then hp wRow hwf ⟨trivial, trivial⟩ hpc hm ⟨fun st1 h1 ↦ ?_, trivial⟩
  obtain ⟨hm1, -, hpc1⟩ := h1
  have hreg : ∀ r v, wRow.S0.reg r = some v → reg st1.data r = v.eval env := fun r v hv ↦ hm1.regs r v hv
  have kreg : ∀ r ∈ [Reg64.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rsp, .rbp, .r8, .r12, .r13, .r14, .r15],
      reg st1.data r = reg d r := fun r hr ↦ reg_of_keepsAll hreg hkeep hr
  have hdd : st1.data.dmem = d.dmem := hm1.dmem_eq_ro hwf hmem
  have hz : ∀ (Y : RegMm), wRow.S0.vreg Y = some [.lit 0, .lit 0] → ∀ j < 4,
      lane64 (st1.data.zmms.get512 Y) j = lane64 (0#256) j := fun Y hv j hj ↦ by
    rw [hm1.vregs Y _ hv j (show 64 * j < 512 by omega), lane64_zero256]
    rcases j with _ | _ | j <;> rfl
  refine .done _ ⟨hpc1, ⟨fun r hr ↦ ?_, ?_, ?_, ?_, ?_⟩, (kreg .rcx (by simp)).trans hrcx,
    (kreg .r12 (by simp)).trans hr12, (kreg .r15 (by simp)).trans hr15, ?_, ?_, hlt, hpre.hW,
    fun j hj ↦ ⟨hz _ hv3 j hj, hz _ hv2 j hj, hz _ hv1 j hj⟩, fun x hx ↦ by rw [hdd]; exact hrows x hx⟩
  · refine (kreg r ?_).trans (B.regs r hr)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
    rcases hr with h' | h' | h' | h' | h' | h' | h' | h' | h' | h' <;> simp [h']
  · rw [xmm_of_atoms (fun _ ↦ rfl) hm1 hv0]; exact B.x0
  · rw [hm1.df]; exact B.df
  · rw [hdd]; exact B.kept
  · rw [hdd]; exact B.same
  · rw [hreg _ _ hr9]
    show reg d .rsi = _
    rw [B.regs .rsi (by simp), hpre.rsi, Nat.mul_zero, Nat.zero_add]
  · rw [hreg _ _ hr10]; rfl

/-- **A row's end**: its value stored, `L21` for the next row or `L24` past the last. -/
theorem row_end (hp : Placed code k) (hpre : RowPre X m1) {h : Nat} {st : MachineState}
    (F : AtFold k X m1 h st) :
    Eventually (step1 Host.exe) (fun st' ↦ AtL21 k X m1 (h + 1) st' ∨ AtL24 k X m1 st') st := by
  obtain ⟨hpc, B, hrcx, hr12, hr15, hlt, hacc, hrows⟩ := F
  have hP := hpre.hP
  have hW := hpre.hW
  have hbnw : X.buf.toNat + 24 * X.R ≤ 2 ^ 64 := hpre.bufNW
  have htnw : X.tp.toNat + 8 * (X.R * X.P) ≤ 2 ^ 64 := hpre.tpNW
  have hRP : (h + 1) * X.P ≤ X.R * X.P := Nat.mul_le_mul_right _ hlt
  have hPR : X.P ≤ X.R * X.P := Nat.le_mul_of_pos_left _ (by omega)
  set acc := accN (weightsAt m1.dmem X.wp X.W8) (ksRow m1.dmem X.tp X.P h X.W8) X.W8
  set u := accUnreduced acc with hudef
  set d := st.data
  -- The fold of the sums' halves.
  let env : Env := Env.ofMachine d [] (fun _ ↦ 0) 0
  have hwf : env.WFRo := Env.wf_of_ro trivial fun _ _ _ _ _ _ _ _ h1 _ ↦ by
    simp [env, Env.ofMachine] at h1
  have hm : Match env foldS d := by
    have h0 := match_ofMachine (m := d) (regions := []) (vars := fun _ ↦ 0) (ret := 0)
      (sregions := []) (known := []) (labels := []) (bounds := []) (aliases := []) trivial trivial
      trivial trivial trivial
    exact match_withAtoms (fun _ ↦ rfl) _ h0
  obtain ⟨hmem1, hr151, hkeep1, hv01, hv11, hv21, hv31, hv41⟩ := fold_out
  refine walk_then hp wFold hwf ⟨trivial, trivial⟩ hpc hm ⟨fun st1 h1 ↦ ?_, trivial⟩
  obtain ⟨hm1, -, hpc1⟩ := h1
  have hreg1 : ∀ r v, wFold.S0.reg r = some v → reg st1.data r = v.eval env :=
    fun r v hv ↦ hm1.regs r v hv
  have kreg1 : ∀ r ∈ [Reg64.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rsp, .rbp, .r8, .r12, .r13, .r14],
      reg st1.data r = reg d r := fun r hr ↦ reg_of_keepsAll hreg1 hkeep1 hr
  have hdd1 : st1.data.dmem = d.dmem := hm1.dmem_eq_ro hwf hmem1
  have hA : ∀ j < 4, lane64 (env.zmms .mm3) j = lane64 (acc 0) j ∧
      lane64 (env.zmms .mm2) j = lane64 (acc 1) j ∧ lane64 (env.zmms .mm1) j = lane64 (acc 2) j :=
    hacc
  have hd0 : ∀ a < 2, u.d0.lane 64 a = lane64 (acc 0) a ^^^ lane64 (acc 0) (2 + a) :=
    fun a ha ↦ lane_fold _ ha
  have hd1 : ∀ a < 2, u.d1.lane 64 a = lane64 (acc 1) a ^^^ lane64 (acc 1) (2 + a) :=
    fun a ha ↦ lane_fold _ ha
  have hd2 : ∀ a < 2, u.d2.lane 64 a = lane64 (acc 2) a ^^^ lane64 (acc 2) (2 + a) :=
    fun a ha ↦ lane_fold _ ha
  have x3 : ∀ {a b : Nat}, a < 4 → b < 4 →
      (xl .mm3 a b).eval env = lane64 (acc 0) a ^^^ lane64 (acc 0) b :=
    fun ha hb ↦ xl_eval (fun j hj ↦ (hA j hj).1) ha hb
  have x2 : ∀ {a b : Nat}, a < 4 → b < 4 →
      (xl .mm2 a b).eval env = lane64 (acc 1) a ^^^ lane64 (acc 1) b :=
    fun ha hb ↦ xl_eval (fun j hj ↦ (hA j hj).2.1) ha hb
  have x1 : ∀ {a b : Nat}, a < 4 → b < 4 →
      (xl .mm1 a b).eval env = lane64 (acc 2) a ^^^ lane64 (acc 2) b :=
    fun ha hb ↦ xl_eval (fun j hj ↦ (hA j hj).2.2) ha hb
  -- The reductions, on Kraken's semantics.
  obtain ⟨d1, pc1⟩ := st1
  simp only at hpc1 hm1 hreg1 kreg1 hdd1
  have hpc1' : pc1 = Host.addrOf (k + 139) := hpc1
  subst hpc1'
  have hkT : rowTailProg.IsInfixAt Host.prog (k + 139) := by
    have := hp.1.slice' 139 18 (by have := code_len; omega)
    rwa [rowTail_eq] at this
  have hlT : rowTailProg.length = 18 := by decide
  refine eventually_trans _ _ _ _ (eventually_of_directives hkT
    (Q := Eventually (step1 Host.exe) _) ?_) fun _ h ↦ h
  rw [hlT, sizesFrom_eq_ofFn]
  refine rowTail_spec _ d1 _ _ _ (u.d0.lane 64 0) (u.d1.lane 64 0) (u.d0.lane 64 1) (u.d1.lane 64 1)
    (u.d2.lane 64 0) (u.d2.lane 64 1) ?_ ?_ ?_ ?_ ?_ fun regs z sf hregs2 hz2 hxx hr11 ↦ ?_
  · rw [xmm_of_atoms (fun _ ↦ rfl) hm1 hv01]; exact B.x0
  · rw [get_xmm_of_vreg hm1 hv21, x3 (a := 3) (b := 1) (by decide) (by decide),
      x2 (a := 3) (b := 1) (by decide) (by decide), hd0 1 (by decide), hd1 1 (by decide),
      BitVec.xor_comm (lane64 (acc 0) 3), BitVec.xor_comm (lane64 (acc 1) 3)]
  · rw [get_xmm_of_vreg hm1 hv31, shr60_eval, shr60_eval, x3 (a := 3) (b := 1) (by decide) (by decide),
      x2 (a := 3) (b := 1) (by decide) (by decide), hd0 1 (by decide), hd1 1 (by decide),
      BitVec.xor_comm (lane64 (acc 0) 3), BitVec.xor_comm (lane64 (acc 1) 3)]
  · rw [get_xmm_of_vreg hm1 hv11, x1 (a := 2) (b := 0) (by decide) (by decide),
      x1 (a := 3) (b := 1) (by decide) (by decide),
      hd2 0 (by decide), hd2 1 (by decide), BitVec.xor_comm (lane64 (acc 2) 2),
      BitVec.xor_comm (lane64 (acc 2) 3)]
  · rw [get_xmm_of_vreg hm1 hv41, x3 (a := 2) (b := 0) (by decide) (by decide),
      x2 (a := 2) (b := 0) (by decide) (by decide),
      hd0 0 (by decide), hd1 0 (by decide), BitVec.xor_comm (lane64 (acc 0) 2),
      BitVec.xor_comm (lane64 (acc 1) 2)]
  have hfold := foldl_sizesFrom hkT
  rw [hlT, sizesFrom_eq_ofFn] at hfold
  simp only [Kraken.Effects.All]
  rw [hfold]
  -- The store, from 157.
  set d2 : MachineData := { d1 with regs, zmms := z, status := sf } with hd2def
  have hk2 : ∀ r, r ≠ .r9 → r ≠ .r10 → r ≠ .r11 → reg d2 r = reg d1 r := fun r h1 h2 h3 ↦
    hregs2 r h1 h2 h3
  have hreg2 : ∀ r ∈ [Reg64.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rsp, .rbp, .r8, .r12, .r13, .r14],
      reg d2 r = reg d r := fun r hr ↦ by
    refine (hk2 r ?_ ?_ ?_).trans (kreg1 r hr) <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr <;>
      rcases hr with h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' <;> simp [h']
  have hdd2 : d2.dmem = d.dmem := hdd1
  have hx02 : d2.zmms.get (AvxReg.xmm .mm0) = gSpill := by
    show z.get (AvxReg.xmm .mm0) = _
    rw [get_xmm, hz2 .mm0 nofun nofun nofun nofun, ← get_xmm, xmm_of_atoms (fun _ ↦ rfl) hm1 hv01]
    exact B.x0
  have hr15' : reg d2 .r15 = BitVec.ofNat 64 ((X.R - (h + 1)) * X.P) := by
    rw [hk2 .r15 nofun nofun nofun, hreg1 _ _ hr151]
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
    show reg d .r15 - reg d .r14 = _
    rw [hr15, B.regs .r14 (by simp), hpre.r14]
    apply BitVec.eq_of_toNat_eq
    have e1 : (X.R - h) * X.P = (X.R - (h + 1)) * X.P + X.P := by
      rw [show X.R - h = X.R - (h + 1) + 1 by omega, Nat.succ_mul]
    have hle : (X.R - h) * X.P ≤ X.R * X.P := Nat.mul_le_mul_right _ (by omega)
    rw [BitVec.toNat_sub_of_le (by
      rw [BitVec.le_def, toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega)]; omega),
      toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega)]
    omega
  set Bp := X.buf + BitVec.ofNat 64 (24 * h) with hBp
  have hBt : Bp.toNat = X.buf.toNat + 24 * h := toNat_add_of (by omega)
  have hBm : Mapped d2.dmem Bp 24 := fun j hj ↦ by
    rw [hdd2, hBp, addr_ofNat_add]
    exact B.kept _ (hpre.bufM _ (by omega))
  let env' : Env := Env.ofMachine d2 [(Bp, 24)] (fun _ ↦ 0) 0
  have hwf' : env'.WF :=
    Env.wf_of ⟨⟨hBm, by show Bp.toNat + 24 ≤ 2 ^ 64; omega⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm' : Match env' rowEndS d2 := by
    have h0 := match_ofMachine (m := d2) (regions := [(Bp, 24)]) (vars := fun _ ↦ 0) (ret := 0)
      (sregions := [24]) (known := []) (labels := []) (bounds := [])
      (aliases := [(.bin .add .W64 (.reg .rax) (.bin .mul .W64 row3 (.lit 8)), 0, 0)])
      ⟨rfl, trivial⟩ trivial trivial trivial ⟨?_, trivial⟩
    · exact match_withAtoms (fun _ ↦ rfl) _ h0
    · simp only [row3, Sym.eval, BinOp.apply, low_W64, ext_W64]
      show reg d2 .rax + (reg d2 .rcx + reg d2 .rcx * BitVec.ofNat 64 2) * BitVec.ofNat 64 8 =
        Bp + BitVec.ofInt 64 0
      rw [hreg2 .rax (by simp), hreg2 .rcx (by simp), B.regs .rax (by simp), hpre.rax, hrcx,
        show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, hBp]
      congr 1
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
  obtain ⟨hmem3, hcx3, h123, hkeep3, hv03⟩ := rowEnd_out
  -- The row's value at `Bp`.
  have hval : ∀ st3 : MachineState, Match env' wRowEnd.S0 st3.data →
      EAt st3.data.dmem Bp (rowVal m1.dmem X.wp X.tp X.P X.W8 h) := by
    intro st3 hm3
    have hw : ∀ o (v : Sym), o + 8 ≤ 24 → (∀ t < 8, findWrite 0 (o + t) rowWrites = some (v, t)) →
        WordAt st3.data.dmem (Bp + BitVec.ofNat 64 o) 8 (v.eval env').toNat :=
      fun o v ho hf ↦ wordAt_of_find (q := 0) hm3 rfl ho fun t ht ↦ by rw [hmem3]; exact hf t ht
    have e0 := hw 0 _ (by omega) fun t ht ↦ (rowWrites_find t ht).1
    have e1 := hw 8 _ (by omega) fun t ht ↦ (rowWrites_find t ht).2.1
    have e2 := hw 16 _ (by omega) fun t ht ↦ (rowWrites_find t ht).2.2
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at e0
    have hl : ∀ j < 2, (Sym.vreg .mm2 j).eval env' = (z.get (AvxReg.xmm .mm2)).lane 64 j :=
      fun j hj ↦ by rw [lane_get_xmm _ _ j hj]; rfl
    rw [hl 0 (by decide), hxx, ProverAsm.FieldE.lane_pair_zero] at e0
    rw [hl 1 (by decide), hxx, ProverAsm.FieldE.lane_pair_one] at e1
    have e2' : (Sym.reg .r11).eval env' = regs.get (Reg.low .r11 .W64) := by
      rw [regs_get_low]; rfl
    rw [e2', hr11] at e2
    unfold EAt
    rw [ofE_rowVal]
    exact ⟨e0, by rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl]; exact e1,
      by rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl]; exact e2⟩
  have step : ∀ st3 : MachineState, Match env' wRowEnd.S0 st3.data →
      RowBase X m1 st3.data ∧ reg st3.data .rcx = BitVec.ofNat 64 (h + 1) ∧
      reg st3.data .r12 = X.tp + BitVec.ofNat 64 (8 * ((h + 1) * X.P)) ∧
      reg st3.data .r15 = BitVec.ofNat 64 ((X.R - (h + 1)) * X.P) ∧
      ∀ x < h + 1, EAt st3.data.dmem (X.buf + BitVec.ofNat 64 (24 * x))
        (rowVal m1.dmem X.wp X.tp X.P X.W8 x) := by
    intro st3 hm3
    have hreg3 : ∀ r v, wRowEnd.S0.reg r = some v → reg st3.data r = v.eval env' :=
      fun r v hv ↦ hm3.regs r v hv
    have kreg3 : ∀ r ∈ [Reg64.rax, .rbx, .rdx, .rsi, .rdi, .rsp, .rbp, .r8, .r13, .r14, .r15],
        reg st3.data r = reg d2 r := fun r hr ↦ reg_of_keepsAll hreg3 hkeep3 hr
    have hs3 : SameOutside d2.dmem st3.data.dmem (InRange Bp 24) := fun q hq ↦
      hm3.get?_mem0 hwf' fun ⟨w, hw, b, sz, hb, h1, h2⟩ ↦ hq (by
        rw [hmem3] at hw
        obtain ⟨hr, hwn⟩ := rowWrites_in w hw
        rw [hr] at hb
        simp only [env', Env.ofMachine, List.getElem?_cons_zero, Option.some.injEq,
          Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega)]
        omega)
    refine ⟨⟨fun r hr ↦ ?_, ?_, ?_, ?_, fun q hq ↦ ?_⟩, ?_, ?_, ?_, fun x hx ↦ ?_⟩
    · refine (kreg3 r ?_).trans ((hreg2 r ?_).trans (B.regs r hr)) <;>
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢ <;>
        rcases hr with h' | h' | h' | h' | h' | h' | h' | h' | h' | h' <;> simp [h']
    · rw [xmm_of_atoms (fun _ ↦ rfl) hm3 hv03]; exact hx02
    · exact hm3.df.trans (hm1.df.trans B.df)
    · exact fun q hq ↦ hm3.kept hwf' q (by show (d2.dmem.get? q).isSome; rw [hdd2]; exact B.kept q hq)
    · rw [hs3 q fun h' ↦ hq (by
        rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega)] at h' ⊢
        rw [hBt] at h'
        omega), hdd2]
      exact B.same q hq
    · rw [hreg3 _ _ hcx3]
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
      show reg d2 .rcx + BitVec.ofNat 64 1 = _
      rw [hreg2 .rcx (by simp), hrcx, ← BitVec.ofNat_add]
    · rw [hreg3 _ _ h123]
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
      show reg d2 .r8 + reg d2 .r12 = _
      rw [hreg2 .r8 (by simp), hreg2 .r12 (by simp), B.regs .r8 (by simp), hpre.r8, hr12,
        BitVec.add_comm, BitVec.add_assoc, ← BitVec.ofNat_add]
      congr 2
      ring
    · rw [kreg3 .r15 (by simp)]; exact hr15'
    · by_cases hxi : x = h
      · subst hxi; exact hval st3 hm3
      · have hagree : ∀ t < 24, st3.data.dmem.get? (X.buf + BitVec.ofNat 64 (24 * x) + BitVec.ofNat 64 t) =
            d.dmem.get? (X.buf + BitVec.ofNat 64 (24 * x) + BitVec.ofNat 64 t) := fun t ht ↦ by
          rw [hs3 _ fun h' ↦ ?_, hdd2]
          have ht' := toNat_add_of (a := X.buf) (i := 24 * x + t) (by omega)
          rw [addr_ofNat_add, ProverX64V3Clmul.Runtime.inRange_iff (by omega), hBt, ht'] at h'
          rcases Nat.lt_or_gt_of_ne hxi with h'' | h'' <;> omega
        exact eAt_of_agree (hrows x (by omega)) hagree
  -- The loop's test: `P ≤ (R - h - 1) P`, another row.
  have hcond : ((SBool.cmp .ult .W64 (.reg .r14) (.reg .r15)).or
      (SBool.cmp .eq .W64 (.reg .r14) (.reg .r15))).eval env' = decide (h + 1 < X.R) := by
    simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64]
    show (decide (reg d2 .r14 < reg d2 .r15) || (reg d2 .r14 == reg d2 .r15)) = _
    rw [hreg2 .r14 (by simp), B.regs .r14 (by simp), hpre.r14, hr15']
    have hle : (X.R - (h + 1)) * X.P ≤ X.R * X.P := Nat.mul_le_mul_right _ (by omega)
    have hPpos : 0 < X.P := by omega
    by_cases hl : h + 1 < X.R
    · have : X.P ≤ (X.R - (h + 1)) * X.P := Nat.le_mul_of_pos_left _ (by omega)
      rw [decide_eq_true hl]
      rcases Nat.lt_or_eq_of_le this with h' | h'
      · simp [BitVec.lt_def, toNat_ofNat_lt (show X.P < 2 ^ 64 by omega),
          toNat_ofNat_lt (show (X.R - (h + 1)) * X.P < 2 ^ 64 by omega), h']
      · rw [← h']; simp
    · rw [decide_eq_false hl, show X.R - (h + 1) = 0 by omega, Nat.zero_mul]
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne]
      refine ⟨fun h' ↦ ?_, fun h' ↦ ?_⟩
      · rw [BitVec.lt_def] at h'; simp at h'
      · have := congrArg BitVec.toNat h'
        rw [toNat_ofNat_lt (show X.P < 2 ^ 64 by omega)] at this
        simp at this
        omega
  refine walk_then hp wRowEnd hwf'.toWFRo ⟨trivial, trivial, trivial⟩
    (by show _ = Host.addrOf (k + 157); rw [show k + 139 + 18 = k + 157 by omega]) hm'
    ⟨fun st3 h3 ↦ ?_, fun st3 h3 ↦ ?_, trivial⟩
  · obtain ⟨hm3, hc3, hpc3⟩ := h3
    have hc : ((SBool.cmp .ult .W64 (.reg .r14) (.reg .r15)).or
        (SBool.cmp .eq .W64 (.reg .r14) (.reg .r15))).eval env' = true := hc3.1
    rw [hcond] at hc
    obtain ⟨B3, h3rcx, h3r12, h3r15, hrows3⟩ := step st3 hm3
    exact .done _ (.inl ⟨hpc3, B3, h3rcx, h3r12, h3r15, of_decide_eq_true hc, hrows3⟩)
  · obtain ⟨hm3, hc3, hpc3⟩ := h3
    have hc : ((SBool.cmp .ult .W64 (.reg .r14) (.reg .r15)).or
        (SBool.cmp .eq .W64 (.reg .r14) (.reg .r15))).eval env' = false := hc3.1
    rw [hcond] at hc
    have he : h + 1 = X.R := by have := of_decide_eq_false hc; omega
    obtain ⟨B3, h3rcx, -, -, hrows3⟩ := step st3 hm3
    exact .done _ (.inr ⟨hpc3, B3, he ▸ h3rcx, he ▸ hrows3⟩)

/-- **Every row**: from `L21` after `h` rows, `L24` with all `R`. -/
theorem rows_run (hp : Placed code k) (hpre : RowPre X m1) :
    ∀ (e h : Nat) (st : MachineState), e = X.R - h → AtL21 k X m1 h st →
      Eventually (step1 Host.exe) (AtL24 k X m1) st := by
  intro e
  induction e with
  | zero => intro h st he A; have := A.lt; omega
  | succ e ih =>
    intro h st he A
    refine Eventually.bind (row_start hp hpre A) fun st1 D ↦ ?_
    refine Eventually.bind (dot_run hp hpre X.W8 0 st1 (by omega) D) fun st2 F ↦ ?_
    refine Eventually.bind (row_end hp hpre F) fun st3 h3 ↦ ?_
    rcases h3 with A' | L
    · exact ih (h + 1) st3 (by omega) A'
    · exact .done _ L

end

end ProverX64V3Clmul.Mle.MleEval
