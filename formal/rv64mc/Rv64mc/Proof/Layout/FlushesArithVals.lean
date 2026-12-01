/-
  Rv64mc.Proof.Layout.FlushesArithVals

  What `flushes_arith`'s (188) functional proof carries over its 384-byte frame (`FlushesArithBaseT`: `self` at
  `top - 376`, the callees' stack pointer `top - 384`), beside `FlushesArithT`'s `Base`. The `Flushes`' value is kept
  as `FlushesInBuild.FlIn` by every call whose writes lie at or above `self`'s end or in the heap at or above the bound
  (`fl_out`); a `Form`'s value by a call that writes neither its header nor its region (`fv_keep`, `fv_call`). The five
  operands are copied into the block as `bytecode`'s slice (`cpB_vals`); the values move through the template's
  stores (`shf_mv`, `sha_mv`, `cpv_mv`); `add`'s values come from the two `col`s before it (`exA`); a sum's slice is a
  static table of triples (`lane_sv`); `memory`'s functional precondition (`mem_preF`); the result is moved to `sret`
  (`fin_flushes`).

  ## Main definitions

  * `z`, `ops`, `fl0`, `fl1`, `fl2`, `fl3`, `lane0`, `lane1`, `resS`, `resA`

  ## Main results

  * `fl_eqS`, `fl_eqA`, `fl_out`, `fv_keep`, `fv_call`, `cpB_keep`, `cpB_get`, `cpB_vals`, `shf_mv`, `sha_mv`,
    `cpv_mv`, `exA`, `lane_sv`, `mem_preF`, `fin_flushes`
-/

import Rv64mc.Proof.Layout.FlushesArithT
import Rv64mc.Proof.Layout.FlushesDerefVals
import Rv64mc.Proof.Layout.SumMapF
import Rv64mc.Proof.Layout.MemoryIfF

namespace Rv64mc.Proof.Layout.FlushesArithVals

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Runtime Rv64mc.Spec.Layout
open Rv64mc.Proof.Runtime.SavedT (MemOk)
open Rv64mc.Proof.Layout.FormReprT (FormT)
open Rv64mc.Proof.Layout.PairFormT (FlushesFormT)
open Rv64mc.Proof.Layout.FormInKeep (KeepsIn formIn_move)
open Rv64mc.Proof.Layout.AddScaledVals (SelfV formIn_mono)
open Rv64mc.Proof.Layout.LayoutLimbF (formIn_lo)
open Rv64mc.Proof.Layout.PairW (FlushesIn)
open Rv64mc.Proof.Layout.StateDerivedT (get_ne top_sub)
open Rv64mc.Proof.Layout.FlushesInBuild (FlIn keep_call formIn_call formIn_keep' flushesIn_move)
open Rv64mc.Proof.Layout.FlushesBuildF (BCPreF hw3)
open Rv64mc.Proof.Layout.FlushesDerefVals (MPreF)
open Rv64mc.Proof.Layout.FlushesArithBaseT (Base self cs)
open Rv64mc.Proof.Layout.FlushesArithT (cpB)
open Rv64mc.Proof.Layout.FlushesArithPartsT (PreT cpv cpS shf sha)
open Rv64mc.Proof.Layout.MemoryIfT (Fresh40)
open Rv64mc.Proof.Layout.FormAddG (Extra)
open Rv64mc.Gen.Verifier.Layout.FlushesArith (Link d_c16_493630ab_words d_c16_1f281a4e_words)
open LeanVM.Protocol.Verifier (Form Flushes)

variable {env : Env}

/-! ## The values, as the binary builds them -/

/-- `constant(ZERO)`'s value, as the binary builds it. -/
abbrev z : E := Model.ofLimbsW (0#64, 0#64)

/-- The five operands. -/
def ops : List Form :=
  [Model.colRust 2 0, Model.colRust 3 0, Model.colRust 4 0, Model.constantRust z, Model.constantRust z]

/-- The `Flushes` after `state_step`. -/
abbrev fl0 : Flushes := Model.FlushesRust.stateStep {} 0 1

/-- The `Flushes` after `bytecode`. -/
abbrev fl1 (opc : Nat) : Flushes := Model.FlushesRust.bytecode fl0 0 12 opc ops

/-- The `Flushes` after the first `memory_cols`. -/
abbrev fl2 (opc : Nat) : Flushes :=
  Model.FlushesRust.memoryCols (fl1 opc) (Model.prodRust 1 2 0) 9 (d_c16_493630ab_words.map BitVec.toNat)

/-- The `Flushes` after the second `memory_cols`. -/
abbrev fl3 (opc : Nat) : Flushes :=
  Model.FlushesRust.memoryCols (fl2 opc) (Model.prodRust 1 3 0) 10 (d_c16_1f281a4e_words.map BitVec.toNat)

/-- `TOWER_LANES[0]`, the first sum's triples. -/
abbrev lane0 : List (Nat × Nat × Nat) := [(0, 0, 0), (1, 1, 0)]

/-- `TOWER_LANES[1]`, the second sum's triples. -/
abbrev lane1 : List (Nat × Nat × Nat) := [(0, 1, 0), (1, 0, 0), (1, 1, 1)]

/-- The multiplying branch's values. -/
abbrev resS : List Form := [Model.formSumRust (SumMapF.mapF lane0), Model.formSumRust (SumMapF.mapF lane1)]

/-- The adding branch's values. -/
abbrev resA : List Form :=
  [Model.addRust (Model.colRust 5 0) (Model.colRust 7 0), Model.addRust (Model.colRust 6 0) (Model.colRust 8 0)]

/-- **The multiplying branch's value is the Model's.** -/
theorem fl_eqS (opc : Nat) :
    Model.FlushesRust.memory (fl3 opc) (Model.prodRust 1 4 0) 11 resS = Model.flushesArithRust opc true := by
  unfold Model.flushesArithRust fl3 fl2 fl1 ops
  rw [show z = 0 from MemoryColsF.ofLimbsW_zero]
  rfl

/-- **The adding branch's value is the Model's.** -/
theorem fl_eqA (opc : Nat) :
    Model.FlushesRust.memory (fl3 opc) (Model.prodRust 1 4 0) 11 resA = Model.flushesArithRust opc false := by
  unfold Model.flushesArithRust fl3 fl2 fl1 ops
  rw [show z = 0 from MemoryColsF.ofLimbsW_zero]
  rfl

/-! ## Values across a call -/

/-- **`FlIn` kept by a call from `top - 384`** whose writes lie at or above `self`'s end, or in the heap at or above
    `N`. -/
theorem fl_out {M M2 : MachineState} {top : Word} {out : Word → Prop} {fl : Flushes} {N : Nat}
    (hlim : env.stackLimit.toNat + 384 ≤ top.toNat)
    (hf : env.Frame (top + 18446744073709551232#64) out M M2) (hN : N ≤ (env.next M).toNat)
    (ho : ∀ x, out x → top.toNat - 328 ≤ x.toNat ∨ (N ≤ x.toNat ∧ x.toNat < top.toNat - 384))
    (hv : FlIn env N M (self top) fl) : FlIn env N M2 (self top) fl := by
  have hlay := env.layout
  have t384 := top_sub (top := top) (c := 18446744073709551232#64) (k := 384) rfl (by omega)
  have e := FlushesArithBaseT.self_toNat (top := top) (by omega)
  have x2 := hf.2.1
  have n2 := hf.1
  refine hv.keep (fun x hx => keep_call hf (by omega) (.inr (by omega)) fun h => ?_)
    fun b l1 l2 => keep_call hf (by omega) (.inl (by omega)) fun h => ?_
  · have := ho x h; omega
  · have := ho b h; omega

/-- **A `Form`'s value kept by a call** from `t` that writes neither its header nor its region. -/
theorem fv_keep {M M2 : MachineState} {t b lo hi : Word} {out : Word → Prop} {f : Form}
    (hf : env.Frame t out M M2) (hlim : env.stackLimit.toNat ≤ t.toNat) (hb24 : b.toNat + 24 < 2 ^ 64)
    (hbt : t.toNat ≤ b.toNat ∨ b.toNat + 24 ≤ (env.next M).toNat) (hhi : hi.toNat ≤ (env.next M).toNat)
    (hbo : ∀ x : Word, b.toNat ≤ x.toNat → x.toNat < b.toNat + 24 → ¬ out x)
    (hro : ∀ x : Word, lo.toNat ≤ x.toNat → x.toNat < hi.toNat → ¬ out x)
    (h : FormIn lo hi M b f) : FormIn lo hi M2 b f :=
  formIn_keep' h hb24 (fun x l1 l2 => keep_call hf hlim (by omega) (hbo x l1 l2))
    fun x l1 l2 => keep_call hf hlim (.inr (by omega)) (hro x l1 l2)

/-- **A `Form`'s value kept by a call from `top - 384` into the slot `d`**: its header apart from `d`'s, in the frame
    or below `NEXT`. -/
theorem fv_call {M M2 : MachineState} {top d b lo : Word} {out : Word → Prop} {f : Form}
    (hlim : env.stackLimit.toNat + 384 ≤ top.toNat) (htl : top.toNat ≤ 0xc0000000)
    (hf : env.Frame (top + 18446744073709551232#64) out M M2)
    (ho : ∀ x, out x → d.toNat ≤ x.toNat ∧ x.toNat < d.toNat + 24) (hd : top.toNat - 384 ≤ d.toNat)
    (hb : (top.toNat - 384 ≤ b.toNat ∧ b.toNat + 24 ≤ top.toNat ∧ (b.toNat + 24 ≤ d.toNat ∨ d.toNat + 24 ≤ b.toNat)) ∨
      b.toNat + 24 ≤ (env.next M).toNat)
    (h : FormIn lo (env.next M) M b f) : FormIn lo (env.next M2) M2 b f := by
  have hlay := env.layout
  have t384 := top_sub (top := top) (c := 18446744073709551232#64) (k := 384) rfl (by omega)
  have x2 := hf.2.1
  have n2 := hf.1
  refine formIn_call h hf (by omega) (by rcases hb with hb | hb <;> omega) (by rcases hb with hb | hb <;> omega)
    (fun x l1 l2 h => ?_) fun x l1 l2 h => by have := ho x h; omega
  have := ho x h
  rcases hb with hb | hb <;> omega

/-! ## The block and `bytecode` -/

/-- The operands' stores keep every word outside `[B + 24, B + 120)` and `[top - 328, top - 304)`. -/
theorem cpB_keep {M : MachineState} {top B x v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 : Word}
    (hB : B.toNat + 120 < 2 ^ 64) (ht : 384 ≤ top.toNat)
    (hx : ¬ ((B.toNat + 24 ≤ x.toNat ∧ x.toNat < B.toNat + 120) ∨
      (top.toNat - 328 ≤ x.toNat ∧ x.toNat < top.toNat - 304))) :
    (cpB M top B v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11).getMem x = M.getMem x := by
  have t328 := top_sub (top := top) (c := 18446744073709551288#64) (k := 328) rfl (by omega)
  have t320 := top_sub (top := top) (c := 18446744073709551296#64) (k := 320) rfl (by omega)
  have t312 := top_sub (top := top) (c := 18446744073709551304#64) (k := 312) rfl (by omega)
  have nB : ∀ k : Nat, 24 ≤ k → k + 8 ≤ 120 → x.toNat ≠ (B + BitVec.ofNat 64 k).toNat := fun k h1 h2 => by
    rw [toNat_add_ofNat (by omega)]; omega
  unfold cpB
  rw [get_ne (by omega), get_ne (by omega), get_ne (by omega), get_ne (nB 112 (by omega) (by omega)),
    get_ne (nB 104 (by omega) (by omega)), get_ne (nB 96 (by omega) (by omega)), get_ne (nB 88 (by omega) (by omega)),
    get_ne (nB 80 (by omega) (by omega)), get_ne (nB 72 (by omega) (by omega)), get_ne (nB 64 (by omega) (by omega)),
    get_ne (nB 56 (by omega) (by omega)), get_ne (nB 48 (by omega) (by omega)), get_ne (nB 40 (by omega) (by omega)),
    get_ne (nB 32 (by omega) (by omega)), get_ne (nB 24 (by omega) (by omega))]

set_option hygiene false in
/-- Reads a word of `cpB` through the stores after it. -/
local macro "cpB_rd" : tactic => `(tactic| (
  unfold cpB
  repeat (first
    | rewrite [get_ne (FlushesSetT.bst hBE (by omega) (by omega))]
    | rewrite [get_ne (Ne.symm (FlushesSetT.bst hBE (by omega) (by omega)))]
    | rewrite [get_ne (FlushesSetT.bne hB120 (by omega) (by omega) (by omega))]
    | rewrite [MachineState.getMem_setMem_eq]
    | rewrite [get_ne (by omega)])
  try rfl))

/-- The words `cpB` stores, read back. -/
theorem cpB_get {M : MachineState} {top B : Word} (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 : Word)
    (hBE : B.toNat + 120 ≤ env.heapEnd.toNat) (hlim : env.stackLimit.toNat + 384 ≤ top.toNat)
    (htl : top.toNat ≤ 0xc0000000) :
    let X := cpB M top B v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11
    X.getMem (B + 24#64) = v0 ∧ X.getMem (B + 32#64) = v1 ∧ X.getMem (B + 40#64) = v2 ∧
      X.getMem (B + 48#64) = v3 ∧ X.getMem (B + 56#64) = v4 ∧ X.getMem (B + 64#64) = v5 ∧
      X.getMem (B + 72#64) = v6 ∧ X.getMem (B + 80#64) = v7 ∧ X.getMem (B + 88#64) = v8 ∧
      X.getMem (B + 96#64) = v9 ∧ X.getMem (B + 104#64) = v10 ∧ X.getMem (B + 112#64) = v11 ∧
      X.getMem (top + 18446744073709551296#64) = B ∧ X.getMem (top + 18446744073709551304#64) = 5#64 := by
  intro X
  have hlay := env.layout
  have hB120 : B.toNat + 120 < 2 ^ 64 := by have := env.heapEnd.isLt; omega
  have t328 := top_sub (top := top) (c := 18446744073709551288#64) (k := 328) rfl (by omega)
  have t320 := top_sub (top := top) (c := 18446744073709551296#64) (k := 320) rfl (by omega)
  have t312 := top_sub (top := top) (c := 18446744073709551304#64) (k := 312) rfl (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [X] <;> cpB_rd

/-- **After the operands' stores**: `self` holds `fl` and the block the five operands, `bytecode`'s functional
    precondition. The words copied are read from the memories the template loads them from: `M` before the two
    `constant`s, `m1` between them, `m2` after. -/
theorem cpB_vals {M m1 m2 : MachineState} {top B lo : Word} {N : Nat} {fl : Flushes} {f0 f1 f2 f3 f4 : Form}
    (hlim : env.stackLimit.toNat + 384 ≤ top.toNat) (htl : top.toNat ≤ 0xc0000000)
    (hBE : B.toNat + 120 ≤ env.heapEnd.toNat) (hNB : N ≤ B.toNat) (hlo : B.toNat + 120 ≤ lo.toNat)
    (hN2 : N ≤ (env.next m2).toNat) (hn1 : (env.next M).toNat ≤ (env.next m1).toNat)
    (hn2 : (env.next m1).toNat ≤ (env.next m2).toNat) (hx2 : (env.next m2).toNat ≤ env.heapEnd.toNat)
    (hfl : FlIn env N m2 (self top) fl)
    (v0 : FormIn lo (env.next m2) m2 B f0) (v1 : FormIn lo (env.next M) M (top + 18446744073709551504#64) f1)
    (v2 : FormIn lo (env.next M) M (top + 18446744073709551528#64) f2)
    (v3 : FormIn lo (env.next m1) m1 (top + 18446744073709551552#64) f3)
    (v4 : FormIn lo (env.next m2) m2 (top + 18446744073709551312#64) f4)
    (kM : ∀ x : Word, x.toNat < (env.next M).toNat → m2.getMem x = M.getMem x)
    (k1 : ∀ x : Word, x.toNat < (env.next m1).toNat → m2.getMem x = m1.getMem x)
    (hBC : ∀ R : Reg → Word, R .x2 = top + 18446744073709551232#64 → R .x10 = self top →
      R .x13 = top + 18446744073709551288#64 → FlushesArithT.BPre env R (cpB m2 top B
      (M.getMem (top + 18446744073709551504#64)) (M.getMem (top + 18446744073709551512#64))
      (M.getMem (top + 18446744073709551520#64)) (M.getMem (top + 18446744073709551528#64))
      (M.getMem (top + 18446744073709551536#64)) (M.getMem (top + 18446744073709551544#64))
      (m1.getMem (top + 18446744073709551552#64)) (m1.getMem (top + 18446744073709551560#64))
      (m1.getMem (top + 18446744073709551568#64)) (m2.getMem (top + 18446744073709551312#64))
      (m2.getMem (top + 18446744073709551320#64)) (m2.getMem (top + 18446744073709551328#64)))) :
    ∀ R : Reg → Word, R .x2 = top + 18446744073709551232#64 → R .x10 = self top →
      R .x13 = top + 18446744073709551288#64 → BCPreF env fl [f0, f1, f2, f3, f4] R (cpB m2 top B
      (M.getMem (top + 18446744073709551504#64)) (M.getMem (top + 18446744073709551512#64))
      (M.getMem (top + 18446744073709551520#64)) (M.getMem (top + 18446744073709551528#64))
      (M.getMem (top + 18446744073709551536#64)) (M.getMem (top + 18446744073709551544#64))
      (m1.getMem (top + 18446744073709551552#64)) (m1.getMem (top + 18446744073709551560#64))
      (m1.getMem (top + 18446744073709551568#64)) (m2.getMem (top + 18446744073709551312#64))
      (m2.getMem (top + 18446744073709551320#64)) (m2.getMem (top + 18446744073709551328#64))) := by
  intro R r2 r10 r13
  have hlay := env.layout
  have hB120 : B.toNat + 120 < 2 ^ 64 := by have := env.heapEnd.isLt; omega
  have e := FlushesArithBaseT.self_toNat (top := top) (by omega)
  have t328 := top_sub (top := top) (c := 18446744073709551288#64) (k := 328) rfl (by omega)
  set X := cpB m2 top B (M.getMem (top + 18446744073709551504#64)) (M.getMem (top + 18446744073709551512#64))
    (M.getMem (top + 18446744073709551520#64)) (M.getMem (top + 18446744073709551528#64))
    (M.getMem (top + 18446744073709551536#64)) (M.getMem (top + 18446744073709551544#64))
    (m1.getMem (top + 18446744073709551552#64)) (m1.getMem (top + 18446744073709551560#64))
    (m1.getMem (top + 18446744073709551568#64)) (m2.getMem (top + 18446744073709551312#64))
    (m2.getMem (top + 18446744073709551320#64)) (m2.getMem (top + 18446744073709551328#64)) with hX
  have kp : ∀ x : Word, ¬ ((B.toNat + 24 ≤ x.toNat ∧ x.toNat < B.toNat + 120) ∨
      (top.toNat - 328 ≤ x.toNat ∧ x.toNat < top.toNat - 304)) → X.getMem x = m2.getMem x :=
    fun x hx => cpB_keep hB120 (by omega) hx
  have hn : env.next X = env.next m2 := kp _ (by omega)
  obtain ⟨g24, g32, g40, g48, g56, g64, g72, g80, g88, g96, g104, g112, gB, g5⟩ :=
    cpB_get (M := m2) (top := top) (B := B) (M.getMem (top + 18446744073709551504#64))
      (M.getMem (top + 18446744073709551512#64)) (M.getMem (top + 18446744073709551520#64))
      (M.getMem (top + 18446744073709551528#64)) (M.getMem (top + 18446744073709551536#64))
      (M.getMem (top + 18446744073709551544#64)) (m1.getMem (top + 18446744073709551552#64))
      (m1.getMem (top + 18446744073709551560#64)) (m1.getMem (top + 18446744073709551568#64))
      (m2.getMem (top + 18446744073709551312#64)) (m2.getMem (top + 18446744073709551320#64))
      (m2.getMem (top + 18446744073709551328#64)) hBE hlim htl
  have h0 := hBC R r2 r10 r13
  unfold FlushesArithT.BPre at h0
  unfold BCPreF BytecodeF.PreF
  refine ⟨h0, ?_, ?_⟩
  · rw [r10]
    exact (hfl.keep (fun x hx => kp x (by omega)) fun b l1 l2 => kp b (by omega)).get (by rw [hn]; exact hN2)
  rw [r13, StateDerivedT.add_add (d := 18446744073709551296#64) rfl,
    StateDerivedT.add_add (d := 18446744073709551304#64) rfl, gB, g5]
  have eb : ∀ c k : Word, B + c + k = B + (c + k) := fun c k => BitVec.add_assoc ..
  have et : ∀ c k : Word, top + c + k = top + (c + k) := fun c k => BitVec.add_assoc ..
  have fin : ∀ (Y : MachineState) (a : Word) (f : Form), (env.next Y).toNat ≤ (env.next m2).toNat →
      FormIn lo (env.next Y) X a f → FormIn 0#64 (env.next X) X a f := fun Y a f hY h => by
    rw [hn]; exact formIn_lo (formIn_mono h hY) (by simp)
  have kY : ∀ (Y : MachineState), (env.next Y).toNat ≤ (env.next m2).toNat →
      (∀ x : Word, x.toNat < (env.next Y).toNat → m2.getMem x = Y.getMem x) →
      KeepsIn Y X lo (env.next Y) := fun Y hY hk x l1 l2 => (kp x (by omega)).trans (hk x l2)
  refine ⟨rfl, by simp only [List.length_cons, List.length_nil]; omega, fun k hk => ?_⟩
  simp only [List.length_cons, List.length_nil] at hk
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega) with rfl | rfl | rfl | rfl | rfl
  · rw [show B + BitVec.ofNat 64 (24 * 0) = B from BitVec.add_zero B]
    exact fin m2 _ _ le_rfl (formIn_keep' v0 (by omega) (fun x l1 l2 => kp x (by omega)) (kY m2 le_rfl fun _ _ => rfl))
  · refine fin M _ _ (by omega) (formIn_move v1 (hw3 g24 ?_ ?_) (kY M (by omega) kM))
    · rw [eb, et]; exact g32
    · rw [eb, et]; exact g40
  · refine fin M _ _ (by omega) (formIn_move v2 (hw3 g48 ?_ ?_) (kY M (by omega) kM))
    · rw [eb, et]; exact g56
    · rw [eb, et]; exact g64
  · refine fin m1 _ _ hn2 (formIn_move v3 (hw3 g72 ?_ ?_) (kY m1 hn2 k1))
    · rw [eb, et]; exact g80
    · rw [eb, et]; exact g88
  · refine fin m2 _ _ le_rfl (formIn_move v4 (hw3 g96 ?_ ?_) (kY m2 le_rfl fun _ _ => rfl))
    · rw [eb, et]; exact g104
    · rw [eb, et]; exact g112

/-! ## The template's moves -/

/-- **A sum's value moved by `shf`** from `top - 64` to `top + c`. -/
theorem shf_mv {M : MachineState} {top c c8 c16 lo hi : Word} {k : Nat} {f : Form} (ht : 384 ≤ top.toNat)
    (htl : top.toNat ≤ 0xc0000000) (hhi : hi.toNat ≤ top.toNat - 384)
    (hc : (top + c).toNat = top.toNat - k) (hk1 : 136 ≤ k) (hk2 : k ≤ 160) (hk8 : k % 8 = 0)
    (e8 : top + c + 8#64 = top + c8) (e16 : top + c + 16#64 = top + c16)
    (h : FormIn lo hi M (top + 18446744073709551552#64) f) : FormIn lo hi (shf M top c c8 c16) (top + c) f := by
  have c8n : (top + c8).toNat = top.toNat - k + 8 := by rw [← e8, toNat_add_ofNat (by omega), hc]
  have c16n : (top + c16).toNat = top.toNat - k + 16 := by rw [← e16, toNat_add_ofNat (by omega), hc]
  have := top_sub (top := top) (c := 18446744073709551312#64) (k := 304) rfl (by omega)
  have := top_sub (top := top) (c := 18446744073709551320#64) (k := 296) rfl (by omega)
  have := top_sub (top := top) (c := 18446744073709551328#64) (k := 288) rfl (by omega)
  have := top_sub (top := top) (c := 18446744073709551528#64) (k := 88) rfl (by omega)
  have := top_sub (top := top) (c := 18446744073709551544#64) (k := 72) rfl (by omega)
  have := top_sub (top := top) (c := 18446744073709551504#64) (k := 112) rfl (by omega)
  refine formIn_move h (hw3 ?_ ?_ ?_) fun x _ l2 => ?_
  · unfold shf; rw [get_ne (by omega), get_ne (by omega), MachineState.getMem_setMem_eq]
  · rw [e8, StateDerivedT.add_add (d := 18446744073709551560#64) rfl]
    unfold shf; rw [get_ne (by omega), MachineState.getMem_setMem_eq]
  · rw [e16, StateDerivedT.add_add (d := 18446744073709551568#64) rfl]
    unfold shf; rw [MachineState.getMem_setMem_eq]
  · unfold shf; repeat rw [get_ne (by omega)]

/-- **An `add`'s value moved by `sha`** from `top - 112` to `top + c`. -/
theorem sha_mv {M : MachineState} {top c c8 c16 lo hi : Word} {k : Nat} {f : Form} (ht : 384 ≤ top.toNat)
    (htl : top.toNat ≤ 0xc0000000) (hhi : hi.toNat ≤ top.toNat - 384)
    (hc : (top + c).toNat = top.toNat - k) (hk1 : 232 ≤ k) (hk2 : k ≤ 256) (hk8 : k % 8 = 0)
    (e8 : top + c + 8#64 = top + c8) (e16 : top + c + 16#64 = top + c16)
    (h : FormIn lo hi M (top + 18446744073709551504#64) f) : FormIn lo hi (sha M top c c8 c16) (top + c) f := by
  have c8n : (top + c8).toNat = top.toNat - k + 8 := by rw [← e8, toNat_add_ofNat (by omega), hc]
  have c16n : (top + c16).toNat = top.toNat - k + 16 := by rw [← e16, toNat_add_ofNat (by omega), hc]
  have := top_sub (top := top) (c := 18446744073709551528#64) (k := 88) rfl (by omega)
  have := top_sub (top := top) (c := 18446744073709551536#64) (k := 80) rfl (by omega)
  have := top_sub (top := top) (c := 18446744073709551544#64) (k := 72) rfl (by omega)
  have := top_sub (top := top) (c := 18446744073709551432#64) (k := 184) rfl (by omega)
  have := top_sub (top := top) (c := 18446744073709551408#64) (k := 208) rfl (by omega)
  refine formIn_move h (hw3 ?_ ?_ ?_) fun x _ l2 => ?_
  · unfold sha; rw [get_ne (by omega), get_ne (by omega), MachineState.getMem_setMem_eq]
  · rw [e8, StateDerivedT.add_add (d := 18446744073709551512#64) rfl]
    unfold sha; rw [get_ne (by omega), MachineState.getMem_setMem_eq]
  · rw [e16, StateDerivedT.add_add (d := 18446744073709551520#64) rfl]
    unfold sha; rw [MachineState.getMem_setMem_eq]
  · unfold sha; repeat rw [get_ne (by omega)]

/-- **The values moved by `cpv`** from `V` and `V + 24` to `top - 304` and `top - 280`. -/
theorem cpv_mv {M : MachineState} {top V lo hi : Word} {r0 r1 : Form} (ht : 384 ≤ top.toNat)
    (htl : top.toNat ≤ 0xc0000000) (hhi : hi.toNat ≤ top.toNat - 384)
    (w0 : FormIn lo hi M V r0) (w1 : FormIn lo hi M (V + 24#64) r1) :
    FormIn lo hi (cpv M top V) (top + 18446744073709551312#64) r0 ∧
      FormIn lo hi (cpv M top V) (top + 18446744073709551336#64) r1 := by
  have t1 := top_sub (top := top) (c := 18446744073709551344#64) (k := 272) rfl (by omega)
  have t2 := top_sub (top := top) (c := 18446744073709551352#64) (k := 264) rfl (by omega)
  have t3 := top_sub (top := top) (c := 18446744073709551312#64) (k := 304) rfl (by omega)
  have t4 := top_sub (top := top) (c := 18446744073709551320#64) (k := 296) rfl (by omega)
  have t5 := top_sub (top := top) (c := 18446744073709551328#64) (k := 288) rfl (by omega)
  have t6 := top_sub (top := top) (c := 18446744073709551336#64) (k := 280) rfl (by omega)
  have kk : KeepsIn M (cpv M top V) lo hi := fun x _ l2 => by unfold cpv; repeat rw [get_ne (by omega)]
  refine ⟨formIn_move w0 (hw3 ?_ ?_ ?_) kk, formIn_move w1 (hw3 ?_ ?_ ?_) kk⟩
  · unfold cpv; rw [get_ne (by omega), get_ne (by omega), get_ne (by omega), MachineState.getMem_setMem_eq]
  · rw [StateDerivedT.add_add (d := 18446744073709551320#64) rfl]
    unfold cpv; rw [get_ne (by omega), get_ne (by omega), MachineState.getMem_setMem_eq]
  · rw [StateDerivedT.add_add (d := 18446744073709551328#64) rfl]
    unfold cpv; rw [get_ne (by omega), MachineState.getMem_setMem_eq]
  · unfold cpv; rw [MachineState.getMem_setMem_eq]
  · rw [StateDerivedT.add_add (d := 18446744073709551344#64) rfl, StateDerivedT.add_add (d := 32#64) rfl]
    unfold cpv
    rw [get_ne (by omega), get_ne (by omega), get_ne (by omega), get_ne (by omega), get_ne (by omega),
      MachineState.getMem_setMem_eq]
  · rw [StateDerivedT.add_add (d := 18446744073709551352#64) rfl, StateDerivedT.add_add (d := 40#64) rfl]
    unfold cpv
    rw [get_ne (by omega), get_ne (by omega), get_ne (by omega), get_ne (by omega), MachineState.getMem_setMem_eq]

/-! ## `add`, the sums, `memory` and the return -/

/-- **An `add`'s values** at a call from `top - 384` after a builder into `top - 304`: `self` at `top - 64` holding
    `f1` in `[lo, NEXT)` with its block from `lo`, kept across the builder; `other` the builder's `Form` holding
    `f2`. -/
theorem exA {M1 M2 : MachineState} {top lo : Word} {R2 : Reg → Word} {f1 f2 : Form}
    (hlim : env.stackLimit.toNat + 384 ≤ top.toNat) (htl : top.toNat ≤ 0xc0000000)
    (d2 : env.Frame (top + 18446744073709551232#64) (Term.Out R2 M1) M1 M2)
    (r2 : R2 .x10 = top + 18446744073709551312#64)
    (V1 : SelfV env lo (top + 18446744073709551552#64) M1 f1.terms) (hlo : lo.toNat ≤ (env.next M1).toNat)
    (B1 : Fresh40 M1 (top + 18446744073709551552#64) lo.toNat (env.next M1).toNat)
    (e2 : FormIn (env.next M1) (env.next M2) M2 (top + 18446744073709551312#64) f2)
    (V2 : SelfV env (env.next M1) (top + 18446744073709551312#64) M2 f2.terms) :
    ∀ R : Reg → Word, R .x11 = top + 18446744073709551552#64 →
      R .x12 = M2.getMem (top + 18446744073709551320#64) → R .x13 = M2.getMem (top + 18446744073709551328#64) →
      Extra env f1 f2.terms lo (env.next M1) (env.next M2) R M2 := by
  intro R s11 s12 s13
  have hlay := env.layout
  have t384 := top_sub (top := top) (c := 18446744073709551232#64) (k := 384) rfl (by omega)
  have t304 := top_sub (top := top) (c := 18446744073709551312#64) (k := 304) rfl (by omega)
  have t64 := top_sub (top := top) (c := 18446744073709551552#64) (k := 64) rfl (by omega)
  have n2 := d2.1
  have x2 := d2.2.1
  obtain ⟨V1', p1, c1⟩ := MemoryIfF.selfV_thru d2 V1 (by omega) (by omega) (by omega) fun x hx => by
    have := tout' r2 x hx; omega
  refine MemoryIfF.ex_of V1' (by omega) e2 (FormAddG.selfV_idx V2) (Nat.le_refl _) (by omega) ?_ s11
    (by rw [s12, StateDerivedT.add_add (d := 18446744073709551320#64) rfl])
    (by rw [s13, StateDerivedT.add_add (d := 18446744073709551328#64) rfl])
  unfold Fresh40 at B1 ⊢
  rw [p1, c1]
  omega
where
  tout' {M : MachineState} {d : Word} {R' : Reg → Word} (r10 : R' .x10 = d) :
      ∀ x, Term.Out R' M x → d.toNat ≤ x.toNat ∧ x.toNat < d.toNat + 24 :=
    Rv64mc.Proof.Layout.FlushesDerefVals.tout r10

/-- **A sum's slice of triples**: the static table `ws`, three words a triple. -/
theorem lane_sv {top : Word} {m : MachineState} {R : Reg → Word} {D : DataRef} {ws : List Word}
    {lane : List (Nat × Nat × Nat)} (hd : DataRef.InData env [(D, ws)]) (hW : Windows env top m)
    (hl : ws.length = 3 * lane.length) (hn : 0 < lane.length) (hs : lane.length ≤ 5)
    (hb : ∀ t ∈ lane, t.1 < 2 ^ 64 ∧ t.2.1 < 2 ^ 64 ∧ t.2.2 < 2 ^ 64)
    (hws : ∀ n (h : n < lane.length), ws[3 * n]? = some (BitVec.ofNat 64 lane[n].1) ∧
      ws[3 * n + 1]? = some (BitVec.ofNat 64 lane[n].2.1) ∧ ws[3 * n + 2]? = some (BitVec.ofNat 64 lane[n].2.2))
    (s11 : R .x11 = D.hi + D.lo) (s12 : R .x12 = D.hi + D.lo + BitVec.ofNat 64 (8 * ws.length)) :
    SumMapF.SliceV env lane R := by
  obtain ⟨hw, -⟩ := FlushesArithBaseT.tbl_win hd hW (by omega) (by omega)
  have hw' := inWindow_iff.1 hw
  have hdw := hd.words (List.mem_singleton_self _)
  refine ⟨?_, hb, fun M hS n hn' => ?_⟩
  · rw [s12, s11, toNat_add_ofNat (by omega)]; omega
  obtain ⟨a0, a1, a2⟩ := hws n hn'
  have g : ∀ k (hk : k < ws.length) (v : Word), ws[k]? = some v →
      M.getMem (D.hi + D.lo + BitVec.ofNat 64 (8 * k)) = v := fun k hk v h => by
    rw [hdw M hS k hk]; rw [List.getElem?_eq_getElem hk] at h; exact Option.some.inj h
  rw [s11]
  refine ⟨?_, ?_, ?_⟩
  · rw [show 24 * n = 8 * (3 * n) by omega]; exact g _ (by omega) _ a0
  · rw [show 24 * n + 8 = 8 * (3 * n + 1) by omega]; exact g _ (by omega) _ a1
  · rw [show 24 * n + 16 = 8 * (3 * n + 2) by omega]; exact g _ (by omega) _ a2

/-- **`memory`'s functional precondition** at the call: `self` holding `fl`, the product at `top - 64` holding
    `addr`, the values at `top - 304` and `top - 280`. -/
theorem mem_preF {M : MachineState} {top : Word} {R' : Reg → Word} {fl : Flushes} {addr r0 r1 : Form}
    (ht : 384 ≤ top.toNat) (h0 : MemoryT.PreT env R' M) (hv : FlushesIn env M (self top) fl)
    (hA : FormIn 0#64 (env.next M) M (top + 18446744073709551552#64) addr)
    (w0 : FormIn 0#64 (env.next M) M (top + 18446744073709551312#64) r0)
    (w1 : FormIn 0#64 (env.next M) M (top + 18446744073709551336#64) r1)
    (r10 : R' .x10 = self top) (r11 : R' .x11 = top + 18446744073709551552#64)
    (r12 : (R' .x12).toNat = 11) (r13 : R' .x13 = top + 18446744073709551312#64) :
    MPreF env fl addr 11 [r0, r1] R' M := by
  have t304 := top_sub (top := top) (c := 18446744073709551312#64) (k := 304) rfl (by omega)
  unfold MPreF MemoryF.PreF
  refine ⟨⟨h0, by rw [r10]; exact hv, by rw [r11]; exact hA, r12, ?_⟩, h0⟩
  rw [r13]
  refine ⟨rfl, by simp only [List.length_cons, List.length_nil]; omega, fun k hk => ?_⟩
  simp only [List.length_cons, List.length_nil] at hk
  rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
  · rw [show top + 18446744073709551312#64 + BitVec.ofNat 64 (24 * 0) = top + 18446744073709551312#64 from
      BitVec.add_zero _]
    exact w0
  · rw [show top + 18446744073709551312#64 + BitVec.ofNat 64 (24 * 1) = top + 18446744073709551336#64 from by
      rw [BitVec.add_assoc]; rfl]
    exact w1

/-- **The return's value**: `self` copied to `sret` holds what `self` held. -/
theorem fin_flushes {m M : MachineState} {top ret : Word} {regs : Reg → Word} {fl : Flushes}
    (hW : Windows env top m) (hlim : env.stackLimit.toNat + 384 ≤ top.toNat) (hpre : PreT env regs m)
    (h2 : regs .x2 = top) (hB : Base env ret top regs m M) (hv : FlushesIn env M (self top) fl) :
    FlushesIn env (cpS M top (regs .x10)) (regs .x10) fl := by
  obtain ⟨⟨ha1, ha2⟩, hal⟩ := hpre
  rw [h2] at ha1
  have hlay := env.layout
  have htl := hW.top_le
  have q376 := FlushesArithBaseT.self_toNat (top := top) (by omega)
  set d := regs .x10 with hd
  have a8 : (d + 8#64).toNat = d.toNat + 8 := toNat_add_ofNat (by omega)
  have a16 : (d + 16#64).toNat = d.toNat + 16 := toNat_add_ofNat (by omega)
  have a24 : (d + 24#64).toNat = d.toNat + 24 := toNat_add_ofNat (by omega)
  have a32 : (d + 32#64).toNat = d.toNat + 32 := toNat_add_ofNat (by omega)
  have a40 : (d + 40#64).toNat = d.toNat + 40 := toNat_add_ofNat (by omega)
  have gM : ∀ x : Word, (x.toNat < d.toNat ∨ d.toNat + 48 ≤ x.toNat) → (cpS M top d).getMem x = M.getMem x :=
    fun x hx => by unfold cpS; repeat rw [get_ne (by omega)]
  have hn : env.next (cpS M top d) = env.next M := gM _ (.inl (by omega))
  have e : ∀ c k : Word, top + c + k = top + (c + k) := fun c k => BitVec.add_assoc ..
  have hM1 := hB.1.1
  have hF := hB.2.1
  refine flushesIn_move hF.1 hF.2.1 hv (by rw [hn]) (fun x hx => gM x (.inl (by have := hM1.2.1; omega)))
    ?_ ?_ ?_ ?_ ?_ ?_
  · unfold cpS; repeat (first | rw [MachineState.getMem_setMem_eq] | rw [get_ne (by omega)])
  · rw [e]; unfold cpS; (repeat (first | rw [MachineState.getMem_setMem_eq] | rw [get_ne (by omega)])); rfl
  · rw [e]; unfold cpS; (repeat (first | rw [MachineState.getMem_setMem_eq] | rw [get_ne (by omega)])); rfl
  · rw [e]; unfold cpS; rw [MachineState.getMem_setMem_eq]; rfl
  · rw [e]; unfold cpS; (repeat (first | rw [MachineState.getMem_setMem_eq] | rw [get_ne (by omega)])); rfl
  · rw [e]; unfold cpS; (repeat (first | rw [MachineState.getMem_setMem_eq] | rw [get_ne (by omega)])); rfl

end Rv64mc.Proof.Layout.FlushesArithVals
