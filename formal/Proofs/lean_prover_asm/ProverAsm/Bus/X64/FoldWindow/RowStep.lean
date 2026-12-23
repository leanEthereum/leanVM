module

public import ProverAsm.Bus.X64.FoldWindow.Pk
public import ProverAsm.Bus.X64.FoldWindow.Row
public import ProverAsm.Bus.X64.ProductsInto.Kernel.Stage
import Common.FieldLaws

/-!
# `fold_scalar`'s window: a row's fold

`r18_step`: a covered row is the identity's four scalars (to `st`); else the row's eight scalars
(region 12, ghost 49) to `rw`. A row past the rows' `Vec` is not a state the window reaches. Along the
row's fold (`rw` to `p2`) the cuts' ghosts hold `Row`'s facts over the row's arithmetic
(`RowArith.rowArith` of the row's scalars `rowX`); at `st` the row's four scalars, folded or the
identity (`QS`).
-/

namespace ProverAsm.Bus.X64.FoldWindow

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64.Products ProverAsm.Model.Gkr
open ProverAsm.Bus.X64.Products.Closure (FactsHold factsOk_inv Lf lims xsD)
open ProverAsm.Bus.X64.ProductsInto.Kernel (lwk)
open ProverAsm.Bus.X64.Coarsen (eq64 ult64 add64)
open ProverX64V3Clmul.Bus.FoldScalarClosure2 (code)

set_option Elab.async false

@[expose] public section

/-- Row `row`'s scalar `c`. -/
def rowX (values : Array E) (row c : Nat) : E := values.getD (8 * row + c) 0

/-- Along a row's fold: a half, the iterator's front not covered, the row's base (ghost 49) and the
rows' buffer (114), the cut's facts `F`. -/
def QW (F : List (Nat × Closure.Fact RA)) (n : Nat) (id : List (Nat × Nat)) (values : Array E) (r : E)
    (base : Nat) (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ k0 j, QH n id values r base m0 k0 j 0 g d ∧ (g 35).toNat < (g 36).toNat ∧ (g 48).toNat = 4 ∧
    g 114 = qA m0 ∧ g 49 = qA m0 + BitVec.ofNat 64 (192 * (g 35).toNat) ∧
    FactsHold (rowArith (rowX values (g 35).toNat) r) F g

/-- At the row's store: a half, the row's four scalars (folded or the identity) at ghosts 90 to 101. -/
def QS (n : Nat) (id : List (Nat × Nat)) (values : Array E) (r : E) (base : Nat) (m0 : MachineData)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ k0 j, QH n id values r base m0 k0 j (flag (g 102)) g d ∧ flag (g 102) ≠ 2 ∧ (g 35).toNat < (g 36).toNat ∧
    (g 48).toNat = 4 ∧ ∀ c < 4, ∀ m < 3, g (90 + 3 * c + m) = lwk m ((rowOut values r id (g 35).toNat).getD c 0)

/-- The kinds of `rw`'s regions: `rs1`'s and the row. -/
def ksW : List Kd := ks1 ++ [.obj]

end

public section

theorem rw_kinds : kindsOk rw ksW 12 = true := by decide +kernel

/-- The facts' checks read a row's arithmetic only through its products' operands and its loads: the
same as `RX`'s. -/
theorem factsOk_row (x : Nat → E) (r : E) (σ : List (Nat × Sym)) (F F' : List (Nat × Closure.Fact RA))
    (acc : Nat → Nat → Nat → List (Closure.TermD (Lf RA))) :
    Closure.factsOk (rowArith x r) σ F F' acc = Closure.factsOk RX σ F F' acc := rfl

/-- The identity's limbs. -/
theorem lwk_one (m : Nat) : lwk m (1 : E) = if m = 0 then 1#64 else 0#64 := by
  rcases m with _ | _ | m <;> rfl

/-- The row's offset, as the code computes it: `192 row`. -/
theorem rowOff (x : BitVec 64) :
    BinOp.apply .mul .W64 (BinOp.apply .add .W64 (BinOp.apply .mul .W64 x (BitVec.ofNat 64 8))
      (BinOp.apply .mul .W64 (BinOp.apply .mul .W64 x (BitVec.ofNat 64 8)) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 8) =
      BitVec.ofNat 64 (192 * x.toNat) := by
  obtain ⟨a, ha, rfl⟩ : ∃ a, a < 2 ^ 64 ∧ x = BitVec.ofNat 64 a := ⟨x.toNat, x.isLt, by simp⟩
  simp only [mul64, add64, ← BitVec.ofNat_mul, ← BitVec.ofNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha]
  congr 1
  omega

/-- **The row's folded scalars from the facts at `st`.** -/
theorem fst_vals {x : Nat → E} {r : E} {g : Nat → BitVec 64} (h : FactsHold (rowArith x r) Fst g) {c m : Nat}
    (hc : c < 4) (hm : m < 3) : g (90 + 3 * c + m) = lwk m (x c + (x c + x (4 + c)) * r) := by
  have hmem : (90 + (3 * c + m), Closure.Fact.lim [.prd ((3 * c + m) / 3), .lo ((3 * c + m) / 3)] ((3 * c + m) % 3) 0) ∈
      Fst := List.mem_map.mpr ⟨3 * c + m, List.mem_range.mpr (by omega), rfl⟩
  have := h _ hmem
  simp only [show (3 * c + m) / 3 = c by omega, show (3 * c + m) % 3 = m by omega] at this
  rw [← Nat.add_assoc] at this
  rw [this]
  simp only [lims, List.map_cons, List.map_nil, xsD, List.foldr_cons, List.foldr_nil, Lf.val, rowArith, rowVal,
    BitVec.xor_zero]
  rw [← Closure.lwk_add, add_comm]

/-- Byte `24 i + b` of scalars' bytes is byte `b` of scalar `i`. -/
theorem esBytes_getElem (xs : List E) {i : Nat} (hi : i < xs.length) {b : Nat} (hb : b < 24) :
    (xs.flatMap E.toBytes)[24 * i + b]'(by rw [LayoutTables.esBytes_length]; omega) =
      xs[i].toBytes[b]'(by rw [LayoutTables.E_toBytes_length]; omega) := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    simp only [List.flatMap_cons]
    cases i with
    | zero => rw [List.getElem_append_left (by rw [LayoutTables.E_toBytes_length]; omega)]; simp
    | succ i =>
      rw [List.getElem_append_right (by rw [LayoutTables.E_toBytes_length]; omega)]
      simp only [LayoutTables.E_toBytes_length, List.getElem_cons_succ]
      rw [← ih (by simpa using hi)]
      congr 1
      omega

section
variable [Host] {k S n : Nat} {identity : List (Nat × Nat)} {values : Array E} {r : E} {base : Nat}
  {m0 : MachineData}

/-- A row of the window lies in the rows. -/
theorem row_in (hI : Inp S identity values r base n m0) {row : Nat} (h : row < base + n) :
    8 * row + 8 ≤ values.size := by
  have := hI.rows; omega

/-- **Scalar `i`'s limb `j`** of the rows, a word of their buffer. -/
theorem rows_usize (hI : Inp S identity values r base n m0) {i : Nat} (hi : i < values.size) (j : Fin 3) :
    UsizeAt m0.dmem (qA m0 + BitVec.ofNat 64 (24 * i) + BitVec.ofNat 64 (8 * j.val))
      (values.toList[i]'(by simpa using hi) |>.limb j).lane.toNat := by
  have hes := hI.rowsE
  have hl : i < values.toList.length := by simpa using hi
  refine ⟨(values.toList[i].limb j).lane.toNat_lt, fun b hb' => ?_⟩
  have hb8 : b < 8 := by simpa [LeanVM.Protocol.KeccakHash.wordBytes] using hb'
  rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add,
    hes.2 (24 * i + (8 * j.val + b)) (by rw [LayoutTables.esBytes_length]; omega),
    esBytes_getElem _ hl (by omega),
    LayoutTables.E_limb_bytes _ j b hb8]
  simp

/-- **The row's loads**: region 12 the row's eight scalars, region 11 the challenge. -/
theorem row_loads (hI : Inp S identity values r base n m0) {d : MachineData} (hM : Mem S n m0 d) {env : Env}
    (h0 : env.mem0 = d.dmem) {row : Nat} (hrow : 8 * row + 8 ≤ values.size)
    (h12 : env.base 12 = qA m0 + BitVec.ofNat 64 (192 * row)) (h11 : env.base 11 = xA m0) :
    ∀ rg o q, (rowArith (rowX values row) r).load rg o = some q →
      env.load rg o 8 = lwk q.2.1 ((rowArith (rowX values row) r).val q.1 q.2.2) := by
  intro rg o q hq
  simp only [rowArith, rowLoad] at hq
  split at hq
  · rename_i hc
    obtain ⟨rfl, ho, h8⟩ := hc
    simp only [Option.some.injEq] at hq
    subst hq
    have hi : 8 * row + o / 24 < values.size := by omega
    have hj : o % 24 / 8 < 3 := by omega
    have hqo : (qA m0, 24 * values.size) ∈ objs m0 identity values := by simp [objs]
    have hu := rows_usize hI hi ⟨_, hj⟩
    rw [load_obj hI hM h0 hqo (t := 24 * (8 * row + o / 24) + 8 * (o % 24 / 8)) (by simp only; omega)
      (by rw [h12, BitVec.add_assoc, ← BitVec.ofNat_add]; show _ = qA m0 + _; congr 2; omega)]
    rw [show off (qA m0) (24 * (8 * row + o / 24) + 8 * (o % 24 / 8)) =
      qA m0 + BitVec.ofNat 64 (24 * (8 * row + o / 24)) + BitVec.ofNat 64 (8 * (o % 24 / 8)) by
        show qA m0 + _ = _; rw [BitVec.add_assoc, ← BitVec.ofNat_add], word_of_usizeAt hu, LayoutTables.ofNat_toNat,
      ProductsInto.Kernel.lwk_eq hj]
    show _ = ProductsInto.limbW (rowVal (rowX values row) r _) _
    have hv : rowVal (rowX values row) r (if o / 24 < 4 then RA.lo (o / 24) else RA.hi (o / 24 - 4)) =
        values.toList[8 * row + o / 24]'(by simpa using hi) := by
      split
      · simp only [rowVal, rowX, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi]; simp
      · simp only [rowVal, rowX, show 4 + (o / 24 - 4) = o / 24 by omega, Array.getD_eq_getD_getElem?,
          Array.getElem?_eq_getElem hi]; simp
    rw [hv]; rfl
  · split at hq
    · rename_i _ hc
      obtain ⟨rfl, ho, h8⟩ := hc
      simp only [Option.some.injEq] at hq
      subst hq
      have hj : o / 8 < 3 := by omega
      have hxo : (xA m0, 24) ∈ objs m0 identity values := by simp [objs]
      have hes : EsAt m0.dmem (xA m0) [r] :=
        ⟨by simpa using (hI.obj _ hxo).1, by rw [LayoutTables.flatMap_one]; exact hI.chal⟩
      have hu := LayoutTables.esAt_limb hes ⟨_, hj⟩
      rw [load_obj hI hM h0 hxo (t := 8 * (o / 8)) (by simp only; omega) (by rw [h11]; show _ = xA m0 + _; congr 2; omega)]
      show word m0.dmem (xA m0 + BitVec.ofNat 64 (8 * (o / 8))) = _
      rw [word_of_usizeAt (a := xA m0 + BitVec.ofNat 64 (8 * (o / 8))) hu, LayoutTables.ofNat_toNat,
        ProductsInto.Kernel.lwk_eq hj]
      rfl
    · cases hq

/-- The rows' `Vec`'s words, loaded from region 10 of a cut whose ghost 25 is `vA`. -/
theorem rowsVec_loads (hI : Inp S identity values r base n m0) {d : MachineData} (hM : Mem S n m0 d)
    {env : Env} (h0 : env.mem0 = d.dmem) (h10 : env.base 10 = vA m0) :
    env.load 10 8 8 = qA m0 ∧ env.load 10 16 8 = BitVec.ofNat 64 values.size := by
  have ho : (vA m0, 24) ∈ objs m0 identity values := by simp [objs]
  obtain ⟨cap, -, h8, h16, -⟩ := hI.rowsV
  refine ⟨?_, ?_⟩
  · rw [load_obj hI hM h0 ho (t := 8) (by simp) (by rw [h10]), word_of_usizeAt h8, BitVec.ofNat_toNat,
      BitVec.setWidth_eq]
  · rw [load_obj hI hM h0 ho (t := 16) (by simp) (by rw [h10]), word_of_usizeAt h16]

omit [Host] in
/-- `8 x + 7`, as the code computes it. -/
theorem mul8add7 {x : BitVec 64} (hx : x.toNat < 2 ^ 60) :
    (BinOp.apply .add .W64 (BinOp.apply .mul .W64 x (BitVec.ofNat 64 8)) (BitVec.ofNat 64 7)).toNat = 8 * x.toNat + 7 := by
  obtain ⟨a, ha, rfl⟩ : ∃ a, a < 2 ^ 64 ∧ x = BitVec.ofNat 64 a := ⟨x.toNat, x.isLt, by simp⟩
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha] at hx ⊢
  simp only [mul64, add64, ← BitVec.ofNat_mul, ← BitVec.ofNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

omit [Host] in
theorem σR18s_lits : ∀ c < 4, ∀ m < 3, σR18s.lookup (90 + 3 * c + m) = some (.lit (if m = 0 then 1 else 0)) := by
  decide

/-- **A row's fold**: the identity for a covered row (to `st`), else the row's loads (to `rw`). -/
theorem r18_step (hp : Placed code k) (hI : Inp S identity values r base n m0) (hS : 448 ≤ S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 440 (Out S n m0) NoH r18 (fun g d => Bs S n m0 g d ∧ QR n identity values r base m0 g d) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g',
      (At2 k m0 440 (Out S n m0) NoH FoldWindow.st (fun g d => Bs S n m0 g d ∧ QS n identity values r base m0 g d) g' st' ∨
      At2 k m0 440 (Out S n m0) NoH rw (fun g d => Bs S n m0 g d ∧ QW [] n identity values r base m0 g d) g' st') ∧
      K3 g g') st := by
  obtain ⟨hB, k0, j, hq, f2, hlt, h48⟩ := hA.p
  have hf := hA.fixed
  let env := r18.envAt k g st.data
  have hcur : (g 35).toNat = base + k0 + j := by
    obtain ⟨ν, ok, -, -⟩ := hq.it; exact (ok.front f2).2.1
  have hfl : flag (g 34) ≤ 1 := by obtain ⟨ν, ok, -, -⟩ := hq.it; exact (ok.front f2).1
  have hcov : Covered identity (g 35).toNat ↔ flag (g 34) = 1 := by
    obtain ⟨ν, ok, -, -⟩ := hq.it
    exact (ok.front f2).2.2.2.2.2 _ (by omega) hlt
  have hrl := hq.row_left
  have hrow := row_in hI (row := (g 35).toNat) (by omega)
  have a1 := and8_one (g 34)
  have h10 : env.base 10 = vA m0 := by
    rw [base_rs (rs := rs1) rfl (by decide)]; exact hq.b1.2.1
  obtain ⟨lq, ls⟩ := rowsVec_loads hI hB.mem (env := env) rfl h10
  have hsz : (BitVec.ofNat 64 values.size).toNat = values.size := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := hI.size; omega)]
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wR18 ⟨trivial, rfl, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- covered: the identity
    have c1 := hc.1
    change (!CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (g 34) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 0)) = true at c1
    rw [a1] at c1
    simp only [Bool.not_eq_true', decide_eq_false_iff_not] at c1
    have f1 : flag (g 34) = 1 := by omega
    obtain ⟨hlb, h23, h24, h27⟩ := hB.keep (σ := σR18s) (env := env) rfl (edgeOk2_low eR18s) (by decide)
    have hkp : ∀ i ∈ sG ++ itG ++ [34, 48], gOf σR18s env i = g i := gOf_keepAll rfl (by decide)
    have f102 : flag (gOf σR18s env 102) = 1 := by
      show flag (BinOp.apply .merge .W8 _ (BitVec.ofNat 64 1)) = 1; rw [flag_merge]; rfl
    refine .done _ ⟨_, .inl (lstep hI hS hA rfl rfl rfl rfl hm hpc (A := r18) (B := FoldWindow.st) (σ := σR18s) (p := 12)
      (Q' := QS n identity values r base m0) eR18s (by decide) (fresh2_none (by decide))
      (fun _ => ?_) (fun q hq' => by cases hq') fun hk => ?_), k3_keep (by decide)⟩
    · intro q hq'
      simp only [FoldWindow.st, al1, al0, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl
      · exact al0_ok (c := FoldWindow.st) rfl h27 _ (List.mem_singleton_self _)
      · show gOf σR18s env 41 = (FoldWindow.st.envAt k _ st'.data).base 10 + BitVec.ofInt 64 0
        rw [base_rs (rs := rs1) rfl (by decide), show rs1[10].1 = 25 from rfl, hkp 41 (by simp [itG]),
          hkp 25 (by simp [sG]), show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
        obtain ⟨-, -, -, hv⟩ := hq.it
        rw [(hv f2).1, hq.b1.2.1]
      · show gOf σR18s env 42 = (FoldWindow.st.envAt k _ st'.data).base 11 + BitVec.ofInt 64 0
        rw [base_rs (rs := rs1) rfl (by decide), show rs1[11].1 = 26 from rfl, hkp 42 (by simp [itG]),
          hkp 26 (by simp [sG]), show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
        obtain ⟨-, -, -, hv⟩ := hq.it
        rw [(hv f2).2, hq.b1.2.2]
    · obtain ⟨hd, hs⟩ := hq.mem hI (by omega) hf hk
      have e35 : gOf σR18s env 35 = g 35 := hkp 35 (by simp [itG])
      refine ⟨k0, j, ?_, by rw [f102]; decide, by rw [e35, hkp 36 (by simp [itG])]; exact hlt,
        by rw [hkp 48 (by simp)]; exact h48, fun c hc m hm => ?_⟩
      · rw [f102, ← f1]
        exact hq.keep (fun i hi => hkp i (by simp [hi])) hd hs (hq.it.congr fun i hi => hkp i (by simp [hi]))
      · rw [gOf_lookup (σR18s_lits c hc m hm), e35]
        have hc1 : Covered identity (g 35).toNat := hcov.mpr f1
        simp only [rowOut, LayerState.foldRow, decide_eq_true hc1, ite_true]
        have h1 : [(1 : E), 1, 1, 1].getD c 0 = 1 := by
          match c, hc with
          | 0, _ | 1, _ | 2, _ | 3, _ => rfl
        rw [h1, lwk_one]
        split <;> rfl
  · -- past the rows: not reached
    have c1 := hc.1
    change (!CmpOp.apply .ult .W64 (BinOp.apply .add .W64 (BinOp.apply .mul .W64 (g 35) (BitVec.ofNat 64 8))
      (BitVec.ofNat 64 7)) (env.load 10 16 8)) = true at c1
    rw [ult64, mul8add7 (by have := hI.size; omega), ls, hsz] at c1
    simp only [Bool.not_eq_true', decide_eq_false_iff_not] at c1
    omega
  · -- not covered: the row's loads
    have c2 := hc.2.1
    change (!CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (g 34) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 0)) = false at c2
    rw [a1] at c2
    simp only [Bool.not_eq_false', decide_eq_true_eq] at c2
    have f0 : flag (g 34) = 0 := by omega
    obtain ⟨hlb, h23, h24, h27⟩ := hB.keep (σ := σR18w) (env := env) rfl (edgeOk2_low eR18w) (by decide)
    have hkp : ∀ i ∈ sG ++ itG ++ [48], gOf σR18w env i = g i := gOf_keepAll rfl (by decide)
    have e35 : gOf σR18w env 35 = g 35 := hkp 35 (by simp [itG])
    have e114 : gOf σR18w env 114 = qA m0 := by rw [gOf_lookup (T := .load 10 8 8) rfl]; exact lq
    have e49 : gOf σR18w env 49 = qA m0 + BitVec.ofNat 64 (192 * (g 35).toNat) := by
      rw [gOf_lookup (T := rowAtL) rfl]
      show BinOp.apply .add .W64 (env.load 10 8 8) (BinOp.apply .mul .W64 (BinOp.apply .add .W64
        (BinOp.apply .mul .W64 (g 35) (BitVec.ofNat 64 8)) (BinOp.apply .mul .W64 (BinOp.apply .mul .W64 (g 35)
          (BitVec.ofNat 64 8)) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 8)) = _
      rw [rowOff, lq, add64]
    have e25 : gOf σR18w env 25 = vA m0 := (hkp 25 (by simp [sG])).trans hq.b1.2.1
    have e26 : gOf σR18w env 26 = xA m0 := (hkp 26 (by simp [sG])).trans hq.b1.2.2
    have hk0 : Kept m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
    have hfix := fixed_gOf (env := env) hf rfl (edgeOk2_low eR18w)
    have hqo : (qA m0, 24 * values.size) ∈ objs m0 identity values := by simp [objs]
    have hnw : (qA m0).toNat + 24 * values.size ≤ 2 ^ 64 := (hI.obj _ hqo).1
    refine .done _ ⟨_, .inr (lstep hI hS hA rfl rfl rfl rfl hm hpc (A := r18) (B := rw) (σ := σR18w) (p := 12)
      (Q' := QW [] n identity values r base m0) eR18w (by decide)
      (fresh_by hI (by omega) hk0 ksW rw_kinds fun q b len h => ?_) (fun _ => ?_) (alignC_ok hI rfl hlb)
      fun hk => ?_), k3_keep (by decide)⟩
    · have hq13 : q < 13 := by
        rw [Cut.regions_get] at h
        by_contra hc'; rw [List.getElem?_eq_none (by simp [rw, rs1, rs0]; omega)] at h; cases h
      rcases Nat.lt_or_ge q 12 with hq' | hq'
      · have := rs1_inK (k := k) (d := st'.data) hI hS (c := rw) rfl hfix hlb h23 h24 h27 e25 e26 q
          (by simp [rs1, rs0]; omega) b len h
        rwa [show ksW.getD q .frm = ks1.getD q .frm by
          simp only [ksW, List.getD_eq_getElem?_getD,
            List.getElem?_append_left (by simp [ks1, ks0]; omega : q < ks1.length)]]
      · have e12 : q = 12 := by omega
        subst e12
        rw [Cut.regions_get] at h
        simp only [rw, rs1, rs0, List.cons_append, List.nil_append, List.getElem?_cons_succ, List.getElem?_cons_zero,
          Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rw [e49]
        refine ⟨⟨_, hqo, ?_, ?_⟩, by decide⟩ <;> simp only <;> rw [toNat_add_ofNat _ _ (by omega)] <;> omega
    · intro q hq'
      simp only [rw, al1, al0, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl
      · exact al0_ok (c := rw) rfl h27 _ (List.mem_singleton_self _)
      · show gOf σR18w env 41 = (rw.envAt k _ st'.data).base 10 + BitVec.ofInt 64 0
        rw [base_rs (rs := rs1) (by rfl) (by decide), show rs1[10].1 = 25 from rfl, hkp 41 (by simp [itG]), e25,
          show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
        obtain ⟨-, -, -, hv⟩ := hq.it
        exact (hv f2).1
      · show gOf σR18w env 42 = (rw.envAt k _ st'.data).base 11 + BitVec.ofInt 64 0
        rw [base_rs (rs := rs1) (by rfl) (by decide), show rs1[11].1 = 26 from rfl, hkp 42 (by simp [itG]), e26,
          show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
        obtain ⟨-, -, -, hv⟩ := hq.it
        exact (hv f2).2
      · show BinOp.apply .add .W64 (gOf σR18w env 114) (BinOp.apply .mul .W64 (BinOp.apply .add .W64
          (BinOp.apply .mul .W64 (gOf σR18w env 35) (BitVec.ofNat 64 8)) (BinOp.apply .mul .W64
            (BinOp.apply .mul .W64 (gOf σR18w env 35) (BitVec.ofNat 64 8)) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 8)) =
          (rw.envAt k _ st'.data).base 12 + BitVec.ofInt 64 0
        rw [rowOff, add64, e114, e35, base_rs (rs := rw.rs) rfl (by decide), show rw.rs[12].1 = 49 from rfl, e49,
          show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    · obtain ⟨hd, hs⟩ := hq.mem hI (by omega) hf hk
      refine ⟨k0, j, ?_, by rw [e35, hkp 36 (by simp [itG])]; exact hlt, by rw [hkp 48 (by simp)]; exact h48,
        e114, by rw [e49, e35], fun q hq' => by cases hq'⟩
      rw [← f0]
      exact hq.keep (fun i hi => hkp i (by simp [hi])) hd hs (hq.it.congr fun i hi => hkp i (by simp [hi]))

/-- **The aliases of a cut of the row's fold**: the callees' return slot, the rows' `Vec`, the
challenge, the row. -/
theorem rw_aliases {c : Cut2} (hrs : c.rs = rw.rs) (hal : c.aliases = rw.aliases) {g : Nat → BitVec 64}
    {d : MachineData} (h27 : g 27 = g 17 - BitVec.ofNat 64 8) (h41 : g 41 = g 25) (h42 : g 42 = g 26)
    (h49 : g 49 = g 114 + BitVec.ofNat 64 (192 * (g 35).toNat)) :
    ∀ q ∈ c.aliases, q.1.eval (c.envAt k g d) = (c.envAt k g d).base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  have hc : c.rs.take rs0.length = rs0 := by rw [hrs]; rfl
  intro q hq
  rw [hal] at hq
  simp only [rw, al1, al0, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact al0_ok (c := c) hc h27 _ (List.mem_singleton_self _)
  · show g 41 = (c.envAt k g d).base 10 + BitVec.ofInt 64 0
    rw [base_rs (rs := rw.rs) (by rw [hrs]; simp) (by decide), show rw.rs[10].1 = 25 from rfl, h41,
      show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  · show g 42 = (c.envAt k g d).base 11 + BitVec.ofInt 64 0
    rw [base_rs (rs := rw.rs) (by rw [hrs]; simp) (by decide), show rw.rs[11].1 = 26 from rfl, h42,
      show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  · show BinOp.apply .add .W64 (g 114) (BinOp.apply .mul .W64 (BinOp.apply .add .W64
      (BinOp.apply .mul .W64 (g 35) (BitVec.ofNat 64 8)) (BinOp.apply .mul .W64
        (BinOp.apply .mul .W64 (g 35) (BitVec.ofNat 64 8)) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 8)) =
      (c.envAt k g d).base 12 + BitVec.ofInt 64 0
    rw [rowOff, add64, base_rs (rs := rw.rs) (by rw [hrs]; simp) (by decide), show rw.rs[12].1 = 49 from rfl, h49,
      show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]

/-- The ghosts a step of the row's fold keeps. -/
@[expose] def rwG : List Nat := sG ++ itG ++ [27, 48, 49, 114]

omit [Host] in
theorem keepG_eq : keepG = rwG ++ [18, 19, 20, 21, 22, 23, 24] := rfl

/-- **A step of the row's fold**, its facts checked. -/
theorem qw_next (hI : Inp S identity values r base n m0) (hS : 448 ≤ S) {A B : Cut2}
    {F F' : List (Nat × Closure.Fact RA)} {g : Nat → BitVec 64} {st : MachineState}
    (hArs : A.rs = rw.rs) (hBrs : B.rs = rw.rs) (hAd : A.dirty = [(0, 0, 440)]) (hBd : B.dirty = [(0, 0, 440)])
    (hBal : B.aliases = rw.aliases) (hBbd : B.bounds = alignC)
    (hA : At2 k m0 440 (Out S n m0) NoH A (fun g d => Bs S n m0 g d ∧ QW F n identity values r base m0 g d) g st)
    {Sy : SState} {st' : MachineState} (hm : Match (A.envAt k g st.data) Sy st'.data)
    (hpc : st'.pc = Host.addrOf (k + B.i)) {σ : List (Nat × Sym)} (hok : edgeOk2 σ A B 13 Sy limS = true)
    (hkeep : (rwG ++ [18, 19, 20, 21, 22, 23, 24]).all (fun j => σ.lookup j == none) = true)
    (hf : Closure.factsOk RX σ F F' (fun _ _ _ => []) = true) :
    At2 k m0 440 (Out S n m0) NoH B (fun g d => Bs S n m0 g d ∧ QW F' n identity values r base m0 g d)
      (gOf σ (A.envAt k g st.data)) st' := by
  obtain ⟨hB, k0, j, hq, hlt, h48, h114, h49, hF⟩ := hA.p
  have hf0 := hA.fixed
  have hkp : ∀ i ∈ rwG ++ [18, 19, 20, 21, 22, 23, 24], gOf σ (A.envAt k g st.data) i = g i := gOf_keepAll rfl hkeep
  have hk1 : [18, 19, 20, 21, 22, 23, 24, 27].all (fun j => σ.lookup j == none) = true := by
    simp only [List.all_eq_true] at hkeep ⊢
    intro x hx; exact hkeep x (by simp [rwG] at hx ⊢; omega)
  obtain ⟨hlb, h23, h24, h27⟩ := hB.keep (σ := σ) (env := A.envAt k g st.data) rfl (edgeOk2_low hok) hk1
  have hA0 : A.rs[0]? = some (17, 448) := by rw [hArs]; rfl
  have hB0 : B.rs[0]? = some (17, 448) := by rw [hBrs]; rfl
  have e : ∀ i ∈ rwG, gOf σ (A.envAt k g st.data) i = g i := fun i hi => hkp i (by simp [hi])
  obtain ⟨-, -, -, hv⟩ := hq.it
  obtain ⟨h41, h42⟩ := hv (by decide)
  refine lstep hI hS hA hA0 hB0 hAd hBd hm hpc hok hk1 (fresh2_none (by rw [hBrs]; decide))
    (fun _ => rw_aliases hBrs hBal h27 ?_ ?_ ?_) (by rw [hBbd]; exact alignC_ok hI (by rw [hBrs]; rfl) hlb)
    fun hk => ?_
  · rw [e 41 (by simp [rwG, itG]), e 25 (by simp [rwG, sG]), h41, hq.b1.2.1]
  · rw [e 42 (by simp [rwG, itG]), e 26 (by simp [rwG, sG]), h42, hq.b1.2.2]
  · rw [e 49 (by simp [rwG]), e 114 (by simp [rwG]), e 35 (by simp [rwG, itG]), h49, h114]
  obtain ⟨hd, hs⟩ := hq.mem hI (by omega) hf0 hk
  have e35 := e 35 (by simp [rwG, itG])
  refine ⟨k0, j, hq.keep (fun i hi => e i (List.mem_append.mpr (.inl (List.mem_append.mpr (.inl hi))))) hd hs
      (hq.it.congr fun i hi => e i (List.mem_append.mpr (.inl (List.mem_append.mpr (.inr hi))))),
    by rw [e35, e 36 (by simp [rwG, itG])]; exact hlt, by rw [e 48 (by simp [rwG])]; exact h48,
    by rw [e 114 (by simp [rwG])]; exact h114, by rw [e 49 (by simp [rwG]), e35]; exact h49, ?_⟩
  rw [e35]
  have h12 : (A.envAt k g st.data).base 12 = qA m0 + BitVec.ofNat 64 (192 * (g 35).toNat) := by
    rw [base_rs (rs := rw.rs) (by rw [hArs]; simp) (by decide)]; exact h49
  have h11 : (A.envAt k g st.data).base 11 = xA m0 := by
    rw [base_rs (rs := rw.rs) (by rw [hArs]; simp) (by decide)]; exact hq.b1.2.2
  exact Closure.factsOk_inv (rowArith_ok _ r) (by rw [factsOk_row]; exact hf) hF
    (row_loads hI hB.mem (env := A.envAt k g st.data) rfl (row_in hI (by
      obtain ⟨ν, ok, -, -⟩ := hq.it; have := (ok.front (by decide)).2.2.2.2.1; have := hq.row_left; omega)) h12 h11)

/-- **The row's loads**: to `q1`, its facts checked. -/
theorem rw_step (hp : Placed code k) (hI : Inp S identity values r base n m0) (hS : 448 ≤ S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 440 (Out S n m0) NoH rw (fun g d => Bs S n m0 g d ∧ QW [] n identity values r base m0 g d) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g',
      At2 k m0 440 (Out S n m0) NoH q1 (fun g d => Bs S n m0 g d ∧ QW Fq1 n identity values r base m0 g d) g' st' ∧
      K3 g g') st := by
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wRw ⟨trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, _, hpc⟩ => .done _ ⟨_, qw_next (A := rw) (B := q1) hI hS rfl rfl rfl rfl rfl rfl hA hm hpc eRw
    (keepG_eq ▸ kRw) fRw, k3_keep (k3_sub kRw (by decide) (by decide))⟩, trivial⟩

/-- **The first products**: to `q2`, its facts checked. -/
theorem q1_step (hp : Placed code k) (hI : Inp S identity values r base n m0) (hS : 448 ≤ S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 440 (Out S n m0) NoH q1 (fun g d => Bs S n m0 g d ∧ QW Fq1 n identity values r base m0 g d) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g',
      At2 k m0 440 (Out S n m0) NoH q2 (fun g d => Bs S n m0 g d ∧ QW Fq2 n identity values r base m0 g d) g' st' ∧
      K3 g g') st := by
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wQ1 ⟨trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, _, hpc⟩ => .done _ ⟨_, qw_next (A := q1) (B := q2) hI hS rfl rfl rfl rfl rfl rfl hA hm hpc eQ1
    (keepG_eq ▸ kQ1) fQ1, k3_keep (k3_sub kQ1 (by decide) (by decide))⟩, trivial⟩

/-- **The second products**: to `p2`, its facts checked. -/
theorem q2_step (hp : Placed code k) (hI : Inp S identity values r base n m0) (hS : 448 ≤ S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 440 (Out S n m0) NoH q2 (fun g d => Bs S n m0 g d ∧ QW Fq2 n identity values r base m0 g d) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g',
      At2 k m0 440 (Out S n m0) NoH p2 (fun g d => Bs S n m0 g d ∧ QW Fp2 n identity values r base m0 g d) g' st' ∧
      K3 g g') st := by
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wQ2 ⟨trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, _, hpc⟩ => .done _ ⟨_, qw_next (A := q2) (B := p2) hI hS rfl rfl rfl rfl rfl rfl hA hm hpc eQ2
    (keepG_eq ▸ kQ2) fQ2, k3_keep (k3_sub kQ2 (by decide) (by decide))⟩, trivial⟩

/-- **The row's four scalars**, folded: to its store. -/
theorem p2_step (hp : Placed code k) (hI : Inp S identity values r base n m0) (hS : 448 ≤ S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 440 (Out S n m0) NoH p2 (fun g d => Bs S n m0 g d ∧ QW Fp2 n identity values r base m0 g d) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g',
      At2 k m0 440 (Out S n m0) NoH FoldWindow.st (fun g d => Bs S n m0 g d ∧ QS n identity values r base m0 g d) g' st' ∧
      K3 g g') st := by
  obtain ⟨hB, k0, j, hq, hlt, h48, h114, h49, hF⟩ := hA.p
  have hf0 := hA.fixed
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wP2 ⟨trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, _, hpc⟩ => ?_, trivial⟩
  let env := p2.envAt k g st.data
  have hkeep : (rwG ++ [18, 19, 20, 21, 22, 23, 24]).all (fun j => (σE wP2.S0 FoldWindow.st []).lookup j == none) = true :=
    keepG_eq ▸ kP2
  have hkp : ∀ i ∈ rwG ++ [18, 19, 20, 21, 22, 23, 24], gOf (σE wP2.S0 FoldWindow.st []) env i = g i :=
    gOf_keepAll rfl hkeep
  have e : ∀ i ∈ rwG, gOf (σE wP2.S0 FoldWindow.st []) env i = g i := fun i hi => hkp i (by simp [hi])
  have hk1 : [18, 19, 20, 21, 22, 23, 24, 27].all (fun j => (σE wP2.S0 FoldWindow.st []).lookup j == none) = true := by
    simp only [List.all_eq_true] at hkeep ⊢
    intro x hx; exact hkeep x (by simp [rwG] at hx ⊢; omega)
  obtain ⟨hlb, h23, h24, h27⟩ := hB.keep (σ := σE wP2.S0 FoldWindow.st []) (env := env) rfl (edgeOk2_low eP2) hk1
  obtain ⟨-, -, -, hv⟩ := hq.it
  obtain ⟨h41, h42⟩ := hv (by decide)
  have h102 := kP2f
  have f102 : flag (gOf (σE wP2.S0 FoldWindow.st []) env 102) = 0 := by rw [gOf_lookup h102]; rfl
  have h12 : env.base 12 = qA m0 + BitVec.ofNat 64 (192 * (g 35).toNat) := by
    rw [base_rs (rs := rw.rs) rfl (by decide)]; exact h49
  have h11 : env.base 11 = xA m0 := by rw [base_rs (rs := rw.rs) rfl (by decide)]; exact hq.b1.2.2
  have hcur : (g 35).toNat < base + n := by
    obtain ⟨ν, ok, -, -⟩ := hq.it; have := (ok.front (by decide)).2.2.2.2.1; have := hq.row_left; omega
  have hrow := row_in hI hcur
  have hFst := Closure.factsOk_inv (rowArith_ok _ r) (by rw [factsOk_row]; exact fP2) hF
    (row_loads hI hB.mem (env := env) rfl hrow h12 h11)
  have hcov : ¬Covered identity (g 35).toNat := by
    obtain ⟨ν, ok, -, -⟩ := hq.it
    have := (ok.front (by decide)).2.2.2.2.2 _ (by have := (ok.front (by decide)).2.1; omega) hlt
    simpa using this
  refine .done _ ⟨_, lstep hI hS hA rfl rfl rfl rfl hm hpc (A := p2) (B := FoldWindow.st) eP2 hk1
    (fresh2_none (by decide)) (fun _ q hq' => ?_) (fun q hq' => by cases hq') fun hk => ?_,
    k3_keep (k3_sub kP2 (by decide) (by decide))⟩
  · simp only [FoldWindow.st, al1, al0, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
      or_false] at hq'
    rcases hq' with rfl | rfl | rfl
    · exact al0_ok (c := FoldWindow.st) rfl h27 _ (List.mem_singleton_self _)
    · show gOf _ env 41 = (FoldWindow.st.envAt k _ st'.data).base 10 + BitVec.ofInt 64 0
      rw [base_rs (rs := rs1) rfl (by decide), show rs1[10].1 = 25 from rfl, e 41 (by simp [rwG, itG]),
        e 25 (by simp [rwG, sG]), show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, h41, hq.b1.2.1]
    · show gOf _ env 42 = (FoldWindow.st.envAt k _ st'.data).base 11 + BitVec.ofInt 64 0
      rw [base_rs (rs := rs1) rfl (by decide), show rs1[11].1 = 26 from rfl, e 42 (by simp [rwG, itG]),
        e 26 (by simp [rwG, sG]), show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, h42, hq.b1.2.2]
  · obtain ⟨hd, hs⟩ := hq.mem hI (by omega) hf0 hk
    have e35 := e 35 (by simp [rwG, itG])
    refine ⟨k0, j, ?_, by rw [f102]; decide, by rw [e35, e 36 (by simp [rwG, itG])]; exact hlt,
      by rw [e 48 (by simp [rwG])]; exact h48, fun c hc m hm => ?_⟩
    · rw [f102]
      exact hq.keep (fun i hi => e i (List.mem_append.mpr (.inl (List.mem_append.mpr (.inl hi))))) hd hs
        (hq.it.congr fun i hi => e i (List.mem_append.mpr (.inl (List.mem_append.mpr (.inr hi)))))
    · rw [fst_vals hFst hc hm, e35]
      simp only [rowOut, LayerState.foldRow, decide_eq_false hcov, Bool.false_eq_true, ite_false]
      congr 1
      simp only [Array.toList_ofFn, List.getD_eq_getElem?_getD, List.getElem?_ofFn, rowX]
      match c, hc with
      | 0, _ | 1, _ | 2, _ | 3, _ => simp [Nat.add_assoc]

omit [Host] in
/-- A half's scalars left: four or eight. -/
theorem QH.four {k0 j fl : Nat} {g : Nat → BitVec 64} {d : MachineData}
    (h : QH n identity values r base m0 k0 j fl g d) : 4 ≤ (g 45).toNat := by
  have := h.left; have := h.more; have := h.sl.sz; omega

/-- **The row's store**: its four scalars at the frame's 296; a half too short is not reached. -/
theorem st_step (hp : Placed code k) (hI : Inp S identity values r base n m0) (hS : 448 ≤ S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 440 (Out S n m0) NoH FoldWindow.st (fun g d => Bs S n m0 g d ∧ QS n identity values r base m0 g d) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g',
      At2 k m0 440 (Out S n m0) NoH st2 (fun g d => Bs S n m0 g d ∧ QS n identity values r base m0 g d) g' st' ∧
      K3 g g') st := by
  obtain ⟨hB, k0, j, hq, f2, hlt, h48, hv⟩ := hA.p
  have hf0 := hA.fixed
  have h4 := hq.four
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wSt ⟨rfl, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · have c1 := hc.1
    change (CmpOp.apply .ult .W64 (g 45) (BitVec.ofNat 64 3) || CmpOp.apply .eq .W64 (g 45) (BitVec.ofNat 64 3)) = true at c1
    rw [le64] at c1
    simp only [decide_eq_true_eq] at c1
    exact absurd c1 (by show ¬ _ ≤ 3; omega)
  · let env := FoldWindow.st.envAt k g st.data
    have hk1 : [18, 19, 20, 21, 22, 23, 24, 27].all (fun j => σSt.lookup j == none) = true := by decide
    obtain ⟨-, -, -, h27⟩ := hB.keep (σ := σSt) (env := env) rfl (edgeOk2_low eSt) hk1
    have e : ∀ i, gOf σSt env i = g i := fun i => gOf_keep rfl
    obtain ⟨-, -, -, hvx⟩ := hq.it
    obtain ⟨h41, h42⟩ := hvx f2
    refine .done _ ⟨_, lstep hI hS hA rfl rfl rfl rfl hm hpc (A := FoldWindow.st) (B := st2) eSt hk1
      (fresh2_none (by decide)) (fun _ q hq' => ?_) (fun q hq' => by cases hq') fun hk => ?_,
      k3_keep (by decide)⟩
    · simp only [st2, al1, al0, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl
      · exact al0_ok (c := st2) rfl h27 _ (List.mem_singleton_self _)
      · show gOf σSt env 41 = (st2.envAt k _ st'.data).base 10 + BitVec.ofInt 64 0
        rw [base_rs (rs := rs1) rfl (by decide), show rs1[10].1 = 25 from rfl, e, e,
          show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, h41, hq.b1.2.1]
      · show gOf σSt env 42 = (st2.envAt k _ st'.data).base 11 + BitVec.ofInt 64 0
        rw [base_rs (rs := rs1) rfl (by decide), show rs1[11].1 = 26 from rfl, e, e,
          show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, h42, hq.b1.2.2]
    · obtain ⟨hd, hs⟩ := hq.mem hI (by omega) hf0 hk
      have hg : gOf σSt env = g := funext e
      rw [hg]
      exact ⟨k0, j, hq.keep (fun i _ => rfl) hd hs hq.it, f2, hlt, h48, hv⟩

end

end

end ProverAsm.Bus.X64.FoldWindow
