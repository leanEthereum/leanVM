module

public import ProverAsm.Bus.X64.LayoutOf.Body.Rules
public import ProverAsm.Bus.X64.LayoutOf.Body.CutsA
public import ProverAsm.Bus.X64.LayoutOf.Body.Heights
public import ProverAsm.Contract.Commit.MerklePre
public import ProverAsm.Commit.X64.Arith
public import ProverX64V3Clmul.Shim.Drop.Env
import ProverAsm.Heavy

/-!
# `layout_of`'s body: the prologue and the tables' heights

`heights_run`: from the entry to the first framework block's coordinates (directive 90). The six heights are in the
frame as `taus`, and the heights' own buffer is a closed block. The run ends early only at a failed allocation.
-/

namespace ProverAsm.Bus.X64.LayoutOf.Body

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Witness.LayoutLayoutOf
open ProverAsm.Runtime ProverAsm.Contract.Bus.Callees ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Model.Layout (tableLogHeightsRs)
open LeanVM (log2Ceil bitLength)

set_option Elab.async false

@[expose] public section

/-- `table_log_heights` of the row counts. -/
def heightsOf (rows : Vector Nat 6) : List Nat := tableLogHeightsRs rows.toList

/-- A pointer that is null or aligned. -/
def AlM (j : Nat) (g : Nat → BitVec 64) : Prop := g j ≠ 0 → Al8 (g j)

/-- The four row counts less one. -/
def P26 (rows : Vector Nat 6) (g : Nat → BitVec 64) (_ : DataMem) : Prop :=
  ∀ j (h : j < 4), (g (50 + j)).toNat = rows[j] - 1

/-- Their leading zeros. -/
def P48 (rows : Vector Nat 6) (g : Nat → BitVec 64) (_ : DataMem) : Prop :=
  ∀ j (h : j < 4), (g (58 + j) + g (54 + j)).toNat = lz 64 (rows[j] - 1)

/-- `taus`. -/
def Taus (rows : Vector Nat 6) (g : Nat → BitVec 64) : Prop := ∀ j < 6, (g (70 + j)).toNat = (heightsOf rows).getD j 0

end

/-! ## The arithmetic -/

public section

theorem readV28 : ({ a26.S with vregs := [] } : SState).readV (w := .W256) op28 =
    some [.lit 0x0f0f0f0f0f0f0f0f, .lit 0x0f0f0f0f0f0f0f0f, .lit 0x0f0f0f0f0f0f0f0f, .lit 0x0f0f0f0f0f0f0f0f] := by
  decide +kernel

theorem xor_top {n : Nat} (h : n < 2 ^ 63) : n ^^^ 2 ^ 63 = n + 2 ^ 63 := by
  refine Nat.eq_of_testBit_eq fun i ↦ ?_
  rw [Nat.testBit_xor, Nat.testBit_two_pow, Nat.add_comm n]
  rcases Nat.lt_trichotomy i 63 with hi | rfl | hi
  · rw [Nat.testBit_two_pow_add_gt hi, decide_eq_false (by omega), Bool.xor_false]
  · rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow h, decide_eq_true rfl]
    rfl
  · have h1 : 2 ^ 64 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) hi
    rw [Nat.testBit_lt_two_pow (show 2 ^ 63 + n < 2 ^ i by omega), Nat.testBit_lt_two_pow (show n < 2 ^ i by omega),
      decide_eq_false (by omega), Bool.xor_false]

/-- A row count less one, as the vector code computes it. -/
theorem sub_vec' {n : Nat} (h : n < 2 ^ 63) {T M : BitVec 64} (hT : T.toNat = 2 ^ 63) (hM : M.toNat = 2 ^ 64 - 1) :
    (BinOp.apply .and .W64 (if CmpOp.apply .ult .W64 (BitVec.ofNat 64 1)
    (BinOp.apply .add .W64 (BinOp.apply .xor .W64 (BitVec.ofNat 64 n) T) T) then M else BitVec.ofNat 64 0)
    (BinOp.apply .add .W64 (BitVec.ofNat 64 n) M)).toNat = n - 1 := by
  have hn : (BitVec.ofNat 64 n).toNat = n := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have h1' : (BitVec.ofNat 64 1).toNat = 1 := rfl
  have hx : BinOp.apply .add .W64 (BinOp.apply .xor .W64 (BitVec.ofNat 64 n) T) T = BitVec.ofNat 64 n := by
    apply BitVec.eq_of_toNat_eq
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_add, BitVec.toNat_xor, hn, hT]
    rw [xor_top h]
    omega
  rw [hx]
  by_cases h1 : 1 < n
  · have hc : CmpOp.apply .ult .W64 (BitVec.ofNat 64 1) (BitVec.ofNat 64 n) = true := by
      rw [ProverAsm.Commit.X64.ult_toNat, decide_eq_true_eq, hn, h1']
      exact h1
    rw [hc, ite_eq_left rfl]
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_and, BitVec.toNat_add, hn, hM]
    rw [Nat.and_comm, Nat.and_two_pow_sub_one_eq_mod]
    omega
  · have hc : CmpOp.apply .ult .W64 (BitVec.ofNat 64 1) (BitVec.ofNat 64 n) = false := by
      rw [ProverAsm.Commit.X64.ult_toNat, decide_eq_false_iff_not, hn, h1']
      exact h1
    rw [hc, ite_eq_right (by decide)]
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_and, BitVec.toNat_ofNat, Nat.zero_mod, Nat.zero_and]
    omega

theorem toNat_lit {n : Nat} (h : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

/-- `lzcnt` counts the leading zeros. -/
theorem clz_lz (x : BitVec 64) : x.clz.toNat = lz 64 x.toNat := by
  unfold lz bitLength
  by_cases hx : x = 0
  · subst hx
    rfl
  · have hx0 : x.toNat ≠ 0 := fun h ↦ hx (BitVec.eq_of_toNat_eq h)
    have h1 := BitVec.two_pow_sub_clz_le_toNat_of_ne_zero (by decide) hx
    have h2 := BitVec.toNat_lt_two_pow_sub_clz (x := x)
    have hlt : x.clz.toNat < 64 := (BitVec.clz_lt_iff_ne_zero (x := x)).mpr hx
    have hl : Nat.log2 x.toNat = 63 - x.clz.toNat := by
      apply Nat.le_antisymm
      · have := (Nat.log2_lt hx0).mpr (show x.toNat < 2 ^ (64 - x.clz.toNat) from h2)
        omega
      · exact (Nat.le_log2 hx0).mpr h1
    rw [ite_eq_right hx0, hl]
    omega

theorem len64 {n : Nat} (h : n < 2 ^ 64) : 64 - lz 64 (n - 1) = log2Ceil n := by
  have := bitLength_le (show n - 1 < 2 ^ 64 by omega)
  unfold lz log2Ceil
  omega

/-- `64 - lzcnt(n - 1)`, saturated at `n = 0`. -/
theorem len_scalar {n : Nat} (h : n < 2 ^ 64) : (BinOp.apply .sub .W64 (BitVec.ofNat 64 64) (UnOp.apply .clz .W64
    (if CmpOp.apply .ult .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 1) then BitVec.ofNat 64 0
      else BinOp.apply .sub .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 1)))).toNat = log2Ceil n := by
  have hv : (if CmpOp.apply .ult .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 1) then BitVec.ofNat 64 0
      else BinOp.apply .sub .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 1)) = BitVec.ofNat 64 (n - 1) := by
    apply BitVec.eq_of_toNat_eq
    by_cases h0 : n = 0
    · subst h0
      rfl
    · have hc : CmpOp.apply .ult .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 1) = false := by
        rw [ProverAsm.Commit.X64.ult_toNat, decide_eq_false_iff_not, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
        omega
      rw [hc, ite_eq_right (by decide)]
      simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_sub, BitVec.toNat_ofNat]
      omega
  have hz : (UnOp.apply .clz .W64 (BitVec.ofNat 64 (n - 1))).toNat = lz 64 (n - 1) := by
    simp only [UnOp.apply, low_W64, ext_W64]
    rw [clz_lz, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hle : lz 64 (n - 1) ≤ 64 := Nat.sub_le _ _
  rw [hv, ProverAsm.Commit.X64.sub_toNat (by rw [hz]; exact hle), hz]
  exact len64 h

/-- The model's heights. -/
theorem heights_getD (rows : Vector Nat 6) : (heightsOf rows).getD 0 0 = log2Ceil rows[0] ∧
    (heightsOf rows).getD 1 0 = log2Ceil rows[1] ∧ (heightsOf rows).getD 2 0 = log2Ceil rows[2] ∧
    (heightsOf rows).getD 3 0 = log2Ceil rows[3] ∧ (heightsOf rows).getD 4 0 = log2Ceil rows[4] ∧
    (heightsOf rows).getD 5 0 = max (log2Ceil rows[5]) 9 := by
  obtain ⟨⟨l⟩, hl⟩ := rows
  match l, hl with
  | [a, b, c, d, e, f], _ =>
    simp [heightsOf, tableLogHeightsRs, LeanVM.Protocol.Verifier.tableLogFloors,
      LeanVM.Protocol.Verifier.keccakMinStepsLog]

end

/-! ## The run -/

public section

variable [Host] {k : Nat} {rt : Runtime} {S Sr lb lm : Nat} {σ0 : RtState} {rows : Vector Nat 6} {m0 : MachineData}

/-- A row count, loaded. -/
theorem AtB.loadRow {nb : Nat} {A : Cut2} {bx : (Nat → BitVec 64) → List Blk} {P : (Nat → BitVec 64) → DataMem → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (C : Ctx rt S σ0 lb lm rows m0) (hA : AtB k nb rt S σ0 m0 A bx P g st)
    (h2 : A.rs[2]? = some (2, 48)) {i : Nat} (hi : i < 6) :
    (A.envAt k g st.data).load 2 (8 * i) 8 = BitVec.ofNat 64 rows[i] := by
  have hb : (A.regions g)[2]? = some (reg m0 .rcx, 48) := by
    rw [Cut.regions_get, h2]
    exact congrArg (fun x ↦ some (x, 48)) (hA.fixed.regs .rcx)
  rw [ProverX64V3Clmul.Shim.Drop.loadW, Env.base_eq (env := A.envAt k g st.data) hb]
  exact congrArg _ (ProverAsm.Contract.Commit.Merkle.wordOf_of_usizeAt (hA.rowsAt C i hi))

theorem Ctx.row_lt (C : Ctx rt S σ0 lb lm rows m0) {i : Nat} (hi : i < 6) : rows[i] ≤ 2 ^ 30 :=
  C.pre.1.2.2.2.2.2.2.2.2.1 i hi

/-- To the first `malloc`'s return. -/
theorem stepE (hp : Placed code k) (C : Ctx rt S σ0 lb lm rows m0) (hmal : MallocSpec rt Sr) (hSr : Sr + fsz ≤ S) :
    Eventually (step1 Host.exe) (fun st ↦ ∃ g, AtB k 13 rt S σ0 m0 a14 (fun g ↦ mal (g 40) 48 ++ [])
      (fun g _ ↦ AlM 40 g) g st) ⟨m0, Host.addrOf k⟩ := by
  have hA := C.atEntry (k := k) (cs := csA) (als := alsA) (bx := fun _ ↦ []) (P := fun _ _ ↦ True) csA_ok 14
    (fun _ ↦ trivial) rfl
  refine At2.walk hp hA (cuts := [16, 26, 48, 90]) (jt := jumpTable code) wE ⟨rfl, trivial⟩
    ⟨fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  exact AtB.alloc (B := a14) (bx' := fun _ ↦ []) (P' := fun g _ ↦ AlM 40 g) C hA hm hpc hmal hSr okE ckE rE (by decide)
    (by decide) (fun _ ↦ .rfl) (fun _ _ h ↦ nomatch h) fun _ _ hal _ ↦ hal

/-- The test of its result. -/
theorem step14 (hp : Placed code k) (C : Ctx rt S σ0 lb lm rows m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtB k 13 rt S σ0 m0 a14 (fun g ↦ mal (g 40) 48 ++ []) (fun g _ ↦ AlM 40 g) g st) :
    Eventually (step1 Host.exe) (fun st ↦ AllocStop st ∨ ∃ g, AtB k 13 rt S σ0 m0 a16 (fun _ ↦ [])
        (fun _ _ ↦ True) g st)
      st := by
  refine At2.walk hp hA (cuts := [16, 26, 48, 90]) (jt := jumpTable code) w14 ⟨rfl, trivial, trivial⟩
    ⟨fun st1 ⟨hm, _, hpc⟩ ↦ .done _ (.inl (allocStop_of hm hpc (.inr ⟨rfl, r14⟩))),
      fun st1 ⟨hm, hc, hpc⟩ ↦ .done _ (.inr ⟨_, AtB.edge (B := a16) (σs := []) C hA hm hpc ok14 ck14 fun σ H ↦ ?_⟩),
          trivial⟩
  have hne : g 40 ≠ 0 := fun h ↦ Bool.noConfusion ((null_test (.var 40) hc.1).mp h)
  refine H.move ?_ fun _ _ ↦ trivial
  show [(g 40, 48)].Perm (mal (g 40) 48 ++ [] ++ [])
  rw [mal_ne hne]
  exact .rfl

/-- The four row counts less one, in `ymm0`. -/
theorem step16 (hp : Placed code k) (C : Ctx rt S σ0 lb lm rows m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtB k 13 rt S σ0 m0 a16 (fun _ ↦ []) (fun _ _ ↦ True) g st) :
    Eventually (step1 Host.exe) (fun st ↦ ∃ g, AtB k 13 rt S σ0 m0 a26 (fun _ ↦ []) (P26 rows) g st) st := by
  refine At2.walk hp hA (cuts := [16, 26, 48, 90]) (jt := jumpTable code) w16 ⟨trivial, trivial⟩
    ⟨fun st1 ⟨hm, _, hpc⟩ ↦ .done _ ⟨_, AtB.edge (B := a26) (σs := σ16) C hA hm hpc ok16 ck16 fun σ H ↦
      H.move .rfl fun _ _ j hj ↦ ?_⟩, trivial⟩
  have hl := AtB.loadRow C hA rfl (show j < 6 by omega)
  have hr := C.row_lt (show j < 6 by omega)
  have hv : ∀ o, (A : Env) → A.load 2 o 8 = BitVec.ofNat 64 rows[j] → ((subE o).eval A).toNat = rows[j] - 1 :=
    fun o A h ↦ by
      simp only [subE, Sym.eval, SBool.eval, h]
      exact sub_vec' (by omega) (toNat_lit (by decide)) (toNat_lit (by decide))
  have hj' : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases hj' with rfl | rfl | rfl | rfl <;> exact hv _ _ hl

/-- The leading zeros. -/
theorem step26 (hp : Placed code k) (C : Ctx rt S σ0 lb lm rows m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtB k 13 rt S σ0 m0 a26 (fun _ ↦ []) (P26 rows) g st) :
    Eventually (step1 Host.exe) (fun st ↦ ∃ g, AtB k 13 rt S σ0 m0 a48 (fun _ ↦ []) (P48 rows) g st) st := by
  obtain ⟨s, pc⟩ := st
  obtain rfl : pc = Host.addrOf (k + 26) := hA.pc
  have hT : s.zmms.get (w := .W256) (.ymm .mm1) = nibT := nibT_of (hA.m.getV (w := .W256) (r := .ymm .mm1) rfl)
  have hx := hA.m.getV (w := .W256) (r := .ymm .mm0) rfl
  obtain ⟨σ, H⟩ := hA.p
  have hP : P26 rows g s.dmem := H.box _ fun _ _ ↦ rfl
  refine (vec_run hp hA.wf hA.m readV28 rfl hT).mono fun st h ↦ ?_
  obtain ⟨z, rfl, h0, h1⟩ := h
  -- the vector registers forgotten
  have hB : AtB k 13 rt S σ0 m0 b48 (fun _ ↦ []) (P26 rows) (gOf [] (a26.envAt k g s))
      ⟨{ s with zmms := z }, Host.addrOf (k + 48)⟩ :=
    AtB.edge (B := b48) (σs := []) (st' := ⟨{ s with zmms := z }, Host.addrOf (k + 48)⟩) C hA (match_zmms hA.m z) rfl
      ok26 ck26 fun σ H ↦ H.move .rfl fun _ _ ↦ hP
  -- their lanes named
  have hm2 := ((hB.m.withVReg .mm0 (vecOk_vreg .mm0)).withVReg .mm1 (vecOk_vreg .mm1))
  refine ⟨_, AtB.edge (B := a48) (σs := σvec) C hB hm2 rfl okV ckV fun σ H ↦ H.move .rfl fun _ _ j hj ↦ ?_⟩
  have hq := quad_lz (s.zmms.get (w := .W256) (.ymm .mm0)) j hj
  have hl : lane64 (s.zmms.get (w := .W256) (.ymm .mm0)) j = g (50 + j) := by
    refine (hx j (show 64 * j < 256 by omega)).trans ?_
    have hj' : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases hj' with rfl | rfl | rfl | rfl <;> rfl
  have ht : ∀ r, lane64 (z.get (w := .W256) (.ymm r)) j = lane64 (z.get512 r) j := fun r ↦ by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    show ((z.get512 r).extractLsb' 0 256 |> (lane64 · j)).getLsbD i = _
    simp only [getLsbD_lane64, BitVec.getLsbD_extractLsb', show 64 * j + i < 256 by omega, decide_true, Bool.true_and,
      Nat.zero_add]
  rw [hl, hP j hj, ← h0, ← h1, ht, ht] at hq
  refine Eq.trans (congrArg BitVec.toNat ?_) hq
  have hj' : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases hj' with rfl | rfl | rfl | rfl <;> rfl

/-- `taus`, and the second `malloc`. -/
theorem step48 (hp : Placed code k) (C : Ctx rt S σ0 lb lm rows m0) (hmal : MallocSpec rt Sr) (hSr : Sr + fsz ≤ S)
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtB k 13 rt S σ0 m0 a48 (fun _ ↦ []) (P48 rows) g st) :
    Eventually (step1 Host.exe) (fun st ↦ ∃ g, AtB k 13 rt S σ0 m0 a88 (fun g ↦ mal (g 41) 96 ++ [])
      (fun g _ ↦ AlM 41 g ∧ g 42 = g 40 ∧ Taus rows g) g st) st := by
  refine At2.walk hp hA (cuts := [16, 26, 48, 90]) (jt := jumpTable code) w48 ⟨rfl, trivial⟩
    ⟨fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  obtain ⟨σ, H⟩ := hA.p
  have hP : P48 rows g st.data.dmem := H.box _ fun _ _ ↦ rfl
  refine AtB.alloc (B := a88) (σs := σ48) (bx' := fun _ ↦ [])
      (P' := fun g _ ↦ AlM 41 g ∧ g 42 = g 40 ∧ Taus rows g) C hA hm
    hpc hmal hSr ok48 ck48 r48 (by decide) (by decide) (fun _ ↦ .rfl) (fun _ _ h ↦ nomatch h) fun d2 _ hal _ ↦
      ⟨hal, ?_, fun j hj ↦ ?_⟩
  · show (a48.envAt k g st.data).base 13 + BitVec.ofInt 64 0 = g 40
    rw [Env.base_eq (env := a48.envAt k g st.data) (b := g 40) (n := 48) rfl]
    exact BitVec.add_zero _
  · obtain ⟨e0, e1, e2, e3, e4, e5⟩ := heights_getD rows
    have h4 := AtB.loadRow C hA rfl (show 4 < 6 by decide)
    have h5 := AtB.loadRow C hA rfl (show 5 < 6 by decide)
    have hv : ∀ i (hi : i < 4), ((tauE i).eval (a48.envAt k g st.data)).toNat = log2Ceil rows[i] := fun i hi ↦ by
      have h := hP i hi
      have hr := C.row_lt (show i < 6 by omega)
      have hs : (BinOp.apply .add .W64 (g (58 + i)) (g (54 + i))).toNat = lz 64 (rows[i] - 1) := by
        simp only [BinOp.apply, low_W64, ext_W64]
        exact h
      show (BinOp.apply .sub .W64 (BitVec.ofNat 64 64) (BinOp.apply .add .W64 (g (58 + i)) (g (54 + i)))).toNat = _
      rw [ProverAsm.Commit.X64.sub_toNat (by rw [hs]; exact Nat.sub_le _ _), hs]
      exact len64 (by omega)
    have hs : ∀ o (n : Nat), n ≤ 2 ^ 30 → (a48.envAt k g st.data).load 2 o 8 = BitVec.ofNat 64 n →
        ((lenE o).eval (a48.envAt k g st.data)).toNat = log2Ceil n := fun o n hn h ↦ by
      simp only [lenE, Sym.eval, SBool.eval, h]
      exact len_scalar (by omega)
    have hj' : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
    rcases hj' with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (hv 0 (by decide)).trans e0.symm
    · exact (hv 1 (by decide)).trans e1.symm
    · exact (hv 2 (by decide)).trans e2.symm
    · exact (hv 3 (by decide)).trans e3.symm
    · exact (hs 32 _ (C.row_lt (show 4 < 6 by decide)) h4).trans e4.symm
    · have h := hs 40 _ (C.row_lt (show 5 < 6 by decide)) h5
      refine Eq.trans ?_ e5.symm
      show (if (!CmpOp.apply .ult .W64 ((lenE 40).eval (a48.envAt k g st.data)) (BitVec.ofNat 64 10)) then
        (lenE 40).eval (a48.envAt k g st.data) else BitVec.ofNat 64 9).toNat = _
      rw [ProverAsm.Commit.X64.ult_toNat, h]
      by_cases hc : log2Ceil rows[5] < 10
      · rw [ite_eq_right (by simpa using hc)]
        show 9 = _
        omega
      · rw [ite_eq_left (by simpa using hc), h]
        omega

/-- The test of its result; the heights' buffer is closed. -/
theorem step88 (hp : Placed code k) (C : Ctx rt S σ0 lb lm rows m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtB k 13 rt S σ0 m0 a88 (fun g ↦ mal (g 41) 96 ++ []) (fun g _ ↦ AlM 41 g ∧ g 42 = g 40 ∧ Taus rows g) g st) :
    Eventually (step1 Host.exe) (fun st ↦ AllocStop st ∨ ∃ g, AtB k 13 rt S σ0 m0 a90 (fun g ↦ [(g 42, 48)])
      (fun g _ ↦ Al8 (g 41) ∧ Taus rows g) g st) st := by
  refine At2.walk hp hA (cuts := [16, 26, 48, 90]) (jt := jumpTable code) w88 ⟨rfl, trivial, trivial⟩
    ⟨fun st1 ⟨hm, _, hpc⟩ ↦ .done _ (.inl (allocStop_of hm hpc (.inl rfl))),
      fun st1 ⟨hm, hc, hpc⟩ ↦ .done _ (.inr ⟨_, AtB.edge (B := a90) (σs := []) C hA hm hpc ok88 ck88 fun σ H ↦ ?_⟩),
          trivial⟩
  have hne : g 41 ≠ 0 := fun h ↦ Bool.noConfusion ((null_test (.var 41) hc.1).mp h)
  obtain ⟨h1, h2, h3⟩ := H.box _ fun _ _ ↦ rfl
  refine H.move ?_ fun _ _ ↦ ⟨h1 hne, h3⟩
  show ([(g 42, 48)] ++ [(g 41, 96)]).Perm (mal (g 41) 96 ++ [] ++ [(g 40, 48)])
  rw [mal_ne hne, h2]
  exact .swap _ _ _

/-- **The prologue and the tables' heights.** -/
theorem heights_run (hp : Placed code k) (C : Ctx rt S σ0 lb lm rows m0) (hmal : MallocSpec rt Sr)
    (hSr : Sr + fsz ≤ S) :
    Eventually (step1 Host.exe) (fun st ↦ AllocStop st ∨ ∃ g, AtB k 13 rt S σ0 m0 a90 (fun g ↦ [(g 42, 48)])
      (fun g _ ↦ Al8 (g 41) ∧ Taus rows g) g st) ⟨m0, Host.addrOf k⟩ := by
  refine Eventually.bind (stepE hp C hmal hSr) fun st ⟨g, hA⟩ ↦ ?_
  refine Eventually.bind (step14 hp C hA) fun st h ↦ h.elim (fun h ↦ .done _ (.inl h)) fun ⟨g, hA⟩ ↦ ?_
  refine Eventually.bind (step16 hp C hA) fun st ⟨g, hA⟩ ↦ ?_
  refine Eventually.bind (step26 hp C hA) fun st ⟨g, hA⟩ ↦ ?_
  refine Eventually.bind (step48 hp C hmal hSr hA) fun st ⟨g, hA⟩ ↦ ?_
  exact step88 hp C hA

end

#guard_axioms heights_run

end ProverAsm.Bus.X64.LayoutOf.Body
