module

public import ProverX64V3Clmul.Pool.FillEq.VecExec
public import ProverX64V3Clmul.Pool.GPowers.Seed
public import ProverAsm.Lanes.Basic

/-!
# The trampoline's vector moves (x86-64)

`const_spec`, `row_spec` and `vz_spec`: `b1`'s load of the constant, `b20`'s row registers and
`b24`'s `vzeroupper` meet `ConstSpec`, `RowSpec` and `VzSpec`, on the trampoline placed in a host
whose every step keeps the direction flag (`DfKept`). Each runs its block in the symbolic executor
(`VecExec.lean`); a vector register's YMM value is fixed by its four low lanes (`ymm_of_lanes`),
and a word's qwords are its 64-bit digits (`wordOf_qword`).
-/

namespace ProverX64V3Clmul.Pool.FillEq

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Pool ProverX64V3Clmul.Pool.Closure0Closure02
open ProverAsm.Runtime (WordAt wordOf addrOf fillConst fillConstWord)
open ProverX64V3Clmul.Pool.GPowers (wordOf_add wordOf_lt reg_of_keepsAll)

public section

/-! ## Lanes and words -/

/-- Lane `j < 4` of a YMM register is lane `j` of its ZMM register. -/
theorem lane_ymm (z : RegZmms) (r : RegMm) {j : Nat} (hj : j < 4) :
    (z.get (.ymm r)).lane 64 j = lane64 (z.get512 r) j := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [RegZmms.get, AvxReg.base, AvxWidth.bits, BitVec.take, BitVec.lane, lane64,
    BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
  simp only [show 64 * j + i < 256 by omega, decide_true, Bool.true_and, Nat.zero_add]

/-- A YMM register's value is fixed by its four low 64-bit lanes. -/
theorem ymm_of_lanes {z : RegZmms} {r : RegMm} {x : BitVec 256}
    (h : ∀ j < 4, lane64 (z.get512 r) j = x.lane 64 j) : z.get (.ymm r) = x :=
  ProverAsm.Lanes.eq_of_lane_eq 64 4 fun j hj ↦ (lane_ymm z r hj).trans (h j hj)

/-- Qword `j` of `pack2 c`: `c 0`, `0`, `c 1`, `0`. -/
theorem lane_pack2' (c : Fin 2 → BitVec 64) {j : Nat} (hj : j < 4) :
    (ProverAsm.FieldE.pack2 c).lane 64 j =
      if j = 0 then c 0 else if j = 2 then c 1 else 0#64 := by
  rw [ProverAsm.FieldE.pack2, ProverAsm.Lanes.lane_ofLanes .W256 .W64 _ _ j (by show j < 4; omega)]

/-- `pack2` of a constant limb commutes with `xor`. -/
theorem pack2_xor (u v : BitVec 64) : ProverAsm.FieldE.pack2 (fun _ ↦ u ^^^ v) =
    ProverAsm.FieldE.pack2 (fun _ ↦ u) ^^^ ProverAsm.FieldE.pack2 (fun _ ↦ v) :=
  ProverAsm.Lanes.eq_of_lane_eq 64 4 fun j hj ↦ by
    simp only [← lane64_eq_lane, lane64_xor]
    simp only [lane64_eq_lane, lane_pack2' _ hj]
    interval_cases j <;> simp

/-- Qword `j` of a word of `8 n` bytes is its `j`th 64-bit digit. -/
theorem wordOf_qword (d : DataMem) :
    ∀ (j n : Nat) (a : BitVec 64), j < n →
      wordOf d (a + BitVec.ofNat 64 (8 * j)) 8 = wordOf d a (8 * n) / 2 ^ (64 * j) % 2 ^ 64
  | _, 0, _, h => absurd h (Nat.not_lt_zero _)
  | 0, n + 1, a, _ => by
    have hlo := wordOf_lt d a 8
    rw [show (256 : Nat) ^ 8 = 2 ^ 64 by norm_num] at hlo
    rw [Nat.mul_zero, Nat.pow_zero, Nat.div_one, BitVec.add_zero,
      show 8 * (n + 1) = 8 + 8 * n by ring, wordOf_add, show (256 : Nat) ^ 8 = 2 ^ 64 by norm_num,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlo]
  | j + 1, n + 1, a, h => by
    have ih := wordOf_qword d j n (a + BitVec.ofNat 64 8) (by omega)
    have hlo := wordOf_lt d a 8
    rw [show (256 : Nat) ^ 8 = 2 ^ 64 by norm_num] at hlo
    rw [show 8 * (n + 1) = 8 + 8 * n by ring, wordOf_add,
      show (256 : Nat) ^ 8 = 2 ^ 64 by norm_num,
      show a + BitVec.ofNat 64 (8 * (j + 1)) = a + BitVec.ofNat 64 8 + BitVec.ofNat 64 (8 * j) by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; ring,
      ih, show 64 * (j + 1) = 64 + 64 * j by ring, Nat.pow_add, ← Nat.div_div_eq_div_mul,
      Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hlo, Nat.zero_add]

/-- Lane `j` of a 64-bit-digit word. -/
theorem lane_extract {n : Nat} (x : BitVec n) (j : Nat) :
    x.extractLsb' (64 * j) 64 = BitVec.ofNat 64 (x.toNat / 2 ^ (64 * j) % 2 ^ 64) := by
  unfold BitVec.extractLsb'
  rw [Nat.shiftRight_eq_div_pow]
  apply BitVec.eq_of_toNat_eq
  simp

variable [Host] {k : Nat}

theorem infix_code (hp : Placed Closure0Closure02.code k) {b : List Directive} {j : Nat}
    (hb : b.IsInfixAt Closure0Closure02.code j) (hne : b ≠ []) : b.IsInfixAt Host.prog (k + j) :=
  hb.trans hp.1 hne

/-! ## `b1`'s load of the constant -/

/-- **`b1`'s load of the constant.** -/
theorem const_spec (hp : Placed Closure0Closure02.code k) (hdk : DfKept) : ConstSpec k := by
  intro st hpc hw hca
  refine (Eventually.dfKept hdk (Q := fun st' ↦ st'.pc = Host.addrOf (k + b1Offset + 3) ∧
    (∀ r, reg st'.data r = reg st.data r) ∧ st'.data.dmem = st.data.dmem ∧
    st'.data.zmms.get (.ymm .mm0) = gSpill) ?_).mono fun st' ⟨⟨h1, h2, h3, h4⟩, hdf⟩ ↦
      ⟨h1, h2, h3, hdf, h4⟩
  let env : Env := { Env.ofMachine st.data [(addrOf fillConst, 32)] with roRegions := [0] }
  have hb0 : env.base 0 = addrOf fillConst := rfl
  have hnw : (addrOf fillConst).toNat + 32 ≤ 2 ^ 64 := by
    have := (addrOf fillConst).isLt
    omega
  have hwf : env.WFRo := by
    refine Env.wf_of_ro (env := env) ⟨⟨hw.1, hnw⟩, trivial⟩ ?_
    intro r r' b b' n n' hr _ h1 _
    have : r < 1 := (List.getElem?_eq_some_iff.mp h1).1
    exact absurd (show r ∈ [0] by simp; omega) hr
  have hm : Match env constS st.data := by
    refine match_ofMachine_ro ⟨rfl, trivial⟩ trivial ⟨rfl, trivial⟩ ⟨?_, trivial⟩ trivial
    show ((BinOp.apply .and .W64 (env.base 0 + BitVec.ofInt 64 0) (BitVec.ofNat 64 31))).toNat < 1
    simp only [BinOp.apply, low_W64, ext_W64, hb0, BitVec.toNat_and, BitVec.toNat_add,
      BitVec.toNat_ofNat]
    rw [show (31 : Nat) % 2 ^ 64 = 2 ^ 5 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    simp
    omega
  have hk : (slice b1 2 1).IsInfixAt Host.prog (k + b1Offset + 2) := by
    rw [Nat.add_assoc]
    exact infix_code hp (b1_in_code.slice' 2 1 (by decide)) (by decide)
  refine exec_at_ro hk c1.run hwf (fun _ h ↦ by rw [c1_out.1] at h; cases h) hpc hm
    fun st' hm' hp' ↦ .done _ ⟨?_, ?_, hm'.dmem_eq_ro hwf c1_out.2.2.2, ?_⟩
  · rw [c1_out.1] at hp'
    exact hp'
  · intro r
    exact reg_of_keepsAll (fun r v h ↦ hm'.regs r v h) c1_out.2.2.1 (mem_allRegs r)
  · have v0 := hm'.vregs .mm0 _ c1_out.2.1
    refine ymm_of_lanes fun j hj ↦ ?_
    rw [v0 j (by show 64 * j < 512; omega), gSpill, BitVec.lane, lane_extract, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show fillConstWord < 2 ^ 256 by decide)]
    have hq := wordOf_qword st.data.dmem j 4 (addrOf fillConst) hj
    rw [hw.2] at hq
    rw [← hq]
    interval_cases j <;> simp only [vlaneAt, List.getD_cons_zero, List.getD_cons_succ, Sym.eval] <;>
      rw [load_eq_wordOf] <;> rfl

/-! ## `b20`'s row registers -/

/-- **`b20`'s row registers.** -/
theorem row_spec (hp : Placed Closure0Closure02.code k) (hdk : DfKept) : RowSpec k := by
  intro st h hpc hw hnw
  refine (Eventually.dfKept hdk (Q := fun st' ↦ st'.pc = Host.addrOf (k + b20Offset + 11) ∧
    (∀ r, reg st'.data r = reg st.data r) ∧ st'.data.dmem = st.data.dmem ∧
    st'.data.zmms.get (.ymm .mm0) = st.data.zmms.get (.ymm .mm0) ∧
    RowRegs h st'.data.zmms) ?_).mono fun st' ⟨⟨h1, h2, h3, h4, h5⟩, hdf⟩ ↦
      ⟨h1, h2, h3, hdf, h4, h5⟩
  let a := reg st.data .rdi + reg st.data .r14 * 8#64
  let env : Env := { Env.ofMachine st.data [(a, 24)] with roRegions := [0] }
  have hwf : env.WFRo := by
    refine Env.wf_of_ro (env := env) ⟨⟨hw.1, hnw⟩, trivial⟩ ?_
    intro r r' b b' n n' hr _ h1 _
    have : r < 1 := (List.getElem?_eq_some_iff.mp h1).1
    exact absurd (show r ∈ [0] by simp; omega) hr
  have hm0 : Match env (initRo [0] [24] [] [] [] [(rowAddrS, 0, 0)]) st.data := by
    refine match_ofMachine_ro ⟨rfl, trivial⟩ trivial trivial trivial ⟨?_, trivial⟩
    show BinOp.apply .add .W64 (reg st.data .rdi)
        (BinOp.apply .mul .W64 (reg st.data .r14) (BitVec.ofNat 64 8)) = a + BitVec.ofInt 64 0
    simp [BinOp.apply, a]
  have hm : Match env rowVS st.data := hm0.withVReg .mm0 (vecOk_vreg .mm0)
  -- The row's limbs, the qwords of its 24 bytes.
  have hlimb : ∀ j < 3, (Sym.load 0 (8 * j) 8).eval env = h.extractLsb' (64 * j) 64 :=
    fun j hj ↦ by
      simp only [Sym.eval]
      rw [load_eq_wordOf, lane_extract]
      congr 1
      rw [← hw.2]
      exact wordOf_qword st.data.dmem j 3 a hj
  have h0 := hlimb 0 (by decide)
  have h1 := hlimb 1 (by decide)
  have h2 := hlimb 2 (by decide)
  simp only [Nat.reduceMul] at h0 h1 h2
  have hk : (slice b20 2 9).IsInfixAt Host.prog (k + b20Offset + 2) := by
    rw [Nat.add_assoc]
    exact infix_code hp (b20_in_code.slice' 2 9 (by decide)) (by decide)
  obtain ⟨hx, hv0, hv1, hv2, hv3, hv4, hv5, hv6, hkeep, hmem⟩ := row_out
  refine exec_at_ro hk row.run hwf (fun _ h ↦ by rw [hx] at h; cases h) hpc hm
    fun st' hm' hp' ↦ .done _ ⟨?_, fun r ↦ ?_, hm'.dmem_eq_ro hwf hmem, ?_, ?_⟩
  · rw [hx] at hp'
    exact hp'
  · exact reg_of_keepsAll (fun r v h ↦ hm'.regs r v h) hkeep (mem_allRegs r)
  · refine ymm_of_lanes fun j hj ↦ ?_
    rw [hm'.vregs .mm0 _ hv0 j (by show 64 * j < 512; omega), lane_ymm _ _ hj, vlaneAt_mkLanes]
    simp only [show j < 8 by omega, ite_true]
    rfl
  · -- Each register's lanes: a limb, or the `xor` of two, in lanes `0` and `2`.
    have hl : ∀ (r : RegMm) (x : Sym) (v : BitVec 64), row.out.vreg r = some (limbS x) →
        x.eval env = v → st'.data.zmms.get (.ymm r) = ProverAsm.FieldE.pack2 fun _ ↦ v :=
      fun r x v hr hv ↦ ymm_of_lanes fun j hj ↦ by
        rw [hm'.vregs r _ hr j (by show 64 * j < 512; omega), lane_pack2' _ hj]
        interval_cases j <;> simp [limbS, vlaneAt, hv, Sym.eval]
    have hx : ∀ (x y : Sym) (u v : BitVec 64), x.eval env = u → y.eval env = v →
        (Sym.bin .xor .W64 x y).eval env = v ^^^ u := fun x y u v hu hv ↦ by
      simp [Sym.eval, BinOp.apply, hu, hv, BitVec.xor_comm]
    refine ⟨hl .mm1 _ _ hv1 h0, hl .mm2 _ _ hv2 h1, hl .mm3 _ _ hv3 h2,
      (hl .mm4 _ _ hv4 (hx _ _ _ _ h1 h0)).trans (pack2_xor _ _),
      (hl .mm5 _ _ hv5 (hx _ _ _ _ h2 h0)).trans (pack2_xor _ _),
      (hl .mm6 _ _ hv6 (hx _ _ _ _ h2 h1)).trans (pack2_xor _ _)⟩

/-! ## `b24`'s `vzeroupper` -/

/-- **`b24`'s `vzeroupper`.** -/
theorem vz_spec (hp : Placed Closure0Closure02.code k) (hdk : DfKept) : VzSpec k := by
  intro st hpc
  refine (Eventually.dfKept hdk (Q := fun st' ↦ st'.pc = Host.addrOf (k + b24Offset + 5) ∧
    (∀ r, reg st'.data r = reg st.data r) ∧ st'.data.dmem = st.data.dmem) ?_).mono
      fun st' ⟨⟨h1, h2, h3⟩, hdf⟩ ↦ ⟨h1, h2, h3, hdf⟩
  let env : Env := Env.ofMachine st.data []
  have hwf : env.WFRo := (Env.wf_of (env := env) trivial List.Pairwise.nil).toWFRo
  have hm : Match env GPowers.noneS st.data := match_ofMachine trivial trivial trivial trivial trivial
  have hk : (slice b24 4 1).IsInfixAt Host.prog (k + b24Offset + 4) := by
    rw [Nat.add_assoc]
    exact infix_code hp (b24_in_code.slice' 4 1 (by decide)) (by decide)
  refine exec_at_ro hk vz.run hwf (fun _ h ↦ by rw [vz_out.1] at h; cases h) hpc hm
    fun st' hm' hp' ↦ .done _ ⟨?_, fun r ↦ ?_, hm'.dmem_eq_ro hwf vz_out.2.2⟩
  · rw [vz_out.1] at hp'
    exact hp'
  · exact reg_of_keepsAll (fun r v h ↦ hm'.regs r v h) vz_out.2.1 (mem_allRegs r)

end

end ProverX64V3Clmul.Pool.FillEq
