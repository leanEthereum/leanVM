module

public import ProverX64V3Clmul.Pool.GPowers.SeedExec
public import ProverX64V3Clmul.Pool.Pdep
public import ProverAsm.Runtime.Bytes

/-!
# The trampoline's vector code (x86-64)

`vmov_spec`: `b1`'s two moves meet `VmovSpec`; `seed_spec`: the seed's loop meets `SeedSpec`, on the
placed trampoline. The symbolic executor's match keeps the direction flag (`Match.df`).

- The moves (`v1`) load the constant's two qwords (`wordOf_add`) into XMM1, `27` into XMM0.
- One turn of the seed's loop (`seed_iter`), from `L13` with the exponent `e > 0` in R10 (R11 `0`):
  `b11` tests its low bit; at a set bit `b12` multiplies RAX by RBX (`mulAsm_eq`), its lookup's
  index `c < 16` made a literal (`v12b_out`); `b10` squares RBX (`sqAsm_eq`) around its two `pdep`s
  (`step_pdep`), halves `e`, and ends at `L16` when `e / 2 = 0`, else at `L13`.
- `seed_loop`: the turns, by induction on `e`, give `powAcc`; from `L12`, `b8`'s `1` and `g` give
  `gWord x` (`gWord_eq_powAcc`).
-/

namespace ProverX64V3Clmul.Pool.GPowers

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Pool ProverX64V3Clmul.Pool.Closure0Closure0
open ProverAsm.Runtime (EnvIn exec_atIn roIn)
open ProverAsm.Runtime (WordAt wordOf addrOf gPowersConst gPowersConstWord)
open ProverAsm.FieldE (mul64 square64 evenBits)

public section

/-! ## Words -/

theorem wordOf_add (d : DataMem) (a : BitVec 64) (n m : Nat) :
    wordOf d a (n + m) = wordOf d a n + 256 ^ n * wordOf d (a + BitVec.ofNat 64 n) m := by
  unfold wordOf
  rw [List.range_add, List.map_append, List.sum_append, List.map_map, ← List.sum_map_mul_left]
  congr 2
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply, BitVec.add_assoc, ← BitVec.ofNat_add, pow_add]
  ring

theorem wordOf_lt (d : DataMem) (a : BitVec 64) (n : Nat) : wordOf d a n < 256 ^ n := by
  induction n with
  | zero => simp [wordOf]
  | succ n ih =>
    rw [wordOf_add, pow_succ]
    have h1 : wordOf d (a + BitVec.ofNat 64 n) 1 < 256 := by
      simp only [wordOf, List.range_one, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        pow_zero, mul_one, add_zero]
      exact UInt8.toNat_lt _
    have : 256 ^ n * wordOf d (a + BitVec.ofNat 64 n) 1 ≤ 256 ^ n * 255 :=
      Nat.mul_le_mul_left _ (by omega)
    omega

/-- A 16-byte word's two qwords. -/
theorem wordAt16 {d : DataMem} {a : BitVec 64} {w : Nat} (h : WordAt d a 16 w) :
    wordOf d a 8 = w % 2 ^ 64 ∧ wordOf d (a + 8#64) 8 = w / 2 ^ 64 := by
  have e := h.2
  rw [show 16 = 8 + 8 from rfl, wordOf_add] at e
  have hl := wordOf_lt d a 8
  rw [show (256 : Nat) ^ 8 = 2 ^ 64 by norm_num] at e hl
  constructor <;> omega

/-! ## `b1`'s moves -/

variable [Host] {k : Nat} {Rd Wr : BitVec 64 → Prop}

theorem infix_code (hp : Placed Closure0Closure0.code k) {b : List Directive} {j : Nat}
    (hb : b.IsInfixAt Closure0Closure0.code j) (hne : b ≠ []) : b.IsInfixAt Host.prog (k + j) :=
  hb.trans hp.1 hne

/-- **`b1`'s moves.** -/
theorem vmov_spec (hp : Placed Closure0Closure0.code k) : VmovSpec k Rd Wr := by
  intro st hpc hrax hw hca hR
  let env : Env := { Env.ofMachine st.data [(addrOf gPowersConst, 16)] with roRegions := [0] }
  have hb0 : env.base 0 = addrOf gPowersConst := rfl
  have hnw : (addrOf gPowersConst).toNat + 16 ≤ 2 ^ 64 := by
    have := (addrOf gPowersConst).isLt
    omega
  have hwf : env.WFRo := by
    refine Env.wf_of_ro (env := env) ⟨⟨hw.1, hnw⟩, trivial⟩ ?_
    intro r r' b b' n n' hr _ h1 _
    have : r < 1 := (List.getElem?_eq_some_iff.mp h1).1
    exact absurd (show r ∈ [0] by simp; omega) hr
  have hm : Match env vmovS st.data := by
    refine match_ofMachine_ro ⟨rfl, trivial⟩ trivial ⟨rfl, trivial⟩ ⟨?_, trivial⟩ trivial
    show ((BinOp.apply .and .W64 (env.base 0 + BitVec.ofInt 64 0) (BitVec.ofNat 64 15))).toNat < 1
    simp only [BinOp.apply, low_W64, ext_W64, hb0, BitVec.toNat_and, BitVec.toNat_add,
      BitVec.toNat_ofNat]
    rw [show (15 : Nat) % 2 ^ 64 = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    simp
    omega
  have hk := infix_code hp (b1_in_code.slice' 4 2 (by decide)) (by decide)
  rw [← Nat.add_assoc] at hk
  refine exec_atIn hk v1.run hwf (EnvIn.of ⟨roIn (ro := [0]) (by decide) hR, trivial⟩) (fun _ h ↦ by rw [v1_out.1] at h; cases h) hpc hm
    fun st' hm' hp' ↦ .done _ ⟨?_, ?_, hm'.dmem_eq_ro hwf v1_out.2.2.2.2, hm'.df, ?_⟩
  · rw [v1_out.1] at hp'
    exact hp'
  · intro r
    exact reg_of_keepsAll (fun r v h ↦ hm'.regs r v h) v1_out.2.2.2.1 (mem_allRegs r)
  · obtain ⟨-, h0, h1, -, -⟩ := v1_out
    have v0 := hm'.vregs .mm0 _ h0
    have v1' := hm'.vregs .mm1 _ h1
    obtain ⟨wlo, whi⟩ := wordAt16 hw
    have hload : ∀ (o : Nat) (x : Nat), x < 2 ^ 64 →
        wordOf st.data.dmem (addrOf gPowersConst + BitVec.ofNat 64 o) 8 = x →
        (Sym.load 0 o 8).eval env = BitVec.ofNat 64 x := fun o x _ h ↦ by
      simp only [Sym.eval]
      rw [load_eq_wordOf]
      exact congrArg _ h
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [v0 0 (by decide)]
      simp only [vlaneAt, List.getD_cons_zero, Sym.eval]
      exact hrax
    · rw [v0 1 (by decide)]
      rfl
    · rw [v1' 0 (by decide)]
      exact hload 0 _ (Nat.mod_lt _ (by decide))
        (by rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact wlo)
    · rw [v1' 1 (by decide)]
      exact hload 8 _ (by unfold constHi gPowersConstWord; decide) whi


/-! ## The seed's state -/

theorem vecOk_lanes {env : Env} {x : BitVec 512} {r : RegMm} {a b : Nat}
    (h0 : lane64 x 0 = BitVec.ofNat 64 a) (h1 : lane64 x 1 = BitVec.ofNat 64 b)
    (hx : x = env.zmms r) :
    VecOk env ([.lit a, .lit b] ++ (List.range 6).map fun j ↦ .vreg r (j + 2)) x := by
  intro j hj
  match j, hj with
  | 0, _ => exact h0
  | 1, _ => exact h1
  | j + 2, hj =>
    have hj6 : j < 6 := by omega
    simp only [vlaneAt, List.getD_eq_getElem?_getD, List.getElem?_append_right
      (show [Sym.lit a, Sym.lit b].length ≤ j + 2 by simp), List.length_cons, List.length_nil,
      Nat.add_sub_cancel, List.getElem?_map, List.getElem?_range hj6, Option.map_some,
      Option.getD_some, Sym.eval, hx]

/-- A seed block's starting state describes a machine state with the constants. -/
theorem match_seed (m : MachineData) (vars : Nat → BitVec 64) (hc : Consts m.zmms) :
    Match (Env.ofMachine m [] vars) seedS m :=
  ((match_ofMachine (m := m) (regions := []) (vars := vars) (ret := 0) (sregions := []) (known := [])
    (labels := []) (bounds := []) (aliases := []) trivial trivial trivial trivial trivial).withVReg .mm0
    (vecOk_lanes hc.1 hc.2.1 rfl)).withVReg .mm1 (vecOk_lanes hc.2.2.1 hc.2.2.2 rfl)

/-- A block that keeps XMM0's and XMM1's lanes keeps the constants. -/
theorem consts_of {env : Env} {S : SState} {m : MachineData} (hm : Match env S m)
    (h0 : S.vreg .mm0 = some lanes0) (h1 : S.vreg .mm1 = some lanes1) : Consts m.zmms :=
  ⟨hm.vregs _ _ h0 0 (by decide), hm.vregs _ _ h0 1 (by decide), hm.vregs _ _ h1 0 (by decide),
    hm.vregs _ _ h1 1 (by decide)⟩

/-! ## Arithmetic of the loop -/

omit [Host] in
theorem join_apply (x : BitVec 64) :
    BinOp.apply .or .W64 (UnOp.apply .trunc .W32 x)
      (BinOp.apply .shl .W64 (BinOp.apply .shr .W64 x (BitVec.ofNat 64 32)) (BitVec.ofNat 64 32)) = x := by
  have hs : shiftCount .W64 (BitVec.ofNat 64 32) = 32 := rfl
  simp only [BinOp.apply, UnOp.apply, low_W64, ext_W64, hs]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [ext, low, BitVec.getLsbD_or, BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft,
    Width.bits]
  by_cases h : i < 32
  · simp [h, hi]
  · simp [h, hi, show 32 + (i - 32) = i by omega]

omit [Host] in
theorem shrd_zero (x : BitVec 64) :
    TernOp.apply .shrd .W64 x 0#64 (BitVec.ofNat 64 1) = x >>> 1 := by
  have hs : shiftCount .W64 (BitVec.ofNat 64 1) = 1 := rfl
  simp only [TernOp.apply, hs, low_W64, ext_W64]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [ite_eq_right (by decide)]
  simp only [Width.bits, BitVec.getLsbD_setWidth, BitVec.take, BitVec.getLsbD_extractLsb',
    BitVec.getLsbD_ushiftRight]
  rw [BitVec.append_eq, BitVec.getLsbD_append]
  by_cases h : 1 + i < 64
  · simp [hi]
    exact fun _ ↦ h
  · simp [hi, BitVec.getLsbD_of_ge x (1 + i) (by omega)]

omit [Host] in
theorem bit0_apply (e : Nat) :
    CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (BitVec.ofNat 64 e) (BitVec.ofNat 64 1))
      (BitVec.ofNat 64 0) = decide (e % 2 = 0) := by
  simp only [CmpOp.apply, BinOp.apply, low, ext, Width.bits]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj]
  simp only [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat]
  rw [show (1 : Nat) % 2 ^ 64 % 2 ^ 8 = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

omit [Host] in
theorem half_apply (e : Nat) (he : e < 2 ^ 64) :
    BitVec.ofNat 64 e >>> 1 = BitVec.ofNat 64 (e / 2) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_one, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt he, Nat.mod_eq_of_lt (by omega)]

omit [Host] in
theorem evenMask_eq : evenMask = evenBits := rfl

theorem eval_raxS (env : Env) (c : Nat) :
    (raxS c).eval env = prodS.eval env ^^^ BitVec.ofNat 64 (spillByte c) := by
  unfold raxS
  split
  · rename_i h
    rw [h, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.xor_zero]
  · simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]

/-! ## One turn -/

/-- **`b12`**: RAX times RBX. -/
theorem mul_part (hp : Placed Closure0Closure0.code k) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + b12Offset)) (hc : Consts st.data.zmms) :
    Eventually (step1Acc Rd Wr Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + b10Offset) ∧
      reg st'.data .rax = mul64 (reg st.data .rax) (reg st.data .rbx) ∧
      (∀ r, r ≠ .rax → reg st'.data r = reg st.data r) ∧ st'.data.dmem = st.data.dmem ∧
      st'.data.df = st.data.df ∧ Consts st'.data.zmms) st := by
  let env := Env.ofMachine st.data []
  have hk := infix_code hp (b12_in_code.slice' 0 5 (by decide)) (by decide)
  refine exec_atIn hk v12a.run (Env.wf_nil st.data).toWFRo (EnvIn.of trivial) (fun _ h ↦ by rw [v12a_out.1] at h; cases h)
    (by rw [Nat.add_zero]; exact hpc) (match_seed st.data _ hc) fun st2 hm2 hp2 ↦ ?_
  rw [v12a_out.1] at hp2
  simp only [PcOk] at hp2
  have hidx : idxS.eval env =
      (BitVec.clmul (mulHi (reg st.data .rax) (reg st.data .rbx)) 27#64 >>> 64).setWidth 64 := by
    simp only [idxS, Sym.eval, BinOp.apply, ext_W64, mulHi]
    rfl
  have hc16 : (idxS.eval env).toNat < 16 := by rw [hidx]; exact mulHi_tailHigh_lt _ _
  obtain ⟨S', hrun, hrax, hkeep, hv0, hv1, hmem⟩ := v12b_spec hc16
  have hv4 := hm2.vregs .mm4 _ v12a_out.2.1
  have hm2' := hm2.withVReg .mm4 (ls := [.lit (idxS.eval env).toNat, .lit (idxS.eval env).toNat])
    fun j hj ↦ by
      rw [hv4 j hj]
      match j with
      | 0 | 1 =>
        simp only [vlaneAt, List.getD_cons_zero, List.getD_cons_succ, Sym.eval]
        rw [join_apply, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      | j + 2 => rfl
  have hk2 := infix_code hp (b12_in_code.slice' 5 5 (by decide)) (by decide)
  refine exec_atIn hk2 hrun (Env.wf_nil st.data).toWFRo (EnvIn.of trivial) (fun _ h ↦ by cases h)
    (by rw [hp2]; rfl) hm2' fun st3 hm3 hp3 ↦ .done _ ⟨?_, ?_, ?_, ?_, hm3.df, consts_of hm3 hv0 hv1⟩
  · simp only [PcOk] at hp3
    rw [hp3]
    exact hp.label label_15_at
  · refine (hm3.regs .rax _ hrax).trans ?_
    rw [eval_raxS, ← mulAsm_eq, mulAsm, ← hidx]
    simp only [prodS, Sym.eval, BinOp.apply, low_W64, ext_W64, mulHi]
    rfl
  · intro r hr
    exact reg_of_keepsAll (fun r v h ↦ hm3.regs r v h) hkeep (by cases r <;> simp_all [allButRax])
  · exact hm3.dmem_eq (Env.wf_nil st.data) hmem


/-- **`b10`**: RBX squared, the exponent halved, `L16` once it is `0`, else `L13`. -/
theorem square_part (hp : Placed Closure0Closure0.code k) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + b10Offset)) (hc : Consts st.data.zmms)
    (hr9 : reg st.data .r9 = evenMask) (hr11 : reg st.data .r11 = 0#64) {e : Nat}
    (he : e < 2 ^ 64) (hr10 : reg st.data .r10 = BitVec.ofNat 64 e) :
    Eventually (step1Acc Rd Wr Host.exe) (fun st' ↦
      st'.pc = (if e / 2 = 0 then Host.addrOf (k + b17Offset) else Host.addrOf (k + b11Offset)) ∧
      reg st'.data .rbx = square64 (reg st.data .rbx) ∧
      reg st'.data .r10 = BitVec.ofNat 64 (e / 2) ∧ reg st'.data .r11 = 0#64 ∧
      (∀ r ∈ b10Kept, reg st'.data r = reg st.data r) ∧ st'.data.dmem = st.data.dmem ∧
      st'.data.df = st.data.df ∧ Consts st'.data.zmms) st := by
  let vars : Nat → BitVec 64 := fun i ↦ if i = 0 then
    BitVec.pdep (reg st.data .rbx) (reg st.data .r9) else
    BitVec.pdep (reg st.data .rbx >>> 32) (reg st.data .r9)
  let env := Env.ofMachine st.data [] vars
  have hwf := Env.wf_nil st.data vars
  have hk0 := infix_code hp (b10_in_code.slice' 0 1 (by decide)) (by decide)
  refine exec_atIn hk0 v10a.run hwf.toWFRo (EnvIn.of trivial) (fun _ h ↦ by rw [v10a_out.1] at h; cases h)
    (by rw [Nat.add_zero]; exact hpc) (match_seed st.data vars hc) fun s1 hm1 hp1 ↦ ?_
  rw [v10a_out.1] at hp1
  simp only [PcOk] at hp1
  rw [v10a_out.2] at hm1
  -- The first `pdep`, the low half spread.
  have hk1 := infix_code hp (b10_in_code.slice' 1 1 (by decide)) (by decide)
  rw [slice_b10_1] at hk1
  obtain ⟨d1, pc1⟩ := s1
  simp only at hp1 hm1
  rw [Nat.add_assoc, show b10Offset + 0 + (slice b10 0 1).length = b10Offset + 1 by decide] at hp1
  subst hp1
  refine Eventually.bindR (step_pdep hk1 hm1 (i := 0) (by
    show vars 0 = _
    rw [hm1.regs .rbx _ (seedS_reg _), hm1.regs .r9 _ (seedS_reg _)]
    rfl)) fun s2 ⟨hp2, hm2⟩ ↦ ?_
  -- `shr $32, rbx`.
  have hk2 := infix_code hp (b10_in_code.slice' 2 1 (by decide)) (by decide)
  refine exec_atIn hk2 v10b.run hwf.toWFRo (EnvIn.of trivial) (fun _ h ↦ by rw [v10b_out.1] at h; cases h)
    (by rw [hp2, Nat.add_assoc]) hm2 fun s3 hm3 hp3 ↦ ?_
  rw [v10b_out.1] at hp3
  simp only [PcOk] at hp3
  -- The second `pdep`, the high half spread.
  have hk3 := infix_code hp (b10_in_code.slice' 3 1 (by decide)) (by decide)
  rw [slice_b10_3] at hk3
  obtain ⟨d3, pc3⟩ := s3
  simp only at hp3 hm3
  rw [Nat.add_assoc, show b10Offset + 2 + (slice b10 2 1).length = b10Offset + 3 by decide] at hp3
  subst hp3
  refine Eventually.bindR (step_pdep hk3 hm3 (i := 1) (by
    show vars 1 = _
    rw [hm3.regs .rbx _ v10b_out.2.1, hm3.regs .r9 _ v10b_out.2.2.2]
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, shiftCount_32]
    rfl)) fun s4 ⟨hp4, hm4⟩ ↦ ?_
  -- The rest of `b10`.
  have hk4 := infix_code hp (b10_in_code.slice' 4 19 (by decide)) (by decide)
  refine exec_atIn hk4 v10c.run hwf.toWFRo (EnvIn.of trivial) (fun _ h ↦ by rw [v10c_out.1] at h; cases h)
    (by rw [hp4, Nat.add_assoc]) hm4 fun s5 hm5 hp5 ↦ ?_
  obtain ⟨hx, hrbx, hr10', hr11', hkeep, hv0, hv1, hmem⟩ := v10c_out
  rw [hx] at hp5
  have hlo : expLoS.eval env = BitVec.ofNat 64 (e / 2) := by
    simp only [expLoS, Sym.eval]
    rw [show env.regs .r11 = 0#64 from hr11, show env.regs .r10 = _ from hr10, shrd_zero,
      half_apply e he]
  have hhi : expHiS.eval env = 0#64 := by
    simp only [expHiS, Sym.eval]
    rw [show env.regs .r11 = 0#64 from hr11]
    rfl
  refine .done _ ⟨?_, ?_, (hm5.regs _ _ hr10').trans hlo, (hm5.regs _ _ hr11').trans hhi,
    fun r hr ↦ reg_of_keepsAll (fun r v h ↦ hm5.regs r v h) hkeep hr,
    hm5.dmem_eq hwf hmem, hm5.df, consts_of hm5 hv0 hv1⟩
  · have hc : (SBool.cmp .eq .W64 (.bin .or .W64 expLoS expHiS) (.lit 0)).eval env =
        decide (e / 2 = 0) := by
      simp only [SBool.eval, Sym.eval, hlo, hhi, CmpOp.apply, BinOp.apply, low_W64, ext_W64,
        BitVec.or_zero]
      rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj]
      simp only [BitVec.toNat_ofNat]
      omega
    simp only [PcOk] at hp5
    rw [hp5, hc]
    by_cases h0 : e / 2 = 0
    · simp only [h0, decide_true, ↓reduceIte]
      exact hp.label label_16_at
    · simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte]
      rw [Nat.add_assoc, show b10Offset + 4 + (slice b10 4 19).length = b11Offset by decide]
  · refine (hm5.regs _ _ hrbx).trans ?_
    rw [← sqAsm_eq, ← evenMask_eq, ← hr9]
    simp only [sqS, sqVS, Sym.eval, BinOp.apply, low_W64, ext_W64, sqAsm, sqV]
    rfl

/-- **One turn of the seed's loop**, from `L13` with the exponent `e > 0`. -/
theorem seed_iter (hp : Placed Closure0Closure0.code k) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + b11Offset)) (hc : Consts st.data.zmms)
    (hr9 : reg st.data .r9 = evenMask) (hr11 : reg st.data .r11 = 0#64) {e : Nat}
    (he : e < 2 ^ 64) (hr10 : reg st.data .r10 = BitVec.ofNat 64 e) :
    Eventually (step1Acc Rd Wr Host.exe) (fun st' ↦
      st'.pc = (if e / 2 = 0 then Host.addrOf (k + b17Offset) else Host.addrOf (k + b11Offset)) ∧
      reg st'.data .rax = (if e % 2 = 1 then mul64 (reg st.data .rax) (reg st.data .rbx)
        else reg st.data .rax) ∧
      reg st'.data .rbx = square64 (reg st.data .rbx) ∧
      reg st'.data .r10 = BitVec.ofNat 64 (e / 2) ∧ reg st'.data .r11 = 0#64 ∧
      (∀ r ∈ seedKept, reg st'.data r = reg st.data r) ∧ st'.data.dmem = st.data.dmem ∧
      st'.data.df = st.data.df ∧ Consts st'.data.zmms) st := by
  have hwf := Env.wf_nil st.data
  refine exec_atIn (infix_code hp b11_in_code (List.cons_ne_nil _ _)) v11.run hwf.toWFRo (EnvIn.of trivial)
    (fun _ h ↦ by rw [v11_out.1] at h; cases h) hpc (match_seed st.data _ hc) fun st1 hm1 hp1 ↦ ?_
  obtain ⟨hx, hkeep, hv0, hv1, hmem⟩ := v11_out
  rw [hx] at hp1
  have hr1 : ∀ r, reg st1.data r = reg st.data r :=
    fun r ↦ reg_of_keepsAll (fun r v h ↦ hm1.regs r v h) hkeep (mem_allRegs r)
  have hd1 : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf hmem
  have hc1 := consts_of hm1 hv0 hv1
  have hbit : (SBool.cmp .eq .W8 (.bin .and .W8 (.reg .r10) (.lit 1)) (.lit 0)).eval
      (Env.ofMachine st.data []) = decide (e % 2 = 0) := by
    simp only [SBool.eval, Sym.eval]
    rw [show (Env.ofMachine st.data []).regs .r10 = _ from hr10]
    exact bit0_apply e
  -- `b10` from a state that agrees with `st` but in RAX.
  have sq : ∀ stA : MachineState, stA.pc = Host.addrOf (k + b10Offset) →
      (∀ r, r ≠ .rax → reg stA.data r = reg st.data r) → stA.data.dmem = st.data.dmem →
      stA.data.df = st.data.df → Consts stA.data.zmms →
      Eventually (step1Acc Rd Wr Host.exe) (fun st' ↦
        st'.pc = (if e / 2 = 0 then Host.addrOf (k + b17Offset) else Host.addrOf (k + b11Offset)) ∧
        reg st'.data .rax = reg stA.data .rax ∧ reg st'.data .rbx = square64 (reg st.data .rbx) ∧
        reg st'.data .r10 = BitVec.ofNat 64 (e / 2) ∧ reg st'.data .r11 = 0#64 ∧
        (∀ r ∈ seedKept, reg st'.data r = reg st.data r) ∧ st'.data.dmem = st.data.dmem ∧
        st'.data.df = st.data.df ∧ Consts st'.data.zmms) stA := fun stA hpA hrA hdA hfA hcA ↦
    (square_part hp hpA hcA (by rw [hrA _ (by decide)]; exact hr9)
      (by rw [hrA _ (by decide)]; exact hr11) he (by rw [hrA _ (by decide)]; exact hr10)).monoR
      fun st' ⟨hp', hbx, h10, h11, hk, hd, hf, hc'⟩ ↦ ⟨hp', hk .rax (by simp [b10Kept]),
        by rw [hbx, hrA _ (by decide)], h10, h11,
        fun r hr ↦ (hk r (by revert hr; cases r <;> simp [seedKept, b10Kept])).trans
          (hrA r (by revert hr; cases r <;> simp [seedKept])), hd.trans hdA, hf.trans hfA, hc'⟩
  by_cases hodd : e % 2 = 1
  · -- An odd exponent: the product, then the square.
    have hp1' := pc_cond_false hp1 (by rw [hbit]; exact decide_eq_false (by omega))
    rw [Nat.add_assoc, b11_next] at hp1'
    refine Eventually.bindR (mul_part hp hp1' hc1) fun st2 ⟨hp2, hrax2, hr2, hd2, hf2, hc2⟩ ↦ ?_
    refine (sq st2 hp2 (fun r hr ↦ (hr2 r hr).trans (hr1 r)) (hd2.trans hd1) (hf2.trans hm1.df) hc2).monoR
      fun st' ⟨h1, h2, h3⟩ ↦ ⟨h1, ?_, h3⟩
    rw [h2, hrax2, hr1, hr1, ite_eq_left hodd]
  · -- An even one: the square.
    have hp1' := pc_cond_true hp1 (by rw [hbit]; exact decide_eq_true (by omega))
    rw [hp.label label_15_at] at hp1'
    refine (sq st1 hp1' (fun r _ ↦ hr1 r) hd1 hm1.df hc1).monoR fun st' ⟨h1, h2, h3⟩ ↦ ⟨h1, ?_, h3⟩
    rw [h2, hr1, ite_eq_right hodd]

/-- **The seed's loop** from `L13`: `powAcc` of RAX, RBX and the exponent. -/
theorem seed_loop (hp : Placed Closure0Closure0.code k) (e : Nat) :
    ∀ st : MachineState, 0 < e → e < 2 ^ 64 → st.pc = Host.addrOf (k + b11Offset) →
      Consts st.data.zmms → reg st.data .r9 = evenMask → reg st.data .r11 = 0#64 →
      reg st.data .r10 = BitVec.ofNat 64 e →
      Eventually (step1Acc Rd Wr Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + b17Offset) ∧
        reg st'.data .rax = powAcc (reg st.data .rax) (reg st.data .rbx) e ∧
        (∀ r ∈ seedKept, reg st'.data r = reg st.data r) ∧ st'.data.dmem = st.data.dmem ∧
        st'.data.df = st.data.df ∧ Consts st'.data.zmms) st := by
  induction e using Nat.strongRecOn with
  | ind e ih =>
    intro st he0 he hpc hc hr9 hr11 hr10
    refine Eventually.bindR (seed_iter hp hpc hc hr9 hr11 he hr10)
      fun st1 ⟨hp1, hrax1, hrbx1, hr101, hr111, hk1, hd1, hf1, hc1⟩ ↦ ?_
    rw [powAcc_pos _ _ (by omega)]
    by_cases h0 : e / 2 = 0
    · rw [ite_eq_left h0] at hp1
      refine .done _ ⟨hp1, ?_, hk1, hd1, hf1, hc1⟩
      rw [hrax1, h0, powAcc_zero]
    · rw [ite_eq_right h0] at hp1
      refine (ih (e / 2) (by omega) st1 (by omega) (by omega) hp1 hc1
        ((hk1 .r9 (by simp [seedKept])).trans hr9) hr111 hr101).monoR
        fun st' ⟨h1, h2, h3, h4, hf, h5⟩ ↦ ⟨h1, ?_, fun r hr ↦ (h3 r hr).trans (hk1 r hr),
          h4.trans hd1, hf.trans hf1, h5⟩
      rw [h2, hrax1, hrbx1]

/-- **The seed's loop meets `SeedSpec`.** -/
theorem seed_spec (hp : Placed Closure0Closure0.code k) : SeedSpec k Rd Wr := by
  intro st hpc hc hr9 x hx0 hx hr10
  have hwf := Env.wf_nil st.data
  refine exec_atIn (infix_code hp b8_in_code (List.cons_ne_nil _ _)) v8.run hwf.toWFRo (EnvIn.of trivial)
    (fun _ h ↦ by rw [v8_out.1] at h; cases h) hpc (match_seed st.data _ hc) fun st1 hm1 hp1 ↦ ?_
  obtain ⟨hx8, hrax, hrbx, hr11, hkeep, hv0, hv1, hmem⟩ := v8_out
  rw [hx8] at hp1
  simp only [PcOk] at hp1
  rw [hp.label label_13_at] at hp1
  have hk : ∀ r ∈ b8Kept, reg st1.data r = reg st.data r :=
    fun r hr ↦ reg_of_keepsAll (fun r v h ↦ hm1.regs r v h) hkeep hr
  refine (seed_loop hp x st1 hx0 hx hp1 (consts_of hm1 hv0 hv1)
    ((hk .r9 (by simp [b8Kept])).trans hr9) (hm1.regs _ _ hr11)
    ((hk .r10 (by simp [b8Kept])).trans hr10)).monoR fun st' ⟨h1, h2, h3, h4, hf, h5⟩ ↦
      ⟨h1, ?_, fun r hr ↦ (h3 r hr).trans (hk r (by revert hr; cases r <;> simp [seedKept, b8Kept])),
        h4.trans (hm1.dmem_eq hwf hmem), hf.trans hm1.df, h5⟩
  rw [h2, show reg st1.data .rax = _ from hm1.regs _ _ hrax,
    show reg st1.data .rbx = _ from hm1.regs _ _ hrbx, gWord_eq_powAcc]
  rfl

end

end ProverX64V3Clmul.Pool.GPowers
