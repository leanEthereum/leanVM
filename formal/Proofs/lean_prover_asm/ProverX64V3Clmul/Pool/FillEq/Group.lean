module

public import ProverX64V3Clmul.Pool.FillEq.GroupExec
public import ProverX64V3Clmul.Pool.FillEq.Vec

/-!
# A block's four products (x86-64)

`group_spec`: `b21` meets `GroupSpec`, on the trampoline placed in a host whose every step keeps
the direction flag (`DfKept`).

The run: the executor's slices `ga` to `ge` (`GroupExec.lean`), each lookup's lanes then taken as
environment variables (`Match.lookupVars`): `G_SPILL_256`'s byte at the top nibble of a high word
of an unreduced coefficient (`spillVar`, `shuffle_lane`, the executor's `vecOk_shuffleBytesSym`). Each
lookup's mask and each stored qword is the model's (`dOf`, `limb_mul`) by `group_alg`.
-/

namespace ProverX64V3Clmul.Pool.FillEq

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Pool ProverX64V3Clmul.Pool.Closure0Closure02
open ProverAsm.Runtime (WordAt wordOf byte192 fieldMul writeBytes get?_writeBytes F192.toBV F192.ofBV
  F192.ofBV_toBV)
open ProverX64V3Clmul.Pool.GPowers (reg_of_keepsAll)

public section

/-- Lane `j` of a YMM value written to a ZMM register: its lane below `4`, else `0`. -/
theorem lane64_setWidth_512 (v : BitVec 256) (j : Nat) :
    lane64 (v.setWidth 512) j = if j < 4 then lane64 v j else 0#64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  split
  · simp [lane64, hi, show 64 * j + i < 512 by omega]
  · simp only [lane64, BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, hi, decide_true,
      Bool.true_and, BitVec.getLsbD_zero]
    rw [BitVec.getLsbD_of_ge v (64 * j + i) (by omega), Bool.and_false]

/-- **The lookup's lane**: on a mask whose lanes are top nibbles `s j >>> 60`, `G_SPILL_256`'s
byte at the nibble. -/
theorem shuffle_lane {M : BitVec 256} {s : Nat → BitVec 64}
    (hM : ∀ j < 4, lane64 M j = s j >>> 60) {j : Nat} (hj : j < 4) :
    lane64 (BitVec.shuffleBytes (w := .W256) (ProverAsm.FieldLanes64.gSpillTable .W256) M) j =
      ProverAsm.FieldLanes64.gSpill (s j >>> 60) := by
  let H : BitVec 256 := BitVec.ofLanes .W256 .W64 (fun q ↦ s q.val) (by decide)
  have hH : ∀ q < 4, H.lane 64 q = s q := fun q hq ↦
    ProverAsm.Lanes.lane_ofLanes .W256 .W64 _ _ q (by show q < 4; exact hq)
  have hM' : M = H.mapLanes .W64 (· >>> 60) (by decide) :=
    ProverAsm.Lanes.eq_of_lane_eq 64 4 fun q hq ↦ by
      rw [ProverAsm.Lanes.lane_mapLanes .W64 _ _ _ q (by show q < 4; exact hq)]
      show lane64 M q = H.lane 64 q >>> 60
      rw [hM q hq, hH q hq]
  rw [hM', lane64_eq_lane, ProverAsm.FieldLanes64.lane_gSpill H j (by show j < 4; exact hj),
    hH j hj]

variable [Kraken.Labels] {env : Env} {S : SState} {m : MachineData}

/-- `G_SPILL_256`'s lanes are `spillL`'s. -/
theorem vecOk_spillL : VecOk env spillL (ProverAsm.FieldLanes64.gSpillTable .W256) := by
  intro j hj
  have : j < 4 := by simp only [AvxWidth.bits] at hj; omega
  interval_cases j <;> rfl

/-- **A lookup's lanes as variables**: after a `vpshufb` of the table by a mask whose lanes are
the top nibbles `s j >>> 60`, the destination's lanes may be the variables from `i`, each
`G_SPILL_256`'s byte at its nibble. -/
theorem Match.lookupVars {r : RegMm} {M : List Sym} {s : Nat → BitVec 64} {i : Nat}
    (hm : Match env S m) (hr : S.vreg r = some (mkLanes 4 (shufLaneSym spillL M)))
    (hM : ∀ j < 4, (vlaneAt M j).eval env = s j >>> 60)
    (hv : ∀ j < 4, env.vars (i + j) = ProverAsm.FieldLanes64.gSpill (s j >>> 60)) :
    Match env (S.setVReg r (vars4 i)) m := by
  let Mv : BitVec 256 := BitVec.ofLanes .W256 .W64 (fun q ↦ s q.val >>> 60) (by decide)
  have hlane : ∀ q < 4, lane64 Mv q = s q >>> 60 := fun q hq ↦
    ProverAsm.Lanes.lane_ofLanes .W256 .W64 _ _ q (by show q < 4; exact hq)
  have hMv : VecOk env M Mv := fun j hj ↦ by
    have : j < 4 := by omega
    rw [hlane j this, hM j this]
  have hsh := vecOk_shuffleBytesSym (w := .W256) vecOk_spillL hMv
  refine hm.withVReg r fun j hj ↦ ?_
  have hz := hm.vregs r _ hr j hj
  rw [hz]
  by_cases h4 : j < 4
  · have hl : (vlaneAt (vars4 i) j).eval env = env.vars (i + j) := by interval_cases j <;> rfl
    have hs := hsh j (by show 64 * j < 256; omega)
    rw [vlaneAt_mkLanes, ite_pos (show j < vlanes .W256 from h4)] at hs
    rw [hl, hv j h4, vlaneAt_mkLanes, ite_pos h4, ← hs, shuffle_lane hlane h4]
  · have h0 : vlaneAt (vars4 i) j = .lit 0 := by
      unfold vlaneAt vars4
      rw [List.getD_eq_getElem?_getD,
        List.getElem?_eq_none (by simp only [List.length_cons, List.length_nil]; omega)]
      rfl
    rw [h0, vlaneAt_mkLanes, ite_neg h4]

end

public section

/-- Byte `i < 24` of an element's word is byte `i % 8` of its limb `i / 8`. -/
theorem byte192_toBV (x : ProverAsm.FieldE.F192) {i : Nat} (hi : i < 24) :
    byte192 (F192.toBV x) i = byteOf (limb x (i / 8)) (i % 8) := by
  have hl : limb x (i / 8) = (F192.toBV x).extractLsb' (64 * (i / 8)) 64 := by
    conv_lhs => rw [← F192.ofBV_toBV x]
    have hq : i / 8 < 3 := by omega
    generalize i / 8 = q at hq ⊢
    interval_cases q <;> rfl
  rw [hl, lane_extract, byte192, byteOf, BitVec.toNat_ofNat, Nat.mod_mod]
  apply UInt8.toNat_inj.mp
  simp only [UInt8.toNat_ofNat']
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_mul, Nat.testBit_mod_two_pow,
    Nat.testBit_div_two_pow]
  by_cases hj : j < 8
  · simp only [hj, decide_true, Bool.true_and, show j + 8 * (i % 8) < 64 by omega]
    congr 1
    omega
  · simp only [hj, decide_false, Bool.false_and]

variable [Host] {k : Nat}

/-- **`b21`'s four products.** -/
theorem group_spec (hp : Placed Closure0Closure02.code k) (hdk : DfKept) : GroupSpec k := by
  intro st h l hpc hz0 hrr hwl hmo hnwA hnwB hap
  set A := reg st.data .r8 + reg st.data .r15 - 64#64 with hA
  set B := reg st.data .r10 + reg st.data .r15 - 64#64 with hB
  refine (Eventually.dfKept hdk (Q := fun st' ↦ st'.pc = Host.addrOf (k + b21Offset + 87) ∧
    (∀ r, reg st'.data r = reg st.data r) ∧ st'.data.zmms.get (.ymm .mm0) = gSpill ∧
    RowRegs h st'.data.zmms ∧
    st'.data.dmem = writeBytes st.data.dmem B
      (fun b ↦ byte192 (fieldMul h (l (b / 24))) (b % 24)) 96) ?_).mono
    fun st' ⟨⟨h1, h2, h3, h4, h5⟩, hdf⟩ ↦ ⟨h1, h2, hdf, h3, h4, h5⟩
  let H := F192.ofBV h
  let L : Nat → ProverAsm.FieldE.F192 := fun e ↦ F192.ofBV (l e)
  let env : Env :=
    { Env.ofMachine st.data [(A, 96), (B, 96)] (spillVar H L) with roRegions := [0] }
  -- The environment: `low`'s four entries (read-only) apart from the output.
  have hmA : Mapped st.data.dmem A 96 := fun i hi ↦ by
    have := (hwl (i / 24) (by omega)).1 (i % 24) (by omega)
    rwa [BitVec.add_assoc, ← BitVec.ofNat_add, show 24 * (i / 24) + i % 24 = i by omega] at this
  have hwf : env.WFRo := by
    refine Env.wf_of_ro (env := env) ⟨⟨hmA, hnwA⟩, ⟨hmo, hnwB⟩, trivial⟩ ?_
    intro r r' b b' n n' hr hne h1 h2
    have hr2 : r < 2 := (List.getElem?_eq_some_iff.mp h1).1
    have hr2' : r' < 2 := (List.getElem?_eq_some_iff.mp h2).1
    have hr1 : r = 1 := by simp only [env, List.mem_singleton] at hr; omega
    have hr0 : r' = 0 := by omega
    subst hr1 hr0
    simp only [env] at h1 h2
    obtain ⟨rfl, rfl⟩ := h1
    obtain ⟨rfl, rfl⟩ := h2
    exact Or.symm hap
  -- The match at `L19`: the aliases, YMM0 the table, YMM1 to YMM6 the row's packed limbs.
  have hm0 : Match env (initRo [0] [96, 96] [] [] [] [(inAddrS, 0, 64), (outAddrS, 1, 64)])
      st.data := by
    refine match_ofMachine_ro ⟨rfl, rfl, trivial⟩ trivial trivial trivial ⟨?_, ?_, trivial⟩
    · show inAddrS.eval env = A + BitVec.ofInt 64 64
      rw [inAddrS, eval_mkAdd64, eval_mkBin]
      show reg st.data .r8 + BinOp.apply .mul .W64 (reg st.data .r15) (BitVec.ofNat 64 1) =
        A + BitVec.ofInt 64 64
      simp only [BinOp.apply, low_W64, ext_W64, BitVec.mul_one, hA]
      bv_omega
    · show outAddrS.eval env = B + BitVec.ofInt 64 64
      rw [outAddrS, eval_mkAdd64, eval_mkBin]
      show reg st.data .r10 + BinOp.apply .mul .W64 (reg st.data .r15) (BitVec.ofNat 64 1) =
        B + BitVec.ofInt 64 64
      simp only [BinOp.apply, low_W64, ext_W64, BitVec.mul_one, hB]
      bv_omega
  have hv0 : VecOk env spillL (st.data.zmms.get512 .mm0) := fun j hj ↦ by
    simp only [AvxWidth.bits] at hj
    by_cases h4 : j < 4
    · rw [← lane_ymm _ _ h4, hz0]
      interval_cases j <;> rfl
    · have : 4 ≤ j := by omega
      have : j < 8 := by omega
      interval_cases j <;> rfl
  have hev : ∀ (r : RegMm) (v : BitVec 64),
      st.data.zmms.get (.ymm r) = ProverAsm.FieldE.pack2 (fun _ ↦ v) →
      VecOk env (evenL r) (st.data.zmms.get512 r) ∧ lane64 (env.zmms r) 0 = v := by
    intro r v hr
    have hl : ∀ j < 4, lane64 (st.data.zmms.get512 r) j =
        if j = 0 then v else if j = 2 then v else 0#64 := fun j hj ↦ by
      rw [← lane_ymm _ _ hj, hr, lane_pack2' _ hj]
    have h0 : lane64 (st.data.zmms.get512 r) 0 = v := by simpa using hl 0 (by decide)
    have h1 : lane64 (st.data.zmms.get512 r) 1 = 0#64 := by simpa using hl 1 (by decide)
    have h2 : lane64 (st.data.zmms.get512 r) 2 = v := by simpa using hl 2 (by decide)
    have h3 : lane64 (st.data.zmms.get512 r) 3 = 0#64 := by simpa using hl 3 (by decide)
    refine ⟨fun j hj ↦ ?_, h0⟩
    have : j < 8 := by simp only [AvxWidth.bits] at hj; omega
    interval_cases j
    · rfl
    · exact h1
    · exact h2.trans h0.symm
    · exact h3
    all_goals rfl
  obtain ⟨hr1, hr2, hr3, hr4, hr5, hr6⟩ := hrr
  rw [← pack2_xor] at hr4 hr5 hr6
  have e1 := hev .mm1 _ hr1
  have e2 := hev .mm2 _ hr2
  have e3 := hev .mm3 _ hr3
  have e4 := hev .mm4 _ hr4
  have e5 := hev .mm5 _ hr5
  have e6 := hev .mm6 _ hr6
  have hm : Match env groupS st.data :=
    ((((((hm0.withVReg .mm0 hv0).withVReg .mm1 e1.1).withVReg .mm2 e2.1).withVReg .mm3
      e3.1).withVReg .mm4 e4.1).withVReg .mm5 e5.1).withVReg .mm6 e6.1
  -- What the run reads: the row's limbs, `low`'s entries' limbs, the lookups.
  have ha : Atoms env H L :=
    { r1 := e1.2, r2 := e2.2, r3 := e3.2, r4 := e4.2, r5 := e5.2, r6 := e6.2
      ld := fun e he q hq ↦ by
        have hw := wordOf_qword st.data.dmem q 3 (A + BitVec.ofNat 64 (24 * e)) hq
        simp only [Nat.reduceMul] at hw
        rw [(hwl e he).2, BitVec.add_assoc, ← BitVec.ofNat_add] at hw
        rw [load_eq_wordOf]
        change BitVec.ofNat 64 (wordOf st.data.dmem (A + BitVec.ofNat 64 (24 * e + 8 * q)) 8) = _
        rw [hw, ← lane_extract]
        interval_cases q <;> rfl
      vars := fun _ _ ↦ rfl }
  -- The run: the five slices, each lookup's lanes then the variables.
  have hk : ∀ s n, s ≤ b21.length → slice b21 s n ≠ [] →
      (slice b21 s n).IsInfixAt Host.prog (k + b21Offset + s) := fun s n hs hne ↦ by
    rw [Nat.add_assoc]
    exact infix_code hp (b21_in_code.slice' s n hs) hne
  obtain ⟨xa, xb, xc, xd, xe, hy0, hy1, hy2, hy3, hy4, hy5, hy6, hkeep⟩ := group_out
  obtain ⟨la, lb, lc, ld⟩ := lookups_out
  -- A vector register the run gives its first lanes back is as it was.
  have hsame : ∀ (st5 : MachineState), Match env ge.out st5.data → ∀ (r : RegMm) (ls : List Sym),
      VecOk env ls (st.data.zmms.get512 r) → ge.out.vreg r = some ls →
      st5.data.zmms.get (.ymm r) = st.data.zmms.get (.ymm r) :=
    fun st5 hm5 r ls h0 h5 ↦ ymm_of_lanes fun j hj ↦ by
      rw [hm5.vregs r ls h5 j (by show 64 * j < 512; omega), lane_ymm _ _ hj,
        h0 j (by show 64 * j < 512; omega)]
  refine exec_at_ro (hk 0 23 (by decide) (by decide)) ga.run hwf
    (fun _ h ↦ by rw [xa] at h; cases h) hpc hm fun st1 hm1 hp1 ↦ ?_
  rw [xa] at hp1
  refine exec_at_ro (hk 23 9 (by decide) (by decide)) gb.run hwf
    (fun _ h ↦ by rw [xb] at h; cases h) hp1
    (Match.lookupVars hm1 la (mask1_eval ha) fun j hj ↦ ha.vars (0 + j) (by omega))
    fun st2 hm2 hp2 ↦ ?_
  rw [xb] at hp2
  refine exec_at_ro (hk 32 28 (by decide) (by decide)) gc.run hwf
    (fun _ h ↦ by rw [xc] at h; cases h) hp2
    (Match.lookupVars hm2 lb (mask2_eval ha) fun j hj ↦ ha.vars (4 + j) (by omega))
    fun st3 hm3 hp3 ↦ ?_
  rw [xc] at hp3
  refine exec_at_ro (hk 60 9 (by decide) (by decide)) gd.run hwf
    (fun _ h ↦ by rw [xd] at h; cases h) hp3
    (Match.lookupVars hm3 lc (mask3_eval ha) fun j hj ↦ ha.vars (8 + j) (by omega))
    fun st4 hm4 hp4 ↦ ?_
  rw [xd] at hp4
  refine exec_at_ro (hk 69 18 (by decide) (by decide)) ge.run hwf
    (fun _ h ↦ by rw [xe] at h; cases h) hp4
    (Match.lookupVars hm4 ld (mask4_eval ha) fun j hj ↦ ha.vars (12 + j) (by omega))
    fun st5 hm5 hp5 ↦ .done _ ⟨?_, fun r ↦ ?_, ?_, ?_, ?_⟩
  · rw [xe] at hp5
    exact hp5
  · exact reg_of_keepsAll (fun r v h ↦ hm5.regs r v h) hkeep (mem_allRegs r)
  · exact (hsame st5 hm5 .mm0 _ hv0 hy0).trans hz0
  · refine ⟨(hsame st5 hm5 .mm1 _ e1.1 hy1).trans hr1, (hsame st5 hm5 .mm2 _ e2.1 hy2).trans hr2,
      (hsame st5 hm5 .mm3 _ e3.1 hy3).trans hr3, ?_, ?_, ?_⟩
    · rw [hsame st5 hm5 .mm4 _ e4.1 hy4, hr4, pack2_xor]
    · rw [hsame st5 hm5 .mm5 _ e5.1 hy5, hr5, pack2_xor]
    · rw [hsame st5 hm5 .mm6 _ e6.1 hy6, hr6, pack2_xor]
  -- The output's bytes are the stores, the products' limbs' bytes; the rest is as it was.
  · refine Std.ExtHashMap.ext_getElem? fun a ↦ ?_
    rw [← Std.ExtHashMap.get?_eq_getElem?, ← Std.ExtHashMap.get?_eq_getElem?,
      get?_writeBytes _ _ _ _ 96 (by norm_num)]
    by_cases hin : (a - B).toNat < 96
    · rw [ite_eq_left hin]
      generalize hi : (a - B).toNat = i at hin
      have hai : a = B + BitVec.ofNat 64 i := by
        rw [← hi, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
      rw [hai, hm5.mem 1 B 96 rfl i hin, memByte, group_writes i hin]
      simp only [Option.some.injEq]
      rw [store_eval ha (i / 8) (by omega), fieldMul, byte192_toBV _ (by omega : i % 24 < 24),
        show i / 8 / 3 = i / 24 by omega, show i / 8 % 3 = i % 24 / 8 by omega,
        show i % 24 % 8 = i % 8 by omega]
    · rw [ite_eq_right hin]
      refine hm5.get?_mem0_ro hwf fun ⟨w, hw, b, sz, hb, h1, h2⟩ ↦ hin ?_
      obtain ⟨hr, hn⟩ := group_written w hw
      rw [hr] at hb
      simp only [env] at hb
      obtain ⟨rfl, rfl⟩ := hb
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega))]
      omega

end

end ProverX64V3Clmul.Pool.FillEq
