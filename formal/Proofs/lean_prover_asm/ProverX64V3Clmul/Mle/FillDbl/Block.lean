module

public import ProverX64V3Clmul.Mle.FillDbl.BlockExec
public import ProverX64V3Clmul.Mle.EqEval.Facts
public import ProverX64V3Clmul.Pool.GPowers.Task

/-!
# `fill_eq_doubling`'s block of four on x86-64

**`block_step`**: from the block loop's head (`.LBB758_7`, directive 64), with four entries `L e`
of `lo` from `R9 - 64` and 96 bytes of `hi` from `R9 + RBP - 64`, apart, the table in YMM1
(`TableReg`) and the coordinate `rk`'s packed limbs in YMM5 to YMM10 (`RkRegs`), the machine reaches
the head again (R13 not yet `1`) or the tail (`.LBB758_8`, directive 160), with `hi`'s entries
`rk · L e` and `lo`'s `L e + rk · L e`, every other byte, the general registers but R9 (`+ 96`) and
R13 (`- 1`), the table and `rk`'s registers as they were.

The run: the walks of `BlockExec.lean`, each lookup's lanes then taken as environment variables
(`Match.lookupVars4`), in the environment of the two blocks of 96 bytes (regions 0 and 1) whose
variables are the lookups (`spillVar`); each stored qword is the model's (`storeHi_eval`,
`storeLo_eval`).
-/

namespace ProverX64V3Clmul.Mle.FillDbl

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Field.MultilinearFillEqDoubling
open ProverX64V3Clmul.Pool.FillEq (vars4 evenL upperL noWrite limb spillVar shuffle_lane)
open ProverX64V3Clmul.Mle.EqEval (EAt load_of_wordAt' ofNat_toNat_eq)
open ProverAsm.FieldE (F192)
open LeanVM.Parameters

@[expose] public section

/-- A limb packed in lanes `0` and `2` of a vector register, lanes `1` and `3` zero. -/
def Packed (x : BitVec 512) (v : BitVec 64) : Prop :=
  lane64 x 0 = v ∧ lane64 x 1 = 0#64 ∧ lane64 x 2 = v ∧ lane64 x 3 = 0#64

/-- YMM5 to YMM10: `a`'s limbs and their pairwise `xor`s, packed. -/
def RkRegs (a : F192) (z : RegZmms) : Prop :=
  Packed (z.get512 .mm5) a.c0 ∧ Packed (z.get512 .mm6) a.c1 ∧ Packed (z.get512 .mm7) a.c2 ∧
    Packed (z.get512 .mm8) (a.c0 ^^^ a.c1) ∧ Packed (z.get512 .mm9) (a.c0 ^^^ a.c2) ∧
    Packed (z.get512 .mm10) (a.c1 ^^^ a.c2)

/-- Lane `j` of YMM1 holding `G_SPILL_256`, the lanes above zero. -/
def spillLane : Nat → BitVec 64
  | 0 => 0x6c77415a362d1b00#64
  | 1 => 0xc3d8eef59982b4af#64
  | 2 => 0x6c77415a362d1b00#64
  | 3 => 0xc3d8eef59982b4af#64
  | _ => 0#64

/-- YMM1 holds `G_SPILL_256`, the lanes above zero. -/
def TableReg (z : RegZmms) : Prop := ∀ j < 8, lane64 (z.get512 .mm1) j = spillLane j

end

public section

/-! ## Values -/

/-- `F192`'s product of two elements is their product's limbs. -/
theorem mul_ofE (a b : E) :
    ProverAsm.FieldE.mul (ProverAsm.Mle.F192.ofE a) (ProverAsm.Mle.F192.ofE b) =
      ProverAsm.Mle.F192.ofE (a * b) := by
  rw [← ProverX64V3Clmul.Mle.EqEval.ofE_toE (ProverAsm.FieldE.mul _ _), ProverAsm.FieldE.toE_mul,
    ProverAsm.Mle.F192.toE_ofE, ProverAsm.Mle.F192.toE_ofE]

/-- A sum's limbs are the `xor`s of the limbs. -/
theorem limb_ofE_add (a b : E) (q : Nat) :
    limb (ProverAsm.Mle.F192.ofE (a + b)) q =
      limb (ProverAsm.Mle.F192.ofE a) q ^^^ limb (ProverAsm.Mle.F192.ofE b) q := by
  match q with
  | 0 => exact congrArg UInt64.toBitVec (K.lane_add _ _)
  | 1 => exact congrArg UInt64.toBitVec (K.lane_add _ _)
  | _ + 2 => exact congrArg UInt64.toBitVec (K.lane_add _ _)

/-- An element's limbs, loaded from its region. -/
theorem load_of_EAt [Kraken.Labels] {env : Env} {r e : Nat} {x : E}
    (h : EAt env.mem0 (env.base r + BitVec.ofNat 64 (24 * e)) x) :
    ∀ q < 3, env.load r (24 * e + 8 * q) 8 = limb (ProverAsm.Mle.F192.ofE x) q := by
  intro q hq
  interval_cases q
  · rw [load_of_wordAt' (by simpa using h.1), ofNat_toNat_eq]
    rfl
  · rw [load_of_wordAt' (by rw [BitVec.ofNat_add, ← BitVec.add_assoc]; exact h.2.1),
      ofNat_toNat_eq]
    rfl
  · rw [load_of_wordAt' (by rw [BitVec.ofNat_add, ← BitVec.add_assoc]; exact h.2.2),
      ofNat_toNat_eq]
    rfl

/-- An element from its 24 bytes, the limbs' bytes. -/
theorem eAt_of_bytes {d : DataMem} {a : BitVec 64} {x : E}
    (h : ∀ i < 24, d.get? (a + BitVec.ofNat 64 i) =
      some (byteOf (limb (ProverAsm.Mle.F192.ofE x) (i / 8)) (i % 8))) : EAt d a x := by
  have hw : ∀ j < 3, ProverAsm.Runtime.WordAt d (a + BitVec.ofNat 64 (8 * j)) 8
      (limb (ProverAsm.Mle.F192.ofE x) j).toNat := fun j hj ↦
    ProverAsm.Runtime.LibcWitness.wordAt_of_byteOf fun t ht ↦ by
      simp only [List.length_map, List.length_range] at ht
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, h (8 * j + t) (by omega),
        show (8 * j + t) / 8 = j by omega, show (8 * j + t) % 8 = t by omega]
      simp [ProverX64V3Clmul.Pool.GPowers.symByteOf_eq]
  exact ⟨by simpa [limb] using hw 0 (by decide), by simpa [limb] using hw 1 (by decide),
    by simpa [limb] using hw 2 (by decide)⟩

variable [Kraken.Labels] {env : Env} {S : SState} {m : MachineData}

/-! ## Vector registers -/

theorem vecOk_spill4 : VecOk env spill4 (ProverAsm.FieldLanes64.gSpillTable .W256) := by
  intro j hj
  have : j < 4 := by simp only [AvxWidth.bits] at hj; omega
  interval_cases j <;> rfl

theorem vecOk_table {z : RegZmms} (h : TableReg z) : VecOk env spill4 (z.get512 .mm1) := by
  intro j hj
  have : j < 8 := by simp only [AvxWidth.bits] at hj; omega
  rw [h j this]
  interval_cases j <;> rfl

theorem table_of_vecOk {z : RegZmms} (h : VecOk env spill4 (z.get512 .mm1)) : TableReg z := by
  intro j hj
  rw [h j (by simp only [AvxWidth.bits]; omega)]
  interval_cases j <;> rfl

theorem vecOk_packed {x : BitVec 512} {v : BitVec 64} {r : RegMm} (h : Packed x v)
    (hx : env.zmms r = x) : VecOk env (evenL r) x := by
  intro j hj
  have : j < 8 := by omega
  interval_cases j
  · rw [← hx]; rfl
  · exact h.2.1
  · exact h.2.2.1.trans (hx ▸ h.1).symm
  · exact h.2.2.2
  all_goals rw [← hx]; rfl

theorem packed_of_vecOk {x y : BitVec 512} {v : BitVec 64} {r : RegMm} (hy : VecOk env (evenL r) y)
    (h : Packed x v) (hx : env.zmms r = x) : Packed y v := by
  refine ⟨?_, hy 1 (by decide), ?_, hy 3 (by decide)⟩
  · rw [hy 0 (by decide)]
    exact (congrArg (lane64 · 0) hx).trans h.1
  · rw [hy 2 (by decide)]
    exact (congrArg (lane64 · 0) hx).trans h.1

/-- **A lookup's lanes as variables**: `Pool.FillEq.Match.lookupVars`, the table `spill4`. -/
theorem Match.lookupVars4 {r : RegMm} {M : List Sym} {s : Nat → BitVec 64} {i : Nat}
    (hm : Match env S m) (hr : S.vreg r = some (mkLanes 4 (shufLaneSym spill4 M)))
    (hM : ∀ j < 4, (vlaneAt M j).eval env = s j >>> 60)
    (hv : ∀ j < 4, env.vars (i + j) = ProverAsm.FieldLanes64.gSpill (s j >>> 60)) :
    Match env (S.setVReg r (vars4 i)) m := by
  let Mv : BitVec 256 := BitVec.ofLanes .W256 .W64 (fun q ↦ s q.val >>> 60) (by decide)
  have hlane : ∀ q < 4, lane64 Mv q = s q >>> 60 := fun q hq ↦
    ProverAsm.Lanes.lane_ofLanes .W256 .W64 _ _ q (by show q < 4; exact hq)
  have hMv : VecOk env M Mv := fun j hj ↦ by
    have : j < 4 := by omega
    rw [hlane j this, hM j this]
  have hsh := vecOk_shuffleBytesSym (w := .W256) vecOk_spill4 hMv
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

/-! ## The block -/

public section

variable [Host] {k : Nat}

/-- **One block of four.** -/
theorem block_step (hp : Placed code k) {st : MachineState} {rk : E} {L : Nat → E}
    {lo hi : BitVec 64} (hpc : st.pc = Host.addrOf (k + 64))
    (hr9 : reg st.data .r9 = lo + 64#64) (hrbp : reg st.data .r9 + reg st.data .rbp = hi + 64#64)
    (htab : TableReg st.data.zmms) (hrk : RkRegs (ProverAsm.Mle.F192.ofE rk) st.data.zmms)
    (hL : ∀ e < 4, EAt st.data.dmem (lo + BitVec.ofNat 64 (24 * e)) (L e))
    (hhi : Mapped st.data.dmem hi 96) (hnlo : NoWrap lo 96) (hnhi : NoWrap hi 96)
    (hap : Apart lo 96 hi 96) :
    Eventually (step1 Host.exe) (fun st' ↦
      (st'.pc = Host.addrOf (k + 64) ∧ reg st.data .r13 - 1#64 ≠ 0#64 ∨
        st'.pc = Host.addrOf (k + 160) ∧ reg st.data .r13 - 1#64 = 0#64) ∧
      (∀ q ∈ blockKept, reg st'.data q = reg st.data q) ∧
      reg st'.data .r9 = reg st.data .r9 + 96#64 ∧ reg st'.data .r13 = reg st.data .r13 - 1#64 ∧
      TableReg st'.data.zmms ∧ RkRegs (ProverAsm.Mle.F192.ofE rk) st'.data.zmms ∧
      (∀ e < 4, EAt st'.data.dmem (lo + BitVec.ofNat 64 (24 * e)) (L e + rk * L e)) ∧
      (∀ e < 4, EAt st'.data.dmem (hi + BitVec.ofNat 64 (24 * e)) (rk * L e)) ∧
      (∀ p, ¬ InRange lo 96 p → ¬ InRange hi 96 p → st'.data.dmem.get? p = st.data.dmem.get? p))
      st := by
  let H := ProverAsm.Mle.F192.ofE rk
  let L' : Nat → F192 := fun e ↦ ProverAsm.Mle.F192.ofE (L e)
  let env : Env := Env.ofMachine st.data [(lo, 96), (hi, 96)] (spillVar H L')
  have hmlo : Mapped st.data.dmem lo 96 := fun i hi ↦ by
    have := (hL (i / 24) (by omega)).mapped (i % 24) (by omega)
    rwa [BitVec.add_assoc, ← BitVec.ofNat_add, show 24 * (i / 24) + i % 24 = i by omega] at this
  have hwf : env.WF :=
    Env.wf_of ⟨⟨hmlo, hnlo⟩, ⟨hhi, hnhi⟩, trivial⟩ (List.pairwise_pair.mpr hap)
  have hm0 : Match env (init [96, 96] [] [] [] [(.reg .r9, 0, 64), (hiAddrS, 1, 64)]) st.data := by
    refine match_ofMachine ⟨rfl, rfl, trivial⟩ trivial trivial trivial ⟨?_, ?_, trivial⟩
    · show reg st.data .r9 = lo + BitVec.ofInt 64 64
      exact hr9
    · show hiAddrS.eval env = hi + BitVec.ofInt 64 64
      rw [hiAddrS, eval_mkAdd64, eval_mkBin]
      show reg st.data .r9 + BinOp.apply .mul .W64 (reg st.data .rbp) (BitVec.ofNat 64 1) =
        hi + BitVec.ofInt 64 64
      simp only [BinOp.apply, low_W64, ext_W64, BitVec.mul_one]
      exact hrbp
  obtain ⟨p5, p6, p7, p8, p9, p10⟩ := hrk
  have hm : Match env blockS st.data :=
    ((((((hm0.withVReg .mm1 (vecOk_table htab)).withVReg .mm5 (vecOk_packed p5 rfl)).withVReg .mm6
      (vecOk_packed p6 rfl)).withVReg .mm7 (vecOk_packed p7 rfl)).withVReg .mm8
      (vecOk_packed p8 rfl)).withVReg .mm9 (vecOk_packed p9 rfl)).withVReg .mm10
      (vecOk_packed p10 rfl)
  have ha : BAtoms env H L' :=
    { r5 := p5.1, r6 := p6.1, r7 := p7.1, r8 := p8.1, r9 := p9.1, r10 := p10.1
      ld := fun e he ↦ load_of_EAt (env := env) (r := 0) (hL e he)
      vars := fun _ _ ↦ rfl }
  obtain ⟨la, lb, lc, ld⟩ := lookups_out
  obtain ⟨y1, y5, y6, y7, y8, y9, y10, hkeep, h9, h13⟩ := block_out
  refine walk_then hp wG0 hwf.toWFRo (by simp [AllOf, Stop.RetOk]) hpc hm ⟨fun st1 h ↦ ?_, trivial⟩
  obtain ⟨hm1, -, hpc1⟩ := h
  refine walk_then hp wG1 hwf.toWFRo (by simp [AllOf, Stop.RetOk]) hpc1
    (Match.lookupVars4 hm1 la (mask0_eval ha) fun j hj ↦ ha.vars (0 + j) (by omega))
    ⟨fun st2 h ↦ ?_, trivial⟩
  obtain ⟨hm2, -, hpc2⟩ := h
  refine walk_then hp wG2 hwf.toWFRo (by simp [AllOf, Stop.RetOk]) hpc2
    (Match.lookupVars4 hm2 lb (mask1_eval ha) fun j hj ↦ ha.vars (4 + j) (by omega))
    ⟨fun st3 h ↦ ?_, trivial⟩
  obtain ⟨hm3, -, hpc3⟩ := h
  refine walk_then hp wG3 hwf.toWFRo (by simp [AllOf, Stop.RetOk]) hpc3
    (Match.lookupVars4 hm3 lc (mask2_eval ha) fun j hj ↦ ha.vars (8 + j) (by omega))
    ⟨fun st4 h ↦ ?_, trivial⟩
  obtain ⟨hm4, -, hpc4⟩ := h
  -- The common part of the two leaves.
  have post : ∀ st5 : MachineState, Match env wG4.S0 st5.data →
      (∀ q ∈ blockKept, reg st5.data q = reg st.data q) ∧
      reg st5.data .r9 = reg st.data .r9 + 96#64 ∧ reg st5.data .r13 = reg st.data .r13 - 1#64 ∧
      TableReg st5.data.zmms ∧ RkRegs H st5.data.zmms ∧
      (∀ e < 4, EAt st5.data.dmem (lo + BitVec.ofNat 64 (24 * e)) (L e + rk * L e)) ∧
      (∀ e < 4, EAt st5.data.dmem (hi + BitVec.ofNat 64 (24 * e)) (rk * L e)) ∧
      (∀ p, ¬ InRange lo 96 p → ¬ InRange hi 96 p →
        st5.data.dmem.get? p = st.data.dmem.get? p) := by
    intro st5 hm5
    refine ⟨fun q hq ↦ ProverX64V3Clmul.Pool.GPowers.reg_of_keepsAll
        (fun r v h ↦ hm5.regs r v h) hkeep hq, ?_, ?_, table_of_vecOk (hm5.vregs _ _ y1),
      ⟨packed_of_vecOk (hm5.vregs _ _ y5) p5 rfl, packed_of_vecOk (hm5.vregs _ _ y6) p6 rfl,
        packed_of_vecOk (hm5.vregs _ _ y7) p7 rfl, packed_of_vecOk (hm5.vregs _ _ y8) p8 rfl,
        packed_of_vecOk (hm5.vregs _ _ y9) p9 rfl, packed_of_vecOk (hm5.vregs _ _ y10) p10 rfl⟩,
      fun e he ↦ ?_, fun e he ↦ ?_, fun p hlo hhi' ↦ ?_⟩
    · refine (hm5.regs _ _ h9).trans ?_
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
      exact BitVec.add_comm _ _
    · refine (hm5.regs _ _ h13).trans ?_
      simp only [r13Dec, Sym.eval, BinOp.apply, low_W64, ext_W64]
      rfl
    · refine eAt_of_bytes fun i hi24 ↦ ?_
      rw [BitVec.add_assoc, ← BitVec.ofNat_add,
        hm5.mem 0 lo 96 rfl (24 * e + i) (by omega), memByte, (block_writes _ (by omega)).1]
      simp only [Option.some.injEq]
      rw [storeLo_eval ha ((24 * e + i) / 8) (by omega), show (24 * e + i) / 8 / 3 = e by omega,
        show (24 * e + i) / 8 % 3 = i / 8 by omega, show (24 * e + i) % 8 = i % 8 by omega,
        limb_ofE_add, ← mul_ofE]
    · refine eAt_of_bytes fun i hi24 ↦ ?_
      rw [BitVec.add_assoc, ← BitVec.ofNat_add,
        hm5.mem 1 hi 96 rfl (24 * e + i) (by omega), memByte, (block_writes _ (by omega)).2]
      simp only [Option.some.injEq]
      rw [storeHi_eval ha ((24 * e + i) / 8) (by omega), show (24 * e + i) / 8 / 3 = e by omega,
        show (24 * e + i) / 8 % 3 = i / 8 by omega, show (24 * e + i) % 8 = i % 8 by omega,
        ← mul_ofE]
    · refine hm5.outside p fun r b n hr ↦ ?_
      have hr2 : r < 2 := (List.getElem?_eq_some_iff.mp hr).1
      rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl
      · obtain ⟨rfl, rfl⟩ : b = lo ∧ n = 96 := by simpa [env] using hr.symm
        exact fun h ↦ hlo ((inRange_iff hnlo).mpr h)
      · obtain ⟨rfl, rfl⟩ : b = hi ∧ n = 96 := by simpa [env] using hr.symm
        exact fun h ↦ hhi' ((inRange_iff hnhi).mpr h)
  refine walk_then hp wG4 hwf.toWFRo (by simp [AllOf, Stop.RetOk]) hpc4
    (Match.lookupVars4 hm4 ld (mask3_eval ha) fun j hj ↦ ha.vars (12 + j) (by omega))
    ⟨fun st5 h ↦ ?_, fun st5 h ↦ ?_, trivial⟩
  · obtain ⟨hm5, hc, hpc5⟩ := h
    refine .done _ ⟨.inl ⟨hpc5, ?_⟩, post st5 hm5⟩
    simp only [CondsOk, AllOf, and_true] at hc
    change (!(BinOp.apply .sub .W64 (reg st.data .r13) (BitVec.ofNat 64 1) ==
      BitVec.ofNat 64 0)) = true at hc
    simpa [BinOp.apply] using hc
  · obtain ⟨hm5, hc, hpc5⟩ := h
    refine .done _ ⟨.inr ⟨hpc5, ?_⟩, post st5 hm5⟩
    simp only [CondsOk, AllOf, and_true] at hc
    change (!(BinOp.apply .sub .W64 (reg st.data .r13) (BitVec.ofNat 64 1) ==
      BitVec.ofNat 64 0)) = false at hc
    simpa [BinOp.apply] using hc

end

end ProverX64V3Clmul.Mle.FillDbl
