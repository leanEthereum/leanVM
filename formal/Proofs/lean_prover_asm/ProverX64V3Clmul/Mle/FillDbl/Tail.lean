module

public import ProverX64V3Clmul.Mle.FillDbl.TailExec
public import ProverX64V3Clmul.Mle.FillDbl.Block
public import ProverX64V3Clmul.Mle.EqEval.Contract
public meta import ProverX64V3Clmul.Mle.EqEval.Contract
public meta import ProverAsm.FieldLanes64.Mul

/-!
# `fill_eq_doubling`'s tail on x86-64

**`tail_step`**: from the tail (`.LBB758_8`, directive 160) of a level of `h ∈ {1, 2}` entries per
half, R14 and RSI `h`, the coordinate `rk`'s limbs spilled to the frame (`RSP`, `RSP + 32`,
`RSP + 64`: `c1`, `c2`, `c0`) and in R12 and R15 (`c1`, `c0`), the table's 16 bytes at
`.LCPI758_1`, and `lo`'s `h` entries `L e` at RDX, the machine reaches `.LBB758_2` (directive 22)
with `out[h + e] = L e · rk` and `out[e] = L e + L e · rk`, every byte but `out[..2 h]`'s, the
registers of `tailKept`, RSP, RDX, R8 and the table in YMM1 as they were.

The run: the walks of `TailExec.lean`, each lookup's two lanes then taken as environment variables
(`Match.lookupVars2`), in the environment of the frame (region 0, read-only), `out[..2 h]`
(region 1) and the table (region 2, read-only).
-/

namespace ProverX64V3Clmul.Mle.FillDbl

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Field.MultilinearFillEqDoubling
open ProverX64V3Clmul.Pool.FillEq (noWrite limb)
open ProverX64V3Clmul.Mle.EqEval (EAt load_of_wordAt' ofNat_toNat_eq spillWord)
open ProverAsm.Runtime (WordAt addrOf)
open ProverAsm.FieldE (F192)
open LeanVM.Parameters

public section

/-! ## Lookups on XMM -/

/-- **The lookup's lane** on 128 bits: `Pool.FillEq.shuffle_lane`. -/
theorem shuffle_lane2 {M : BitVec 128} {s : Nat → BitVec 64}
    (hM : ∀ j < 2, lane64 M j = s j >>> 60) {j : Nat} (hj : j < 2) :
    lane64 (BitVec.shuffleBytes (w := .W128) (ProverAsm.FieldLanes64.gSpillTable .W128) M) j =
      ProverAsm.FieldLanes64.gSpill (s j >>> 60) := by
  let H : BitVec 128 := BitVec.ofLanes .W128 .W64 (fun q ↦ s q.val) (by decide)
  have hH : ∀ q < 2, H.lane 64 q = s q := fun q hq ↦
    ProverAsm.Lanes.lane_ofLanes .W128 .W64 _ _ q (by show q < 2; exact hq)
  have hM' : M = H.mapLanes .W64 (· >>> 60) (by decide) :=
    ProverAsm.Lanes.eq_of_lane_eq 64 2 fun q hq ↦ by
      rw [ProverAsm.Lanes.lane_mapLanes .W64 _ _ _ q (by show q < 2; exact hq)]
      show lane64 M q = H.lane 64 q >>> 60
      rw [hM q hq, hH q hq]
  rw [hM', lane64_eq_lane, ProverAsm.FieldLanes64.lane_gSpill H j (by show j < 2; exact hj),
    hH j hj]

variable [Kraken.Labels] {env : Env} {S : SState} {m : MachineData}

/-- **A lookup's two lanes as variables.** -/
theorem Match.lookupVars2 {r : RegMm} {M : List Sym} {s : Nat → BitVec 64} {i : Nat}
    (hm : Match env S m) (hT : VecOk env tableL (ProverAsm.FieldLanes64.gSpillTable .W128))
    (hr : S.vreg r = some (mkLanes 2 (shufLaneSym tableL M)))
    (hM : ∀ j < 2, (vlaneAt M j).eval env = s j >>> 60)
    (hv : ∀ j < 2, env.vars (i + j) = ProverAsm.FieldLanes64.gSpill (s j >>> 60)) :
    Match env (S.setVReg r (vars2 i)) m := by
  let Mv : BitVec 128 := BitVec.ofLanes .W128 .W64 (fun q ↦ s q.val >>> 60) (by decide)
  have hlane : ∀ q < 2, lane64 Mv q = s q >>> 60 := fun q hq ↦
    ProverAsm.Lanes.lane_ofLanes .W128 .W64 _ _ q (by show q < 2; exact hq)
  have hMv : VecOk env M Mv := fun j hj ↦ by
    have : j < 2 := by omega
    rw [hlane j this, hM j this]
  have hsh := vecOk_shuffleBytesSym (w := .W128) hT hMv
  refine hm.withVReg r fun j hj ↦ ?_
  have hz := hm.vregs r _ hr j hj
  rw [hz]
  by_cases h2 : j < 2
  · have hl : (vlaneAt (vars2 i) j).eval env = env.vars (i + j) := by interval_cases j <;> rfl
    have hs := hsh j (by show 64 * j < 128; omega)
    rw [vlaneAt_mkLanes, ite_pos (show j < vlanes .W128 from h2)] at hs
    rw [hl, hv j h2, vlaneAt_mkLanes, ite_pos h2, ← hs, shuffle_lane2 hlane h2]
  · have h0 : vlaneAt (vars2 i) j = .lit 0 := by
      unfold vlaneAt vars2
      rw [List.getD_eq_getElem?_getD,
        List.getElem?_eq_none (by simp only [List.length_cons, List.length_nil]; omega)]
      rfl
    rw [h0, vlaneAt_mkLanes, ite_neg h2]

end

/-! ## The tail -/

@[expose] public section

/-- What the tail of a level of `h` entries per half reads: the frame at `F` (the coordinate's
spills), `out` at `O` (`lo`'s entries `L e`), the table, and the registers. -/
structure TailAt [Kraken.Labels] (h : Nat) (rk : E) (L : Nat → E) (F O : BitVec 64)
    (st : MachineState) : Prop where
  rsp : reg st.data .rsp = F
  rdx : reg st.data .rdx = O
  r14 : reg st.data .r14 = BitVec.ofNat 64 h
  rsi : reg st.data .rsi = BitVec.ofNat 64 h
  r8 : reg st.data .r8 = BitVec.ofNat 64 maskR8
  r12 : reg st.data .r12 = (ProverAsm.Mle.F192.ofE rk).c1
  r15 : reg st.data .r15 = (ProverAsm.Mle.F192.ofE rk).c0
  f0 : WordAt st.data.dmem F 8 (ProverAsm.Mle.F192.ofE rk).c1.toNat
  f32 : WordAt st.data.dmem (F + 32#64) 8 (ProverAsm.Mle.F192.ofE rk).c2.toNat
  f64 : WordAt st.data.dmem (F + 64#64) 8 (ProverAsm.Mle.F192.ofE rk).c0.toNat
  frame : Mapped st.data.dmem F 160
  nwF : NoWrap F 160
  tab : TableReg st.data.zmms
  spill : WordAt st.data.dmem (addrOf spill16) 16 spillWord
  spillA : (addrOf spill16).toNat % 16 = 0
  nwT : NoWrap (addrOf spill16) 16
  lo : ∀ e < h, EAt st.data.dmem (O + BitVec.ofNat 64 (24 * e)) (L e)
  out : Mapped st.data.dmem O (48 * h)
  nwO : NoWrap O (48 * h)
  apF : Apart O (48 * h) F 160
  apT : Apart O (48 * h) (addrOf spill16) 16

/-- Where the tail ends: at `.LBB758_2`, `out[..2 h]` the level's, the rest as it was. -/
def TailPost (h : Nat) (rk : E) (L : Nat → E) (F O : BitVec 64) (st st' : MachineState) : Prop :=
  (∀ q ∈ tailKept, reg st'.data q = reg st.data q) ∧ reg st'.data .rsp = F ∧
    reg st'.data .rdx = O ∧ reg st'.data .r8 = BitVec.ofNat 64 maskR8 ∧ TableReg st'.data.zmms ∧
    (∀ e < h, EAt st'.data.dmem (O + BitVec.ofNat 64 (24 * e)) (L e + L e * rk)) ∧
    (∀ e < h, EAt st'.data.dmem (O + BitVec.ofNat 64 (24 * (h + e))) (L e * rk)) ∧
    (∀ p, ¬ InRange O (48 * h) p → st'.data.dmem.get? p = st.data.dmem.get? p) ∧
    Kept st.data.dmem st'.data.dmem

end

public section

/-- The environment of the tail. -/
abbrev tailEnv [Kraken.Labels] (h : Nat) (rk : E) (L : Nat → E) (F O : BitVec 64) (st : MachineState) : Env :=
  { Env.ofMachine st.data [(F, 160), (O, 48 * h), (addrOf spill16, 16)]
      (tSpillVar (ProverAsm.Mle.F192.ofE rk) fun e ↦ ProverAsm.Mle.F192.ofE (L e)) with
    roRegions := [0, 2] }

variable [Kraken.Labels] {h : Nat} {rk : E} {L : Nat → E} {F O : BitVec 64} {st : MachineState}

theorem TailAt.wf (ht : TailAt h rk L F O st) : (tailEnv h rk L F O st).WFRo := by
  refine Env.wf_of_ro ⟨⟨ht.frame, ht.nwF⟩, ⟨ht.out, ht.nwO⟩, ⟨ht.spill.1, ht.nwT⟩, trivial⟩ ?_
  intro r r' b b' n n' hr hne h1 h2
  have hr3 : r < 3 := (List.getElem?_eq_some_iff.mp h1).1
  have hr3' : r' < 3 := (List.getElem?_eq_some_iff.mp h2).1
  have hr1 : r = 1 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; omega
  subst hr1
  rcases (by omega : r' = 0 ∨ r' = 2) with rfl | rfl
  · simp [Env.ofMachine] at h1 h2
    obtain ⟨rfl, rfl⟩ := h1
    obtain ⟨rfl, rfl⟩ := h2
    exact ht.apF
  · simp [Env.ofMachine] at h1 h2
    obtain ⟨rfl, rfl⟩ := h1
    obtain ⟨rfl, rfl⟩ := h2
    exact ht.apT

theorem TailAt.vecOk_tableL (ht : TailAt h rk L F O st) :
    VecOk (tailEnv h rk L F O st) tableL (ProverAsm.FieldLanes64.gSpillTable .W128) := by
  obtain ⟨wlo, whi⟩ := ProverX64V3Clmul.Pool.GPowers.wordAt16 ht.spill
  have l0 : (tailEnv h rk L F O st).load 2 0 8 = BitVec.ofNat 64 (spillWord % 2 ^ 64) := by
    rw [ProverX64V3Clmul.Mle.EqEval.load_eq_wordOf']
    congr 1
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    exact wlo
  have l1 : (tailEnv h rk L F O st).load 2 8 8 = BitVec.ofNat 64 (spillWord / 2 ^ 64) := by
    rw [ProverX64V3Clmul.Mle.EqEval.load_eq_wordOf']
    exact congrArg _ whi
  intro j hj
  have : j < 2 := by simp only [AvxWidth.bits] at hj; omega
  interval_cases j
  · show _ = (tailEnv h rk L F O st).load 2 0 8
    rw [l0]
    decide +kernel
  · show _ = (tailEnv h rk L F O st).load 2 8 8
    rw [l1]
    decide +kernel

theorem TailAt.match (ht : TailAt h rk L F O st) :
    Match (tailEnv h rk L F O st) (tailS h) st.data := by
  have hm0 := match_ofMachine_ro (m := st.data) (regions := [(F, 160), (O, 48 * h),
      (addrOf spill16, 16)])
    (vars := tSpillVar (ProverAsm.Mle.F192.ofE rk) fun e ↦ ProverAsm.Mle.F192.ofE (L e))
    (ret := 0) (ro := [0, 2]) (sregions := [160, 48 * h, 16])
    (known := [(.rsp, .ptr 0 0), (.rdx, .ptr 1 0), (.r14, .lit h), (.rsi, .lit h),
      (.r8, .lit maskR8)]) (labels := [(spill16, 2)]) (bounds := [alignFact 2 16]) (aliases := [])
    ⟨rfl, rfl, rfl, trivial⟩
    ⟨by show reg st.data .rsp = F + BitVec.ofInt 64 0; simp [ht.rsp],
      by show reg st.data .rdx = O + BitVec.ofInt 64 0; simp [ht.rdx],
      ht.r14, ht.rsi, ht.r8, trivial⟩
    ⟨rfl, trivial⟩ ⟨?_, trivial⟩ trivial
  · exact hm0.withVReg .mm1 (ProverX64V3Clmul.Mle.FillDbl.vecOk_table ht.tab)
  · show ((BinOp.apply .and .W64 (addrOf spill16 + BitVec.ofInt 64 0)
      (BitVec.ofNat 64 15))).toNat < 1
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_and, BitVec.toNat_add,
      BitVec.toNat_ofNat]
    rw [show (15 : Nat) % 2 ^ 64 = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    have := ht.spillA
    simp
    omega

theorem TailAt.atoms (ht : TailAt h rk L F O st) :
    TAtoms (tailEnv h rk L F O st) (ProverAsm.Mle.F192.ofE rk)
      (fun e ↦ ProverAsm.Mle.F192.ofE (L e)) h where
  f0 := by
    rw [load_of_wordAt' (by
      show WordAt st.data.dmem (F + BitVec.ofNat 64 0) 8 _
      simpa using ht.f0), ofNat_toNat_eq]
  f32 := by
    rw [load_of_wordAt' (by show WordAt st.data.dmem (F + BitVec.ofNat 64 32) 8 _; exact ht.f32),
      ofNat_toNat_eq]
  f64 := by
    rw [load_of_wordAt' (by show WordAt st.data.dmem (F + BitVec.ofNat 64 64) 8 _; exact ht.f64),
      ofNat_toNat_eq]
  r12 := ht.r12
  r15 := ht.r15
  ld e he := load_of_EAt (env := tailEnv h rk L F O st) (r := 1) (ht.lo e he)
  vars _ _ := rfl

omit [Kraken.Labels] in
theorem limb_store (a b : E) (q : Nat) :
    limb (ProverAsm.Mle.F192.ofE a) q ^^^
        limb (ProverAsm.FieldE.mul (ProverAsm.Mle.F192.ofE a) (ProverAsm.Mle.F192.ofE b)) q =
      limb (ProverAsm.Mle.F192.ofE (a + a * b)) q := by
  rw [limb_ofE_add, mul_ofE]

/-- **Where the tail ends**, from its last walk's state `S`: the writes of `out`'s qwords (`idx`),
their values, and the registers. -/
theorem tail_post {S : SState} {idx : Nat → Nat} {st' : MachineState}
    (ht : TailAt h rk L F O st) (hm : Match (tailEnv h rk L F O st) S st'.data)
    (hw : ∀ i < 48 * h, findWrite 1 i S.mem = some ((S.mem.getD (idx (i / 8)) noWrite).v, i % 8))
    (hwr : ∀ w ∈ S.mem, w.r = 1 ∧ w.off + w.n ≤ 48 * h)
    (hv : ∀ e < h, ∀ q < 3,
      (S.mem.getD (idx (3 * e + q)) noWrite).v.eval (tailEnv h rk L F O st) =
        limb (ProverAsm.Mle.F192.ofE (L e)) q ^^^
          limb (ProverAsm.FieldE.mul (ProverAsm.Mle.F192.ofE (L e))
            (ProverAsm.Mle.F192.ofE rk)) q ∧
      (S.mem.getD (idx (3 * h + 3 * e + q)) noWrite).v.eval (tailEnv h rk L F O st) =
        limb (ProverAsm.FieldE.mul (ProverAsm.Mle.F192.ofE (L e)) (ProverAsm.Mle.F192.ofE rk)) q)
    (hout : S.vreg .mm1 = some spill4 ∧
      ProverX64V3Clmul.Pool.GPowers.keepsAll S tailKept = true ∧
      S.reg .rsp = some (.ptr 0 0) ∧ S.reg .rdx = some (.ptr 1 0) ∧
      S.reg .r8 = some (.lit maskR8)) :
    TailPost h rk L F O st st' := by
  obtain ⟨y1, hkeep, hsp, hdx, h8⟩ := hout
  have hwf := ht.wf
  refine ⟨fun q hq ↦ ProverX64V3Clmul.Pool.GPowers.reg_of_keepsAll (fun r v h ↦ hm.regs r v h)
      hkeep hq, ?_, ?_, ?_, table_of_vecOk (hm.vregs _ _ y1), fun e he ↦ ?_, fun e he ↦ ?_,
    fun p hp ↦ ?_, hm.kept_ro hwf⟩
  · refine (hm.regs _ _ hsp).trans ?_
    show F + BitVec.ofInt 64 0 = F
    simp
  · refine (hm.regs _ _ hdx).trans ?_
    show O + BitVec.ofInt 64 0 = O
    simp
  · exact hm.regs _ _ h8
  · refine eAt_of_bytes fun i hi24 ↦ ?_
    rw [BitVec.add_assoc, ← BitVec.ofNat_add,
      hm.mem 1 O (48 * h) rfl (24 * e + i) (by omega), memByte, hw _ (by omega)]
    simp only [Option.some.injEq]
    rw [show (24 * e + i) / 8 = 3 * e + i / 8 by omega, (hv e he (i / 8) (by omega)).1,
      show (24 * e + i) % 8 = i % 8 by omega, limb_store]
  · refine eAt_of_bytes fun i hi24 ↦ ?_
    rw [BitVec.add_assoc, ← BitVec.ofNat_add,
      hm.mem 1 O (48 * h) rfl (24 * (h + e) + i) (by omega), memByte, hw _ (by omega)]
    simp only [Option.some.injEq]
    rw [show (24 * (h + e) + i) / 8 = 3 * h + 3 * e + i / 8 by omega,
      (hv e he (i / 8) (by omega)).2, show (24 * (h + e) + i) % 8 = i % 8 by omega, mul_ofE]
  · refine hm.get?_mem0_ro hwf fun ⟨w, hwm, b, sz, hb, h1, h2⟩ ↦ hp ?_
    obtain ⟨hr, hn⟩ := hwr w hwm
    rw [hr] at hb
    simp [Env.ofMachine] at hb
    obtain ⟨rfl, rfl⟩ := hb
    exact (inRange_iff ht.nwO).mpr ⟨by omega, by omega⟩

end

public section

variable [Host] {k : Nat} {rk : E} {L : Nat → E} {F O : BitVec 64}

/-- **A tail of one entry.** -/
theorem tailA_step (hp : Placed code k) {st : MachineState} (hpc : st.pc = Host.addrOf (k + 160))
    (ht : TailAt 1 rk L F O st) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + 22) ∧
      TailPost 1 rk L F O st st') st := by
  have hwf := ht.wf
  have ha := ht.atoms
  have hT := ht.vecOk_tableL
  obtain ⟨la, lb⟩ := tlookupsA
  refine walk_then hp tGA0 hwf (by simp [AllOf, Stop.RetOk]) hpc ht.match ⟨fun st1 h ↦ ?_, trivial⟩
  obtain ⟨hm1, -, hpc1⟩ := h
  refine walk_then hp tGA1 hwf (by simp [AllOf, Stop.RetOk]) hpc1
    (Match.lookupVars2 hm1 hT la (tmaskA0_eval ha) fun j hj ↦ ha.vars (0 + j) (by omega))
    ⟨fun st2 h ↦ ?_, trivial⟩
  obtain ⟨hm2, -, hpc2⟩ := h
  refine walk_then hp tGA2 hwf (by simp [AllOf, Stop.RetOk]) hpc2
    (Match.lookupVars2 hm2 hT lb (tmaskA1_eval ha) fun j hj ↦ ha.vars (2 + j) (by omega))
    ⟨fun st3 h ↦ ?_, trivial⟩
  obtain ⟨hm3, -, hpc3⟩ := h
  refine .done _ ⟨hpc3, tail_post ht hm3 twritesA twrittenA (fun e he q hq ↦ ?_) tailOutA⟩
  obtain rfl : e = 0 := by omega
  simpa using storeA_eval ha q hq

/-- **A tail of two entries.** -/
theorem tailB_step (hp : Placed code k) {st : MachineState} (hpc : st.pc = Host.addrOf (k + 160))
    (ht : TailAt 2 rk L F O st) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + 22) ∧
      TailPost 2 rk L F O st st') st := by
  have hwf := ht.wf
  have ha := ht.atoms
  have hT := ht.vecOk_tableL
  obtain ⟨la, lb, lc, ld⟩ := tlookupsB
  refine walk_then hp tGB0 hwf (by simp [AllOf, Stop.RetOk]) hpc ht.match ⟨fun st1 h ↦ ?_, trivial⟩
  obtain ⟨hm1, -, hpc1⟩ := h
  refine walk_then hp tGB1 hwf (by simp [AllOf, Stop.RetOk]) hpc1
    (Match.lookupVars2 hm1 hT la (tmaskB0_eval ha) fun j hj ↦ ha.vars (0 + j) (by omega))
    ⟨fun st2 h ↦ ?_, trivial⟩
  obtain ⟨hm2, -, hpc2⟩ := h
  refine walk_then hp tGB2 hwf (by simp [AllOf, Stop.RetOk]) hpc2
    (Match.lookupVars2 hm2 hT lb (tmaskB1_eval ha) fun j hj ↦ ha.vars (2 + j) (by omega))
    ⟨fun st3 h ↦ ?_, trivial⟩
  obtain ⟨hm3, -, hpc3⟩ := h
  refine walk_then hp tGB3 hwf (by simp [AllOf, Stop.RetOk]) hpc3
    (Match.lookupVars2 hm3 hT lc (tmaskB2_eval ha) fun j hj ↦ ha.vars (4 + j) (by omega))
    ⟨fun st4 h ↦ ?_, trivial⟩
  obtain ⟨hm4, -, hpc4⟩ := h
  refine walk_then hp tGB4 hwf (by simp [AllOf, Stop.RetOk]) hpc4
    (Match.lookupVars2 hm4 hT ld (tmaskB3_eval ha) fun j hj ↦ ha.vars (6 + j) (by omega))
    ⟨fun st5 h ↦ ?_, trivial⟩
  obtain ⟨hm5, -, hpc5⟩ := h
  refine .done _ ⟨hpc5, tail_post ht hm5 twritesB twrittenB (fun e he q hq ↦ ?_) tailOutB⟩
  have := storeB_eval ha e he q hq
  rwa [show 3 * 2 + 3 * e + q = 6 + 3 * e + q by omega]

end

end ProverX64V3Clmul.Mle.FillDbl
