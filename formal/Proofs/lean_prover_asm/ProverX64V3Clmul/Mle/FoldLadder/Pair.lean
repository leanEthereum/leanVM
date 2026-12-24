module

public import ProverX64V3Clmul.Mle.FoldLadder.Head

/-!
# `fold_ladder`'s run: one pair (x86-64)

`pair_step`: from `Pair` at pair `i`, the bounds checks (their panics never run: `2i + 1 < len`),
the pair's loads (`wInner`, region 0 the pair's 48 bytes), the interpolation on Kraken's semantics
(`ladder_spec`), the store of entry `i` (`wStore`, region 0 its 24 bytes): `Pair` at pair `i + 1`,
or `Next` after the last pair, the coordinate's pass done.
-/

namespace ProverX64V3Clmul.Mle.FoldLadder

open NativeRustcX64 NativeRustcX64.Sym LeanVM.Parameters ProverAsm.Runtime
open ProverX64V3Clmul.Field.MultilinearFoldLadder ProverX64V3Clmul.Pool
open ProverX64V3Clmul.Pool.GPowers (keepsAll reg_of_keepsAll)
open ProverX64V3Clmul.Mle.EqEval (EAt EsAt regs_get_low lane_get_xmm)
open ProverAsm.FieldE (F192 pair)
open ProverAsm.Mle (Buf foldLadder ladderPass)

public section

variable [Host] {k : Nat} {c : Call} {m1 : MachineData}

omit [Host] in
/-- A bounds check against `R10` or `R11` fails: `2i` is neither even below `len + 1` nor below
`len`. -/
theorem bound_ne {r : BitVec 64} {i N : Nat} (hr : r.toNat = 2 * N) (hi : 2 * i < 2 * N)
    (hlt : 2 * i < 2 ^ 64) : (r == BitVec.ofNat 64 (2 * i)) = false := by
  rw [beq_eq_false_iff_ne]
  intro e
  have := congrArg BitVec.toNat e
  rw [hr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at this
  omega

omit [Host] in
/-- The pairs' loop ends after the last pair. -/
theorem pair_beq {h i : Nat} (hh : 2 * h < 2 ^ 64) (hi : i < h) :
    (BitVec.ofNat 64 (2 * h) == BitVec.ofNat 64 2 + BitVec.ofNat 64 (2 * i)) = decide (i + 1 = h) := by
  rw [← BitVec.ofNat_add, show 2 + 2 * i = 2 * (i + 1) by ring]
  by_cases e : i + 1 = h
  · simp [e]
  · have hne : BitVec.ofNat 64 (2 * h) ≠ BitVec.ofNat 64 (2 * (i + 1)) := fun e' ↦ by
      have := congrArg BitVec.toNat e'
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hh,
        Nat.mod_eq_of_lt (by omega)] at this
      omega
    simp [e, hne]

/-- **One pair**: entry `i` the pair's interpolation; the next pair, or the next coordinate after
the last. -/
theorem pair_step (hp : Placed code k) (hdk : DfKept) (C : Ctx c m1) {j : Nat} {t : Buf E}
    {h i : Nat} {st : MachineState} (P : Pair k c m1 j t h i st) :
    Eventually (step1 Host.exe) (fun st' ↦ (i + 1 < h ∧ Pair k c m1 j t h (i + 1) st') ∨
      (i + 1 = h ∧ Next k c m1 j (ladderPass (c.ps[j]'P.hj) h t) h st')) st := by
  have hj := P.hj
  have hih := P.hi
  have hh := P.hh
  have hNW := C.tabNW
  have hlen := C.len_lt
  set p := c.ps[j]'hj with hp_def
  set lo := partPass p t i (2 * i) with hlo
  set hi := partPass p t i (2 * i + 1) with hhi
  -- The pair, region 0 of the loads.
  let a := c.buf + BitVec.ofNat 64 (24 * (2 * i))
  have ha24 : a + BitVec.ofNat 64 24 = c.buf + BitVec.ofNat 64 (24 * (2 * i + 1)) := by
    rw [addr_add]; congr 2
  have hElo : EAt st.data.dmem a lo := P.tab (2 * i) (by omega)
  have hEhi : EAt st.data.dmem (a + BitVec.ofNat 64 24) hi := ha24 ▸ P.tab (2 * i + 1) (by omega)
  have haN : a.toNat = c.buf.toNat + 24 * (2 * i) := Sym.toNat_add_ofNat _ _ (by omega)
  let env1 : Env := { Env.ofMachine st.data [(a, 48)] with roRegions := [0] }
  have hwf1 : env1.WFRo := by
    refine Env.wf_of_ro ⟨⟨fun q hq ↦ ?_, by show a.toNat + 48 ≤ 2 ^ 64; omega⟩, trivial⟩ ?_
    · show (st.data.dmem.get? (a + BitVec.ofNat 64 q)).isSome
      rcases Nat.lt_or_ge q 24 with hq' | hq'
      · exact EqEval.EAt.mapped hElo q hq'
      · have := EqEval.EAt.mapped hEhi (q - 24) (by omega)
        rwa [addr_add, show 24 + (q - 24) = q by omega] at this
    · intro q q' b b' n n' hq _ h1 _
      have : q < 1 := (List.getElem?_eq_some_iff.mp h1).1
      exact absurd (show q ∈ [0] by simp; omega) hq
  have hm1 : Match env1 innerS st.data := by
    have h0 := match_ofMachine_ro (m := st.data) (regions := [(a, 48)]) (vars := fun _ ↦ 0)
      (ret := 0) (ro := [0]) (sregions := [48]) (known := []) (labels := []) (bounds := [])
      (aliases := [(pairAddr, 0, 0)]) ⟨rfl, trivial⟩ trivial trivial trivial ⟨?_, trivial⟩
    · exact (((h0.withVReg .mm0 (vecOk_vreg .mm0)).withVReg .mm1 (vecOk_vreg .mm1)).withVReg .mm2
        (vecOk_vreg .mm2)).withVReg .mm3 (vecOk_vreg .mm3)
    · rw [pairAddr_eq]
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
      show reg st.data .r9 + reg st.data .r12 * BitVec.ofNat 64 2 = a + BitVec.ofInt 64 0
      rw [P.r9, P.r12, ← BitVec.ofNat_mul, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
      congr 2
      ring
  have hr10 : (env1.regs .r10).toNat = 2 * ((c.len + 1) / 2) := P.r10
  have hr11 : (env1.regs .r11).toNat = 2 * (c.len / 2) := P.r11
  have hrcx : env1.regs .rcx = BitVec.ofNat 64 (2 * i) := P.rcx
  refine Eventually.bind (walk_df hp hdk wInner hwf1 (fun lf hlf ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
    rcases hlf with rfl | rfl | rfl <;> trivial) P.pc hm1) fun st1 ⟨lf, hlf, hh1, hdf1⟩ ↦ ?_
  have hc10 : (SBool.cmp .eq .W64 (.reg .r10) (.reg .rcx)).eval env1 = false := by
    simp only [SBool.eval, CmpOp.apply, low_W64, Sym.eval, hrcx]
    exact bound_ne hr10 (by omega) (by omega)
  have hc11 : (SBool.cmp .eq .W64 (.reg .r11) (.reg .rcx)).eval env1 = false := by
    simp only [SBool.eval, CmpOp.apply, low_W64, Sym.eval, hrcx]
    exact bound_ne hr11 (by omega) (by omega)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
  rcases hlf with rfl | rfl | rfl
  · -- The bounds check of `2i` fails: never.
    obtain ⟨-, hc, -⟩ := hh1
    simp [CondsOk, AllOf, hc10] at hc
  · -- The bounds check of `2i + 1` fails: never.
    obtain ⟨-, hc, -⟩ := hh1
    simp [CondsOk, AllOf, hc11] at hc
  -- The pair loaded: on to the interpolation.
  obtain ⟨hm1', -, hpc1⟩ := hh1
  obtain ⟨hrbx, hrbp, l40, l41, l50, l51, l60, l61, hkeep1, hlanes1, hmem1⟩ := inner56
  have hd1 : st1.data.dmem = st.data.dmem := hm1'.dmem_eq_ro hwf1 hmem1
  have hk1 : ∀ q ∈ innerKept, reg st1.data q = reg st.data q :=
    fun q hq ↦ reg_of_keepsAll (fun r v h ↦ hm1'.regs r v h) hkeep1 hq
  have hz1 : ∀ q ∈ [RegMm.mm0, .mm1, .mm2, .mm3],
      st1.data.zmms.get (AvxReg.xmm q) = st.data.zmms.get (AvxReg.xmm q) :=
    fun q hq ↦ xmm_kept hm1' hlanes1 hq rfl
  obtain ⟨lo0, lo1, lo2⟩ := EAt.loadsAt (env := env1) (q := 0) (o := 0) (e := lo)
    (by show EAt st.data.dmem (a + BitVec.ofNat 64 0) lo
        rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact hElo)
  obtain ⟨hi0, hi1, hi2⟩ := EAt.loadsAt (env := env1) (q := 0) (o := 24) (e := hi) hEhi
  let pF := ProverAsm.Mle.F192.ofE p
  let loF := ProverAsm.Mle.F192.ofE lo
  let hiF := ProverAsm.Mle.F192.ofE hi
  let tF : F192 := ⟨loF.c0 ^^^ hiF.c0, loF.c1 ^^^ hiF.c1, hiF.c2 ^^^ loF.c2⟩
  have hx4 := xmm_of_lanes hm1' l40 l41
  have hx5 := xmm_of_lanes hm1' l50 l51
  have hx6 := xmm_of_lanes hm1' l60 l61
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, lo0, lo1, lo2, hi0, hi1, hi2] at hx4 hx5 hx6
  have hrbx' : reg st1.data .rbx = loF.c2 := (hm1'.regs .rbx _ hrbx).trans lo2
  have hrbp' : reg st1.data .rbp = tF.c2 := by
    refine (hm1'.regs .rbp _ hrbp).trans ?_
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
    rw [show (40 : Nat) = 24 + 16 from rfl, hi2, show (16 : Nat) = 0 + 16 from rfl, lo2]
  obtain ⟨d1, pc1⟩ := st1
  simp only [Stop.Ok] at hpc1 hd1 hk1 hz1 hx4 hx5 hx6 hrbx' hrbp' hdf1
  subst hpc1
  have hk56 : ladderProg.IsInfixAt Host.prog (k + 56) :=
    ladderProg_eq ▸ hp.1.slice' 56 39 (by rw [code_len]; decide)
  refine eventually_trans _ _ _ _ (eventually_of_directives hk56
    (Q := Eventually (step1 Host.exe) fun st' ↦ (i + 1 < h ∧ Pair k c m1 j t h (i + 1) st') ∨
      (i + 1 = h ∧ Next k c m1 j (ladderPass p h t) h st')) ?_) fun _ h ↦ h
  rw [ladderProg_length, sizesFrom_eq_ofFn]
  have hco := P.coord
  refine ladder_spec _ d1 _ _ _ pF loF tF ((hz1 .mm1 (by simp)).trans hco.1)
    ((hz1 .mm2 (by simp)).trans hco.2.1) ((hz1 .mm3 (by simp)).trans hco.2.2) hx4 hx5 hx6
    ((regs_get_low _ _).trans hrbx') ((regs_get_low _ _).trans hrbp')
    ((hz1 .mm0 (by simp)).trans P.xmm0) fun regs z sf hregs hz hval ↦ ?_
  have hfold := foldl_sizesFrom hk56
  rw [ladderProg_length, show k + 56 + 39 = k + 95 by omega, sizesFrom_eq_ofFn] at hfold
  simp only [Kraken.Effects.All]
  rw [hfold]
  -- After the interpolation, `d2`: entry `i`'s value in XMM4 and R13.
  generalize hd2 : ({ regs := regs, zmms := z, status := sf, df := d1.df, dmem := d1.dmem } :
    MachineData) = d2
  have hreg2 : ∀ q, q ≠ .r8 → q ≠ .r13 → q ≠ .rdx → reg d2 q = reg d1 q := fun q h1 h2 h3 ↦ by
    rw [← hd2]
    exact hregs q h1 h2 h3
  have hz2 : ∀ q ∈ [RegMm.mm0, .mm1, .mm2, .mm3], d2.zmms.get512 q = d1.zmms.get512 q := by
    intro q hq
    rw [← hd2]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> exact hz _ nofun nofun nofun nofun nofun nofun nofun
  have hdm2 : d2.dmem = st.data.dmem := by rw [← hd2]; exact hd1
  have hdf2 : d2.df = st.data.df := by rw [← hd2]; exact hdf1
  have hval2 : F192.toE ⟨lane64 (d2.zmms.get512 .mm4) 0, lane64 (d2.zmms.get512 .mm4) 1, reg d2 .r13⟩ =
      ProverAsm.Mle.interp lo hi p := by
    rw [← interp_site, ← hd2]
    simp only [lane_get_xmm _ _ 0 (by decide), lane_get_xmm _ _ 1 (by decide), regs_get_low] at hval
    rw [hval, ProverAsm.Mle.F192.toE_ofE, ProverAsm.Mle.F192.toE_ofE, toE_sum]
    simp only [loF, hiF, ProverAsm.Mle.F192.toE_ofE]
  -- The store: region 0 entry `i`.
  let b := c.buf + BitVec.ofNat 64 (24 * i)
  have hbN : b.toNat = c.buf.toNat + 24 * i := Sym.toNat_add_ofNat _ _ (by omega)
  let env2 : Env := Env.ofMachine d2 [(b, 24)]
  have hwf2 : env2.WF := by
    refine Env.wf_of ⟨⟨?_, by show b.toNat + 24 ≤ 2 ^ 64; omega⟩, trivial⟩
      (.cons (fun _ h ↦ absurd h List.not_mem_nil) .nil)
    show Mapped d2.dmem b 24
    rw [hdm2]
    exact EqEval.EAt.mapped (P.tab i (by omega))
  -- The registers the interpolation's three steps keep.
  have hkk1 : ∀ q ∈ innerKept, q ≠ .r8 → q ≠ .r13 → q ≠ .rdx → reg d2 q = reg st.data q :=
    fun q hq h1 h2 h3 ↦ (hreg2 q h1 h2 h3).trans (hk1 q hq)
  have hm2 : Match env2 storeS d2 := by
    have h0 := match_ofMachine (m := d2) (regions := [(b, 24)]) (vars := fun _ ↦ 0) (ret := 0)
      (sregions := [24]) (known := []) (labels := []) (bounds := []) (aliases := [(outAddr, 0, 0)])
      ⟨rfl, trivial⟩ trivial trivial trivial ⟨?_, trivial⟩
    · exact ((((h0.withVReg .mm0 (vecOk_vreg .mm0)).withVReg .mm1 (vecOk_vreg .mm1)).withVReg .mm2
        (vecOk_vreg .mm2)).withVReg .mm3 (vecOk_vreg .mm3)).withVReg .mm4 (vecOk_vreg .mm4)
    · rw [outAddr_eq]
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
      show reg d2 .r9 + reg d2 .r12 = b + BitVec.ofInt 64 0
      rw [hkk1 .r9 (by simp [innerKept]) nofun nofun nofun, hkk1 .r12 (by simp [innerKept]) nofun nofun nofun,
        P.r9, P.r12, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  refine Eventually.bind (walk_df hp hdk wStore hwf2.toWFRo (fun lf hlf ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
    rcases hlf with rfl | rfl <;> trivial) rfl hm2) fun st2 ⟨lf, hlf, hh2, hdf3⟩ ↦ .done _ ?_
  obtain ⟨hmemS, hrcx2, hr122, hkeep2, hlanes2⟩ := store_ok wStore.S0 (by simp)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
  have hS : lf.S = wStore.S0 := by rcases hlf with rfl | rfl <;> rfl
  obtain ⟨hm2', hc, hpc2⟩ := hh2
  rw [hS] at hm2'
  have hk2 : ∀ q ∈ [Reg64.rsp, .rax, .rsi, .rdi, .r9, .r10, .r11, .r14, .r15],
      reg st2.data q = reg st.data q := fun q hq ↦ by
    refine (reg_of_keepsAll (fun r v h ↦ hm2'.regs r v h) hkeep2 hq).trans ?_
    refine hkk1 q ?_ ?_ ?_ ?_ <;> revert hq <;> cases q <;> simp [innerKept]
  have hz3 : ∀ q ∈ [RegMm.mm0, .mm1, .mm2, .mm3],
      st2.data.zmms.get (AvxReg.xmm q) = st.data.zmms.get (AvxReg.xmm q) := fun q hq ↦ by
    rw [xmm_kept hm2' hlanes2 hq rfl, EqEval.get_xmm, EqEval.get_xmm, hz2 q hq, ← EqEval.get_xmm,
      ← EqEval.get_xmm]
    exact hz1 q hq
  have hd3 : ∀ a, ¬ InRange b 24 a → st2.data.dmem.get? a = d2.dmem.get? a := fun a ha ↦
    hm2'.get?_mem0 hwf2 (not_written (r := 0) rfl (by omega) (by rw [hmemS]; exact store_within) ha)
  have hEnew : EAt st2.data.dmem b (ProverAsm.Mle.interp lo hi p) := by
    rw [← hval2]
    exact eAt_of_writes hm2' (r := 0) (b := b) rfl
      (v := fun j ↦ if j = 0 then .vreg .mm4 0 else if j = 1 then .vreg .mm4 1 else .reg .r13)
      (by rw [hmemS]; exact store_find)
  have htab2 : BufAt st2.data.dmem c.buf c.len (partPass p t (i + 1)) := by
    rw [← partPass_succ]
    exact BufAt.store hNW (by omega) (by rw [hdm2]; exact P.tab) hEnew hd3
  have hrcx' : reg d2 .rcx = BitVec.ofNat 64 (2 * i) :=
    (hkk1 .rcx (by simp [innerKept]) nofun nofun nofun).trans P.rcx
  have hr12' : reg d2 .r12 = BitVec.ofNat 64 (24 * i) :=
    (hkk1 .r12 (by simp [innerKept]) nofun nofun nofun).trans P.r12
  have hr15' : reg d2 .r15 = BitVec.ofNat 64 (2 * h) :=
    (hkk1 .r15 (by simp [innerKept]) nofun nofun nofun).trans P.r15
  have hcond : (SBool.not (.cmp .eq .W64 (.reg .r15) (.bin .add .W64 (.lit 2) (.reg .rcx)))).eval env2 =
      !decide (i + 1 = h) := by
    simp only [SBool.eval, CmpOp.apply, low_W64, Sym.eval, BinOp.apply, ext_W64]
    rw [show env2.regs .r15 = reg d2 .r15 from rfl, show env2.regs .rcx = reg d2 .rcx from rfl, hr15',
      hrcx', pair_beq (by omega) hih]
  have B : Base c m1 st2 := ⟨⟨(hk2 .rsp (by simp)).trans P.rsp, (hk2 .rsi (by simp)).trans P.rsi,
    by rw [hdf3, hdf2]; exact P.df,
    fun a ha ↦ (hd3 a fun h' ↦ ha (inRange_of_sub hNW (by omega) (by omega) h')).trans
      (by rw [hdm2]; exact P.same a ha),
    fun a ha ↦ hm2'.kept hwf2 a (by show (d2.dmem.get? a).isSome; rw [hdm2]; exact P.kept a ha)⟩,
    (hk2 .rdi (by simp)).trans P.rdi, (hk2 .r9 (by simp)).trans P.r9,
    by rw [hk2 .r10 (by simp)]; exact P.r10, by rw [hk2 .r11 (by simp)]; exact P.r11,
    (hz3 .mm0 (by simp)).trans P.xmm0⟩
  rcases hlf with rfl | rfl <;> simp only [CondsOk, AllOf, hcond, and_true, Bool.not_eq_true',
    decide_eq_false_iff_not, Bool.not_eq_false', decide_eq_true_eq] at hc
  · -- The next pair.
    refine .inl ⟨by omega, ⟨B, hpc2, (hk2 .rax (by simp)).trans P.rax, hj, (hk2 .r14 (by simp)).trans P.r14,
      (hk2 .r15 (by simp)).trans P.r15, ?_, ?_, by omega, hh, ?_, htab2, P.model⟩⟩
    · refine (hm2'.regs .rcx _ hrcx2).trans ?_
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
      rw [show env2.regs .rcx = reg d2 .rcx from rfl, hrcx', ← BitVec.ofNat_add]
      congr 1
      ring
    · refine (hm2'.regs .r12 _ hr122).trans ?_
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
      rw [show env2.regs .r12 = reg d2 .r12 from rfl, hr12', ← BitVec.ofNat_add]
      congr 1
      ring
    · have hco := P.coord
      exact ⟨(hz3 .mm1 (by simp)).trans hco.1, (hz3 .mm2 (by simp)).trans hco.2.1,
        (hz3 .mm3 (by simp)).trans hco.2.2⟩
  · -- The coordinate's pass done.
    refine .inr ⟨hc, ⟨B, hpc2, (hk2 .rax (by simp)).trans P.rax, hj, (hk2 .r14 (by simp)).trans P.r14,
      ?_, P.model⟩⟩
    rw [← partPass_eq, ← hc]
    exact htab2

end

end ProverX64V3Clmul.Mle.FoldLadder
