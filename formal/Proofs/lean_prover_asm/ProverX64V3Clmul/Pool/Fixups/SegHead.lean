module

public import ProverX64V3Clmul.Pool.Fixups.SegLoop
public import ProverX64V3Clmul.Pool.Fixups.TaskHead

/-!
# A segment (x86-64)

`seg_spec`: from a segment's head (`L9`, directive `59`) with R13 at output `j` of the fixups'
layout, under the fixups' invariant (`FixupsInv`), the machine runs the segment's fixups (`segFix`)
and reaches the segment's end (`L33`, `284`) (`SegOut`); or it panics.

The run: `wSeg` (no fixup: the end; an empty overlay: a panic; else the output's words to the
registers and the frame, there `SegAt`), then `fixes_loop`.
-/

namespace ProverX64V3Clmul.Pool.Fixups

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Pool
open ProverX64V3Clmul.Execute.ExecuteRunClosure02
open ProverAsm.Runtime (EnvIn walk_thenIn WordAt AtStop FixupsLayout FixupsInv SegFixupsAt SegFixupsReads segReg
  fixupsJT addrOf)
open ProverAsm.Model.Segments (RawTable Over Segment)

@[expose] public section

/-- After a segment from `st0`: memory outside the frame its fixups' `rmw32`s `L` of `st0`'s, the
frame from region offset `160` (the saved registers and the return address), RSP, the frame mapped,
the direction flag, RAX, RBX, RCX, RSI, R12 and R13 as in `st0`. -/
structure SegOut (m st0 : MachineData) (L : List (BitVec 64 × Nat)) (st : MachineData) : Prop where
  out : ∀ q, ¬ InFrame m q → st.dmem.get? q = (rmws L st0.dmem).get? q
  hi : ∀ j, 160 ≤ j → j < 216 → st.dmem.get? (fr m j) = st0.dmem.get? (fr m j)
  rsp : rspOf st = stackBelow m 200
  frame : Mapped st.dmem (stackBelow m 208) 216
  df : st.df = st0.df
  regs : ∀ r ∈ [Reg64.rax, .rbx, .rcx, .rsi, .r12, .r13], reg st r = reg st0 r

end

public section

variable [Host] {k : Nat} {Rd Wr : BitVec 64 → Prop}

omit [Host] in
/-- A byte of output `j` is one of the outputs'. -/
theorem out_byte {F : FixupsLayout} (hL : F.base.toNat + 584 * F.L < 2 ^ 64) {j i : Nat}
    (hj : j < F.L) (hi : i < 584) :
    InRange F.base (584 * F.L) (F.out j + BitVec.ofNat 64 i) := by
  rw [FixupsLayout.out, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact inRange_self_add (by omega) (by omega)

/-- **A segment**: from its head, its end with its fixups' `rmw32`s, or a panic. -/
theorem seg_spec (hp : Placed code k) {m : MachineData} {fx : Nat → List (BitVec 64 × Nat)}
    {F : FixupsLayout} {st : MachineState} (hpc : st.pc = Host.addrOf (k + 59))
    (hrsp : rspOf st.data = stackBelow m 200) (hf : Mapped st.data.dmem (stackBelow m 208) 216)
    (hnf : NoWrap (stackBelow m 208) 216) (hfr : FrameIn Rd Wr m)
    (hinv : FixupsInv fx F st.data.dmem)
    (hR : ∀ p, F.J fx p → ¬ InFrame m p) {j : Nat} (hj : j < F.L)
    (hRd : ∀ p, F.Reads p → Rd p) (hRw : ∀ p, segReg fx j p → Rd p ∧ Wr p)
    (hr13 : reg st.data .r13 = F.out j) (hrbx : reg st.data .rbx = foldC) :
    Eventually (step1Acc Rd Wr Host.exe) (fun st' ↦ AtStop st' ∨
      (st'.pc = Host.addrOf (k + 284) ∧ SegOut m st.data (fx j) st'.data)) st := by
  obtain ⟨s, fp, ctrl, t, cp, nch, addr, hseg, hsr⟩ := hinv.segs j hj
  have hRf : ∀ p, F.Reads p → ¬ InFrame m p := fun p hp ↦ hR p (.inl hp)
  have hJs : ∀ p, F.segBytes p → p.toNat + 1 < 2 ^ 64 ∧ ¬ InFrame m p :=
    fun p hp ↦ ⟨hinv.low p (.inr (.inr (.inl hp))), hRf p (.inr (.inr (.inl hp)))⟩
  -- The output: region 1.
  have hreg := region_of (d := st.data.dmem) hnf (a := F.out j) (n := 584) (by decide)
    (fun i hi ↦ by
      have h := hinv.outs (584 * j + i) (by omega)
      rwa [FixupsLayout.out, BitVec.add_assoc, ← BitVec.ofNat_add])
    fun i hi ↦ ⟨hinv.low _ (.inr (.inl (out_byte hinv.outLow hj hi))),
      hRf _ (.inr (.inl (out_byte hinv.outLow hj hi)))⟩
  let env := fenv m st.data [(F.out j, 584)] [1]
  have hwf : env.WFRo := fenv_wf hf hnf (by simpa using hreg) (.inl (by simp))
  have hin : EnvIn Rd Wr env := fenv_in1 hfr fun i hi ↦ hRd _ (.inr (.inl (out_byte hinv.outLow hj hi)))
  have hb1 : env.base 1 = F.out j := fenv_base (r := 0) rfl
  have hld : ∀ {off v : Nat}, WordAt st.data.dmem (F.out j + BitVec.ofNat 64 off) 8 v →
      env.load 1 off 8 = BitVec.ofNat 64 v := fun h ↦ load_eval (by rw [hb1]; exact h)
  have hm : Match env segS st.data :=
    match_ofMachine_ro (ro := [1]) ⟨rfl, rfl, trivial⟩
      ⟨fenv_rsp hrsp, fenv_ptr (r := 0) rfl (by
        show reg st.data .r13 = _
        rw [hr13]; exact (BitVec.add_zero _).symm), trivial⟩ trivial trivial trivial
  have hn : env.load 1 328 8 = BitVec.ofNat 64 s.fixups.size := hld hseg.vecLen
  have hn64 : s.fixups.size < 2 ^ 64 := by have := hseg.fpLow; omega
  have hr13' : (Sym.ptr 1 0).eval env = reg st.data .r13 := by
    show env.base 1 + BitVec.ofInt 64 0 = _
    rw [hb1, hr13]; exact BitVec.add_zero _
  have hcNoFix : cNoFix.eval env = decide (s.fixups.size = 0) := by
    simp only [cNoFix, SBool.eval, Sym.eval, hn, CmpOp.apply, BinOp.apply, low_W64, ext_W64,
      BitVec.and_self]
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj]
    simp only [BitVec.toNat_ofNat]
    omega
  -- The counts' bytes are outside the frame.
  have hcnt : ∀ x ∈ fx j, ∀ p, InRange x.1 4 p → p.toNat + 1 < 2 ^ 64 ∧ ¬ InFrame m p :=
    fun x hx p hp ↦ ⟨hinv.low p (.inr (.inr (.inr ⟨j, hj, x, hx, hp⟩))), hR p (.inr ⟨j, hj, x, hx, hp⟩)⟩
  refine walk_thenIn hp wSeg_eq hwf hin (by simp [AllOf, Stop.RetOk]) hpc hm
    ⟨fun st1 ⟨hm1, hc1, hpc1⟩ ↦ ?_, fun st1 ⟨hm1, _, hpc1⟩ ↦ (panic_spec hp (by decide) hpc1
      (leaf_rsp hm1 wSeg_S1) (leaf_frame hm1 hwf hf) hnf hfr).monoR fun _ h ↦ .inl h,
      fun st1 ⟨hm1, hc1, hpc1⟩ ↦ ?_, trivial⟩
  · -- No fixup: the segment's end.
    simp only [CondsOk, AllOf, hcNoFix, and_true, decide_eq_true_eq] at hc1
    obtain ⟨hrsp1, hr131, hk1, hmem1⟩ := wSeg_S0
    have hnil : fx j = [] := by
      rw [hseg.list, List.ofFn_eq_nil_iff]
      exact hc1
    have hd1 := hm1.dmem_eq_ro hwf hmem1
    refine .done _ (.inr ⟨hpc1, fun q _ ↦ ?_, fun i _ _ ↦ by rw [hd1]; rfl, leaf_rsp hm1 hrsp1,
      fun i hi ↦ by rw [hd1]; exact hf i hi, hm1.df, fun r hr ↦ ?_⟩)
    · rw [hd1, hnil]; rfl
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
      · exact reg_of_keepsAll (fun r v h ↦ hm1.regs r v h) hk1 (by simp)
      · exact reg_of_keepsAll (fun r v h ↦ hm1.regs r v h) hk1 (by simp)
      · exact reg_of_keepsAll (fun r v h ↦ hm1.regs r v h) hk1 (by simp)
      · exact reg_of_keepsAll (fun r v h ↦ hm1.regs r v h) hk1 (by simp)
      · exact reg_of_keepsAll (fun r v h ↦ hm1.regs r v h) hk1 (by simp)
      · exact (hm1.regs .r13 _ hr131).trans hr13'
  -- The first fixup's head.
  simp only [CondsOk, AllOf, hcNoFix, and_true, decide_eq_false_iff_not] at hc1
  obtain ⟨-, hn0⟩ := hc1
  obtain ⟨hrsp1, hr131, hrbp1, hr81, hr91, hr101, hk1, hmem1⟩ := wSeg_S2
  have hlok : LeafOk wSeg.S2 64 160 [.rax, .rbx, .rcx, .rsi, .r12] = true := by
    simp only [LeafOk, Bool.and_eq_true, beq_iff_eq]
    refine ⟨⟨hrsp1, ?_⟩, hk1⟩
    rw [memIn, hmem1]
    decide
  obtain ⟨hrspA, hfA, houtA, hfrA, hkA, hdfA⟩ := leaf_std hwf hm1 hnf hf (by decide) hlok
  have h0 : env.regions[0]? = some (stackBelow m 208, 216) := rfl
  have hw8 : ∀ {off : Nat} {v : Sym}, off + 8 ≤ 216 →
      (∀ i < 8, findWrite 0 (off + i) segMem = some (v, i)) → ∀ {x : BitVec 64},
      v.eval env = x → WordAt st1.data.dmem (fr m off) 8 x.toNat := fun {_ _} hoff hw {x} hv ↦
    wordAt_of_write hm1 h0 hoff (by rw [hmem1]; exact hw)
      (by rw [hv, BitVec.ofNat_toNat, BitVec.setWidth_eq]) x.isLt (by decide)
  have hcp : ∀ tb < 6, (Sym.load 1 (56 + 32 * tb) 8).eval env = cp tb := fun tb htb ↦ by
    show env.load _ _ _ = _
    rw [hld (hseg.chunks tb htb).1, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hSeg : SegAt m st1.data.dmem (F.out j) s fp ctrl t cp nch addr (fx j) := by
    have hag : ∀ p, F.Reads p → st1.data.dmem.get? p = st.data.dmem.get? p :=
      fun p hp ↦ houtA p (hRf p hp)
    refine ⟨hseg.of_agree fun p hp ↦ hag p (.inr (.inr (.inl (hsr p hp)))), fun p hp ↦ hJs p (hsr p hp),
      fun i hi ↦ ?_, hinv.jtNw, fun q hq ↦ hRf _ (.inr (.inr (.inr (inRange_self_add hq (by decide))))),
      fun i hi ↦ ?_, fun tb htb h2 ↦ ?_, ?_, fun p hp i hi hin ↦ ?_⟩
    · obtain ⟨v, hv, he⟩ := hinv.jt i hi
      refine ⟨v, hv.of_agree fun q hq ↦ hag _ (.inr (.inr (.inr ?_))), he⟩
      rw [ProverAsm.Runtime.add_ofNat_ofNat _ rfl]
      exact inRange_self_add (by omega) (by decide)
    · have hx : (addr i, deltaOf s i hi) ∈ fx j := by
        rw [hseg.list, List.mem_ofFn]
        exact ⟨⟨i, hi⟩, rfl⟩
      refine ⟨fun q hq ↦ ?_, fun q hq ↦ hcnt _ hx _ (inRange_self_add hq (by decide))⟩
      rw [houtA _ (hcnt _ hx _ (inRange_self_add hq (by decide))).2]
      exact hinv.mapped j hj _ hx q hq
    · rcases (by omega : tb = 0 ∨ tb = 1 ∨ tb = 3 ∨ tb = 4 ∨ tb = 5) with
        rfl | rfl | rfl | rfl | rfl
      · exact hw8 (by decide) (fun i hi ↦ by interval_cases i <;> rfl) (hcp 0 (by decide))
      · exact hw8 (by decide) (fun i hi ↦ by interval_cases i <;> rfl) (hcp 1 (by decide))
      · exact hw8 (by decide) (fun i hi ↦ by interval_cases i <;> rfl) (hcp 3 (by decide))
      · exact hw8 (by decide) (fun i hi ↦ by interval_cases i <;> rfl) (hcp 4 (by decide))
      · exact hw8 (by decide) (fun i hi ↦ by interval_cases i <;> rfl) (hcp 5 (by decide))
    · refine hw8 (by decide) (fun i hi ↦ by interval_cases i <;> rfl) ?_
      simp only [Sym.eval]
      rw [hld hseg.vecPtr, hn, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      simp only [BinOp.apply, low_W64, ext_W64]
      congr 1
      rw [← BitVec.ofNat_mul, ← BitVec.ofNat_add, ← BitVec.ofNat_mul]
      congr 1
      omega
    · have hr : F.Reads p := by
        rcases hp with hp | hp
        · exact .inr (.inr (.inl (hsr p hp)))
        · exact .inr (.inr (.inr hp))
      have hx : (addr i, deltaOf s i hi) ∈ fx j := by
        rw [hseg.list, List.mem_ofFn]
        exact ⟨⟨i, hi⟩, rfl⟩
      exact hinv.apart p hr j hj ⟨_, hx, hin⟩
  have hSI : SegIn Rd Wr (F.out j) fp ctrl s.fixups.size t.mask cp nch addr :=
    ⟨fun p hp ↦ hRd p (hp.elim (fun hp ↦ .inr (.inr (.inl (hsr p hp)))) fun hp ↦ .inr (.inr (.inr hp))), fun i hi q hq ↦ hRw _ ⟨(addr i, deltaOf s i hi), by
      rw [hseg.list, List.mem_ofFn]
      exact ⟨⟨i, hi⟩, rfl⟩, inRange_self_add hq (by decide)⟩⟩
  have hreg1 : ∀ r ∈ [Reg64.rax, .rbx, .rcx, .rsi, .r12], reg st1.data r = reg st.data r := hkA
  have hld1 : ∀ {off : Nat} {x : BitVec 64}, WordAt st.data.dmem (F.out j + BitVec.ofNat 64 off) 8
      x.toNat → (Sym.load 1 off 8).eval env = x := fun h ↦ by
    show env.load _ _ _ = _
    rw [hld h, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hmaskW : WordAt st.data.dmem (F.out j + BitVec.ofNat 64 416) 8 t.mask := by
    have := hseg.table.mask
    rwa [ProverAsm.Runtime.add_ofNat_ofNat _ rfl] at this
  have hmaskLt := wordAt_lt hmaskW
  refine Eventually.bindR (fixes_loop hp hnf hfr hSI (s.fixups.size - 1) 0 st1 (by omega) hpc1 hrspA hfA
    hSeg ((hreg1 .rbx (by simp)).trans hrbx) ((hm1.regs .rbp _ hrbp1).trans (hld1 hseg.table.ptr))
    ((hm1.regs .r10 _ hr101).trans (by
      show env.load _ _ _ = _
      exact hld hmaskW))
    ((hm1.regs .r9 _ hr91).trans (hld1 (hseg.chunks 2 (by decide)).1))
    ((hm1.regs .r8 _ hr81).trans (by rw [hld1 hseg.vecPtr]; exact (BitVec.add_zero _).symm)))
    fun st' h' ↦ ?_
  rcases h' with h' | ⟨hpc', hS⟩
  · exact .done _ (.inl h')
  refine .done _ (.inr ⟨hpc', fun q hq ↦ ?_, fun i hi1 hi2 ↦ ?_, hS.rsp, hS.frame,
    hS.df.trans hdfA, fun r hr ↦ ?_⟩)
  · rw [hS.out q hq, List.drop_zero]
    exact rmws_out (fun x hx p hp ↦ (hcnt x hx p hp).2) houtA q hq
  · exact (hS.hi i (by omega) hi2).trans (hfrA i hi2 (.inr hi1))
  · have hseg' : r ∈ segKeep := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [segKeep]
    refine (hS.regs r hseg').trans ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hreg1 _ (by simp)
    · exact hreg1 _ (by simp)
    · exact hreg1 _ (by simp)
    · exact hreg1 _ (by simp)
    · exact hreg1 _ (by simp)
    · exact (hm1.regs .r13 _ hr131).trans hr13'

end

end ProverX64V3Clmul.Pool.Fixups
