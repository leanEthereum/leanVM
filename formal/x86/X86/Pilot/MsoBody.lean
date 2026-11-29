module

public import X86.Pilot.MsoHead

/-!
# `multilinear::stack_offsets`: the scan's body, the loop, the contract

`iturn` (`wI`, `sizes[j]` region 1, `offsets[j]` region 2): a size other than the level's back to the head; the level's
gets `total` and `total += 1 << level`. `fromHead`: the passes, measured by `(mx + 1 - kk) (n + 1) + (n - j)`.
`spec`: the contract, given `vec![0; n]`'s.
-/

namespace X86.Pilot.Mso

open X86.Sym X86.Cfg X86.Code.F.Multilinear_stack_offsets X86.Alloc X86.AllocModel X86.Pilot.MallocKit
  X86.Pilot.ZeroedKit

@[expose] public section

theorem mu_lt {a n : Nat} (ha : 1 ≤ a) : (a - 1) * (n + 1) + n < a * (n + 1) := by
  obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
  rw [Nat.add_sub_cancel, Nat.succ_mul]
  omega

variable [AllocModel] [Host]

theorem iturn {k : Nat} (hp : Placed code k) {m : MachineData} (h : Pre m) {q : BitVec 64} {kk j : Nat}
    {st : MachineState} (hI : IH k m q kk j 47 st) (hj : j < nOf m) :
    Eventually (step1 Host.exe) (IH k m q kk (j + 1) 44) st := by
  have hx := hI.fix
  have h0 : nOf m ≠ 0 := by omega
  obtain ⟨hFm, -, hSm⟩ := fixMap h hx
  have hFn := (frameMap h).2
  obtain ⟨eW, eZ, eF, h1, h2, hE, hal⟩ := nums h
  obtain ⟨q0, qa, hF, hadd⟩ := hx.blk.2 h0
  have aQF : Apart q (8 * nOf m) (F m) 72 := AllocZeroed.fresh_apart hF (by omega) (frameMap h).1 (by decide) hFn
  have aQS : Apart q (8 * nOf m) (szP m) (8 * nOf m) :=
    AllocZeroed.fresh_apart hF (by omega) h.sMap (by omega) h.sNw
  have sN := h.sNw
  have sW := h.sW h0
  have n8 := h.n8
  have fN' := hFn
  have qN' := hF.1
  unfold NoWrap at sN fN' qN'
  unfold Apart at sW aQF aQS
  have hs8 : (szP m + BitVec.ofNat 64 (8 * j)).toNat = (szP m).toNat + 8 * j := toNat_add_ofNat _ _ (by omega)
  have hq8 : (q + BitVec.ofNat 64 (8 * j)).toNat = q.toNat + 8 * j := toNat_add_ofNat _ _ (by omega)
  have a01 : Apart (F m) 72 (szP m + BitVec.ofNat 64 (8 * j)) 8 := by unfold Apart; rw [hs8]; omega
  have a02 : Apart (F m) 72 (q + BitVec.ofNat 64 (8 * j)) 8 := by unfold Apart; rw [hq8]; omega
  have a12 : Apart (szP m + BitVec.ofNat 64 (8 * j)) 8 (q + BitVec.ofNat 64 (8 * j)) 8 := by
    unfold Apart; rw [hs8, hq8]; omega
  let E := Env.ofMachine st.data [(F m, 72), (szP m + BitVec.ofNat 64 (8 * j), 8),
    (q + BitVec.ofNat 64 (8 * j), 8)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨hFm, hFn⟩, ⟨hSm.shift (by omega), h.sNw.shift (by omega) (by omega)⟩,
    ⟨hF.2.2.1.shift (by omega), hF.1.shift (by omega) (by omega)⟩, trivial⟩
    (List.Pairwise.cons (by simp [a01, a02]) (List.pairwise_pair.mpr a12))
  have hm0 : Match E (init [72, 8, 8] [(.rsp, .ptr 0 8), (.r12, .ptr 1 0)]) st.data :=
    match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨hx.rsp.trans (eval_ptr rfl 8).symm, hI.r12.trans (ptr0 rfl).symm,
      trivial⟩ trivial trivial trivial
  have hm : Match E SI st.data :=
    hm0.withAlias (by
      show BinOp.apply .add .W64 (reg st.data .rsi) (BinOp.apply .mul .W64 (reg st.data .r10) (BitVec.ofNat 64 8)) =
        E.base 2 + BitVec.ofInt 64 0
      rw [Env.base_eq (b := q + BitVec.ofNat 64 (8 * j)) (n := 8) rfl, hI.rsi,
        endEq _ _ (c := j) (by rw [hI.r10, BitVec.toNat_ofNat]; omega)]
      exact (BitVec.add_zero _).symm)
  have hs : E.load 1 0 8 = sOf m j := by
    rw [load_eq (r := 1) rfl (hSm.shift (by omega)) (by decide), BitVec.add_zero]
    exact szKept h hx hj
  have hcmp : ∀ b : Bool, (SBool.not (SBool.cmp .eq .W64 (.load 1 0 8) (.reg .rax))).eval E = b →
      (b = true ↔ sOf m j ≠ lvOf m kk) := by
    intro b hb
    rw [← hb]
    show (!(CmpOp.apply .eq .W64 (E.load 1 0 8) (reg st.data .rax))) = true ↔ _
    simp only [CmpOp.apply, low_W64, hs, hI.rax, Bool.not_eq_true', beq_eq_false_iff_ne]
  have hbd : ∀ b : Bool, (SBool.not (SBool.cmp .ult .W64 (.reg .r10) (.reg .rdi))).eval E = b →
      (b = true ↔ nOf m ≤ j) := by
    intro b hb
    rw [← hb]
    show (!(CmpOp.apply .ult .W64 (reg st.data .r10) (reg st.data .rdi))) = true ↔ _
    simp only [CmpOp.apply, low_W64, BitVec.ult, hI.r10, hI.rdi, Bool.not_eq_true', decide_eq_false_iff_not,
      BitVec.toNat_ofNat, Width.bits, Nat.reducePow]
    unfold nOf
    omega
  ok_split wI0_ok with sp0 r100 r120 kk0 ww0
  ok_split wI2_ok with cx2 sp2 r102 r122 kk2 o2 ww2 rg2
  have hr12 : (Sym.ptr 1 8).eval E = szP m + BitVec.ofNat 64 (8 * (j + 1)) := by
    refine (eval_ptr (r := 1) rfl 8).trans ?_
    rw [← add_ofNat_add, show 8 * (j + 1) = 8 * j + 8 by omega]
  have hr10 : BinOp.apply .add .W64 (reg st.data .r10) (BitVec.ofNat 64 1) = BitVec.ofNat 64 (j + 1) := by
    simp only [BinOp.apply, low_W64, ext_W64, hI.r10, BitVec.ofNat_add]
  refine walk_then hp wI hwf (by walk_ret) hI.pc hm ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ ?_,
    fun st' ⟨_, hc, _⟩ => ?_, fun st' ⟨hm', hc, hpc'⟩ => .done _ ?_, trivial⟩
  · -- another size: no store
    have hne := (hcmp _ hc.1).mp rfl
    have hcur : cur m kk (j + 1) = cur m kk j := by
      show stepJ (sOf m) (lvOf m kk) (cur m kk j) j = _
      simp only [stepJ, hne, ↓reduceIte]
    have hreg : ∀ r ∈ [Reg64.rax, .rcx, .rdx, .rbx, .rsi, .rdi, .rbp, .r8, .r9, .r13, .r14],
        reg st'.data r = reg st.data r := fun r hr => reg_all hm' kk0 hr
    obtain ⟨hfx', hf⟩ := hx.walk0 h hm' hwf ww0 ((reg_of hm' sp0).trans (by rw [hx.rsp]; exact eval_ptr rfl 8))
      (hreg .rbx (by simp)) (hreg .r14 (by simp)) fun r hr => hreg r (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; rcases hr with rfl | rfl <;> simp)
    refine ⟨hpc', hI.kle, by omega, hfx', (hreg .rax (by simp)).trans hI.rax, ?_, (hreg .rdx (by simp)).trans hI.rdx,
      (hreg .rsi (by simp)).trans hI.rsi, (hreg .rdi (by simp)).trans hI.rdi, (hreg .r8 (by simp)).trans hI.r8,
      (hreg .r9 (by simp)).trans hI.r9, (reg_of hm' r100).trans hr10, (reg_of hm' r120).trans hr12, fun t ht => ?_⟩
    · rw [hcur]; exact (hreg .rcx (by simp)).trans hI.rcx
    · rw [hcur]; exact (hf.word fun _ _ h => h).trans (hI.offs t ht)
  · -- the bounds check's trap
    exact absurd ((hbd _ hc.1).mp rfl) (by omega)
  · -- the level's size: the store
    have heq : sOf m j = lvOf m kk := by
      have := hcmp _ hc.2.1
      simp only [Bool.false_eq_true, false_iff, ne_eq, Decidable.not_not] at this
      exact this
    have hcur : cur m kk (j + 1) = ⟨fun t => if t = j then (cur m kk j).tot else (cur m kk j).offs t,
        (cur m kk j).tot + pow2 (lvOf m kk)⟩ := by
      show stepJ (sOf m) (lvOf m kk) (cur m kk j) j = _
      simp only [stepJ, heq, ↓reduceIte]
    have hreg : ∀ r ∈ [Reg64.rax, .rdx, .rbx, .rsi, .rdi, .rbp, .r8, .r9, .r13, .r14],
        reg st'.data r = reg st.data r := fun r hr => reg_all hm' kk2 hr
    have hfs : SameOutside st.data.dmem st'.data.dmem (InRange (q + BitVec.ofNat 64 (8 * j)) 8) := by
      have hr := hm'.sameOutside_range hwf ww2 (r := 2) (sz := 8) (lo := 0) (hi := 8) rfl
        (hF.1.shift (by omega) (by omega)) (by decide)
      simp only [BitVec.add_zero, Nat.sub_zero] at hr
      exact hr
    have hfx' := hx.mem h (hfs.mono fun a ha => by revert ha; range_omega) (hm'.kept hwf) hm'.df
      ((reg_of hm' sp2).trans (by rw [hx.rsp]; exact eval_ptr rfl 8)) (hreg .rbx (by simp)) (hreg .r14 (by simp))
      fun r hr => hreg r (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; rcases hr with rfl | rfl <;> simp)
    refine ⟨hpc', hI.kle, by omega, hfx', (hreg .rax (by simp)).trans hI.rax, ?_, (hreg .rdx (by simp)).trans hI.rdx,
      (hreg .rsi (by simp)).trans hI.rsi, (hreg .rdi (by simp)).trans hI.rdi, (hreg .r8 (by simp)).trans hI.r8,
      (hreg .r9 (by simp)).trans hI.r9, (reg_of hm' r102).trans hr10, (reg_of hm' r122).trans hr12, fun t ht => ?_⟩
    · rw [hcur]
      refine (reg_of hm' cx2).trans ?_
      show BinOp.apply .add .W64 (reg st.data .r9) (reg st.data .rcx) = _
      simp only [BinOp.apply, low_W64, ext_W64, hI.r9, hI.rcx]
      exact BitVec.add_comm _ _
    · rw [hcur]
      dsimp only
      by_cases htj : t = j
      · subst htj
        simp only [↓reduceIte]
        rw [show q + BitVec.ofNat 64 (8 * t) = q + BitVec.ofNat 64 (8 * t) + BitVec.ofNat 64 0 from
          (BitVec.add_zero _).symm, hm'.word hwf (r := 2) (sz := 8) (by rw [rg2]; rfl) rfl (by decide), o2]
        exact hI.rcx
      · simp only [htj, ↓reduceIte]
        refine (hfs.word fun i hi hx' => ?_).trans (hI.offs t ht)
        revert hx'
        have hqt : (q + BitVec.ofNat 64 (8 * t)).toNat = q.toNat + 8 * t := toNat_add_ofNat _ _ (by omega)
        rw [inRange_iff (hF.1.shift (by omega) (by omega)), hq8, toNat_add_ofNat _ _ (by omega), hqt]
        omega

/-- **From the head** to the return. -/
theorem fromHead {k : Nat} (hp : Placed code k) {m : MachineData} (h : Pre m) {q : BitVec 64} {kk j : Nat}
    {st : MachineState} (hI : IH k m q kk j 44 st) : Eventually (step1 Host.exe) (Ret m) st :=
  Sym.loop (Q := Ret m)
    (fun μ st => ∃ kk j, μ = (mxOf m + 1 - kk) * (nOf m + 1) + (nOf m - j) ∧ IH k m q kk j 44 st)
    (fun _ st ⟨kk, j, hμ, hI⟩ => Eventually.bind (hturn hp h hI) fun st' h' => by
      rcases h' with hr | ⟨hlt, hjn, hI'⟩ | ⟨hj, hB⟩
      · exact .done _ (.inl hr)
      · refine .done _ (.inr ⟨_, ?_, kk + 1, 0, rfl, hI'⟩)
        rw [hμ, hjn, show mxOf m + 1 - (kk + 1) = mxOf m + 1 - kk - 1 by omega, Nat.sub_zero, Nat.sub_self]
        have := mu_lt (a := mxOf m + 1 - kk) (n := nOf m) (by omega)
        omega
      · exact Eventually.mono (iturn hp h hB hj) fun st'' hI'' => .inr ⟨_, by
          rw [hμ]
          omega, kk, j + 1, rfl, hI''⟩)
    ⟨kk, j, rfl, hI⟩

/-- **The contract**, given `vec![0; n]`'s. -/
theorem spec {k : Nat} (hp : Placed code k) (hfe : Spec (Labels.label feL) FromElemU64.Pre FromElemU64.Post) :
    Spec (Host.addrOf k) Pre Post := fun _ h =>
  Eventually.bind (toHead hp hfe h) fun _ ⟨_, hI⟩ => fromHead hp h hI

end

end X86.Pilot.Mso
