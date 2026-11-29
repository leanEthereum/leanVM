module

public import X86.Pilot.MsoStart

/-!
# `multilinear::stack_offsets`: the largest size

`fromC` (`wC`): `sizes[0]`, then the head for `n = 1`, else the maximum's loop; `mturn` (`wM`): a turn of it, to the
next turn or the head. `toHead`: from the entry to the head at level 0, index 0.
-/

namespace X86.Pilot.Mso

open X86.Sym X86.Cfg X86.Code.F.Multilinear_stack_offsets X86.Alloc X86.AllocModel X86.Pilot.MallocKit
  X86.Pilot.ZeroedKit

@[expose] public section

variable [AllocModel] [Host]

omit [AllocModel] [Host] in
theorem stepEq [Labels] {E : Env} {i n : Nat} (hcx : E.regs .rcx = BitVec.ofNat 64 (n - 1))
    (hdx : E.regs .rdx = BitVec.ofNat 64 i) {b : Bool}
    (hb : (SBool.not (SBool.cmp .eq .W64 (.reg .rcx) (.bin .add .W64 (.reg .rdx) (.lit 1)))).eval E = b)
    (hi : i + 1 < n := by omega) (hn : n < 2 ^ 64 := by omega) : b = true ↔ i + 2 ≠ n := by
  rw [← hb]
  show (!(CmpOp.apply .eq .W64 (E.regs .rcx) (BinOp.apply .add .W64 (E.regs .rdx) (BitVec.ofNat 64 1)))) = true ↔ _
  simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, hcx, hdx, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq,
    ← BitVec.ofNat_add]
  rw [← BitVec.toNat_inj, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  constructor <;> intro h1 h2 <;> apply h1 <;> omega

omit [AllocModel] in
theorem cs2 {d d' : MachineData} {S : SState} {E : Env} (hm : Match E S d')
    (hk : (([Reg64.rbx, .rbp, .r13, .r14, .r15] : List Reg64).all fun q => S.reg q == some (.reg q)) = true)
    (hE : ∀ r, E.regs r = reg d r) : ∀ r ∈ [Reg64.rbx, .rbp, .r13, .r14, .r15], reg d' r = reg d r :=
  fun r hr => (reg_all hm hk hr).trans (hE r)

theorem fromC {k : Nat} (hp : Placed code k) {m : MachineData} (h : Pre m) {q : BitVec 64} {st : MachineState}
    (hC : At14 k m q st) : Eventually (step1 Host.exe) (fun st' => IH k m q 0 0 44 st' ∨ MH k m q 0 st') st := by
  have hx := hC.fix
  have h0 := hC.n0
  obtain ⟨hFm, -, hSm⟩ := fixMap h hx
  have hFn := (frameMap h).2
  obtain ⟨eW, eZ, eF, h1, h2, hE, hal⟩ := nums h
  have sN := h.sNw
  have sW := h.sW h0
  have n8 := h.n8
  have fN' := hFn
  unfold NoWrap at sN fN'
  unfold Apart at sW
  have aFS : Apart (F m) 72 (szP m) 8 := by unfold Apart; omega
  let E := Env.ofMachine st.data [(F m, 72), (szP m, 8)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨hFm, hFn⟩, ⟨hSm.mono (by omega), h.sNw.mono (by omega)⟩, trivial⟩
    (List.pairwise_pair.mpr aFS)
  have hm0 : Match E (init [72, 8] [(.rsp, .ptr 0 8)]) st.data :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hx.rsp.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
  have hm : Match E SC st.data :=
    hm0.withAlias (by
        show reg st.data .r14 = E.base 1 + BitVec.ofInt 64 0
        rw [Env.base_eq (b := szP m) (n := 8) rfl, hx.r14]
        exact (BitVec.add_zero _).symm)
  have hl : ∀ o, o + 8 ≤ 72 → E.load 0 o 8 = word st.data.dmem (F m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq rfl hFm ho
  have hs0 : E.load 1 0 8 = sOf m 0 :=
    (load_eq (r := 1) rfl (hSm.mono (by omega)) (by decide)).trans (szKept h hx (t := 0) (by omega))
  have hC0 := wC0_ok
  unfold atH at hC0
  ok_split hC0 with ax cx dx si di sp r8 r9 r10 r12 kk ww
  ok_split wC1_ok with ax1 cx1 dx1 sp1 kk1 ww1
  refine walk_then hp wC hwf (by walk_ret) hC.pc hm ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl ?_),
    fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr ?_), trivial⟩
  · have hn : (reg m .rdx).toNat = 1 := by leaf_nat hc [hC.r15]
    have hn' : nOf m = 1 := hn
    have hreg : ∀ r ∈ [Reg64.rbx, .rbp, .r13, .r14], reg st'.data r = reg st.data r := fun r hr => reg_all hm' kk hr
    obtain ⟨hfx', hf⟩ := hx.walk0 h hm' hwf ww ((reg_of hm' sp).trans (by rw [hx.rsp]; exact eval_ptr rfl 8))
      (hreg .rbx (by simp)) (hreg .r14 (by simp)) fun r hr => hreg r (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; rcases hr with rfl | rfl <;> simp)
    have hmx : maxTo (sOf m) (nOf m) = sOf m 0 := by rw [hn', maxTo_one]
    refine ih0 hpc' hfx' ((reg_of hm' ax).trans (hs0.trans hmx.symm)) (reg_of hm' cx) ?_
      ((reg_of hm' si).trans ((hl 16 (by decide)).trans hx.w16))
      ((reg_of hm' di).trans ((hl 24 (by decide)).trans hx.w24)) (reg_of hm' r8) ?_ (reg_of hm' r10)
      ((reg_of hm' r12).trans hx.r14) fun t ht => (hf.word fun _ _ h => h).trans (hC.zero t ht)
    · refine (reg_of hm' dx).trans ?_
      show BinOp.apply .add .W64 (reg st.data .r14) (BinOp.apply .mul .W64 (reg st.data .r15) (BitVec.ofNat 64 8)) =
        _
      rw [endEq _ _ (c := nOf m) (by rw [hC.r15]; rfl), hx.r14]
    · refine (reg_of hm' r9).trans ?_
      show BinOp.apply .shl .W64 1#64 (E.load 1 0 8) = _
      rw [shl_one, hs0, hmx]
  · have hn : (reg m .rdx).toNat ≠ 1 := by leaf_nat hc [hC.r15]
    have hreg := cs2 hm' kk1 fun _ => rfl
    obtain ⟨hfx', hf⟩ := hx.walk0 h hm' hwf ww1 ((reg_of hm' sp1).trans (by rw [hx.rsp]; exact eval_ptr rfl 8))
      (hreg .rbx (by simp)) (hreg .r14 (by simp)) fun r hr => hreg r (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; rcases hr with rfl | rfl <;> simp)
    have hn1 : 1 ≤ (reg m .rdx).toNat := by unfold nOf at h0; omega
    refine ⟨hpc', by unfold nOf at h0 ⊢; omega, hfx', (reg_of hm' ax1).trans (hs0.trans (maxTo_one _).symm), ?_,
      reg_of hm' dx1, (hreg .r15 (by simp)).trans hC.r15, fun t ht => (hf.word fun _ _ h => h).trans (hC.zero t ht)⟩
    refine (reg_of hm' cx1).trans ?_
    show BinOp.apply .shr .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551608)
      (BinOp.apply .mul .W64 (reg st.data .r15) (BitVec.ofNat 64 8))) (BitVec.ofNat 64 3) = _
    rw [hC.r15, rcxEq _ hn1 n8]
    rfl

theorem mturn {k : Nat} (hp : Placed code k) {m : MachineData} (h : Pre m) {q : BitVec 64} {i : Nat}
    {st : MachineState} (hM : MH k m q i st) :
    Eventually (step1 Host.exe) (fun st' => IH k m q 0 0 44 st' ∨ MH k m q (i + 1) st') st := by
  have hx := hM.fix
  have hlt := hM.lt
  have h0 : nOf m ≠ 0 := by omega
  obtain ⟨hFm, -, hSm⟩ := fixMap h hx
  have hFn := (frameMap h).2
  obtain ⟨eW, eZ, eF, h1, h2, hE, hal⟩ := nums h
  have sN := h.sNw
  have sW := h.sW h0
  have n8 := h.n8
  have fN' := hFn
  unfold NoWrap at sN fN'
  unfold Apart at sW
  have hi8 : (szP m + BitVec.ofNat 64 (8 * i)).toNat = (szP m).toNat + 8 * i := toNat_add_ofNat _ _ (by omega)
  have aFS : Apart (F m) 72 (szP m + BitVec.ofNat 64 (8 * i)) 16 := by unfold Apart; rw [hi8]; omega
  let E := Env.ofMachine st.data [(F m, 72), (szP m + BitVec.ofNat 64 (8 * i), 16)] (fun _ => 0) 0
  have hwf : E.WF :=
    Env.wf_of ⟨⟨hFm, hFn⟩, ⟨hSm.shift (by omega), h.sNw.shift (by omega) (by omega)⟩, trivial⟩
      (List.pairwise_pair.mpr aFS)
  have hm0 : Match E (init [72, 16] [(.rsp, .ptr 0 8)]) st.data :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hx.rsp.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
  have hdx : (reg st.data .rdx).toNat = i := by rw [hM.rdx, BitVec.toNat_ofNat]; omega
  have hm : Match E SM st.data :=
    hm0.withAlias (by
      show BinOp.apply .add .W64 (reg st.data .r14) (BinOp.apply .mul .W64 (reg st.data .rdx) (BitVec.ofNat 64 8)) =
        E.base 1 + BitVec.ofInt 64 0
      rw [Env.base_eq (b := szP m + BitVec.ofNat 64 (8 * i)) (n := 16) rfl, hx.r14, endEq _ _ hdx]
      exact (BitVec.add_zero _).symm)
  have hl : ∀ o, o + 8 ≤ 72 → E.load 0 o 8 = word st.data.dmem (F m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq rfl hFm ho
  have hs1 : E.load 1 8 8 = sOf m (i + 1) := by
    rw [load_eq (r := 1) rfl (hSm.shift (by omega)) (by decide), ← add_ofNat_add,
      show 8 * i + 8 = 8 * (i + 1) by omega]
    exact szKept h hx (by omega)
  have hmx : mxS.eval E = maxTo (sOf m) (i + 2) := mxS_eval hM.rax hs1
  have hM1 := wM1_ok
  unfold atH at hM1
  ok_split wM0_ok with ax0 dx0 sp0 kk0 ww0
  ok_split hM1 with ax cx dx si di sp r8 r9 r10 r12 kk ww
  refine walk_then hp wM hwf (by walk_ret) hM.pc hm ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr ?_),
    fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl ?_), trivial⟩
  · have hn : i + 2 < nOf m := by
      have := (stepEq (E := E) hM.rcx hM.rdx hc.1).mp rfl
      omega
    have hreg : ∀ r ∈ [Reg64.rcx, .rbx, .rbp, .r13, .r14, .r15], reg st'.data r = reg st.data r :=
      fun r hr => reg_all hm' kk0 hr
    obtain ⟨hfx', hf⟩ := hx.walk0 h hm' hwf ww0 ((reg_of hm' sp0).trans (by rw [hx.rsp]; exact eval_ptr rfl 8))
      (hreg .rbx (by simp)) (hreg .r14 (by simp)) fun r hr => hreg r (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; rcases hr with rfl | rfl <;> simp)
    refine ⟨hpc', hn, hfx', (reg_of hm' ax0).trans hmx, (hreg .rcx (by simp)).trans hM.rcx, ?_,
      (hreg .r15 (by simp)).trans hM.r15, fun t ht => (hf.word fun _ _ h => h).trans (hM.zero t ht)⟩
    refine (reg_of hm' dx0).trans ?_
    show BinOp.apply .add .W64 (reg st.data .rdx) (BitVec.ofNat 64 1) = _
    simp only [BinOp.apply, low_W64, ext_W64, hM.rdx, BitVec.ofNat_add]
  · have hn : i + 2 = nOf m := by
      have := stepEq (E := E) hM.rcx hM.rdx hc.1
      simp only [Bool.false_eq_true, false_iff, ne_eq, Decidable.not_not] at this
      exact this
    have hreg : ∀ r ∈ [Reg64.rbx, .rbp, .r13, .r14], reg st'.data r = reg st.data r := fun r hr => reg_all hm' kk hr
    obtain ⟨hfx', hf⟩ := hx.walk0 h hm' hwf ww ((reg_of hm' sp).trans (by rw [hx.rsp]; exact eval_ptr rfl 8))
      (hreg .rbx (by simp)) (hreg .r14 (by simp)) fun r hr => hreg r (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; rcases hr with rfl | rfl <;> simp)
    have hmx' : mxS.eval E = maxTo (sOf m) (nOf m) := by rw [hmx, hn]
    refine ih0 hpc' hfx' ((reg_of hm' ax).trans hmx') (reg_of hm' cx) ?_
      ((reg_of hm' si).trans ((hl 16 (by decide)).trans hx.w16))
      ((reg_of hm' di).trans ((hl 24 (by decide)).trans hx.w24)) (reg_of hm' r8) ?_ (reg_of hm' r10)
      ((reg_of hm' r12).trans hx.r14) fun t ht => (hf.word fun _ _ h => h).trans (hM.zero t ht)
    · refine (reg_of hm' dx).trans ?_
      show BinOp.apply .add .W64 (reg st.data .r14) (BinOp.apply .mul .W64 (reg st.data .r15) (BitVec.ofNat 64 8)) =
        _
      rw [endEq _ _ (c := nOf m) (by rw [hM.r15]; rfl), hx.r14]
    · refine (reg_of hm' r9).trans ?_
      show BinOp.apply .shl .W64 1#64 (mxS.eval E) = _
      rw [shl_one, hmx']

/-- **To the passes' head**, level 0, index 0. -/
theorem toHead {k : Nat} (hp : Placed code k) (hfe : Spec (Labels.label feL) FromElemU64.Pre FromElemU64.Post)
    {m : MachineData} (h : Pre m) :
    Eventually (step1 Host.exe) (fun st => ∃ q, IH k m q 0 0 44 st) ⟨m, Host.addrOf k⟩ :=
  Eventually.bind (toB hp hfe h) fun _ ⟨q, hB⟩ => Eventually.bind (fromB hp h hB) fun _ h1 =>
    h1.elim (fun hI => .done _ ⟨q, hI⟩) fun hC => Eventually.bind (fromC hp h hC) fun _ h2 =>
      h2.elim (fun hI => .done _ ⟨q, hI⟩) fun hM =>
      Sym.loop (Q := fun st => ∃ q, IH k m q 0 0 44 st) (fun n st => ∃ i, n = nOf m - i ∧ MH k m q i st)
        (fun _ _ ⟨i, hn, hM⟩ => Eventually.mono (mturn hp h hM) fun _ h' => h'.elim (fun hI => .inl ⟨q, hI⟩)
          fun hM' => .inr ⟨nOf m - (i + 1), by have := hM.lt; omega, i + 1, rfl, hM'⟩) ⟨0, rfl, hM⟩

end

end X86.Pilot.Mso
