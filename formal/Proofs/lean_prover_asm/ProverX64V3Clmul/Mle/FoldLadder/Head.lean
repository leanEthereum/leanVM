module

public import ProverX64V3Clmul.Mle.FoldLadder.Inv

/-!
# `fold_ladder`'s run: the coordinates' head and the next coordinate (x86-64)

- `walk_df`: a walk's leaves, the direction flag kept.
- `head_step`: from `Head`, `len >>= 1`: `0` goes on to `Next` (the pass of no pair), else the
  coordinate's operands into XMM1 to XMM3 and `Pair` at the first pair.
- `next_step`: from `Next`, the next coordinate's `Head`, or `End` after the last.
-/

namespace ProverX64V3Clmul.Mle.FoldLadder

open NativeRustcX64 NativeRustcX64.Sym LeanVM.Parameters ProverAsm.Runtime
open ProverX64V3Clmul.Field.MultilinearFoldLadder
open ProverX64V3Clmul.Pool.GPowers (keepsAll reg_of_keepsAll)
open ProverX64V3Clmul.Mle.EqEval (EAt EsAt)
open ProverAsm.FieldE (F192 pair)
open ProverAsm.Mle (Buf foldLadder ladderPass)

public section

variable [Host] {k : Nat} {c : Call} {m1 : MachineData}

/-- **A walk's leaves**, with the direction flag kept. -/
theorem walk_df {code : List Directive} {jt : List (Nat × Nat)} {cuts : List Nat} (hp : Placed code k)
    (hdk : DfKept) {i : Nat} {S : SState} {lv : List Leaf} (hw : run code jt cuts i S = some lv)
    {env : Env} (hwf : env.WFRo) (hret : ∀ lf ∈ lv, lf.stop.RetOk env k) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + i)) (hm : Match env S st.data) :
    Eventually (step1 Host.exe)
      (fun st' ↦ ∃ lf ∈ lv, lf.Holds env k st' ∧ st'.data.df = st.data.df) st :=
  ((walk_cases hp hw hwf hret hpc hm (R := fun st' ↦ ∃ lf ∈ lv, lf.Holds env k st')
    fun lf hlf _ h ↦ .done _ ⟨lf, hlf, h⟩).dfKept hdk).mono fun _ ⟨⟨lf, hlf, h⟩, hdf⟩ ↦
      ⟨lf, hlf, h, hdf⟩

omit [Host] in
/-- `len >> 1` as the head computes it. -/
theorem shrS_eval [Kraken.Labels] {env : Env} {L : Nat} (h : env.regs .r14 = BitVec.ofNat 64 L)
    (hL : L < 2 ^ 64) : (Sym.bin .shr .W64 (.reg .r14) (.lit 1)).eval env = BitVec.ofNat 64 (L / 2) := by
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, h]
  rw [show shiftCount .W64 (BitVec.ofNat 64 1) = 1 from rfl]
  exact shr_one L hL

omit [Host] in
theorem ofNat_eq_zero {x : Nat} (h : x < 2 ^ 64) :
    (BitVec.ofNat 64 x == BitVec.ofNat 64 0) = decide (x = 0) := by
  by_cases hx : x = 0
  · simp [hx]
  · have : BitVec.ofNat 64 x ≠ BitVec.ofNat 64 0 := fun e ↦ by
      have := congrArg BitVec.toNat e
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h] at this
      exact hx this
    simp [hx, this]

/-- **The coordinates' head.** -/
theorem head_step (hp : Placed code k) (hdk : DfKept) (C : Ctx c m1) {j : Nat} {t : Buf E}
    {L : Nat} {st : MachineState} (H : Head k c m1 j t L st) :
    Eventually (step1 Host.exe) (fun st' ↦ (L / 2 = 0 ∧ Next k c m1 j t 0 st') ∨
      Pair k c m1 j t (L / 2) 0 st') st := by
  have hj := H.hj
  have hE := H.toFrm.pt C hj
  have hLt : L < 2 ^ 64 := by have := H.model.2; have := C.len_lt; omega
  let env : Env := { Env.ofMachine st.data [(c.pt j, 24)] with roRegions := [0] }
  have hwf : env.WFRo := by
    refine Env.wf_of_ro ⟨⟨EqEval.EAt.mapped hE, ?_⟩, trivial⟩ ?_
    · have := C.V.ptsNW
      unfold NoWrap
      rw [Sym.toNat_add_ofNat _ _ (by omega)]
      omega
    · intro q q' b b' n n' hq _ h1 _
      have : q < 1 := (List.getElem?_eq_some_iff.mp h1).1
      exact absurd (show q ∈ [0] by simp; omega) hq
  have hm : Match env headS st.data := by
    have h0 := match_ofMachine_ro (m := st.data) (regions := [(c.pt j, 24)]) (vars := fun _ ↦ 0)
      (ret := 0) (ro := [0]) (sregions := [24]) (known := []) (labels := []) (bounds := [])
      (aliases := [(.reg .rax, 0, 0)]) ⟨rfl, trivial⟩ trivial trivial trivial
      ⟨by show reg st.data .rax = c.pt j + BitVec.ofInt 64 0
          rw [H.rax, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero], trivial⟩
    exact h0.withVReg .mm0 (vecOk_vreg .mm0)
  have hr14 : env.regs .r14 = BitVec.ofNat 64 L := H.r14
  have hshr := shrS_eval hr14 hLt
  refine Eventually.bind (walk_df hp hdk wHead hwf (fun lf hlf ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
    rcases hlf with rfl | rfl <;> trivial) H.pc hm) fun st' ⟨lf, hlf, hh, hdf⟩ ↦ .done _ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
  rcases hlf with rfl | rfl
  · -- `len >> 1 = 0`: on to the next coordinate.
    obtain ⟨hm', hc, hpc'⟩ := hh
    obtain ⟨h14, hkeep, hlanes, hmem⟩ := head26
    simp only [CondsOk, AllOf, SBool.eval, CmpOp.apply, low_W64, and_true] at hc
    rw [hshr] at hc
    have h0 : L / 2 = 0 := by
      have := ofNat_eq_zero (x := L / 2) (by omega)
      rw [show Sym.eval env (.lit 0) = BitVec.ofNat 64 0 from rfl, this] at hc
      exact of_decide_eq_true hc
    have hk : ∀ q ∈ outerKept, reg st'.data q = reg st.data q :=
      fun q hq ↦ reg_of_keepsAll (fun r v h ↦ hm'.regs r v h) hkeep hq
    have hd : st'.data.dmem = st.data.dmem := hm'.dmem_eq_ro hwf hmem
    refine .inl ⟨h0, ⟨⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩, hpc', ?_, hj, ?_, ?_, ?_⟩⟩
    · exact (hk .rsp (by simp [outerKept])).trans H.rsp
    · exact (hk .rsi (by simp [outerKept])).trans H.rsi
    · rw [hdf]; exact H.df
    · rw [hd]; exact H.same
    · rw [hd]; exact H.kept
    · exact (hk .rdi (by simp [outerKept])).trans H.rdi
    · exact (hk .r9 (by simp [outerKept])).trans H.r9
    · rw [hk .r10 (by simp [outerKept])]; exact H.r10
    · rw [hk .r11 (by simp [outerKept])]; exact H.r11
    · rw [xmm_kept hm' hlanes (List.mem_singleton_self _) rfl]; exact H.xmm0
    · exact (hk .rax (by simp [outerKept])).trans H.rax
    · refine (hm'.regs .r14 _ h14).trans ?_
      rw [show shrS = .bin .shr .W64 (.reg .r14) (.lit 1) from rfl, hshr, h0]
    · rw [hd]; exact H.tab
    · refine ⟨?_, Nat.zero_le _⟩
      rw [H.model.1, List.drop_eq_getElem_cons hj, foldLadder_cons, h0, ladderPass_zero]
  · -- The coordinate's operands, the first pair.
    obtain ⟨hm', hc, hpc'⟩ := hh
    obtain ⟨h1, h12, h14, h15, hkeep, hlanes, hmem, l10, l11, l20, l21, l30, l31⟩ := head44
    simp only [CondsOk, AllOf, SBool.eval, CmpOp.apply, low_W64, and_true] at hc
    rw [hshr] at hc
    have h0 : L / 2 ≠ 0 := by
      have := ofNat_eq_zero (x := L / 2) (by omega)
      rw [show Sym.eval env (.lit 0) = BitVec.ofNat 64 0 from rfl, this] at hc
      exact of_decide_eq_false hc
    have hk : ∀ q ∈ outerKept, reg st'.data q = reg st.data q :=
      fun q hq ↦ reg_of_keepsAll (fun r v h ↦ hm'.regs r v h) hkeep hq
    have hd : st'.data.dmem = st.data.dmem := hm'.dmem_eq_ro hwf hmem
    have hb0 : env.base 0 = c.pt j := rfl
    have hl : _ := EqEval.EAt.loads (env := env) (q := 0) (e := c.ps[j]) hE
    obtain ⟨hp0, hp1, hp2⟩ := hl
    refine .inr ⟨⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩, hpc', ?_, hj, ?_, ?_, ?_, ?_, by omega,
      ?_, ?_, ?_, ?_⟩
    · exact (hk .rsp (by simp [outerKept])).trans H.rsp
    · exact (hk .rsi (by simp [outerKept])).trans H.rsi
    · rw [hdf]; exact H.df
    · rw [hd]; exact H.same
    · rw [hd]; exact H.kept
    · exact (hk .rdi (by simp [outerKept])).trans H.rdi
    · exact (hk .r9 (by simp [outerKept])).trans H.r9
    · rw [hk .r10 (by simp [outerKept])]; exact H.r10
    · rw [hk .r11 (by simp [outerKept])]; exact H.r11
    · rw [xmm_kept hm' hlanes (List.mem_singleton_self _) rfl]; exact H.xmm0
    · exact (hk .rax (by simp [outerKept])).trans H.rax
    · refine (hm'.regs .r14 _ h14).trans ?_
      rw [show shrS = .bin .shr .W64 (.reg .r14) (.lit 1) from rfl, hshr]
    · refine (hm'.regs .r15 _ h15).trans ?_
      have e : (env.regs .r14).ushiftRight (shiftCount .W64 1#64) = BitVec.ofNat 64 (L / 2) := by
        simpa only [Sym.eval, BinOp.apply, low_W64, ext_W64] using hshr
      simp only [shrS, Sym.eval, BinOp.apply, low_W64, ext_W64, e]
      rw [← BitVec.ofNat_add, ← Nat.two_mul]
    · exact (hm'.regs .rcx _ h1).trans rfl
    · exact (hm'.regs .r12 _ h12).trans rfl
    · have := H.model.2; omega
    · refine ⟨?_, ?_, ?_⟩
      · rw [xmm_of_lanes hm' l10 l11]
        simp only [Sym.eval, hp0, hp1]
      · rw [xmm_of_lanes hm' l20 l21]
        simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, hp0, hp1, hp2]
      · rw [xmm_of_lanes hm' l30 l31]
        simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, hp0, hp1, hp2]
    · rw [hd, partPass_zero]; exact H.tab
    · refine ⟨?_, by have := H.model.2; omega⟩
      rw [H.model.1, List.drop_eq_getElem_cons hj, foldLadder_cons]

omit [Host] in
/-- The next coordinate's address, `24` above. -/
theorem pt_succ (c : Call) (j : Nat) : BitVec.ofNat 64 24 + c.pt j = c.pt (j + 1) := by
  rw [Call.pt, Call.pt, BitVec.add_comm (BitVec.ofNat 64 24), BitVec.add_assoc, ← BitVec.ofNat_add]
  congr 2

omit [Host] in
/-- The coordinates' loop ends after the last. -/
theorem pt_beq [Kraken.Labels] (C : Ctx c m1) {j : Nat} (hj : j < c.ps.length) :
    (c.pt (j + 1) == c.pt c.ps.length) = decide (j + 1 = c.ps.length) := by
  have := C.V.ptsNW
  by_cases h : j + 1 = c.ps.length
  · simp [h]
  · have hne : c.pt (j + 1) ≠ c.pt c.ps.length := fun e ↦ by
      have e' := congrArg BitVec.toNat e
      rw [Call.pt, Call.pt, Sym.toNat_add_ofNat _ _ (by omega), Sym.toNat_add_ofNat _ _ (by omega)] at e'
      omega
    simp [h, hne]

/-- **The next coordinate**: its head, or the end after the last. -/
theorem next_step (hp : Placed code k) (hdk : DfKept) (C : Ctx c m1) {j : Nat} {t : Buf E} {L : Nat}
    {st : MachineState} (N : Next k c m1 j t L st) :
    Eventually (step1 Host.exe) (fun st' ↦ Head k c m1 (j + 1) t L st' ∨ End k c m1 t st') st := by
  have hj := N.hj
  let env : Env := Env.ofMachine st.data [] (fun _ ↦ 0) 0
  have hm : Match env nextS st.data := (match_nil st.data 0).withVReg .mm0 (vecOk_vreg .mm0)
  have hwf : env.WFRo := (Env.wf_nil st.data).toWFRo
  refine Eventually.bind (walk_df hp hdk wNext hwf (fun lf hlf ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
    rcases hlf with rfl | rfl <;> trivial) N.pc hm) fun st' ⟨lf, hlf, hh, hdf⟩ ↦ .done _ ?_
  obtain ⟨hrax, hkeep, hlanes, hmem⟩ := next_ok wNext.S0 (by simp)
  have hax : (Sym.bin .add .W64 (.lit 24) (.reg .rax)).eval env = c.pt (j + 1) := by
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
    rw [show env.regs .rax = c.pt j from N.rax, pt_succ]
  have hcond : (SBool.cmp .eq .W64 (.bin .add .W64 (.lit 24) (.reg .rax)) (.reg .rdi)).eval env =
      decide (j + 1 = c.ps.length) := by
    simp only [SBool.eval, CmpOp.apply, low_W64]
    rw [hax, show (Sym.reg .rdi).eval env = c.pt c.ps.length from N.rdi, pt_beq C hj]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
  rcases hlf with rfl | rfl <;> obtain ⟨hm', hc, hpc'⟩ := hh <;>
    simp only [CondsOk, AllOf, hcond, and_true, decide_eq_true_eq, decide_eq_false_iff_not] at hc <;>
    have hk : ∀ q ∈ [Reg64.rsp, .rsi, .rdi, .r9, .r10, .r11, .r14], reg st'.data q = reg st.data q :=
      fun q hq ↦ reg_of_keepsAll (fun r v h ↦ hm'.regs r v h) hkeep hq <;>
    have hd : st'.data.dmem = st.data.dmem := hm'.dmem_eq_ro hwf hmem <;>
    have B : Base c m1 st' := ⟨⟨(hk .rsp (by simp)).trans N.rsp, (hk .rsi (by simp)).trans N.rsi,
      by rw [hdf]; exact N.df, by rw [hd]; exact N.same, by rw [hd]; exact N.kept⟩,
      (hk .rdi (by simp)).trans N.rdi, (hk .r9 (by simp)).trans N.r9,
      by rw [hk .r10 (by simp)]; exact N.r10, by rw [hk .r11 (by simp)]; exact N.r11,
      by rw [xmm_kept hm' hlanes (List.mem_singleton_self _) rfl]; exact N.xmm0⟩
  · -- The last coordinate done: the end.
    refine .inr ⟨B.toFrm, hpc', by rw [hd]; exact N.tab, ?_⟩
    rw [N.model.1, hc, List.drop_length]
    rfl
  · -- The next coordinate's head.
    refine .inl ⟨B, hpc', (hm'.regs .rax _ hrax).trans hax, by omega,
      (hk .r14 (by simp)).trans N.r14, by rw [hd]; exact N.tab, N.model⟩

end

end ProverX64V3Clmul.Mle.FoldLadder
