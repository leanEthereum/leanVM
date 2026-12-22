module

public import ProverX64V3Clmul.Ntt.Fill.Entry

/-!
# `Stage::fill` on x86-64

**`fill_spec`**: `Stage::fill`, placed anywhere in the program, meets its contract (`FillSpec`). From
the entry, by the stage's rows and the octet's padding count `p`:

- no row: `b0` branches to the epilogue, which returns (`leaf_done`);
- `p = 8`, `0 < p < 8`: the entry's path (`ent8`, `entP`) to the loop with padding at row 0
  (`head_pad`), its rows (`loop_pad`), the epilogue;
- `p = 0`: the entry's path `ent0` to the loop without padding (`head_unpad`, `loop_unpad`), the
  epilogue.

Each path's tests are the assertions (`asserts_eval`) and the padding tests (`eval_laneC`,
`eval_maskS`), which hold.
-/

namespace ProverX64V3Clmul.Ntt.Fill

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Calib ProverX64V3Clmul.Ntt.StageFill

namespace Run

variable {R : Run}

public section

variable [Host] {k : Nat} (hp : Placed code k) (h : R.Pre)
include hp h

/-- **An entry path to a loop's head**: where its exit is the tests `L` and those hold, the machine
goes from the entry to the head, at `kf`, in the path's last state. -/
theorem entry_then {ps : List (List Directive × Option Label)} {S : SState} {x : Exit}
    (hrun : pathPart ps entryS = some (S, x)) {L : List (SBool × Bool)} (hx : x = .cond (condsB L) "")
    (hL : ∀ q ∈ L, q.1.eval R.env0 = q.2) {kf : Nat} (hpa : (pathAt code ps 0).map Prod.snd = some kf)
    {Q : MachineState → Prop}
    (cont : ∀ st', Match R.env0 S st'.data → st'.pc = Host.addrOf (k + kf) → Eventually (step1 Host.exe) Q st') :
    Eventually (step1 Host.exe) Q ⟨R.m0, Host.addrOf (k + 0)⟩ := by
  obtain ⟨cs, he, hcx⟩ := execPath_of_part hrun
  have hc : condsB cs = condsB L := (Exit.cond.inj (hcx.symm.trans hx)).1
  obtain ⟨⟨js, jf⟩, hpa', hjf⟩ := Option.map_eq_some_iff.mp hpa
  simp only at hjf
  subst hjf
  have hhead := pathAt_headD hpa'
  refine path_then (wf0 h) ps _ (linked_pathAt hp ps hpa') he (condsB_eval (by rw [hc]; exact condsB_eval_of hL))
    match0 ?_ cont
  cases js with
  | nil => cases hhead; rfl
  | cons j js => cases hhead; rfl

end

end Run

public section

variable [Host] {k : Nat}

/-- **`Stage::fill` meets its contract.** -/
theorem fill_spec (hp : Placed code k) : FillSpec := by
  intro st msg m hpre
  let R : Run := ⟨st, msg, m⟩
  have h : R.Pre := hpre
  show Eventually (step1 Host.exe) (fun st' ↦ st'.pc = retOf R.m0 ∧ rspOf st'.data = rspOf R.m0 + 8#64 ∧
    FillPost R.st R.msg R.m0 st'.data) ⟨R.m0, Kraken.label! fillLabel⟩
  rw [show Kraken.label! fillLabel = Host.addrOf (k + 0) from hp.label entry_at]
  by_cases hr0 : R.rows = 0
  · -- No row: `b0` branches to the epilogue.
    refine exec_at (b0_in_code.trans hp.1 (List.cons_ne_nil _ _)) zero0.run (Run.wf0 h)
      (fun l hl ↦ by rw [zero0_exit] at hl; cases hl) rfl Run.match0 fun st1 hm1 hpc1 ↦ ?_
    have hc : (SBool.cmp .eq .W64 rowsS (.lit 0)).eval R.env0 = true := by
      simp only [SBool.eval, Sym.eval]
      rw [Run.eval_rows, hr0]
      decide
    rw [zero0_exit] at hpc1
    simp only [PcOk, hc, ↓reduceIte] at hpc1
    refine exec_at (b50_in_code.trans hp.1 (List.cons_ne_nil _ _)) zret.run (Run.wf0 h)
      (fun l hl ↦ by rw [zret_exit] at hl; cases hl) (hpc1.trans (hp.label label_45_at)) hm1
      fun st2 hm2 hpc2 ↦ .done _ ?_
    rw [zret_exit] at hpc2
    obtain ⟨hpc, hsp, hso, hsv⟩ := leaf_done h.1 (Run.wf0 h) Run.match0 hm2 hpc2 zret_rsp zret_keeps zret_mem
    refine ⟨hpc, hsp, fun i hi ↦ absurd hi ?_, fun a ha ↦ hso a fun hin ↦ ha (.inr hin), hsv, hm2.df⟩
    rw [show (reg R.m0 .rdx).toNat / 64 = R.rows from rfl, hr0]
    exact Nat.not_lt_zero _
  have hr : 0 < R.rows := Nat.pos_of_ne_zero hr0
  have hp8 : R.p ≤ 8 := Run.p_le
  have hA := Run.asserts_eval h hr
  have h7 : (laneC 7).eval R.env0 = decide (7 < R.p) := Run.eval_laneC h (by decide)
  have fin : ∀ {st' : MachineState}, st'.pc = Host.addrOf (k + b50Offset) → R.Done st'.data →
      Eventually (step1 Host.exe) (fun st' ↦ st'.pc = retOf R.m0 ∧ rspOf st'.data = rspOf R.m0 + 8#64 ∧
        FillPost R.st R.msg R.m0 st'.data) st' := fun hpc hd ↦ Run.epilogue hp h hpc hd
  rcases (by omega : R.p = 8 ∨ R.p = 0 ∨ (1 ≤ R.p ∧ R.p < 8)) with p8 | p0 | ⟨p1, p7⟩
  · -- All eight lanes padding.
    have hok := ent8_ok
    simp only [fullOk, Bool.and_eq_true, beq_iff_eq] at hok
    refine Run.entry_then hp h ent8.run hok.1 (fun q hq ↦ ?_) entry_paths.2.1 fun st1 hm1 hpc1 ↦ ?_
    · rcases List.mem_append.mp hq with hq | hq
      · exact hA q hq
      · simp only [List.mem_singleton] at hq
        subst hq
        rw [h7, p8]
        rfl
    · exact (Run.loop_pad hp h (by omega) hr hpc1 (Run.head_pad h hm1 hok.2 fun k hk hk8 ↦ absurd hk (by omega))).bind
        fun st2 hs ↦ fin hs.1 hs.2
  · -- No lane padding.
    have hok := ent0_ok
    have hx := hok
    simp only [unpadOk, Bool.and_eq_true, beq_iff_eq, and_assoc] at hx
    refine Run.entry_then hp h ent0.run hx.1 (fun q hq ↦ ?_) entry_paths.2.2 fun st1 hm1 hpc1 ↦ ?_
    · rcases List.mem_append.mp hq with hq | hq
      · exact hA q hq
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl
        · rw [h7, p0]
          rfl
        · rw [Run.eval_maskS h (by omega), p0]
          rfl
    · exact (Run.loop_unpad hp h p0 hr hpc1 (Run.head_unpad h p0 hm1 hok)).bind fun st2 hs ↦ fin hs.1 hs.2
  · -- Some lanes padding.
    have hok := entP_ok
    have hx := hok
    simp only [padOk, Bool.and_eq_true, beq_iff_eq, and_assoc] at hx
    refine Run.entry_then hp h entP.run hx.1 (fun q hq ↦ ?_) entry_paths.1 fun st1 hm1 hpc1 ↦ ?_
    · rcases List.mem_append.mp hq with hq | hq
      · exact hA q hq
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl
        · rw [h7]
          exact decide_eq_false (by omega)
        · rw [Run.eval_maskS h p7]
          exact decide_eq_false (by omega)
    · exact (Run.loop_pad hp h p1 hr hpc1 (Run.head_pad h hm1 hx.2.1 (Run.lanes_pad h hm1 hok))).bind
        fun st2 hs ↦ fin hs.1 hs.2

end

#guard_axioms fill_spec

end ProverX64V3Clmul.Ntt.Fill
