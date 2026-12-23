module

public import ProverAsm.Commit.X64.RunLayers.Driver.LiveKit

/-!
# `run_layers`' driver: a live loop's steps, whatever the radix

From a run's first row (`LvP`): `lv_one`, a run of the last row, its call; `lv_edge`, into the run. Within the run
(`RunP`): `run_end`, the row read in another block, the run's call; `run_next`, the next row; `run_last`, the last
row in the run, the run's call. After the call (`EndP`): `end_lv`, on to the next run; with no row left
`doneR_all`, every live row's block swept, for `sw_ret` and `sw_head`. Each step's measure drops.
`run_vals`: the facts within a run.
-/

namespace ProverAsm.Commit.X64.RunLayers.Driver

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Model.Ntt
open ProverX64V3Clmul.Ntt.AdditiveNttF64RunLayers

set_option Elab.async false

@[expose] public section

section
variable [Host] {k S Sc : Nat} {a : RunLayersArgs} {m0 : MachineData}

omit [Host] in
/-- No live row left after the run: every live row's block swept, as the model's mask. -/
theorem doneR_all {g : Nat → BitVec 64} {p : BitVec 64} {rs : List Nat} (hp : a.live = some (p, rs))
    (h28 : (g 28).toNat ≤ rs.length) (he : (g 28).toNat = (g 29).toNat) :
    ∀ q < 2 ^ (a.N - a.outer),
      doneR a g (q / 2 ^ (a.N - (g 20).toNat)) = liveBlock (liveM a) (a.N - (g 20).toNat) q := fun q _ => by
  have hlm : liveM a = some rs := by simp [liveM, hp]
  unfold doneR
  rw [liveRows_eq hp, hlm, show rs.length - (g 28).toNat + (g 29).toNat = rs.length by omega, liveDone_all]
  rfl

/-- **A run of the last row**: its call, from the run's first row. -/
theorem lv_one (h : RunLayersPre S a m0) (hSc : Sc + 224 ≤ S) {R : Nat} {A B : Cut2}
    (hArs : A.rs = rs2 ++ [(32, 8)]) (hBrs : B.rs = rs2) (hBal : B.aliases = argAl) (hBbd : B.bounds = [])
    {caps : List Write} (hcaps : capsOk caps = true) {lbl : Label} {g : Nat → BitVec 64}
    (hclo : CloOk S Sc a m0 R caps lbl g) {st st1 : MachineState}
    (hA : At2 k m0 224 (Out S a m0) NoH A (LvP R S a m0) g st) {Sy : SState}
    (hm : Match (A.envAt k g st.data) Sy st1.data) (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call lbl B.i))
    (hok : callOk2 σOne [] [] A B 3 Sy [(0, 0, 224)] [] [] = true)
    (hcv : (A.dirty ++ [(0, 0, 224)] ++ []).all (covered σOne (exOf [] []) A B) = true)
    (hrsp : Sy.reg .rsp = some (.ptr 0 0)) (hrdi : Sy.reg .rdi = some (.ptr 0 56))
    (hrsi : Sy.reg .rsi = some (.bin .shr .W64 (.load 3 0 8) (.var 25))) (hkw : wordsIn Sy (swW ++ caps) = true)
    (hc : (SBool.cmp .eq .W64 (.var 28) (.lit 1)).eval (A.envAt k g st.data) = true) :
    Eventually (step1 Host.exe) (fun s ↦
      (∃ g', At2 k m0 224 (Out S a m0) NoH B (EndP R S a m0) g' s ∧ μEnd a g' < μLv a g) ∨ AtStop s) st1 := by
  obtain ⟨hSw, p, rs, hp, h28l, h28p, h27, h32, hrs⟩ := hA.p
  have hsort := (by have hl := pre_live h; rw [hp] at hl; exact hl.2.2.2.2.1 : rs.Pairwise (· ≤ ·))
  have hlr := liveRows_eq hp
  have h28 : (g 28).toNat = 1 := of_decide_eq_true
    (cond_eqS (E := A.envAt k g st.data) (x := .var 28) (y := .lit 1) (ofNat_of_toNat rfl) rfl (g 28).isLt
      (by decide) hc)
  obtain ⟨i, hi_def⟩ : ∃ i, i = rs.length - (g 28).toNat := ⟨_, rfl⟩
  have hi : i < rs.length := by omega
  rw [← hi_def] at h27 hrs
  have hq : g 32 = p + BitVec.ofNat 64 (8 * i) := h32.trans h27
  have hL3 : (Sym.load 3 0 8).eval (A.envAt k g st.data) = BitVec.ofNat 64 (rs.getD i 0) :=
    row_load h hp hi (by rw [lvR hArs hA.fixed.base_eq hSw.2.1, hq]) hSw.1
  have hnd : doneL a g (rs.getD i 0 / 2 ^ (a.N - (g 20).toNat)) = false := by
    unfold doneL
    rw [hlr, ← hi_def, getD_lt hi]
    exact liveDone_start hsort hi hrs
  have e20 : gOf σOne (A.envAt k g st.data) 20 = g 20 := rfl
  have e28 : gOf σOne (A.envAt k g st.data) 28 = g 28 := rfl
  have e29 : (gOf σOne (A.envAt k g st.data) 29).toNat = 1 := rfl
  refine lv_call h hSc hArs hBrs hBal hBbd hcaps hclo hA hSw hp hi hq hnd hm hpc
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> decide)
    hok hcv hrsp hrdi hrsi hL3 hkw (done' := doneR a) (fun x => ?_)
    (fun d2 hP => ⟨hP, p, rs, i, hp, by rw [e28]; omega, by rw [e29]; decide, by rw [e28, e29]; omega, by
      show BinOp.apply .add .W64 (g 27) (BitVec.ofNat 64 8) = _
      rw [add64, h27, addr_add, e29, Nat.mul_succ], fun _ hlt => absurd hlt (by rw [e29]; omega)⟩) ?_
  · unfold doneR doneL
    rw [hlr, e20, e28, e29, ← hi_def, liveDone_run (by omega) hi (run_getElem hi fun t ht => by
      obtain rfl : t = 0 := by omega
      rw [Nat.add_zero]) (by decide) x, getD_lt hi]
  · unfold μEnd μLv lay
    rw [e20, e28, e29, h28]
    omega

/-- **Into a run**: from its first row to its second. -/
theorem lv_edge (h : RunLayersPre S a m0) (hS : 224 ≤ S) {R : Nat} {A B : Cut2}
    (hArs : A.rs = rs2 ++ [(32, 8)]) (hBrs : B.rs = rs2 ++ [(32, 8)]) (hBro : B.ro = [1, 2, 3])
    (hBborn : B.born = []) (hBal : B.aliases = argAl ++ [(rowAt (.var 27) (.var 29), 3, 0)])
    (hBbd : B.bounds = []) {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m0 224 (Out S a m0) NoH A (LvP R S a m0) g st) {Sy : SState}
    (hm : Match (A.envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + B.i))
    (hok : edgeOkF 20 σIn A B 3 Sy [] = true) (hcv : (A.dirty ++ []).all (covered σIn [] A B) = true)
    (hc : (SBool.cmp .eq .W64 (.var 28) (.lit 1)).eval (A.envAt k g st.data) = false) :
    ∃ g', At2 k m0 224 (Out S a m0) NoH B (RunP R S a m0) g' st' ∧ μRun a g' < μLv a g := by
  obtain ⟨hSw, p, rs, hp, h28l, h28p, h27, h32, hrs⟩ := hA.p
  have h28 : (g 28).toNat ≠ 1 := of_decide_eq_false
    (cond_eqS (E := A.envAt k g st.data) (x := .var 28) (y := .lit 1) (ofNat_of_toNat rfl) rfl (g 28).isLt
      (by decide) hc)
  obtain ⟨i, hi_def⟩ : ∃ i, i = rs.length - (g 28).toNat := ⟨_, rfl⟩
  have hi : i < rs.length := by omega
  have hi1 : i + 1 < rs.length := by omega
  rw [← hi_def] at h27 hrs
  have hq : g 32 = p + BitVec.ofNat 64 (8 * i) := h32.trans h27
  let E := A.envAt k g st.data
  have hL3 : (Sym.load 3 0 8).eval E = BitVec.ofNat 64 (rs.getD i 0) :=
    row_load h hp hi (by rw [lvR hArs hA.fixed.base_eq hSw.2.1, hq]) hSw.1
  obtain ⟨-, hr64⟩ := row_lt h hp i
  have hw := writes_of_edgeOkF hok
  have hb := base_step (lim := []) hSw.1 rfl rfl hA.wf hm hw fun x hx => (not_inLim_nil hx).elim
  have hs := hm.sameOutside_within hA.wf hw
  have hk : Kept m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have hlow : ∀ j < 26, gOf σIn E j = g j := fun j hj => gOf_below hj fun q hq => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> decide
  have e28 : gOf σIn E 28 = g 28 := rfl
  have e29 : (gOf σIn E 29).toNat = 1 := rfl
  have e32 : gOf σIn E 32 = p + BitVec.ofNat 64 (8 * (i + 1)) := rowAt_eval h27 rfl
  have hR' : B.regions (gOf σIn E) = R8 m0 ++ [(p + BitVec.ofNat 64 (8 * (i + 1)), 8)] := by
    rw [lvR hBrs ((hlow 17 (by decide)).trans hA.fixed.base_eq)
      ⟨(hlow 18 (by decide)).trans hSw.2.1.1, (hlow 19 (by decide)).trans hSw.2.1.2⟩, e32]
  refine ⟨_, hA.nextF (B := B) hm hpc (k0 := 20) (σ := σIn) (p := 3) (lim := []) hok
    (row_fresh h hS hBrs hBro hBborn hk hp hi1 hR') (row_al hR' hBal (rowAt_eval h27 rfl))
    (fun q hq => by rw [hBbd] at hq; cases hq)
    (fun x hx => hx.elim (fun hx => .inl (covered_all (ex := []) (fun _ _ => rfl) hcv hx)) fun hx => hx.elim)
    ⟨swP_ghost (swP_keep hSw hb fun x => hs x not_inLim_nil) hlow
      (fun x => by unfold doneL; rw [hlow 20 (by decide), e28]),
      p, rs, i, hp, by rw [e28]; omega, by rw [e29]; decide, by rw [e28, e29]; omega, h27, by rw [e32, e29],
      by rw [hlow 20 (by decide)]; exact hrs, ?_, ?_, ?_⟩, ?_⟩
  · show ((Sym.load 3 0 8).eval E).toNat = _
    rw [hL3, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hr64]
  · rw [e29, Nat.add_sub_cancel]
    show ((Sym.load 3 0 8).eval E).toNat = _
    rw [hL3, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hr64]
  · intro t ht
    rw [e29] at ht
    obtain rfl : t = 0 := by omega
    rw [Nat.add_zero]
  · unfold μRun μLv lay
    rw [hlow 20 (by decide), e28, e29]
    omega

/-- The facts within a run: its first row `i`, the row read `i + g 29` (region `3`), the block shift. -/
theorem run_vals (h : RunLayersPre S a m0) {R : Nat} {A : Cut2} (hArs : A.rs = rs2 ++ [(32, 8)])
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k m0 224 (Out S a m0) NoH A (RunP R S a m0) g st)
    {p : BitVec 64} {rs : List Nat} (hp : a.live = some (p, rs)) {i : Nat}
    (h32 : g 32 = p + BitVec.ofNat 64 (8 * (i + (g 29).toNat))) (hi : i + (g 29).toNat < rs.length) :
    (Sym.load 3 0 8).eval (A.envAt k g st.data) = BitVec.ofNat 64 (rs.getD (i + (g 29).toNat) 0) ∧
      (A.envAt k g st.data).vars 25 = BitVec.ofNat 64 (a.N - (g 20).toNat) ∧ a.N - (g 20).toNat < 64 :=
  have hSw := hA.p.1
  have hv := sw_vals' h hA hSw
  ⟨row_load h hp hi (by rw [lvR hArs hA.fixed.base_eq hSw.2.1, h32]) hSw.1, hv.2.2.1, by omega⟩

/-- **A run's end**, the row read in another block: the run's call. -/
theorem run_end (h : RunLayersPre S a m0) (hSc : Sc + 224 ≤ S) {R : Nat} {A B : Cut2}
    (hArs : A.rs = rs2 ++ [(32, 8)]) (hBrs : B.rs = rs2) (hBal : B.aliases = argAl) (hBbd : B.bounds = [])
    {caps : List Write} (hcaps : capsOk caps = true) {lbl : Label} {g : Nat → BitVec 64}
    (hclo : CloOk S Sc a m0 R caps lbl g) {st st1 : MachineState}
    (hA : At2 k m0 224 (Out S a m0) NoH A (RunP R S a m0) g st) {Sy : SState}
    (hm : Match (A.envAt k g st.data) Sy st1.data) (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call lbl B.i))
    (hok : callOk2 σEnd [] [] A B 3 Sy [(0, 0, 224)] [] [] = true)
    (hcv : (A.dirty ++ [(0, 0, 224)] ++ []).all (covered σEnd (exOf [] []) A B) = true)
    (hrsp : Sy.reg .rsp = some (.ptr 0 0)) (hrdi : Sy.reg .rdi = some (.ptr 0 56))
    (hrsi : Sy.reg .rsi = some (.bin .shr .W64 (.var 31) (.var 25))) (hkw : wordsIn Sy (swW ++ caps) = true)
    (hc : (SBool.not (SBool.cmp .eq .W64 (.bin .shr .W64 (.var 30) (.var 25))
      (.bin .shr .W64 (.load 3 0 8) (.var 25)))).eval (A.envAt k g st.data) = true) :
    Eventually (step1 Host.exe) (fun s ↦
      (∃ g', At2 k m0 224 (Out S a m0) NoH B (EndP R S a m0) g' s ∧ μEnd a g' < μRun a g) ∨ AtStop s) st1 := by
  obtain ⟨hSw, p, rs, i, hp, hlen, h29p, h29l, h27, h32, hrs, h31, h30, hrun⟩ := hA.p
  have hsort := (by have hl := pre_live h; rw [hp] at hl; exact hl.2.2.2.2.1 : rs.Pairwise (· ≤ ·))
  have hlr := liveRows_eq hp
  have hi : i < rs.length := by omega
  have hj : i + (g 29).toNat < rs.length := by omega
  obtain ⟨hL3, v25, hk64⟩ := run_vals h hArs hA hp h32 hj
  obtain ⟨-, r64⟩ := row_lt h hp (i + (g 29).toNat)
  obtain ⟨-, r64'⟩ := row_lt h hp (i + (g 29).toNat - 1)
  obtain ⟨-, r64i⟩ := row_lt h hp i
  have hne := cond_blk (E := A.envAt k g st.data) (x := .var 30) (y := .load 3 0 8) (ofNat_of_toNat h30) hL3 v25
    hk64 r64' r64 hc
  have hRS : RunStart rs (a.N - (g 20).toNat) (i + (g 29).toNat) := fun h0 hlt => by
    rw [← getD_lt hlt, ← getD_lt (show i + (g 29).toNat - 1 < rs.length by omega)]
    simpa using hne
  have hnd : doneL a g (rs.getD i 0 / 2 ^ (a.N - (g 20).toNat)) = false := by
    unfold doneL
    rw [hlr, show rs.length - (g 28).toNat = i by omega, getD_lt hi]
    exact liveDone_start hsort hi hrs
  have e20 : gOf σEnd (A.envAt k g st.data) 20 = g 20 := rfl
  have e28 : gOf σEnd (A.envAt k g st.data) 28 = g 28 := rfl
  have e29 : gOf σEnd (A.envAt k g st.data) 29 = g 29 := rfl
  refine lv_call h hSc hArs hBrs hBal hBbd hcaps hclo hA hSw hp hj h32 hnd hm hpc
    (fun q hq => by rw [List.mem_singleton] at hq; subst hq; decide) hok hcv hrsp hrdi hrsi (ofNat_of_toNat h31) hkw
    (done' := doneR a) (fun x => ?_)
    (fun d2 hP => ⟨hP, p, rs, i, hp, by rw [e28]; omega, by rw [e29]; omega, by rw [e28, e29]; omega,
      rowAt_eval h27 (ofNat_of_toNat rfl), hRS⟩) ?_
  · unfold doneR doneL
    rw [hlr, e20, e28, e29, show rs.length - (g 28).toNat = i by omega,
      liveDone_run (by omega) hi (run_getElem hi hrun) h29p x, getD_lt hi]
  · unfold μEnd μRun lay
    rw [e20, e28, e29]
    omega

/-- **The next row of the run**, in the run's block. -/
theorem run_next (h : RunLayersPre S a m0) (hS : 224 ≤ S) {R : Nat} {A : Cut2}
    (hArs : A.rs = rs2 ++ [(32, 8)]) (hAro : A.ro = [1, 2, 3]) (hAborn : A.born = [])
    (hAal : A.aliases = argAl ++ [(rowAt (.var 27) (.var 29), 3, 0)]) (hAbd : A.bounds = [])
    {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m0 224 (Out S a m0) NoH A (RunP R S a m0) g st) {Sy : SState}
    (hm : Match (A.envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + A.i))
    (hok : edgeOkF 20 σNextRow A A 3 Sy [] = true) (hcv : (A.dirty ++ []).all (covered σNextRow [] A A) = true)
    (hc3 : (SBool.not (SBool.cmp .eq .W64 (.var 28) (.bin .add .W64 (.var 29) (.lit 1)))).eval
      (A.envAt k g st.data) = true)
    (hc : (SBool.not (SBool.cmp .eq .W64 (.bin .shr .W64 (.var 30) (.var 25))
      (.bin .shr .W64 (.load 3 0 8) (.var 25)))).eval (A.envAt k g st.data) = false) :
    ∃ g', At2 k m0 224 (Out S a m0) NoH A (RunP R S a m0) g' st' ∧ μRun a g' < μRun a g := by
  obtain ⟨hSw, p, rs, i, hp, hlen, h29p, h29l, h27, h32, hrs, h31, h30, hrun⟩ := hA.p
  have hj : i + (g 29).toNat < rs.length := by omega
  obtain ⟨hL3, v25, hk64⟩ := run_vals h hArs hA hp h32 hj
  obtain ⟨-, r64⟩ := row_lt h hp (i + (g 29).toNat)
  obtain ⟨-, r64'⟩ := row_lt h hp (i + (g 29).toNat - 1)
  have hsame : rs.getD (i + (g 29).toNat - 1) 0 / 2 ^ (a.N - (g 20).toNat) =
      rs.getD (i + (g 29).toNat) 0 / 2 ^ (a.N - (g 20).toNat) :=
    of_decide_eq_true (cond_blk (E := A.envAt k g st.data) (x := .var 30) (y := .load 3 0 8) (ofNat_of_toNat h30)
      hL3 v25 hk64 r64' r64 hc)
  have hadd : (Sym.bin .add .W64 (.var 29) (.lit 1)).eval (A.envAt k g st.data) =
      BitVec.ofNat 64 ((g 29).toNat + 1) := by
    show BinOp.apply .add .W64 (g 29) (BitVec.ofNat 64 1) = _
    rw [add64, BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have h1 : (g 29).toNat + 1 < 2 ^ 64 := by have := (g 28).isLt; omega
  have hne : (g 28).toNat ≠ (g 29).toNat + 1 := of_decide_eq_false
    (cond_eqS (x := .var 28) (y := .bin .add .W64 (.var 29) (.lit 1)) (ofNat_of_toNat rfl) hadd (g 28).isLt h1
      (cond_not hc3))
  have hj1 : i + ((g 29).toNat + 1) < rs.length := by omega
  let E := A.envAt k g st.data
  have hw := writes_of_edgeOkF hok
  have hb := base_step (lim := []) hSw.1 rfl rfl hA.wf hm hw fun x hx => (not_inLim_nil hx).elim
  have hs := hm.sameOutside_within hA.wf hw
  have hk : Kept m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have hlow : ∀ j < 26, gOf σNextRow E j = g j := fun j hj => gOf_below hj fun q hq => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> decide
  have e28 : gOf σNextRow E 28 = g 28 := rfl
  have e27 : gOf σNextRow E 27 = g 27 := rfl
  have e31 : gOf σNextRow E 31 = g 31 := rfl
  have e29v : gOf σNextRow E 29 = BitVec.ofNat 64 ((g 29).toNat + 1) := hadd
  have e29 : (gOf σNextRow E 29).toNat = (g 29).toNat + 1 := by
    rw [e29v, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1]
  have e32 : gOf σNextRow E 32 = p + BitVec.ofNat 64 (8 * (i + ((g 29).toNat + 1))) := rowAt_eval h27 hadd
  have hR' : A.regions (gOf σNextRow E) = R8 m0 ++ [(p + BitVec.ofNat 64 (8 * (i + ((g 29).toNat + 1))), 8)] := by
    rw [lvR hArs ((hlow 17 (by decide)).trans hA.fixed.base_eq)
      ⟨(hlow 18 (by decide)).trans hSw.2.1.1, (hlow 19 (by decide)).trans hSw.2.1.2⟩, e32]
  refine ⟨_, hA.nextF (B := A) hm hpc (k0 := 20) (σ := σNextRow) (p := 3) (lim := []) hok
    (row_fresh h hS hArs hAro hAborn hk hp hj1 hR') (row_al hR' hAal (rowAt_eval h27 e29v))
    (fun q hq => by rw [hAbd] at hq; cases hq)
    (fun x hx => hx.elim (fun hx => .inl (covered_all (ex := []) (fun _ _ => rfl) hcv hx)) fun hx => hx.elim)
    ⟨swP_ghost (swP_keep hSw hb fun x => hs x not_inLim_nil) hlow
      (fun x => by unfold doneL; rw [hlow 20 (by decide), e28]),
      p, rs, i, hp, by rw [e28]; omega, by rw [e29]; omega, by rw [e28, e29]; omega, h27, by rw [e32, e29],
      by rw [hlow 20 (by decide)]; exact hrs, h31, ?_, ?_⟩, ?_⟩
  · rw [e29, show i + ((g 29).toNat + 1) - 1 = i + (g 29).toNat by omega]
    show ((Sym.load 3 0 8).eval E).toNat = _
    rw [hL3, BitVec.toNat_ofNat, Nat.mod_eq_of_lt r64]
  · intro t ht
    rw [e29] at ht
    rw [hlow 20 (by decide)]
    rcases Nat.lt_or_ge t (g 29).toNat with htl | htl
    · exact hrun t htl
    · obtain rfl : t = (g 29).toNat := by omega
      rw [← hsame, show i + (g 29).toNat - 1 = i + ((g 29).toNat - 1) by omega]
      exact hrun _ (by omega)
  · unfold μRun lay
    rw [hlow 20 (by decide), e28, e29]
    omega

/-- **The last row, in the run**: the run's call. -/
theorem run_last (h : RunLayersPre S a m0) (hSc : Sc + 224 ≤ S) {R : Nat} {A B : Cut2}
    (hArs : A.rs = rs2 ++ [(32, 8)]) (hBrs : B.rs = rs2) (hBal : B.aliases = argAl) (hBbd : B.bounds = [])
    {caps : List Write} (hcaps : capsOk caps = true) {lbl : Label} {g : Nat → BitVec 64}
    (hclo : CloOk S Sc a m0 R caps lbl g) {st st1 : MachineState}
    (hA : At2 k m0 224 (Out S a m0) NoH A (RunP R S a m0) g st) {Sy : SState}
    (hm : Match (A.envAt k g st.data) Sy st1.data) (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call lbl B.i))
    (hok : callOk2 σLast [] [] A B 3 Sy [(0, 0, 224)] [] [] = true)
    (hcv : (A.dirty ++ [(0, 0, 224)] ++ []).all (covered σLast (exOf [] []) A B) = true)
    (hrsp : Sy.reg .rsp = some (.ptr 0 0)) (hrdi : Sy.reg .rdi = some (.ptr 0 56))
    (hrsi : Sy.reg .rsi = some (.bin .shr .W64 (.var 31) (.var 25))) (hkw : wordsIn Sy (swW ++ caps) = true)
    (hc3 : (SBool.not (SBool.cmp .eq .W64 (.var 28) (.bin .add .W64 (.var 29) (.lit 1)))).eval
      (A.envAt k g st.data) = false)
    (hc : (SBool.not (SBool.cmp .eq .W64 (.bin .shr .W64 (.var 30) (.var 25))
      (.bin .shr .W64 (.load 3 0 8) (.var 25)))).eval (A.envAt k g st.data) = false) :
    Eventually (step1 Host.exe) (fun s ↦
      (∃ g', At2 k m0 224 (Out S a m0) NoH B (EndP R S a m0) g' s ∧ μEnd a g' < μRun a g) ∨ AtStop s) st1 := by
  obtain ⟨hSw, p, rs, i, hp, hlen, h29p, h29l, h27, h32, hrs, h31, h30, hrun⟩ := hA.p
  have hsort := (by have hl := pre_live h; rw [hp] at hl; exact hl.2.2.2.2.1 : rs.Pairwise (· ≤ ·))
  have hlr := liveRows_eq hp
  have hi : i < rs.length := by omega
  have hj : i + (g 29).toNat < rs.length := by omega
  obtain ⟨hL3, v25, hk64⟩ := run_vals h hArs hA hp h32 hj
  obtain ⟨-, r64⟩ := row_lt h hp (i + (g 29).toNat)
  obtain ⟨-, r64'⟩ := row_lt h hp (i + (g 29).toNat - 1)
  have hsame : rs.getD (i + (g 29).toNat - 1) 0 / 2 ^ (a.N - (g 20).toNat) =
      rs.getD (i + (g 29).toNat) 0 / 2 ^ (a.N - (g 20).toNat) :=
    of_decide_eq_true (cond_blk (E := A.envAt k g st.data) (x := .var 30) (y := .load 3 0 8) (ofNat_of_toNat h30)
      hL3 v25 hk64 r64' r64 hc)
  have hadd : (Sym.bin .add .W64 (.var 29) (.lit 1)).eval (A.envAt k g st.data) =
      BitVec.ofNat 64 ((g 29).toNat + 1) := by
    show BinOp.apply .add .W64 (g 29) (BitVec.ofNat 64 1) = _
    rw [add64, BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have h1 : (g 29).toNat + 1 < 2 ^ 64 := by have := (g 28).isLt; omega
  have he : (g 28).toNat = (g 29).toNat + 1 :=
    of_decide_eq_true (cond_eqS (x := .var 28) (y := .bin .add .W64 (.var 29) (.lit 1)) (ofNat_of_toNat rfl) hadd
      (g 28).isLt h1 (cond_not hc3))
  have hnd : doneL a g (rs.getD i 0 / 2 ^ (a.N - (g 20).toNat)) = false := by
    unfold doneL
    rw [hlr, show rs.length - (g 28).toNat = i by omega, getD_lt hi]
    exact liveDone_start hsort hi hrs
  have e20 : gOf σLast (A.envAt k g st.data) 20 = g 20 := rfl
  have e28 : gOf σLast (A.envAt k g st.data) 28 = g 28 := rfl
  have e29 : gOf σLast (A.envAt k g st.data) 29 = g 28 := rfl
  have hrun' : ∀ t < (g 28).toNat,
      rs.getD (i + t) 0 / 2 ^ (a.N - (g 20).toNat) = rs.getD i 0 / 2 ^ (a.N - (g 20).toNat) := fun t ht => by
    rcases Nat.lt_or_ge t (g 29).toNat with htl | htl
    · exact hrun t htl
    · obtain rfl : t = (g 29).toNat := by omega
      rw [← hsame, show i + (g 29).toNat - 1 = i + ((g 29).toNat - 1) by omega]
      exact hrun _ (by omega)
  refine lv_call h hSc hArs hBrs hBal hBbd hcaps hclo hA hSw hp hj h32 hnd hm hpc
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> decide)
    hok hcv hrsp hrdi hrsi (ofNat_of_toNat h31) hkw (done' := doneR a) (fun x => ?_)
    (fun d2 hP => ⟨hP, p, rs, i, hp, by rw [e28]; omega, by rw [e29]; omega, by rw [e28, e29],
      rowAt_eval h27 (ofNat_of_toNat rfl), fun _ hlt => absurd hlt (by rw [e29]; omega)⟩) ?_
  · unfold doneR doneL
    rw [hlr, e20, e28, e29, show rs.length - (g 28).toNat = i by omega,
      liveDone_run (by omega) hi (run_getElem hi hrun') (by omega) x, getD_lt hi]
  · unfold μEnd μRun lay
    rw [e20, e28, e29]
    omega

/-- **On to the next run**, rows left after the run. -/
theorem end_lv (h : RunLayersPre S a m0) (hS : 224 ≤ S) {R : Nat} {A B : Cut2}
    (hBrs : B.rs = rs2 ++ [(32, 8)]) (hBro : B.ro = [1, 2, 3])
    (hBborn : B.born = []) (hBal : B.aliases = argAl ++ [(.var 27, 3, 0)])
    (hBbd : B.bounds = []) {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m0 224 (Out S a m0) NoH A (EndP R S a m0) g st) {Sy : SState}
    (hm : Match (A.envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + B.i))
    (hok : edgeOkF 20 σRun A B 3 Sy [] = true) (hcv : (A.dirty ++ []).all (covered σRun [] A B) = true)
    (hc : (SBool.cmp .eq .W64 (.var 28) (.var 29)).eval (A.envAt k g st.data) = false) :
    ∃ g', At2 k m0 224 (Out S a m0) NoH B (LvP R S a m0) g' st' ∧ μLv a g' < μEnd a g := by
  obtain ⟨hSw, p, rs, i, hp, hlen, h29p, h29l, h27, hrs⟩ := hA.p
  have hne : (g 28).toNat ≠ (g 29).toNat := of_decide_eq_false
    (cond_eqS (E := A.envAt k g st.data) (x := .var 28) (y := .var 29) (ofNat_of_toNat rfl) (ofNat_of_toNat rfl)
      (g 28).isLt (g 29).isLt hc)
  have hj : i + (g 29).toNat < rs.length := by omega
  let E := A.envAt k g st.data
  have hw := writes_of_edgeOkF hok
  have hb := base_step (lim := []) hSw.1 rfl rfl hA.wf hm hw fun x hx => (not_inLim_nil hx).elim
  have hs := hm.sameOutside_within hA.wf hw
  have hk : Kept m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have hlow : ∀ j < 26, gOf σRun E j = g j := fun j hj => gOf_below hj fun q hq => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> decide
  have e27 : gOf σRun E 27 = g 27 := rfl
  have e32 : gOf σRun E 32 = g 27 := rfl
  have e28 : (gOf σRun E 28).toNat = (g 28).toNat - (g 29).toNat := by
    have := rsp_sub (x := g 28) (n := (g 29).toNat) (by omega)
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
    show (BinOp.apply .sub .W64 (g 28) (g 29)).toNat = _
    rw [sub64]
    exact this
  have hR' : B.regions (gOf σRun E) = R8 m0 ++ [(p + BitVec.ofNat 64 (8 * (i + (g 29).toNat)), 8)] := by
    rw [lvR hBrs ((hlow 17 (by decide)).trans hA.fixed.base_eq)
      ⟨(hlow 18 (by decide)).trans hSw.2.1.1, (hlow 19 (by decide)).trans hSw.2.1.2⟩, e32, h27]
  have hi' : rs.length - (gOf σRun E 28).toNat = i + (g 29).toNat := by rw [e28]; omega
  refine ⟨_, hA.nextF (B := B) hm hpc (k0 := 20) (σ := σRun) (p := 3) (lim := []) hok
    (row_fresh h hS hBrs hBro hBborn hk hp hj hR') (row_al hR' hBal (e27.trans h27))
    (fun q hq => by rw [hBbd] at hq; cases hq)
    (fun x hx => hx.elim (fun hx => .inl (covered_all (ex := []) (fun _ _ => rfl) hcv hx)) fun hx => hx.elim)
    ⟨swP_ghost (swP_keep hSw hb fun x => hs x not_inLim_nil) hlow
      (fun x => by unfold doneL doneR; rw [hlow 20 (by decide), liveRows_eq hp, hi']; congr 1; omega),
      p, rs, hp, by rw [e28]; omega, by rw [e28]; omega, by rw [hi', e27, h27], e32.trans e27.symm,
      by rw [hi', hlow 20 (by decide)]; exact hrs⟩, ?_⟩
  unfold μLv μEnd lay
  rw [hlow 20 (by decide), e28]
  omega

end

end

end ProverAsm.Commit.X64.RunLayers.Driver
