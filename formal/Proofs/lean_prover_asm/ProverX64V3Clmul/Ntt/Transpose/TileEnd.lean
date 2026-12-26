module

public import ProverX64V3Clmul.Ntt.Transpose.CopyLoop
public meta import ProverX64V3Clmul.Ntt.Transpose.Walks

/-!
# `transpose_lane_major`'s task closure: a tile's end

At `c30` the tile is in the output and the scratch borrowed (flag `-1`). The walk adds `1` to the flag
(`release`: the runtime as at the head, `RtNow`, and tile `t` done), then returns when `t + 1` is
`hi` (`TlmPost`), else goes to the head with tile `t + 1`, the context's tile (`c30_step`).
-/

namespace ProverX64V3Clmul.Ntt.Transpose

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Ntt.TransposeLaneMajorClosure0Closure0

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

public section

section
variable [Host] {k : Nat} {x : Ctx}

/-- **The borrow released**: a leaf of `c30`'s walk that writes the flag plus one, and nothing else,
leaves tile `t` done, the bytes the closure only reads as at the entry and the runtime as at the
head. -/
theorem release (hx : Ok x) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 176 x.Out (Hd x) c30 (P30 x) g st (rtRel x.Rel)) {S : SState} {st' : MachineState}
    (hm : Match (c30.envAt k g st.data) S st'.data) (hwi : writesWithin S [(8, 0, 8)] = true)
    (hfl : ∀ i < 8, findWrite 8 i S.mem = some (.bin .add .W64 (.load 8 0 8) (.lit 1), i)) :
    Done x ((g 30).toNat + 1) st'.data.dmem ∧ MemOk x st'.data.dmem ∧ RtNow x st'.data ∧
      ∀ a, InLim (c30.envAt k g st.data) [(8, 0, 8)] a → InRange x.cell scratchCellBytes a := by
  obtain ⟨⟨hHG, -, hlo, hhi, hdone, hmo, -⟩, l, len, hIn, -, -, -, hcop⟩ := hA.p
  obtain ⟨_, _, hF0, _⟩ := id hIn
  let env := c30.envAt k g st.data
  have h0 := hx.tlsT
  have hb8 : env.regions[8]? = some (x.cell, 40) := by
    show some (g 29, 40) = _; rw [hHG.2.2.2.2.1]
  have hcnw : NoWrap x.cell scratchCellBytes := hF0.2.2.2.2.2.2.2.2.2
  have hk := hm.kept_ro hA.wf
  have hW := hm.sameOutside_within hA.wf hwi
  have hWc : ∀ a, InLim env [(8, 0, 8)] a → InRange x.cell scratchCellBytes a :=
    fun a h ↦ cell_lim hb8 (by decide) h
  have hFoot : ∀ a, InLim env [(8, 0, 8)] a → Foot x a :=
    fun a h ↦ .inr (.inr (.inr ⟨0, h0, .inl (hWc a h)⟩))
  have hload : (Sym.load 8 0 8).eval env = BitVec.ofNat 64 (2 ^ 64 - 1) := by
    show env.load 8 0 8 = _
    rw [ProverX64V3Clmul.Pool.load_eq_wordOf, Env.base_eq hb8,
      show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    show BitVec.ofNat 64 (wordOf st.data.dmem x.cell 8) = _
    rw [show wordOf st.data.dmem x.cell 8 = 2 ^ 64 - 1 from hF0.1.2]
  have hv : (Sym.bin .add .W64 (.load 8 0 8) (.lit 1)).eval env = 0#64 := by
    rw [add_eval hload lit_eval]
    decide
  have hflag : WordAt st'.data.dmem x.cell 8 0 := by
    have h := wordAt_of_write (hm.bytesAt_write hb8 (o := 0) (n := 8) (by decide)
      fun i hi ↦ by rw [Nat.zero_add]; exact hfl i hi)
    rwa [hv, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h
  have hF1 : ScratchF st'.data.dmem x.cell l 0 len :=
    hF0.setFlag hk hW (fun i h8 hi hR ↦ by have := cell_lim_off hb8 hcnw hi hR; omega) hflag
  have hD : Done x ((g 30).toNat + 1) st.data.dmem := fun t' h1 h2 ↦ by
    rcases Nat.lt_or_ge t' (g 30).toNat with h | h
    · exact hdone t' h1 h
    · obtain rfl : t' = (g 30).toNat := by omega
      exact hcop.words
  exact ⟨hD.trans hx (by omega) hW hFoot, hmo.trans hx hW hFoot,
    (rtNow_iff hx).mpr ⟨l, len, RtIn.frame' hx hIn hk hW (fun p hp ↦ .inr (.inr (hWc p hp))) hF1⟩, hWc⟩

/-- **A tile's end** (`c30`): the borrow released, then the return with every tile done (`TlmPost`), or
the head with the next tile. -/
theorem c30_step (hp : Placed code k) (hx : Ok x) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 176 x.Out (Hd x) c30 (P30 x) g st (rtRel x.Rel)) :
    Eventually (step1 Host.exe) (fun st' ↦ (st'.pc = retOf x.m0 ∧ rspOf st'.data = rspOf x.m0 + 8#64 ∧
        TlmPost x.rt x.S x.σ0 x.T x.tbs x.off x.lines x.c x.m0 st'.data) ∨
      ∃ g', At2 k x.m0 176 x.Out (Hh x) head (Ph { x with t := x.t + 1 }) g' st' (rtRel x.Rel)) st := by
  obtain ⟨⟨hHG, -, hlo, hhi, -, -, hdf⟩, -⟩ := hA.p
  let env := c30.envAt k g st.data
  have hb8 : env.regions[8]? = some (x.cell, 40) := by
    show some (g 29, 40) = _; rw [hHG.2.2.2.2.1]
  have hfl : ∀ i < 8, findWrite 8 i w30.S0.mem = some (.bin .add .W64 (.load 8 0 8) (.lit 1), i) ∧
      findWrite 8 i w30.S1.mem = some (.bin .add .W64 (.load 8 0 8) (.lit 1), i) := fun i hi ↦ by
    have h := List.all_eq_true.mp w30_flag i (List.mem_range.mpr hi)
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact h
  have hti : (g 30).toNat + 1 < 2 ^ 64 := by have := (reg x.m0 .rdx).isLt; omega
  have v30 : (Sym.var 30).eval env = BitVec.ofNat 64 (g 30).toNat := by
    show g 30 = _; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have v3 : (Sym.var 3).eval env = BitVec.ofNat 64 (reg x.m0 .rdx).toNat := by
    show g 3 = _; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; exact hA.fixed.regs .rdx
  have cE : (SBool.cmp .eq .W64 (.bin .add .W64 (.var 30) (.lit 1)) (.var 3)).eval env =
      decide ((g 30).toNat + 1 = (reg x.m0 .rdx).toNat) :=
    eq_cond (add_eval v30 lit_eval) v3 hti (reg x.m0 .rdx).isLt
  refine At2.walk hp hA w30 ⟨trivial, trivial, trivial⟩ ⟨fun st' ⟨hm, hc, hpc⟩ ↦ .done _ (.inl ?_),
    fun st' ⟨hm, hc, hpc⟩ ↦ .done _ (.inr ?_), trivial⟩
  · -- The return.
    have he := cond hc.1
    rw [cE] at he
    simp only [decide_eq_true_eq] at he
    have hok := w30_0
    have hwi : writesWithin w30.S0 [(8, 0, 8)] = true := by
      simp only [exitOk, Bool.and_eq_true] at hok
      exact hok.2
    obtain ⟨hD, -, hrt, hWc⟩ := release hx hA hm hwi fun i hi ↦ (hfl i hi).1
    obtain ⟨h1, h2, h3, h4⟩ := hA.exit hm hpc hok
    obtain ⟨σ, l, hst, -, hh⟩ := hrt
    refine ⟨h1, h2, by rw [← he]; exact hD, h4.mono fun a h ↦ ?_, ⟨σ, l, hst⟩,
      saved_rt _ h3 fun _ ↦ hx.rel_rtMem, (hm.df.trans hdf).trans hx.1.symm, hh⟩
    rcases h with h | h | h | h
    · obtain ⟨q, hq, rest⟩ := h
      simp only [c30, base, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
        or_false] at hq
      rcases hq with rfl | rfl | rfl
      · exact .inr (.inl (hx.frameLim (c := c30) rfl (g17_eq hA) (by decide)
          ⟨_, List.mem_singleton_self _, rest⟩).2)
      · exact .inr (.inr (.inl (.inl (cell_lim hb8 (by decide) ⟨_, List.mem_singleton_self _, rest⟩))))
      · exact .inr (.inr (.inl (.inl (hWc a ⟨_, List.mem_singleton_self _, rest⟩))))
    · rcases h with (⟨t, h1, h2, h⟩ | h) | h
      · exact .inl ⟨t, h1, by omega, h⟩
      · exact .inr (.inr (.inr (.inr h)))
      · exact .inl ⟨(g 30).toNat, hlo, hhi, h⟩
    · rcases h with h | h | h
      · exact .inr (.inl (InRange.mono (show InRange (stackBelow x.m0 x.n) (x.n - 176) a from h) (Nat.sub_le _ _)))
      · exact .inr (.inr (.inr (.inl h)))
      · exact .inr (.inr (.inl (.inr h)))
    · exact .inr (.inr (.inr (.inr h)))
  · -- The next tile.
    have he := cond hc.1
    rw [cE] at he
    simp only [decide_eq_false_iff_not] at he
    have hok := w30_1
    have hwi : writesWithin w30.S1 [(8, 0, 8)] = true := by
      simp only [edgeOk2, Bool.and_eq_true] at hok
      exact hok.1.1.2
    obtain ⟨hD, hmo, hrt, -⟩ := release hx hA hm hwi fun i hi ↦ (hfl i hi).2
    let g' := gOf [(30, .bin .add .W64 (.var 30) (.lit 1))] env
    have e30 : (g' 30).toNat = (g 30).toNat + 1 := by
      show ((Sym.bin .add .W64 (.var 30) (.lit 1)).eval env).toNat = _
      rw [add_eval v30 lit_eval, toNat_ofNat_lt hti]
    obtain ⟨h20, h21, h22, h23, h29, h41, ht⟩ := hHG
    have hHG' : HG { x with t := x.t + 1 } g' := ⟨h20, h21, h22, h23, h29, h41, by rw [e30, ht]⟩
    have hP : Ph { x with t := x.t + 1 } g' st'.data := by
      refine ⟨hHG', ?_, ?_, ?_, hmo, hrt, hm.df.trans hdf⟩
      · show (reg x.m0 .rsi).toNat ≤ (g' 30).toNat
        rw [e30]; omega
      · show (g' 30).toNat < (reg x.m0 .rdx).toNat
        rw [e30]; omega
      · rw [e30]; exact hD
    refine ⟨g', hA.next_out (B := head) (H' := Hh x) (P' := Ph { x with t := x.t + 1 }) hm hpc hok
      (fresh2_none (B := head) (by decide))
      (fun q hq ↦ aliasesH_eval (x := { x with t := x.t + 1 }) (c := head) hx rfl hHG' hmo q hq) (fun q hq ↦ by simp [head] at hq)
      (fun a h ↦ ?_) hP⟩
    rcases h with h | h
    · exact .inl (covered_all (ex := []) (fun _ _ ↦ rfl) w30_cov h)
    · refine .inr (.inl ?_)
      unfold Hh
      rw [e30]
      rcases h with (⟨t, h1, h2, h⟩ | h) | h
      · exact .inl ⟨t, h1, by omega, h⟩
      · exact .inr h
      · exact .inl ⟨(g 30).toNat, hlo, by omega, h⟩

end

end

end ProverX64V3Clmul.Ntt.Transpose
