module

public import ProverX64V3Clmul.Ntt.Transpose.MsgNext
public import ProverX64V3Clmul.Ntt.Transpose.LaneHead
public meta import ProverX64V3Clmul.Ntt.Transpose.Walks

/-!
# `transpose_lane_major`'s task closure: a message lane's rows and the lane loop

`c240_step`: at a message lane's row `r` (`c240`, `P240`) the closure copies the message's word to the
row's word, then goes to the next row or ends the lane (`LaneOut`). `msg_loop`: the rows to the
lane's end, by the words left (ghost `57`). `lane_loop`: the lanes to the copy out.
-/

namespace ProverX64V3Clmul.Ntt.Transpose

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Ntt.TransposeLaneMajorClosure0Closure0

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

public section

variable [Host] {k : Nat} {x : Ctx}

/-- **A message lane's row `r`**: copied, to the next row (the words left fewer) or the lane's end. -/
theorem c240_step (hp : Placed code k) (hx : Ok x) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 176 x.Out (Hh x) c240 (P240 x) g st (rtRel x.Rel)) :
    Eventually (step1 Host.exe) (fun st' ↦ LaneOut k x ((g 47).toNat + 1) st' ∨
      ∃ g', At2 k x.m0 176 x.Out (Hh x) c240 (P240 x) g' st' (rtRel x.Rel) ∧ g' 47 = g 47 ∧
        (g' 57).toNat < (g 57).toNat) st := by
  obtain ⟨hPL, hp', r, hr, e56, e58, e57, e59, hrows⟩ := hA.p
  have hPL0 := hPL
  obtain ⟨hTS, h36, h37, hlane, e55, e48, e52, e49, e53, l, len, hIn, hle, e54, hfill⟩ := hPL0
  have hTS0 := hTS
  obtain ⟨hHG, hVG, -, -, -, hmo, -⟩ := hTS0
  let env := c240.envAt k g st.data
  obtain ⟨_, _, hF, _, hR⟩ := id hIn
  have hlenl : len ≤ l.2 := hF.2.2.2.1.2
  have hnwL : l.1.toNat + 64 * l.2 ≤ 2 ^ 64 := hF.2.2.2.2.2.2.1
  obtain ⟨hrwc, h8c, hml, -, -, ht, hmlen⟩ := lane_bounds hx hTS
  have hg := hx.geom
  set lane := (g 47).toNat with hl
  set t := (g 30).toNat with htd
  have hchunk : x.c.chunk = x.c.tileRows * x.c.rowWords := hg.2.2.2.1
  have hcl : x.c.chunk < 2 ^ 64 := hx.chunk_lt
  have htrl : x.c.tileRows < 2 ^ 64 := hx.capture.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hj := row_lt hg hr hlane
  set m := x.c.chunk - 1 - (r * x.c.rowWords + lane) with hmdef
  have hnwT : (g 54).toNat + 8 * x.c.chunk ≤ 2 ^ 64 := by rw [e54]; omega
  have hmi := msgIdx_lt (t := t) (r := r) hp' hlane ht hmlen
  have v47 : (Sym.var 47).eval env = BitVec.ofNat 64 lane := by
    show g 47 = _; rw [hl, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have v37 : (Sym.var 37).eval env = BitVec.ofNat 64 x.c.rowWords := h37
  have v57 : (Sym.bin .shr .W64 (.var 57) (.lit 3)).eval env = BitVec.ofNat 64 m :=
    shr3_eval (show g 57 = _ from e57) (by omega)
  have vR : (Sym.bin .add .W64 (.var 37) (.lit 18446744073709551615)).eval env =
      BitVec.ofNat 64 (x.c.rowWords - 1) := addLit_eval v37 (c := 1) rfl (by omega)
  have cRC : (SBool.cmp .ult .W64 (.bin .add .W64 (.var 37) (.lit 18446744073709551615))
      (.bin .shr .W64 (.var 57) (.lit 3))).eval env = decide (x.c.rowWords - 1 < m) :=
    ult_cond vR v57 (by omega) (by omega)
  have cLast : (SBool.cmp .eq .W64 (.bin .add .W64 (.var 47) (.lit 1)) (.var 37)).eval env =
      decide (lane + 1 = x.c.rowWords) := eq_cond (add_eval v47 lit_eval) v37 (by omega) (by omega)
  have cZ : (SBool.cmp .eq .W64 (.bin .and .W64 (.var 59) (.var 59)) (.lit 0)).eval env =
      decide (8 * (x.c.tileRows - 1 - r) = 0) := by
    have htrc : x.c.tileRows ≤ x.c.chunk := by
      rw [hchunk]; exact Nat.le_mul_of_pos_right _ (by omega)
    refine eq_cond ?_ lit_eval (by omega) (by decide)
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, BitVec.and_self]
    exact e59
  have e18 : g 18 = gotAddr "memcpy" :=
    (Env.base_eq (env := env) (b := g 18) (n := 8) rfl).symm.trans (hA.m.labels _ 2 rfl)
  have e19 : g 19 = gotAddr "memset" :=
    (Env.base_eq (env := env) (b := g 19) (n := 8) rfl).symm.trans (hA.m.labels _ 3 rfl)
  have hb14 : env.regions[14]? = some (g 56, 8) := rfl
  have hb15 : env.regions[15]? = some (g 58, 8) := rfl
  -- The row's word copied, as the walk's leaves write it.
  have wr : ∀ {S : SState} {st' : MachineState}, Match env S st'.data →
      writesWithin S [(14, 0, 8)] = true →
      (List.range 8).all (fun i ↦ findWrite 14 i S.mem == some (.load 15 0 8, i)) = true →
      (∀ a, InLim env [(14, 0, 8)] a → InRange (g 54) (8 * x.c.chunk) a) ∧
        Rows x (g 54) t lane (r + 1) st'.data.dmem ∧ Filled x (g 54) t lane st'.data.dmem :=
    fun hm hwi hw ↦ by
      have hs := hm.sameOutside_within hA.wf hwi
      have hc := copy_word (k := k) hx hm hmo hb14 hb15 hw (m := msgIdx x t lane r) (by omega) e58
      rw [e56, ← msg_word (r := r) hp' hlane] at hc
      refine row_write hs hnwT hg hlane hr (fun a h ↦ ?_) hrows hfill hc
      obtain ⟨k, hk, rfl⟩ := inLim_word hb14 h
      exact ⟨k, hk, by rw [e56]⟩
  have cp : ∀ S : SState, S = w240.S0 ∨ S = w240.S1 ∨ S = w240.S2 →
      (List.range 8).all (fun i ↦ findWrite 14 i S.mem == some (.load 15 0 8, i)) = true := by
    rintro S (rfl | rfl | rfl) <;> refine List.all_eq_true.mpr fun i hi ↦ ?_ <;>
      have h := List.all_eq_true.mp w240_copy i hi <;> simp only [Bool.and_eq_true] at h
    · exact h.1.1
    · exact h.1.2
    · exact h.2
  have cov := lane_cov
  simp only [Bool.and_eq_true] at cov
  have last : ∀ {st' : MachineState}, ¬ x.c.rowWords - 1 < m →
      Rows x (g 54) t lane (r + 1) st'.data.dmem → Filled x (g 54) t lane st'.data.dmem →
      Filled x (g 54) t (lane + 1) st'.data.dmem := fun hm' hR' hF' ↦ by
    have h1 : x.c.tileRows = r + 1 := by
      rcases Nat.lt_or_ge (r + 1) x.c.tileRows with h | h
      · have := Nat.mul_le_mul_right x.c.rowWords (show r + 2 ≤ x.c.tileRows by omega)
        rw [Nat.add_mul] at this
        omega
      · omega
    exact Filled.succ hF' (by rw [h1]; exact hR') hg
  have more : x.c.rowWords - 1 < m → r + 1 < x.c.tileRows := fun hrc ↦ by
    rcases Nat.lt_or_ge (r + 1) x.c.tileRows with h | h
    · exact h
    · have := Nat.mul_le_mul_right x.c.rowWords h
      rw [show (r + 1) * x.c.rowWords = r * x.c.rowWords + x.c.rowWords from Nat.succ_mul _ _] at this
      omega
  refine At2.walk hp hA w240 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩
    ⟨?_, ?_, ?_, ?_, ?_, trivial⟩
  · intro st' ⟨hm, hc, hpc⟩
    have hok := w240_0
    have hwi : writesWithin w240.S0 [(14, 0, 8)] = true := by
      simp only [edgeOk2, Bool.and_eq_true] at hok
      exact hok.1.1.2
    have hl1 := cond hc.1
    have hrc := cond hc.2.1
    rw [cLast] at hl1
    rw [not_eval, cRC] at hrc
    simp only [decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not] at hl1 hrc
    obtain ⟨hW, hR', hF'⟩ := wr hm hwi (cp _ (.inl rfl))
    exact .done _ (.inl (.inl (end_lane hx hA hPL hm hpc hok cov.1.1.2 hW
      (by rw [← hl1]; exact last hrc hR' hF'))))
  · intro st' ⟨hm, hc, hpc⟩
    have hok := w240_1
    have hwi : writesWithin w240.S0 [(14, 0, 8)] = true := by
      simp only [edgeOk2, Bool.and_eq_true] at hok
      exact hok.1.1.2
    have hl1 := cond hc.1
    have hrc := cond hc.2.1
    rw [cLast] at hl1
    rw [not_eval, cRC] at hrc
    simp only [decide_eq_false_iff_not, Bool.not_eq_true'] at hl1 hrc
    obtain ⟨hW, hR', hF'⟩ := wr hm hwi (cp _ (.inl rfl))
    exact .done _ (.inl (.inr (next_lane hx hA e18 e19 hPL hm hpc hok cov.1.2 hW hl1
      (last hrc hR' hF'))))
  · intro st' ⟨hm, hc, hpc⟩
    have hrc := cond hc.2.1
    rw [not_eval, cRC] at hrc
    simp only [Bool.not_eq_false', decide_eq_true_eq] at hrc
    have hwi : writesWithin w240.S1 [(14, 0, 8)] = true := by
      have hok := w240_2
      simp only [edgeOk2, Bool.and_eq_true] at hok
      exact hok.1.1.2
    obtain ⟨hW, hR', hF'⟩ := wr hm hwi (cp _ (.inr (.inl rfl)))
    exact .done _ (.inr (msg_next hx hA hPL e18 e19 hm hpc hW hp' (more hrc) e56 e58 e57 e59 hR' hF'))
  · intro _ ⟨_, hc, _⟩
    have hz := cond hc.2.1
    have hrc := cond hc.2.2.1
    rw [not_eval, cZ] at hz
    rw [not_eval, cRC] at hrc
    simp only [Bool.not_eq_false', decide_eq_true_eq] at hz hrc
    have := more hrc
    omega
  · intro _ ⟨_, hc, _⟩
    have hz := cond hc.2.1
    have hrc := cond hc.2.2.1
    rw [not_eval, cZ] at hz
    rw [not_eval, cRC] at hrc
    simp only [Bool.not_eq_false', decide_eq_true_eq] at hz hrc
    have := more hrc
    omega

/-- **A message lane's rows** to the lane's end, by the words left. -/
theorem msg_loop (hp : Placed code k) (hx : Ok x) :
    ∀ n {g : Nat → BitVec 64} {st : MachineState}, (g 57).toNat < n →
      At2 k x.m0 176 x.Out (Hh x) c240 (P240 x) g st (rtRel x.Rel) →
      Eventually (step1 Host.exe) (LaneOut k x ((g 47).toNat + 1)) st
  | 0, _, _, hn, _ => absurd hn (Nat.not_lt_zero _)
  | n + 1, g, _, hn, hA => Eventually.bind (c240_step hp hx hA) fun _ h ↦ h.elim (.done _)
      fun ⟨g', hA', e47, hlt⟩ ↦ by rw [← e47]; exact msg_loop hp hx n (by omega) hA'

/-- **A lane**: from the lane loop's head to the next lane or the copy out. -/
theorem lane_step (hp : Placed code k) (hx : Ok x) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 176 x.Out (Hh x) c192 (PL x) g st (rtRel x.Rel)) :
    Eventually (step1 Host.exe) (LaneOut k x ((g 47).toNat + 1)) st :=
  Eventually.bind (c192_step hp hx hA) fun _ h ↦ by
    rcases h with h | ⟨g', hA', e47⟩ | ⟨g', hA', e47⟩
    · exact .done _ h
    · rw [← e47]; exact pad_loop hp hx _ (Nat.lt_succ_self _) hA'
    · rw [← e47]; exact msg_loop hp hx _ (Nat.lt_succ_self _) hA'

/-- **The lane loop**: from its head to the copy out, by the lanes left. -/
theorem lane_loop (hp : Placed code k) (hx : Ok x) :
    ∀ n {g : Nat → BitVec 64} {st : MachineState}, x.c.rowWords - (g 47).toNat < n →
      At2 k x.m0 176 x.Out (Hh x) c192 (PL x) g st (rtRel x.Rel) →
      Eventually (step1 Host.exe) (fun st' ↦ ∃ g', At2 k x.m0 176 x.Out (Hh x) c306 (P306 x) g' st' (rtRel x.Rel)) st
  | 0, _, _, hn, _ => absurd hn (Nat.not_lt_zero _)
  | n + 1, g, _, hn, hA => Eventually.bind (lane_step hp hx hA) fun _ h ↦ by
      rcases h with h | ⟨g', hA', e47⟩
      · exact .done _ h
      · have := hA.p.2.2.2.1
        exact lane_loop hp hx n (by omega) hA'

end

end ProverX64V3Clmul.Ntt.Transpose
