module

public import ProverX64V3Clmul.Ntt.Transpose.MsgStart
public meta import ProverX64V3Clmul.Ntt.Transpose.Walks

/-!
# `transpose_lane_major`'s task closure: the lane loop's head

`c192_step`: from the lane loop's head (`c192`, `PL`), a padding lane's first row is zeroed; with one
row the lane is done (`LaneOut`), else the padding rows go on at `c210`; a message lane's rows go on
at `c240`. The other leaves are no run's: the lane past the tile, a message word past the message.
-/

namespace ProverX64V3Clmul.Ntt.Transpose

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Ntt.TransposeLaneMajorClosure0Closure0

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

public section

variable [Host] {k : Nat} {x : Ctx}

/-- **The lane loop's head**: a lane's first row, to its end (`LaneOut`), the padding rows (`c210`) or
the message rows (`c240`). -/
theorem c192_step (hp : Placed code k) (hx : Ok x) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 176 x.Out (Hh x) c192 (PL x) g st (rtRel x.Rel)) :
    Eventually (step1 Host.exe) (fun st' ↦ LaneOut k x ((g 47).toNat + 1) st' ∨
      (∃ g', At2 k x.m0 176 x.Out (Hh x) c210 (P210 x) g' st' (rtRel x.Rel) ∧ g' 47 = g 47) ∨
      (∃ g', At2 k x.m0 176 x.Out (Hh x) c240 (P240 x) g' st' (rtRel x.Rel) ∧ g' 47 = g 47)) st := by
  have hPL := hA.p
  obtain ⟨hTS, h36, h37, hlane, e55, e48, e52, e49, e53, l, len, hIn, hle, e54, hfill⟩ := hA.p
  have hTS0 := hTS
  obtain ⟨hHG, hVG, -, -, -, hmo, -⟩ := hTS0
  let env := c192.envAt k g st.data
  obtain ⟨_, _, hF, _, _⟩ := id hIn
  have hlenl : len ≤ l.2 := hF.2.2.2.1.2
  have hnwL : l.1.toNat + 64 * l.2 ≤ 2 ^ 64 := hF.2.2.2.2.2.2.1
  obtain ⟨hrwc, h8c, hml, hrows, hpadl, ht, hmlen⟩ := lane_bounds hx hTS
  have hg := hx.geom
  set lane := (g 47).toNat with hl
  set t := (g 30).toNat with htd
  have hcl : x.c.chunk < 2 ^ 64 := hx.chunk_lt
  have hrwl : x.c.rowWords < 2 ^ 64 := by omega
  have htrl : x.c.tileRows < 2 ^ 64 := hx.capture.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have v47 : (Sym.var 47).eval env = BitVec.ofNat 64 lane := by
    show g 47 = _; rw [hl, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have v30 : (Sym.var 30).eval env = BitVec.ofNat 64 t := by
    show g 30 = _; rw [htd, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have v37 : (Sym.var 37).eval env = BitVec.ofNat 64 x.c.rowWords := h37
  have v36 : (Sym.var 36).eval env = BitVec.ofNat 64 x.c.tileRows := h36
  have v43 : (Sym.var 43).eval env = BitVec.ofNat 64 x.c.chunk := hVG.2.2.2.2.2.2.2.1
  have v35 : (Sym.var 35).eval env = BitVec.ofNat 64 x.c.msgLen := hVG.2.2.2.2.2.2.1
  obtain ⟨v11, v12⟩ := pad_rows_loads (k := k) hx (c := c192) rfl hVG hmo (d := st.data)
  have e18 : g 18 = gotAddr "memcpy" :=
    (Env.base_eq (env := env) (b := g 18) (n := 8) rfl).symm.trans (hA.m.labels _ 2 rfl)
  have e19 : g 19 = gotAddr "memset" :=
    (Env.base_eq (env := env) (b := g 19) (n := 8) rfl).symm.trans (hA.m.labels _ 3 rfl)
  have hlc : lane < x.c.chunk := by omega
  -- The lane against the chunk, `pad`, `row_words`.
  have c43 : (SBool.cmp .eq .W64 (.var 43) (.var 47)).eval env = false := by
    rw [eq_cond v43 v47 hcl (by omega)]; simp; omega
  have c47 : (SBool.cmp .eq .W64 (.var 47) (.var 43)).eval env = false := by
    rw [eq_cond v47 v43 (by omega) hcl]; simp; omega
  have c47' : (SBool.cmp .eq .W64 (.var 47) (.bin .add .W64 (.var 43) (.lit 1))).eval env = false := by
    rw [eq_cond v47 (add_eval v43 lit_eval) (by omega) (by omega)]; simp; omega
  have cpad : (SBool.cmp .ult .W64 (.var 47) (.load 11 0 8)).eval env = decide (lane < x.c.pad) :=
    ult_cond v47 v11 (by omega) hpadl
  -- The message's word of the lane's first row.
  have vE : ∀ (hp : x.c.pad ≤ lane), (Sym.bin .add .W64 (.bin .mul .W64 (.var 36) (.var 30))
      (.bin .mul .W64 (.bin .add .W64 (.var 37) (.un .not .W64 (.var 47))) (.load 12 0 8))).eval env =
        BitVec.ofNat 64 (msgIdx x t lane 0) := fun _ ↦ by
    rw [add_eval (mul_eval v36 v30) (mul_eval (addNot_eval v47 v37 hlane hrwl) v12)]
    unfold msgIdx
    congr 1
    rw [Nat.mul_comm x.c.tileRows t]
    omega
  have hmi : ∀ (hp : x.c.pad ≤ lane), msgIdx x t lane 0 + x.c.tileRows ≤ x.c.msgLen := fun hp ↦ by
    have := msgIdx_lt (t := t) (r := 0) hp hlane ht hmlen
    omega
  have hzero : ∀ {S : SState} {st' : MachineState}, Match env S st'.data →
      (List.range 8).all (fun i ↦ findWrite 14 i S.mem == some (.lit 0, i)) = true →
      BytesAt st'.data.dmem (g 55) (List.replicate 8 0) := fun hm hw ↦ by
    have h := hm.bytesAt_write (show env.regions[14]? = some (g 55, 8) from rfl) (o := 0) (n := 8)
      (v := .lit 0) (by decide) fun i hi ↦ by
        rw [Nat.zero_add]
        exact beq_iff_eq.mp (List.all_eq_true.mp hw i (List.mem_range.mpr hi))
    rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, show (Sym.lit 0).eval env = BitVec.ofNat 64 0
      from rfl, zeros_eq] at h
  -- A padding lane's first row, as the edges write it.
  have row0 : ∀ {S : SState} {st' : MachineState} {lim : List (Nat × Nat × Nat)},
      Match env S st'.data → writesWithin S lim = true → lim = [(14, 0, 8)] →
      (List.range 8).all (fun i ↦ findWrite 14 i S.mem == some (.lit 0, i)) = true → lane < x.c.pad →
      (∀ a, InLim env lim a → InRange (g 54) (8 * x.c.chunk) a) ∧
        Filled x (g 54) t lane st'.data.dmem ∧ Rows x (g 54) t lane 1 st'.data.dmem := by
    intro S st' lim hm hwi hlim hw hpd
    subst hlim
    have hs := hm.sameOutside_within hA.wf hwi
    have hW : ∀ a, InLim env [(14, 0, 8)] a →
        ∃ k < 8, a = g 54 + BitVec.ofNat 64 (8 * lane) + BitVec.ofNat 64 k := fun a h ↦ by
      obtain ⟨k, hk, rfl⟩ := inLim_word (show env.regions[14]? = some (g 55, 8) from rfl) h
      exact ⟨k, hk, by rw [e55]⟩
    have hnw : (g 54).toNat + 8 * x.c.chunk ≤ 2 ^ 64 := by rw [e54]; omega
    refine ⟨fun a h ↦ ?_, Filled.keep hfill hs hW (Nat.mod_eq_of_lt hlane) hlc (le_refl _) hnw,
      fun r' hr' ↦ ?_⟩
    · obtain ⟨k, hk, rfl⟩ := hW a h
      exact word_inTile hlc hk
    · obtain rfl : r' = 0 := by omega
      have e0 : 0 * x.c.rowWords + lane = lane := by simp
      rw [pad_word (r := 0) hpd hlane, e0, ← e55]
      exact hzero hm hw
  have cov := lane_cov
  simp only [Bool.and_eq_true] at cov
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨-, cv240⟩, cv210⟩, cv306⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := cov
  have cvNext : c192.dirty.all (covered σNext [] c192 c192) = true := by
    have cov := lane_cov
    simp only [Bool.and_eq_true] at cov
    exact cov.1.1.1.1.1.1.1.1.1
  have z6 : (List.range 8).all (fun i ↦ findWrite 14 i w192.S6.mem == some (.lit 0, i)) = true :=
    List.all_eq_true.mpr fun i hi ↦ (Bool.and_eq_true _ _ ▸ List.all_eq_true.mp w192_zero i hi).1
  have z7 : (List.range 8).all (fun i ↦ findWrite 14 i w192.S7.mem == some (.lit 0, i)) = true :=
    List.all_eq_true.mpr fun i hi ↦ (Bool.and_eq_true _ _ ▸ List.all_eq_true.mp w192_zero i hi).2
  have vR : (Sym.bin .add .W64 (.var 37) (.lit 18446744073709551615)).eval env =
      BitVec.ofNat 64 (x.c.rowWords - 1) := addLit_eval v37 (c := 1) rfl (by omega)
  have vC : (Sym.bin .add .W64 (.var 43) (.un .not .W64 (.var 47))).eval env =
      BitVec.ofNat 64 (x.c.chunk - 1 - lane) := addNot_eval v47 v43 hlc hcl
  have cRC : (SBool.cmp .ult .W64 (.bin .add .W64 (.var 37) (.lit 18446744073709551615))
      (.bin .add .W64 (.var 43) (.un .not .W64 (.var 47)))).eval env =
        decide (x.c.rowWords - 1 < x.c.chunk - 1 - lane) := ult_cond vR vC (by omega) (by omega)
  have cLast : (SBool.cmp .eq .W64 (.bin .add .W64 (.var 47) (.lit 1)) (.var 37)).eval env =
      decide (lane + 1 = x.c.rowWords) := eq_cond (add_eval v47 lit_eval) v37 (by omega) hrwl
  have hchunk : x.c.chunk = x.c.tileRows * x.c.rowWords := hg.2.2.2.1
  have htr0 : 0 < x.c.tileRows := hg.2.1
  -- A padding lane of one row: done.
  have one : ∀ {S : SState} {st' : MachineState} {lim : List (Nat × Nat × Nat)},
      Match env S st'.data → writesWithin S lim = true → lim = [(14, 0, 8)] →
      (List.range 8).all (fun i ↦ findWrite 14 i S.mem == some (.lit 0, i)) = true → lane < x.c.pad →
      x.c.chunk - 1 - lane ≤ x.c.rowWords - 1 →
      (∀ a, InLim env lim a → InRange (g 54) (8 * x.c.chunk) a) ∧
        Filled x (g 54) t (lane + 1) st'.data.dmem := by
    intro S st' lim hm hwi hlim hw hpd hrc
    obtain ⟨hW, hF', hR'⟩ := row0 hm hwi hlim hw hpd
    have h1 : x.c.tileRows = 1 := by
      rcases Nat.lt_or_ge x.c.tileRows 2 with h | h
      · omega
      · have := Nat.mul_le_mul_right x.c.rowWords h
        omega
    exact ⟨hW, Filled.succ hF' (by rw [h1]; exact hR') hg⟩
  refine At2.walk hp hA w192 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
    trivial, trivial, trivial, trivial⟩ ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
  · exact fun _ ⟨_, hc, _⟩ ↦ absurd (cond hc.1) (by rw [c47']; decide)
  · intro _ ⟨_, hc, _⟩
    have hp' : x.c.pad ≤ lane := by
      have h := cond hc.2.1
      rw [not_eval, cpad] at h
      simpa using h
    have h := cond hc.1
    rw [ult_cond v35 (vE hp') hml (by have := hmi hp'; omega)] at h
    have := hmi hp'
    simp at h
    omega
  · intro _ ⟨_, hc, _⟩
    have hp' : x.c.pad ≤ lane := by
      have h := cond hc.2.2.1
      rw [not_eval, cpad] at h
      simpa using h
    have hmi' := hmi hp'
    refine (gt_false (cond hc.1) ?_).elim
    rw [v36, sub_eval v35 (vE hp') hml (by omega), toNat_ofNat_lt htrl, toNat_ofNat_lt (by omega)]
    omega
  · exact fun _ ⟨_, hc, _⟩ ↦ absurd (cond hc.2.1) (by rw [c43]; decide)
  · exact fun _ ⟨_, hc, _⟩ ↦ absurd (cond hc.2.1) (by rw [c43]; decide)
  · intro st' ⟨hm, hc, hpc⟩
    have hp' : x.c.pad ≤ lane := by
      have h := cond hc.2.2.2.1
      rw [not_eval, cpad] at h
      simpa using h
    exact .done _ (.inr (.inr (msg_start hx hA hPL e18 e19 hm hpc hp' (vE hp') (hmi hp'))))
  · exact fun _ ⟨_, hc, _⟩ ↦ absurd (cond hc.2.1) (by rw [c47]; decide)
  · exact fun _ ⟨_, hc, _⟩ ↦ absurd (cond hc.2.1) (by rw [c47]; decide)
  · intro st' ⟨hm, hc, hpc⟩
    have hok := w192_8
    have hwi : writesWithin w192.S6 [(14, 0, 8)] = true := by
      simp only [edgeOk2, Bool.and_eq_true] at hok
      exact hok.1.1.2
    have hl1 := cond hc.1
    have hrc := cond hc.2.1
    have hpd := cond hc.2.2.2.1
    rw [cLast] at hl1
    rw [not_eval, cRC] at hrc
    rw [not_eval, cpad] at hpd
    simp only [decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_lt,
      Bool.not_eq_false'] at hl1 hrc hpd
    obtain ⟨hW, hF'⟩ := one hm hwi rfl z6 hpd hrc
    exact .done _ (.inl (.inl (end_lane hx hA hPL hm hpc hok cv306 hW (by rw [← hl1]; exact hF'))))
  · intro st' ⟨hm, hc, hpc⟩
    have hok := w192_9
    have hwi : writesWithin w192.S6 [(14, 0, 8)] = true := by
      simp only [edgeOk2, Bool.and_eq_true] at hok
      exact hok.1.1.2
    have hl1 := cond hc.1
    have hrc := cond hc.2.1
    have hpd := cond hc.2.2.2.1
    rw [cLast] at hl1
    rw [not_eval, cRC] at hrc
    rw [not_eval, cpad] at hpd
    simp only [decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_true', Nat.not_lt,
      Bool.not_eq_false'] at hl1 hrc hpd
    obtain ⟨hW, hF'⟩ := one hm hwi rfl z6 hpd hrc
    exact .done _ (.inl (.inr (next_lane hx hA e18 e19 hPL hm hpc hok cvNext hW hl1 hF')))
  · intro st' ⟨hm, hc, hpc⟩
    have hrc := cond hc.1
    have hpd := cond hc.2.2.1
    rw [not_eval, cRC] at hrc
    rw [not_eval, cpad] at hpd
    simp only [decide_eq_true_eq, Bool.not_eq_false'] at hrc hpd
    exact .done _ (.inr (.inl (pad_start hx hA hPL e18 e19 hm hpc hpd hrc (row0 hm (by
      have hok := w192_10
      simp only [edgeOk2, Bool.and_eq_true] at hok
      exact hok.1.1.2) rfl z7 hpd))))

end

end ProverX64V3Clmul.Ntt.Transpose
