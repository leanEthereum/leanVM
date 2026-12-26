module

public import ProverX64V3Clmul.Ntt.Transpose.LaneStep
public meta import ProverX64V3Clmul.Ntt.Transpose.Walks

/-!
# `transpose_lane_major`'s task closure: a padding lane's rows

`c210_step`: at a padding lane's row `r ≥ 1` (`c210`, `P210`) the closure zeroes the row's word, then
goes to the next row or ends the lane (`LaneOut`). `pad_loop`: the rows to the lane's end, by the
words left (ghost `57`). `row_write`: a row's word written keeps the rows before it and the lanes
before the lane.
-/

namespace ProverX64V3Clmul.Ntt.Transpose

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Ntt.TransposeLaneMajorClosure0Closure0

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

public section

section
variable [Kraken.Labels] {x : Ctx}

/-- **A row's word written**: the rows of the lane up to it and the lanes before it. -/
theorem row_write {env : Env} {lim : List (Nat × Nat × Nat)} {d d' : DataMem}
    (hs : SameOutside d d' (InLim env lim)) {b : BitVec 64} {t lane r : Nat}
    (hnw : b.toNat + 8 * x.c.chunk ≤ 2 ^ 64) (hg : x.c.Geometry) (hl : lane < x.c.rowWords)
    (hr : r < x.c.tileRows)
    (hW : ∀ a, InLim env lim a →
      ∃ k < 8, a = b + BitVec.ofNat 64 (8 * (r * x.c.rowWords + lane)) + BitVec.ofNat 64 k)
    (hrows : Rows x b t lane r d) (hfill : Filled x b t lane d)
    (hnew : BytesAt d' (b + BitVec.ofNat 64 (8 * (r * x.c.rowWords + lane)))
      (x.c.tileBytes x.m0.dmem t (r * x.c.rowWords + lane))) :
    (∀ a, InLim env lim a → InRange b (8 * x.c.chunk) a) ∧ Rows x b t lane (r + 1) d' ∧
      Filled x b t lane d' := by
  have hj := row_lt hg hr hl
  refine ⟨fun a h ↦ ?_, (hrows.keep hs hW hj hnw hl).succ hnew,
    Filled.keep hfill hs hW (lane_mod hl) hj (le_refl _) hnw⟩
  obtain ⟨k, hk, rfl⟩ := hW a h
  exact word_inTile hj hk

end

variable [Host] {k : Nat} {x : Ctx}

/-- **A padding lane's next row** (`c210` to `c210`), its row `r` zeroed. -/
theorem pad_next (hx : Ok x) {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k x.m0 176 x.Out (Hh x) c210 P g st (rtRel x.Rel)) (hPL : PL x g st.data)
    (e18 : g 18 = gotAddr "memcpy") (e19 : g 19 = gotAddr "memset") {st' : MachineState}
    (hm : Match (c210.envAt k g st.data) w210.S0 st'.data) (hpc : st'.pc = Host.addrOf (k + 210))
    (hok : edgeOk2 σ210n c210 c210 15 w210.S0 [(15, 0, 8)] = true)
    (hcov : c210.dirty.all (covered σ210n [] c210 c210) = true)
    (hW : ∀ a, InLim (c210.envAt k g st.data) [(15, 0, 8)] a → InRange (g 54) (8 * x.c.chunk) a)
    (hpd : (g 47).toNat < x.c.pad) {r : Nat} (hr1 : 1 ≤ r) (hr : r + 1 < x.c.tileRows)
    (e56 : g 56 = g 54 + BitVec.ofNat 64 (8 * (r * x.c.rowWords + (g 47).toNat)))
    (e57 : g 57 = BitVec.ofNat 64 (8 * (x.c.chunk - 1 - (r * x.c.rowWords + (g 47).toNat))))
    (hR' : Rows x (g 54) (g 30).toNat (g 47).toNat (r + 1) st'.data.dmem)
    (hF' : Filled x (g 54) (g 30).toNat (g 47).toNat st'.data.dmem) :
    ∃ g', At2 k x.m0 176 x.Out (Hh x) c210 (P210 x) g' st' (rtRel x.Rel) ∧ g' 47 = g 47 ∧
      (g' 57).toNat < (g 57).toNat := by
  obtain ⟨hTS, h36, h37, hlane, e55, e48, e52, e49, e53, l, len, hIn, hle, e54, -⟩ := hPL
  have hTS0 := hTS
  obtain ⟨hHG, hVG, -, -, -, -, -⟩ := hTS0
  let env := c210.envAt k g st.data
  let g' := gOf σ210n env
  have hwi : writesWithin w210.S0 [(15, 0, 8)] = true := by
    simp only [edgeOk2, Bool.and_eq_true] at hok
    exact hok.1.1.2
  have hk := hm.kept_ro hA.wf
  have hs := hm.sameOutside_within hA.wf hwi
  obtain ⟨_, _, hF, _, hR⟩ := id hIn
  have hlenl : len ≤ l.2 := hF.2.2.2.1.2
  have hnwL : l.1.toNat + 64 * l.2 ≤ 2 ^ 64 := hF.2.2.2.2.2.2.1
  have hcw : ∀ a, InRange (g 54) (8 * x.c.chunk) a → InRange (lineBlock l).1 (lineBlock l).2 a :=
    fun a h ↦ by rw [e54] at h; exact InRange.mono h (by unfold lineBlock lineBytes; dsimp only; omega)
  obtain ⟨hTS', hIn'⟩ := lane_mem hx hTS hIn hk hs (fun a h ↦ hcw a (hW a h)) hm.df
  obtain ⟨hrwc, h8c, -⟩ := lane_bounds hx hTS
  have hg := hx.geom
  set lane := (g 47).toNat with hl
  have hj := row_lt hg hr hlane
  have hk' : KeptRel (rtRel x.Rel) x.m0.dmem st'.data.dmem := hA.kept.trans hk
  have hcL : x.c.chunk ≤ 8 * l.2 := by omega
  have hnwT : (g 54).toNat + 8 * x.c.chunk ≤ 2 ^ 64 := by rw [e54]; omega
  have hs1 : (r + 1) * x.c.rowWords = r * x.c.rowWords + x.c.rowWords := Nat.succ_mul _ _
  have e56' : g' 56 = g 54 + BitVec.ofNat 64 (8 * ((r + 1) * x.c.rowWords + lane)) := by
    show g 37 * BitVec.ofNat 64 8 + (g 56 + BitVec.ofInt 64 0) = _
    rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, e56, h37, ofNat_mul_ofNat, BitVec.add_comm,
      BitVec.add_assoc, ← BitVec.ofNat_add, hs1]
    congr 2
    omega
  have e57' : g' 57 = BitVec.ofNat 64 (8 * (x.c.chunk - 1 - ((r + 1) * x.c.rowWords + lane))) := by
    show g 57 - g 37 * BitVec.ofNat 64 8 = _
    have : (r + 1) * x.c.rowWords + lane < x.c.chunk := row_lt hg hr hlane
    rw [hs1] at this ⊢
    rw [e57, h37, ofNat_mul_ofNat, ofNat_sub_ofNat (by omega) (by omega)]
    congr 1
    omega
  have hb14 : (c210.regions g')[14]? = some (g' 55, 8) := rfl
  have hb15 : (c210.regions g')[15]? = some (g' 56, 8) := rfl
  have hr1' : (r + 1) * x.c.rowWords + lane < x.c.chunk := row_lt hg hr hlane
  refine ⟨g', lane_edge hA hm hpc hok hcov rfl
    (fun a h ↦ (hR.linesOut hx.tlsT (hcw a (hW a h))).elim .inl .inr) ?_ ?_
    (fun q hq ↦ by simp [c210, base] at hq) ⟨⟨hTS', h36, h37, hlane, e55, e48, e52, e49, e53, l, len, hIn',
      hle, e54, hF'⟩, hpd, r + 1, by omega, hr, e56', e57', hR'⟩, rfl, ?_⟩
  · refine fresh_lane hx (B := c210) (g := g') rfl hHG hVG (g17_eq hA : g 17 = x.fb)
      (hA.fixed.regs .rdi : g 5 = _) e18 e19 hk' hIn' (p := 15) (by decide) (fun r h ↦ h)
      (fun r' hr' b n hb ↦ ?_) (fun r' r2 b b2 hne' _ _ hb hb2 _ _ ↦ ?_)
    · have h16 := regions_lt hb
      have : c210.rs.length = 16 := rfl
      rcases (show r' = 14 ∨ r' = 15 by omega) with rfl | rfl
      · rw [hb14, Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        exact Or.inl ⟨by decide, rfl, lane, by omega, by show g 55 = _; rw [e55, e54]⟩
      · rw [hb15, Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        exact Or.inl ⟨by decide, rfl, (r + 1) * x.c.rowWords + lane, by omega, by rw [e56', e54]⟩
    · have h1 := regions_lt hb
      have h2 := regions_lt hb2
      have : c210.rs.length = 16 := rfl
      have w14 : g' 55 = g 54 + BitVec.ofNat 64 (8 * lane) := e55
      have hne2 : lane ≠ (r + 1) * x.c.rowWords + lane := by rw [hs1]; omega
      rcases (show (r' = 14 ∧ r2 = 15) ∨ (r' = 15 ∧ r2 = 14) by omega) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [hb14, Option.some.injEq] at hb
        rw [hb15, Option.some.injEq] at hb2
        cases hb; cases hb2
        rw [w14, e56']
        exact words_ne hnwT (by omega) hr1' hne2
      · rw [hb15, Option.some.injEq] at hb
        rw [hb14, Option.some.injEq] at hb2
        cases hb; cases hb2
        rw [w14, e56']
        exact words_ne hnwT hr1' (by omega) (Ne.symm hne2)
  · intro q hq
    rw [show c210.aliases = aliasesV ++ [lwAlias] from rfl, List.mem_append] at hq
    rcases hq with hq | hq
    · exact aliasesV_eval (k := k) (c := c210) (g' := g') hx rfl hHG hVG hTS'.2.2.2.2.2.1 q hq
    · rw [List.mem_singleton] at hq
      subst hq
      show g 54 + g 47 * BitVec.ofNat 64 8 = (c210.envAt k g' st'.data).base 14 + BitVec.ofInt 64 0
      rw [Env.base_eq (env := c210.envAt k g' st'.data) hb14, show g' 55 = g 55 from rfl, e55,
        show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
      have hg47 : g 47 = BitVec.ofNat 64 lane := by rw [hl, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      rw [hg47, ofNat_mul_ofNat, Nat.mul_comm]
  · rw [e57', e57, toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega), hs1]
    rw [hs1] at hr1'
    omega

/-- **A padding lane's row `r ≥ 1`**: zeroed, to the next row (the words left fewer) or the lane's
end. -/
theorem c210_step (hp : Placed code k) (hx : Ok x) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 176 x.Out (Hh x) c210 (P210 x) g st (rtRel x.Rel)) :
    Eventually (step1 Host.exe) (fun st' ↦ LaneOut k x ((g 47).toNat + 1) st' ∨
      ∃ g', At2 k x.m0 176 x.Out (Hh x) c210 (P210 x) g' st' (rtRel x.Rel) ∧ g' 47 = g 47 ∧
        (g' 57).toNat < (g 57).toNat) st := by
  obtain ⟨hPL, hpd, r, hr1, hr, e56, e57, hrows⟩ := hA.p
  have hPL0 := hPL
  obtain ⟨hTS, h36, h37, hlane, e55, e48, e52, e49, e53, l, len, hIn, hle, e54, hfill⟩ := hPL0
  have hTS0 := hTS
  obtain ⟨hHG, hVG, -, -, -, hmo, -⟩ := hTS0
  let env := c210.envAt k g st.data
  obtain ⟨_, _, hF, _, hR⟩ := id hIn
  have hlenl : len ≤ l.2 := hF.2.2.2.1.2
  have hnwL : l.1.toNat + 64 * l.2 ≤ 2 ^ 64 := hF.2.2.2.2.2.2.1
  obtain ⟨hrwc, h8c, -⟩ := lane_bounds hx hTS
  have hg := hx.geom
  set lane := (g 47).toNat with hl
  have hchunk : x.c.chunk = x.c.tileRows * x.c.rowWords := hg.2.2.2.1
  have hcl : x.c.chunk < 2 ^ 64 := hx.chunk_lt
  have hj := row_lt hg hr hlane
  set m := x.c.chunk - 1 - (r * x.c.rowWords + lane) with hmdef
  have hnwT : (g 54).toNat + 8 * x.c.chunk ≤ 2 ^ 64 := by rw [e54]; omega
  have hcL : x.c.chunk ≤ 8 * l.2 := by omega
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
  have e18 : g 18 = gotAddr "memcpy" :=
    (Env.base_eq (env := env) (b := g 18) (n := 8) rfl).symm.trans (hA.m.labels _ 2 rfl)
  have e19 : g 19 = gotAddr "memset" :=
    (Env.base_eq (env := env) (b := g 19) (n := 8) rfl).symm.trans (hA.m.labels _ 3 rfl)
  have hb15 : env.regions[15]? = some (g 56, 8) := rfl
  -- The row's word zeroed, as the walk's leaves write it.
  have wr : ∀ {S : SState} {st' : MachineState}, Match env S st'.data →
      writesWithin S [(15, 0, 8)] = true →
      (List.range 8).all (fun i ↦ findWrite 15 i S.mem == some (.lit 0, i)) = true →
      (∀ a, InLim env [(15, 0, 8)] a → InRange (g 54) (8 * x.c.chunk) a) ∧
        Rows x (g 54) (g 30).toNat lane (r + 1) st'.data.dmem ∧
        Filled x (g 54) (g 30).toNat lane st'.data.dmem := fun hm hwi hw ↦ by
    have hs := hm.sameOutside_within hA.wf hwi
    have hz := hm.bytesAt_write hb15 (o := 0) (n := 8) (v := .lit 0) (by decide) fun i hi ↦ by
      rw [Nat.zero_add]
      exact beq_iff_eq.mp (List.all_eq_true.mp hw i (List.mem_range.mpr hi))
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero,
      show (Sym.lit 0).eval env = BitVec.ofNat 64 0 from rfl, zeros_eq, e56,
      ← pad_word (r := r) hpd hlane] at hz
    refine row_write hs hnwT hg hlane hr (fun a h ↦ ?_) hrows hfill hz
    obtain ⟨k, hk, rfl⟩ := inLim_word hb15 h
    exact ⟨k, hk, by rw [e56]⟩
  have z0 : (List.range 8).all (fun i ↦ findWrite 15 i w210.S0.mem == some (.lit 0, i)) = true :=
    List.all_eq_true.mpr fun i hi ↦ (Bool.and_eq_true _ _ ▸ List.all_eq_true.mp w210_zero i hi).1
  have z1 : (List.range 8).all (fun i ↦ findWrite 15 i w210.S1.mem == some (.lit 0, i)) = true :=
    List.all_eq_true.mpr fun i hi ↦ (Bool.and_eq_true _ _ ▸ List.all_eq_true.mp w210_zero i hi).2
  have cov := lane_cov
  simp only [Bool.and_eq_true] at cov
  -- The lane's end: its last row.
  have last : ∀ {st' : MachineState}, ¬ x.c.rowWords - 1 < m →
      Rows x (g 54) (g 30).toNat lane (r + 1) st'.data.dmem →
      Filled x (g 54) (g 30).toNat lane st'.data.dmem →
      Filled x (g 54) (g 30).toNat (lane + 1) st'.data.dmem := fun hm' hR' hF' ↦ by
    have h1 : x.c.tileRows = r + 1 := by
      rcases Nat.lt_or_ge (r + 1) x.c.tileRows with h | h
      · have := Nat.mul_le_mul_right x.c.rowWords (show r + 2 ≤ x.c.tileRows by omega)
        rw [Nat.add_mul] at this
        omega
      · omega
    exact Filled.succ hF' (by rw [h1]; exact hR') hg
  refine At2.walk hp hA w210 ⟨trivial, trivial, trivial, trivial⟩ ⟨?_, ?_, ?_, trivial⟩
  · intro st' ⟨hm, hc, hpc⟩
    have hok := w210_0
    have hwi : writesWithin w210.S0 [(15, 0, 8)] = true := by
      simp only [edgeOk2, Bool.and_eq_true] at hok
      exact hok.1.1.2
    have hrc := cond hc.1
    rw [cRC] at hrc
    simp only [decide_eq_true_eq] at hrc
    obtain ⟨hW, hR', hF'⟩ := wr hm hwi z0
    have hr2 : r + 1 < x.c.tileRows := by
      rcases Nat.lt_or_ge (r + 1) x.c.tileRows with h | h
      · exact h
      · have := Nat.mul_le_mul_right x.c.rowWords h
        rw [show (r + 1) * x.c.rowWords = r * x.c.rowWords + x.c.rowWords from Nat.succ_mul _ _] at this
        omega
    exact .done _ (.inr (pad_next hx hA hPL e18 e19 hm hpc hok cov.1.1.1.1.1.2 hW hpd hr1 hr2 e56 e57
      hR' hF'))
  · intro st' ⟨hm, hc, hpc⟩
    have hok := w210_1
    have hwi : writesWithin w210.S1 [(15, 0, 8)] = true := by
      simp only [edgeOk2, Bool.and_eq_true] at hok
      exact hok.1.1.2
    have hl1 := cond hc.1
    have hrc := cond hc.2.1
    rw [cLast] at hl1
    rw [cRC] at hrc
    simp only [decide_eq_true_eq, decide_eq_false_iff_not] at hl1 hrc
    obtain ⟨hW, hR', hF'⟩ := wr hm hwi z1
    exact .done _ (.inl (.inl (end_lane hx hA hPL hm hpc hok cov.1.1.1.1.2 hW
      (by rw [← hl1]; exact last hrc hR' hF'))))
  · intro st' ⟨hm, hc, hpc⟩
    have hok := w210_2
    have hwi : writesWithin w210.S1 [(15, 0, 8)] = true := by
      simp only [edgeOk2, Bool.and_eq_true] at hok
      exact hok.1.1.2
    have hl1 := cond hc.1
    have hrc := cond hc.2.1
    rw [cLast] at hl1
    rw [cRC] at hrc
    simp only [decide_eq_false_iff_not] at hl1 hrc
    obtain ⟨hW, hR', hF'⟩ := wr hm hwi z1
    exact .done _ (.inl (.inr (next_lane hx hA e18 e19 hPL hm hpc hok cov.1.1.1.2 hW hl1
      (last hrc hR' hF'))))

/-- **A padding lane's rows** to the lane's end, by the words left. -/
theorem pad_loop (hp : Placed code k) (hx : Ok x) :
    ∀ n {g : Nat → BitVec 64} {st : MachineState}, (g 57).toNat < n →
      At2 k x.m0 176 x.Out (Hh x) c210 (P210 x) g st (rtRel x.Rel) →
      Eventually (step1 Host.exe) (LaneOut k x ((g 47).toNat + 1)) st
  | 0, _, _, hn, _ => absurd hn (Nat.not_lt_zero _)
  | n + 1, g, _, hn, hA => Eventually.bind (c210_step hp hx hA) fun _ h ↦ h.elim (.done _)
      fun ⟨g', hA', e47, hlt⟩ ↦ by rw [← e47]; exact pad_loop hp hx n (by omega) hA'

end

end ProverX64V3Clmul.Ntt.Transpose
