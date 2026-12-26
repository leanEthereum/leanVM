module

public import ProverX64V3Clmul.Ntt.Transpose.CopyRest
public meta import ProverX64V3Clmul.Ntt.Transpose.Walks

/-!
# `transpose_lane_major`'s task closure: the stream copy out's blocks and the copy out

`c334_step`: a block copied, then the next block or the last `memcpy`. `block_loop`: the blocks by
the bytes left. `c354_c30`: after the last `memcpy`, the tile's end. `copy_out`: the copy out, from
`c306` to the tile's end (`c30`) with the tile in the output, by one `memcpy` or the stream copy.
-/

namespace ProverX64V3Clmul.Ntt.Transpose

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Ntt.TransposeLaneMajorClosure0Closure0

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

public section

section
variable [Host] {k : Nat} {x : Ctx}

/-- **A block of the loop** (`c334`): block `q` copied, then block `q + 1` or the last `memcpy`. -/
theorem c334_step (hp : Placed code k) (hx : Ok x) (hcpy : MemcpySpec x.S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k x.m0 176 x.Out (Hd x) c334 (P334 x) g st (rtRel x.Rel)) :
    Eventually (step1 Host.exe) (fun st' ↦ (∃ g', At2 k x.m0 176 x.Out (Hd x) c354 (P30 x) g' st' (rtRel x.Rel)) ∨
      ∃ g', At2 k x.m0 176 x.Out (Hd x) c334 (P334 x) g' st' (rtRel x.Rel) ∧
        blocksOf x g' - (g' 65).toNat < blocksOf x g - (g 65).toNat) st := by
  obtain ⟨h60, h61, h66, e62, e63, e64, q, hq, h65, e67, e68, hPC⟩ := hA.p
  obtain ⟨⟨hHG, hVG, hlo, hhi, -⟩, l, len, hIn, hcl, e54, -⟩ := id hPC
  obtain ⟨_, _, hF, _, hR⟩ := id hIn
  obtain ⟨hB, -, -, hle, hlt, h8, hsum, hb64, -⟩ := hPC.counts hx
  have h0 := hx.tlsT
  have hll : len ≤ l.2 := hF.2.2.2.1.2
  have hnwL : l.1.toNat + 64 * l.2 ≤ 2 ^ 64 := hF.2.2.2.2.2.2.1
  let env := c334.envAt k g st.data
  have e17 := g17_eq hA
  have e5 : g 5 = x.a := hA.fixed.regs .rdi
  have e18 : g 18 = gotAddr "memcpy" :=
    (Env.base_eq (env := env) (b := g 18) (n := 8) rfl).symm.trans (hA.m.labels _ 2 rfl)
  have e19 : g 19 = gotAddr "memset" :=
    (Env.base_eq (env := env) (b := g 19) (n := 8) rfl).symm.trans (hA.m.labels _ 3 rfl)
  have e44 : g 44 = x.c.outAddr (g 30).toNat 0 := hVG.2.2.2.2.2.2.2.2
  have hb14 : env.regions[14]? = some (g 67, 64) := rfl
  have hb15 : env.regions[15]? = some (g 68, 64) := rfl
  have v65 : (Sym.var 65).eval env = BitVec.ofNat 64 (64 * q) := h65
  have v66 : (Sym.var 66).eval env = BitVec.ofNat 64 (blocksOf x g) := h66
  have cL : (SBool.cmp .ult .W64 (.bin .add .W64 (.lit 64) (.var 65)) (.var 66)).eval env =
      decide (64 + 64 * q < blocksOf x g) := ult_cond (add_eval lit_eval v65) v66 (by omega) (by omega)
  have cp : ∀ i < 64, findWrite 14 i w334.S0.mem = some (.load 15 (8 * (i / 8)) 8, i % 8) ∧
      findWrite 14 i w334.S1.mem = some (.load 15 (8 * (i / 8)) 8, i % 8) := fun i hi ↦ by
    have h := List.all_eq_true.mp w334_copy i (List.mem_range.mpr hi)
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact h
  have hq65 : ∀ {q'}, g 65 = BitVec.ofNat 64 (64 * q') → 64 * q' + 64 ≤ blocksOf x g → q' = q := fun {q'} h h' ↦ by
    have := (ofNat_inj (a := 64 * q') (b := 64 * q) (by omega) (by omega)).mp (h.symm.trans h65)
    omega
  have tileB : ∀ i < 64, g 67 + BitVec.ofNat 64 i =
      x.c.outAddr (g 30).toNat 0 + BitVec.ofNat 64 (fstOf x g + 64 * q + i) := fun i _ ↦ by
    rw [e67, e44, ProverAsm.Runtime.add_ofNat_add]
  refine At2.walk hp hA w334 ⟨trivial, rfl, trivial⟩ ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_,
    fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- The next block.
    have hn := cond hc.1
    rw [cL] at hn
    simp only [decide_eq_true_eq] at hn
    have hok := w334_0
    have hwi : writesWithin w334.S0 [(14, 0, 64)] = true := by
      simp only [edgeOk2, Bool.and_eq_true] at hok
      exact hok.1.1.2
    obtain ⟨q', h65', hq', hPC'⟩ := block_pc hx hA hm hwi (fun q h ↦ .inr (List.mem_singleton.mp h))
      fun i hi ↦ (cp i hi).1
    obtain rfl := hq65 h65' hq'
    let σ : List (Nat × Sym) := [(67, .bin .add .W64 (.var 67) (.lit 64)),
      (68, .bin .add .W64 (.var 68) (.lit 64)), (65, .bin .add .W64 (.lit 64) (.var 65))]
    have e67' : gOf σ env 67 = g 44 + BitVec.ofNat 64 (fstOf x g + 64 * (q' + 1)) := by
      show g 67 + BitVec.ofNat 64 64 = _
      rw [e67, ProverAsm.Runtime.add_ofNat_add, Nat.mul_succ, Nat.add_assoc]
    have e68' : gOf σ env 68 = g 54 + BitVec.ofNat 64 (fstOf x g + 64 * (q' + 1)) := by
      show g 68 + BitVec.ofNat 64 64 = _
      rw [e68, ProverAsm.Runtime.add_ofNat_add, Nat.mul_succ, Nat.add_assoc]
    have e65' : gOf σ env 65 = BitVec.ofNat 64 (64 * (q' + 1)) := by
      show BitVec.ofNat 64 64 + g 65 = _
      rw [h65, ← BitVec.ofNat_add, Nat.mul_succ, Nat.add_comm]
    have hPC2 : PC x (gOf σ env) st'.data (fstOf x g + 64 * (q' + 1)) := by
      rw [Nat.mul_succ, ← Nat.add_assoc]; exact hPC'
    have hb : blocksOf x (gOf σ env) = blocksOf x g := rfl
    have hP' : P334 x (gOf σ env) st'.data :=
      ⟨h60, h61, h66, e62, e63, e64, q' + 1, by rw [hb]; omega, e65', e67', e68', hPC2⟩
    have hk' : KeptRel (rtRel x.Rel) x.m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
    have ho : fstOf x g + 64 * (q' + 1) + 64 ≤ 8 * x.c.chunk := by omega
    have hal := c334_al (k := k) hx hP'
    refine .done _ (.inr ⟨gOf σ env, copy_edge hA hm hpc hok w334_0_cov rfl (fun a ha ↦ ?_)
      (fresh334 (g := gOf σ env) (o := fstOf x g + 64 * (q' + 1)) hx hHG hVG e17 e5 e18 e19 hk' hPC2 ho e67' e68')
      hal.1 hal.2 hP', ?_⟩)
    · obtain ⟨qq, hqq, b, sz, hb', h1, h2⟩ := ha
      rw [List.mem_singleton] at hqq
      subst hqq
      rw [hb14, Option.some.injEq, Prod.mk.injEq] at hb'
      obtain ⟨rfl, rfl⟩ := hb'
      obtain ⟨i, hi, rfl⟩ := addr_of_range (n := 64) (by simpa using h1) h2
      exact .inr (.inr (by rw [tileB i hi]; exact inRange_self (by omega)))
    · rw [hb, e65', h65, toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega)]
      omega
  · -- The last `memcpy`.
    have hn := cond hc.1
    rw [cL] at hn
    simp only [decide_eq_false_iff_not] at hn
    have hok := w334_1
    have hwi : writesWithin w334.S1 [(0, 0, 8), (14, 0, 64)] = true := by
      simp only [callOk2, Bool.and_eq_true] at hok
      exact hok.1.1.1.1.2
    obtain ⟨q', h65', hq', hPC'⟩ := block_pc hx hA hm hwi (fun q h ↦ by simpa using h)
      fun i hi ↦ (cp i hi).2
    obtain rfl := hq65 h65' hq'
    have hq1 : 64 * q' + 64 = blocksOf x g := by omega
    have hrsp : rspOf st1.data = x.fb := (hm.regs .rsp _ w334_1_regs.1).trans (by
      show env.base 0 + BitVec.ofInt 64 0 = _
      rw [Env.base_eq (env := env) (b := g 17) (n := 184) rfl, e17,
        show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero])
    have lineRt : ∀ i < 64, RtMem x.σ0 x.T x.lines x.m0.dmem (g 68 + BitVec.ofNat 64 i) := fun i hi ↦
      hR.2.1 0 h0 _ (by
        rw [lines0_zero, e68, e54, ProverAsm.Runtime.add_ofNat_add]
        exact inRange_self (by unfold lineBlock lineBytes; dsimp only; have := hF.2.2.2.1.2; omega))
    refine (last_call hx hcpy hA hm hpc hok (fun d a h ↦ ?_) w334_1_regs v66 h60 h61 hrsp
      (by rw [← hq1, ← Nat.add_assoc]; exact hPC') fun r b m hb i hi ↦ ?_).mono fun _ h ↦ .inl h
    · have e : c334.dirty ++ [(0, 0, 8), (14, 0, 64)] ++ [] = (c334.dirty ++ [(0, 0, 8)]) ++ [(14, 0, 64)] := by
        simp
      rw [e] at h
      rcases h with h | h
      · rcases inLim_append.mp h with h | h
        · exact (covered_cov (gC_gok _ [] [] env d) w334_1_cov (H := Hd x g)
            (H' := Hd x (gC [] [] [] env d)) (fun a h ↦ h) a (.inl h)).imp id .inl
        · obtain ⟨qq, hqq, b, sz, hb', h1, h2⟩ := h
          rw [List.mem_singleton] at hqq
          subst hqq
          rw [hb14, Option.some.injEq, Prod.mk.injEq] at hb'
          obtain ⟨rfl, rfl⟩ := hb'
          obtain ⟨i, hi, rfl⟩ := addr_of_range (n := 64) (by simpa using h1) h2
          exact .inr (.inl (.inr (by rw [tileB i hi]; exact inRange_self (by omega))))
      · exact .inr (.inl h)
    · have hr16 := regions_lt (B := c334) hb
      have hdst : ∀ p, InRange (x.c.outAddr (g 30).toNat 0 + BitVec.ofNat 64 (fstOf x g + blocksOf x g))
          (restOf x g % 64) p → ∃ j, fstOf x g + blocksOf x g ≤ j ∧ j < 8 * x.c.chunk ∧
            p = x.c.outAddr (g 30).toNat 0 + BitVec.ofNat 64 j := fun p h ↦ by
        obtain ⟨j, hj, rfl⟩ := ProverAsm.Witness.X64.Tramp.eq_add_of_inRange h
        exact ⟨fstOf x g + blocksOf x g + j, by omega, by omega, ProverAsm.Runtime.add_ofNat_add _ _ _⟩
      rcases Nat.lt_or_ge r 14 with h14 | h14
      · refine ⟨fun h ↦ ?_, fun h ↦ absurd h (by
          have : c334.born = [15] := rfl
          rw [this, List.mem_singleton]; omega)⟩
        obtain ⟨j, -, hj, e⟩ := hdst _ h
        exact regV_notOut hx (c := c334) rfl hHG hVG e17 e5 e18 e19 h14 hb i hi
          (by rw [e]; exact OutTile.out hx hlo hhi (inRange_self hj))
      rcases (show r = 14 ∨ r = 15 by have : c334.rs.length = 16 := rfl; omega) with rfl | rfl
      · rw [hb14, Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        refine ⟨fun h ↦ ?_, fun h ↦ absurd h (by decide)⟩
        obtain ⟨j, hj1, hj2, e⟩ := hdst _ h
        have e1 := (tile_toNat hx hlo hhi (fstOf x g + 64 * q' + i)).1
        have e2 := tile_toNat hx hlo hhi j
        rw [tileB i hi] at e
        have := congrArg BitVec.toNat e
        omega
      · rw [hb15, Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        refine ⟨fun h ↦ ?_, fun _ h ↦ hx.stackNotRtMem h (lineRt i hi)⟩
        obtain ⟨j, -, hj, e⟩ := hdst _ h
        exact (outByte_off hx (OutTile.out hx hlo hhi (e ▸ inRange_self hj))).2.1 (lineRt i hi)

/-- **The blocks' loop**, by the bytes left, to `c354` with the whole tile in the output. -/
theorem block_loop (hp : Placed code k) (hx : Ok x) (hcpy : MemcpySpec x.S) :
    ∀ n {g : Nat → BitVec 64} {st : MachineState}, blocksOf x g - (g 65).toNat < n →
      At2 k x.m0 176 x.Out (Hd x) c334 (P334 x) g st (rtRel x.Rel) →
      Eventually (step1 Host.exe) (fun st' ↦ ∃ g', At2 k x.m0 176 x.Out (Hd x) c354 (P30 x) g' st' (rtRel x.Rel)) st
  | 0, _, _, hn, _ => absurd hn (Nat.not_lt_zero _)
  | n + 1, _, _, hn, hA => Eventually.bind (c334_step hp hx hcpy hA) fun _ h ↦ h.elim (fun h ↦ .done _ h)
      fun ⟨_, hA', hlt⟩ ↦ block_loop hp hx hcpy n (by omega) hA'

/-- **After the last `memcpy`** (`c354`), the tile's end (`c30`). -/
theorem c354_c30 (hp : Placed code k) (hx : Ok x) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 176 x.Out (Hd x) c354 (P30 x) g st (rtRel x.Rel)) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ g', At2 k x.m0 176 x.Out (Hd x) c30 (P30 x) g' st' (rtRel x.Rel)) st := by
  refine At2.walk hp hA w354 ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ ↦ .done _ ⟨gOf [] (c354.envAt k g st.data), ?_⟩, trivial⟩
  have hP := hA.p
  obtain ⟨⟨hHG, hVG, -⟩, -⟩ := id hP
  have hwi : writesWithin w354.S0 [] = true := by
    have := w354_0
    simp only [edgeOk2, Bool.and_eq_true] at this
    exact this.1.1.2
  have hP' : PC x g st'.data (8 * x.c.chunk) := hP.transOut hx (Nat.le_refl _) (hm.kept_ro hA.wf)
    (hm.sameOutside_within hA.wf hwi) (fun a ⟨q, hq, _⟩ ↦ absurd hq List.not_mem_nil)
    (fun j h1 h2 ↦ absurd h2 (by omega)) hm.df
  exact copy_edge hA hm hpc w354_0 w354_0_cov rfl (fun a ⟨q, hq, _⟩ ↦ absurd hq List.not_mem_nil)
    (fresh2_none (by decide))
    (fun q hq ↦ aliasesV_eval (c := c30) hx rfl hHG hVG hP'.1.2.2.2.2.2.1 q
      (by rw [show c30.aliases = aliasesV from rfl] at hq; exact hq))
    (fun q hq ↦ by simp [c30, base] at hq) hP'

/-- **The copy out**: from `c306` to the tile's end (`c30`) with the whole tile in the output. -/
theorem copy_out (hp : Placed code k) (hx : Ok x) (hcpy : MemcpySpec x.S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k x.m0 176 x.Out (Hh x) c306 (P306 x) g st (rtRel x.Rel)) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ g', At2 k x.m0 176 x.Out (Hd x) c30 (P30 x) g' st' (rtRel x.Rel)) st := by
  have hA' := to_copy hA
  refine At2.walk hp hA' w306 ⟨trivial, rfl, trivial⟩
    ⟨fun st' ⟨hm, _, hpc⟩ ↦ c23_step hp hx hcpy (c306_c23 hx hA' hm hpc),
      fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  refine Eventually.bind (c306_c322 hx hcpy hA' hm hpc) fun _ ⟨_, h⟩ ↦ ?_
  refine Eventually.bind (c322_step hp hx hcpy h) fun _ h ↦ ?_
  rcases h with ⟨_, h⟩ | ⟨_, h⟩
  · exact c354_c30 hp hx h
  · exact Eventually.bind (block_loop hp hx hcpy _ (Nat.lt_succ_self _) h) fun _ ⟨_, h⟩ ↦ c354_c30 hp hx h

end

end

end ProverX64V3Clmul.Ntt.Transpose
