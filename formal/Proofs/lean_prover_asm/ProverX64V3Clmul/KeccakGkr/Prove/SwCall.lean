module

public import ProverX64V3Clmul.KeccakGkr.Prove.EqCall
import all Kraken.X64.Semantics
import all Kraken.X64.OmniSemantics

/-!
# `Witness::prove`'s committed outputs' weights (x86-64)

From `eq_table`'s return (`c244`) to `slot_weights`' call: the output's `block_weights` read
(ghosts `54`, `55`) and the fourth division `24 / depth` (`divl`, `c252` to `c253`, the quotient
the ghost `56`).

- `step_divl`: `div` of width 32, the memory and the direction flag kept;
- `P252`: the facts at `c252` and `c253`;
- `c244_step`, `c252_step`.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier LeanVM.Protocol.Compile
open ProverAsm.Statement (ElemsAt SliceAt F192At NatAt)

@[expose] public section

variable [Kraken.Labels]

/-- **Before `slot_weights`** (`c252`, `c253`): `P244`, the output's `block_weights` (ghosts `54`
its buffer, `55` its length, read bytes), the segments `24 / depth` (`56`), the remainder (`63`). -/
structure P252 (c : Call) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  p : P244 c g d
  bw : SliceAt 24 8 (F192At c.Rd) c.m0.dmem (g 54).toNat c.output.blockWeights.toList
  bwLen : g 55 = BitVec.ofNat 64 c.output.blockWeights.size
  g56 : g 56 = BitVec.ofNat 64 (24 / c.w.shape.depth)
  g63 : g 63 = 0

end

/-! ## `div` of width 32 -/

public section

variable [Host] {env : Env} {S : SState} {m : MachineData}

/-- **`div r` of width 32** (`step_div`), the memory and the direction flag kept. -/
theorem step_divl {r : Reg64} {k : Nat} (hk : [divDir .W32 r].IsInfixAt Host.prog k)
    (hm : Match env S m) (hrdx : low .W32 (m.regs.get64 .rdx) = 0)
    (hb : low .W32 (m.regs.get64 r) ≠ 0) {i j : Nat}
    (hq : env.vars i = udivW .W32 (m.regs.get64 .rax) (m.regs.get64 r))
    (hrm : env.vars j = umodW .W32 (m.regs.get64 .rax) (m.regs.get64 r)) :
    Eventually (step1 Host.exe) (fun st => st.pc = Host.addrOf (k + 1) ∧
      Match env (((S.setReg .rax (some (.var i))).setReg .rdx (some (.var j))).setFlags unknownFlags)
        st.data ∧ st.data.dmem = m.dmem ∧ st.data.df = m.df) ⟨m, Host.addrOf k⟩ := by
  apply Host.eventually_of_interp hk
  have key : ∀ (q rm : BitVec 64) (st : StatusFlags),
      q = udivW .W32 (m.regs.get64 .rax) (m.regs.get64 r) →
      rm = umodW .W32 (m.regs.get64 .rax) (m.regs.get64 r) →
      Match env (((S.setReg .rax (some (.var i))).setReg .rdx (some (.var j))).setFlags unknownFlags)
        { m with regs := (m.regs.set64 .rax q).set64 .rdx rm, status := st } := by
    intro q rm st hq' hrm'
    exact ((hm.set64 .rax (x := q) fun u hu ↦ by cases hu; rw [Sym.eval, hq, hq']).set64 .rdx
      (x := rm) fun u hu ↦ by cases hu; rw [Sym.eval, hrm, hrm']).setFlags _ (flagsOk_unknown st)
  have hn : (low .W32 (m.regs.get64 .rax)).toNat / (low .W32 (m.regs.get64 r)).toNat <
      2 ^ Width.W32.bits :=
    Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (low .W32 (m.regs.get64 .rax)).isLt
  have hA := (low .W32 (m.regs.get64 .rax)).isLt
  have hmod := Nat.lt_of_le_of_lt (Nat.mod_le _ (low .W32 (m.regs.get64 r)).toNat) hA
  simp only [Directive.interp, Instr.interp, Operation.interp, RegOrMem.interp,
    Kraken.Effects.All, get_low, hrdx]
  rw [ite_eq_right (by simp; exact ⟨hb, by simpa [Width.bits] using hn⟩)]
  intro st
  refine ⟨rfl, key _ _ st ?_ ?_, rfl, rfl⟩
  all_goals
    apply BitVec.eq_of_toNat_eq
    simp [udivW, umodW, Width.bits] at hn hA hmod ⊢
    first | rw [Nat.mod_eq_of_lt hn] | rw [Nat.mod_eq_of_lt hmod]

end

/-! ## The facts -/

public section

variable [Kraken.Labels] {c : Call}

/-- **The output's `block_weights`** at the entry: their buffer at `R9 + 56`, their length at
`R9 + 64`, read bytes. -/
theorem bw_vec (he : Entry c) : ∃ bptr : Nat,
    NatAt c.Rd c.m0.dmem (reg c.m0 .r9 + BitVec.ofNat 64 56) 8 bptr ∧
    NatAt c.Rd c.m0.dmem (reg c.m0 .r9 + BitVec.ofNat 64 64) 8 c.output.blockWeights.size ∧
    SliceAt 24 8 (F192At c.Rd) c.m0.dmem bptr c.output.blockWeights.toList := by
  obtain ⟨-, bptr, -, hp, hl, -, -, hsl⟩ := he.output.2.2.1
  simp only [ProverAsm.Statement.at', add_add_ofNat, Array.length_toList] at hp hl
  exact ⟨bptr, hp, hl, hsl⟩

omit [Kraken.Labels] in
theorem Mu0.regh {g g' : Nat → BitVec 64} (h : Mu0 c g) (hk : ∀ i ∈ [48, 49, 50], g' i = g i) :
    Mu0 c g' := by
  unfold Mu0
  rw [hk 48 (by simp), hk 49 (by simp), hk 50 (by simp)]
  exact h

/-- `P244` with other ghosts, the same below `54`. -/
theorem P244.regh {g g' : Nat → BitVec 64} {d : MachineData} (h : P244 c g d)
    (hk : ∀ i, i < 54 → g' i = g i) : P244 c g' d := by
  obtain ⟨hG, hw, h43, hV, hEq, hEn, hmu, hfv⟩ := h
  have hcl : clBl c g' = clBl c g := clBl_regh fun i hi ↦ hk i (by simp at hi; omega)
  have hvs : vs170 c g' = vs170 c g := vs170_regh fun i hi ↦ hk i (by simp at hi; omega)
  refine ⟨hG.regh fun i hi ↦ hk i (by simp at hi; omega), hw,
    by rw [hk 43 (by decide)]; exact h43, ?_,
    by rw [hk 53 (by decide), hk 51 (by decide)]; exact hEq,
    by rw [hk 52 (by decide)]; exact hEn,
    hmu.regh fun i hi ↦ hk i (by simp at hi; omega), hfv⟩
  rw [hcl, hvs, hk 52 (by decide), hk 51 (by decide)]
  exact hV.congr fun i hi ↦ hk i (by simp at hi; omega)

/-- `P252` at a state with the same memory and direction flag. -/
theorem P252.of_dmem (he : Entry c) {g : Nat → BitVec 64} {d d' : MachineData} (h : P252 c g d)
    (hd : d'.dmem = d.dmem) (hdf : d'.df = d.df) : P252 c g d' := by
  obtain ⟨⟨hG, hw, h43, hV, hEq, hEn, hmu, hfv⟩, hbw, hbl, h56, h63⟩ := h
  refine ⟨⟨hG, hw, h43, hV.of_dmem he (fun b hb ↦ List.mem_cons_of_mem _
      (List.mem_append_right _ (List.mem_cons_of_mem _ hb))) hd hdf, hEq, hEn, hmu,
    hfv.keep fun i hi ↦ by rw [hd]⟩, hbw, hbl, h56, h63⟩

end

/-! ## The steps -/

public section

variable [Host] {k : Nat} {c : Call}

/-- **From `c244`**: the output's `block_weights` read, at the fourth division (`c252`). -/
theorem c244_step (hp : Placed WitnessProve.code k) (he : Entry c) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k c.m0 2008 (Out c) NoH c244 (P244 c) g st) :
    Eventually (step1 Host.exe) (fun st' ↦
      ∃ g', At2 k c.m0 2008 (Out c) NoH c252 (P252 c) g' st') st := by
  obtain ⟨hG, hw, h43, hV, hEq, hEn, hmu, hfv⟩ := hA.p
  obtain ⟨hd0, hd24, hdvd⟩ := depth_facts he
  obtain ⟨-, cW, cW1576⟩ := w244_ok
  obtain ⟨bptr, hbp, hbl, hbsl⟩ := bw_vec he
  obtain ⟨lines0, σ0, hrun0⟩ := hV.pk.run
  have hmuL := muM_length he
  let env := c244.envAt k g st.data
  have h30 : g 30 = BitVec.ofNat 64 c.w.shape.depth := hV.pk.g30
  have hl56 : (Sym.load 4 56 8).eval env = BitVec.ofNat 64 bptr :=
    out_load he hA ⟨rfl, rfl⟩ hrun0 hbp
  have hl64 : (Sym.load 4 64 8).eval env = BitVec.ofNat 64 c.output.blockWeights.size :=
    out_load he hA ⟨rfl, rfl⟩ hrun0 hbl
  have hbptr : bptr < 2 ^ 64 := Nat.lt_of_lt_of_le hbp.1 (by norm_num)
  have hsg : ∀ b ∈ segBl c g, b ∈ (g 52, 24 * (g 51).toNat) :: clBl c g := fun b hb ↦
    List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ hb))
  refine At2.walk hp hA w244 ⟨rfl, trivial, trivial⟩
    ⟨fun st1 ⟨_, hc, _⟩ ↦ ?_, fun st' ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  · -- `depth` above `24`: none
    exfalso
    have h0 := hc.1
    have hle : (SBool.or (.cmp .ult .W64 (.var 30) (.lit 24))
        (.cmp .eq .W64 (.var 30) (.lit 24))).eval env = true := by
      rw [le_cond (env := env) (x := .var 30) h30 (by omega) (n := 24) (by decide)]
      exact decide_eq_true hd24
    simp only [SBool.eval] at h0 hle
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h0
    rw [h0.1, h0.2] at hle
    exact absurd hle (by decide)
  · refine .done _ ⟨_, edge_step (B := c252) he hA rfl hm hpc cW e252 e252_cov
      (fun q hq ↦ by
        simp only [σ252, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl <;> decide) rfl (by decide) rfl rfl
      fun hk hs hdf ↦ ?_⟩
    set g' := gOf σ252 env
    have hk' : ∀ i, i < 54 → g' i = g i := fun i hi ↦ gOf_keep fun q hq ↦ by
      simp only [σ252, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> simp <;> omega
    refine ⟨P244.regh ⟨hG, hw, h43, hV.write he hsg hk hs (fun p hp ↦ hp) hdf, hEq, hEn, hmu,
        hfv.walk he hA rfl hm cW1576 (by rw [List.length_drop, hmuL]; decide) fun q hq ↦ by
          simp only [List.mem_singleton] at hq; subst hq
          exact ⟨rfl, .inr (by decide)⟩⟩ hk', ?_, hl64, quotS_eval h30 hdvd hd0, rfl⟩
    rw [show g' 54 = BitVec.ofNat 64 bptr from hl56, toNat_ofNat_lt hbptr]
    exact hbsl

/-- **The fourth division**, `24 / depth` (`divl %r9d`), to `c253`. -/
theorem c252_step (hp : Placed WitnessProve.code k) (he : Entry c) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k c.m0 2008 (Out c) NoH c252 (P252 c) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ At2 k c.m0 2008 (Out c) NoH c253 (P252 c) g st') st := by
  obtain ⟨hd0, hd24, hdvd⟩ := depth_facts he
  have hP := hA.p
  have hm := hA.m
  have hpc := hA.pc
  obtain ⟨d, pc⟩ := st
  simp only at hpc
  subst hpc
  have hk := infix_one hp.1 code_252
  have h9 : d.regs.get64 .r9 = BitVec.ofNat 64 c.w.shape.depth := by
    rw [hm.regs .r9 (.var 30) rfl]; exact hP.p.pv.pk.g30
  have hax : d.regs.get64 .rax = BitVec.ofNat 64 24 := hm.regs .rax (.lit 24) rfl
  have hdx : d.regs.get64 .rdx = BitVec.ofNat 64 0 := hm.regs .rdx (.lit 0) rfl
  have hl9 : (low .W32 (d.regs.get64 .r9)).toNat = c.w.shape.depth := by
    rw [h9]
    simp only [low, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  have hl24 : (low .W32 (d.regs.get64 .rax)).toNat = 24 := by
    rw [hax]; rfl
  refine Eventually.bind (step_divl (i := 56) (j := 63) hk hm (by rw [hdx]; rfl)
    (fun h ↦ by rw [h] at hl9; simp at hl9; omega) ?_ ?_) fun s hs ↦ ?_
  · show g 56 = _
    rw [hP.g56]
    apply BitVec.eq_of_toNat_eq
    rw [udivW, BitVec.toNat_ofNat, BitVec.toNat_ofNat, hl24, hl9]
  · show g 63 = _
    rw [hP.g63]
    apply BitVec.eq_of_toNat_eq
    rw [umodW, BitVec.toNat_ofNat, hl24, hl9, Nat.mod_eq_zero_of_dvd hdvd]
    rfl
  obtain ⟨hps, hms, hdm, hdf⟩ := hs
  have hg : gOf [] (c252.envAt k g d) = g := funext fun _ ↦ rfl
  have hn := At2.nextF (B := c253) (P' := P252 c) (H' := NoH) hA hms
    (by rw [hps, Nat.add_assoc]; rfl) e253 (fresh2_none (by decide))
    (fun q hq ↦ by cases hq) (fun q hq ↦ ?_) (covered_cov (fun _ _ ↦ rfl) e253_cov fun a h ↦ h)
    (by rw [hg]; exact hP.of_dmem he hdm hdf)
  · rw [hg] at hn
    exact .done _ hn
  · simp only [c253, base, List.mem_singleton] at hq
    subst hq
    refine align0 he ?_
    show (c253.regions (gOf [] (c252.envAt k g d)))[0]? = _
    rw [hg, Cut.regions_get]
    show some (g 17, 2016) = _
    rw [hA.fixed.base_eq]

end

end ProverX64V3Clmul.KeccakGkr.Prove
