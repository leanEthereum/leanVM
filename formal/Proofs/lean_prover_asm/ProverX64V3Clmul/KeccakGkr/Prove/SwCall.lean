module

public import ProverX64V3Clmul.KeccakGkr.Prove.EqCall
public import ProverX64V3Clmul.KeccakGkr.SlotWeights.Exec
public import ProverX64V3Clmul.Mle.FillDbl.LevelStep
public import ProverAsm.Model.KeccakGkr.Open.SlotWeights
public import ProverAsm.Heavy
import all Kraken.X64.Semantics
import all Kraken.X64.OmniSemantics

open Kraken.X64 (Operation)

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
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp
open ProverAsm.Statement.TranscriptTier LeanVM.Protocol.Compile
open ProverAsm.Statement (ElemsAt SliceAt F192At NatAt)
open ProverX64V3Clmul.Mle.FillTab (Disp DispAt)
open ProverX64V3Clmul.Mle.EqEval (EAt EsAt)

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

/-- A `FillTab.Area` of positive size with `S + 128` bytes of stack: an `AreaX` of `slot_weights`
with `S`, `D` the bytes the dispatch may write. -/
theorem areaX_of_fill {X : Disp} {lines : Nat → BitVec 64 × Nat} {S S0 : Nat}
    (hS : S + SlotWeights.frameBytes = S0) {σ : RtState} {m : MachineData} {a : BitVec 64}
    {n : Nat} (hn : 0 < n) (h : Mle.FillTab.Area S0 σ X lines m a n) :
    SlotWeights.AreaX S σ X lines (X.W lines m.dmem) m a n := by
  subst hS
  have hap : Apart (rspOf m - BitVec.ofNat 64 (S + SlotWeights.frameBytes))
      (S + SlotWeights.frameBytes + 8) a n := by
    refine Apart.symm' (apart_of_bytes hn (by omega) fun i hi hin ↦ ?_)
    obtain ⟨j, hj, he'⟩ := eq_add_of_inRange hin
    refine h.2.2.1 j hj ?_
    rw [← he']
    unfold scratchRet
    exact inRange_of_lt _ hi
  exact ⟨⟨h.1, h.2.1, hap, h.2.2.2.1,
    fun i hi ↦ ⟨(h.2.2.2.2 i hi).1, fun hw ↦ (h.2.2.2.2 i hi).2 (.inl hw)⟩⟩,
    fun i hi ↦ (h.2.2.2.2 i hi).2⟩

/-- **A block of the run as a `FillTab.Area`** at a call from the frame. -/
theorem blockArea (he : Entry c) {lines : Nat → BitVec 64 × Nat} {bl : List Region} {sp : Sponge}
    {σc : RtState} {d : MachineData} (h : RunAt c lines bl sp σc d)
    (hr1 : rspOf d = rspOf c.m0 - BitVec.ofNat 64 2000) {b : Region} (hb : b ∈ bl)
    : Mle.FillTab.Area c.S σc c.X lines d b.1 b.2 :=
  ⟨fun _ hi ↦ (h.block_off hb (inRange_of_lt _ hi)).2, h.blockNw hb,
    fun _ hi hs ↦ he.block_not_stack h hb (inRange_of_lt _ hi) (scratchRet_call he hr1 hs),
    h.frame.2.2.2.2.2.1.2.1 b (h.blocks b hb).1,
    fun _ hi ↦ ⟨(h.block_off hb (inRange_of_lt _ hi)).1, (h.blOff b hb _ (inRange_of_lt _ hi)).1⟩⟩

omit [Kraken.Labels] in
/-- Two ranges whose bytes have exclusive properties are apart. -/
theorem apart_sep {a b : BitVec 64} {n m : Nat} (hn : 0 < n) (hm : 0 < m)
    {P Q : BitVec 64 → Prop} (hP : ∀ i < n, P (a + BitVec.ofNat 64 i))
    (hQ : ∀ i < m, Q (b + BitVec.ofNat 64 i)) (hPQ : ∀ p, P p → Q p → False) : Apart a n b m :=
  apart_of_bytes hn hm fun i hi hin ↦ by
    obtain ⟨j, hj, he'⟩ := eq_add_of_inRange hin
    exact hPQ _ (by rw [he']; exact hP j hj) (hQ i hi)

/-- A byte of a block of the run is no read byte that was data memory at the entry. -/
theorem block_not_rd (he : Entry c) {lines : Nat → BitVec 64 × Nat} {bl : List Region}
    {sp : Sponge} {σc : RtState} {d : MachineData} (h : RunAt c lines bl sp σc d) {b : Region}
    (hb : b ∈ bl) {p : BitVec 64} (hp : InRange b.1 b.2 p) (hrd : c.Rd p)
    (hm : (c.m0.dmem.get? p).isSome) : False := by
  rcases (h.blocks b hb).2 p hp with h' | h' | h'
  · exact (he.rd p hrd).1 h'
  · exact not_unm_of_isSome hm h'
  · exact (he.oldLine_off h').2.2.1 hrd

/-- `RunAt` with fewer blocks. -/
theorem RunAt.sub {lines : Nat → BitVec 64 × Nat} {bl : List Region} {sp : Sponge}
    {σc : RtState} {d : MachineData} (h : RunAt c lines bl sp σc d) {bl' : List Region}
    (hs : ∀ b ∈ bl', b ∈ bl) : RunAt c lines bl' sp σc d :=
  ⟨h.frame, h.keep, fun b hb ↦ h.blocks b (hs b hb), fun b hb ↦ h.blOff b (hs b hb), h.disp,
    h.linesFrom, h.stackX, h.ps, h.since⟩

omit [Kraken.Labels] in
/-- Elements from `ptr`: the first at `ptr`, the rest from `ptr + 24`. -/
theorem elems_cons {d : DataMem} {ptr : Nat} {x : LeanVM.Parameters.E}
    {xs : List LeanVM.Parameters.E} (hx : F192At (fun _ ↦ True) d (BitVec.ofNat 64 ptr) x)
    (hxs : ElemsAt 24 (F192At fun _ ↦ True) d (ptr + 24) xs) :
    ElemsAt 24 (F192At fun _ ↦ True) d ptr (x :: xs) := by
  refine ⟨by have := hxs.1; simp only [List.length_cons]; omega, fun i hi ↦ ?_⟩
  cases i with
  | zero => simpa using hx
  | succ i =>
    have := hxs.2 i (by simpa using hi)
    simp only [List.getElem_cons_succ]
    rwa [show ptr + 24 * (i + 1) = ptr + 24 + 24 * i by ring]

/-- `slot_weights`' `slot_log` for the shape: at most `10`. -/
theorem slotLog_shM (he : Entry c) : (shM c).slotLog ≤ 10 := by
  have hd0 := he.shape.depth_pos
  have hd24 : c.w.shape.depth ≤ 24 := Nat.le_of_dvd (by decide) he.shape.depth_dvd
  have h1 : 0 < 24 / c.w.shape.depth := Nat.div_pos hd24 hd0
  have h2 : 24 / c.w.shape.depth < 25 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by decide)
  exact (SlotWeights.slotF_table _ h2 h1).2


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

/-- **A cut word in the frame across a walk** whose writes, in region `0`, miss it. -/
theorem frameWord_walk (he : Entry c) {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st1 : MachineState}
    (hA : At2 k c.m0 2008 (Out c) H A P g st (rtRel (RelC c))) (hA0 : A.rs[0]? = some (17, 2016)) {S : SState}
    (hm : Match (A.envAt k g st.data) S st1.data) {l : List (Nat × Nat × Nat)}
    (hw : writesWithin S l = true) {w : Write} (hwA : w ∈ A.words) (hr : w.r = 0) (hn : w.n = 8)
    (hb : w.off + 8 ≤ 2016) (hl : ∀ q ∈ l, q.1 = 0 ∧ (w.off + 8 ≤ q.2.1 ∨ q.2.2 ≤ w.off)) :
    WordAt st1.data.dmem (c.base + BitVec.ofNat 64 w.off) 8
      (w.v.eval (A.envAt k g st.data)).toNat := by
  have hb0 := region0 hA hA0
  refine ProverAsm.Runtime.LibcWitness.wordAt_of_byteOf fun i hi ↦ ?_
  simp only [List.length_map, List.length_range] at hi
  simp only [List.getElem_map, List.getElem_range]
  rw [add_add_ofNat, (hm.sameOutside_within hA.wf hw) _ (not_inLim_frame he hb0 (by omega)
    fun q hq ↦ ⟨(hl q hq).1, (hl q hq).2.imp (fun h ↦ by omega) fun h ↦ by omega⟩)]
  have := hA.m.known w hwA i (by rw [hn]; exact hi)
  rw [hr, Env.base_eq hb0] at this
  exact this

/-- **From `c244`**: the output's `block_weights` read, at the fourth division (`c252`). -/
theorem c244_step (hp : Placed WitnessProve.code k) (he : Entry c) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k c.m0 2008 (Out c) NoH c244 (P244 c) g st (rtRel (RelC c))) :
    Eventually (step1 Host.exe) (fun st' ↦
      ∃ g', At2 k c.m0 2008 (Out c) NoH c252 (P252 c) g' st' (rtRel (RelC c))) st := by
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
    {st : MachineState} (hA : At2 k c.m0 2008 (Out c) NoH c252 (P252 c) g st (rtRel (RelC c))) :
    Eventually (step1 Host.exe) (fun st' ↦ At2 k c.m0 2008 (Out c) NoH c253 (P252 c) g st' (rtRel (RelC c))) st := by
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

omit [Host] in
/-- **Every block at `267` is a real allocation**: the point has `n_log - 4 ≥ 1` entries, `eq` of
the instance `2^n_log`, the committed weights `64 · 2^slot_log`, the segment (when it owns a block)
its `segN` challenges; each buffer's capacity is at least its length. -/
theorem tailBl_pos {c : Call} {g : Nat → BitVec 64} (hn : 5 ≤ c.w.shape.nLog)
    (heq : (eqM c).size ≤ (g 51).toNat) (hcw : (cwM c).size ≤ (g 60).toNat)
    (hseg : (segment c).length ≤ (g 35).toNat) : ∀ b ∈ tailBl c g, 0 < b.2 := by
  have hpt : 0 < ptLen c := by unfold ptLen; omega
  have heq0 : 0 < (eqM c).size := by
    rw [eqM, ProverAsm.Mle.eqTable_size]; exact Nat.two_pow_pos _
  have hcw0 : 0 < (cwM c).size := by
    rw [cwM, ProverAsm.Model.KeccakGkr.size_slotWeights]
    have := Nat.two_pow_pos (shM c).slotLog
    omega
  intro b hb
  simp only [tailBl, List.mem_cons] at hb
  rcases hb with rfl | rfl | rfl | rfl | hb
  · show 0 < 24 * ptLen c; omega
  · show 0 < 38400; decide
  · show 0 < 24 * (g 51).toNat; omega
  · show 0 < 24 * (g 60).toNat; omega
  · unfold segBl at hb
    split at hb
    · cases hb
    · rename_i h0
      rw [List.mem_singleton] at hb
      subst hb
      have : (segment c).length = segN c := length_sampledN _ _
      show 0 < 24 * (g 35).toNat; omega

/-- **From `c253`**: `slot_weights(shape, &first, 1, segments - 1)`, its buffer a new block of the
run holding the committed outputs' weights, at `c267` with `P267`, or a stop. -/
theorem c253_step (hp : Placed WitnessProve.code k) (he : Entry c)
    (hsw : ∀ σ lines D pp wp, SlotWeights.SwSpec c.rt (c.S - SlotWeights.frameBytes) c.Sc σ c.X
      lines D (shM c) (firstM c) pp wp 1 ((shM c).segments - 1))
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 2008 (Out c) NoH c253 (P252 c) g st (rtRel (RelC c))) :
    Eventually (step1 Host.exe) (fun st' ↦ AtStop st' ∨
      ∃ g', At2 k c.m0 2008 (Out c) NoH c267 (P267 c) g' st' (rtRel (RelC c))) st := by
  obtain ⟨⟨hG, hw, ⟨h43n, h43a⟩, hV, hEq, ⟨h52n, h52a⟩, hmu, hfv⟩, hbw, hbl, h56, h63⟩ := hA.p
  obtain ⟨r0, rdi, rsi, rdx, rcx, r8, r9, cW, cW1576⟩ := w253_ok
  obtain ⟨h1, h2, h3, h4, hn, hS⟩ := he.rsp_toNat
  obtain ⟨hd0, hd24, hdvd⟩ := depth_facts he
  have hmuL := muM_length he
  have h59 := he.nLog59
  have h9 := he.shape.nLog_ge
  have hst := he.eqStack
  have hS128 : SlotWeights.frameBytes ≤ c.S := by
    unfold SlotWeights.frameBytes at hst ⊢; omega
  have hSS : c.S - SlotWeights.frameBytes + SlotWeights.frameBytes = c.S :=
    Nat.sub_add_cancel hS128
  have hsegL : (segment c).length ≤ 5 := by
    have : (segment c).length = segN c := length_sampledN _ _
    have := segN_le5 he
    omega
  have hptL := pointM_length he
  have hq1 : 1 ≤ 24 / c.w.shape.depth := Nat.div_pos hd24 hd0
  have hq24 : 24 / c.w.shape.depth ≤ 24 := Nat.div_le_self _ _
  have hwb : wBl c g = [(g 43, 24 * 1600)] := by unfold wBl; simp [hw]
  have hpb : (g 38, 24 * ptLen c) ∈ (g 52, 24 * (g 51).toNat) :: clBl c g := by
    simp [clBl, hwb, ptBl]
  have hwm : (g 43, 24 * 1600) ∈ (g 52, 24 * (g 51).toNat) :: clBl c g := by
    simp [clBl, hwb]
  have hsg : ∀ b ∈ segBl c g, b ∈ (g 52, 24 * (g 51).toNat) :: clBl c g := fun b hb ↦
    List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ hb))
  refine At2.walk hp hA w253 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  let env := c253.envAt k g st.data
  have hb0 := region0 hA (A := c253) rfl
  have hr1 : rspOf st1.data = rspOf c.m0 - BitVec.ofNat 64 2000 := by
    rw [show rspOf st1.data = _ from hm.regs .rsp _ r0]
    show env.base 0 + BitVec.ofInt 64 8 = _
    rw [Env.base_eq hb0]
    exact sub_add_8 _
  have hV1 := hV.write he hsg (hm.kept_ro hA.wf) (hm.sameOutside_within hA.wf cW)
    (fun p hp ↦ lim0_stack he hb0 hp) hm.df
  have hfv1 : FVal c 1584 ((muM c).drop 1) st1.data :=
    hfv.walk he hA rfl hm cW1576 (by rw [List.length_drop, hmuL]; decide) fun q hq ↦ by
      simp only [List.mem_singleton] at hq; subst hq
      exact ⟨rfl, .inr (by decide)⟩
  -- The frame's words at the call: the first claim's, `mu[0]`'s limbs.
  have hwd : ∀ w ∈ c253.words, w.r = 0 → w.n = 8 → 480 ≤ w.off → w.off + 8 ≤ 2016 →
      WordAt st1.data.dmem (c.base + BitVec.ofNat 64 w.off) 8 (w.v.eval env).toNat :=
    fun w hwA hr hn hlo hb ↦ frameWord_walk he hA rfl hm w253_fine hwA hr hn hb fun q hq ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · exact ⟨rfl, .inr (show 16 ≤ w.off by omega)⟩
      · exact ⟨rfl, .inr (show 480 ≤ w.off by omega)⟩
  obtain ⟨lines, σc, hrun1⟩ := hV1.pk.run
  have hrdi : reg st1.data .rdi = c.base + BitVec.ofNat 64 208 := by
    rw [show reg st1.data .rdi = _ from hm.regs .rdi _ rdi]
    show env.base 0 + BitVec.ofInt 64 208 = _
    rw [Env.base_eq hb0]; rfl
  have hrcx : reg st1.data .rcx = c.base + BitVec.ofNat 64 1504 := by
    rw [show reg st1.data .rcx = _ from hm.regs .rcx _ rcx]
    show env.base 0 + BitVec.ofInt 64 1504 = _
    rw [Env.base_eq hb0]; rfl
  have hpl : (ptLenS.eval env) = BitVec.ofNat 64 (ptLen c) := by
    have hn4 := nl4_eval (env := env) (a := c.w.shape.nLog) hV.pk.g31 (by omega)
    simp only [ptLenS, Sym.eval, BinOp.apply, low_W64, ext_W64] at hn4 ⊢
    rw [hn4, show env.vars 37 = g 37 from rfl, hV.pk.len, ← BitVec.ofNat_add, Nat.add_comm]
    rfl
  -- The claim's words.
  have hwPP : WordAt st1.data.dmem (c.base + BitVec.ofNat 64 1512) 8 (g 38).toNat :=
    hwd ⟨0, 1512, 8, .var 38⟩ (by decide) rfl rfl (by decide) (by decide)
  have hwPL : WordAt st1.data.dmem (c.base + BitVec.ofNat 64 1520) 8 (ptLen c) := by
    have := hwd ⟨0, 1520, 8, ptLenS⟩ (by decide) rfl rfl (by decide) (by decide)
    rwa [show (Write.v ⟨0, 1520, 8, ptLenS⟩).eval env = _ from hpl,
      toNat_ofNat_lt (by unfold ptLen; omega)] at this
  have hwWP : WordAt st1.data.dmem (c.base + BitVec.ofNat 64 1536) 8 (g 43).toNat :=
    hwd ⟨0, 1536, 8, .var 43⟩ (by decide) rfl rfl (by decide) (by decide)
  have hwWL : WordAt st1.data.dmem (c.base + BitVec.ofNat 64 1544) 8 1600 :=
    hwd ⟨0, 1544, 8, .lit 1600⟩ (by decide) rfl rfl (by decide) (by decide)
  have hwM0 : WordAt st1.data.dmem (c.base + BitVec.ofNat 64 1576) 8 (g 49).toNat :=
    hwd ⟨0, 1576, 8, .var 49⟩ (by decide) rfl rfl (by decide) (by decide)
  have hwM1 : WordAt st1.data.dmem (c.base + BitVec.ofNat 64 1584) 8 (g 50).toNat :=
    hwd ⟨0, 1584, 8, .var 50⟩ (by decide) rfl rfl (by decide) (by decide)
  have hwM2 : WordAt st1.data.dmem (c.base + BitVec.ofNat 64 1592) 8 (g 48).toNat :=
    hwd ⟨0, 1592, 8, .var 48⟩ (by decide) rfl rfl (by decide) (by decide)
  -- The point and the weights at the call.
  have hvP : ElemsAt 24 (F192At fun _ ↦ True) st1.data.dmem (g 38).toNat (pointM c) :=
    hV1.vals ((g 38).toNat, pointM c) (by simp [vs170])
  have hvW : ElemsAt 24 (F192At fun _ ↦ True) st1.data.dmem (g 43).toNat c.output.weights :=
    hV1.vals ((g 43).toNat, c.output.weights) (by simp [vs170])
  have esAt : ∀ {a : BitVec 64} {xs : List LeanVM.Parameters.E},
      ElemsAt 24 (F192At fun _ ↦ True) st1.data.dmem a.toNat xs → EsAt st1.data.dmem a xs :=
    fun h i hi ↦ by
      have := eAt_of_f192At (h.2 i hi)
      rwa [BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
  set D := c.X.W lines st1.data.dmem with hD
  -- The areas.
  have hAr : ∀ {a : BitVec 64} {n : Nat}, 0 < n → Mle.FillTab.Area c.S σc c.X lines st1.data a n →
      SlotWeights.AreaX (c.S - SlotWeights.frameBytes) σc c.X lines D st1.data a n :=
    fun hn h ↦ areaX_of_fill hSS hn h
  have hpA := hAr (hV1.pos _ hpb) (blockArea he hrun1 hr1 hpb)
  have hwA := hAr (hV1.pos _ hwm) (blockArea he hrun1 hr1 hwm)
  have hoA := hAr (by decide) (frameArea he hrun1 hr1 (o := 208) (n := 24) (by decide) (by decide)
    (by decide))
  have hcA := hAr (by decide) (frameArea he hrun1 hr1 (o := 1504) (n := 48) (by decide)
    (by decide) (by decide))
  have htA := hAr (by decide) (rdArea he hrun1 hr1 he.table.1.2.1 (constAt_rd he.table.1))
  -- Facts on bytes for the apartness.
  have hfr : ∀ o n, o + n ≤ 2016 → ∀ i < n,
      scratchRet c.m0 c.n (c.base + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := fun o n hon i hi ↦ by
    rw [add_add_ofNat]; exact he.frame_stack (by omega)
  have hblk : ∀ b ∈ (g 52, 24 * (g 51).toNat) :: clBl c g, ∀ i < b.2,
      InRange b.1 b.2 (b.1 + BitVec.ofNat 64 i) := fun b _ i hi ↦ inRange_of_lt _ hi
  have htb : ∀ i < 16, c.Rd (addrOf SlotWeights.tableLabel + BitVec.ofNat 64 i) ∧
      (c.m0.dmem.get? (addrOf SlotWeights.tableLabel + BitVec.ofNat 64 i)).isSome :=
    fun i hi ↦ constAt_rd he.table.1 i hi
  have hdisj := hV1.pk.disj
  rw [List.pairwise_cons] at hdisj
  have hpw : Apart (g 38) (24 * ptLen c) (g 43) (24 * 1600) := by
    simp only [clBl, hwb, ptBl, List.singleton_append, List.pairwise_cons] at hdisj
    exact Apart.symm' (hdisj.2.1 _ List.mem_cons_self)
  have hpre : SlotWeights.SwPre c.rt (c.S - SlotWeights.frameBytes) c.Sc σc c.X lines D (shM c)
      (firstM c) (g 38) (g 43) 1 ((shM c).segments - 1) st1.data := by
    have hrt := hrun1.rtPre he hr1
    rw [← hSS] at hrt
    refine
      { rt := hrt
        there := fun hT ↦ hrun1.there he hT
        df := hV1.pk.df
        rsp16 := ?_
        nLog := (hm.regs .rsi _ rsi).trans hV.pk.g31
        depth := (hm.regs .rdx _ rdx).trans hV.pk.g30
        depth0 := hd0
        depthLt := by show c.w.shape.depth < 2 ^ 64; omega
        nLogLt := by show c.w.shape.nLog < 2 ^ 64; omega
        eqLen := ?_
        firstR := hm.regs .r8 _ r8
        countR := ?_
        small := by show 1 + (24 / c.w.shape.depth - 1) < 2 ^ 40; omega
        claim := ?_
        claimA := by rw [hrcx]; exact hcA.1
        pointA := by
          show SlotWeights.Area _ _ _ _ _ (24 * (pointM c).length)
          rw [hptL]; exact hpA.1
        weightsA := by
          show SlotWeights.Area _ _ _ _ _ (24 * c.output.weights.length)
          rw [hw]; exact hwA.1
        out := by rw [hrdi]; exact hoA.1
        outS := by rw [hrdi]; exact hoA.2
        table := constAt_run he hrun1 he.table.1
        table16 := he.table.2
        tableA := htA.1
        apart := ?_
        dNotStack := fun p hp hs ↦ hrun1.stackX p (.inl (scratchRet_call he hr1 (by
          rw [hSS] at hs; exact hs))) (.inl hp)
        dNotGot := fun l hl i hi hW ↦
          (hrun1.disp.own_W hW).2 l hl i hi (Mle.FillTab.inRange_self _)
        eqStack := ?_
        hSc := he.hSc
        pointS := by
          show ∀ i < 24 * (pointM c).length, _
          rw [hptL]; exact hpA.2
        one := constAt_run he hrun1 he.one
        oneA := hAr (by decide) (rdArea he hrun1 hr1 he.one.2.1 (constAt_rd he.one))
        s32 := constAt_run he hrun1 he.s32.1
        s32Al := he.s32.2
        s32A := hAr (by decide) (rdArea he hrun1 hr1 he.s32.1.2.1 (constAt_rd he.s32.1))
        s16 := constAt_run he hrun1 he.s16.1
        s16Al := he.s16.2
        s16A := hAr (by decide) (rdArea he hrun1 hr1 he.s16.1.2.1 (constAt_rd he.s16.1))
        disp := hrun1.disp
        stackX := fun q hq ↦ hrun1.stackX q (.inl (scratchRet_call he hr1 (by
          rw [hSS] at hq; exact hq)))
        dW := fun q hq ↦ hq }
    · have := he.rsp16
      rw [hr1, NativeRustcX64.Sym.toNat_sub_of_le _ _ (by rw [BitVec.toNat_ofNat]; omega),
        BitVec.toNat_ofNat]
      omega
    · show (pointM c).length - (c.w.shape.nLog - 4) < 59
      rw [hptL]; unfold ptLen; omega
    · rw [show reg st1.data .r9 = _ from hm.regs .r9 _ r9]
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
      rw [show env.vars 56 = g 56 from rfl, h56]
      show _ = BitVec.ofNat 64 (24 / c.w.shape.depth - 1)
      rw [show (BitVec.ofNat 64 1 : BitVec 64) = BitVec.ofNat 64 1 from rfl,
        ofNat_sub_ofNat hq1 (by omega)]
    · rw [hrcx]
      exact ⟨by rw [add_add_ofNat]; exact hwPP,
        by rw [add_add_ofNat, show (firstM c).point.length = ptLen c from hptL]; exact hwPL,
        by rw [add_add_ofNat]; exact hwWP,
        by rw [add_add_ofNat, show (firstM c).weights.length = 1600 from hw]; exact hwWL,
        esAt hvP, esAt hvW⟩
    · show [(reg st1.data .rdi, 24), (reg st1.data .rcx, 48), (g 38, 24 * (pointM c).length),
        (g 43, 24 * c.output.weights.length), (addrOf SlotWeights.tableLabel, 16)].Pairwise _
      rw [hrdi, hrcx, hptL, hw]
      have hpos : 0 < 24 * ptLen c := hV1.pos _ hpb
      have hst' : ∀ {b : Region}, b ∈ (g 52, 24 * (g 51).toNat) :: clBl c g → ∀ p,
          InRange b.1 b.2 p → scratchRet c.m0 c.n p → False :=
        fun hb p hp hs ↦ he.block_not_stack hrun1 hb hp hs
      have hrd' : ∀ {b : Region}, b ∈ (g 52, 24 * (g 51).toNat) :: clBl c g → ∀ p,
          InRange b.1 b.2 p → c.Rd p ∧ (c.m0.dmem.get? p).isSome → False :=
        fun hb p hp hr ↦ block_not_rd he hrun1 hb hp hr.1 hr.2
      have hfrRd : ∀ p, scratchRet c.m0 c.n p → c.Rd p ∧ (c.m0.dmem.get? p).isSome → False :=
        fun p hs hr ↦ (he.rd p hr.1).2.1 hs
      refine .cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ .nil)))) <;>
        intro b hb <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hb <;> left
      · rcases hb with rfl | rfl | rfl | rfl
        · unfold Apart
          rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]; omega
        · exact apart_sep (by simp) hpos (hfr 208 24 (by decide)) (fun i hi ↦ inRange_of_lt _ hi)
            fun p hs hp ↦ hst' hpb p hp hs
        · exact apart_sep (by simp) (by simp) (hfr 208 24 (by decide))
            (fun i hi ↦ inRange_of_lt _ hi) fun p hs hp ↦ hst' hwm p hp hs
        · exact apart_sep (by simp) (by simp) (hfr 208 24 (by decide)) htb hfrRd
      · rcases hb with rfl | rfl | rfl
        · exact apart_sep (by simp) hpos (hfr 1504 48 (by decide))
            (fun i hi ↦ inRange_of_lt _ hi) fun p hs hp ↦ hst' hpb p hp hs
        · exact apart_sep (by simp) (by simp) (hfr 1504 48 (by decide))
            (fun i hi ↦ inRange_of_lt _ hi) fun p hs hp ↦ hst' hwm p hp hs
        · exact apart_sep (by simp) (by simp) (hfr 1504 48 (by decide)) htb hfrRd
      · rcases hb with rfl | rfl
        · exact hpw
        · exact apart_sep hpos (by simp) (fun i hi ↦ inRange_of_lt _ hi) htb
            fun p hp hr ↦ hrd' hpb p hp hr
      · rcases hb with rfl
        exact apart_sep (by simp) (by simp) (fun i hi ↦ inRange_of_lt _ hi) htb
          fun p hp hr ↦ hrd' hwm p hp hr
    · show Mle.EqTab.frameSize + Mle.FillTab.stackFor ((pointM c).length - (c.w.shape.nLog - 4))
        c.Sc ≤ c.S - SlotWeights.frameBytes
      rw [hptL]
      have hl : (ptLen c - (c.w.shape.nLog - 4)) / 10 ≤ c.w.shape.nLog / 10 :=
        Nat.div_le_div_right (by unfold ptLen; omega)
      have := Nat.mul_le_mul_left Mle.FillTab.levelBytes (Nat.add_le_add_right hl 1)
      simp only [Mle.FillTab.stackFor] at hst ⊢
      unfold SlotWeights.frameBytes at hst ⊢
      omega
  refine (At2.callS (Stp := AtStop) hA hm hpc (hsw σc lines D (g 38) (g 43)) hpre rfl
    (σ := []) (res := []) (resM := swRes) (p := 8) (lim := lim0) (clim := [cstk, (0, 208, 232)])
    (cp := []) (Rc := RcOf c env) e267 fun st2 hq ↦ ?_).mono
    fun _ h ↦ h.elim (fun h ↦ .inr ⟨_, h⟩) .inl
  obtain ⟨hsv, hdf2, σ2, buf, hf2, hw0, hw8, hw16, hval, hbne, hbal, hlive, hown, hkeep, l', hdisp,
    hnew, hnb, harr⟩ := hq
  rw [hrdi] at hw0 hw8 hw16 hf2
  rw [hSS] at hf2
  set len := 64 * 2 ^ (shM c).slotLog with hlen
  have hlen16 : len ≤ 65536 := by
    have : 2 ^ (shM c).slotLog ≤ 2 ^ 10 := Nat.pow_le_pow_right (by decide) (slotLog_shM he)
    omega
  have hcwS : (cwM c).size = len := ProverAsm.Model.KeccakGkr.size_slotWeights _ _ _ _
  have hcwL : (cwM c).toList.length = len := by rw [Array.length_toList, hcwS]
  -- The ghosts after the call: the committed weights' `Vec`.
  have hg : ∀ j, j ≠ 60 → j ≠ 61 → j ≠ 62 → gC [] [] swRes env st2.data j = g j :=
    fun j a b c' ↦ gC_keep (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) fun q hq ↦ by
      simp only [swRes, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl <;> intro h <;> simp at h <;> omega
  have hgw : ∀ (j o : Nat), (0, o, j) ∈ swRes →
      gC [] [] swRes env st2.data j = word st2.data.dmem (c.base + BitVec.ofNat 64 o) := by
    intro j o hj
    simp only [swRes, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hj
    have hb0' : env.base 0 = c.base := Env.base_eq hb0
    rcases hj with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
    · show word st2.data.dmem (env.base 0 + BitVec.ofNat 64 208) = _; rw [hb0']
    · show word st2.data.dmem (env.base 0 + BitVec.ofNat 64 216) = _; rw [hb0']
    · show word st2.data.dmem (env.base 0 + BitVec.ofNat 64 224) = _; rw [hb0']
  have ha8 : c.base + BitVec.ofNat 64 208 + 8#64 = c.base + BitVec.ofNat 64 216 :=
    add_add_ofNat _ _ _
  have ha16 : c.base + BitVec.ofNat 64 208 + 16#64 = c.base + BitVec.ofNat 64 224 :=
    add_add_ofNat _ _ _
  rw [ha8] at hw8
  rw [ha16] at hw16
  have g60 := (hgw 60 208 (by simp [swRes])).trans (word_of_wordAt hw0)
  have g61 : gC [] [] swRes env st2.data 61 = buf :=
    (hgw 61 216 (by simp [swRes])).trans ((word_of_wordAt hw8).trans (by simp))
  have g62 := (hgw 62 224 (by simp [swRes])).trans (word_of_wordAt hw16)
  set g' := gC [] [] swRes env st2.data
  have hN60 : (g' 60).toNat = len := by rw [g60, toNat_ofNat_lt (by omega)]
  -- The dispatch's writes and gifts: outer memory, the frame's `Vec` or unmapped at the entry.
  have hWx : ∀ p, (InRange (c.base + BitVec.ofNat 64 208) 24 p ∨ D p ∨
      ∃ i < c.X.T, InRange (lineBlock (lines i)).1 (lineBlock (lines i)).2 p) →
      InLim env [cstk, (0, 208, 232)] p ∨
        (∃ b ∈ (g 52, 24 * (g 51).toNat) :: clBl c g, InRange b.1 b.2 p) ∨ Out c p ∨
        Unm c.m0 p := fun p hp ↦ by
    rcases hp with hp | hp | hp
    · left
      obtain ⟨t, ht1, ht2, rfl⟩ := frame_of_inRange hp
      refine ⟨(0, 208, 232), by simp, c.base, 2016, hb0, ?_, ?_⟩
      · show c.base.toNat + 208 ≤ _
        rw [toNat_add_ofNat _ _ (by omega)]; omega
      · show _ < c.base.toNat + 232
        rw [toNat_add_ofNat _ _ (by omega)]; omega
    · exact .inr (.inr (w_out hrun1 hp))
    · exact .inr (.inr (w_out hrun1 (.inr (.inr hp))))
  refine ⟨callEff_rt he hA rfl hrun1 hr1 List.mem_cons_self
      (Wx := fun p ↦ InRange (c.base + BitVec.ofNat 64 208) 24 p ∨ D p ∨
        ∃ i < c.X.T, InRange (lineBlock (lines i)).1 (lineBlock (lines i)).2 p) hWx
      (fun p hp ↦ .inl (regByte he hA ⟨rfl, rfl⟩ hp)) hf2.1
      (hf2.2.2.2.1.mono fun p hp ↦ by
        rcases hp with hp | (hp | hp | hp) | hp | hp
        · exact .inl hp
        · exact .inr (.inl hp)
        · exact .inr (.inr (.inl (.inl hp)))
        · exact .inr (.inr (.inl (.inr (.inl hp))))
        · exact .inr (.inr (.inl (.inr (.inr hp))))
        · exact .inr (.inr (.inr hp)))
      hsv.1 _ _ (fun q ⟨i, hi, h⟩ ↦ ⟨hrun1.linesFrom i hi q h, fun hin ↦
        (born_out (hrun1.linesFrom i hi q h)).elim (regByte he hA ⟨rfl, rfl⟩ hin).1
          (not_unm_of_isSome (regByte he hA ⟨rfl, rfl⟩ hin).2)⟩),
    fun q hq ↦ (by cases hq), fresh2_none (by decide), fun q hq ↦ (by cases hq),
    fun q hq ↦ ?_, fun a h ↦ (covered_cov (gC_gok [] [] swRes env st2.data) e267_cov
      (H' := NoH g') (fun a h ↦ h) a h).elim .inl fun h ↦ .inr (.inl h), ?_⟩
  · simp only [c267, base, List.mem_singleton] at hq
    subst hq
    refine align0 he ?_
    show (c267.regions g')[0]? = _
    rw [Cut.regions_get]
    show some (g' 17, 2016) = _
    rw [hg 17 (by decide) (by decide) (by decide), hA.fixed.base_eq]
  -- `P267`
  have hk : ∀ j, j ≠ 60 → j ≠ 61 → j ≠ 62 → g' j = g j := hg
  have hk' : ∀ j, j < 60 → g' j = g j := fun j hj ↦ hk j (by omega) (by omega) (by omega)
  -- the frame from code offset `1560`, kept
  have hfrW : ∀ t, 1576 ≤ t → t < 1960 → st2.data.dmem.get? (c.base + BitVec.ofNat 64 t) =
      st1.data.dmem.get? (c.base + BitVec.ofNat 64 t) := fun t ht1 ht2 ↦
    frameByte_dispatch he hrun1 hr1 (W := InRange (c.base + BitVec.ofNat 64 208) 24) hf2
      (by omega) (by omega) fun hin ↦ by
        rw [inRange_frame he (by decide) (by decide) (by omega)] at hin; omega
  have hnw : buf.toNat + 24 * len ≤ 2 ^ 64 := (hf2.2.2.1.2.2 _ hlive).2.1
  have hPV := PV.dispatch he hV1 hrun1 hsg hr1 hf2
    (fun p hp ↦ by
      obtain ⟨t, ht1, ht2, rfl⟩ := frame_of_inRange hp
      exact he.frame_stack (by omega))
    hkeep hdisp hnew harr (nb := (buf, 24 * len)) (by positivity) hlive
    (fun p hp ↦ by
      obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hp
      exact hown j hj)
    hnb hdf2 (nv := (cwM c).toList) ?_ (by rw [hcwL])
  · have hPV' := hPV.congr (g' := g') fun i hi ↦ hk' i (by simp at hi; omega)
    simp only [clBl, hwb, ptBl, List.singleton_append] at hPV'
    have htl : tailBl c g' = [(g 38, 24 * ptLen c), (g 43, 24 * 1600), (g 52, 24 * (g 51).toNat),
        (buf, 24 * len)] ++ segBl c g := by
      unfold tailBl
      rw [hk' 38 (by decide), hk' 43 (by decide), hk' 52 (by decide), hk' 51 (by decide), g61,
        hN60, segBl_regh fun i hi ↦ hk' i (by simp at hi; omega)]
      rfl
    have hperm : ((buf, 24 * len) :: (g 52, 24 * (g 51).toNat) :: (g 43, 24 * 1600) ::
        (g 38, 24 * ptLen c) :: segBl c g).Perm ([(g 38, 24 * ptLen c), (g 43, 24 * 1600),
          (g 52, 24 * (g 51).toNat), (buf, 24 * len)] ++ segBl c g) :=
      (List.reverse_perm [(buf, 24 * len), (g 52, 24 * (g 51).toNat), (g 43, 24 * 1600),
        (g 38, 24 * ptLen c)]).symm.append_right _
    have hsl : ∀ {a : BitVec 64} {xs : List LeanVM.Parameters.E}, a ≠ 0 → a.toNat % 8 = 0 →
        ElemsAt 24 (F192At fun _ ↦ True) st2.data.dmem a.toNat xs →
        SliceAt 24 8 (F192At fun _ ↦ True) st2.data.dmem a.toNat xs :=
      fun h0 hal h ↦ ⟨fun h' ↦ h0 (BitVec.eq_of_toNat_eq (by simpa using h')), hal, h⟩
    have hvals : ∀ v ∈ vs170 c g ++ [((g 52).toNat, (eqM c).toList)] ++
        [(buf.toNat, (cwM c).toList)], ElemsAt 24 (F192At fun _ ↦ True) st2.data.dmem v.1 v.2 :=
      hPV.vals
    have hmuF : (firstM c).mu = muM c := rfl
    obtain ⟨hdf', h30', h31', hrun', hseg', hlen', hcap', hdisj', hcap0'⟩ := hPV'.pk
    refine
      { df := hdf'
        g30 := h30'
        g31 := h31'
        run := ?_
        disj := ?_
        seg := hseg'
        segLen := hlen'
        segCap := hcap'
        segCap0 := hcap0'
        point := ?_
        pointLen := ⟨hptL, by rw [hk' 39 (by decide)]; exact hG.g39⟩
        clone := ?_
        weightsLen := hw
        mu := ?_
        eq := ?_
        eqLen := ?_
        cw := ?_
        cwLen := ⟨by rw [g62, hcwS], by rw [hN60, hcwS], by rw [hN60]; omega⟩
        bw := by rw [hk' 54 (by decide)]; exact hbw
        bwLen := by rw [hk' 55 (by decide)]; exact hbl
        inst := by rw [hk' 41 (by decide)]; exact hG.inst
        g56 := by rw [hk' 56 (by decide)]; exact h56
        bws := he.bws
        blPos := tailBl_pos (by have := he.shape.nLog_ge; omega)
          (by rw [hk' 51 (by decide)]; exact hEq.2.1)
          (by rw [hN60, hcwS]) hcap'.1 }
    · obtain ⟨l3, σ3, hR3⟩ := hrun'
      exact ⟨l3, σ3, hR3.sub fun b hb ↦ by rw [htl] at hb; exact hperm.mem_iff.mpr hb⟩
    · rw [htl]
      exact hdisj'.perm hperm fun h ↦ Apart.symm' h
    · rw [hk' 38 (by decide)]
      exact hsl hG.ne hG.al (hvals ((g 38).toNat, pointM c) (by simp [vs170]))
    · rw [hk' 43 (by decide)]
      exact hsl h43n h43a (hvals ((g 43).toNat, c.output.weights) (by simp [vs170]))
    · -- `mu`: `mu[0]` in the cut's words, `mu[1..]` from code offset `1584`
      rw [hmuF]
      have hfv2 : FVal c 1584 ((muM c).drop 1) st2.data :=
        hfv1.keepOut (W := fun p ↦ ¬st2.data.dmem.get? p = st1.data.dmem.get? p)
          (fun p hp ↦ by_contra fun h ↦ hp h) fun t ht1 ht2 hx ↦ by
            rw [List.length_drop, hmuL] at ht2
            exact hx (hfrW t (by omega) (by omega))
      have hfr0 := fr_toNat he (o := 1560) (by decide)
      have hfr1 := fr_toNat he (o := 1584) (by decide)
      have hnat : ∀ o, 1576 ≤ o → o + 8 ≤ 1600 → ∀ (x : BitVec 64),
          WordAt st1.data.dmem (c.base + BitVec.ofNat 64 o) 8 x.toNat →
          NatAt (fun _ ↦ True) st2.data.dmem (c.base + BitVec.ofNat 64 o) 8 x.toNat :=
        fun o h1 h2 x hv ↦ natAt_of_wordAt (hv.of_agree fun i hi ↦ by
          rw [add_add_ofNat]; exact hfrW _ (by omega) (by omega))
          (by rw [show (256 : Nat) ^ 8 = 2 ^ 64 by norm_num]; exact x.isLt)
      obtain ⟨m0e, m1e, m2e⟩ := hmu
      cases hmc : muM c with
      | nil => rw [hmc] at hmuL; cases hmuL
      | cons x xs =>
        have hx0 : mu0 c = x := by unfold mu0; rw [hmc]; rfl
        rw [hx0] at m0e m1e m2e
        refine ⟨by rw [hfr0]; omega, by have := he.rsp16; rw [hfr0]; omega, elems_cons ?_ ?_⟩
        · rw [ofNat_fr]
          refine ⟨?_, ?_, ?_⟩
          · show NatAt _ _ _ 8 x.c0.lane.toNat
            rw [← m0e]; exact hnat 1576 (by decide) (by decide) _ hwM0
          · show NatAt _ _ (c.base + BitVec.ofNat 64 (1560 + 16) + BitVec.ofNat 64 8) 8
              x.c1.lane.toNat
            rw [add_add_ofNat, ← m1e]; exact hnat 1584 (by decide) (by decide) _ hwM1
          · show NatAt _ _ (c.base + BitVec.ofNat 64 (1560 + 16) + BitVec.ofNat 64 16) 8
              x.c2.lane.toNat
            rw [add_add_ofNat, ← m2e]; exact hnat 1592 (by decide) (by decide) _ hwM2
        · have := hfv2
          rw [hmc] at this
          unfold FVal at this
          rwa [show fr c 1560 + 24 = fr c 1584 by rw [hfr0, hfr1]]
    · rw [hk' 52 (by decide)]
      exact hsl h52n h52a (hvals ((g 52).toNat, (eqM c).toList) (by simp))
    · rw [hk' 53 (by decide), hk' 51 (by decide)]
      exact hEq
    · rw [g61]
      exact hsl hbne hbal (hvals (buf.toNat, (cwM c).toList) (by simp))
  · -- the committed weights' entries
    refine ⟨by rw [hcwL]; exact hnw, fun x hx ↦ ?_⟩
    rw [hcwL] at hx
    have hv := hval x hx
    have hx' : (cwM c).toList[x] = (cwM c).getD x 0 := by
      simp [Array.getD, hcwS, hx]
    rw [hx', BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    exact f192At_of_eAt hv

/-- **From `fill_eq_doubling`'s return (`c207`) to `slot_weights`' (`c267`)**: `mu[1..]` copied
twice and the table freed, `eq` of the instance, the output's `block_weights`, the fourth division,
the committed outputs' weights; at `c267` with `P267`, or a stop. -/
theorem c207_to_267 (hp : Placed WitnessProve.code k) (he : Entry c) (hmc : MemcpySpec c.S)
    (hfree : FreeSpec c.rt c.S) (heq : Mle.EqTab.EqTableSpec c.rt c.Sc c.X)
    (hsw : ∀ σ lines D pp wp, SlotWeights.SwSpec c.rt (c.S - SlotWeights.frameBytes) c.Sc σ c.X
      lines D (shM c) (firstM c) pp wp 1 ((shM c).segments - 1))
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 2008 (Out c) NoH c207 (P207 c) g st (rtRel (RelC c))) :
    Eventually (step1 Host.exe) (fun st' ↦ AtStop st' ∨ ∃ g', At267 k c g' st') st :=
  (c207_step hp he hmc hA).bind fun _ ⟨_, h218⟩ ↦
    (c218_step hp he hfree h218).bind fun _ h220 ↦
    (c220_step hp he hmc h220).bind fun _ h227 ↦
    (c227_step hp he heq h227).bind fun _ h ↦ h.elim (fun h ↦ .done _ (.inl h)) fun ⟨_, h244⟩ ↦
    (c244_step hp he h244).bind fun _ ⟨_, h252⟩ ↦
    (c252_step hp he h252).bind fun _ h253 ↦
    c253_step hp he hsw h253

end

#guard_axioms c207_to_267

end ProverX64V3Clmul.KeccakGkr.Prove
