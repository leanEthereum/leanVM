module

public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.ValueDiv
public import ProverX64V3Clmul.KeccakGkr.Prove.Steps
public import ProverAsm.Heavy
import ProverX64V3Clmul.KeccakGkr.Prove.Mid.Away
import all Kraken.X64.Semantics
import all Kraken.X64.OmniSemantics

open Kraken.X64 (Operation)

/-!
# `AtInstance::value`'s dispatch: the steps to `TOPOLOGY`'s read (x86-64)

From the seam `c1239` (`P1239`) to `c1272` (`PDiv`), over `ValueWalks`' walks:

- `c1239_step`: `n = 0` stops (`1246`); `n >> 32` (code `528`) selects `divq` (`c1250`) or `divl`
  (`c1254`, `PDivL`: `n < 2^32`);
- `c1250_step`, `c1254_step`: the division, `n / 512` the task count, remainder `0`;
- `c1251_step`, `c1255_step`: the jump, then the closures;
- `to1272`: the four together.

`step_divM`: `div` of width 32 or 64, the memory and the direction flag kept. `mu_walk`: a walk
whose writes stay below region `0`'s `1576` keeps the first claim's `mu`.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier LeanVM.Protocol.Compile
open ProverX64V3Clmul.KeccakGkr.WitnessProve

/-! ## `div`, the memory kept -/

public section

variable [Host] {env : Env} {S : SState} {m : MachineData}

set_option linter.unusedTactic false in
/-- **`div r` of width 32 or 64** (`step_div`), the memory and the direction flag kept. -/
theorem step_divM {w : Width} (hw : w = .W32 ∨ w = .W64) {r : Reg64} {k : Nat}
    (hk : [divDir w r].IsInfixAt Host.prog k) (hm : Match env S m)
    (hrdx : low w (m.regs.get64 .rdx) = 0) (hb : low w (m.regs.get64 r) ≠ 0) {i j : Nat}
    (hq : env.vars i = udivW w (m.regs.get64 .rax) (m.regs.get64 r))
    (hrm : env.vars j = umodW w (m.regs.get64 .rax) (m.regs.get64 r)) :
    Eventually (step1 Host.exe) (fun st => st.pc = Host.addrOf (k + 1) ∧
      Match env (((S.setReg .rax (some (.var i))).setReg .rdx (some (.var j))).setFlags unknownFlags)
        st.data ∧ st.data.dmem = m.dmem ∧ st.data.df = m.df) ⟨m, Host.addrOf k⟩ := by
  apply Host.eventually_of_interp hk
  have key : ∀ (q rm : BitVec 64) (st : StatusFlags),
      q = udivW w (m.regs.get64 .rax) (m.regs.get64 r) →
      rm = umodW w (m.regs.get64 .rax) (m.regs.get64 r) →
      Match env (((S.setReg .rax (some (.var i))).setReg .rdx (some (.var j))).setFlags unknownFlags)
        { m with regs := (m.regs.set64 .rax q).set64 .rdx rm, status := st } := by
    intro q rm st hq' hrm'
    exact ((hm.set64 .rax (x := q) fun u hu ↦ by cases hu; rw [Sym.eval, hq, hq']).set64 .rdx
      (x := rm) fun u hu ↦ by cases hu; rw [Sym.eval, hrm, hrm']).setFlags _ (flagsOk_unknown st)
  have hn : (low w (m.regs.get64 .rax)).toNat / (low w (m.regs.get64 r)).toNat < 2 ^ w.bits :=
    Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (low w (m.regs.get64 .rax)).isLt
  have hA := (low w (m.regs.get64 .rax)).isLt
  have hmod := Nat.lt_of_le_of_lt (Nat.mod_le _ (low w (m.regs.get64 r)).toNat) hA
  rcases hw with rfl | rfl <;>
    simp only [Directive.interp, Instr.interp, Operation.interp, RegOrMem.interp,
      Kraken.Effects.All, get_low, hrdx]
  all_goals
    rw [ite_eq_right (by simp; exact ⟨hb, by simpa [Width.bits] using hn⟩)]
    intro st
    refine ⟨rfl, key _ _ st ?_ ?_, rfl, rfl⟩
  all_goals
    apply BitVec.eq_of_toNat_eq
    simp [udivW, umodW, Width.bits] at hn hA hmod ⊢
    first | rw [Nat.mod_eq_of_lt hn] | rw [Nat.mod_eq_of_lt hmod] | skip

end

/-! ## The steps -/

public section

variable [Host] {k : Nat} {c : Call}

/-- **A walk's writes below region `0`'s `1576`** keep the first claim's `mu` (its `384` bytes
from there). -/
theorem mu_walk (he : Entry c) {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st1 : MachineState}
    (hA : At2 k c.m0 2008 (Out c) H A P g st (rtRel (RelC c))) (hA0 : A.rs[0]? = some (17, 2016)) {S : SState}
    (hm : Match (A.envAt k g st.data) S st1.data) (hw : writesWithin S [(0, 8, 1576)] = true) :
    AgreeOn st.data.dmem st1.data.dmem (BitVec.ofNat 64 (fr c 1560)) 384 :=
  agree_mu (hm.sameOutside_within hA.wf hw) fun i hi ↦
    not_inLim_frame he (region0 hA hA0) (by omega) fun q hq ↦ by
      simp only [List.mem_singleton] at hq
      subst hq
      exact ⟨rfl, .inr (show 1576 ≤ 1576 + i by omega)⟩

omit [Host] in
/-- `n >> 32 = 0` (`1247`'s branch to `divl`): `n < 2^32`. -/
theorem nM_lt32 [Kraken.Labels] (he : Entry c) {env : Env} (h83 : env.vars 83 = BitVec.ofNat 64 (nM c))
    (h : (SBool.cmp .eq .W64 (.bin .shr .W64 (.var 83) (.lit 32)) (.lit 0)).eval env = true) :
    nM c < 2 ^ 32 := by
  have h32 : (BitVec.toNat (low Width.W8 32#64) &&& shiftMask Width.W64) = 32 := by decide
  simp only [SBool.eval, Sym.eval, BinOp.apply, CmpOp.apply, h83, shiftCount, h32, low_W64,
    ext_W64, beq_iff_eq] at h
  rw [show ∀ x : BitVec 64, x.ushiftRight 32 = x >>> 32 from fun _ ↦ rfl] at h
  have hlt := nM_lt he
  have h1 := congrArg BitVec.toNat h
  rw [BitVec.toNat_ushiftRight, toNat_ofNat_lt (by omega), Nat.shiftRight_eq_div_pow] at h1
  have : nM c / 2 ^ 32 = 0 := h1
  omega

/-- **From the seam `c1239`**: `n = 0` stops; else at `divq` (`c1250`) or, `n >> 32` being `0`, at
`divl` (`c1254`), the chunk `512` and the task count `n >> 9` set. -/
theorem c1239_step (hp : Placed WitnessProve.code k) (he : Entry c) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 2008 (Out c) NoH c1239 (P1239 c) g st (rtRel (RelC c))) :
    Eventually (step1 Host.exe) (fun st' ↦ AtStop st' ∨
      (∃ g', At2 k c.m0 2008 (Out c) NoH c1250 (PDiv c) g' st' (rtRel (RelC c))) ∨
      ∃ g', At2 k c.m0 2008 (Out c) NoH c1254 (PDivL c) g' st' (rtRel (RelC c))) st := by
  obtain ⟨r16, cW, cW1576⟩ := w1239_ok
  have hP := hA.p
  have h83 : (c1239.envAt k g st.data).vars 83 = BitVec.ofNat 64 (nM c) := hP.ai.sumsLen.2.1
  obtain ⟨hch, hta⟩ := σDiv_eval he h83
  have h17 : ∀ q ∈ σDiv, q.1 ≠ 17 := fun q hq ↦ by
    simp only [σDiv, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> decide
  have hlow : ∀ i < 122, gOf σDiv (c1239.envAt k g st.data) i = g i := fun i hi ↦
    gOf_keep fun q hq ↦ by
      simp only [σDiv, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl <;> simp <;> omega
  -- The edge's facts: `PDiv` under `σDiv`.
  have hPD : ∀ {st1 : MachineState}, Match (c1239.envAt k g st.data) w1239.S1 st1.data →
      Kept st.data.dmem st1.data.dmem →
      SameOutside st.data.dmem st1.data.dmem (fun p ↦ scratchRet c.m0 c.n p) →
      st1.data.df = st.data.df → PDiv c (gOf σDiv (c1239.envAt k g st.data)) st1.data :=
    fun hm hk hs hdf ↦
      ⟨(hP.keep he hk hs (fun p hp ↦ hp) (mu_walk he hA rfl hm cW1576)
        (hdf.trans hP.k.df)).congr hlow, hch, hta, rfl⟩
  refine At2.walk hp hA w1239 ⟨trivial, trivial, trivial, trivial⟩
    ⟨fun st1 ⟨hm, _, hpc⟩ ↦ (stop_leaf hp hA rfl hm r16 (by decide) hpc).mono fun _ h ↦ .inl h,
      fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  · -- `divl`: `n >> 32` is `0`.
    have h32 := nM_lt32 he h83 hc.1
    exact .done _ (.inr (.inr ⟨_, edge_step (B := c1254) he hA rfl hm hpc cW e1254 e1254_cov h17
      rfl (by decide) rfl rfl fun hk hs hdf ↦ ⟨hPD hm hk hs hdf, h32⟩⟩))
  · exact .done _ (.inr (.inl ⟨_, edge_step (B := c1250) he hA rfl hm hpc cW e1250 e1250_cov h17
      rfl (by decide) rfl rfl fun hk hs hdf ↦ hPD hm hk hs hdf⟩))

/-- The registers at the division: RAX `n`, RDI the chunk `512`, RDX `0`. -/
theorem div_regs {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k c.m0 2008 (Out c) NoH A P g st (rtRel (RelC c)))
    (hrax : A.S.reg .rax = some (.var 83)) (hrdi : A.S.reg .rdi = some (.var 122))
    (hrdx : A.S.reg .rdx = some (.lit 0)) (hP : PDiv c g st.data) :
    st.data.regs.get64 .rax = BitVec.ofNat 64 (nM c) ∧ st.data.regs.get64 .rdi = 512#64 ∧
      st.data.regs.get64 .rdx = 0#64 :=
  ⟨(hA.m.regs .rax _ hrax).trans hP.p.ai.sumsLen.2.1, (hA.m.regs .rdi _ hrdi).trans hP.chunk,
    hA.m.regs .rdx _ hrdx⟩

/-- **The division's edge**: from `A` after `div`, memory kept, at `B` (region `0` the frame's) with
`PDiv`. -/
theorem div_edge (he : Entry c) {A B : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {d : MachineData} {s : MachineState}
    (hA : At2 k c.m0 2008 (Out c) NoH A P g ⟨d, Host.addrOf (k + A.i)⟩ (rtRel (RelC c)))
    (hms : Match (A.envAt k g d) (afterDiv A.S) s.data) (hpc : s.pc = Host.addrOf (k + B.i))
    (hok : edgeOkF 18 [] A B 8 (afterDiv A.S) [] = true)
    (hcv : (A.dirty ++ []).all (covered [] [] A B) = true)
    (hB0 : B.rs[0]? = some (17, 2016)) (hBlen : B.rs.length ≤ 8) (hBal : B.aliases = [])
    (hBbd : B.bounds = [alignFact 0 16]) (hP : PDiv c g s.data) :
    At2 k c.m0 2008 (Out c) NoH B (PDiv c) g s (rtRel (RelC c)) := by
  have hg : gOf [] (A.envAt k g d) = g := funext fun _ ↦ rfl
  have hn := At2.nextF (B := B) (P' := PDiv c) (H' := NoH) hA hms hpc hok (fresh2_none hBlen)
    (fun q hq ↦ by rw [hBal] at hq; cases hq) (fun q hq ↦ ?_)
    (covered_cov (fun _ _ ↦ rfl) hcv fun a h ↦ h) (by rw [hg]; exact hP)
  · rw [hg] at hn
    exact hn
  · rw [hBbd, List.mem_singleton] at hq
    subst hq
    refine align0 he ?_
    show (B.regions (gOf [] (A.envAt k g d)))[0]? = _
    rw [hg, Cut.regions_get, hB0]
    show some (g 17, 2016) = _
    rw [hA.fixed.base_eq]

/-- **`divq %rdi`** (`c1250`): RAX the task count `n / 512`, at `c1251`. -/
theorem c1250_step (hp : Placed WitnessProve.code k) (he : Entry c) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 2008 (Out c) NoH c1250 (PDiv c) g st (rtRel (RelC c))) :
    Eventually (step1 Host.exe) (fun st' ↦ At2 k c.m0 2008 (Out c) NoH c1251 (PDiv c) g st' (rtRel (RelC c))) st := by
  have hP := hA.p
  obtain ⟨hax, hdi, hdx⟩ := div_regs hA rfl rfl rfl hP
  obtain ⟨d, pc⟩ := st
  have hpc : pc = Host.addrOf (k + 1250) := hA.pc
  subst hpc
  have hlt := nM_lt he
  refine Eventually.bind (step_divM (.inr rfl) (i := 123) (j := 124) (infix_one hp.1 code_1250)
    hA.m (by rw [hdx]; rfl) (by rw [hdi]; decide) ?_ ?_) fun s ⟨hps, hms, hdm, hdf⟩ ↦
      .done _ (div_edge he hA hms (by rw [hps, Nat.add_assoc]; rfl) e1251 e1251_cov rfl
        (by decide) rfl rfl (hP.of_dmem hdm hdf))
  · have hn : (BitVec.ofNat 64 (nM c)).toNat = nM c := toNat_ofNat_lt (by omega)
    show g 123 = _
    rw [hP.tasks, hax, hdi, udivW, low_W64, low_W64, hn, tasksM_eq he]
    rfl
  · have hn : (BitVec.ofNat 64 (nM c)).toNat = nM c := toNat_ofNat_lt (by omega)
    show g 124 = _
    rw [hP.rem, hax, hdi, umodW, low_W64, low_W64, hn, show (512#64).toNat = 512 from rfl,
      nM_mod he]

/-- **`divl %edi`** (`c1254`, `n < 2^32`): RAX the task count `n / 512`, at `c1255`. -/
theorem c1254_step (hp : Placed WitnessProve.code k) (he : Entry c) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 2008 (Out c) NoH c1254 (PDivL c) g st (rtRel (RelC c))) :
    Eventually (step1 Host.exe) (fun st' ↦ At2 k c.m0 2008 (Out c) NoH c1255 (PDiv c) g st' (rtRel (RelC c))) st := by
  obtain ⟨hP, h32⟩ := hA.p
  obtain ⟨hax, hdi, hdx⟩ := div_regs hA rfl rfl rfl hP
  obtain ⟨d, pc⟩ := st
  have hpc : pc = Host.addrOf (k + 1254) := hA.pc
  subst hpc
  have hlo : ∀ x : Nat, x < 2 ^ 32 → (low .W32 (BitVec.ofNat 64 x)).toNat = x := fun x hx ↦ by
    simp only [low, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  have hax' : (low .W32 (d.regs.get64 .rax)).toNat = nM c := by rw [hax]; exact hlo _ h32
  have hdi' : (low .W32 (d.regs.get64 .rdi)).toNat = 512 := by rw [hdi]; exact hlo 512 (by decide)
  refine Eventually.bind (step_divM (.inl rfl) (i := 123) (j := 124) (infix_one hp.1 code_1254)
    hA.m (by rw [hdx]; rfl) (fun h ↦ by rw [h] at hdi'; simp at hdi') ?_ ?_)
    fun s ⟨hps, hms, hdm, hdf⟩ ↦
      .done _ (div_edge he hA hms (by rw [hps, Nat.add_assoc]; rfl) e1255d e1255d_cov rfl
        (by decide) rfl rfl (hP.of_dmem hdm hdf))
  · show g 123 = _
    rw [hP.tasks, udivW, hax', hdi', tasksM_eq he]
  · show g 124 = _
    rw [hP.rem, umodW, hax', hdi', nM_mod he]

/-- **A walk from a cut to a cut**, `PDiv` carried, its writes on the stack below the first claim's
`mu`. -/
theorem pdiv_edge (he : Entry c) {A B : Cut2} {g : Nat → BitVec 64} {st st1 : MachineState}
    (hA : At2 k c.m0 2008 (Out c) NoH A (PDiv c) g st (rtRel (RelC c))) (hA0 : A.rs[0]? = some (17, 2016))
    {S : SState} (hm : Match (A.envAt k g st.data) S st1.data)
    (hpc : st1.pc = Host.addrOf (k + B.i)) (hW : writesWithin S lim0 = true)
    (hW' : writesWithin S [(0, 8, 1576)] = true) (hok : edgeOkF 18 [] A B 8 S lim0 = true)
    (hcv : (A.dirty ++ lim0).all (covered [] [] A B) = true)
    (hB0 : B.rs[0]? = some (17, 2016)) (hBlen : B.rs.length ≤ 8) (hBal : B.aliases = [])
    (hBbd : B.bounds = [alignFact 0 16]) :
    At2 k c.m0 2008 (Out c) NoH B (PDiv c) g st1 (rtRel (RelC c)) := by
  have hg : gOf [] (A.envAt k g st.data) = g := funext fun _ ↦ rfl
  have h := edge_step (PB := PDiv c) he hA hA0 hm hpc hW hok hcv (fun q hq ↦ by cases hq) hB0 hBlen
    hBal hBbd fun hk hs hdf ↦ by
      rw [hg]
      exact hA.p.keep he hk hs (fun p hp ↦ hp) (mu_walk he hA hA0 hm hW') (hdf.trans hA.p.p.k.df)
  rw [hg] at h
  exact h

/-- **`divq`'s next directive**: the jump to `.LBB220_227` (`c1255`). -/
theorem c1251_step (hp : Placed WitnessProve.code k) (he : Entry c) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 2008 (Out c) NoH c1251 (PDiv c) g st (rtRel (RelC c))) :
    Eventually (step1 Host.exe) (fun st' ↦ At2 k c.m0 2008 (Out c) NoH c1255 (PDiv c) g st' (rtRel (RelC c))) st :=
  At2.walk hp hA w1251 ⟨trivial, trivial⟩ ⟨fun _ ⟨hm, _, hpc⟩ ↦ .done _
    (pdiv_edge he hA rfl hm hpc w1251_ok.1 w1251_ok.2 e1255 e1255_cov rfl (by decide) rfl rfl),
    trivial⟩

/-- **The closures** (`1256`–`1271`), at `TOPOLOGY`'s read (`c1272`). -/
theorem c1255_step (hp : Placed WitnessProve.code k) (he : Entry c) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 2008 (Out c) NoH c1255 (PDiv c) g st (rtRel (RelC c))) :
    Eventually (step1 Host.exe) (fun st' ↦ At2 k c.m0 2008 (Out c) NoH c1272 (PDiv c) g st' (rtRel (RelC c))) st :=
  At2.walk hp hA w1255 ⟨trivial, trivial⟩ ⟨fun _ ⟨hm, _, hpc⟩ ↦ .done _
    (pdiv_edge he hA rfl hm hpc w1255_ok.1 w1255_ok.2 e1272 e1272_cov rfl (by decide) rfl rfl),
    trivial⟩

/-- **From the seam `c1239` to `TOPOLOGY`'s read** (`c1272`), or a stop. -/
theorem to1272 (hp : Placed WitnessProve.code k) (he : Entry c) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 2008 (Out c) NoH c1239 (P1239 c) g st (rtRel (RelC c))) :
    Eventually (step1 Host.exe) (fun st' ↦ AtStop st' ∨
      ∃ g', At2 k c.m0 2008 (Out c) NoH c1272 (PDiv c) g' st' (rtRel (RelC c))) st :=
  (c1239_step hp he hA).bind fun _ h ↦ by
    rcases h with h | ⟨g', h⟩ | ⟨g', h⟩
    · exact .done _ (.inl h)
    · exact ((c1250_step hp he h).bind fun _ h1 ↦ (c1251_step hp he h1).bind fun _ h2 ↦
        c1255_step hp he h2).mono fun _ h3 ↦ .inr ⟨g', h3⟩
    · exact ((c1254_step hp he h).bind fun _ h2 ↦ c1255_step hp he h2).mono fun _ h3 ↦
        .inr ⟨g', h3⟩

end

#guard_axioms ProverX64V3Clmul.KeccakGkr.Prove.to1272
#guard_axioms ProverX64V3Clmul.KeccakGkr.Prove.P1239.keep
#guard_axioms ProverX64V3Clmul.KeccakGkr.Prove.Away.call

end ProverX64V3Clmul.KeccakGkr.Prove
