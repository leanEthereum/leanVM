module

public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.SumsDiv
import ProverX64V3Clmul.KeccakGkr.Prove.Mid.Away
import all Kraken.X64.Semantics
import all Kraken.X64.OmniSemantics

/-!
# `step_sums`' job: the last entry, the division and the task count (x86-64)

- `c970_step`: the last entry zeroed, the closure and the chunks' slice stored; `n = 0` is
  infeasible; to `divq` (`c1000`) or, `n >> 32` being `0`, `divl` (`c1006`), the chunk `512`, the
  quotient `n / 512`, the remainder `0` (`PDiv2`);
- `c1000_step`, `c1006_step`: the division;
- `c1001_step`, `c1007_step`: the task count `⌈n / 512⌉ = n / 512` and the job's words, at the head
  (`c1018`, `P1018`);
- `to1018`: from `c883` to the head, or a stop.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier LeanVM.Protocol.Compile
open ProverX64V3Clmul.KeccakGkr.WitnessProve

/-! ## Values -/

public section

theorem shr_val {n j : Nat} (hn : n < 2 ^ 64) (hj : j < 64) :
    BinOp.apply .shr .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 j) = BitVec.ofNat 64 (n / 2 ^ j) := by
  simp only [BinOp.apply, low_W64, ext_W64, shiftCount64 hj]
  apply BitVec.eq_of_toNat_eq
  show ((BitVec.ofNat 64 n) >>> j).toNat = _
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _) hn)]

theorem trunc32_val {x : BitVec 64} (hx : x.toNat < 2 ^ 32) : UnOp.apply .trunc .W32 x = x := by
  apply BitVec.eq_of_toNat_eq
  simp only [UnOp.apply, ext, low, Width.bits, BitVec.toNat_setWidth]
  omega

theorem low32_val {x : Nat} (hx : x < 2 ^ 32) : (low .W32 (BitVec.ofNat 64 x)).toNat = x := by
  simp only [low, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

theorem tasks_val (x : BitVec 64) :
    BinOp.apply .sub .W64 (BinOp.apply .sub .W64 x (BitVec.ofNat 64 18446744073709551615))
      (BitVec.ofNat 64 1) = x := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [BitVec.sub_sub, show BitVec.ofNat 64 18446744073709551615 + BitVec.ofNat 64 1 = 0#64 from by
    decide, BitVec.sub_zero]

variable [Kraken.Labels]

/-- `n >> 32 = 0`: `n < 2^32`. -/
theorem lt32_of_shr {env : Env} {x : Sym} {a : Nat} (hx : x.eval env = BitVec.ofNat 64 a)
    (ha : a < 2 ^ 64)
    (h : (SBool.cmp .eq .W64 (.bin .shr .W64 x (.lit 32)) (.lit 0)).eval env = true) :
    a < 2 ^ 32 := by
  change CmpOp.apply .eq .W64 (BinOp.apply .shr .W64 (x.eval env) (BitVec.ofNat 64 32))
    (BitVec.ofNat 64 0) = true at h
  rw [hx, shr_val ha (by decide)] at h
  simp only [CmpOp.apply, low_W64, beq_iff_eq] at h
  have h1 := congrArg BitVec.toNat h
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt
    (lt_of_le_of_lt (Nat.div_le_self _ _) ha)] at h1
  have : a / 2 ^ 32 = 0 := h1
  omega

/-- The task count, the quotient `q` the remainder `0` leave. -/
theorem tasksOf_eval {env : Env} {q : Sym} (h124 : env.vars 124 = 0#64) :
    (tasksOf q).eval env = q.eval env := by
  show BinOp.apply .sub .W64 (BinOp.apply .sub .W64 (q.eval env) (BitVec.ofNat 64 18446744073709551615))
    (if (SBool.cmp .ult .W64 (.var 124) (.lit 1)).eval env then BitVec.ofNat 64 1
      else BitVec.ofNat 64 0) = _
  rw [show (SBool.cmp .ult .W64 (.var 124) (.lit 1)).eval env = true by
    change CmpOp.apply .ult .W64 (env.vars 124) (BitVec.ofNat 64 1) = true
    rw [h124]; decide]
  exact tasks_val _

omit [Kraken.Labels] in
/-- A byte in the `48` bytes from region `8`'s base, `InLim`'s form. -/
theorem inRange_of_inLim8 {env : Env} {b : BitVec 64} {p : BitVec 64}
    (hb : env.regions[8]? = some (b, 48)) (hnw : b.toNat + 48 ≤ 2 ^ 64)
    (h : InLim env [(8, 0, 48)] p) : InRange b 48 p := by
  obtain ⟨q, hq, b', sz, hb', h1, h2⟩ := h
  simp only [List.mem_singleton] at hq
  subst hq
  rw [hb] at hb'
  cases hb'
  rw [inRange_iff hnw]
  simp only at h1 h2
  omega

end

/-! ## The steps -/

public section

variable [Host] {k : Nat} {c : Call}

/-- **A division's edge**: from `A` after `div`, memory kept, at `B` (region `0` the frame's). -/
theorem div_edgeG (he : Entry c) {A B : Cut2} {P P' : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {d : MachineData} {s : MachineState}
    (hA : At2 k c.m0 2008 (Out c) NoH A P g ⟨d, Host.addrOf (k + A.i)⟩ (rtRel (RelC c)))
    (hms : Match (A.envAt k g d) (afterDiv A.S) s.data) (hpc : s.pc = Host.addrOf (k + B.i))
    (hok : edgeOkF 18 [] A B 8 (afterDiv A.S) [] = true)
    (hcv : (A.dirty ++ []).all (covered [] [] A B) = true)
    (hB0 : B.rs[0]? = some (17, 2016)) (hBlen : B.rs.length ≤ 8) (hBal : B.aliases = [])
    (hBbd : B.bounds = [alignFact 0 16]) (hP : P' g s.data) :
    At2 k c.m0 2008 (Out c) NoH B P' g s (rtRel (RelC c)) := by
  have hg : gOf [] (A.envAt k g d) = g := funext fun _ ↦ rfl
  have hn := At2.nextF (B := B) (P' := P') (H' := NoH) hA hms hpc hok (fresh2_none hBlen)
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

/-- `mu`'s `384` bytes as `24` an entry. -/
theorem muLen (he : Entry c) : 24 * (firstM c).mu.length = 384 := by
  rw [show (firstM c).mu = muM c from rfl, muM_length he]

/-- **The last entry's stores, the closure, the slice** (`c970` to the division). -/
theorem c970_step (hp : Placed WitnessProve.code k) (he : Entry c) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k c.m0 2008 (Out c) NoH c970 (P970 c) g st (rtRel (RelC c))) :
    Eventually (step1 Host.exe) (fun st' ↦
      (∃ g', At2 k c.m0 2008 (Out c) NoH c1000 (PDiv2 c) g' st' (rtRel (RelC c))) ∨
      ∃ g', At2 k c.m0 2008 (Out c) NoH c1006 (PDivL2 c) g' st' (rtRel (RelC c))) st := by
  obtain ⟨⟨hPS, hz⟩, h126⟩ := hA.p
  obtain ⟨hp883, hnle, hne, hal, tns, hf, ⟨lines, σc, hr⟩, hpos, hdj⟩ := hPS
  obtain ⟨wl1, wm1, wl2, wm2⟩ := w970_w
  obtain ⟨z1, z2⟩ := w970_last
  let env := c970.envAt k g st.data
  have hb0 := region0 hA (A := c970) rfl
  have hlt := nM_lt he
  have hge := nM_ge he
  have hnm := nMax_eq
  have hn : nS.eval env = BitVec.ofNat 64 (nM c) := sumsN_eval he hp883.k.g31
  have hb8 : env.regions[8]? = some (g 126, 48) := by
    show (c970.regions g)[8]? = _
    rw [Cut.regions_get]; rfl
  have hbuf : sumsBl c g ∈ sumsBl c g :: blkF c g tns := List.mem_cons_self
  have hnwB : (g 82).toNat + 48 * nM c ≤ 2 ^ 64 := hr.blockNw hbuf
  have h126n : (g 126).toNat = (g 82).toNat + (48 * nM c - 48) := by
    rw [h126, toNat_add_ofNat _ _ (by omega)]
  have hnw8 : (g 126).toNat + 48 ≤ 2 ^ 64 := by omega
  -- A byte of the last entry is the buffer's.
  have hlast : ∀ p, InRange (g 126) 48 p → InRange (g 82) (48 * nM c) p := fun p hp ↦ by
    obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hp
    rw [h126, add_add_ofNat]
    exact inRange_of_lt _ (by omega)
  -- The walk's writes: the stack, or the last entry.
  have hlimL : ∀ p, InLim env limL p → scratchRet c.m0 c.n p ∨ InRange (g 126) 48 p := fun p hp ↦ by
    rcases (inLim_append (l1 := lim0) (l2 := [(8, 0, 48)])).mp hp with h | h
    · exact .inl (lim0_stack he hb0 h)
    · exact .inr (inRange_of_inLim8 hb8 hnw8 h)
  have hlimMu : ∀ p, InLim env limMuL p → InLim env [(0, 8, 1576)] p ∨ InRange (g 126) 48 p :=
    fun p hp ↦ by
      rcases (inLim_append (l1 := [(0, 8, 1576)]) (l2 := [(8, 0, 48)])).mp hp with h | h
      · exact .inl h
      · exact .inr (inRange_of_inLim8 hb8 hnw8 h)
  -- After the walk: the facts, from the walk's writes `limL` and `limMuL`.
  have post : ∀ {S : SState} {st1 : MachineState}, Match env S st1.data →
      writesWithin S limL = true → writesWithin S limMuL = true →
      (List.range 48).all (fun i ↦ decide (findWrite 8 i S.mem = some (.lit 0, i % 8))) = true →
      PZ kAll c g st1.data := fun {S st1} hm wl wm z ↦ by
    have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
    have hs1 := hm.sameOutside_within hA.wf wl
    have hsm := hm.sameOutside_within hA.wf wm
    have hW : ∀ p, InLim env limL p →
        scratchRet c.m0 c.n p ∨ ∃ b ∈ sumsBl c g :: blkF c g tns, InRange b.1 b.2 p := fun p hp ↦
      (hlimL p hp).imp_right fun h ↦ ⟨_, hbuf, hlast p h⟩
    have hr1 := hr.write he hk1 hs1 hW
    have hagF : AgreeBl (blkF c g tns) st.data.dmem st1.data.dmem := fun b hb i hi ↦ by
      have hin := inRange_of_lt b.1 hi
      refine hs1 _ fun hx ↦ ?_
      rcases hlimL _ hx with h | h
      · exact he.block_not_stack hr (List.mem_cons_of_mem _ hb) hin h
      · exact ProverX64V3Clmul.Runtime.not_inRange_of_apart ((List.pairwise_cons.mp hdj).1 b hb)
          (hr.blockNw hbuf) (hr.blockNw (List.mem_cons_of_mem _ hb)) hin (hlast _ h)
    have hmu : AgreeOn st.data.dmem st1.data.dmem (BitVec.ofNat 64 (fr c 1560))
        (24 * (firstM c).mu.length) := fun i hi ↦ hsm _ fun hx ↦ by
      rcases hlimMu _ hx with h | h
      · exact mu_off he hb0 i hi h
      · obtain ⟨e, hlt'⟩ := mu_addr he hi
        rw [e] at h
        exact he.block_not_stack hr hbuf (hlast _ h) (he.frame_stack (by omega))
    refine ⟨PSum.keepF hp883 hnle hne hal hf hagF ⟨⟨lines, σc, hr1⟩, hpos, hdj⟩ hmu (hm.df.trans hp883.k.df),
      fun i hi ↦ ?_⟩
    by_cases hi' : i < 48 * nM c - 48
    · -- written before: not by the walk
      rw [hs1 _ fun hx ↦ ?_]
      · exact hz i hi'
      rcases hlimL _ hx with h | h
      · exact he.block_not_stack hr hbuf (inRange_of_lt _ (by show i < 48 * nM c; omega)) h
      · rw [inRange_iff hnw8, toNat_add_ofNat _ _ (by omega)] at h
        omega
    · have := zero_bytes hm hb8 (le_refl _) z (i - (48 * nM c - 48)) (by
        show i - (48 * nM c - 48) < 48; simp only [kAll] at hi; omega)
      rwa [h126, add_add_ofNat, show 48 * nM c - 48 + (i - (48 * nM c - 48)) = i by omega] at this
  -- The edge's ghosts.
  set g' := gOf σDiv2 env
  have hlow : ∀ i < 122, g' i = g i := fun i hi ↦ gOf_keep fun q hq ↦ by
    simp only [σDiv2, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> simp <;> omega
  have hch : g' 122 = 512#64 := by
    show (if (SBool.cmp .ult .W64 nS (.lit 512)).eval env then nS.eval env else BitVec.ofNat 64 512) = _
    rw [ult_lit hn (by omega) (by decide)]
    simp only [show ¬nM c < 512 by omega, decide_false]
    rfl
  have hq : g' 123 = BitVec.ofNat 64 (nM c / 512) := by
    show BinOp.apply .shr .W64 (nS.eval env) (BitVec.ofNat 64 9) = _
    rw [hn, shr_val (by omega) (by decide)]
    rfl
  -- The edge, by the walk's writes in the frame and the last entry.
  have edge : ∀ {S : SState} {st1 : MachineState} {B : Cut2}, Match env S st1.data →
      st1.pc = Host.addrOf (k + B.i) → edgeOkF 18 σDiv2 c970 B 8 S limL = true →
      (c970.dirty ++ lim0).all (covered σDiv2 [] c970 B) = true → B.rs = rs0 →
      B.aliases = [] → B.bounds = [alignFact 0 16] → ∀ {P : (Nat → BitVec 64) → MachineData → Prop},
      P g' st1.data → At2 k c.m0 2008 (Out c) NoH B P g' st1 (rtRel (RelC c)) := fun {S st1 B} hm hpc hok hcv hrs
      hal hbd P hP ↦ by
    refine At2.nextFO (B := B) (H' := NoH) hA hm hpc hok (fresh2_none (by rw [hrs]; decide))
      (fun q hq ↦ by rw [hal] at hq; cases hq) (fun q hq ↦ ?_) (fun a ha ↦ ?_) hP
    · rw [hbd, List.mem_singleton] at hq
      subst hq
      refine align0 he ?_
      show (B.regions g')[0]? = _
      rw [Cut.regions_get, hrs]
      show some (g' 17, 2016) = _
      rw [hlow 17 (by decide), hA.fixed.base_eq]
    · rcases ha with ha | ha
      · rcases (inLim_append (l1 := c970.dirty) (l2 := limL)).mp ha with h | h
        · exact (covered_cov (fun _ _ ↦ rfl) hcv (H' := NoH g') (fun a h ↦ h) a
            (.inl (inLim_append.mpr (.inl h)))).elim .inl fun h ↦ .inr (.inl h)
        · rcases (inLim_append (l1 := lim0) (l2 := [(8, 0, 48)])).mp h with h | h
          · exact (covered_cov (fun _ _ ↦ rfl) hcv (H' := NoH g') (fun a h ↦ h) a
              (.inl (inLim_append.mpr (.inr h)))).elim .inl fun h ↦ .inr (.inl h)
          · exact .inr (.inr (hr.block_out hbuf (hlast _ (inRange_of_inLim8 hb8 hnw8 h))))
      · exact ha.elim
  have hPD : ∀ {st1 : MachineState}, PZ kAll c g st1.data → PDiv2 c g' st1.data := fun h ↦
    ⟨h.congr hlow, hch, hq, rfl⟩
  refine At2.walk hp hA w970 ⟨trivial, trivial, trivial, trivial⟩ ⟨?_, ?_, ?_, trivial⟩
  · -- `n = 0`: infeasible
    rintro st' ⟨-, hc, -⟩
    have hz0 : (SBool.cmp .eq .W64 (.bin .and .W64 nS nS) (.lit 0)).eval env = true := hc.1
    rw [zero_cond hn (by omega)] at hz0
    simp only [decide_eq_true_eq] at hz0
    exact absurd hz0 (by omega)
  · -- `divl`
    rintro st1 ⟨hm, hc, hpc⟩
    have h32 := lt32_of_shr hn (by omega) hc.1
    exact .done _ (.inr ⟨g', edge (S := w970.S1) (B := c1006) hm hpc e1006 e1006_cov rfl rfl rfl
      ⟨hPD (post (S := w970.S1) hm wl1 wm1 z1), h32⟩⟩)
  · rintro st1 ⟨hm, -, hpc⟩
    exact .done _ (.inl ⟨g', edge (S := w970.S2) (B := c1000) hm hpc e1000 e1000_cov rfl rfl rfl
      (hPD (post (S := w970.S2) hm wl2 wm2 z2))⟩)

/-- **`divq %rcx`** (`c1000`): RAX the quotient `n / 512`, at `c1001`. -/
theorem c1000_step (hp : Placed WitnessProve.code k) (he : Entry c) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k c.m0 2008 (Out c) NoH c1000 (PDiv2 c) g st (rtRel (RelC c))) :
    Eventually (step1 Host.exe) (fun st' ↦ At2 k c.m0 2008 (Out c) NoH c1001 (PDiv2 c) g st' (rtRel (RelC c))) st := by
  have hP := hA.p
  have hlt := nM_lt he
  have hax : st.data.regs.get64 .rax = BitVec.ofNat 64 (nM c) :=
    (hA.m.regs .rax _ rfl).trans (sumsN_eval he hP.p.1.p.k.g31)
  have hcx : st.data.regs.get64 .rcx = 512#64 := (hA.m.regs .rcx _ rfl).trans hP.chunk
  have hdx : st.data.regs.get64 .rdx = 0#64 := hA.m.regs .rdx _ rfl
  obtain ⟨d, pc⟩ := st
  have hpc : pc = Host.addrOf (k + 1000) := hA.pc
  subst hpc
  have hn : (BitVec.ofNat 64 (nM c)).toNat = nM c := toNat_ofNat_lt (by omega)
  refine Eventually.bind (step_divM (.inr rfl) (i := 123) (j := 124) (infix_one hp.1 code_1000)
    hA.m (by rw [hdx]; rfl) (by rw [hcx]; decide) ?_ ?_) fun s ⟨hps, hms, hdm, hdf⟩ ↦
      .done _ (div_edgeG he hA hms (by rw [hps, Nat.add_assoc]; rfl) e1001 e1001_cov rfl
        (by decide) rfl rfl ⟨hP.p.of_dmem he (le_refl _) hdm hdf, hP.chunk, hP.quot, hP.rem⟩)
  · show g 123 = _
    rw [hP.quot, hax, hcx, udivW, low_W64, low_W64, hn]
    rfl
  · show g 124 = _
    rw [hP.rem, hax, hcx, umodW, low_W64, low_W64, hn, show (512#64).toNat = 512 from rfl,
      nM_mod he]

/-- **`divl %ecx`** (`c1006`, `n < 2^32`): RAX the quotient `n / 512`, at `c1007`. -/
theorem c1006_step (hp : Placed WitnessProve.code k) (he : Entry c) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k c.m0 2008 (Out c) NoH c1006 (PDivL2 c) g st (rtRel (RelC c))) :
    Eventually (step1 Host.exe) (fun st' ↦ At2 k c.m0 2008 (Out c) NoH c1007 (PDivL2 c) g st' (rtRel (RelC c)))
      st := by
  obtain ⟨hP, h32⟩ := hA.p
  have hax : (low .W32 (st.data.regs.get64 .rax)).toNat = nM c := by
    rw [hA.m.regs .rax _ rfl]
    show (low .W32 (UnOp.apply .trunc .W32 (nS.eval _))).toNat = _
    rw [sumsN_eval he hP.p.1.p.k.g31, trunc32_val (by rw [BitVec.toNat_ofNat]; omega)]
    exact low32_val h32
  have hcx : (low .W32 (st.data.regs.get64 .rcx)).toNat = 512 := by
    rw [(hA.m.regs .rcx _ rfl).trans hP.chunk]
    exact low32_val (by decide)
  have hdx : st.data.regs.get64 .rdx = 0#64 := hA.m.regs .rdx _ rfl
  obtain ⟨d, pc⟩ := st
  have hpc : pc = Host.addrOf (k + 1006) := hA.pc
  subst hpc
  refine Eventually.bind (step_divM (.inl rfl) (i := 123) (j := 124) (infix_one hp.1 code_1006)
    hA.m (by rw [hdx]; rfl) (fun h ↦ by rw [h] at hcx; simp at hcx) ?_ ?_)
    fun s ⟨hps, hms, hdm, hdf⟩ ↦
      .done _ (div_edgeG he hA hms (by rw [hps, Nat.add_assoc]; rfl) e1007 e1007_cov rfl
        (by decide) rfl rfl ⟨⟨hP.p.of_dmem he (le_refl _) hdm hdf, hP.chunk, hP.quot, hP.rem⟩, h32⟩)
  · show g 123 = _
    rw [hP.quot, udivW, hax, hcx]
  · show g 124 = _
    rw [hP.rem, umodW, hax, hcx, nM_mod he]

/-- The task count from the quotient: at the head with `P1018`. -/
theorem quot_edge (he : Entry c) {A : Cut2} {g : Nat → BitVec 64} {st st1 : MachineState}
    {P : (Nat → BitVec 64) → MachineData → Prop} (hP : PDiv2 c g st.data)
    (hA : At2 k c.m0 2008 (Out c) NoH A P g st (rtRel (RelC c))) (hA0 : A.rs[0]? = some (17, 2016)) {S : SState}
    (hm : Match (A.envAt k g st.data) S st1.data) (hpc : st1.pc = Host.addrOf (k + c1018.i))
    {q : Sym} (hq : q.eval (A.envAt k g st.data) = BitVec.ofNat 64 (nM c / 512))
    (hW : writesWithin S lim0 = true) (hW' : writesWithin S [(0, 8, 1576)] = true)
    (hok : edgeOkF 18 [(125, tasksOf q)] A c1018 8 S lim0 = true)
    (hcv : (A.dirty ++ lim0).all (covered [(125, tasksOf q)] [] A c1018) = true) :
    At2 k c.m0 2008 (Out c) NoH c1018 (P1018 c) (gOf [(125, tasksOf q)] (A.envAt k g st.data)) st1 (rtRel (RelC c)) :=
  edge_step he hA hA0 hm hpc hW hok hcv (fun r hr ↦ by
      simp only [List.mem_singleton] at hr; subst hr; show (125 : Nat) ≠ 17; decide) rfl (by decide)
      rfl rfl
    fun hk hs hdf ↦ by
      have hlow : ∀ i < 125, gOf [(125, tasksOf q)] (A.envAt k g st.data) i = g i := fun i hi ↦
        gOf_keep fun r hr ↦ by simp only [List.mem_singleton] at hr; subst hr; dsimp; omega
      refine ⟨(hP.p.write he (le_refl _) hk hs (fun p hp ↦ hp)
          (by rw [muLen he]; exact mu_walk he hA hA0 hm hW') (hdf.trans hP.p.1.p.k.df)).congr
          fun i hi ↦ hlow i (by omega), ?_, (hlow 122 (by decide)).trans hP.chunk⟩
      show (tasksOf q).eval (A.envAt k g st.data) = _
      rw [tasksOf_eval hP.rem, hq]

/-- **After `divq`** (`c1001`): the task count, the job's words, at the head. -/
theorem c1001_step (hp : Placed WitnessProve.code k) (he : Entry c) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k c.m0 2008 (Out c) NoH c1001 (PDiv2 c) g st (rtRel (RelC c))) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ g', At2 k c.m0 2008 (Out c) NoH c1018 (P1018 c) g' st' (rtRel (RelC c)))
      st :=
  At2.walk hp hA w1001 ⟨trivial, trivial⟩ ⟨fun _ ⟨hm, _, hpc⟩ ↦ .done _ ⟨_,
    quot_edge he hA.p hA rfl hm hpc (q := .var 123) hA.p.quot w1001_ok.1 w1001_ok.2 e1018q e1018q_cov⟩, trivial⟩

/-- **After `divl`** (`c1007`). -/
theorem c1007_step (hp : Placed WitnessProve.code k) (he : Entry c) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k c.m0 2008 (Out c) NoH c1007 (PDivL2 c) g st (rtRel (RelC c))) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ g', At2 k c.m0 2008 (Out c) NoH c1018 (P1018 c) g' st' (rtRel (RelC c)))
      st := by
  obtain ⟨hP, h32⟩ := hA.p
  have hq : (Sym.un .trunc .W32 (.var 123)).eval (c1007.envAt k g st.data) =
      BitVec.ofNat 64 (nM c / 512) := by
    show UnOp.apply .trunc .W32 (g 123) = _
    rw [hP.quot, trunc32_val (by rw [BitVec.toNat_ofNat]; omega)]
  exact At2.walk hp hA w1007 ⟨trivial, trivial⟩ ⟨fun _ ⟨hm, _, hpc⟩ ↦ .done _ ⟨_,
    quot_edge he hP hA rfl hm hpc hq w1007_ok.1 w1007_ok.2 e1018l e1018l_cov⟩, trivial⟩

/-- **From the `BitFold`s built to the sums dispatch's head** (`c883` to `c1018`), or a stop. -/
theorem to1018 (hp : Placed WitnessProve.code k) (he : Entry c) (hmal : MallocSpec c.rt c.S)
    (hset : MemsetSpec c.S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 2008 (Out c) NoH c883 (P883 c) g st (rtRel (RelC c))) :
    Eventually (step1 Host.exe) (fun st' ↦ AtStop st' ∨
      ∃ g', At2 k c.m0 2008 (Out c) NoH c1018 (P1018 c) g' st' (rtRel (RelC c))) st :=
  (c883_step hp he hmal hA).bind fun _ h ↦ by
    rcases h with h | ⟨_, h⟩
    · exact .done _ (.inl h)
    refine (c903_step hp he h).bind fun _ h ↦ ?_
    rcases h with h | ⟨_, h⟩
    · exact .done _ (.inl h)
    refine ((c910_step hp he hset h).bind fun _ h ↦ c919_step hp he h).bind fun _ ⟨_, h⟩ ↦ ?_
    refine ((c970_step hp he h).bind fun _ h ↦ ?_).mono fun _ h ↦ .inr h
    rcases h with ⟨_, h⟩ | ⟨_, h⟩
    · exact (c1000_step hp he h).bind fun _ h ↦ c1001_step hp he h
    · exact (c1006_step hp he h).bind fun _ h ↦ c1007_step hp he h

end

#guard_axioms ProverX64V3Clmul.KeccakGkr.Prove.to1018
#guard_axioms ProverX64V3Clmul.KeccakGkr.Prove.c970_step
#guard_axioms ProverX64V3Clmul.KeccakGkr.Prove.c1000_step
#guard_axioms ProverX64V3Clmul.KeccakGkr.Prove.c1006_step
#guard_axioms ProverX64V3Clmul.KeccakGkr.Prove.c1001_step
#guard_axioms ProverX64V3Clmul.KeccakGkr.Prove.c1007_step

end ProverX64V3Clmul.KeccakGkr.Prove
