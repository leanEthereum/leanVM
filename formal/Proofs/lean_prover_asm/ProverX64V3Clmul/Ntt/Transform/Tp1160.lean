module

public import ProverX64V3Clmul.Ntt.Transform.Tp196

/-!
# From `c1160` to the hand-over's dispatch's head (`c1231`) or the return

`Call.s1160`: the return when the deep pass is deferred (`Call.Ret1160`); else the hand-over's setup, the window's
length divided by its chunk, then the call of `__tls_get_addr` (`Call.tlsLeaf`) into `c1231`. No panic on the way
runs (decision 14(c)):

| site | panic | why it does not run |
| --- | --- | --- |
| 1569 | `(4 · num_threads()).next_power_of_two()` overflows | the thread count is below `2^60` (`Pre.T_lt`) |
| 1559 | the chunk, `num_ntts << (log_d ∸ log)`, is zero | `num_ntts · 2^log_d ≤ 2^62` (`Pre.num_dom`) |
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverX64V3Clmul.Ntt.AdditiveNttF64Transform
open ProverAsm.Commit.X64.Keep (ult_nat add_nat ones_shr clz_toNat)

set_option Elab.async false

@[expose] public section

/-! ## The chunk and the task count -/

section
variable [Kraken.Labels]

/-- `a ∸ b` as the code computes it (`cmp; jb`, then `sub`): at most `a`. -/
theorem subz_le (E : Env) (a b : Sym) :
    ((Sym.ite (.not (.cmp .ult .W64 a b)) (.bin .sub .W64 a b) (.lit 0)).eval E).toNat ≤ (a.eval E).toNat := by
  simp only [Sym.eval, SBool.eval, cmp_ult]
  split
  · next h =>
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_lt] at h
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr h)]
    omega
  · simp

/-- **The hand-over's chunk**, `num_ntts << s` for `s ≤ log_d` (`hoShiftS`), does not overflow: it is
`num_ntts · 2^s` words. -/
theorem chunk_toNat {E : Env} {n N : Nat} (h29 : E.vars 29 = BitVec.ofNat 64 n) (h21 : (E.vars 21).toNat = N)
    (hN : N < 64) (h : n * 2 ^ N < 2 ^ 64) :
    (hoChunkS.eval E).toNat = n * 2 ^ (hoShiftS.eval E).toNat := by
  have hs : (hoShiftS.eval E).toNat ≤ N := h21 ▸ subz_le E (.var 21) hoLogS
  generalize hy : hoShiftS.eval E = y at hs
  have hb : n * 2 ^ y.toNat < 2 ^ 64 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left n (Nat.pow_le_pow_right (by decide) hs)) h
  have e : hoChunkS.eval E = BitVec.ofNat 64 (n * 2 ^ y.toNat) := by
    show BinOp.apply .shl .W64 (E.vars 29) (hoShiftS.eval E) = _
    rw [h29, hy, ofNat_of_toNat (x := y) rfl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact shl_nat (by omega) hb
  rw [e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb]

/-- **The hand-over's chunk** is not zero: `num_ntts << s`, `s ≤ log_d`, does not overflow. -/
theorem chunk_ne {E : Env} {n N : Nat} (h29 : E.vars 29 = BitVec.ofNat 64 n) (h21 : (E.vars 21).toNat = N)
    (hn : 0 < n) (hN : N < 64) (h : n * 2 ^ N < 2 ^ 64) : (hoChunkS.eval E).toNat ≠ 0 := by
  rw [chunk_toNat h29 h21 hN h]
  exact Nat.pos_iff_ne_zero.mp (Nat.mul_pos hn (Nat.two_pow_pos _))

/-- **`(4T).next_power_of_two()`** as the code computes it (`npo4S`), for a thread count `T` below `2^60`. -/
theorem npo4_eval {E : Env} {perf eff : Nat} (h0 : E.load 5 0 8 = BitVec.ofNat 64 perf)
    (h8 : E.load 5 8 8 = BitVec.ofNat 64 eff) (h1 : 1 ≤ perf + eff) (hT : perf + eff < 2 ^ 60) :
    npo4S.eval E = BitVec.ofNat 64 (4 * (perf + eff)).nextPowerOfTwo := by
  have ht : 4 ≤ (eff + perf) * 2 ^ 2 ∧ (eff + perf) * 2 ^ 2 < 2 ^ 62 := by omega
  generalize htd : (eff + perf) * 2 ^ 2 = t at ht
  have hx : BinOp.apply .shl .W64 (BinOp.apply .add .W64 (E.load 5 8 8) (E.load 5 0 8)) (BitVec.ofNat 64 2) =
      BitVec.ofNat 64 t := by
    rw [h0, h8, add_nat, shl_nat (by decide) (by omega), htd]
  simp only [npo4S, Sym.eval, SBool.eval, hx, ult_nat (a := t) (b := 1) (by omega) (by decide),
    show ¬ t < 1 by omega, decide_false, Bool.not_false, ite_true, add_m1 (a := t) (by omega)]
  have hne : BitVec.ofNat 64 (t - 1) ≠ 0#64 := fun h => by
    have := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
    simp at this
    omega
  have hc := clz_toNat hne
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hc
  have hl : Nat.log2 (t - 1) < 62 := (Nat.log2_lt (by omega)).mpr (by omega)
  have hcl : UnOp.apply .clz .W64 (BitVec.ofNat 64 (t - 1)) = BitVec.ofNat 64 (63 - Nat.log2 (t - 1)) := by
    simp only [UnOp.apply, low_W64, ext_W64]
    apply BitVec.eq_of_toNat_eq
    rw [hc, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 63 - Nat.log2 (t - 1) < 2 ^ 64 by omega)]
  have hs := ProverAsm.Commit.X64.Absorb.shr_apply_toNat (BitVec.ofNat 64 18446744073709551615)
    (c := 63 - Nat.log2 (t - 1)) (by omega)
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : (18446744073709551615 : Nat) < 2 ^ 64),
    ones_shr (by omega)] at hs
  have hp : 2 ^ (Nat.log2 (t - 1) + 1) < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by omega)
  rw [hcl, show BinOp.apply .shr .W64 (BitVec.ofNat 64 18446744073709551615)
      (BitVec.ofNat 64 (63 - Nat.log2 (t - 1))) = BitVec.ofNat 64 (2 ^ (Nat.log2 (t - 1) + 1) - 1) from
      BitVec.eq_of_toNat_eq (by rw [hs, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]),
    add_nat, Nat.sub_add_cancel (Nat.two_pow_pos _)]
  have h4 : 4 * (perf + eff) = t := by
    rw [← htd]
    simp only [Nat.reducePow]
    omega
  rw [h4, ProverAsm.Commit.X64.Keep.npo_log (by omega)]

omit [Kraken.Labels] in
/-- `(4T).next_power_of_two()` for a thread count `T` below `2^60`: positive and below `2^64`. -/
theorem npo4_facts {T : Nat} (h1 : 1 ≤ T) (hT : T < 2 ^ 60) :
    0 < (4 * T).nextPowerOfTwo ∧ (4 * T).nextPowerOfTwo < 2 ^ 64 := by
  rw [ProverAsm.Commit.X64.Keep.npo_log (by omega)]
  have hl : Nat.log2 (4 * T - 1) < 62 := (Nat.log2_lt (by omega)).mpr (by omega)
  exact ⟨Nat.two_pow_pos _, Nat.pow_lt_pow_right (by decide) (by omega)⟩

/-- **`(4T).next_power_of_two()`** is not zero for a thread count `T` below `2^60`. -/
theorem npo4_ne {E : Env} {perf eff : Nat} (h0 : E.load 5 0 8 = BitVec.ofNat 64 perf)
    (h8 : E.load 5 8 8 = BitVec.ofNat 64 eff) (h1 : 1 ≤ perf + eff) (hT : perf + eff < 2 ^ 60) :
    npo4S.eval E ≠ 0#64 := by
  obtain ⟨hp0, hp64⟩ := npo4_facts h1 hT
  rw [npo4_eval h0 h8 h1 hT]
  intro h
  have := congrArg BitVec.toNat h
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hp64] at this
  simp at this
  omega

/-- **The hand-over's rows a task, as a log** (`hoShiftS`, `log_d ∸ bsr((4T).next_power_of_two())`): the plan's
`log_handover_rows` for the thread count `T = perf + eff` below `2^60`. -/
theorem hoShift_toNat {E : Env} {perf eff N : Nat} (h0 : E.load 5 0 8 = BitVec.ofNat 64 perf)
    (h8 : E.load 5 8 8 = BitVec.ofNat 64 eff) (h1 : 1 ≤ perf + eff) (hT : perf + eff < 2 ^ 60)
    (h21 : E.vars 21 = BitVec.ofNat 64 N) (hN : N < 64) :
    (hoShiftS.eval E).toNat = N - min (Nat.log2 (4 * (perf + eff)).nextPowerOfTwo) N := by
  obtain ⟨hp0, hp64⟩ := npo4_facts h1 hT
  generalize hP : (4 * (perf + eff)).nextPowerOfTwo = P at hp0 hp64 ⊢
  have hnpo : npo4S.eval E = BitVec.ofNat 64 P := hP ▸ npo4_eval h0 h8 h1 hT
  have hL64 : Nat.log2 P < 64 := (Nat.log2_lt (by omega)).mpr hp64
  have eL : hoLogS.eval E = BitVec.ofNat 64 (Nat.log2 P) := by
    show (if CmpOp.apply .eq .W64 (npo4S.eval E) (BitVec.ofNat 64 0) = true then npo4S.eval E
      else UnOp.apply .bsr .W64 (npo4S.eval E)) = _
    have hne : ¬ decide (BitVec.ofNat 64 P = BitVec.ofNat 64 0) = true := by
      intro h
      have := congrArg BitVec.toNat (of_decide_eq_true h)
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hp64] at this
      simp at this
      omega
    rw [hnpo, cmp_eq, ite_eq_right hne, ProverAsm.Commit.X64.Keep.bsr_nat hp0 hp64]
  show (if (!CmpOp.apply .ult .W64 (E.vars 21) (hoLogS.eval E)) = true then
    BinOp.apply .sub .W64 (E.vars 21) (hoLogS.eval E) else BitVec.ofNat 64 0).toNat = _
  rw [h21, eL, cmp_ult, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)]
  by_cases hlt : N < Nat.log2 P
  · rw [ite_eq_right (by simp [hlt])]
    simp only [BitVec.toNat_ofNat, Nat.zero_mod]
    omega
  · rw [ite_eq_left (by simp [hlt]), ProverAsm.Commit.X64.Keep.sub_nat (by omega) (by omega), BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega)]
    omega

end

section
variable [Host] {k : Nat} {c : Call} {PM : PMem}

/-- **The domain's rows of `num_ntts` words** are at most `2^62`: the window, `2^log_d` or `2^(log_d - 1)` rows of
`num_ntts` words, does not wrap around. -/
theorem Pre.num_dom (hp : Pre c) : c.a.numNtts * 2 ^ c.a.N ≤ 2 ^ 62 := by
  obtain ⟨-, -, -, -, hwin, -, hs1, hsN, -⟩ := hp.args
  have hnw : c.a.w.toNat + 8 * (c.a.windowRows * c.a.numNtts) ≤ 2 ^ 64 := hwin.2.2.2.2.2.1
  obtain ⟨-, -, -, -, -, -, -, -, -, -, ev, tb, -, -, -, -, -, -, -, hrows, -⟩ := hp.pre
  rcases hrows with he | ⟨he, -⟩
  · rw [he, show 2 ^ c.a.N * c.a.numNtts = c.a.numNtts * 2 ^ c.a.N from Nat.mul_comm _ _] at hnw
    generalize c.a.numNtts * 2 ^ c.a.N = P at *
    omega
  · have e : 2 ^ c.a.N = 2 ^ (c.a.N - 1) * 2 := by
      rw [← Nat.pow_succ]
      congr 1
      omega
    rw [he] at hnw
    rw [e, ← Nat.mul_assoc, Nat.mul_comm c.a.numNtts]
    generalize 2 ^ (c.a.N - 1) * c.a.numNtts = P at *
    omega

/-- **From `c1160`**: the return when the deep pass is deferred, else the hand-over's chunks and
`__tls_get_addr`'s call into `c1231`. -/
theorem Call.s1160 (hk : Placed code k) (hp : Pre c) (hPM : PMOk c PM) (hT : PMTls c PM) {Sr : Nat}
    (htls : TlsGetAddrSpec c.rt Sr (c.sc.tbs 0)) (hplt : PltJmp "__tls_get_addr") (hSr : Sr ≤ c.S - fsz) :
    c.From k PM c1160 (fun s ↦ c.Lands k PM c1231 s ∨ c.Ret1160 k PM s) := by
  intro g st hA
  change At2 k c.m0 fsz c.Out (c.heap 1160) c1160 (fact c PM 1160) g st at hA
  have hb := hA.p.1.2
  have hB := hb.b0
  have hn0 := hp.num_pos
  have hdom := hp.num_dom
  obtain ⟨-, -, -, -, hwin, -, hs1, hsN, hN63, -⟩ := hp.args
  -- the divisions' results, as ghosts `70` to `73`
  let E0 := c1160.envAt k g st.data
  let L : BitVec 64 := (Sym.load 1 8 8).eval E0
  let Ch : BitVec 64 := hoChunkS.eval E0
  let g1 := setG (setG (setG (setG g 70 (udivW .W32 L Ch)) 71 (umodW .W32 L Ch)) 72 (udivW .W64 L Ch)) 73
    (umodW .W64 L Ch)
  have hr : ∀ j, 41 ≤ j → ∀ p ∈ c1160.rs, p.1 ≠ j := fun j hj p hp => by
    have : ∀ p ∈ c1160.rs, p.1 < 20 := by decide
    have := this p hp
    omega
  obtain ⟨f70, f71, f72, f73⟩ := c1160_free
  have hA1 : At2 k c.m0 fsz c.Out (c.heap 1160) c1160 (fact c PM 1160) g1 st :=
    Call.upd hPM (Call.upd hPM (Call.upd hPM (Call.upd hPM hA (by decide) (hr 70 (by decide)) f70)
      (by decide) (hr 71 (by decide)) f71) (by decide) (hr 72 (by decide)) f72) (by decide) (hr 73 (by decide)) f73
  have eE : c1160.envAt k g1 st.data = { E0 with vars := g1 } := by
    simp only [g1]
    rw [envAt_setG (hr 73 (by decide)), envAt_setG (hr 72 (by decide)), envAt_setG (hr 71 (by decide)),
      envAt_setG (hr 70 (by decide))]
  let E := c1160.envAt k g1 st.data
  have eg : ∀ j, j < 70 → g1 j = g j := fun j hj => by
    simp only [g1]
    rw [setG_ne (by omega), setG_ne (by omega), setG_ne (by omega), setG_ne (by omega)]
  -- the chunk reads none of `70` to `73`
  have eCh : hoChunkS.eval E = Ch := by
    show hoChunkS.eval (c1160.envAt k g1 st.data) = _
    rw [eE]
    simp only [Ch, hoChunkS, hoShiftS, hoLogS, npo4S, Sym.eval, SBool.eval]
    simp only [show g1 21 = g 21 from eg 21 (by decide), show g1 29 = g 29 from eg 29 (by decide)]
    rfl
  have hCh : Ch.toNat ≠ 0 := by
    rw [← eCh]
    refine chunk_ne (n := c.a.numNtts) (N := c.a.N) ?_ ?_ hn0 (by omega) (by omega)
    · show g1 29 = _
      rw [eg 29 (by decide)]
      exact ofNat_of_toNat hB.num
    · show (g1 21).toNat = _
      rw [eg 21 (by decide)]
      exact hB.logd
  have hL : E.load 1 8 8 = L := by
    show (Sym.load 1 8 8).eval (c1160.envAt k g1 st.data) = _
    rw [eE]
    rfl
  -- `TOPOLOGY`'s thread count: `(4T).next_power_of_two()` does not overflow
  obtain ⟨perf, eff, hw0, hw8, -, hTpe, hT1⟩ := hp.topo
  have hl5 : c1160.labels.lookup topologyLabel = some 5 := rfl
  have hAp : Plain c1160 := ⟨rfl, rfl, fun q hq => List.mem_singleton.mp hq⟩
  have t0 := Call.topo_load hp hA1 hAp hl5 (o := 0) (by decide)
    (by rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact hw0)
  have t8 := Call.topo_load hp hA1 hAp hl5 (o := 8) (by decide) hw8
  have hTl := hp.T_lt
  have hnpo : npo4S.eval E ≠ 0#64 := npo4_ne t0 t8 (by omega) (by omega)
  -- the stops
  have s1569 : SBool.eval E (.cmp .eq .W64 npo4S (.lit 0)) = true → False := fun h0 => by
    simp only [SBool.eval, cmp_eq, decide_eq_true_eq] at h0
    exact hnpo h0
  have s1559 : SBool.eval E (.cmp .eq .W64 (.bin .and .W64 hoChunkS hoChunkS) (.lit 0)) = true → False :=
    fun h0 => by
      simp only [SBool.eval, Sym.eval, ProverAsm.Commit.X64.Absorb.and_self_apply, cmp_eq, decide_eq_true_eq,
        eCh] at h0
      exact hCh (by rw [h0]; rfl)
  -- `__tls_get_addr`'s call into `c1231`
  have callLeaf : ∀ {S : SState} {s1 : MachineState},
      Match E S s1.data → Stop.Ok E k s1 (.call "__tls_get_addr@PLT" 1231) →
      callOk2 (hoσ S) [(.rax, 30)] [] c1160 c1231 7 S limF [] [] = true →
      S.reg .rdi = some (.label inTaskTlsIndexLabel) → S.reg .rsp = some (.ptr 0 0) → (hoσ S).tail = hoJobS →
      c.plan.fusesRows = false →
      ((regV S .r14).eval E).toNat = c.a.windowRows / 2 ^ (hoShiftS.eval E).toNat →
      Eventually (step1 Host.exe) (fun s => AtStop s ∨ c.Lands k PM c1231 s ∨ c.Ret1160 k PM s) s1 := by
    intro S s1 hm hpc hok hrdi hrsp hS hnf h31
    refine Eventually.mono (Call.tlsLeaf (A := c1160) (B := c1231) (i := 1160) (j := 1231) (g := g1) (st := st)
      (S := S) (σ := hoσ S) hp hPM hT htls hplt hSr ⟨rfl, rfl, rfl, rfl⟩ baseT_like rfl
      (by decide) (fun _ _ _ h => h) hA1 hm hpc (fun q hq => .inl (List.mem_singleton.mp hq)) (by decide) hok rfl hrdi hrsp
      ?_) fun _ h => h.imp_right .inl
    intro g' d glow g30 gσ hdf _
    have glow2 : ∀ j, j < 30 → g' j = g j := fun j hj => (glow j hj).trans (eg j (by omega))
    have g40 : g' 40 = g 40 := (gσ 40 (by decide)).trans (eg 40 (by decide))
    have g41 : g' 41 = g 41 := (gσ 41 (by decide)).trans (eg 41 (by decide))
    -- the hand-over's job's words (`hoJobS`)
    have eσ : hoσ S = (31, regV S .r14) :: hoJobS := by rw [← hS]; rfl
    have gj : ∀ n, n ≠ 30 → g' n = (sv ((31, regV S .r14) :: hoJobS) n).eval E := fun n hn ↦ by
      rw [gσ n hn, eσ]
    have hb40 := hb.g40 (by decide)
    have hHo : c.HoAt g' := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, hnf, ?_, g30⟩
      · rw [gj 140 (by decide)]
        show E.load 1 0 8 = _
        rw [Call.win_load hp hA1 hAp rfl (o := 0) (by decide)
          (by rw [show ProverAsm.Statement.Commit.off c.a.win 0 = c.a.win from BitVec.add_zero _]; exact hwin.1)]
        exact (ofNat_of_toNat rfl).symm
      · rw [gj 141 (by decide), gj 146 (by decide)]
        exact chunk_toNat (n := c.a.numNtts) (N := c.a.N) (by show g1 29 = _; rw [eg 29 (by decide)]; exact ofNat_of_toNat hB.num)
          (by show (g1 21).toNat = _; rw [eg 21 (by decide)]; exact hB.logd) (by omega) (by omega)
      · rw [gj 142 (by decide)]
        show (E.load 1 8 8).toNat = _
        rw [Call.win_load hp hA1 hAp rfl (o := 8) (by decide) hwin.2.1, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hwin.2.1.1]
      · rw [gj 143 (by decide)]
        show g1 9 = _
        rw [eg 9 (by decide)]
        exact (hA.fixed.regs .r9).trans hp.sink.1
      · rw [gj 144 (by decide)]
        show g1 41 = _
        rw [eg 41 (by decide)]
        exact hb40.2
      · rw [gj 145 (by decide)]
        show (E.load 1 24 8).toNat = _
        rw [Call.win_load hp hA1 hAp rfl (o := 24) (by decide) hwin.2.2.2.1, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hwin.2.2.2.1.1]
      · rw [gj 146 (by decide)]
        show (hoShiftS.eval E).toNat = _
        rw [hoShift_toNat t0 t8 (by omega) (by omega)
          (by show g1 21 = _; rw [eg 21 (by decide)]; exact ofNat_of_toNat hB.logd) (by omega), ← hTpe]
        rfl
      · rw [gj 31 (by decide), gj 146 (by decide)]
        exact h31
    exact ⟨by decide, ⟨hdf, by rw [glow2 21 (by decide)]; exact hB.logd, by rw [glow2 29 (by decide)]; exact hB.num⟩,
      fun _ => by rw [glow2 22 (by decide)]; exact hb.g22 (by decide),
      fun _ => by rw [glow2 23 (by decide)]; exact hb.g23 (by decide),
      fun h => absurd h (by decide),
      fun _ => by rw [glow2 25 (by decide)]; exact hb.g25 (by decide),
      fun _ => by rw [glow2 26 (by decide)]; exact hb.g26 (by decide),
      fun _ => by rw [glow2 27 (by decide)]; exact hb.g27 (by decide),
      fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide),
      fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide),
      fun _ => ⟨by rw [g40]; exact hb40.1, by rw [g41]; exact hb40.2⟩, fun _ h => absurd h (by decide),
      fun h => absurd h (by decide), fun h => absurd h (by decide),
      ⟨fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide), fun _ => hHo,
        fun h => absurd h (by decide)⟩,
      SrcF.none (by decide)⟩
  -- the divisions
  obtain ⟨rdx0, rax0, rcx0⟩ := w1160_div
  have v70 : E.vars 70 = udivW .W32 L Ch := by
    show g1 70 = _
    simp only [g1]
    rw [setG_ne (by decide), setG_ne (by decide), setG_ne (by decide), setG_eq]
  have v71 : E.vars 71 = umodW .W32 L Ch := by
    show g1 71 = _
    simp only [g1]
    rw [setG_ne (by decide), setG_ne (by decide), setG_eq]
  have v72 : E.vars 72 = udivW .W64 L Ch := by
    show g1 72 = _
    simp only [g1]
    rw [setG_ne (by decide), setG_eq]
  have v73 : E.vars 73 = umodW .W64 L Ch := by
    show g1 73 = _
    simp only [g1]
    rw [setG_eq]
  -- the hand-over runs only when the plan does not fuse rows (`deep_start` zero or not below `log_d`)
  have v21 : E.vars 21 = BitVec.ofNat 64 c.a.N := by
    show g1 21 = _
    rw [eg 21 (by decide)]
    exact ofNat_of_toNat hB.logd
  have v26 : E.vars 26 = BitVec.ofNat 64 c.plan.deepStart := by
    show g1 26 = _
    rw [eg 26 (by decide)]
    exact ofNat_of_toNat (hb.g26 (by decide))
  have hds : c.plan.deepStart ≤ c.a.N := ProverAsm.Model.Ntt.Plan.deepStart_le c.T c.a.N c.a.numNtts c.a.start hsN
  have nf : (c.plan.deepStart = 0 ∨ ¬ c.plan.deepStart < c.a.N) → c.plan.fusesRows = false := fun h ↦ by
    cases hf : c.plan.fusesRows
    · rfl
    · have := (Call.fuses_iff (c := c)).mp hf
      omega
  have nfA : SBool.eval E (.cmp .eq .W64 (.bin .and .W64 (.var 26) (.var 26)) (.lit 0)) = true →
      c.plan.fusesRows = false := fun h ↦ nf (.inl (by
    have hz := nz26_eval (env := E) v26 (by omega)
    have h' : SBool.eval E nz26B = false := by
      show (!SBool.eval E (.cmp .eq .W64 (.bin .and .W64 (.var 26) (.var 26)) (.lit 0))) = false
      rw [h]
      rfl
    rw [hz] at h'
    simp only [decide_eq_false_iff_not, Nat.not_lt] at h'
    omega))
  have nfB : SBool.eval E lt26B = false → c.plan.fusesRows = false := fun h ↦ nf (.inr (by
    rw [lt26_eval v21 v26 (by omega) (by omega)] at h
    simpa using h))
  -- the window's length and the chunk: `held` rows of `num_ntts` words, `num_ntts · 2^log_rows` words
  have hLv : L.toNat = c.a.windowRows * c.a.numNtts := by
    rw [← hL, Call.win_load hp hA1 hAp rfl (o := 8) (by decide) hwin.2.1, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hwin.2.1.1]
  have hCv : Ch.toNat = c.a.numNtts * 2 ^ (hoShiftS.eval E).toNat := by
    rw [← eCh]
    exact chunk_toNat (n := c.a.numNtts) (N := c.a.N) (by show g1 29 = _; rw [eg 29 (by decide)]; exact ofNat_of_toNat hB.num)
      (by rw [v21, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)) (by omega) (by omega)
  have hsh : (hoShiftS.eval E).toNat ≤ c.a.N := by
    have := subz_le E (.var 21) hoLogS
    rwa [show ((Sym.var 21).eval E).toNat = c.a.N by
      show (E.vars 21).toNat = _; rw [v21, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)] at this
  -- not fusing rows, the window is the domain, `2^log_d` rows: the division is exact
  have hquot : c.plan.fusesRows = false → L.toNat / Ch.toNat = c.a.windowRows / 2 ^ (hoShiftS.eval E).toNat ∧
      L.toNat % Ch.toNat = 0 := fun hnf ↦ by
    have hw : c.a.windowRows = 2 ^ c.a.N := by
      obtain ⟨-, -, -, -, -, -, -, -, -, -, ev, tb, -, -, -, -, -, -, -, hrows, -⟩ := hp.pre
      rcases hrows with he | ⟨he, -⟩
      · exact he
      · have hlt : c.a.windowRows < 2 ^ c.a.N := by
          rw [he]
          exact Nat.pow_lt_pow_right (by decide) (by omega)
        rw [hp.fuses_of_half hlt] at hnf
        cases hnf
    generalize (hoShiftS.eval E).toNat = sh at hCv hsh ⊢
    obtain ⟨t, ht⟩ : 2 ^ sh ∣ c.a.windowRows := by rw [hw]; exact Nat.pow_dvd_pow 2 hsh
    rw [hLv, hCv, ht, Nat.mul_div_cancel_left _ (Nat.two_pow_pos _)]
    have e : 2 ^ sh * t * c.a.numNtts = t * (c.a.numNtts * 2 ^ sh) := by ring
    rw [e, Nat.mul_div_cancel _ (Nat.mul_pos hn0 (Nat.two_pow_pos _)), Nat.mul_mod_left]
    exact ⟨rfl, rfl⟩
  have hdivl : ∀ {s : MachineState}, Match E w1160.S2 s.data → s.pc = Host.addrOf (k + 1218) →
      SBool.eval E (.cmp .eq .W64 (.bin .shr .W64 (.bin .or .W64 (.load 1 8 8) hoChunkS) (.lit 32)) (.lit 0)) =
        true → c.plan.fusesRows = false →
      Eventually (step1 Host.exe) (fun s => AtStop s ∨ c.Lands k PM c1231 s ∨ c.Ret1160 k PM s) s := by
    intro s hm hpc h0 hnf
    simp only [SBool.eval, Sym.eval, cmp_eq, decide_eq_true_eq, BinOp.apply, low_W64, ext_W64] at h0
    rw [show shiftCount .W64 32#64 = 32 by decide] at h0
    have h32 : (hoChunkS.eval E).toNat < 2 ^ 32 := lt32_of_or h0
    have hL32 : L.toNat < 2 ^ 32 := by
      rw [← hL]
      exact lt32_of_or (L := hoChunkS.eval E) (n := E.load 1 8 8) (by rw [BitVec.or_comm]; exact h0)
    have hC32 : Ch.toNat < 2 ^ 32 := eCh ▸ h32
    -- R14, the task count
    have h31 : ((regV w1219.S0 .r14).eval E).toNat = c.a.windowRows / 2 ^ (hoShiftS.eval E).toNat := by
      obtain ⟨hdq, hdr⟩ := hquot hnf
      have hq32 : c.a.windowRows / 2 ^ (hoShiftS.eval E).toNat < 2 ^ 32 :=
        lt_of_le_of_lt (hdq ▸ Nat.div_le_self _ _) hL32
      have e70 : udivW .W32 L Ch = BitVec.ofNat 64 (c.a.windowRows / 2 ^ (hoShiftS.eval E).toNat) := by
        unfold udivW
        rw [toNat_low, toNat_low, show Width.W32.bits = 32 from rfl, Nat.mod_eq_of_lt hL32, Nat.mod_eq_of_lt hC32,
          hdq]
      have e71 : umodW .W32 L Ch = BitVec.ofNat 64 0 := by
        unfold umodW
        rw [toNat_low, toNat_low, show Width.W32.bits = 32 from rfl, Nat.mod_eq_of_lt hL32, Nat.mod_eq_of_lt hC32,
          hdr]
      rw [r14_1231.1]
      show ((r14S (.un .trunc .W32 (.var 70)) (.var 71)).eval E).toNat = _
      simp only [r14S, Sym.eval, SBool.eval, v70, v71, e70, e71]
      rw [show UnOp.apply .trunc .W32 (BitVec.ofNat 64 (c.a.windowRows / 2 ^ (hoShiftS.eval E).toNat)) =
          BitVec.ofNat 64 (c.a.windowRows / 2 ^ (hoShiftS.eval E).toNat) from
          ext_low_W32 (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hq32),
        show CmpOp.apply .ult .W64 (BitVec.ofNat 64 0) (BitVec.ofNat 64 1) = true from rfl]
      simp only [↓reduceIte]
      rw [r14_nat, BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (by omega)
    obtain ⟨d, pc⟩ := s
    change pc = Host.addrOf (k + 1218) at hpc
    subst hpc
    have hrax : d.regs.get64 .rax = L := (hm.regs .rax _ rax0).trans hL
    have hrcx : d.regs.get64 .rcx = Ch := (hm.regs .rcx _ rcx0).trans eCh
    refine Eventually.bind (step_div (Or.inl rfl) (i := 70) (j := 71) (placed_infix hk code_div1160.1) hm
      (by rw [hm.regs .rdx _ rdx0]; rfl)
      (by
        rw [hrcx]
        refine low32_of_lt (fun h => hCh (by rw [h]; rfl)) (by rw [← eCh]; exact h32))
      (by
        rw [hrax, hrcx]
        show g1 70 = _
        simp only [g1]
        rw [setG_ne (by decide), setG_ne (by decide), setG_ne (by decide), setG_eq])
      (by
        rw [hrax, hrcx]
        show g1 71 = _
        simp only [g1]
        rw [setG_ne (by decide), setG_ne (by decide), setG_eq])) fun s' ⟨hps, hms⟩ => ?_
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, r1219, s1219, -⟩ := tls_regs
    exact walk_then hk w1219 hA1.wf ⟨rfl, trivial⟩ (by rw [hps]) hms
      ⟨fun s ⟨hm', _, hpc'⟩ => callLeaf hm' hpc' w1219_0 r1219 s1219 hoσ_job.1 hnf h31, trivial⟩
  have hdivq : ∀ {s : MachineState}, Match E w1160.S2 s.data → s.pc = Host.addrOf (k + 1213) →
      c.plan.fusesRows = false →
      Eventually (step1 Host.exe) (fun s => AtStop s ∨ c.Lands k PM c1231 s ∨ c.Ret1160 k PM s) s := by
    intro s hm hpc hnf
    -- R14, the task count
    have h31 : ((regV w1214.S0 .r14).eval E).toNat = c.a.windowRows / 2 ^ (hoShiftS.eval E).toNat := by
      obtain ⟨hdq, hdr⟩ := hquot hnf
      have hq64 : c.a.windowRows / 2 ^ (hoShiftS.eval E).toNat < 2 ^ 64 :=
        lt_of_le_of_lt (hdq ▸ Nat.div_le_self _ _) L.isLt
      have e72 : udivW .W64 L Ch = BitVec.ofNat 64 (c.a.windowRows / 2 ^ (hoShiftS.eval E).toNat) := by
        unfold udivW
        rw [low_W64, low_W64, hdq]
      have e73 : umodW .W64 L Ch = BitVec.ofNat 64 0 := by
        unfold umodW
        rw [low_W64, low_W64, hdr]
      rw [r14_1231.2]
      show ((r14S (.var 72) (.var 73)).eval E).toNat = _
      simp only [r14S, Sym.eval, SBool.eval, v72, v73, e72, e73]
      rw [show CmpOp.apply .ult .W64 (BitVec.ofNat 64 0) (BitVec.ofNat 64 1) = true from rfl]
      simp only [↓reduceIte]
      rw [r14_nat, BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt hq64
    obtain ⟨d, pc⟩ := s
    change pc = Host.addrOf (k + 1213) at hpc
    subst hpc
    have hrax : d.regs.get64 .rax = L := (hm.regs .rax _ rax0).trans hL
    have hrcx : d.regs.get64 .rcx = Ch := (hm.regs .rcx _ rcx0).trans eCh
    refine Eventually.bind (step_div (Or.inr rfl) (i := 72) (j := 73) (placed_infix hk code_div1160.2) hm
      (by rw [hm.regs .rdx _ rdx0]; rfl)
      (by rw [hrcx, low_W64]; exact fun h => hCh (by rw [h]; rfl))
      (by
        rw [hrax, hrcx]
        show g1 72 = _
        simp only [g1]
        rw [setG_ne (by decide), setG_eq])
      (by
        rw [hrax, hrcx]
        show g1 73 = _
        simp only [g1]
        rw [setG_eq])) fun s' ⟨hps, hms⟩ => ?_
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, r1214, s1214⟩ := tls_regs
    exact walk_then hk w1214 hA1.wf ⟨rfl, trivial⟩ (by rw [hps]) hms
      ⟨fun s ⟨hm', _, hpc'⟩ => callLeaf hm' hpc' w1214_0 r1214 s1214 hoσ_job.2 hnf h31, trivial⟩
  refine At2.walk (cuts := cuts) (jt := jt) hk hA1 w1160_leaves
    ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
    ⟨fun s ⟨_, hc, _⟩ => (s1569 hc.1).elim, fun s ⟨_, hc, _⟩ => (s1559 hc.1).elim,
      fun s ⟨hm, hc, hpc⟩ => hdivl hm hpc hc.1 (nfA hc.2.2.2.1),
      fun s ⟨hm, hc, hpc⟩ => hdivq hm hpc (nfA hc.2.2.2.1),
      fun s ⟨hm, hc, hpc⟩ => .done _ (.inr (.inr ⟨g1, st, hA1, hm, hc, hpc⟩)),
      fun s ⟨_, hc, _⟩ => (s1569 hc.1).elim, fun s ⟨_, hc, _⟩ => (s1559 hc.1).elim,
      fun s ⟨hm, hc, hpc⟩ => hdivl hm hpc hc.1 (nfB hc.2.2.2.1),
      fun s ⟨hm, hc, hpc⟩ => hdivq hm hpc (nfB hc.2.2.2.1), trivial⟩

end

end

end ProverX64V3Clmul.Ntt.Transform
