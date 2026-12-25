module

public import ProverX64V3Clmul.Ntt.Transform.Tp1160

/-!
# From `c842` to the deep pass (`c1022`), `with_message` (`c926`) or `c1160`

`Call.s842`: with no deep pass (`log_d ≤ deep_start`), the edge to `c1160`; else the deep pass's setup, the
window's length divided by its chunk, then the call of `__tls_get_addr` (`Call.tlsLeaf`) into `c1022`, the defer
flag (ghost `40`) the plan's. The source's new tag at `c842` is `0` (`BaseAt.t842`), so the branch to
`with_message` (`c926`, the tag `2`) does not run. No panic on the way runs (decision 14(c)):

| site | panic | why it does not run |
| --- | --- | --- |
| 1538 | `num_threads().next_power_of_two()` overflows | the thread count is below `2^60` (`Pre.T_lt`) |
| 1559 | the chunk, `num_ntts << max(min(a, max_g), log_d - deep_start)`, is zero | the shift is at most `log_d` (`a` is `log_d` or `log_d - par_log`), and `num_ntts · 2^log_d ≤ 2^62` (`Pre.num_dom`) |
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverX64V3Clmul.Ntt.AdditiveNttF64Transform
open ProverAsm.Commit.X64.Keep (sub_nat)
open ProverAsm.Model.Ntt (parLog)

set_option Elab.async false

@[expose] public section

/-! ## The task count -/

/-- **A plan that rebuilds from the lanes has `log_task < log_d`.** `RebuildsFromLanes` gives
`start < deep_start`. With `par_log > 0`, both arms of `log_task` are below `log_d`. With `par_log = 0`, a fit of
`log_d` or more would make `deep_start = start`; so `max_g < log_d`. -/
theorem logTask_lt_of_rebuilds {T N numNtts start : Nat} (h : RebuildsFromLanes T N numNtts start) :
    (ProverAsm.Model.Ntt.Plan.new T N numNtts start).logTask T < N := by
  have hr := (ProverAsm.Contract.Commit.BlockLog.rebuildsFromLanes_iff T N numNtts start).2 h
  have hreads : (ProverAsm.Model.Ntt.Plan.new T N numNtts start).readsLanes = true := by
    simp only [ProverAsm.Model.Ntt.Plan.rebuildsFromLanes, Bool.and_eq_true] at hr
    exact hr.1
  have hsd := ProverAsm.Model.Ntt.Plan.start_lt_of_readsLanes hreads
  have e1 : (ProverAsm.Model.Ntt.Plan.new T N numNtts start).start = start := rfl
  have e2 : (ProverAsm.Model.Ntt.Plan.new T N numNtts start).logD = N := rfl
  have e3 : (ProverAsm.Model.Ntt.Plan.new T N numNtts start).deepStart =
      ProverAsm.Model.Ntt.deepStart T N numNtts start := rfl
  have e4 : (ProverAsm.Model.Ntt.Plan.new T N numNtts start).maxG =
      ProverAsm.Model.Ntt.fit ProverAsm.Model.Ntt.l2Words numNtts := rfl
  rw [e1, e3] at hsd
  unfold ProverAsm.Model.Ntt.Plan.logTask ProverAsm.Model.Ntt.Plan.logSub
  rw [e2, e3, e4]
  unfold ProverAsm.Model.Ntt.deepStart at hsd ⊢
  unfold ProverAsm.Model.Ntt.parLog at hsd ⊢
  dsimp only at hsd ⊢
  split_ifs at hsd ⊢ <;> omega

/-- R14 at the calls into `c1022`: the task count from the division's quotient and remainder (`r14S`), as at the
calls into `c1231` (`r14_1231`). -/
theorem r14_1022 : regV w1010a.S0 .r14 = r14S (.un .trunc .W32 (.var 70)) (.var 71) ∧
    regV w975a.S0 .r14 = r14S (.var 72) (.var 73) ∧
    regV w1010b.S0 .r14 = r14S (.un .trunc .W32 (.var 74)) (.var 75) ∧
    regV w975b.S0 .r14 = r14S (.var 76) (.var 77) := by
  decide +kernel

/-! ## The chunk's shift -/

/-- `a + (2^64 - 8)`, from `a ≥ 8`, is `a - 8`. -/
theorem add_m8 {a : Nat} (h8 : 8 ≤ a) :
    BinOp.apply .add .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 18446744073709551608) = BitVec.ofNat 64 (a - 8) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [show BitVec.ofNat 64 18446744073709551608 = -BitVec.ofNat 64 8 by decide, ← BitVec.sub_eq_add_neg,
    BitVec.ofNat_sub_ofNat_of_le _ _ (by decide) h8]

/-- `a << s` of a positive `a` that does not overflow is not zero. -/
theorem shl_ne {x y : BitVec 64} {n s N : Nat} (hx : x = BitVec.ofNat 64 n) (hy : y = BitVec.ofNat 64 s)
    (hs : s ≤ N) (hn : 0 < n) (hN : N < 64) (h : n * 2 ^ N < 2 ^ 64) : (BinOp.apply .shl .W64 x y).toNat ≠ 0 := by
  have hb : n * 2 ^ s < 2 ^ 64 := lt_of_le_of_lt (Nat.mul_le_mul_left n (Nat.pow_le_pow_right (by decide) hs)) h
  rw [hx, hy, shl_nat (by omega) hb, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb]
  exact Nat.pos_iff_ne_zero.mp (Nat.mul_pos hn (Nat.two_pow_pos _))

section
variable [Kraken.Labels] (E : Env)

/-- An `ite` of two values at most `N`. -/
theorem ite_le (b : SBool) (x y : Sym) {N : Nat} (hx : (x.eval E).toNat ≤ N) (hy : (y.eval E).toNat ≤ N) :
    ((Sym.ite b x y).eval E).toNat ≤ N := by
  show (if b.eval E = true then x.eval E else y.eval E).toNat ≤ N
  split <;> assumption

/-- `min(a, max_g)` is at most `a`. -/
theorem dkMin_le (a : Sym) : ((dkMinS a).eval E).toNat ≤ (a.eval E).toNat := by
  show (if (!CmpOp.apply .ult .W64 (a.eval E) (E.vars 27)) = true then E.vars 27 else a.eval E).toNat ≤ _
  rw [cmp_ult]
  split
  · next h =>
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_lt] at h
    exact h
  · exact le_refl _

/-- `par_log`, `min(log_d - 8, tzcnt(npo))`, is at most `log_d - 8`. -/
theorem par_le : (parS.eval E).toNat ≤ (n8S.eval E).toNat := by
  show (if CmpOp.apply .ult .W64 (n8S.eval E) ((Sym.un .ctz .W64 npoS).eval E) = true then n8S.eval E
    else (Sym.un .ctz .W64 npoS).eval E).toNat ≤ _
  rw [cmp_ult]
  split
  · exact le_refl _
  · next h =>
    simp only [decide_eq_true_eq, Nat.not_lt] at h
    exact h

/-- **The deep pass's shift**, `max(min(a, max_g), log_d - deep_start)` masked to `6` bits: that value, at most
`log_d`, given `a` and `deep_start` at most `log_d`. -/
theorem dkShift_eq (a : Sym) {N D : Nat} (h21 : E.vars 21 = BitVec.ofNat 64 N) (h26 : E.vars 26 = BitVec.ofNat 64 D)
    (hD : D ≤ N) (hN : N < 64) (ha : (a.eval E).toNat ≤ N) :
    ∃ m ≤ N, (Sym.bin .and .W32 (.un .trunc .W32 (dkMaxS a)) (.lit 63)).eval E = BitVec.ofNat 64 m := by
  have hB : ((Sym.bin .sub .W64 (.var 21) (.var 26)).eval E).toNat ≤ N := by
    show (BinOp.apply .sub .W64 (E.vars 21) (E.vars 26)).toNat ≤ N
    rw [h21, h26, sub_nat hD (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  have hM : ((dkMaxS a).eval E).toNat ≤ N := ite_le E _ _ _ hB (le_trans (dkMin_le E a) ha)
  generalize hm : (dkMaxS a).eval E = M at hM
  refine ⟨M.toNat, hM, ?_⟩
  show BinOp.apply .and .W32 (UnOp.apply .trunc .W32 ((dkMaxS a).eval E)) (BitVec.ofNat 64 63) = _
  rw [hm]
  conv_lhs => rw [ofNat_of_toNat (x := M) rfl]
  rw [show UnOp.apply .trunc .W32 (BitVec.ofNat 64 M.toNat) = BitVec.ofNat 64 M.toNat from
    ext_low_W32 (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)]
  exact and63_table _ (by omega)

/-- **The deep pass's shift's value** (`dkShiftS a`): the layers a task, at most `log_d`, given `a` and `deep_start`
at most `log_d`. -/
theorem dkShift_val (a : Sym) {N D : Nat} (h21 : E.vars 21 = BitVec.ofNat 64 N)
    (h26 : E.vars 26 = BitVec.ofNat 64 D) (hD : D ≤ N) (hN : N < 64) (ha : (a.eval E).toNat ≤ N) :
    ((dkMaxS a).eval E).toNat ≤ N ∧ (dkShiftS a).eval E = BitVec.ofNat 64 ((dkMaxS a).eval E).toNat := by
  have hB : ((Sym.bin .sub .W64 (.var 21) (.var 26)).eval E).toNat ≤ N := by
    show (BinOp.apply .sub .W64 (E.vars 21) (E.vars 26)).toNat ≤ N
    rw [h21, h26, sub_nat hD (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  have hM : ((dkMaxS a).eval E).toNat ≤ N := ite_le E _ _ _ hB (le_trans (dkMin_le E a) ha)
  refine ⟨hM, ?_⟩
  generalize hm : (dkMaxS a).eval E = M at hM
  show BinOp.apply .and .W32 (UnOp.apply .trunc .W32 ((dkMaxS a).eval E)) (BitVec.ofNat 64 63) = _
  rw [hm]
  conv_lhs => rw [ofNat_of_toNat (x := M) rfl]
  rw [show UnOp.apply .trunc .W32 (BitVec.ofNat 64 M.toNat) = BitVec.ofNat 64 M.toNat from
    ext_low_W32 (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)]
  exact and63_table _ (by omega)

/-- **The deep pass's layers a task** (`dkMaxS a`): `max(log_d - deep_start, min(max_g, a))`. -/
theorem dkMax_toNat (a : Sym) {N D G A : Nat} (h21 : E.vars 21 = BitVec.ofNat 64 N)
    (h26 : E.vars 26 = BitVec.ofNat 64 D) (h27 : (E.vars 27).toNat = G) (hD : D ≤ N) (hN : N < 64)
    (ha : (a.eval E).toNat = A) : ((dkMaxS a).eval E).toNat = max (N - D) (min G A) := by
  have hmin : ((dkMinS a).eval E).toNat = min G A := by
    show (if (!CmpOp.apply .ult .W64 (a.eval E) (E.vars 27)) = true then E.vars 27 else a.eval E).toNat = _
    rw [cmp_ult, ha, h27]
    by_cases h : A < G
    · rw [ite_eq_right (by simp [h]), ha]
      omega
    · rw [ite_eq_left (by simp [h]), h27]
      omega
  have hsub : ((Sym.bin .sub .W64 (.var 21) (.var 26)).eval E).toNat = N - D := by
    show (BinOp.apply .sub .W64 (E.vars 21) (E.vars 26)).toNat = _
    rw [h21, h26, sub_nat hD (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  show (if (CmpOp.apply .ult .W64 ((dkMinS a).eval E) ((Sym.bin .sub .W64 (.var 21) (.var 26)).eval E) ||
      CmpOp.apply .eq .W64 ((dkMinS a).eval E) ((Sym.bin .sub .W64 (.var 21) (.var 26)).eval E)) = true then
    (Sym.bin .sub .W64 (.var 21) (.var 26)).eval E else (dkMinS a).eval E).toNat = _
  generalize (dkMinS a).eval E = m at hmin ⊢
  generalize (Sym.bin .sub .W64 (.var 21) (.var 26)).eval E = s at hsub ⊢
  rw [cmp_ult, cmp_eq]
  by_cases h1 : min G A ≤ N - D
  · have hc : (decide (m.toNat < s.toNat) || decide (m = s)) = true := by
      rcases Nat.lt_or_ge (min G A) (N - D) with h | h
      · simp [hmin, hsub, h]
      · have e : m = s := BitVec.eq_of_toNat_eq (by omega)
        simp [e]
    rw [ite_eq_left hc, hsub]
    omega
  · have hc : ¬ (decide (m.toNat < s.toNat) || decide (m = s)) = true := by
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or]
      exact ⟨by omega, fun e ↦ by rw [e] at hmin; omega⟩
    rw [ite_eq_right hc, hmin]
    omega

/-- **The sink's environment the deep pass's job holds** (`dkSinkS`): the sink's environment (ghost `9`) when
`0 < deep_start < log_d`, else `0`. -/
theorem dkSink_eval {N D : Nat} (h21 : E.vars 21 = BitVec.ofNat 64 N) (h26 : E.vars 26 = BitVec.ofNat 64 D)
    (hN : N < 2 ^ 64) (hD : D < 2 ^ 64) :
    dkSinkS.eval E = if 0 < D ∧ D < N then E.vars 9 else 0#64 := by
  have hx := set_low (env := E) (x := .reg .rcx) (b := nz26B)
  have hy := set_low (env := E) (x := .reg .rax) (b := lt26B)
  rw [nz26_eval h26 hD] at hx
  rw [lt26_eval h21 h26 hN hD] at hy
  show (if (!CmpOp.apply .eq .W8 (BinOp.apply .and .W8 ((setS (.reg .rcx) nz26B).eval E)
      ((setS (.reg .rax) lt26B).eval E)) (BitVec.ofNat 64 0)) = true then E.vars 9 else BitVec.ofNat 64 0) = _
  simp only [CmpOp.apply, BinOp.apply, low_ext, hx, hy]
  by_cases h0 : 0 < D <;> by_cases h1 : D < N <;> simp [h0, h1, low]

omit [Kraken.Labels] in
/-- A word truncated to its low byte, as a number: its value modulo `256`. -/
theorem trunc8_toNat (x : BitVec 64) : (UnOp.apply .trunc .W8 x).toNat = x.toNat % 256 := by
  simp [UnOp.apply, ext, low, BitVec.toNat_setWidth]
  omega

/-- **The deep pass's chunk** is not zero. -/
theorem dkChunk_ne (a : Sym) {n N D : Nat} (h29 : E.vars 29 = BitVec.ofNat 64 n)
    (h21 : E.vars 21 = BitVec.ofNat 64 N) (h26 : E.vars 26 = BitVec.ofNat 64 D) (hD : D ≤ N) (hn : 0 < n)
    (hN : N < 64) (h : n * 2 ^ N < 2 ^ 64) (ha : (a.eval E).toNat ≤ N) : ((dkChunkS a).eval E).toNat ≠ 0 := by
  obtain ⟨m, hm, e⟩ := dkShift_eq E a h21 h26 hD hN ha
  exact shl_ne (x := E.vars 29) h29 e hm hn hN h

end

section
variable [Host] {k : Nat} {c : Call} {PM : PMem}

omit [Host] in
/-- A choice on `0 < deep_start < log_d`, as the plan's `fusesRows`. -/
theorem ite_fuses {α : Type} (x y : α) :
    (if 0 < c.plan.deepStart ∧ c.plan.deepStart < c.a.N then x else y) = if c.plan.fusesRows then x else y := by
  by_cases hf : 0 < c.plan.deepStart ∧ c.plan.deepStart < c.a.N
  · have e : c.plan.fusesRows = true := (Call.fuses_iff (c := c)).mpr hf
    simp only [hf, e, and_self, ↓reduceIte]
  · have e : c.plan.fusesRows = false := by
      cases h' : c.plan.fusesRows
      · rfl
      · exact absurd ((Call.fuses_iff (c := c)).mp h') hf
    simp only [hf, e, ↓reduceIte, Bool.false_eq_true]

/-- **From `c842`**: to `c1160` with no deep pass, else the deep pass's chunks and `__tls_get_addr`'s call into
`c1022`; the branch to `with_message` (`c926`) does not run. -/
theorem Call.s842 (hk : Placed code k) (hp : Pre c) (hPM : PMOk c PM) (hT : PMTls c PM) {Sr : Nat}
    (htls : TlsGetAddrSpec c.rt Sr (c.sc.tbs 0)) (hplt : PltJmp "__tls_get_addr") (hSr : Sr ≤ c.S - fsz) :
    c.From k PM c842 (fun s ↦ c.Lands k PM c926 s ∨ c.Lands k PM c1022 s ∨ c.Lands k PM c1160 s) := by
  intro g st hA
  change At2 k c.m0 fsz c.Out (c.heap 842) c842 (fact c PM 842) g st at hA
  have hb := hA.p.1.2
  have hB := hb.b0
  have hn0 := hp.num_pos
  have hdom := hp.num_dom
  obtain ⟨-, -, -, -, hwin, -, -, hsN, hN63, -⟩ := hp.args
  have hds : c.plan.deepStart ≤ c.a.N := ProverAsm.Model.Ntt.Plan.deepStart_le c.T c.a.N c.a.numNtts c.a.start hsN
  have h26 := hb.g26 (by decide)
  have h34 : g 34 = 0#64 := hb.t842 rfl
  -- the divisions' results, as ghosts `70` to `77`
  let E0 := c842.envAt k g st.data
  let L : BitVec 64 := (Sym.load 1 8 8).eval E0
  let C1 : BitVec 64 := (dkChunkS (.var 21)).eval E0
  let C2 : BitVec 64 := (dkChunkS dkA2S).eval E0
  let g1 := setG (setG (setG (setG (setG (setG (setG (setG g 70 (udivW .W32 L C1)) 71 (umodW .W32 L C1)) 72
    (udivW .W64 L C1)) 73 (umodW .W64 L C1)) 74 (udivW .W32 L C2)) 75 (umodW .W32 L C2)) 76 (udivW .W64 L C2)) 77
    (umodW .W64 L C2)
  have hr : ∀ j, 41 ≤ j → ∀ p ∈ c842.rs, p.1 ≠ j := fun j hj p hp => by
    have : ∀ p ∈ c842.rs, p.1 < 20 := by decide
    have := this p hp
    omega
  obtain ⟨f70, f71, f72, f73, f74, f75, f76, f77⟩ := c842_free
  have hA1 : At2 k c.m0 fsz c.Out (c.heap 842) c842 (fact c PM 842) g1 st :=
    Call.upd hPM (Call.upd hPM (Call.upd hPM (Call.upd hPM (Call.upd hPM (Call.upd hPM (Call.upd hPM
      (Call.upd hPM hA (by decide) (hr 70 (by decide)) f70) (by decide) (hr 71 (by decide)) f71) (by decide)
      (hr 72 (by decide)) f72) (by decide) (hr 73 (by decide)) f73) (by decide) (hr 74 (by decide)) f74)
      (by decide) (hr 75 (by decide)) f75) (by decide) (hr 76 (by decide)) f76) (by decide) (hr 77 (by decide)) f77
  have eE : c842.envAt k g1 st.data = { E0 with vars := g1 } := by
    simp only [g1]
    rw [envAt_setG (hr 77 (by decide)), envAt_setG (hr 76 (by decide)), envAt_setG (hr 75 (by decide)),
      envAt_setG (hr 74 (by decide)), envAt_setG (hr 73 (by decide)), envAt_setG (hr 72 (by decide)),
      envAt_setG (hr 71 (by decide)), envAt_setG (hr 70 (by decide))]
  let E := c842.envAt k g1 st.data
  have hb1 := hA1.p.1.2
  have eg : ∀ j, j < 70 → g1 j = g j := fun j hj => by
    simp only [g1]
    rw [setG_ne (by omega), setG_ne (by omega), setG_ne (by omega), setG_ne (by omega), setG_ne (by omega),
      setG_ne (by omega), setG_ne (by omega), setG_ne (by omega)]
  have v21 : E.vars 21 = BitVec.ofNat 64 c.a.N := by
    show g1 21 = _
    rw [eg 21 (by decide)]
    exact ofNat_of_toNat hB.logd
  have v26 : E.vars 26 = BitVec.ofNat 64 c.plan.deepStart := by
    show g1 26 = _
    rw [eg 26 (by decide)]
    exact ofNat_of_toNat h26
  have v29 : E.vars 29 = BitVec.ofNat 64 c.a.numNtts := by
    show g1 29 = _
    rw [eg 29 (by decide)]
    exact ofNat_of_toNat hB.num
  have v34 : E.vars 34 = 0#64 := by
    show g1 34 = _
    rw [eg 34 (by decide)]
    exact h34
  -- the chunks read none of `70` to `77`
  have eC1 : (dkChunkS (.var 21)).eval E = C1 := by
    show (dkChunkS (.var 21)).eval (c842.envAt k g1 st.data) = _
    rw [eE]
    simp only [C1, dkChunkS, dkMaxS, dkMinS, Sym.eval, SBool.eval]
    simp only [show g1 21 = g 21 from eg 21 (by decide), show g1 26 = g 26 from eg 26 (by decide),
      show g1 27 = g 27 from eg 27 (by decide), show g1 29 = g 29 from eg 29 (by decide)]
    rfl
  have eC2 : (dkChunkS dkA2S).eval E = C2 := by
    show (dkChunkS dkA2S).eval (c842.envAt k g1 st.data) = _
    rw [eE]
    simp only [C2, dkChunkS, dkMaxS, dkMinS, dkA2S, parS, n8S, npoS, topoS, topoS', Sym.eval, SBool.eval]
    simp only [show g1 21 = g 21 from eg 21 (by decide), show g1 26 = g 26 from eg 26 (by decide),
      show g1 27 = g 27 from eg 27 (by decide), show g1 29 = g 29 from eg 29 (by decide)]
    rfl
  have hL : E.load 1 8 8 = L := by
    show (Sym.load 1 8 8).eval (c842.envAt k g1 st.data) = _
    rw [eE]
    rfl
  have hC1 : C1.toNat ≠ 0 := by
    rw [← eC1]
    exact dkChunk_ne E (.var 21) v29 v21 v26 hds hn0 (by omega) (by omega)
      (by show (E.vars 21).toNat ≤ _; rw [v21, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
  -- `TOPOLOGY`'s thread count: `next_power_of_two` does not overflow
  obtain ⟨perf, eff, hw0, hw8, -, hTpe, hT1⟩ := hp.topo
  have hl5 : c842.labels.lookup topologyLabel = some 5 := rfl
  have hAp : Plain c842 := ⟨rfl, rfl, fun q hq => List.mem_singleton.mp hq⟩
  have t0 := Call.topo_load hp hA1 hAp hl5 (o := 0) (by decide)
    (by rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact hw0)
  have t8 := Call.topo_load hp hA1 hAp hl5 (o := 8) (by decide) hw8
  have hTl := hp.T_lt
  have hnz : npoS.eval E ≠ 0#64 := by
    obtain ⟨hp0, hp64⟩ := npo_lt (T := perf + eff) (by omega) (by omega)
    rw [npo_envK, ProverAsm.Commit.X64.Keep.npo_eval (env := envK E) t0 t8 (by omega) (by omega)]
    intro h
    have := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hp64] at this
    simp at this
    omega
  -- from `2^12` rows, the chunk with `par_log`
  have hC2 : SBool.eval E lt12B = false → C2.toNat ≠ 0 := fun h12 => by
    simp only [lt12B, SBool.eval, Sym.eval, cmp_ult, v21, BitVec.toNat_ofNat, decide_eq_false_iff_not,
      Nat.not_lt] at h12
    rw [← eC2]
    refine dkChunk_ne E dkA2S v29 v21 v26 hds hn0 (by omega) (by omega) ?_
    have hn8 : (n8S.eval E).toNat = c.a.N - 8 := by
      show (BinOp.apply .add .W64 (E.vars 21) (BitVec.ofNat 64 18446744073709551608)).toNat = _
      rw [v21, add_m8 (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hpar := par_le E
    rw [hn8] at hpar
    generalize hq : parS.eval E = q at hpar
    show (BinOp.apply .sub .W64 (E.vars 21) (parS.eval E)).toNat ≤ _
    rw [v21, hq, ofNat_of_toNat (x := q) rfl, sub_nat (by omega) (by omega), BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega)]
    omega
  -- the stops
  have s926 : SBool.eval E tag2B = false → False := fun h0 => by
    simp only [tag2B, SBool.eval, Sym.eval, cmp_eq, v34, Bool.not_eq_false', decide_eq_true_eq] at h0
    exact absurd h0 (by decide)
  have s1538 : SBool.eval E (chunkZB npoS) = true → False := fun h0 => by
    simp only [chunkZB, SBool.eval, Sym.eval, ProverAsm.Commit.X64.Absorb.and_self_apply, cmp_eq,
      decide_eq_true_eq] at h0
    exact hnz h0
  have sZ : ∀ a : Sym, ((dkChunkS a).eval E).toNat ≠ 0 → SBool.eval E (chunkZB (dkChunkS a)) = true → False :=
    fun a hne h0 => by
      simp only [chunkZB, SBool.eval, Sym.eval, ProverAsm.Commit.X64.Absorb.and_self_apply, cmp_eq,
        decide_eq_true_eq] at h0
      exact hne (by rw [h0]; rfl)
  -- the flag
  have hflag : (rbpS.eval E).toNat % 256 = if 0 < c.plan.deepStart ∧ c.plan.deepStart < c.a.N then 1 else 0 := by
    rw [rbp_low v21 v26 (by omega) (by omega)]
    simp only [v34, true_and]
  obtain ⟨b0, b1a, b2a, b1b, b2b⟩ := rbp_842
  obtain ⟨q0, q1a, q2a, q1b, q2b⟩ := r13_842
  -- the sink's vtable, the stack argument's word
  have hvt : E.load 6 0 8 = c.a.sink.vtable := Call.stk_load hp hA1 ⟨rfl, rfl, rfl, rfl⟩ (by decide)
  -- `__tls_get_addr`'s call into `c1022`
  have callLeaf : ∀ {S : SState} {s1 : MachineState},
      Match E S s1.data → Stop.Ok E k s1 (.call "__tls_get_addr@PLT" 1022) →
      callOk2 (σ1022 S) [(.rax, 30)] [] c842 c1022 7 S limS [] [] = true →
      S.reg .rdi = some (.label inTaskTlsIndexLabel) → S.reg .rsp = some (.ptr 0 0) → regV S .rbp = rbpS →
      regV S .r13 = .load 6 0 8 → ∀ a : Sym, (a.eval E).toNat = c.a.N - parLog c.T c.a.N →
      σ1022 S = (31, regV S .r14) :: (dpJobS a ++ σ926 S) →
      ((regV S .r14).eval E).toNat = c.a.windowRows / 2 ^ ((dkMaxS a).eval E).toNat → Eventually (step1 Host.exe)
        (fun s => AtStop s ∨ c.Lands k PM c926 s ∨ c.Lands k PM c1022 s ∨ c.Lands k PM c1160 s) s1 := by
    intro S s1 hm hpc hok hrdi hrsp hrbp hr13 a ha hS h31
    refine Eventually.mono (Call.tlsLeaf (A := c842) (B := c1022) (i := 842) (j := 1022) (g := g1) (st := st)
      (S := S) (σ := σ1022 S) hp hPM hT htls hplt hSr ⟨rfl, rfl, rfl, rfl⟩ baseT_like rfl
      (by decide) (fun _ _ _ h => h) hA1 hm hpc (fun q hq => by simpa [limS, limF] using hq) (by decide) hok rfl hrdi
      hrsp ?_) fun _ h => h.imp_right fun h => .inr (.inl h)
    intro g' d glow g30 gσ hdf _
    have glow2 : ∀ j, j < 30 → g' j = g j := fun j hj => (glow j hj).trans (eg j (by omega))
    have g40 : g' 40 = rbpS.eval E := by
      rw [gσ 40 (by decide), ← hrbp]
      rfl
    have g41 : g' 41 = c.a.sink.vtable := by
      rw [gσ 41 (by decide), ← hvt]
      show (regV S .r13).eval E = _
      rw [hr13]
      rfl
    -- the deep pass's job's words (`dpJobS a`)
    have gj : ∀ n, n ≠ 30 → g' n = (sv ((31, regV S .r14) :: (dpJobS a ++ σ926 S)) n).eval E := fun n hn ↦ by
      rw [gσ n hn, hS]
    have hmax := dkMax_toNat E a v21 v26 (G := c.plan.maxG)
      (by show (g1 27).toNat = _; rw [eg 27 (by decide)]; exact hb.g27 (by decide)) hds (by omega) ha
    have hsh := dkShift_val E a v21 v26 hds (by omega) (by rw [ha]; omega)
    have hDp : c.DpAt g' := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, g30⟩
      · rw [gj 150 (by decide)]
        show E.load 1 0 8 = _
        rw [Call.win_load hp hA1 hAp rfl (o := 0) (by decide)
          (by rw [show ProverAsm.Statement.Commit.off c.a.win 0 = c.a.win from BitVec.add_zero _]; exact hwin.1)]
        exact (ofNat_of_toNat rfl).symm
      · rw [gj 151 (by decide), gj 156 (by decide)]
        show (BinOp.apply .shl .W64 (E.vars 29) ((dkShiftS a).eval E)).toNat = c.a.numNtts * 2 ^ ((dkMaxS a).eval E).toNat
        have hb' : c.a.numNtts * 2 ^ ((dkMaxS a).eval E).toNat < 2 ^ 64 :=
          lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hsh.1)) (by omega)
        rw [v29, hsh.2, shl_nat (by omega) hb', BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb']
      · rw [gj 152 (by decide)]
        show (E.load 1 8 8).toNat = _
        rw [Call.win_load hp hA1 hAp rfl (o := 8) (by decide) hwin.2.1, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hwin.2.1.1]
      · rw [gj 153 (by decide), gj 156 (by decide)]
        show (BinOp.apply .shr .W64 (E.load 1 24 8) ((dkShiftS a).eval E)).toNat =
          c.a.firstRow / 2 ^ ((dkMaxS a).eval E).toNat
        rw [hsh.2, Call.win_load hp hA1 hAp rfl (o := 24) (by decide) hwin.2.2.2.1,
          ProverAsm.Commit.X64.Absorb.shr_apply_toNat _ (by omega), BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hwin.2.2.2.1.1, Nat.shiftRight_eq_div_pow]
      · rw [gj 154 (by decide), gj 151 (by decide)]
        rfl
      · rw [gj 155 (by decide), gj 156 (by decide)]
        show (BinOp.apply .sub .W64 (E.vars 21) ((dkMaxS a).eval E)).toNat = c.a.N - ((dkMaxS a).eval E).toNat
        have hM := hsh.1
        generalize (dkMaxS a).eval E = M at hM ⊢
        conv_lhs => rw [ofNat_of_toNat (x := M) rfl]
        rw [v21, sub_nat hM (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      · rw [gj 156 (by decide)]
        exact hmax
      · rw [gj 157 (by decide)]
        show dkSinkS.eval E = _
        rw [dkSink_eval E v21 v26 (by omega) (by omega), ite_fuses]
        by_cases hf : c.plan.fusesRows = true
        · simp only [hf, ↓reduceIte]
          show g1 9 = _
          rw [eg 9 (by decide)]
          exact (hA.fixed.regs .r9).trans hp.sink.1
        · simp only [hf, ↓reduceIte, Bool.false_eq_true]
      · rw [gj 158 (by decide)]
        exact hvt
      · rw [gj 159 (by decide)]
        show (UnOp.apply .trunc .W8 (rbpS.eval E)).toNat = _
        rw [trunc8_toNat, hflag, ite_fuses]
      · rw [gj 31 (by decide), gj 156 (by decide)]
        exact h31
    exact ⟨by decide, ⟨hdf, by rw [glow2 21 (by decide)]; exact hB.logd, by rw [glow2 29 (by decide)]; exact hB.num⟩,
      fun _ => by rw [glow2 22 (by decide)]; exact hb.g22 (by decide),
      fun _ => by rw [glow2 23 (by decide)]; exact hb.g23 (by decide),
      fun h => absurd h (by decide),
      fun _ => by rw [glow2 25 (by decide)]; exact hb.g25 (by decide),
      fun _ => by rw [glow2 26 (by decide)]; exact h26,
      fun _ => by rw [glow2 27 (by decide)]; exact hb.g27 (by decide),
      fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide),
      fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide),
      fun _ => ⟨by rw [g40]; exact hflag, g41⟩, fun _ h => absurd h (by decide),
      fun h => absurd h (by decide), fun h => absurd h (by decide),
      ⟨fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide),
        fun h => absurd h (by decide), fun _ => hDp⟩, SrcF.none (by decide)⟩
  -- the divisions
  obtain ⟨rdx2, rax2, rcx2, rdx6, rax6, rcx6⟩ := w842_div
  obtain ⟨-, -, -, -, -, -, r1010a, s1010a, r975a, s975a, r1010b, s1010b, r975b, s975b, -⟩ := tls_regs
  have hdivl : ∀ {S : SState} {C : BitVec 64} {a : Sym} {s : MachineState} {i : Nat},
      S.reg .rdx = some (.lit 0) → S.reg .rax = some (.load 1 8 8) → S.reg .rcx = some (dkChunkS a) →
      (dkChunkS a).eval E = C → C.toNat ≠ 0 → E.vars i = udivW .W32 L C → E.vars (i + 1) = umodW .W32 L C →
      Match E S s.data → s.pc = Host.addrOf (k + 1009) → SBool.eval E (chunk32B (dkChunkS a)) = true →
      (∀ s' : MachineState, s'.pc = Host.addrOf (k + 1009 + 1) → Match E (afterDiv i (i + 1) S) s'.data →
        Eventually (step1 Host.exe)
          (fun s => AtStop s ∨ c.Lands k PM c926 s ∨ c.Lands k PM c1022 s ∨ c.Lands k PM c1160 s) s') →
      Eventually (step1 Host.exe)
        (fun s => AtStop s ∨ c.Lands k PM c926 s ∨ c.Lands k PM c1022 s ∨ c.Lands k PM c1160 s) s := by
    intro S C a s i hrdx hrax hrcx hC hCn hq hrm hm hpc h0 hcont
    simp only [chunk32B, SBool.eval, Sym.eval, cmp_eq, decide_eq_true_eq, BinOp.apply, low_W64, ext_W64] at h0
    rw [show shiftCount .W64 32#64 = 32 by decide] at h0
    have h32 : ((dkChunkS a).eval E).toNat < 2 ^ 32 := lt32_of_or h0
    obtain ⟨d, pc⟩ := s
    change pc = Host.addrOf (k + 1009) at hpc
    subst hpc
    have hrax' : d.regs.get64 .rax = L := (hm.regs .rax _ hrax).trans hL
    have hrcx' : d.regs.get64 .rcx = C := (hm.regs .rcx _ hrcx).trans hC
    exact Eventually.bind (step_div (Or.inl rfl) (i := i) (j := i + 1) (placed_infix hk code_div842.1) hm
      (by rw [hm.regs .rdx _ hrdx]; rfl)
      (by
        rw [hrcx']
        refine low32_of_lt (fun h => hCn (by rw [h]; rfl)) (by rw [← hC]; exact h32))
      (by rw [hrax', hrcx']; exact hq) (by rw [hrax', hrcx']; exact hrm)) fun s' ⟨hps, hms⟩ => hcont s' hps hms
  have hdivq : ∀ {S : SState} {C : BitVec 64} {a : Sym} {s : MachineState} {i : Nat},
      S.reg .rdx = some (.lit 0) → S.reg .rax = some (.load 1 8 8) → S.reg .rcx = some (dkChunkS a) →
      (dkChunkS a).eval E = C → C.toNat ≠ 0 → E.vars i = udivW .W64 L C → E.vars (i + 1) = umodW .W64 L C →
      Match E S s.data → s.pc = Host.addrOf (k + 974) →
      (∀ s' : MachineState, s'.pc = Host.addrOf (k + 974 + 1) → Match E (afterDiv i (i + 1) S) s'.data →
        Eventually (step1 Host.exe)
          (fun s => AtStop s ∨ c.Lands k PM c926 s ∨ c.Lands k PM c1022 s ∨ c.Lands k PM c1160 s) s') →
      Eventually (step1 Host.exe)
        (fun s => AtStop s ∨ c.Lands k PM c926 s ∨ c.Lands k PM c1022 s ∨ c.Lands k PM c1160 s) s := by
    intro S C a s i hrdx hrax hrcx hC hCn hq hrm hm hpc hcont
    obtain ⟨d, pc⟩ := s
    change pc = Host.addrOf (k + 974) at hpc
    subst hpc
    have hrax' : d.regs.get64 .rax = L := (hm.regs .rax _ hrax).trans hL
    have hrcx' : d.regs.get64 .rcx = C := (hm.regs .rcx _ hrcx).trans hC
    exact Eventually.bind (step_div (Or.inr rfl) (i := i) (j := i + 1) (placed_infix hk code_div842.2) hm
      (by rw [hm.regs .rdx _ hrdx]; rfl)
      (by rw [hrcx', low_W64]; exact fun h => hCn (by rw [h]; rfl))
      (by rw [hrax', hrcx']; exact hq) (by rw [hrax', hrcx']; exact hrm)) fun s' ⟨hps, hms⟩ => hcont s' hps hms
  have q70 : E.vars 70 = udivW .W32 L C1 := by
    show g1 70 = _
    simp only [g1]
    rw [setG_ne (by decide), setG_ne (by decide), setG_ne (by decide), setG_ne (by decide), setG_ne (by decide),
      setG_ne (by decide), setG_ne (by decide), setG_eq]
  have q71 : E.vars 71 = umodW .W32 L C1 := by
    show g1 71 = _
    simp only [g1]
    rw [setG_ne (by decide), setG_ne (by decide), setG_ne (by decide), setG_ne (by decide), setG_ne (by decide),
      setG_ne (by decide), setG_eq]
  have q72 : E.vars 72 = udivW .W64 L C1 := by
    show g1 72 = _
    simp only [g1]
    rw [setG_ne (by decide), setG_ne (by decide), setG_ne (by decide), setG_ne (by decide), setG_ne (by decide),
      setG_eq]
  have q73 : E.vars 73 = umodW .W64 L C1 := by
    show g1 73 = _
    simp only [g1]
    rw [setG_ne (by decide), setG_ne (by decide), setG_ne (by decide), setG_ne (by decide), setG_eq]
  have q74 : E.vars 74 = udivW .W32 L C2 := by
    show g1 74 = _
    simp only [g1]
    rw [setG_ne (by decide), setG_ne (by decide), setG_ne (by decide), setG_eq]
  have q75 : E.vars 75 = umodW .W32 L C2 := by
    show g1 75 = _
    simp only [g1]
    rw [setG_ne (by decide), setG_ne (by decide), setG_eq]
  have q76 : E.vars 76 = udivW .W64 L C2 := by
    show g1 76 = _
    simp only [g1]
    rw [setG_ne (by decide), setG_eq]
  have q77 : E.vars 77 = umodW .W64 L C2 := by
    show g1 77 = _
    simp only [g1]
    rw [setG_eq]
  -- the task count (R14): the window's length by the chunk, exact as `2^log_task` divides the window's rows
  have hLv : L.toNat = c.a.windowRows * c.a.numNtts := by
    rw [← hL, Call.win_load hp hA1 hAp rfl (o := 8) (by decide) hwin.2.1, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hwin.2.1.1]
  have hdvd : 2 ^ c.plan.logTask c.T ∣ c.a.windowRows := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, _, _, -, -, -, -, -, -, -, hrows, -⟩ := hp.pre
    have hlt : c.plan.logTask c.T ≤ c.a.N := ProverAsm.Model.Ntt.Plan.logTask_le c.T c.plan hds
    rcases hrows with he | ⟨he, hr⟩
    · rw [he]
      exact Nat.pow_dvd_pow 2 hlt
    · rw [he]
      exact Nat.pow_dvd_pow 2 (Nat.le_sub_one_of_lt (logTask_lt_of_rebuilds hr))
  have hquot : ∀ a : Sym, (a.eval E).toNat = c.a.N - parLog c.T c.a.N →
      L.toNat / ((dkChunkS a).eval E).toNat = c.a.windowRows / 2 ^ ((dkMaxS a).eval E).toNat ∧
        L.toNat % ((dkChunkS a).eval E).toNat = 0 := fun a ha ↦ by
    have hmax := dkMax_toNat E a v21 v26 (G := c.plan.maxG)
      (by show (g1 27).toNat = _; rw [eg 27 (by decide)]; exact hb.g27 (by decide)) hds (by omega) ha
    have hsh := dkShift_val E a v21 v26 hds (by omega) (by rw [ha]; omega)
    have hb' : c.a.numNtts * 2 ^ ((dkMaxS a).eval E).toNat < 2 ^ 64 :=
      lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hsh.1)) (by omega)
    have hCv : ((dkChunkS a).eval E).toNat = c.a.numNtts * 2 ^ ((dkMaxS a).eval E).toNat := by
      show (BinOp.apply .shl .W64 (E.vars 29) ((dkShiftS a).eval E)).toNat = _
      rw [v29, hsh.2, shl_nat (by omega) hb', BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb']
    have hd : 2 ^ ((dkMaxS a).eval E).toNat ∣ c.a.windowRows := by
      rw [hmax]
      exact hdvd
    generalize ((dkMaxS a).eval E).toNat = sh at hCv hd ⊢
    obtain ⟨t, ht⟩ := hd
    rw [hLv, hCv, ht, Nat.mul_div_cancel_left _ (Nat.two_pow_pos _)]
    have e : 2 ^ sh * t * c.a.numNtts = t * (c.a.numNtts * 2 ^ sh) := by ring
    rw [e, Nat.mul_div_cancel _ (Nat.mul_pos hn0 (Nat.two_pow_pos _)), Nat.mul_mod_left]
    exact ⟨rfl, rfl⟩
  -- R14 after `divl` (both below `2^32`) and after `divq`
  have h31l : ∀ {S : SState} {a : Sym} {C : BitVec 64} {i : Nat},
      regV S .r14 = r14S (.un .trunc .W32 (.var i)) (.var (i + 1)) → (dkChunkS a).eval E = C →
      E.vars i = udivW .W32 L C → E.vars (i + 1) = umodW .W32 L C →
      SBool.eval E (chunk32B (dkChunkS a)) = true → (a.eval E).toNat = c.a.N - parLog c.T c.a.N →
      ((regV S .r14).eval E).toNat = c.a.windowRows / 2 ^ ((dkMaxS a).eval E).toNat := by
    intro S a C i hr14 hC hq hrm h0 ha
    obtain ⟨hdq, hdr⟩ := hquot a ha
    simp only [chunk32B, SBool.eval, Sym.eval, cmp_eq, decide_eq_true_eq, BinOp.apply, low_W64, ext_W64] at h0
    rw [show shiftCount .W64 32#64 = 32 by decide] at h0
    have hC32 : ((dkChunkS a).eval E).toNat < 2 ^ 32 := lt32_of_or h0
    have hL32 : L.toNat < 2 ^ 32 := by
      rw [← hL]
      exact lt32_of_or (L := (dkChunkS a).eval E) (n := E.load 1 8 8) (by rw [BitVec.or_comm]; exact h0)
    rw [hC] at hdq hdr hC32
    have hq32 : c.a.windowRows / 2 ^ ((dkMaxS a).eval E).toNat < 2 ^ 32 :=
      lt_of_le_of_lt (hdq ▸ Nat.div_le_self _ _) hL32
    have e70 : udivW .W32 L C = BitVec.ofNat 64 (c.a.windowRows / 2 ^ ((dkMaxS a).eval E).toNat) := by
      unfold udivW
      rw [toNat_low, toNat_low, show Width.W32.bits = 32 from rfl, Nat.mod_eq_of_lt hL32, Nat.mod_eq_of_lt hC32,
        hdq]
    have e71 : umodW .W32 L C = BitVec.ofNat 64 0 := by
      unfold umodW
      rw [toNat_low, toNat_low, show Width.W32.bits = 32 from rfl, Nat.mod_eq_of_lt hL32, Nat.mod_eq_of_lt hC32,
        hdr]
    rw [hr14]
    simp only [r14S, Sym.eval, SBool.eval, hq, hrm, e70, e71]
    rw [show UnOp.apply .trunc .W32 (BitVec.ofNat 64 (c.a.windowRows / 2 ^ ((dkMaxS a).eval E).toNat)) =
        BitVec.ofNat 64 (c.a.windowRows / 2 ^ ((dkMaxS a).eval E).toNat) from
        ext_low_W32 (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hq32),
      show CmpOp.apply .ult .W64 (BitVec.ofNat 64 0) (BitVec.ofNat 64 1) = true from rfl]
    simp only [↓reduceIte]
    rw [r14_nat, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  have h31q : ∀ {S : SState} {a : Sym} {C : BitVec 64} {i : Nat},
      regV S .r14 = r14S (.var i) (.var (i + 1)) → (dkChunkS a).eval E = C →
      E.vars i = udivW .W64 L C → E.vars (i + 1) = umodW .W64 L C →
      (a.eval E).toNat = c.a.N - parLog c.T c.a.N →
      ((regV S .r14).eval E).toNat = c.a.windowRows / 2 ^ ((dkMaxS a).eval E).toNat := by
    intro S a C i hr14 hC hq hrm ha
    obtain ⟨hdq, hdr⟩ := hquot a ha
    rw [hC] at hdq hdr
    have hq64 : c.a.windowRows / 2 ^ ((dkMaxS a).eval E).toNat < 2 ^ 64 :=
      lt_of_le_of_lt (hdq ▸ Nat.div_le_self _ _) L.isLt
    have e72 : udivW .W64 L C = BitVec.ofNat 64 (c.a.windowRows / 2 ^ ((dkMaxS a).eval E).toNat) := by
      unfold udivW
      rw [low_W64, low_W64, hdq]
    have e73 : umodW .W64 L C = BitVec.ofNat 64 0 := by
      unfold umodW
      rw [low_W64, low_W64, hdr]
    rw [hr14]
    simp only [r14S, Sym.eval, SBool.eval, hq, hrm, e72, e73]
    rw [show CmpOp.apply .ult .W64 (BitVec.ofNat 64 0) (BitVec.ofNat 64 1) = true from rfl]
    simp only [↓reduceIte]
    rw [r14_nat, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt hq64
  -- no deep pass: the edge to `c1160`
  have eN : (BitVec.ofNat 64 c.a.N).toNat = c.a.N := by
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  have eD : (BitVec.ofNat 64 c.plan.deepStart).toNat = c.plan.deepStart := by
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  have to1160 : ∀ {s : MachineState}, Match E w842.S0 s.data → s.pc = Host.addrOf (k + c1160.i) →
      SBool.eval E le26B = true →
      Eventually (step1 Host.exe)
        (fun s => AtStop s ∨ c.Lands k PM c926 s ∨ c.Lands k PM c1022 s ∨ c.Lands k PM c1160 s) s := by
    intro s hm hpc h0
    simp only [le26B, SBool.eval, Sym.eval, cmp_ult, ProverAsm.Commit.X64.Absorb.eq_apply, v21, v26, eN, eD,
      Bool.or_eq_true, decide_eq_true_eq] at h0
    have hEk : c.EdgeOk 842 1160 := by
      have hnd : ¬ c.plan.deepStart < c.plan.logD := fun h => by
        have h' : c.plan.deepStart < c.a.N := h
        omega
      simp [Call.EdgeOk, ProverAsm.Model.Ntt.Plan.hasDeep, hnd]
    exact .done _ (.inr (.inr (.inr ⟨_, Call.stepG (A := c842) (B := c1160) hPM ⟨rfl, rfl, rfl, rfl⟩
      ⟨rfl, rfl, rfl, rfl⟩ hA1 hm hpc w842_0 (fun q hq => by simpa [limS, limF] using hq) (by decide) rfl
      (by decide) hEk
      (baseF_carry (by decide) (by decide) (by decide) (by decide) (by decide) hb1 (gOf_lt30 rfl _)
        (hm.df.trans hb1.b0.df) (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
        (fun h => absurd h (by decide)) (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
        (fun _ => ⟨by
          show ((regV w842.S0 .rbp).eval E).toNat % 256 = _
          rw [b0]
          exact hflag, by
          show (regV w842.S0 .r13).eval E = _
          rw [q0]
          exact hvt⟩) (by decide))⟩)))
  have hC1' : ((dkChunkS (.var 21)).eval E).toNat ≠ 0 := by rw [eC1]; exact hC1
  -- the task's layers' bound `a`: `log_d` below `2^12` rows (`par_log` is `0`), else `log_d - par_log`
  have hN64 : c.a.N % 2 ^ 64 = c.a.N := Nat.mod_eq_of_lt (by omega)
  have haA : SBool.eval E lt12B = true → ((Sym.var 21).eval E).toNat = c.a.N - parLog c.T c.a.N := fun h12 => by
    simp only [lt12B, SBool.eval, Sym.eval, cmp_ult, v21, BitVec.toNat_ofNat, hN64, decide_eq_true_eq] at h12
    show (E.vars 21).toNat = _
    rw [v21, BitVec.toNat_ofNat, hN64]
    simp only [parLog, show ¬ 12 ≤ c.a.N by omega, ↓reduceIte]
    omega
  have haB : SBool.eval E lt12B = false → (dkA2S.eval E).toNat = c.a.N - parLog c.T c.a.N := fun h12 => by
    simp only [lt12B, SBool.eval, Sym.eval, cmp_ult, v21, BitVec.toNat_ofNat, hN64, decide_eq_false_iff_not,
      Nat.not_lt] at h12
    have hpar : parLog (perf + eff) c.a.N ≤ c.a.N := by
      unfold parLog
      split <;> omega
    show (BinOp.apply .sub .W64 (E.vars 21) (parS.eval E)).toNat = _
    rw [par_eval t0 t8 (by omega) (by omega) v21 (by omega) (by omega) hnz, v21, sub_nat hpar (by omega),
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hTpe]
  have hC2' : SBool.eval E lt12B = false → ((dkChunkS dkA2S).eval E).toNat ≠ 0 := fun h => by
    rw [eC2]
    exact hC2 h
  refine At2.walk (cuts := cuts) (jt := jt) hk hA1 w842_leaves
    ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
    ⟨fun s ⟨hm, hc, hpc⟩ => to1160 hm hpc hc.1, fun s ⟨_, hc, _⟩ => (sZ _ hC1' hc.1).elim,
      fun s ⟨hm, hc, hpc⟩ => hdivl rdx2 rax2 rcx2 eC1 hC1 q70 q71 hm hpc hc.1 fun s' hps hms =>
        walk_then hk w1010a hA1.wf ⟨rfl, trivial⟩ (by rw [hps]) hms
          ⟨fun s ⟨hm', _, hpc'⟩ => callLeaf hm' hpc' w1010a_0 r1010a s1010a b1a q1a (.var 21)
            (haA hc.2.2.2.1) σ1022_job.1 (h31l r14_1022.1 eC1 q70 q71 hc.1 (haA hc.2.2.2.1)), trivial⟩,
      fun s ⟨hm, hc, hpc⟩ => hdivq rdx2 rax2 rcx2 eC1 hC1 q72 q73 hm hpc fun s' hps hms =>
        walk_then hk w975a hA1.wf ⟨rfl, trivial⟩ (by rw [hps]) hms
          ⟨fun s ⟨hm', _, hpc'⟩ => callLeaf hm' hpc' w975a_0 r975a s975a b2a q2a (.var 21)
            (haA hc.2.2.2.1) σ1022_job.2.1 (h31q r14_1022.2.1 eC1 q72 q73 (haA hc.2.2.2.1)), trivial⟩,
      fun s ⟨_, hc, _⟩ => (s926 hc.1).elim, fun s ⟨_, hc, _⟩ => (s1538 hc.1).elim,
      fun s ⟨_, hc, _⟩ => (sZ _ (hC2' hc.2.2.2.1) hc.1).elim,
      fun s ⟨hm, hc, hpc⟩ => hdivl rdx6 rax6 rcx6 eC2 (hC2 hc.2.2.2.2.1) q74 q75 hm hpc hc.1 fun s' hps hms =>
        walk_then hk w1010b hA1.wf ⟨rfl, trivial⟩ (by rw [hps]) hms
          ⟨fun s ⟨hm', _, hpc'⟩ => callLeaf hm' hpc' w1010b_0 r1010b s1010b b1b q1b dkA2S
            (haB hc.2.2.2.2.1) σ1022_job.2.2.1
            (h31l r14_1022.2.2.1 eC2 q74 q75 hc.1 (haB hc.2.2.2.2.1)), trivial⟩,
      fun s ⟨hm, hc, hpc⟩ => hdivq rdx6 rax6 rcx6 eC2 (hC2 hc.2.2.2.2.1) q76 q77 hm hpc fun s' hps hms =>
        walk_then hk w975b hA1.wf ⟨rfl, trivial⟩ (by rw [hps]) hms
          ⟨fun s ⟨hm', _, hpc'⟩ => callLeaf hm' hpc' w975b_0 r975b s975b b2b q2b dkA2S
            (haB hc.2.2.2.2.1) σ1022_job.2.2.2 (h31q r14_1022.2.2.2 eC2 q76 q77 (haB hc.2.2.2.2.1)), trivial⟩,
      fun s ⟨_, hc, _⟩ => (s926 hc.1).elim, trivial⟩

end

end

end ProverX64V3Clmul.Ntt.Transform
