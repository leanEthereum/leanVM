module

public import ProverX64V3Clmul.Pool.MleEvalPar.EvalTail

/-!
# The row evaluation's contract (x86-64)

**`eval_spec`**: `mle_eval_par::{closure#0}`, placed anywhere in the program, meets `EvalSpec S`
with a stack of `S ≥ 24` bytes.

The entry (`c0` to `c4`, from the entry's environment `entryEnv`): no panic, since the row is in
the table (`i < rows ≤ |high|`, `(i + 1) << lv ≤ |table|`) and its slice is `8 |low|` words long
(`2^lv = 8 W8`); `W8` chunks. With none (`c8`) at `L8` with the sums zero; else (`c5`) at the
loop's head after none (`LoopAt … 0`), then `loop_run`. From `L8`: `l8_run`, `mid_run`,
`store_run`.
-/

namespace ProverX64V3Clmul.Pool.MleEvalPar.Eval

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Pool ProverX64V3Clmul.Field.MleEvalParClosure0
open ProverAsm.Runtime ProverAsm.FieldE
open ProverX64V3Clmul.Mle.EqEval (load_of_wordAt' lane_get_xmm)

@[expose] public section

/-- The entry's regions: the locals and the return address, the captures, `high`'s pointer and
length, `low_vars`, `low`'s pointer and length, `high[i]`. -/
def entryRegions (y : MleLayout) (i : Nat) (m : MachineData) : List (BitVec 64 × Nat) :=
  [(rspOf m - 24#64, 32), (y.mc, 40), (y.highV + 8#64, 16), (y.lvp, 1), (y.lowV + 8#64, 16),
    (hiAddr y i, 24)]

/-- The entry's environment. -/
abbrev entryEnv [Kraken.Labels] (y : MleLayout) (i : Nat) (m : MachineData) : Env :=
  { Env.ofMachine m (entryRegions y i m) (fun _ ↦ 0) 0 with roRegions := [1, 2, 3, 4, 5] }

end

public section

theorem toNat_low (w : Width) (x : BitVec 64) : (low w x).toNat = x.toNat % 2 ^ w.bits := by
  simp [low]

theorem toNat_ext (w : Width) (v : w.type) : (ext w v).toNat = v.toNat := by
  have := v.isLt
  cases w <;> simp [ext, Width.bits] at this ⊢ <;> omega

variable [Kraken.Labels] {env : Env}

/-- `low_vars`, zero-extended. -/
theorem lvS_eval {lv : Nat} (hlv : lv < 64) (h : env.load 3 0 1 = BitVec.ofNat 64 lv) :
    lvS.eval env = BitVec.ofNat 64 lv := by
  apply BitVec.eq_of_toNat_eq
  simp only [lvS, Sym.eval, UnOp.apply, h, toNat_ext]
  simp [toNat_low, Width.bits]
  omega

omit [Kraken.Labels] in
theorem shiftCount_lv {lv : Nat} (hlv : lv < 64) : shiftCount .W64 (BitVec.ofNat 64 lv) = lv := by
  rw [shiftCount, toNat_low, shiftMask, show (0x3f : Nat) = 2 ^ 6 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]
  simp [Width.bits]
  omega

/-- A shift left by `low_vars`, without overflow. -/
theorem shl_lv {x : Sym} {a lv : Nat} (hlv : lv < 64) (h : env.load 3 0 1 = BitVec.ofNat 64 lv)
    (hx : x.eval env = BitVec.ofNat 64 a) (ha : a * 2 ^ lv < 2 ^ 64) :
    (Sym.bin .shl .W64 x lvS).eval env = BitVec.ofNat 64 (a * 2 ^ lv) := by
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, hx, lvS_eval hlv h, shiftCount_lv hlv]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (show a < 2 ^ 64 by
      have : a ≤ a * 2 ^ lv := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
      omega)]

omit [Kraken.Labels] in
theorem vlaneAt_zeroL (j : Nat) : vlaneAt zeroL j = .lit 0 := by
  unfold vlaneAt zeroL
  rcases j with _ | _ | j <;> rfl

omit [Kraken.Labels] in
theorem lane64_zero256 (j : Nat) : lane64 (0#256) j = 0#64 := by
  simp [lane64]

end

public section
variable [Host] {k : Nat} {S : Nat}

/-- **The row evaluation meets its contract**, with a stack of `S ≥ 24` bytes. -/
theorem eval_spec (hp : Placed code k) (hS : 24 ≤ S) : EvalSpec S := by
  intro y i m hpre Rd Wr ha
  have hpre' := hpre
  obtain ⟨hrsi, hrdx, hi, hst, hinv, -, -, -, hscr, hdf⟩ := hpre'
  have hok := hinv.ok
  have h1 := hst.1
  have h2 := hst.2.1
  -- The layout's arithmetic.
  have hiH : i < y.H := lt_of_lt_of_le hi hok.rows_le
  have hwp := hok.wp_lt
  have htp := hok.tp_lt
  have hhp := hok.hp_lt
  have h2lv := hok.lv_eq
  have hlv : y.lv < 64 := by
    by_contra hc
    have : 2 ^ 64 ≤ 2 ^ y.lv := Nat.pow_le_pow_right (by decide) (by omega)
    have := y.wp.isLt
    omega
  have hP : 0 < 2 ^ y.lv := Nat.two_pow_pos _
  have hrow : (i + 1) * 2 ^ y.lv ≤ y.tl := (Nat.le_div_iff_mul_le hP).mp hi
  have hrow' : i * 2 ^ y.lv + 2 ^ y.lv ≤ y.tl := by rw [Nat.succ_mul] at hrow; exact hrow
  -- The entry's environment.
  let E := entryEnv y i m
  have hw : ∀ (r o : Nat) (a : BitVec 64) (v : Nat), E.base r + BitVec.ofNat 64 o = a →
      (a, v) ∈ y.words → E.load r o 8 = BitVec.ofNat 64 v :=
    fun r o a v he hm ↦ load_of_wordAt' (he ▸ hinv.words _ hm)
  have lHV : E.load 1 0 8 = y.highV := by
    rw [hw 1 0 y.mc y.highV.toNat (BitVec.add_zero _) (by simp [MleLayout.words]), BitVec.ofNat_toNat,
      BitVec.setWidth_eq]
  have lLV : E.load 1 8 8 = y.lowV := by
    rw [hw 1 8 (y.mc + 8#64) y.lowV.toNat rfl (by simp [MleLayout.words]), BitVec.ofNat_toNat,
      BitVec.setWidth_eq]
  have lTP : E.load 1 16 8 = y.tp := by
    rw [hw 1 16 (y.mc + 16#64) y.tp.toNat rfl (by simp [MleLayout.words]), BitVec.ofNat_toNat,
      BitVec.setWidth_eq]
  have lTL : E.load 1 24 8 = BitVec.ofNat 64 y.tl := hw 1 24 (y.mc + 24#64) _ rfl
    (by simp [MleLayout.words])
  have lLVP : E.load 1 32 8 = y.lvp := by
    rw [hw 1 32 (y.mc + 32#64) y.lvp.toNat rfl (by simp [MleLayout.words]), BitVec.ofNat_toNat,
      BitVec.setWidth_eq]
  have lHP : E.load 2 0 8 = y.hp := by
    rw [hw 2 0 (y.highV + 8#64) y.hp.toNat (BitVec.add_zero _) (by simp [MleLayout.words]),
      BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have lH : E.load 2 8 8 = BitVec.ofNat 64 y.H := hw 2 8 (y.highV + 16#64) _
    (by show y.highV + 8#64 + BitVec.ofNat 64 8 = _; bv_omega) (by simp [MleLayout.words])
  have lWP : E.load 4 0 8 = y.wp := by
    rw [hw 4 0 (y.lowV + 8#64) y.wp.toNat (BitVec.add_zero _) (by simp [MleLayout.words]),
      BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have lW8 : E.load 4 8 8 = BitVec.ofNat 64 y.W8 := hw 4 8 (y.lowV + 16#64) _
    (by show y.lowV + 8#64 + BitVec.ofNat 64 8 = _; bv_omega) (by simp [MleLayout.words])
  have lLvB : E.load 3 0 1 = BitVec.ofNat 64 y.lv :=
    load_of_wordAt' (by rw [show E.base 3 = y.lvp from rfl, BitVec.add_zero]; exact hinv.lv_byte)
  have hrdx' : reg m .rdx = BitVec.ofNat 64 i := by
    rw [← hrdx, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  -- The entry's values.
  have hlt : ∀ {a : Nat}, a ≤ y.tl → a < 2 ^ 64 := fun h ↦ by omega
  have eLo : loS.eval E = BitVec.ofNat 64 (i * 2 ^ y.lv) :=
    shl_lv hlv lLvB hrdx' (hlt (by omega))
  have eHi : hiS.eval E = BitVec.ofNat 64 ((i + 1) * 2 ^ y.lv) := by
    refine shl_lv hlv lLvB ?_ (hlt hrow)
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
    show reg m .rdx + _ = _
    rw [hrdx', BitVec.ofNat_add]
  have eLen : lenS.eval E = BitVec.ofNat 64 (2 ^ y.lv) := by
    show BinOp.apply .sub .W64 (hiS.eval E) (loS.eval E) = _
    rw [eHi, eLo]
    simp only [BinOp.apply, low_W64, ext_W64]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub_of_le (by
      rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hlt (by omega)),
        Nat.mod_eq_of_lt (hlt hrow)]
      exact Nat.mul_le_mul_right _ (by omega))]
    simp only [BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (hlt hrow), Nat.mod_eq_of_lt (hlt (by omega)),
      Nat.mod_eq_of_lt (hlt (by omega)), Nat.succ_mul]
    omega
  have hW8 : y.W8 < 2 ^ 64 := by omega
  have hTL : y.tl ≤ 2 ^ 61 := by omega
  have hH : y.H < 2 ^ 64 := by omega
  have eW8 : w8S.eval E = BitVec.ofNat 64 y.W8 := lW8
  have eShr : (Sym.bin .shr .W64 lenS (.lit 3)).eval E = BitVec.ofNat 64 y.W8 := by
    show BinOp.apply .shr .W64 (lenS.eval E) (BitVec.ofNat 64 3) = _
    rw [eLen]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [show shiftCount .W64 (BitVec.ofNat 64 3) = 3 from rfl]
    apply BitVec.eq_of_toNat_eq
    show (BitVec.ofNat 64 (2 ^ y.lv) >>> 3).toNat = _
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hW8, h2lv]
    omega
  have eR10 : r10S.eval E = BitVec.ofNat 64 y.W8 := by
    have hc : (SBool.not (.cmp .ult .W64 (.bin .shr .W64 lenS (.lit 3)) w8S)).eval E = true := by
      show (!(CmpOp.apply .ult .W64 ((Sym.bin .shr .W64 lenS (.lit 3)).eval E) (w8S.eval E))) = true
      rw [eShr, eW8]
      simp [CmpOp.apply, BitVec.ult]
    show (if (SBool.not (.cmp .ult .W64 (.bin .shr .W64 lenS (.lit 3)) w8S)).eval E then
      w8S.eval E else (Sym.bin .shr .W64 lenS (.lit 3)).eval E) = _
    simp only [hc, ↓reduceIte, eW8]
  have hc0 : (SBool.not (.cmp .ult .W64 (.reg .rdx) (.load 2 8 8))).eval E = false := by
    show (!(CmpOp.apply .ult .W64 (reg m .rdx) (E.load 2 8 8))) = false
    rw [hrdx', lH]
    simp [CmpOp.apply, BitVec.ult]
    omega
  have hc1 : (SBool.cmp .ult .W64 hiS loS).eval E = false := by
    show CmpOp.apply .ult .W64 (hiS.eval E) (loS.eval E) = false
    rw [eHi, eLo]
    have e : (i + 1) * 2 ^ y.lv = i * 2 ^ y.lv + 2 ^ y.lv := Nat.succ_mul i (2 ^ y.lv)
    simp [CmpOp.apply, BitVec.ult]
    omega
  have hc2 : (SBool.and (.not (.cmp .ult .W64 hiS (.load 1 24 8)))
      (.not (.cmp .eq .W64 hiS (.load 1 24 8)))).eval E = false := by
    show ((!(CmpOp.apply .ult .W64 (hiS.eval E) (E.load 1 24 8))) &&
      !(CmpOp.apply .eq .W64 (hiS.eval E) (E.load 1 24 8))) = false
    rw [eHi, lTL]
    simp only [CmpOp.apply, low_W64]
    by_cases he : (i + 1) * 2 ^ y.lv = y.tl
    · rw [he]
      simp
    · have : BitVec.ofNat 64 ((i + 1) * 2 ^ y.lv) ≠ BitVec.ofNat 64 y.tl := fun h ↦ he (by
        have := congrArg BitVec.toNat h
        rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hlt hrow),
          Nat.mod_eq_of_lt (hlt le_rfl)] at this)
      simp [BitVec.ult]
      omega
  have hc3 : (SBool.not (.cmp .eq .W64 lenS (.bin .mul .W64 w8S (.lit 8)))).eval E = false := by
    show (!(CmpOp.apply .eq .W64 (lenS.eval E) (BinOp.apply .mul .W64 (w8S.eval E) (BitVec.ofNat 64 8)))) = false
    rw [eLen, eW8]
    simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64]
    rw [← BitVec.ofNat_mul, h2lv, Nat.mul_comm]
    simp
  have hc4 : (SBool.cmp .eq .W64 (.bin .and .W64 r10S r10S) (.lit 0)).eval E = decide (y.W8 = 0) := by
    show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (r10S.eval E) (r10S.eval E)) (BitVec.ofNat 64 0) = _
    rw [eR10]
    simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self]
    by_cases h0 : y.W8 = 0
    · simp [h0]
    · have : BitVec.ofNat 64 y.W8 ≠ BitVec.ofNat 64 0 := fun h ↦ h0 (by
        have := congrArg BitVec.toNat h
        rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hW8] at this)
      simp [h0, this]
  -- The entry's regions: mapped, not wrapping, the frame apart from the others.
  have hmw : ∀ (a : BitVec 64) (n : Nat), (∀ j < n, ∃ v, (a + BitVec.ofNat 64 (8 * j), v) ∈ y.words) →
      Mapped m.dmem a (8 * n) ∧ ∀ t < 8 * n, EvalJ y (a + BitVec.ofNat 64 t) := fun a n h ↦ by
    refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩ <;> obtain ⟨v, hv⟩ := h (t / 8) (by omega)
    · have := (hinv.words _ hv).1 (t % 8) (Nat.mod_lt _ (by decide))
      rwa [BitVec.add_assoc, ← BitVec.ofNat_add, show 8 * (t / 8) + t % 8 = t by omega] at this
    · have := inRange_self_add (a := a + BitVec.ofNat 64 (8 * (t / 8))) (n := 8) (i := t % 8)
        (Nat.mod_lt _ (by decide)) (by decide)
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 8 * (t / 8) + t % 8 = t by omega] at this
      exact .inr (.inl ⟨_, hv, this⟩)
  have wMC : ∀ j < 5, ∃ v, (y.mc + BitVec.ofNat 64 (8 * j), v) ∈ y.words := fun j hj ↦ by
    interval_cases j
    · exact ⟨y.highV.toNat, by simp [MleLayout.words]⟩
    · exact ⟨y.lowV.toNat, by simp [MleLayout.words]⟩
    · exact ⟨y.tp.toNat, by simp [MleLayout.words]⟩
    · exact ⟨y.tl, by simp [MleLayout.words]⟩
    · exact ⟨y.lvp.toNat, by simp [MleLayout.words]⟩
  have wHV : ∀ j < 2, ∃ v, (y.highV + 8#64 + BitVec.ofNat 64 (8 * j), v) ∈ y.words := fun j hj ↦ by
    interval_cases j
    · exact ⟨y.hp.toNat, by simp [MleLayout.words]⟩
    · exact ⟨y.H, by
        rw [show y.highV + 8#64 + BitVec.ofNat 64 (8 * 1) = y.highV + 16#64 by bv_omega]
        simp [MleLayout.words]⟩
  have wLV : ∀ j < 2, ∃ v, (y.lowV + 8#64 + BitVec.ofNat 64 (8 * j), v) ∈ y.words := fun j hj ↦ by
    interval_cases j
    · exact ⟨y.wp.toNat, by simp [MleLayout.words]⟩
    · exact ⟨y.W8, by
        rw [show y.lowV + 8#64 + BitVec.ofNat 64 (8 * 1) = y.lowV + 16#64 by bv_omega]
        simp [MleLayout.words]⟩
  obtain ⟨-, -, gMC, gHV, gLV⟩ := hinv.groups_noWrap
  have hfr : ∀ p, InRange (rspOf m - 24#64) 32 p → scratchRet m S p := fun p hp ↦ by
    unfold scratchRet InRange at *
    bv_omega
  have hfnw : (rspOf m - 24#64).toNat + 32 ≤ 2 ^ 64 := by bv_omega
  have hap : ∀ {a : BitVec 64} {n : Nat}, 0 < n → (∀ t < n, EvalJ y (a + BitVec.ofNat 64 t)) →
      Apart (rspOf m - 24#64) 32 a n := fun hn h ↦
    apart_of_not_inRange hfnw (by decide) hn fun t ht hin ↦ (hscr _ (hfr _ hin)).1 (h t ht)
  have hiNW : (hiAddr y i).toNat + 24 ≤ 2 ^ 64 := by
    unfold hiAddr
    rw [toNat_add_ofNat _ _ (by omega)]
    omega
  have hiJ : ∀ t < 24, EvalJ y (hiAddr y i + BitVec.ofNat 64 t) := fun t ht ↦
    .inl (.inl (inRange_off hhp (by omega)))
  have hwf : E.WFRo := by
    refine Env.wf_of_ro ⟨⟨fun t ht ↦ ?_, hfnw⟩, ⟨(hmw _ _ wMC).1, gMC⟩, ⟨(hmw _ _ wHV).1, ?_⟩,
      ⟨hinv.lv_byte.1, by have := y.lvp.isLt; show y.lvp.toNat + 1 ≤ 2 ^ 64; omega⟩,
      ⟨(hmw _ _ wLV).1, ?_⟩, ⟨fun t ht ↦ ?_, hiNW⟩, trivial⟩ ?_
    · have := hst.2.2 (S - 24 + t) (by omega)
      rwa [show rspOf m - BitVec.ofNat 64 S + BitVec.ofNat 64 (S - 24 + t) =
        rspOf m - 24#64 + BitVec.ofNat 64 t by bv_omega] at this
    · show (y.highV + 8#64).toNat + 16 ≤ 2 ^ 64
      rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, toNat_add_ofNat _ _ (by omega)]
      omega
    · show (y.lowV + 8#64).toNat + 16 ≤ 2 ^ 64
      rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, toNat_add_ofNat _ _ (by omega)]
      omega
    · show (m.dmem.get? (hiAddr y i + BitVec.ofNat 64 t)).isSome
      unfold hiAddr
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hinv.high_mapped _ (by omega)
    · intro r r' b b' n n' hro hne h1 h2
      have hr : r < 6 := (List.getElem?_eq_some_iff.mp h1).1
      have hr' : r' < 6 := (List.getElem?_eq_some_iff.mp h2).1
      replace hro : r ∉ [1, 2, 3, 4, 5] := hro
      interval_cases r <;> try (exact (hro (by decide)).elim)
      interval_cases r' <;>
        simp only [E, Env.ofMachine_regions, entryRegions, List.getElem?_cons_zero,
          List.getElem?_cons_succ, Option.some.injEq, Prod.mk.injEq] at h1 h2 <;>
        obtain ⟨rfl, rfl⟩ := h1 <;> obtain ⟨rfl, rfl⟩ := h2
      · exact absurd rfl hne
      · exact hap (by decide) (hmw _ _ wMC).2
      · exact hap (by decide) (hmw _ _ wHV).2
      · exact hap (by decide) fun t ht ↦ .inr (.inr (.inl (inRange_self_add ht (by decide))))
      · exact hap (by decide) (hmw _ _ wLV).2
      · exact hap (by decide) hiJ
  have hin : EnvIn Rd Wr E := EnvIn.of ⟨rwIn fun t ht ↦ ha.stk _ (hfr _ (inRange_self_add ht (by decide))),
    roIn (ro := [1, 2, 3, 4, 5]) (by decide) fun t ht ↦ ha.rd _ ((hmw _ _ wMC).2 t ht),
    roIn (ro := [1, 2, 3, 4, 5]) (by decide) fun t ht ↦ ha.rd _ ((hmw _ _ wHV).2 t ht),
    roIn (ro := [1, 2, 3, 4, 5]) (by decide) fun t ht ↦ ha.rd _ (.inr (.inr (.inl (inRange_self_add ht (by decide))))),
    roIn (ro := [1, 2, 3, 4, 5]) (by decide) fun t ht ↦ ha.rd _ ((hmw _ _ wLV).2 t ht),
    roIn (ro := [1, 2, 3, 4, 5]) (by decide) fun t ht ↦ ha.rd _ (hiJ t ht), trivial⟩
  have hm : Match E entryS m := by
    have h0 := match_ofMachine_ro (m := m) (regions := entryRegions y i m) (vars := fun _ ↦ 0)
      (ret := 0) (ro := [1, 2, 3, 4, 5]) (sregions := [32, 40, 16, 1, 16, 24])
      (known := [(.rsp, .ptr 0 24), (.rsi, .ptr 1 0)]) (labels := []) (bounds := [])
      (aliases := [(.load 1 0 8, 2, -8), (.load 1 32 8, 3, 0), (.load 1 8 8, 4, -8), (highA, 5, 0)])
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ⟨?_, ?_, trivial⟩ trivial trivial ⟨?_, ?_, ?_, ?_, trivial⟩
    · unfold entryS accS initRo
      exact ((h0.withVReg .mm1 (vecOk_vreg .mm1)).withVReg .mm2 (vecOk_vreg .mm2)).withVReg .mm3
        (vecOk_vreg .mm3)
    · show rspOf m = rspOf m - 24#64 + BitVec.ofInt 64 24
      rw [show BitVec.ofInt 64 24 = 24#64 from rfl, BitVec.sub_add_cancel]
    · show reg m .rsi = y.mc + BitVec.ofInt 64 0
      rw [hrsi, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    · show E.load 1 0 8 = y.highV + 8#64 + BitVec.ofInt 64 (-8)
      rw [lHV, BitVec.add_assoc, show (8#64 : BitVec 64) + BitVec.ofInt 64 (-8) = 0#64 by decide,
        BitVec.add_zero]
    · show E.load 1 32 8 = y.lvp + BitVec.ofInt 64 0
      rw [lLVP, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    · show E.load 1 8 8 = y.lowV + 8#64 + BitVec.ofInt 64 (-8)
      rw [lLV, BitVec.add_assoc, show (8#64 : BitVec 64) + BitVec.ofInt 64 (-8) = 0#64 by decide,
        BitVec.add_zero]
    · show highA.eval E = hiAddr y i + BitVec.ofInt 64 0
      simp only [highA, Sym.eval, BinOp.apply, low_W64, ext_W64]
      show E.load 2 0 8 + (reg m .rdx + reg m .rdx * BitVec.ofNat 64 2) * BitVec.ofNat 64 8 = _
      rw [lHP, hrdx', show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, hiAddr]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
  -- What a state after `b5` or `b8` holds.
  have hWA : WordAt m.dmem (hiAddr y i) 24 (word192 m.dmem (hiAddr y i)).toNat := by
    refine ⟨fun t ht ↦ ?_, ?_⟩
    · unfold hiAddr
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hinv.high_mapped _ (by omega)
    · rw [word192, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by
        have := ProverX64V3Clmul.Pool.GPowers.wordOf_lt m.dmem (hiAddr y i) 24
        norm_num at this ⊢
        exact this)]
  have hlimb : ∀ j < 3, E.load 5 (8 * j) 8 = (word192 m.dmem (hiAddr y i)).extractLsb' (64 * j) 64 :=
    fun j hj ↦ by rw [load_eq_wordOf]; exact lane_of_wordAt24 hWA j hj
  have hpost : ∀ (Sx : SState) (d : MachineData), Match E Sx d → Sx.mem = entryMem →
      Sx.reg .rsp = some (.ptr 0 0) → Sx.reg .rcx = some (.load 5 16 8) →
      keepsAll Sx keptRegs = true → Sx.vreg .mm0 = some highL → Sx.vreg .mm1 = some zeroL →
      Sx.vreg .mm2 = some zeroL → Sx.vreg .mm3 = some zeroL →
      RegsAt y i m d ∧ AccIn d.zmms (fun _ ↦ 0#256) ∧ MemAt S m d.dmem ∧ d.df = false := by
    intro Sx d hmd hmem hsp hcx hkeep hv0 hv1 hv2 hv3
    have hreg : ∀ r v, Sx.reg r = some v → reg d r = v.eval E := fun r v hv ↦ hmd.regs r v hv
    have hz : ∀ (X : RegMm), Sx.vreg X = some zeroL → ∀ j < 4, lane64 (d.zmms.get512 X) j =
        lane64 (0#256) j := fun X hv j hj ↦ by
      rw [hmd.vregs X _ hv j (show 64 * j < 512 by omega), vlaneAt_zeroL, lane64_zero256]
      rfl
    refine ⟨⟨fun r hr ↦ reg_of_keepsAll hreg hkeep hr, ?_, ?_, ?_, ?_⟩,
      fun j hj ↦ ⟨hz _ hv3 j hj, hz _ hv2 j hj, hz _ hv1 j hj⟩, ⟨fun p hp ↦ ?_, hmd.kept_ro hwf⟩, ?_⟩
    · show reg d .rsp = _
      rw [hreg _ _ hsp]
      show rspOf m - 24#64 + BitVec.ofInt 64 0 = _
      rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    · rw [hreg _ _ hcx]
      exact hlimb 2 (by decide)
    · rw [hmd.vregs .mm0 _ hv0 0 (by decide)]
      exact hlimb 0 (by decide)
    · rw [hmd.vregs .mm0 _ hv0 1 (by decide)]
      exact hlimb 1 (by decide)
    · refine hmd.get?_mem0_ro hwf fun ⟨w, hw, b, sz, hb, hb1, hb2⟩ ↦ hp ?_
      rw [hmem] at hw
      simp only [entryMem, List.mem_cons, List.not_mem_nil, or_false] at hw
      have hb0 : b = rspOf m - 24#64 := by
        rcases hw with rfl | rfl <;> exact (by simpa [E, entryRegions] using hb.symm : _ ∧ _).1
      subst hb0
      unfold scratch InRange
      rcases hw with rfl | rfl <;> simp only at hb1 hb2 <;> bv_omega
    · rw [hmd.df]
      exact hdf
  have hentry : Kraken.label! mleEval = Host.addrOf (k + b0Offset) := by
    rw [show mleEval = entryLabel from rfl, hp.label entry_at]
    rfl
  rw [hentry]
  refine exec_atIn (b0_in_code.trans hp.1 (List.cons_ne_nil _ _)) c0.run hwf hin
    (fun _ h ↦ by rw [c0_out.1] at h; cases h) rfl hm fun s0 hm0 hpc0 ↦ ?_
  rw [c0_out.1] at hpc0
  have hpc0' := pc_cond_false hpc0 hc0
  rw [Nat.add_assoc, b0_next] at hpc0'
  refine exec_atIn (b1_in_code.trans hp.1 (List.cons_ne_nil _ _)) c1.run hwf hin
    (fun _ h ↦ by rw [c1_exit] at h; cases h) hpc0' hm0 fun s1 hm1 hpc1 ↦ ?_
  rw [c1_exit] at hpc1
  have hpc1' := pc_cond_false hpc1 hc1
  rw [Nat.add_assoc, b1_next] at hpc1'
  refine exec_atIn (b2_in_code.trans hp.1 (List.cons_ne_nil _ _)) c2.run hwf hin
    (fun _ h ↦ by rw [c2_exit] at h; cases h) hpc1' hm1 fun s2 hm2 hpc2 ↦ ?_
  rw [c2_exit] at hpc2
  have hpc2' := pc_cond_false hpc2 hc2
  rw [Nat.add_assoc, b2_next] at hpc2'
  refine exec_atIn (b3_in_code.trans hp.1 (List.cons_ne_nil _ _)) c3.run hwf hin
    (fun _ h ↦ by rw [c3_exit] at h; cases h) hpc2' hm2 fun s3 hm3 hpc3 ↦ ?_
  rw [c3_exit] at hpc3
  have hpc3' := pc_cond_false hpc3 hc3
  rw [Nat.add_assoc, b3_next] at hpc3'
  refine exec_atIn (b4_in_code.trans hp.1 (List.cons_ne_nil _ _)) c4.run hwf hin
    (fun _ h ↦ by rw [c4_exit] at h; cases h) hpc3' hm3 fun s4 hm4 hpc4 ↦ ?_
  rw [c4_exit] at hpc4
  -- To `L8`: with no chunk through `b8`, else through `b5` and the loop.
  have hL8 : Eventually (step1Acc Rd Wr Host.exe) (AtL8 k S y i m) s4 := by
    by_cases hW : y.W8 = 0
    · have hpc4' := pc_cond_true hpc4 (by rw [hc4, decide_eq_true hW])
      rw [hp.label label_5_at, show label_5Offset = b8Offset by decide] at hpc4'
      obtain ⟨hx, hcx, hsp, hkeep, hmem, hv0, hv1, hv2, hv3⟩ := c8_out
      refine exec_atIn (b8_in_code.trans hp.1 (List.cons_ne_nil _ _)) c8.run hwf hin
        (fun _ h ↦ by rw [hx] at h; cases h) hpc4' hm4 fun s8 hm8 hpc8 ↦ ?_
      rw [hx] at hpc8
      simp only [PcOk] at hpc8
      rw [Nat.add_assoc, b8_next] at hpc8
      obtain ⟨hr, hacc, hmA, hdA⟩ := hpost _ _ hm8 hmem hsp hcx hkeep hv0 hv1 hv2 hv3
      refine .done _ ⟨hpc8, hr, ?_, hmA, hdA⟩
      rw [hW]
      exact hacc
    · have hpc4' := pc_cond_false hpc4 (by rw [hc4, decide_eq_false hW])
      rw [Nat.add_assoc, b4_next] at hpc4'
      obtain ⟨hx, hax, hdx, h10, hcx, hsp, hkeep, hmem, hv0, hv1, hv2, hv3⟩ := c5_out
      refine exec_atIn (b5_in_code.trans hp.1 (List.cons_ne_nil _ _)) c5.run hwf hin
        (fun _ h ↦ by rw [hx] at h; cases h) hpc4' hm4 fun s5 hm5 hpc5 ↦ ?_
      rw [hx] at hpc5
      simp only [PcOk] at hpc5
      rw [Nat.add_assoc, b5_next] at hpc5
      obtain ⟨hr, hacc, hmA, hdA⟩ := hpost _ _ hm5 hmem hsp hcx hkeep hv0 hv1 hv2 hv3
      have hreg : ∀ r v, c5.out.reg r = some v → reg s5.data r = v.eval E :=
        fun r v hv ↦ hm5.regs r v hv
      refine loop_run hp hpre ha y.W8 0 s5 rfl ⟨hpc5, ?_, ?_, ?_, by omega, hr, hacc, hmA, hdA⟩
      · rw [hreg _ _ hax]
        show BitVec.ofNat 64 32 + (E.load 1 16 8 + loS.eval E * BitVec.ofNat 64 8) = _
        rw [lTP, eLo]
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_ofNat]
        omega
      · rw [hreg _ _ hdx]
        show BitVec.ofNat 64 160 + E.load 4 0 8 = _
        rw [lWP, BitVec.add_comm]
      · rw [hreg _ _ h10, eR10]
        rfl
  exact Eventually.bindR hL8 fun s8 h8 ↦ Eventually.bindR (l8_run hp hpre ha h8) fun s9 h9 ↦
    Eventually.bindR (mid_run hp h9) fun s10 h10 ↦ store_run hp hpre ha hS h10

end

end ProverX64V3Clmul.Pool.MleEvalPar.Eval
