module

public import X86.Pilot.CovFillWalks

/-!
# `coverage::sorted_firsts`: the fill loop, a turn

`turn`: from the head with `order[t] = t` below `i`, one turn writes `order[i] = i` and reaches the head again
(`At2H.next`: the element moved, its word in the heap range) or, at `i + 1 = n`, the call to `from_elem` with the
whole block filled.
-/

namespace X86.Pilot.CovFill

open X86 X86.Sym X86.Cfg X86.Code.F.Coverage_sorted_firsts

@[expose] public section

/-- The loop's facts: `i < n`, `8 n` a size, `order[t] = t` below `i`. -/
def Fill (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  (g 19).toNat < (g Reg64.rdx.idx).toNat ∧ (g Reg64.rdx.idx).toNat * 8 < 2 ^ 64 ∧
    ∀ t < (g 19).toNat, word d.dmem (g 18 + BitVec.ofNat 64 (8 * t)) = BitVec.ofNat 64 t

/-- The block filled: `order[t] = t` below `n`. -/
def Filled (g : Nat → BitVec 64) (st : MachineState) : Prop :=
  ∀ t < (g Reg64.rdx.idx).toNat, word st.data.dmem (g 18 + BitVec.ofNat 64 (8 * t)) = BitVec.ofNat 64 t

theorem add1_toNat {x : BitVec 64} (h : x.toNat + 1 < 2 ^ 64) :
    (BinOp.apply .add .W64 x (BitVec.ofNat 64 1)).toNat = x.toNat + 1 := by
  simp only [Nat.reducePow] at h
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  omega

theorem mul8_toNat {x : BitVec 64} (h : x.toNat * 8 < 2 ^ 64) :
    (BinOp.apply .mul .W64 x (BitVec.ofNat 64 8)).toNat = x.toNat * 8 := by
  simp only [Nat.reducePow] at h
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  omega

theorem elt_toNat {a b : BitVec 64} (h : a.toNat + b.toNat * 8 < 2 ^ 64) :
    (BinOp.apply .add .W64 a (BinOp.apply .mul .W64 b (BitVec.ofNat 64 8))).toNat = a.toNat + b.toNat * 8 := by
  simp only [Nat.reducePow] at h
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.reducePow,
    Nat.reduceMod]
  omega

section
variable [Host] {k : Nat} {m0 : MachineData} {O : List (BitVec 64 × Nat)}

theorem ev_var (env : Env) (j : Nat) : (Sym.var j).eval env = env.vars j := rfl
theorem ev_lit (env : Env) (n : Nat) : (Sym.lit n).eval env = BitVec.ofNat 64 n := rfl
theorem ev_bin (env : Env) (op : BinOp) (w : Width) (a b : Sym) :
    (Sym.bin op w a b).eval env = op.apply w (a.eval env) (b.eval env) := rfl


theorem vars_env (c : Cut) (k : Nat) (g : Nat → BitVec 64) (d : MachineData) : (c.envAt k g d).vars = g := rfl

/-- **A turn of the fill loop**. -/
theorem turn (hp : Placed code k) {g : Nat → BitVec 64} {st : MachineState} (hA : At2H k m0 176 O c21 Fill g st) :
    Eventually (step1 Host.exe) (fun st' => (∃ g', At2H k m0 176 O c21 Fill g' st' ∧
      (g' 19).toNat = (g 19).toNat + 1) ∨ Filled g st') st := by
  obtain ⟨hi, h8, hmem⟩ := hA.p
  have hb0 : (c21.regions g)[0]? = some (g 17, 184) := rfl
  have hb1 : (c21.regions g)[1]? = some (g 20, 8) := rfl
  have hH : c21.H k g st.data = [(g 18, (g Reg64.rdx.idx).toNat * 8)] := by
    show [((Sym.var 18).eval (c21.envAt k g st.data),
      ((Sym.bin .mul .W64 (.var Reg64.rdx.idx) (.lit 8)).eval (c21.envAt k g st.data)).toNat)] = _
    rw [show (Sym.bin .mul .W64 (.var Reg64.rdx.idx) (.lit 8)).eval (c21.envAt k g st.data) =
      BinOp.apply .mul .W64 (g Reg64.rdx.idx) (BitVec.ofNat 64 8) from rfl, mul8_toNat h8]
    rfl
  have hx : ((g 18, (g Reg64.rdx.idx).toNat * 8) : BitVec 64 × Nat) ∈ c21.H k g st.data := by
    rw [hH]
    exact List.mem_singleton_self _
  have hnw : (g 18).toNat + (g Reg64.rdx.idx).toNat * 8 ≤ 2 ^ 64 := hA.hnw _ hx
  have hal : g 20 = BinOp.apply .add .W64 (g 18) (BinOp.apply .mul .W64 (g 19) (BitVec.ofNat 64 8)) := by
    have := hA.m.aliases (eltS (.var 19)) 1 0 rfl
    rw [Env.base_eq (env := c21.envAt k g st.data) hb1, show BitVec.ofInt 64 0 = 0#64 from rfl,
      BitVec.add_zero] at this
    exact this.symm
  have h20 : (g 20).toNat = (g 18).toNat + (g 19).toNat * 8 := by
    rw [hal]
    exact elt_toNat (by omega)
  have hap0 : Apart (g 17) 184 (g 18) ((g Reg64.rdx.idx).toNat * 8) := by
    have h := hA.hout 0 _ _ hb0 rfl _ hx
    unfold SepH at h
    rcases h with h | h | h
    · omega
    · omega
    · exact h
  -- a leaf writing the frame below 184 and the element keeps the words below `i`
  have keep : ∀ {S : SState} {st' : MachineState} {lim : List (Nat × Nat × Nat)},
      Match (c21.envAt k g st.data) S st'.data → writesWithin S lim = true →
      (∀ q ∈ lim, (q.1 = 0 ∧ q.2.2 ≤ 184) ∨ q = (1, 0, 8)) → ∀ t < (g 19).toNat,
      word st'.data.dmem (g 18 + BitVec.ofNat 64 (8 * t)) = BitVec.ofNat 64 t := by
    intro S st' lim hm hlim hq t ht
    have hy : (g 18 + BitVec.ofNat 64 (8 * t)).toNat = (g 18).toNat + 8 * t := toNat_add_ofNat _ _ (by omega)
    rw [hA.keep_word hm hlim (by unfold NoWrap; omega) fun q hq' b nr hb => ?_]
    · exact hmem t ht
    · rw [hy]
      rcases hq q hq' with ⟨h0, hhi⟩ | rfl
      · rw [h0, hb0, Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        unfold Apart at hap0
        omega
      · simp only at hb
        rw [hb1, Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        omega
  -- the word a leaf wrote at the element
  have hat : g 18 + BitVec.ofNat 64 (8 * (g 19).toNat) = g 20 := by
    apply BitVec.eq_of_toNat_eq
    rw [toNat_add_ofNat _ _ (by omega), h20]
    omega
  have hv19 : (Sym.var 19).eval (c21.envAt k g st.data) = BitVec.ofNat 64 (g 19).toNat := by
    show g 19 = _
    simp
  refine hA.walk hp w21 (by walk_ret) ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st1 ⟨hm, hc, _⟩ => ?_, trivial⟩
  · have hc1 := hc.1
    change (!(CmpOp.apply .eq .W64 (g Reg64.rdx.idx) (BinOp.apply .add .W64 (g 19) (BitVec.ofNat 64 1)))) = true
      at hc1
    have hg19 : (g 19).toNat + 1 < 2 ^ 64 := by omega
    have hne : (g Reg64.rdx.idx).toNat ≠ (g 19).toNat + 1 := by
      intro h
      rw [← add1_toNat hg19] at h
      rw [BitVec.eq_of_toNat_eq h] at hc1
      simp [CmpOp.apply] at hc1
    have e19 := At2H.g'_eq (env := c21.envAt k g st.data) inf19
    have e20 := At2H.g'_eq (env := c21.envAt k g st.data) inf20
    have e18 := At2H.g'_eq (env := c21.envAt k g st.data) inf18
    have eN := At2H.g'_keep (env := c21.envAt k g st.data) infN
    have t19 : (At2H.g' σ21 c21 c21 w21.S0 (c21.envAt k g st.data) 19).toNat = (g 19).toNat + 1 := by
      rw [e19, ev_bin, ev_var, ev_lit, vars_env]
      exact add1_toNat hg19
    refine .done _ (.inl ⟨_, hA.next (B := c21) (P' := Fill) (σ0 := σ21) (p := 1) hm hpc ok21
      (fun q hq b n hb => ?_) (pw_one (by decide)) (At2H.aliases_of al21) ⟨?_, ?_, ?_⟩, t19⟩)
    · simp only [c21, List.mem_singleton] at hq
      subst hq
      simp only at hb
      rw [show (c21.regions (At2H.g' σ21 c21 c21 w21.S0 (c21.envAt k g st.data)))[1]? =
        some (At2H.g' σ21 c21 c21 w21.S0 (c21.envAt k g st.data) 20, 8) from rfl, Option.some.injEq,
        Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      rw [hH]
      refine ⟨_, rfl, ?_⟩
      have h1 := add1_toNat hg19
      have h2 : (At2H.g' σ21 c21 c21 w21.S0 (c21.envAt k g st.data) 20).toNat =
          (g 18).toNat + ((g 19).toNat + 1) * 8 := by
        rw [e20, eltS, ev_bin, ev_bin, ev_bin, ev_var, ev_var, ev_lit, ev_lit, vars_env,
          elt_toNat (by rw [h1]; omega), h1]
      unfold Within
      simp only
      omega
    · rw [t19, eN]
      show (g 19).toNat + 1 < (g Reg64.rdx.idx).toNat
      omega
    · rw [eN]
      exact h8
    · intro t ht
      rw [t19] at ht
      rw [e18]
      show word st'.data.dmem (g 18 + BitVec.ofNat 64 (8 * t)) = BitVec.ofNat 64 t
      rcases Nat.lt_or_ge t (g 19).toNat with h | h
      · exact keep hm lim21a (fun q hq => .inr (List.mem_singleton.mp hq)) t h
      · obtain rfl : t = (g 19).toNat := by omega
        rw [hat, leaf_word hm hA.wf hb1 (Nat.le_refl 8), ld21a, hv19]
  · have hc1 := hc.1
    change (!(CmpOp.apply .eq .W64 (g Reg64.rdx.idx) (BinOp.apply .add .W64 (g 19) (BitVec.ofNat 64 1)))) = false
      at hc1
    have hg19 : (g 19).toNat + 1 < 2 ^ 64 := by omega
    have heq : (g Reg64.rdx.idx).toNat = (g 19).toNat + 1 := by
      simp only [CmpOp.apply, low_W64, Bool.not_eq_false', beq_iff_eq] at hc1
      rw [hc1, add1_toNat hg19]
    refine .done _ (.inr fun t ht => ?_)
    rcases Nat.lt_or_ge t (g 19).toNat with h | h
    · refine keep hm lim21b (fun q hq => ?_) t h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · exact .inl ⟨rfl, by decide⟩
      · exact .inl ⟨rfl, by decide⟩
      · exact .inr rfl
    · obtain rfl : t = (g 19).toNat := by omega
      rw [hat, leaf_word hm hA.wf hb1 (Nat.le_refl 8), ld21b, hv19]

end

end

end X86.Pilot.CovFill
