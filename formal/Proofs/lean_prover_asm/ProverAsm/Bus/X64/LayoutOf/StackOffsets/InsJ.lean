module

public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.InsInner

/-!
# `insertion_sort_shift_left`: the inner compare and the insert

`j_step`: `is_less(tmp, v[h - 1])` (`lessJ_eval`); if so the inner loop one place left, else the
insert at `h`. `t_step`: `tmp` stored in the hole (`holeAt_perm`, `holeAt_sorted`), then the next
step or the return.
-/

namespace ProverAsm.Bus.X64.LayoutOf.StackOffsets.Ins

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Whir
open ProverX64V3Clmul.Verifier.StackOffsetsClosure0Closure04

set_option Elab.async false

@[expose] public section

sym_walk wJ := run code (jumpTable code) cuts j.i j.S

sym_walk wT := run code (jumpTable code) cuts t.i t.S

/-- The inner compare's flag byte, `is_less(tmp, v[h - 1])`. -/
def flagS : Sym :=
  .ite (.cmp .eq .W64 (.load 3 0 8) (.load 2 0 8))
    (.un .trunc .W32 (.bin .merge .W8 (.lit 0) (.ite (.cmp .ult .W64 (.var 22) (.var 25)) (.lit 1) (.lit 0))))
    (.un .trunc .W32 (.bin .merge .W8 (.lit 0)
      (.ite (.cmp .ult .W64 (.load 3 0 8) (.load 2 0 8)) (.lit 1) (.lit 0))))

/-- `is_less(tmp, v[h - 1])` as the inner loop's `test` and `jne` take it. -/
def lessJ : SBool := (SBool.cmp .eq .W8 (.bin .and .W8 flagS flagS) (.lit 0)).not

/-- The flag byte tested. -/
theorem lessJ_bool (e p q : Bool) :
    (!CmpOp.apply .eq .W8 (BinOp.apply .and .W8
      (if e = true then UnOp.apply .trunc .W32 (BinOp.apply .merge .W8 (BitVec.ofNat 64 0)
        (if p = true then BitVec.ofNat 64 1 else BitVec.ofNat 64 0))
      else UnOp.apply .trunc .W32 (BinOp.apply .merge .W8 (BitVec.ofNat 64 0)
        (if q = true then BitVec.ofNat 64 1 else BitVec.ofNat 64 0)))
      (if e = true then UnOp.apply .trunc .W32 (BinOp.apply .merge .W8 (BitVec.ofNat 64 0)
        (if p = true then BitVec.ofNat 64 1 else BitVec.ofNat 64 0))
      else UnOp.apply .trunc .W32 (BinOp.apply .merge .W8 (BitVec.ofNat 64 0)
        (if q = true then BitVec.ofNat 64 1 else BitVec.ofNat 64 0)))) (BitVec.ofNat 64 0)) =
      if e = true then p else q := by
  cases e <;> cases p <;> cases q <;> decide

/-- **The inner compare is the closure's key.** -/
theorem lessJ_eval [Kraken.Labels] {env : Env} {sizes : List Nat} {t r : Nat}
    (ht : t < 2 ^ 64) (hr : r < 2 ^ 64) (hst : sizes.getD t 0 < 2 ^ 64)
    (hsr : sizes.getD r 0 < 2 ^ 64) (h22 : env.vars 22 = BitVec.ofNat 64 t)
    (h25 : env.vars 25 = BitVec.ofNat 64 r) (h3 : env.load 3 0 8 = BitVec.ofNat 64 (sizes.getD r 0))
    (h2 : env.load 2 0 8 = BitVec.ofNat 64 (sizes.getD t 0)) :
    lessJ.eval env = decide (KeyLt sizes t r) := by
  have := lessC_eval (u := 25) ht hr hst hsr h22 h25 h3 h2
  simp only [lessC, SBool.eval, Sym.eval, h22, h25, h3, h2, less_bool] at this
  simp only [lessJ, flagS, SBool.eval, Sym.eval, h22, h25, h3, h2]
  rw [lessJ_bool]
  simpa using this

/-- The step's inner position, `-8 x` modulo `2^64`, as a distance. -/
theorem neg_toNat {x : Nat} (hx : x < 2 ^ 64) : (0#64 - BitVec.ofNat 64 (2 ^ 64 - x)).toNat = x := by
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
  simp only [BitVec.toNat_ofNat]
  omega

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ : RtState} {sizes xs : List Nat}
  {sp : BitVec 64} {m0 : MachineData} {g : Nat → BitVec 64} {st : MachineState}

/-- The edge from `j` to `i`: the inner position one place left, the store's address. -/
def σJI : List (Nat × Sym) :=
  [(26, .bin .add .W64 (.lit 18446744073709551608) (.var 26)),
    (27, .bin .add .W64 (.var 19) (.bin .add .W64 (.lit 18446744073709551608) (.var 26)))]

/-- The edge from `j` to `t`: the hole's address. -/
def σJT : List (Nat × Sym) :=
  [(32, .bin .add .W64 (.var 19) (.bin .add .W64 (.lit 18446744073709551608) (.var 26)))]

/-- **The inner compare**: less, the inner loop one place left; else the insert at `h`. -/
theorem j_step (hp : Placed code k) (hpre : Pre rt S σ sizes xs sp m0) (hS : 48 ≤ S)
    (hA : At2 k m0 48 (Out S m0) (Hs m0 xs.length) j (PJ rt σ sizes xs sp m0) g st) :
    Eventually (step1 Host.exe) (fun st' =>
      (∃ g', At2 k m0 48 (Out S m0) (Hs m0 xs.length) Ins.i (PI rt σ sizes xs m0) g' st' ∧
        g' 19 = g 19 ∧ (0#64 - g 26).toNat < (0#64 - g' 26).toNat) ∨
      ∃ g', At2 k m0 48 (Out S m0) (Hs m0 xs.length) t (PT rt σ sizes xs m0) g' st' ∧
        g' 19 = g 19) st := by
  obtain ⟨⟨hdf, hinv, h18⟩, i, L, q, hIn, hq1, hv, h25, hprev, h24, h28, h29⟩ := hA.p
  have hIn' := hIn
  obtain ⟨⟨hi1, hin, h19, h20, h21, hperm, hsort⟩, -, hqi, h26, h22, htmp, hbig⟩ := hIn
  have hlen : L.length = xs.length := hperm.length_eq
  have hnw := slice_nw hpre
  unfold NoWrap at hnw
  have hlenH : (holeAt L q i (L.getD q 0)).length = xs.length := by
    rw [holeAt_length (by omega) (by omega), hlen]
  have hsz := sizes_at hpre hS hA rfl rfl
  have hnws := hsz.1
  unfold NoWrap at hnws
  have hLt : L.getD i 0 < 2 ^ 64 := by omega
  have hLp : L.getD (q - 1) 0 < 2 ^ 64 := by omega
  have e22 : g 22 = BitVec.ofNat 64 (L.getD i 0) :=
    BitVec.eq_of_toNat_eq (by rw [h22, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hLt])
  have e25 : g 25 = BitVec.ofNat 64 (L.getD (q - 1) 0) :=
    BitVec.eq_of_toNat_eq (by rw [h25, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hLp])
  have hsget : ∀ {x}, x < sizes.length → UsizeAt st.data.dmem (sp + BitVec.ofNat 64 (8 * x))
      (sizes.getD x 0) := fun {x} hx => by rw [getD_eq hx]; exact hsz.2 x hx
  have hl2 : (j.envAt k g st.data).load 2 0 8 = BitVec.ofNat 64 (sizes.getD (L.getD i 0) 0) := by
    refine Coarsen.load_usize (b := g 28) (n := 8) rfl ?_
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, h28, e22, mul8_ofNat' (by omega)]
    exact hsget htmp
  have hl3 : (j.envAt k g st.data).load 3 0 8 = BitVec.ofNat 64 (sizes.getD (L.getD (q - 1) 0) 0) := by
    refine Coarsen.load_usize (b := g 29) (n := 8) rfl ?_
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, h29, e25, mul8_ofNat' (by omega)]
    exact hsget hprev
  have hless : lessJ.eval (j.envAt k g st.data) = decide (KeyLt sizes (L.getD i 0) (L.getD (q - 1) 0)) :=
    lessJ_eval hLt hLp (by rw [getD_eq htmp]; exact (hsz.2 _ htmp).1)
      (by rw [getD_eq hprev]; exact (hsz.2 _ hprev).1) e22 e25 hl3 hl2
  have h26n : g 26 = BitVec.ofNat 64 (2 ^ 64 - 8 * (i - (q + 1))) := h26
  have eq8 : BinOp.apply .add .W64 (g 19) (BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551608)
      (g 26)) = reg m0 .rdi + BitVec.ofNat 64 (8 * q) := by
    rw [addW, addW, h26n, neg8 (by omega), h19,
      show 8 * (i - (q + 1)) + 8 = 8 * (i - q) by omega, pos_of_neg (p := q) (by omega) (by omega)]
  have e26 : BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551608) (g 26) =
      BitVec.ofNat 64 (2 ^ 64 - 8 * (i - q)) := by
    rw [addW, h26n, neg8 (by omega)]
    congr 2; omega
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wJ ⟨trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- less: the inner loop one place left
    have hw : writesWithin wJ.S0 [] = true := by decide +kernel
    obtain ⟨hinv', hv'⟩ := leaf_fr hpre hS hA rfl hm hw (by decide) hinv hlenH hv
    have hl : KeyLt sizes (L.getD i 0) (L.getD (q - 1) 0) := by
      have : lessJ.eval (j.envAt k g st.data) = true := hc.1
      rw [hless] at this
      simpa using this
    have hk : Kept m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
    have e27 : gOf σJI (j.envAt k g st.data) 27 = reg m0 .rdi + BitVec.ofNat 64 (8 * q) := eq8
    refine .done _ (.inl ⟨_, hA.next (B := Ins.i) hm hpc (σ := σJI) (p := 2) (lim := [])
      (by decide +kernel)
      (fresh_ins hpre hS hk (show some (g 17, 56) = _ by rw [base17 hA])
        (show some (g 3, 16) = _ by rw [show (3 : Nat) = Reg64.rdx.idx from rfl, hA.fixed.regs .rdx])
        rfl (fun r b n hr hb => ?_) (fun r r2 b n b2 n2 hr hr2 hne hb hb2 => ?_))
      (fun q hq => ?_) (fun q hq => by cases hq)
      (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel) h))
        .inr)
      ⟨⟨(Coarsen.df_leaf hm).trans hdf, hinv', h18⟩, i, L, q, L.getD q 0,
        ⟨⟨hi1, hin, h19, h20, h21, hperm, hsort⟩, hq1, by omega, e26, h22, htmp,
          fun r h1 h2 => by
            rcases Nat.lt_or_eq_of_le h1 with h1 | h1
            · exact hbig r (by omega) h2
            · rw [← h1]; exact hl⟩,
        hv', h25, e27⟩, rfl, ?_⟩)
    · have hr3 := regions_lt (B := Ins.i.toCut) hb
      have : r = 2 := by simp [Ins.i, rs0] at hr3; omega
      subst this
      have hb' : (some (gOf σJI (j.envAt k g st.data) 27, 8) : Option (BitVec 64 × Nat)) =
        some (b, n) := hb
      rw [e27, Option.some.injEq, Prod.mk.injEq] at hb'
      obtain ⟨rfl, rfl⟩ := hb'
      exact ⟨by decide, (reg m0 .rdi, 8 * xs.length), by simp [areas], _, by omega, rfl⟩
    · have h1 := regions_lt (B := Ins.i.toCut) hb
      have h2 := regions_lt (B := Ins.i.toCut) hb2
      simp [Ins.i, rs0] at h1 h2
      omega
    · simp only [Ins.i, List.mem_singleton] at hq
      subst hq
      rw [Env.base_eq (env := Ins.i.envAt k (gOf σJI (j.envAt k g st.data)) st'.data)
        (b := gOf σJI (j.envAt k g st.data) 27) (n := 8) rfl,
        show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
      rfl
    · show (0#64 - g 26).toNat < (0#64 - BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551608)
        (g 26)).toNat
      rw [e26, h26n, neg_toNat (by omega), neg_toNat (by omega)]
      omega
  · -- not less: the insert at `q`
    have hw : writesWithin wJ.S1 [] = true := by decide +kernel
    obtain ⟨hinv', hv'⟩ := leaf_fr hpre hS hA rfl hm hw (by decide) hinv hlenH hv
    have hn : ¬KeyLt sizes (L.getD i 0) (L.getD (q - 1) 0) := by
      have : lessJ.eval (j.envAt k g st.data) = false := hc.1
      rw [hless] at this
      simpa using this
    have hk : Kept m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
    have e32 : gOf σJT (j.envAt k g st.data) 32 = reg m0 .rdi + BitVec.ofNat 64 (8 * q) := eq8
    refine .done _ (.inr ⟨_, hA.next (B := t) hm hpc (σ := σJT) (p := 2) (lim := [])
      (by decide +kernel)
      (fresh_ins hpre hS hk (show some (g 17, 56) = _ by rw [base17 hA])
        (show some (g 3, 16) = _ by rw [show (3 : Nat) = Reg64.rdx.idx from rfl, hA.fixed.regs .rdx])
        rfl (fun r b n hr hb => ?_) (fun r r2 b n b2 n2 hr hr2 hne hb hb2 => ?_))
      (fun q hq => ?_) (fun q hq => by cases hq)
      (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel) h))
        .inr)
      ⟨⟨(Coarsen.df_leaf hm).trans hdf, hinv', h18⟩, i, L, q, L.getD q 0,
        ⟨hi1, hin, h19, h20, h21, hperm, hsort⟩, by omega, hv', h22, e32, fun _ => hn,
        fun r h1 h2 => hbig r (by omega) h2⟩, rfl⟩)
    · have hr3 := regions_lt (B := t.toCut) hb
      have : r = 2 := by simp [t, rs0] at hr3; omega
      subst this
      have hb' : (some (gOf σJT (j.envAt k g st.data) 32, 8) : Option (BitVec 64 × Nat)) =
        some (b, n) := hb
      rw [e32, Option.some.injEq, Prod.mk.injEq] at hb'
      obtain ⟨rfl, rfl⟩ := hb'
      exact ⟨by decide, (reg m0 .rdi, 8 * xs.length), by simp [areas], _, by omega, rfl⟩
    · have h1 := regions_lt (B := t.toCut) hb
      have h2 := regions_lt (B := t.toCut) hb2
      simp [t, rs0] at h1 h2
      omega
    · simp only [t, List.mem_singleton] at hq
      subst hq
      rw [Env.base_eq (env := t.envAt k (gOf σJT (j.envAt k g st.data)) st'.data)
        (b := gOf σJT (j.envAt k g st.data) 32) (n := 8) rfl,
        show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
      rfl

/-- **The insert**: `tmp` in the hole, then the next step or the return. -/
theorem t_step {Stp : MachineState → Prop} (hp : Placed code k) (hpre : Pre rt S σ sizes xs sp m0) (hS : 48 ≤ S)
    (hA : At2 k m0 48 (Out S m0) (Hs m0 xs.length) t (PT rt σ sizes xs m0) g st) :
    Eventually (step1 Host.exe) (fun st' => Done Stp rt S σ sizes xs m0 st' ∨
      ∃ g', At2 k m0 48 (Out S m0) (Hs m0 xs.length) h (PH rt σ sizes xs m0) g' st' ∧
        (g 19).toNat < (g' 19).toNat) st := by
  obtain ⟨⟨hdf, hinv, h18⟩, i, L, q, y, hO, hqi, hv, h22, h32, hlo, hhi⟩ := hA.p
  obtain ⟨hi1, hin, h19, h20, h21, hperm, hsort⟩ := hO
  have hlen : L.length = xs.length := hperm.length_eq
  have hnw := slice_nw hpre
  unfold NoWrap at hnw
  have hlenH : (holeAt L q i y).length = xs.length := by
    rw [holeAt_length hqi (by omega), hlen]
  have hb2 : (t.envAt k g st.data).regions[2]? = some (reg m0 .rdi + BitVec.ofNat 64 (8 * q), 8) := by
    show some (g 32, 8) = _; rw [h32]
  have hset : (holeAt L q i y).set q (g 22).toNat = holeAt L q i (L.getD i 0) := by
    rw [holeAt_set hqi (by omega), h22]
  -- the step's result
  have hperm' : (holeAt L q i (L.getD i 0)).Perm xs := (holeAt_perm hqi (by omega)).trans hperm
  have hsort' := holeAt_sorted (sizes := sizes) hqi (by omega) hsort hlo hhi
  have hlen' : (holeAt L q i (L.getD i 0)).length = xs.length := hperm'.length_eq
  have e19 : g 19 = reg m0 .rdi + BitVec.ofNat 64 (8 * i) := h19
  have hlim : ∀ a, InLim (t.envAt k g st.data) [(2, 0, 8)] a →
      InRange (reg m0 .rdi) (8 * xs.length) a := fun a ⟨q', hq, b, sz, hb, h1, h2⟩ => by
    rw [List.mem_singleton] at hq
    subst hq
    rw [hb2, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    simp only at h1 h2
    rw [toNat_add_ofNat _ _ (by omega)] at h1 h2
    rw [inRange_iff hnw]
    omega
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wT ⟨trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- the return
    obtain ⟨hinv', hv'⟩ := leaf_store (v := 22) hpre hA hb2 (by rw [hlenH]; omega) hlenH hm
      (by decide +kernel) (by decide +kernel) hinv hv
    rw [hset] at hv'
    have hlast : i + 1 = xs.length := by
      have := hc.1
      simp only [SBool.eval, Sym.eval, eqW', addW, Coarsen.envAt_vars, beq_iff_eq] at this
      rw [e19, h18, bump8, BitVec.add_right_inj] at this
      have := congrArg BitVec.toNat this
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this
      omega
    obtain ⟨e1, e2, e3, e4⟩ := hA.exit hm hpc (lim := [(2, 0, 8)]) (by decide +kernel)
    rw [hlast, ← hlen', List.take_of_length_le le_rfl] at hsort'
    exact .done _ (.inl (.inl ⟨e1, e2, post_of hpre hS hA rfl rfl hlim e3
      (hA.kept.trans (hm.kept_ro hA.wf)) ((Coarsen.df_leaf hm).trans hdf) e4 hinv' hv' hperm' hsort'⟩))
  · -- the next step
    obtain ⟨hinv', hv'⟩ := leaf_store (v := 22) hpre hA hb2 (by rw [hlenH]; omega) hlenH hm
      (by decide +kernel) (by decide +kernel) hinv hv
    rw [hset] at hv'
    have hnext : i + 1 < xs.length := by
      have := hc.1
      simp only [SBool.eval, Sym.eval, eqW', addW, Coarsen.envAt_vars, beq_eq_false_iff_ne] at this
      rw [e19, h18, bump8] at this
      refine lt_of_le_of_ne (by omega) fun he => this ?_
      rw [show 8 * i + 8 = 8 * xs.length by omega]
    have hk : Kept m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
    have e19' : gOf σCH (t.envAt k g st.data) 19 = reg m0 .rdi + BitVec.ofNat 64 (8 * (i + 1)) := by
      show BinOp.apply .add .W64 (BitVec.ofNat 64 8) (g 19) = _
      rw [addW, e19, bump8, show 8 * i + 8 = 8 * (i + 1) by omega]
    have e20' : gOf σCH (t.envAt k g st.data) 20 = reg m0 .rdi + BitVec.ofNat 64 (8 * i) := by
      show BinOp.apply .add .W64 (BitVec.ofNat 64 8) (g 20) = _
      rw [addW, h20, bump8, show 8 * (i - 1) + 8 = 8 * i by omega]
    have e21' : gOf σCH (t.envAt k g st.data) 21 = BitVec.ofNat 64 (2 ^ 64 - 8 * i) := by
      show BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551608) (g 21) = _
      rw [addW, h21, neg8 (by omega), show 8 * (i - 1) + 8 = 8 * i by omega]
    refine .done _ (.inr ⟨_, hA.next (B := h) hm hpc (σ := σCH) (p := 2) (lim := [(2, 0, 8)])
      (by decide +kernel)
      (fresh_ins hpre hS hk (show some (g 17, 56) = _ by rw [base17 hA])
        (show some (g 3, 16) = _ by rw [show (3 : Nat) = Reg64.rdx.idx from rfl, hA.fixed.regs .rdx])
        rfl (fun r b n hr hb => ?_) (fun r r2 b n b2 n2 hr hr2 hne hb hb2 => ?_))
      (fun q hq => ?_) (fun q hq => by cases hq)
      (fun a h => h.elim (fun h => by
          rcases inLim_append.mp h with h | h
          · exact .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel) h)
          · exact .inr (hlim a h)) .inr)
      ⟨⟨(Coarsen.df_leaf hm).trans hdf, hinv', h18⟩, i + 1, holeAt L q i (L.getD i 0),
        ⟨by omega, by omega, e19', by rw [e20', Nat.add_sub_cancel],
          by rw [e21', Nat.add_sub_cancel], hperm', hsort'⟩, hv'⟩, ?_⟩)
    · have hr3 := regions_lt (B := h.toCut) hb
      have : r = 2 := by simp [h, rs0] at hr3; omega
      subst this
      have hb' : (some (gOf σCH (t.envAt k g st.data) 20, 16) : Option (BitVec 64 × Nat)) =
        some (b, n) := hb
      rw [e20', Option.some.injEq, Prod.mk.injEq] at hb'
      obtain ⟨rfl, rfl⟩ := hb'
      exact ⟨by decide, (reg m0 .rdi, 8 * xs.length), by simp [areas], _, by omega, rfl⟩
    · have h1 := regions_lt (B := h.toCut) hb
      have h2 := regions_lt (B := h.toCut) hb2
      simp [h, rs0] at h1 h2
      omega
    · simp only [h, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · rw [Env.base_eq (env := h.envAt k (gOf σCH (t.envAt k g st.data)) st'.data)
          (b := gOf σCH (t.envAt k g st.data) 20) (n := 16) rfl,
          show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
        rfl
      · rw [Env.base_eq (env := h.envAt k (gOf σCH (t.envAt k g st.data)) st'.data)
          (b := gOf σCH (t.envAt k g st.data) 20) (n := 16) rfl]
        show gOf σCH (t.envAt k g st.data) 19 = _
        rw [e19', e20', show BitVec.ofInt 64 8 = BitVec.ofNat 64 8 from rfl, addr_add,
          show 8 * i + 8 = 8 * (i + 1) by omega]
    · rw [e19', e19, toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]
      omega

end

end

end ProverAsm.Bus.X64.LayoutOf.StackOffsets.Ins
