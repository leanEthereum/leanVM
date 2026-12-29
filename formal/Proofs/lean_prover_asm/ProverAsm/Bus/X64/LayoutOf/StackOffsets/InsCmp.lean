module

public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.InsHead

/-!
# `insertion_sort_shift_left`: the outer compare

`c_step`: `is_less(tmp, v[i - 1])` (`lessC_eval`: the closure's key, `KeyLt`). If not, the step is
done (`v` unchanged, sorted one further): the next step, or the return (`post_of`). If so, the inner
loop at `p = i`.
-/

namespace ProverAsm.Bus.X64.LayoutOf.StackOffsets.Ins

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Whir
open ProverX64V3Clmul.Verifier.StackOffsetsClosure0Closure04

set_option Elab.async false

@[expose] public section

sym_walk wC := run code (jumpTable code) cuts c.i c.S

/-- `!is_less(tmp, v)` as the compiled compare computes it: `tmp` ghost 22, `v` ghost `u`, their
sizes' words regions 2 and 3. -/
def lessC (u : Nat) : SBool :=
  (SBool.cmp .eq .W8 (.ite (.cmp .eq .W64 (.load 3 0 8) (.load 2 0 8))
    (.un .trunc .W32 (.bin .merge .W8 (.lit 0) (.ite (.cmp .ult .W64 (.var 22) (.var u)) (.lit 1) (.lit 0))))
    (.un .trunc .W32 (.bin .merge .W8 (.lit 0)
      (.ite (.cmp .ult .W64 (.load 3 0 8) (.load 2 0 8)) (.lit 1) (.lit 0))))) (.lit 1)).not

/-- The flag's byte. -/
theorem less_bool (e p q : Bool) :
    CmpOp.apply .eq .W8 (if e = true then UnOp.apply .trunc .W32 (BinOp.apply .merge .W8
        (BitVec.ofNat 64 0) (if p = true then BitVec.ofNat 64 1 else BitVec.ofNat 64 0))
      else UnOp.apply .trunc .W32 (BinOp.apply .merge .W8 (BitVec.ofNat 64 0)
        (if q = true then BitVec.ofNat 64 1 else BitVec.ofNat 64 0))) (BitVec.ofNat 64 1) =
      if e = true then p else q := by
  cases e <;> cases p <;> cases q <;> decide

/-- **The compare is the closure's key.** -/
theorem lessC_eval [Kraken.Labels] {env : Env} {sizes : List Nat} {u t r : Nat}
    (ht : t < 2 ^ 64) (hr : r < 2 ^ 64) (hst : sizes.getD t 0 < 2 ^ 64)
    (hsr : sizes.getD r 0 < 2 ^ 64) (h22 : env.vars 22 = BitVec.ofNat 64 t)
    (hu : env.vars u = BitVec.ofNat 64 r) (h3 : env.load 3 0 8 = BitVec.ofNat 64 (sizes.getD r 0))
    (h2 : env.load 2 0 8 = BitVec.ofNat 64 (sizes.getD t 0)) :
    (lessC u).eval env = !decide (KeyLt sizes t r) := by
  simp only [lessC, SBool.eval, Sym.eval, h22, hu, h3, h2]
  rw [less_bool, eqW', ultW, ultW]
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ht, Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hst,
    Nat.mod_eq_of_lt hsr, beq_iff_eq]
  unfold KeyLt
  by_cases he : sizes.getD r 0 = sizes.getD t 0
  · have : BitVec.ofNat 64 (sizes.getD r 0) = BitVec.ofNat 64 (sizes.getD t 0) := by rw [he]
    simp only [this, ↓reduceIte]
    simp only [he, lt_self_iff_false, true_and, false_or]
  · have : BitVec.ofNat 64 (sizes.getD r 0) ≠ BitVec.ofNat 64 (sizes.getD t 0) := fun h => he (by
      have := congrArg BitVec.toNat h
      rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hst, Nat.mod_eq_of_lt hsr] at this)
    simp only [this, ↓reduceIte]
    congr 1
    apply decide_eq_decide.mpr
    omega

/-- The edge from `c` to `h`: the next step's pointers. -/
def σCH : List (Nat × Sym) :=
  [(19, .bin .add .W64 (.lit 8) (.var 19)), (20, .bin .add .W64 (.lit 8) (.var 20)),
    (21, .bin .add .W64 (.lit 18446744073709551608) (.var 21))]

/-- The edge from `c` to `i`: `v[i - 1]` to store at `i`, the inner position `0`. -/
def σCI : List (Nat × Sym) := [(25, .var 23), (26, .lit 0), (27, .var 19)]

/-- A byte in a range is its base plus an index. -/
theorem inRange_elim' {b a : BitVec 64} {n : Nat} (h : InRange b n a) :
    ∃ i < n, a = b + BitVec.ofNat 64 i :=
  ⟨(a - b).toNat, h, by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]⟩

/-- `8` further. -/
theorem bump8 (b : BitVec 64) (x : Nat) :
    BitVec.ofNat 64 8 + (b + BitVec.ofNat 64 x) = b + BitVec.ofNat 64 (x + 8) := by
  rw [BitVec.add_comm, BitVec.add_assoc, ← BitVec.ofNat_add]

/-- `-8` further, modulo `2^64`. -/
theorem neg8 {y : Nat} (h : y + 8 ≤ 2 ^ 64) :
    BitVec.ofNat 64 18446744073709551608 + BitVec.ofNat 64 (2 ^ 64 - y) =
      BitVec.ofNat 64 (2 ^ 64 - (y + 8)) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ : RtState} {sizes xs : List Nat}
  {sp : BitVec 64} {m0 : MachineData} {g : Nat → BitVec 64} {st : MachineState}

/-- **The return's postcondition**, from a cut whose only dirty range is the frame's 48 bytes and an
exit that writes only the slice besides: `v` holds `L`, a sorted permutation of `xs`. -/
theorem post_of {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    (hpre : Pre rt S σ sizes xs sp m0) (hS : 48 ≤ S)
    (hA : At2 k m0 48 (Out S m0) (Hs m0 xs.length) c P g st) (hrs0 : c.rs[0]? = some (17, 56))
    (hd : c.dirty = [(0, 0, 48)]) {lim : List (Nat × Nat × Nat)}
    (hlim : ∀ a, InLim (c.envAt k g st.data) lim a → InRange (reg m0 .rdi) (8 * xs.length) a)
    {d : MachineData} (hsv : Saved m0 d) (hk : Kept m0.dmem d.dmem) (hdf : d.df = false)
    (hso : SameOutside m0.dmem d.dmem (fun q => InLim (c.envAt k g st.data) (c.dirty ++ lim) q ∨
      Hs m0 xs.length g q ∨ Out S m0 q ∨ Unm m0 q))
    (hinv : rt.Inv σ d.dmem) {L : List Nat} (hv : UsizesAt d.dmem (reg m0 .rdi) L)
    (hperm : L.Perm xs) (hsort : L.Pairwise (KeyLe sizes)) : SortPost rt S σ sizes xs m0 d := by
  obtain ⟨hS0, hS1⟩ := stack_bounds hpre
  have hrt := (pre_parts hpre).1
  refine ⟨σ, L, LibcWitness.rtPost_frame hrt hsv hk hinv (hso.mono fun a h => ?_) fun l hl i hi =>
      ((pre_parts hpre).2.2.2.2.2.2.1.1 _ (List.mem_cons_self ..)).2.2 l hl i hi,
    fun a ha ho => ?_, rfl, hv, hperm, hsort, hdf⟩
  · rcases h with h | h | h | h
    · rw [hd] at h
      rcases inLim_append.mp h with h | h
      swap
      · exact .inr (.inr (.inl (hlim a h)))
      obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
      rw [List.mem_singleton] at hq
      subst hq
      have hb' : (c.regions g)[0]? = some (b, sz) := hb
      rw [Cut.regions_get, hrs0] at hb'
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb'
      obtain ⟨rfl, rfl⟩ := hb'
      rw [base17 hA, ProverAsm.Commit.X64.toNat_sub_ofNat (by omega)] at h1 h2
      refine .inr (.inl ?_)
      unfold scratch
      rw [inRange_iff (by rw [ProverAsm.Commit.X64.toNat_sub_ofNat hS0]; omega), ProverAsm.Commit.X64.toNat_sub_ofNat hS0]
      simp only at h1 h2
      omega
    · exact .inr (.inr (.inl h))
    · refine .inr (.inl ?_)
      unfold Out at h
      unfold scratch
      rw [inRange_iff (by rw [ProverAsm.Commit.X64.toNat_sub_ofNat hS0]; omega), ProverAsm.Commit.X64.toNat_sub_ofNat hS0] at h ⊢
      omega
    · exact .inr (.inr (.inr h))
  · obtain ⟨i, hi, rfl⟩ := inRange_elim' ha
    exact slice_not_own hpre hi ho

/-- **The outer compare**: not less, the next step or the return; less, the inner loop. -/
theorem c_step {Stp : MachineState → Prop} (hp : Placed code k) (hpre : Pre rt S σ sizes xs sp m0) (hS : 48 ≤ S)
    (hA : At2 k m0 48 (Out S m0) (Hs m0 xs.length) c (PC rt σ sizes xs sp m0) g st) :
    Eventually (step1 Host.exe) (fun st' => Done Stp rt S σ sizes xs m0 st' ∨
      (∃ g', At2 k m0 48 (Out S m0) (Hs m0 xs.length) h (PH rt σ sizes xs m0) g' st' ∧
        (g 19).toNat < (g' 19).toNat) ∨
      ∃ g', At2 k m0 48 (Out S m0) (Hs m0 xs.length) i (PI rt σ sizes xs m0) g' st' ∧
        g' 19 = g 19) st := by
  obtain ⟨⟨hdf, hinv, h18⟩, i, L, hO, hv, h22, htmp, h23, hprev, h24, h28, h29⟩ := hA.p
  obtain ⟨hi1, hin, h19, h20, h21, hperm, hsort⟩ := hO
  have hlen : L.length = xs.length := hperm.length_eq
  have hnw := slice_nw hpre
  unfold NoWrap at hnw
  have hsz := sizes_at hpre hS hA rfl rfl
  have hnws := hsz.1
  unfold NoWrap at hnws
  have hsn : sizes.length < 2 ^ 64 := by omega
  have hLt : L.getD i 0 < 2 ^ 64 := by omega
  have hLp : L.getD (i - 1) 0 < 2 ^ 64 := by omega
  have e22 : g 22 = BitVec.ofNat 64 (L.getD i 0) :=
    BitVec.eq_of_toNat_eq (by rw [h22, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hLt])
  have e23 : g 23 = BitVec.ofNat 64 (L.getD (i - 1) 0) :=
    BitVec.eq_of_toNat_eq (by rw [h23, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hLp])
  have hsget : ∀ {x}, x < sizes.length → UsizeAt st.data.dmem (sp + BitVec.ofNat 64 (8 * x))
      (sizes.getD x 0) := fun {x} hx => by rw [getD_eq hx]; exact hsz.2 x hx
  have hl2 : (c.envAt k g st.data).load 2 0 8 = BitVec.ofNat 64 (sizes.getD (L.getD i 0) 0) := by
    refine Coarsen.load_usize (b := g 28) (n := 8) rfl ?_
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, h28, e22,
      mul8_ofNat' (by omega)]
    exact hsget htmp
  have hl3 : (c.envAt k g st.data).load 3 0 8 = BitVec.ofNat 64 (sizes.getD (L.getD (i - 1) 0) 0) := by
    refine Coarsen.load_usize (b := g 29) (n := 8) rfl ?_
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, h29, e23,
      mul8_ofNat' (by omega)]
    exact hsget hprev
  have hless : (lessC 23).eval (c.envAt k g st.data) =
      !decide (KeyLt sizes (L.getD i 0) (L.getD (i - 1) 0)) :=
    lessC_eval hLt hLp (by rw [getD_eq htmp]; exact (hsz.2 _ htmp).1)
      (by rw [getD_eq hprev]; exact (hsz.2 _ hprev).1) e22 e23 hl3 hl2
  -- not less: the step is done, sorted one further
  have hdone : ¬KeyLt sizes (L.getD i 0) (L.getD (i - 1) 0) →
      (L.take (i + 1)).Pairwise (KeyLe sizes) := fun hn => by
    have := holeAt_sorted (L := L) (h := i) (i := i) (sizes := sizes) le_rfl (by omega) hsort
      (fun _ => hn) (fun r h1 h2 => absurd h2 (by omega))
    rwa [holeAt_self (by omega)] at this
  have e19 : g 19 = reg m0 .rdi + BitVec.ofNat 64 (8 * i) := h19
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wC ⟨trivial, trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_,
    trivial⟩
  · -- the return
    have hw : writesWithin wC.S0 [] = true := by decide +kernel
    obtain ⟨hinv', hv'⟩ := leaf_fr hpre hS hA rfl hm hw (by decide) hinv hlen hv
    have hn : ¬KeyLt sizes (L.getD i 0) (L.getD (i - 1) 0) := by
      have : (lessC 23).eval (c.envAt k g st.data) = true := hc.2.1
      rw [hless] at this
      simpa using this
    have hlast : i + 1 = xs.length := by
      have := hc.1
      simp only [SBool.eval, Sym.eval, eqW', addW, Coarsen.envAt_vars, beq_iff_eq] at this
      rw [e19, h18, bump8, BitVec.add_right_inj] at this
      have := congrArg BitVec.toNat this
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this
      omega
    obtain ⟨e1, e2, e3, e4⟩ := hA.exit hm hpc (lim := []) (by decide +kernel)
    have hs := hdone hn
    rw [hlast, ← hlen, List.take_of_length_le le_rfl] at hs
    exact .done _ (.inl (.inl ⟨e1, e2, post_of hpre hS hA rfl rfl (lim := [])
      (fun a ⟨_, hq, _⟩ => by cases hq) e3 (hA.kept.trans (hm.kept_ro hA.wf)) ((Coarsen.df_leaf hm).trans hdf)
      e4 hinv' hv' hperm hs⟩))
  · -- the next step
    have hw : writesWithin wC.S1 [] = true := by decide +kernel
    obtain ⟨hinv', hv'⟩ := leaf_fr hpre hS hA rfl hm hw (by decide) hinv hlen hv
    have hn : ¬KeyLt sizes (L.getD i 0) (L.getD (i - 1) 0) := by
      have : (lessC 23).eval (c.envAt k g st.data) = true := hc.2.1
      rw [hless] at this
      simpa using this
    have hnext : i + 1 < xs.length := by
      have := hc.1
      simp only [SBool.eval, Sym.eval, eqW', addW, Coarsen.envAt_vars, beq_eq_false_iff_ne] at this
      rw [e19, h18, bump8] at this
      refine lt_of_le_of_ne (by omega) fun he => this ?_
      rw [show 8 * i + 8 = 8 * xs.length by omega]
    have hk : Kept m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
    have e19' : gOf σCH (c.envAt k g st.data) 19 = reg m0 .rdi + BitVec.ofNat 64 (8 * (i + 1)) := by
      show BinOp.apply .add .W64 (BitVec.ofNat 64 8) (g 19) = _
      rw [addW, e19, bump8, show 8 * i + 8 = 8 * (i + 1) by omega]
    have e20' : gOf σCH (c.envAt k g st.data) 20 = reg m0 .rdi + BitVec.ofNat 64 (8 * i) := by
      show BinOp.apply .add .W64 (BitVec.ofNat 64 8) (g 20) = _
      rw [addW, h20, bump8, show 8 * (i - 1) + 8 = 8 * i by omega]
    have e21' : gOf σCH (c.envAt k g st.data) 21 = BitVec.ofNat 64 (2 ^ 64 - 8 * i) := by
      show BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551608) (g 21) = _
      rw [addW, h21, neg8 (by omega), show 8 * (i - 1) + 8 = 8 * i by omega]
    refine .done _ (.inr (.inl ⟨_, hA.next (B := h) hm hpc (σ := σCH) (p := 2) (lim := [])
      (by decide +kernel)
      (fresh_ins hpre hS hk (show some (g 17, 56) = _ by rw [base17 hA])
        (show some (g 3, 16) = _ by rw [show (3 : Nat) = Reg64.rdx.idx from rfl, hA.fixed.regs .rdx])
        rfl (fun r b n hr hb => ?_) (fun r r2 b n b2 n2 hr hr2 hne hb hb2 => ?_))
      (fun q hq => ?_) (fun q hq => by cases hq)
      (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel) h))
        .inr)
      ⟨⟨(Coarsen.df_leaf hm).trans hdf, hinv', h18⟩, i + 1, L,
        ⟨by omega, by omega, e19', by rw [e20', Nat.add_sub_cancel],
          by rw [e21', Nat.add_sub_cancel], hperm, hdone hn⟩, hv'⟩, ?_⟩))
    · have hr3 := regions_lt (B := h.toCut) hb
      have : r = 2 := by simp [h, rs0] at hr3; omega
      subst this
      have hb' : (some (gOf σCH (c.envAt k g st.data) 20, 16) : Option (BitVec 64 × Nat)) =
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
      · rw [Env.base_eq (env := h.envAt k (gOf σCH (c.envAt k g st.data)) st'.data)
          (b := gOf σCH (c.envAt k g st.data) 20) (n := 16) rfl,
          show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
        rfl
      · rw [Env.base_eq (env := h.envAt k (gOf σCH (c.envAt k g st.data)) st'.data)
          (b := gOf σCH (c.envAt k g st.data) 20) (n := 16) rfl]
        show gOf σCH (c.envAt k g st.data) 19 = _
        rw [e19', e20', show BitVec.ofInt 64 8 = BitVec.ofNat 64 8 from rfl, addr_add,
          show 8 * i + 8 = 8 * (i + 1) by omega]
    · rw [e19', e19, toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]
      omega
  · -- less: the inner loop at `i`
    have hw : writesWithin wC.S2 [] = true := by decide +kernel
    obtain ⟨hinv', hv'⟩ := leaf_fr hpre hS hA rfl hm hw (by decide) hinv hlen hv
    have hl : KeyLt sizes (L.getD i 0) (L.getD (i - 1) 0) := by
      have : (lessC 23).eval (c.envAt k g st.data) = false := hc.1
      rw [hless] at this
      simpa using this
    have hk : Kept m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
    have e27 : gOf σCI (c.envAt k g st.data) 27 = reg m0 .rdi + BitVec.ofNat 64 (8 * i) := e19
    refine .done _ (.inr (.inr ⟨_, hA.next (B := Ins.i) hm hpc (σ := σCI) (p := 2) (lim := [])
      (by decide +kernel)
      (fresh_ins hpre hS hk (show some (g 17, 56) = _ by rw [base17 hA])
        (show some (g 3, 16) = _ by rw [show (3 : Nat) = Reg64.rdx.idx from rfl, hA.fixed.regs .rdx])
        rfl (fun r b n hr hb => ?_) (fun r r2 b n b2 n2 hr hr2 hne hb hb2 => ?_))
      (fun q hq => ?_) (fun q hq => by cases hq)
      (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel) h))
        .inr)
      ⟨⟨(Coarsen.df_leaf hm).trans hdf, hinv', h18⟩, i, L, i, L.getD i 0,
        ⟨⟨hi1, hin, h19, h20, h21, hperm, hsort⟩, hi1, le_rfl,
          by show BitVec.ofNat 64 0 = _; rw [Nat.sub_self, Nat.mul_zero, Nat.sub_zero]; rfl,
          h22, htmp, fun r h1 h2 => by rw [show r = i - 1 by omega]; exact hl⟩,
        by rw [holeAt_self (by omega)]; exact hv', h23, e27⟩, rfl⟩))
    · have hr3 := regions_lt (B := Ins.i.toCut) hb
      have : r = 2 := by simp [Ins.i, rs0] at hr3; omega
      subst this
      have hb' : (some (gOf σCI (c.envAt k g st.data) 27, 8) : Option (BitVec 64 × Nat)) =
        some (b, n) := hb
      rw [e27, Option.some.injEq, Prod.mk.injEq] at hb'
      obtain ⟨rfl, rfl⟩ := hb'
      exact ⟨by decide, (reg m0 .rdi, 8 * xs.length), by simp [areas], _, by omega, rfl⟩
    · have h1 := regions_lt (B := Ins.i.toCut) hb
      have h2 := regions_lt (B := Ins.i.toCut) hb2
      simp [Ins.i, rs0] at h1 h2
      omega
    · simp only [Ins.i, List.mem_cons, List.not_mem_nil, or_false] at hq
      subst hq
      rw [Env.base_eq (env := Ins.i.envAt k (gOf σCI (c.envAt k g st.data)) st'.data)
        (b := gOf σCI (c.envAt k g st.data) 27) (n := 8) rfl]
      show BinOp.apply .add .W64 (g 19) (BitVec.ofNat 64 0) = g 19 + BitVec.ofInt 64 0
      rw [addW]; rfl

end

end

end ProverAsm.Bus.X64.LayoutOf.StackOffsets.Ins
