module

public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.InsCmp

/-!
# `insertion_sort_shift_left`: the inner loop's store and read

`i_step`: `v[p - 1]` stored at `p`, the hole one place left (`holeAt_shift`); at `p = 1` the insert,
else the read of `v[p - 2]`. `k_step`: that word and the two bounds checks, then the sizes' words.
-/

namespace ProverAsm.Bus.X64.LayoutOf.StackOffsets.Ins

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Whir
open ProverX64V3Clmul.Verifier.StackOffsetsClosure0Closure04

set_option Elab.async false

@[expose] public section

sym_walk wI := run code (jumpTable code) cuts i.i i.S

sym_walk wK := run code (jumpTable code) cuts k.i k.S

/-- The edge from `i` to `t`: the hole at `0`. -/
def σIT : List (Nat × Sym) := [(32, .var 5)]

/-- The edge from `i` to `k`: the words from `p - 2`. -/
def σIK : List (Nat × Sym) :=
  [(31, .bin .add .W64 (.bin .add .W64 (.var 19) (.var 26)) (.lit 18446744073709551600))]

/-- The edge from `k` to `j`: `v[h - 1]`, `sizes`, the two sizes' addresses. -/
def σKJ : List (Nat × Sym) :=
  [(25, .load 2 0 8), (24, .load 1 0 8),
    (28, .bin .add .W64 (.load 1 0 8) (.bin .mul .W64 (.var 22) (.lit 8))),
    (29, .bin .add .W64 (.load 1 0 8) (.bin .mul .W64 (.load 2 0 8) (.lit 8)))]

/-- `-8 x` modulo `2^64`, and `-16` further. -/
theorem pos_of_neg {i p : Nat} (hp : p ≤ i) (hi : 8 * i < 2 ^ 64) (b : BitVec 64) :
    b + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 (2 ^ 64 - 8 * (i - p)) = b + BitVec.ofNat 64 (8 * p) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat]
  omega

/-- The step's two `-8 x` words equal only for equal `x`. -/
theorem neg_eq_iff {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    BitVec.ofNat 64 (2 ^ 64 - x) = BitVec.ofNat 64 (2 ^ 64 - y) ↔ x = y := by
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat] at this
    omega
  · rintro rfl; rfl

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ : RtState} {sizes xs : List Nat}
  {sp : BitVec 64} {m0 : MachineData} {g : Nat → BitVec 64} {st : MachineState}

/-- **A word stored in the slice** by a leaf whose only write is region 2, a word of `v`. -/
theorem leaf_store {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    (hpre : Pre rt S σ sizes xs sp m0)
    (hA : At2 k m0 48 (Out S m0) (Hs m0 xs.length) c P g st) {p : Nat} {L : List Nat}
    (hb2 : (c.envAt k g st.data).regions[2]? = some (reg m0 .rdi + BitVec.ofNat 64 (8 * p), 8))
    (hp : p < L.length) (hL : L.length = xs.length) {st' : MachineState} {Sy : SState}
    (hm : Match (c.envAt k g st.data) Sy st'.data) (hw : writesWithin Sy [(2, 0, 8)] = true)
    {v : Nat} (hwr : ∀ t < 8, findWrite 2 (0 + t) Sy.mem = some (.var v, t))
    (hinv : rt.Inv σ st.data.dmem) (hv : UsizesAt st.data.dmem (reg m0 .rdi) L) :
    rt.Inv σ st'.data.dmem ∧ UsizesAt st'.data.dmem (reg m0 .rdi) (L.set p (g v).toNat) := by
  have hnw := slice_nw hpre
  unfold NoWrap at hnw
  have hso := hm.sameOutside_within hA.wf hw
  have hin : ∀ a, InLim (c.envAt k g st.data) [(2, 0, 8)] a →
      ∃ t < 8, a = reg m0 .rdi + BitVec.ofNat 64 (8 * p + t) := fun a ⟨q, hq, b, sz, hb, h1, h2⟩ => by
    rw [List.mem_singleton] at hq
    subst hq
    rw [hb2, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    simp only at h1 h2
    obtain ⟨t, ht, rfl⟩ := addr_of_range (by omega) h2
    exact ⟨t, ht, by rw [addr_add]⟩
  refine ⟨rt.inv_frame σ _ _ hinv fun a ho => hso a fun ha => ?_, UsizesAt.set hv ?_ ?_⟩
  · obtain ⟨t, ht, rfl⟩ := hin a ha
    exact slice_not_own hpre (by omega) ho
  · have := Coarsen.usize_leaf (off := 0) (v := .var v) hm hb2 (by omega) hwr
    rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
  · intro t ht hout
    refine hso _ fun ha => ?_
    obtain ⟨t', ht', he⟩ := hin _ ha
    have := congrArg BitVec.toNat he
    rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)] at this
    omega

/-- **The inner loop's store**: the hole one place left; the insert at `0`, or the next read. -/
theorem i_step (hp : Placed code k) (hpre : Pre rt S σ sizes xs sp m0) (hS : 48 ≤ S)
    (hA : At2 k m0 48 (Out S m0) (Hs m0 xs.length) i (PI rt σ sizes xs m0) g st) :
    Eventually (step1 Host.exe) (fun st' =>
      (∃ g', At2 k m0 48 (Out S m0) (Hs m0 xs.length) t (PT rt σ sizes xs m0) g' st' ∧
        g' 19 = g 19) ∨
      ∃ g', At2 k m0 48 (Out S m0) (Hs m0 xs.length) Ins.k (PK rt σ sizes xs m0) g' st' ∧
        g' 19 = g 19 ∧ g' 26 = g 26) st := by
  obtain ⟨⟨hdf, hinv, h18⟩, i, L, p, y, hIn, hv, h25, h27⟩ := hA.p
  obtain ⟨⟨hi1, hin, h19, h20, h21, hperm, hsort⟩, hp1, hpi, h26, h22, htmp, hbig⟩ := hIn
  have hlen : L.length = xs.length := hperm.length_eq
  have hnw := slice_nw hpre
  unfold NoWrap at hnw
  have hlenH : (holeAt L p i y).length = xs.length := by rw [holeAt_length hpi (by omega), hlen]
  have hb2 : (Ins.i.envAt k g st.data).regions[2]? = some (reg m0 .rdi + BitVec.ofNat 64 (8 * p), 8) := by
    show some (g 27, 8) = _; rw [h27]
  have hLp : L.getD (p - 1) 0 < 2 ^ 64 := by
    rw [← h25]; exact (g 25).isLt
  -- the store: `L[p - 1]` at `p`, the hole now at `p - 1`
  have hshift : (holeAt L p i y).set p (g 25).toNat = holeAt L (p - 1) i (L.getD (p - 1) 0) := by
    rw [holeAt_set hpi (by omega), h25, holeAt_shift (by omega) hpi (by omega)]
  have h21n : g 21 = BitVec.ofNat 64 (2 ^ 64 - 8 * (i - 1)) := h21
  have h26n : g 26 = BitVec.ofNat 64 (2 ^ 64 - 8 * (i - p)) := h26
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wI ⟨trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- `p = 1`: the insert at `0`
    obtain ⟨hinv', hv'⟩ := leaf_store (v := 25) hpre hA hb2 (by rw [holeAt_length hpi (by omega)]; omega)
      hlenH hm (by decide +kernel) (by decide +kernel) hinv hv
    rw [hshift] at hv'
    have hp1' : p = 1 := by
      have := hc.1
      simp only [SBool.eval, Sym.eval, eqW', Coarsen.envAt_vars, beq_iff_eq, h21n, h26n] at this
      have := (neg_eq_iff (by omega) (by omega)).mp this
      omega
    subst hp1'
    have hk : Kept m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
    have e32 : gOf σIT (Ins.i.envAt k g st.data) 32 = reg m0 .rdi := hA.fixed.regs .rdi
    refine .done _ (.inl ⟨_, hA.next (B := t) hm hpc (σ := σIT) (p := 2) (lim := [(2, 0, 8)])
      (by decide +kernel)
      (fresh_ins hpre hS hk (show some (g 17, 56) = _ by rw [base17 hA])
        (show some (g 3, 16) = _ by rw [show (3 : Nat) = Reg64.rdx.idx from rfl, hA.fixed.regs .rdx])
        rfl (fun r b n hr hb => ?_) (fun r r2 b n b2 n2 hr hr2 hne hb hb2 => ?_))
      (fun q hq => ?_) (fun q hq => by cases hq)
      (fun a h => h.elim (fun h => Coarsen.cov_blk (σ := σIT) (ex := []) (B := t) (r := 2)
        (fun _ _ => rfl) (by decide +kernel) (by decide +kernel) hb2
        (Hb := Hs m0 xs.length (gOf σIT (Ins.i.envAt k g st.data)))
        (fun j hj => ?_) h) .inr)
      ⟨⟨(Coarsen.df_leaf hm).trans hdf, hinv', h18⟩, i, L, 0, L.getD 0 0,
        ⟨hi1, hin, h19, h20, h21, hperm, hsort⟩, by omega, hv', h22,
        by rw [e32]; simp, fun h => absurd h (by decide), fun r h1 h2 => hbig r (by omega) h2⟩,
      rfl⟩)
    · have hr3 := regions_lt (B := t.toCut) hb
      have : r = 2 := by simp [t, rs0] at hr3; omega
      subst this
      have hb' : (some (gOf σIT (Ins.i.envAt k g st.data) 32, 8) : Option (BitVec 64 × Nat)) =
        some (b, n) := hb
      rw [e32, Option.some.injEq, Prod.mk.injEq] at hb'
      obtain ⟨rfl, rfl⟩ := hb'
      exact ⟨by decide, (reg m0 .rdi, 8 * xs.length), by simp [areas], 0, by omega,
        by rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]⟩
    · have h1 := regions_lt (B := t.toCut) hb
      have h2 := regions_lt (B := t.toCut) hb2
      simp [t, rs0] at h1 h2
      omega
    · simp only [t, List.mem_singleton] at hq
      subst hq
      rw [Env.base_eq (env := t.envAt k (gOf σIT (Ins.i.envAt k g st.data)) st'.data)
        (b := gOf σIT (Ins.i.envAt k g st.data) 32) (n := 8) rfl,
        show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
      rfl
    · show InRange (reg m0 .rdi) (8 * xs.length) _
      rw [inRange_iff hnw, addr_add, toNat_add_ofNat _ _ (by omega)]
      omega
  · -- `p ≥ 2`: the read of `v[p - 2]`
    obtain ⟨hinv', hv'⟩ := leaf_store (v := 25) hpre hA hb2 (by rw [holeAt_length hpi (by omega)]; omega)
      hlenH hm (by decide +kernel) (by decide +kernel) hinv hv
    rw [hshift] at hv'
    have hp2 : 2 ≤ p := by
      have := hc.1
      simp only [SBool.eval, Sym.eval, eqW', Coarsen.envAt_vars, beq_eq_false_iff_ne, h21n, h26n,
        ne_eq] at this
      refine Nat.le_of_not_lt fun hlt => this ?_
      rw [show p = 1 by omega]
    have hk : Kept m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
    have e31 : gOf σIK (Ins.i.envAt k g st.data) 31 = reg m0 .rdi + BitVec.ofNat 64 (8 * (p - 2)) := by
      show BinOp.apply .add .W64 (BinOp.apply .add .W64 (g 19) (g 26))
        (BitVec.ofNat 64 18446744073709551600) = _
      rw [addW, addW, h19, h26n, pos_of_neg hpi (by omega), BitVec.add_assoc, ← BitVec.ofNat_add,
        BitVec.add_right_inj]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ofNat]
      omega
    refine .done _ (.inr ⟨_, hA.next (B := Ins.k) hm hpc (σ := σIK) (p := 2) (lim := [(2, 0, 8)])
      (by decide +kernel)
      (fresh_ins hpre hS hk (show some (g 17, 56) = _ by rw [base17 hA])
        (show some (g 3, 16) = _ by rw [show (3 : Nat) = Reg64.rdx.idx from rfl, hA.fixed.regs .rdx])
        rfl (fun r b n hr hb => ?_) (fun r r2 b n b2 n2 hr hr2 hne hb hb2 => ?_))
      (fun q hq => ?_) (fun q hq => by cases hq)
      (fun a h => h.elim (fun h => Coarsen.cov_blk (σ := σIK) (ex := []) (B := Ins.k) (r := 2)
        (fun _ _ => rfl) (by decide +kernel) (by decide +kernel) hb2
        (Hb := Hs m0 xs.length (gOf σIK (Ins.i.envAt k g st.data)))
        (fun j hj => ?_) h) .inr)
      ⟨⟨(Coarsen.df_leaf hm).trans hdf, hinv', h18⟩, i, L, p - 1,
        ⟨⟨hi1, hin, h19, h20, h21, hperm, hsort⟩, by omega, by omega,
          by rw [show i - (p - 1 + 1) = i - p by omega]; exact h26, h22, htmp,
          fun r h1 h2 => hbig r (by omega) h2⟩, by omega, hv', by rw [e31]; congr 2⟩,
      rfl, rfl⟩)
    · have hr3 := regions_lt (B := Ins.k.toCut) hb
      have : r = 2 := by simp [Ins.k, rs0] at hr3; omega
      subst this
      have hb' : (some (gOf σIK (Ins.i.envAt k g st.data) 31, 24) : Option (BitVec 64 × Nat)) =
        some (b, n) := hb
      rw [e31, Option.some.injEq, Prod.mk.injEq] at hb'
      obtain ⟨rfl, rfl⟩ := hb'
      exact ⟨by decide, (reg m0 .rdi, 8 * xs.length), by simp [areas], _, by omega, rfl⟩
    · have h1 := regions_lt (B := Ins.k.toCut) hb
      have h2 := regions_lt (B := Ins.k.toCut) hb2
      simp [Ins.k, rs0] at h1 h2
      omega
    · simp only [Ins.k, List.mem_singleton] at hq
      subst hq
      rw [Env.base_eq (env := Ins.k.envAt k (gOf σIK (Ins.i.envAt k g st.data)) st'.data)
        (b := gOf σIK (Ins.i.envAt k g st.data) 31) (n := 24) rfl, e31]
      show BinOp.apply .add .W64 (g 19) (g 26) = _
      rw [addW, h19, h26n, pos_of_neg hpi (by omega), show BitVec.ofInt 64 16 = BitVec.ofNat 64 16 from rfl,
        addr_add]
      congr 2; omega
    · show InRange (reg m0 .rdi) (8 * xs.length) _
      rw [inRange_iff hnw, addr_add, toNat_add_ofNat _ _ (by omega)]
      omega


/-- **The inner loop's read**: `v[h - 1]` and the two bounds checks, then the sizes' words. -/
theorem k_step {Stp : MachineState → Prop} (hp : Placed code k) (hpre : Pre rt S σ sizes xs sp m0) (hS : 48 ≤ S)
    (hA : At2 k m0 48 (Out S m0) (Hs m0 xs.length) Ins.k (PK rt σ sizes xs m0) g st) :
    Eventually (step1 Host.exe) (fun st' => Done Stp rt S σ sizes xs m0 st' ∨
      ∃ g', At2 k m0 48 (Out S m0) (Hs m0 xs.length) j (PJ rt σ sizes xs sp m0) g' st' ∧
        g' 19 = g 19 ∧ g' 26 = g 26) st := by
  obtain ⟨⟨hdf, hinv, h18⟩, i, L, q, hIn, hq1, hv, h31⟩ := hA.p
  have hIn' := hIn
  obtain ⟨⟨hi1, hin, h19, h20, h21, hperm, hsort⟩, -, hqi, h26, h22, htmp, hbig⟩ := hIn
  have hlen : L.length = xs.length := hperm.length_eq
  have hlenH : (holeAt L q i (L.getD q 0)).length = xs.length := by
    rw [holeAt_length (by omega) (by omega), hlen]
  have hb2 : (Ins.k.envAt k g st.data).regions[2]? = some (g 31, 24) := rfl
  have hb1 : (Ins.k.envAt k g st.data).regions[1]? = some (reg m0 .rdx, 16) := by
    show some (g 3, 16) = _; rw [show (3 : Nat) = Reg64.rdx.idx from rfl, hA.fixed.regs .rdx]
  obtain ⟨hcl0, hcl8⟩ := closure_at hpre hS hA rfl rfl
  have hl18 : (Ins.k.envAt k g st.data).load 1 8 8 = BitVec.ofNat 64 sizes.length :=
    Coarsen.load_usize hb1 hcl8
  have hl10 : (Ins.k.envAt k g st.data).load 1 0 8 = sp := by
    have := Coarsen.load_usize (off := 0) hb1 (by
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact hcl0)
    rw [this, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hget : (holeAt L q i (L.getD q 0)).getD (q - 1) 0 = L.getD (q - 1) 0 :=
    holeAt_get_lt (by omega) (by omega) (by omega)
  have hl2 : (Ins.k.envAt k g st.data).load 2 0 8 = BitVec.ofNat 64 (L.getD (q - 1) 0) := by
    refine Coarsen.load_usize hb2 ?_
    show UsizeAt st.data.dmem _ _
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, h31, ← hget, getD_eq (by omega)]
    exact hv.2 (q - 1) (by omega)
  have hLp : L.getD (q - 1) 0 < 2 ^ 64 := by
    have := (hv.2 (q - 1) (by omega)).1
    rwa [← getD_eq (by omega), hget] at this
  have hsn : sizes.length < 2 ^ 64 := hcl8.1
  have hsz := sizes_at hpre hS hA rfl rfl
  have hnws := hsz.1
  unfold NoWrap at hnws
  have e22 : g 22 = BitVec.ofNat 64 (L.getD i 0) :=
    BitVec.eq_of_toNat_eq (by rw [h22, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
  have hmx : ∀ i < L.length, L.getD i 0 < sizes.length := fun i hi => (pre_parts hpre).2.2.2.1 _ (hperm.mem_iff.mp (by
    rw [getD_eq hi]
    exact List.getElem_mem _))
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wK ⟨rfl, rfl, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ =>
    (by
      have := hc.1
      simp only [SBool.eval, Sym.eval, ultW, hl18, h22, Coarsen.envAt_vars, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsn,
        Bool.not_eq_true', decide_eq_false_iff_not] at this
      exact this (hmx _ (show i < L.length by omega)) : False).elim,
    fun st' ⟨hm, hc, hpc⟩ =>
    (by
      have := hc.1
      simp only [SBool.eval, Sym.eval, ultW, hl2, hl18, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hLp, Nat.mod_eq_of_lt hsn,
        Bool.not_eq_true', decide_eq_false_iff_not] at this
      exact this (hmx _ (show q - 1 < L.length by omega)) : False).elim,
    fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  have hw : writesWithin wK.S2 [] = true := by decide +kernel
  obtain ⟨hinv', hv'⟩ := leaf_fr hpre hS hA rfl hm hw (by decide) hinv hlenH hv
  have hlt : L.getD (q - 1) 0 < sizes.length := by
    have := hc.1
    simp only [SBool.eval, Sym.eval, ultW, hl2, hl18, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hLp,
      Nat.mod_eq_of_lt hsn] at this
    simpa using this
  have hk : Kept m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have e28 : gOf σKJ (Ins.k.envAt k g st.data) 28 = sp + BitVec.ofNat 64 (8 * L.getD i 0) := by
    show BinOp.apply .add .W64 ((Ins.k.envAt k g st.data).load 1 0 8)
      (BinOp.apply .mul .W64 (g 22) (BitVec.ofNat 64 8)) = _
    rw [addW, mulW, hl10, e22, mul8_ofNat' (by omega)]
  have e29 : gOf σKJ (Ins.k.envAt k g st.data) 29 = sp + BitVec.ofNat 64 (8 * L.getD (q - 1) 0) := by
    show BinOp.apply .add .W64 ((Ins.k.envAt k g st.data).load 1 0 8)
      (BinOp.apply .mul .W64 ((Ins.k.envAt k g st.data).load 2 0 8) (BitVec.ofNat 64 8)) = _
    rw [addW, mulW, hl10, hl2, mul8_ofNat' (by omega)]
  refine .done _ (.inr ⟨_, hA.next (B := j) hm hpc (σ := σKJ) (p := 2) (lim := [])
    (by decide +kernel)
    (fresh_ins hpre hS hk (show some (g 17, 56) = _ by rw [base17 hA])
      (show some (g 3, 16) = _ by rw [show (3 : Nat) = Reg64.rdx.idx from rfl, hA.fixed.regs .rdx])
      rfl (fun r b n hr hb => ?_) (fun r r2 b n b2 n2 hr hr2 hne hb hb2 => ?_))
    (fun q hq => ?_) (fun q hq => by cases hq)
    (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel) h))
      .inr)
    ⟨⟨(Coarsen.df_leaf hm).trans hdf, hinv', h18⟩, i, L, q, hIn', hq1, hv',
      ofNat_toNat_of hLp hl2, hlt, hl10,
      by show gOf σKJ (Ins.k.envAt k g st.data) 28 = sp + g 22 * BitVec.ofNat 64 8
         rw [e28, e22, mul8_ofNat' (by omega)],
      by show gOf σKJ (Ins.k.envAt k g st.data) 29 = sp + (Ins.k.envAt k g st.data).load 2 0 8 * BitVec.ofNat 64 8
         rw [e29, hl2, mul8_ofNat' (by omega)]⟩, rfl, rfl⟩)
  · have hr4 := regions_lt (B := j.toCut) hb
    have : r = 2 ∨ r = 3 := by simp [j, rs0] at hr4; omega
    rcases this with rfl | rfl
    · have hb' : (some (gOf σKJ (Ins.k.envAt k g st.data) 28, 8) : Option (BitVec 64 × Nat)) =
        some (b, n) := hb
      rw [e28, Option.some.injEq, Prod.mk.injEq] at hb'
      obtain ⟨rfl, rfl⟩ := hb'
      exact ⟨by decide, (sp, 8 * sizes.length), by simp [areas], _, by omega, rfl⟩
    · have hb' : (some (gOf σKJ (Ins.k.envAt k g st.data) 29, 8) : Option (BitVec 64 × Nat)) =
        some (b, n) := hb
      rw [e29, Option.some.injEq, Prod.mk.injEq] at hb'
      obtain ⟨rfl, rfl⟩ := hb'
      exact ⟨by decide, (sp, 8 * sizes.length), by simp [areas], _, by omega, rfl⟩
  · have h1 := regions_lt (B := j.toCut) hb
    have h2' := regions_lt (B := j.toCut) hb2
    simp [j, rs0] at h1 h2'
    refine ⟨?_, ?_⟩ <;> simp [j] <;> omega
  · simp only [j, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · rw [Env.base_eq (env := j.envAt k (gOf σKJ (Ins.k.envAt k g st.data)) st'.data)
        (b := gOf σKJ (Ins.k.envAt k g st.data) 28) (n := 8) rfl,
        show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
      rfl
    · rw [Env.base_eq (env := j.envAt k (gOf σKJ (Ins.k.envAt k g st.data)) st'.data)
        (b := gOf σKJ (Ins.k.envAt k g st.data) 29) (n := 8) rfl,
        show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
      rfl

end

end

end ProverAsm.Bus.X64.LayoutOf.StackOffsets.Ins
