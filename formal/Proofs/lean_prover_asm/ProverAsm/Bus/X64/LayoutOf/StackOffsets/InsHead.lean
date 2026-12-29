module

public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.InsEntry

/-!
# `insertion_sort_shift_left`: the outer loop's head

`h_step`: `tmp = v[i]` and its bounds check against `sizes`' length; `h2_step`: `v[i - 1]` and its
bounds check, then `sizes`' words of the two as new regions. A failed check ends at a stop.
-/

namespace ProverAsm.Bus.X64.LayoutOf.StackOffsets.Ins

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Whir
open ProverX64V3Clmul.Verifier.StackOffsetsClosure0Closure04

set_option Elab.async false

@[expose] public section

sym_walk wH := run code (jumpTable code) cuts h.i h.S

sym_walk wH2 := run code (jumpTable code) cuts h2.i h2.S

/-- The edge from `h` to `h2`: `tmp` and `sizes`' length. -/
def σH : List (Nat × Sym) := [(22, .load 2 8 8), (33, .load 1 8 8)]

/-- The edge from `h2` to `c`: `v[i - 1]`, `sizes`, the two sizes' addresses. -/
def σH2 : List (Nat × Sym) :=
  [(23, .load 2 0 8), (24, .load 1 0 8),
    (28, .bin .add .W64 (.load 1 0 8) (.bin .mul .W64 (.var 22) (.lit 8))),
    (29, .bin .add .W64 (.load 1 0 8) (.bin .mul .W64 (.load 2 0 8) (.lit 8)))]

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ : RtState} {sizes xs : List Nat}
  {sp : BitVec 64} {m0 : MachineData} {g : Nat → BitVec 64} {st : MachineState}

/-- The slice's words `i - 1` and `i`, read through `h`'s region 2. -/
theorem slice_loads {c : Cut2} {i : Nat} {L : List Nat}
    (hi1 : 1 ≤ i) (hi : i < L.length) (h20 : g 20 = reg m0 .rdi + BitVec.ofNat 64 (8 * (i - 1)))
    (hb : (c.envAt k g st.data).regions[2]? = some (g 20, 16))
    (hv : UsizesAt st.data.dmem (reg m0 .rdi) L) :
    (c.envAt k g st.data).load 2 0 8 = BitVec.ofNat 64 (L.getD (i - 1) 0) ∧
      (c.envAt k g st.data).load 2 8 8 = BitVec.ofNat 64 (L.getD i 0) := by
  refine ⟨Coarsen.load_usize hb ?_, Coarsen.load_usize hb ?_⟩
  · show UsizeAt st.data.dmem _ _
    rw [h20, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, getD_eq (by omega)]
    exact hv.2 (i - 1) (by omega)
  · show UsizeAt st.data.dmem _ _
    rw [h20, addr_add, show 8 * (i - 1) + 8 = 8 * i by omega, getD_eq hi]
    exact hv.2 i hi

/-- **The outer loop's head**: `tmp`, then its bounds check. -/
theorem h_step {Stp : MachineState → Prop} (hp : Placed code k) (hpre : Pre rt S σ sizes xs sp m0) (hS : 48 ≤ S)
    (hA : At2 k m0 48 (Out S m0) (Hs m0 xs.length) h (PH rt σ sizes xs m0) g st) :
    Eventually (step1 Host.exe) (fun st' => Done Stp rt S σ sizes xs m0 st' ∨
      ∃ g', At2 k m0 48 (Out S m0) (Hs m0 xs.length) h2 (PH2 rt σ sizes xs m0) g' st' ∧
        g' 19 = g 19) st := by
  obtain ⟨⟨hdf, hinv, h18⟩, i, L, hO, hv⟩ := hA.p
  obtain ⟨hi1, hin, h19, h20, h21, hperm, hsort⟩ := hO
  have hlen : L.length = xs.length := hperm.length_eq
  have hb2 : (h.envAt k g st.data).regions[2]? = some (g 20, 16) := rfl
  have hb1 : (h.envAt k g st.data).regions[1]? = some (reg m0 .rdx, 16) := by
    show some (g 3, 16) = _; rw [show (3 : Nat) = Reg64.rdx.idx from rfl, hA.fixed.regs .rdx]
  obtain ⟨-, hl2⟩ := slice_loads (k := k) (st := st) hi1 (by omega) h20 hb2 hv
  obtain ⟨-, hcl⟩ := closure_at hpre hS hA rfl rfl
  have hl1 : (h.envAt k g st.data).load 1 8 8 = BitVec.ofNat 64 sizes.length :=
    Coarsen.load_usize hb1 hcl
  have hLi : L.getD i 0 < 2 ^ 64 := by rw [getD_eq (by omega)]; exact (hv.2 i (by omega)).1
  have hsn : sizes.length < 2 ^ 64 := hcl.1
  have hmx : ∀ i < L.length, L.getD i 0 < sizes.length := fun i hi => (pre_parts hpre).2.2.2.1 _ (hperm.mem_iff.mp (by
    rw [getD_eq hi]
    exact List.getElem_mem _))
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wH ⟨rfl, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ =>
    (by
      have := hc.1
      simp only [SBool.eval, Sym.eval, ultW, hl1, hl2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hLi,
        Nat.mod_eq_of_lt hsn,
        Bool.not_eq_true', decide_eq_false_iff_not] at this
      exact this (hmx i (by omega)) : False).elim,
    fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  have hw : writesWithin wH.S1 [] = true := by decide +kernel
  obtain ⟨hinv', hv'⟩ := leaf_fr hpre hS hA rfl hm hw (by decide) hinv hlen hv
  have hlt : L.getD i 0 < sizes.length := by
    have := hc.1
    simp only [SBool.eval, Sym.eval, ultW, hl1, hl2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hLi,
      Nat.mod_eq_of_lt hsn] at this
    simpa using this
  refine .done _ (.inr ⟨_, hA.next (B := h2) hm hpc (σ := σH) (p := 3) (lim := [])
    (by decide +kernel) (fresh2_none (by decide)) (fun q hq => ?_) (fun q hq => by cases hq)
    (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel) h))
      .inr)
    ⟨⟨(Coarsen.df_leaf hm).trans hdf, hinv', h18⟩, i, L, ⟨hi1, hin, h19, h20, h21, hperm, hsort⟩,
      hv', ofNat_toNat_of hLi hl2, hlt, ofNat_toNat_of hsn hl1⟩, rfl⟩)
  simp only [h2, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · show g 20 = _
    rw [Env.base_eq (env := h2.envAt k (gOf σH (h.envAt k g st.data)) st'.data) (b := g 20) (n := 16) rfl,
      show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  · show g 19 = _
    rw [Env.base_eq (env := h2.envAt k (gOf σH (h.envAt k g st.data)) st'.data) (b := g 20) (n := 16) rfl,
      h19, h20, show BitVec.ofInt 64 8 = BitVec.ofNat 64 8 from rfl, addr_add]
    congr 2; omega

/-- **After `tmp`'s check**: `v[i - 1]`, its bounds check, then the sizes' words. -/
theorem h2_step {Stp : MachineState → Prop} (hp : Placed code k) (hpre : Pre rt S σ sizes xs sp m0) (hS : 48 ≤ S)
    (hA : At2 k m0 48 (Out S m0) (Hs m0 xs.length) h2 (PH2 rt σ sizes xs m0) g st) :
    Eventually (step1 Host.exe) (fun st' => Done Stp rt S σ sizes xs m0 st' ∨
      ∃ g', At2 k m0 48 (Out S m0) (Hs m0 xs.length) c (PC rt σ sizes xs sp m0) g' st' ∧
        g' 19 = g 19) st := by
  obtain ⟨⟨hdf, hinv, h18⟩, i, L, hO, hv, h22, htmp, h33⟩ := hA.p
  obtain ⟨hi1, hin, h19, h20, h21, hperm, hsort⟩ := hO
  have hlen : L.length = xs.length := hperm.length_eq
  have hb2 : (h2.envAt k g st.data).regions[2]? = some (g 20, 16) := rfl
  have hb1 : (h2.envAt k g st.data).regions[1]? = some (reg m0 .rdx, 16) := by
    show some (g 3, 16) = _; rw [show (3 : Nat) = Reg64.rdx.idx from rfl, hA.fixed.regs .rdx]
  obtain ⟨hl2, -⟩ := slice_loads (k := k) (st := st) hi1 (by omega) h20 hb2 hv
  obtain ⟨hcl, -⟩ := closure_at hpre hS hA rfl rfl
  have hl1 : (h2.envAt k g st.data).load 1 0 8 = sp := by
    have := Coarsen.load_usize (off := 0) hb1 (by
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact hcl)
    rw [this, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hLi : L.getD (i - 1) 0 < 2 ^ 64 := by
    rw [getD_eq (by omega)]; exact (hv.2 (i - 1) (by omega)).1
  have hsn : sizes.length < 2 ^ 64 := by rw [← h33]; exact (g 33).isLt
  have hsz := sizes_at hpre hS hA rfl rfl
  have hnw := hsz.1
  unfold NoWrap at hnw
  have hmx : ∀ i < L.length, L.getD i 0 < sizes.length := fun i hi => (pre_parts hpre).2.2.2.1 _ (hperm.mem_iff.mp (by
    rw [getD_eq hi]
    exact List.getElem_mem _))
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wH2 ⟨rfl, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ =>
    (by
      have := hc.1
      simp only [SBool.eval, Sym.eval, ultW, hl2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hLi,
        Coarsen.envAt_vars, h33,
        Bool.not_eq_true', decide_eq_false_iff_not] at this
      exact this (hmx (i - 1) (by omega)) : False).elim,
    fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  have hw : writesWithin wH2.S1 [] = true := by decide +kernel
  obtain ⟨hinv', hv'⟩ := leaf_fr hpre hS hA rfl hm hw (by decide) hinv hlen hv
  have hlt : L.getD (i - 1) 0 < sizes.length := by
    have := hc.1
    simp only [SBool.eval, Sym.eval, ultW, hl2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hLi,
      Coarsen.envAt_vars, h33] at this
    simpa using this
  have hk : Kept m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have e22 : g 22 = BitVec.ofNat 64 (L.getD i 0) := by
    apply BitVec.eq_of_toNat_eq
    rw [h22, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have e28 : gOf σH2 (h2.envAt k g st.data) 28 = sp + BitVec.ofNat 64 (8 * L.getD i 0) := by
    show BinOp.apply .add .W64 ((h2.envAt k g st.data).load 1 0 8)
      (BinOp.apply .mul .W64 (g 22) (BitVec.ofNat 64 8)) = _
    rw [addW, mulW, hl1, e22, mul8_ofNat' (by omega)]
  have e29 : gOf σH2 (h2.envAt k g st.data) 29 = sp + BitVec.ofNat 64 (8 * L.getD (i - 1) 0) := by
    show BinOp.apply .add .W64 ((h2.envAt k g st.data).load 1 0 8)
      (BinOp.apply .mul .W64 ((h2.envAt k g st.data).load 2 0 8) (BitVec.ofNat 64 8)) = _
    rw [addW, mulW, hl1, hl2, mul8_ofNat' (by omega)]
  refine .done _ (.inr ⟨_, hA.next (B := c) hm hpc (σ := σH2) (p := 2) (lim := [])
    (by decide +kernel)
    (fresh_ins hpre hS hk (show some (g 17, 56) = _ by rw [base17 hA])
      (show some (g 3, 16) = _ by rw [show (3 : Nat) = Reg64.rdx.idx from rfl, hA.fixed.regs .rdx])
      rfl (fun r b n hr hb => ?_) (fun r r2 b n b2 n2 hr hr2 hne hb hb2 => ?_))
    (fun q hq => ?_) (fun q hq => by cases hq)
    (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel) h))
      .inr)
    ⟨⟨(Coarsen.df_leaf hm).trans hdf, hinv', h18⟩, i, L, ⟨hi1, hin, h19, h20, h21, hperm, hsort⟩,
      hv', h22, htmp, ofNat_toNat_of hLi hl2, hlt, hl1, ?_, ?_⟩, rfl⟩)
  · have hr4 := regions_lt (B := c.toCut) hb
    have : r = 2 ∨ r = 3 := by simp [c, rs0] at hr4; omega
    rcases this with rfl | rfl
    · have hb' : (some (gOf σH2 (h2.envAt k g st.data) 28, 8) : Option (BitVec 64 × Nat)) =
        some (b, n) := hb
      rw [e28, Option.some.injEq, Prod.mk.injEq] at hb'
      obtain ⟨rfl, rfl⟩ := hb'
      exact ⟨by decide, (sp, 8 * sizes.length), by simp [areas], _, by omega, rfl⟩
    · have hb' : (some (gOf σH2 (h2.envAt k g st.data) 29, 8) : Option (BitVec 64 × Nat)) =
        some (b, n) := hb
      rw [e29, Option.some.injEq, Prod.mk.injEq] at hb'
      obtain ⟨rfl, rfl⟩ := hb'
      exact ⟨by decide, (sp, 8 * sizes.length), by simp [areas], _, by omega, rfl⟩
  · have h1 := regions_lt (B := c.toCut) hb
    have h2' := regions_lt (B := c.toCut) hb2
    simp [c, rs0] at h1 h2'
    refine ⟨?_, ?_⟩ <;> simp [c] <;> omega
  · simp only [c, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · rw [Env.base_eq (env := c.envAt k (gOf σH2 (h2.envAt k g st.data)) st'.data)
        (b := gOf σH2 (h2.envAt k g st.data) 28) (n := 8) rfl,
        show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
      rfl
    · rw [Env.base_eq (env := c.envAt k (gOf σH2 (h2.envAt k g st.data)) st'.data)
        (b := gOf σH2 (h2.envAt k g st.data) 29) (n := 8) rfl,
        show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
      rfl
  · show gOf σH2 (h2.envAt k g st.data) 28 = sp + g 22 * BitVec.ofNat 64 8
    rw [e28, e22, mul8_ofNat' (by omega)]
  · show gOf σH2 (h2.envAt k g st.data) 29 = sp + (h2.envAt k g st.data).load 2 0 8 * BitVec.ofNat 64 8
    rw [e29, hl2, mul8_ofNat' (by omega)]

end

end

end ProverAsm.Bus.X64.LayoutOf.StackOffsets.Ins
