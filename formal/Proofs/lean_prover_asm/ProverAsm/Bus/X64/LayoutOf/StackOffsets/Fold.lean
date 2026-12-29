module

public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.FoldMath

/-!
# `stack_offsets`: the fold's head

`f_step`: the fold reads the order's `j`th index; its bounds check cannot fail, every index of the
order being a block's (it ends at a stop, as `panic_bounds_check` would), and the body follows with
the index's size in `sizes` (region 10, read-only) and its offset's word (region 11, born) as new
regions (`fresh_gq`).
-/

namespace ProverAsm.Bus.X64.LayoutOf.StackOffsets

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Whir ProverAsm.Model.Layout
open ProverAsm.Bus.X64 (RtAt NewBlk)
open ProverX64V3Clmul.Verifier.MultilinearStackOffsets

set_option Elab.async false

@[expose] public section

sym_walk wF := run code (jumpTable code) cuts f.i f.S

/-- The index the fold reads, the order's word. -/
def ldIdx : Sym := .load 10 0 8

/-- The edge from `f` to `gq`: the index, its size's address and its offset's. -/
def σFG : List (Nat × Sym) :=
  [(36, ldIdx), (35, .bin .add .W64 (.var 4) (.bin .mul .W64 ldIdx (.lit 8))),
    (28, .bin .add .W64 (.var 32) (.bin .mul .W64 ldIdx (.lit 8)))]

/-- Apart from a range, apart from a part of it. -/
theorem apart_sub {a b : BitVec 64} {n m o m' : Nat} (h : Apart a n b m) (hnw : NoWrap b m)
    (ho : o + m' ≤ m) (hm' : 0 < m') : Apart a n (b + BitVec.ofNat 64 o) m' := by
  unfold Apart NoWrap at *
  rw [toNat_add_ofNat _ _ (by omega)]
  omega

/-- `8 x` as the machine multiplies it. -/
theorem mul8_ofNat {x : Nat} (h : 8 * x < 2 ^ 64) :
    BitVec.ofNat 64 x * BitVec.ofNat 64 8 = BitVec.ofNat 64 (8 * x) := by
  apply BitVec.eq_of_toNat_eq
  rw [mul8_toNat (by rw [BitVec.toNat_ofNat]; omega), BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {sizes : List Nat}
  {m0 : MachineData} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
  {st : MachineState}

/-- **The fold body's new regions**: `sizes`' word (region 10, read-only) and a word of the offsets'
buffer (region 11, born). -/
theorem fresh_gq (hpre : StackOffsetsPre rt S σ0 sizes m0) (hS : 80 ≤ S)
    (hA : At2 k m0 80 (Out σ0 S m0) (Hp σ0 m0) f P g st (rtRel σ0.own)) {g' : Nat → BitVec 64}
    (hB : ∀ r < 10, (gq.regions g')[r]? = (f.regions g)[r]?) (h17 : g' 17 = g 17) (h5 : g' 5 = g 5)
    {σ : RtState} {d : MachineData} {o : Nat} (ho : o + 8 ≤ 8 * sizes.length)
    (h35 : g' 35 = reg m0 .rsi + BitVec.ofNat 64 o) (hmap : Mapped d.dmem (g' 35) 8)
    (hnb : NewBlk σ0 m0 σ d (g' 28) 8) : Fresh2 m0 d (Out σ0 S m0) gq g' 10 := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  obtain ⟨-, -, hsz, -, -, -, -, ⟨-, hpw⟩, -⟩ := pre_parts hpre
  have hmine : ∀ i < 8, Mine σ0 S m0 (g' 35 + BitVec.ofNat 64 i) := fun i hi => by
    rw [h35, addr_add]; exact sizes_mine hpre (by omega)
  have hnwS := hsz.1
  have hnw : NoWrap (g' 35) 8 := by
    unfold NoWrap at hnwS ⊢; rw [h35, toNat_add_ofNat _ _ (by omega)]; omega
  have hap : Apart (g' 28) 8 (g' 35) 8 := Coarsen.apart_newBlk (by decide)
    (fun i hi => (hnb.2.2 i hi).1) (by decide) fun i hi => ⟨(hmine i hi).1, (hmine i hi).2.1⟩
  have hlen : gq.rs.length = 12 := rfl
  intro r hr b n hb
  have hr12 := regions_lt (B := gq.toCut) hb
  rw [hlen] at hr12
  have hr' : r = 10 ∨ r = 11 := by omega
  rcases hr' with rfl | rfl
  · have e : (gq.regions g')[10]? = some (g' 35, 8) := rfl
    rw [e, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    refine ⟨hmap, hnw, fun r2 b2 n2 hne hb2 hro => ?_, fun _ i hi => (hmine i hi).not_out hpre,
      fun h => absurd h (by decide)⟩
    have hro' : r2 ∉ gq.ro := hro.resolve_left (by decide)
    have hr2 := regions_lt (B := gq.toCut) hb2
    rw [hlen] at hr2
    interval_cases r2
    · have e : (gq.regions g')[0]? = some (g' 17, 88) := rfl
      rw [e, Option.some.injEq, Prod.mk.injEq] at hb2
      obtain ⟨rfl, rfl⟩ := hb2
      rw [h17, base17 hA]
      exact apart_symm (apart_frame_of_mine hS0 hS hS1 (by decide) hmine)
    · have e : (gq.regions g')[1]? = some (g' 5, 32) := rfl
      rw [e, Option.some.injEq, Prod.mk.injEq] at hb2
      obtain ⟨rfl, rfl⟩ := hb2
      rw [h5, show (5 : Nat) = Reg64.rdi.idx from rfl, hA.fixed.regs .rdi, h35]
      have h1 : Apart (reg m0 .rdi) 32 (reg m0 .rsi) (8 * sizes.length) := by
        simpa using hpw
      exact apart_symm (apart_sub h1 hnwS ho (by decide))
    iterate 8 · exact absurd (by decide) hro'
    · exact absurd rfl hne
    · have e : (gq.regions g')[11]? = some (g' 28, 8) := rfl
      rw [e, Option.some.injEq, Prod.mk.injEq] at hb2
      obtain ⟨rfl, rfl⟩ := hb2
      exact apart_symm hap
  · have e : (gq.regions g')[11]? = some (g' 28, 8) := rfl
    rw [e, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    refine ⟨hnb.1, hnb.2.1, fun r2 b2 n2 hne hb2 _ => ?_, fun h => absurd (by decide) h,
      fun _ i hi => ?_⟩
    · have hr2 := regions_lt (B := gq.toCut) hb2
      rw [hlen] at hr2
      by_cases h10 : r2 < 10
      · rw [hB r2 h10] at hb2
        obtain ⟨hn2, he⟩ := std_ok hpre hS (std_mem hA (fun r hr => by interval_cases r <;> rfl) rfl
          h10 hb2)
        exact Coarsen.apart_newBlk (by decide) (fun i hi => (hnb.2.2 i hi).1) hn2 he
      · have : r2 = 10 := by omega
        subst this
        have e : (gq.regions g')[10]? = some (g' 35, 8) := rfl
        rw [e, Option.some.injEq, Prod.mk.injEq] at hb2
        obtain ⟨rfl, rfl⟩ := hb2
        exact hap
    · rcases (hnb.2.2 i hi).1 with h | h
      · exact .inl (.inl h)
      · exact .inr (Option.isNone_iff_eq_none.mp h)

/-- **The fold's head**: the order's `j`th index, then the body at the same position; its bounds
check ends at a stop. -/
theorem f_step {Stp : MachineState → Prop} (hp : Placed code k) (hpre : StackOffsetsPre rt S σ0 sizes m0) (hS : 80 ≤ S)
    (hA : At2 k m0 80 (Out σ0 S m0) (Hp σ0 m0) f (PF rt σ0 m0 sizes) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => Done Stp rt S σ0 sizes m0 st' ∨
      ∃ g', At2 k m0 80 (Out σ0 S m0) (Hp σ0 m0) gq (PG rt σ0 m0 sizes) g' st' (rtRel σ0.own) ∧ g' 33 = g 33) st := by
  obtain ⟨hdf, h27, j, hj, h33, h28, σ1, hrt, hlive, hnb26, hnb32, h26z, h26a, h32z, h32a, hord,
    hoffs, h34⟩ := hA.p
  have hn8 := len8 hpre
  have hjo : j < (offsetsOrder sizes).length := by rw [order_length]; exact hj
  have hidx : (offsetsOrder sizes)[j] < sizes.length := order_lt sizes (List.getElem_mem hjo)
  have hb10 : (f.envAt k g st.data).regions[10]? = some (g 28, 8) := rfl
  have h33' : g 33 = BitVec.ofNat 64 (8 * j) :=
    BitVec.eq_of_toNat_eq (by rw [h33, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
  have h4 : g 4 = reg m0 .rsi := hA.fixed.regs .rsi
  have hld : (f.envAt k g st.data).load 10 0 8 = BitVec.ofNat 64 (offsetsOrder sizes)[j] := by
    refine Coarsen.load_usize hb10 ?_
    show UsizeAt st.data.dmem _ _
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, h28, h33']
    exact hord.2 j hjo
  have h3n : (g 3).toNat = sizes.length := by
    rw [show (3 : Nat) = Reg64.rdx.idx from rfl, hA.fixed.regs .rdx]
    exact (pre_parts hpre).2.2.2.1
  have h3x : ∀ {cs}, CondsOk (f.envAt k g st.data) ((SBool.not (.cmp .ult .W64 ldIdx (.var 3)), true) :: cs) →
      False := fun h => by
    have := h.1
    simp only [ldIdx, SBool.eval, Sym.eval, ult64, hld, BitVec.toNat_ofNat, Coarsen.envAt_vars, h3n] at this
    rw [Nat.mod_eq_of_lt (by omega), Bool.not_eq_true', decide_eq_false_iff_not] at this
    exact this hidx
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wF ⟨rfl, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ =>
    (h3x hc).elim,
    fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  have hk : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
  have hw : writesWithin wF.S1 [] = true := by decide +kernel
  have e36 : gOf σFG (f.envAt k g st.data) 36 = BitVec.ofNat 64 (offsetsOrder sizes)[j] := hld
  have e35 : gOf σFG (f.envAt k g st.data) 35 =
      reg m0 .rsi + BitVec.ofNat 64 (8 * (offsetsOrder sizes)[j]) := by
    show BinOp.apply .add .W64 (g 4) (BinOp.apply .mul .W64 ((f.envAt k g st.data).load 10 0 8)
      (BitVec.ofNat 64 8)) = _
    rw [add64, mul8, hld, mul8_ofNat (by omega), h4]
  have e28 : gOf σFG (f.envAt k g st.data) 28 =
      g 32 + BitVec.ofNat 64 (8 * (offsetsOrder sizes)[j]) := by
    show BinOp.apply .add .W64 (g 32) (BinOp.apply .mul .W64 ((f.envAt k g st.data).load 10 0 8)
      (BitVec.ofNat 64 8)) = _
    rw [add64, mul8, hld, mul8_ofNat (by omega)]
  have hslot : NewBlk σ0 m0 σ1 st'.data (gOf σFG (f.envAt k g st.data) 28) 8 := by
    rw [e28]; exact (hnb32.kept hk).sub (o := 8 * (offsetsOrder sizes)[j]) (n' := 8) (by omega) (by decide)
  have hmap35 : Mapped st'.data.dmem (gOf σFG (f.envAt k g st.data) 35) 8 := fun i hi => by
    rw [e35, addr_add]
    have hm := sizes_mine hpre (i := 8 * (offsetsOrder sizes)[j] + i) (by omega)
    exact (hA.kept.trans hk).getRt hm.2.1 hm.1
  have hrt' := rtAt_leaf hpre hS hA rfl hm hw (by decide) hrt
  refine .done _ (.inr ⟨_, hA.nextF (k0 := 18) (B := gq) hm hpc (σ := σFG) (p := 10) (lim := [])
    (by decide +kernel)
    (fresh_gq (g' := gOf σFG (f.envAt k g st.data)) hpre hS hA (fun r hr => by interval_cases r <;> rfl) rfl rfl
      (o := 8 * (offsetsOrder sizes)[j]) (by omega) e35 hmap35 hslot)
    (fun q hq => ?_) (fun q hq => by cases hq)
    (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel) h))
      .inr)
    ⟨(Coarsen.df_leaf hm).trans hdf, h27, j, hj, h33,
      by rw [e36, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)],
      by rw [e35, e36, mul8_ofNat (by omega)],
      by rw [e28, e36, mul8_ofNat (by omega)]; rfl,
      σ1, hrt', hlive, hnb26.kept hk, hnb32.kept hk, h26z, h26a, h32z, h32a,
      heap_usizes hpre hS hA rfl hm hw (by decide) (by rw [order_length]; exact hnb26) hord,
      heap_usizes hpre hS hA rfl hm hw (by decide) (by rw [foldAt_length]; exact hnb32) hoffs,
      h34⟩, rfl⟩)
  simp only [gq, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · rw [Env.base_eq (env := gq.envAt k (gOf σFG (f.envAt k g st.data)) st'.data)
      (b := gOf σFG (f.envAt k g st.data) 35) (n := 8) rfl,
      show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    rfl
  · rw [Env.base_eq (env := gq.envAt k (gOf σFG (f.envAt k g st.data)) st'.data)
      (b := gOf σFG (f.envAt k g st.data) 28) (n := 8) rfl,
      show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    rfl

end

end

end ProverAsm.Bus.X64.LayoutOf.StackOffsets
