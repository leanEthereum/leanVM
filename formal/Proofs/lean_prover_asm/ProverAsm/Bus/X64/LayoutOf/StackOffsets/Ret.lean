module

public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.End

/-!
# `stack_offsets`: the return

`x_step`: the result's four words (the `Vec`'s capacity `n`, buffer and length `n`, then the
log-size), the pops and the return, with `StackOffsetsPost`: for no sizes the dangling pointer `8`
and no new live block, else the offsets' buffer, handed out during the call.
-/

namespace ProverAsm.Bus.X64.LayoutOf.StackOffsets

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Whir ProverAsm.Model.Layout
open ProverAsm.Bus.X64 (RtAt NewBlk)
open ProverX64V3Clmul.Verifier.MultilinearStackOffsets

set_option Elab.async false

@[expose] public section

sym_walk wX := run code (jumpTable code) cuts x.i x.S

/-- The model for no sizes: no offsets, the log-size `0`. -/
theorem stackOffsetsRs_nil : stackOffsetsRs [] = ([], 0) := by
  rw [stackOffsetsRs_eq]; rfl

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {sizes : List Nat}
  {m0 : MachineData} {g : Nat → BitVec 64} {st : MachineState}

/-- **The return**: `StackOffsetsPost`. -/
theorem x_step {Stp : MachineState → Prop} (hp : Placed code k) (hpre : StackOffsetsPre rt S σ0 sizes m0) (hS : 80 ≤ S)
    (hA : At2 k m0 80 (Out σ0 S m0) (Hp σ0 m0) x (PX rt σ0 m0 sizes) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (Done Stp rt S σ0 sizes m0) st := by
  obtain ⟨hdf, hcase⟩ := hA.p
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  obtain ⟨-, -, -, h3n, -, -, hn63, ⟨hall, -⟩, -⟩ := pre_parts hpre
  obtain ⟨⟨hnwr, -⟩, -⟩ := hall (reg m0 .rdi, 32) (by simp)
  unfold NoWrap at hnwr
  have h80 := ProverAsm.Commit.X64.toNat_sub_ofNat (x := rspOf m0) (n := 80) (by omega)
  have h5 : g 5 = reg m0 .rdi := hA.fixed.regs .rdi
  have h3 : (g 3).toNat = sizes.length := by
    rw [show (3 : Nat) = Reg64.rdx.idx from rfl, hA.fixed.regs .rdx]; exact h3n
  have hb1 : (x.envAt k g st.data).regions[1]? = some (reg m0 .rdi, 32) := by
    show some (g 5, 32) = _; rw [h5]
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wX ⟨trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨e1, e2, e3, e4⟩ := hA.exit hm hpc (lim := [(1, 0, 32)]) (by decide +kernel)
  have w0 := Coarsen.usize_leaf (off := 0) (v := .var 3) hm hb1 (by decide) (by decide +kernel)
  have w8 := Coarsen.usize_leaf (off := 8) (v := .var 32) hm hb1 (by decide) (by decide +kernel)
  have w16 := Coarsen.usize_leaf (off := 16) (v := .var 3) hm hb1 (by decide) (by decide +kernel)
  have w24 := Coarsen.usize_leaf (off := 24) (v := .var 37) hm hb1 (by decide) (by decide +kernel)
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at w0
  simp only [Coarsen.envAt_vars, Sym.eval, h3] at w0 w8 w16 w24
  -- the bytes the leaf writes: the result's
  have hres : ∀ a, InLim (x.envAt k g st.data) [(1, 0, 32)] a → Mine σ0 S m0 a :=
    fun a ⟨q, hq, b, sz, hb, h1, h2⟩ => by
      rw [List.mem_singleton] at hq
      subst hq
      rw [hb1, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      obtain ⟨i, hi, rfl⟩ := addr_of_range (b := reg m0 .rdi) (a := a) (n := 32) (by simpa using h1) h2
      exact res_mine hpre hi
  have hso := hm.sameOutside_within hA.wf (lim := [(1, 0, 32)]) (by decide +kernel)
  have hk : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
  -- the memory the run changed
  have hso0 : SameOutside m0.dmem st'.data.dmem (fun a => σ0.own a ∨ scratch m0 S a ∨
      InRange (reg m0 .rdi) 32 a ∨ (m0.dmem.get? a).isNone) := e4.mono fun a h => by
    rcases h with h | h | h | h
    · obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
      simp only [x, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
        or_false] at hq
      rcases hq with rfl | rfl
      · have hb0 : (x.envAt k g st.data).regions[0]? = some (g 17, 88) := rfl
        rw [hb0, Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        rw [base17 hA, h80] at h1 h2
        refine .inr (.inl (frame_scratch hpre hS ?_))
        rw [inRange_iff (by rw [h80]; omega), h80]
        simp only at h1 h2
        omega
      · rw [hb1, Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        refine .inr (.inr (.inl ?_))
        rw [inRange_iff (by omega)]
        simp only at h1 h2
        omega
    · exact h.elim .inl fun h => .inr (.inr (.inr h))
    · exact (out_scratch hpre h).elim .inl fun h => .inr (.inl h)
    · exact .inr (.inr (.inr h))
  have hresR : ∀ a, InLim (x.envAt k g st.data) [(1, 0, 32)] a → InRange (reg m0 .rdi) 32 a :=
    fun a ⟨q, hq, b, sz, hb, h1, h2⟩ => by
      rw [List.mem_singleton] at hq
      subst hq
      rw [hb1, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      rw [inRange_iff (by omega)]
      simp only at h1 h2
      omega
  have hrtx : ∀ {σ : RtState}, RtAt rt σ0 m0 σ st.data → RtAt rt σ0 m0 σ st'.data := fun hrt =>
    hrt.frame hso hk (fun a ha => mine_not_own hrt (hres a ha)) fun l hl i hi h =>
      ((pre_parts hpre).2.2.2.2.2.2.2.1.1 (reg m0 .rdi, 32) (by simp)).2.2 l hl i hi (hresR _ h)
  have hpost : ∀ {σ : RtState}, RtAt rt σ0 m0 σ st.data →
      RtPost rt S σ0 σ (InRange (reg m0 .rdi) 32) m0 st'.data := fun hrt =>
    ⟨rtPost_saved e3 fun _ h => h, (hrtx hrt).1, (hrtx hrt).2.1.1, hso0, fun a h => ((hrtx hrt).2.2 a h).imp id .inl,
      (hrtx hrt).last⟩
  have hng : ∀ {σ : RtState}, RtAt rt σ0 m0 σ st.data → NoGift σ0 σ m0 := fun hrt a h => (hrtx hrt).2.2 a h
  have hcap : sizes.length < 2 ^ 63 := by omega
  refine .done _ (.inl ⟨e1, e2, ?_⟩)
  rcases hcase with ⟨hn0, h32, h37, hrt⟩ | ⟨hn, σ, hrt, hlive, hnb, h32z, h32a, hoffs, h37⟩
  · have hnil : sizes = [] := List.eq_nil_of_length_eq_zero hn0
    subst hnil
    rw [h32] at w8
    rw [h37] at w24
    unfold StackOffsetsPostK
    rw [stackOffsetsRs_nil]
    exact ⟨σ0, 8#64, hpost hrt, hng hrt, ⟨⟨0, w0, w8, w16, le_rfl, by decide, by decide, by decide⟩,
      ⟨by unfold NoWrap; decide, fun i h => absurd h (Nat.not_lt_zero _)⟩⟩, w0, w24, .inl ⟨rfl, rfl⟩,
      (Coarsen.df_leaf hm).trans hdf⟩
  · have hlen : (stackOffsetsRs sizes).1.length = sizes.length := by
      rw [stackOffsetsRs_eq, foldAt_length]
    have hoffs' : UsizesAt st'.data.dmem (g 32) (stackOffsetsRs sizes).1 :=
      UsizesAt.of_eq hoffs fun i hi => hso _ fun ha => by
        rw [hlen] at hi
        have hm' := hres _ ha
        rcases (hnb.2.2 i hi).1 with h | h
        · exact hm'.2.1 h
        · exact hm'.not_unm h
    refine ⟨σ, g 32, hpost hrt, hng hrt, ⟨⟨sizes.length, w0, w8, by rw [hlen]; exact w16, by rw [hlen], hcap,
      h32z, h32a⟩, hoffs'⟩, w0, ?_, .inr ⟨hn, ⟨fun i hi => hk _ (hnb.1 i hi), hnb.2.1,
      fun i hi => ⟨?_, (hnb.2.2 i hi).2, fun hs => ?_⟩⟩, hlive⟩, (Coarsen.df_leaf hm).trans hdf⟩
    · rw [← h37]; exact w24
    · rcases (hnb.2.2 i hi).1 with h | h
      · exact .inl h
      · exact .inr (.inl h)
    · obtain ⟨hm', ho⟩ := stack_ok hpre hs
      rcases (hnb.2.2 i hi).1 with h | h
      · exact ho h
      · unfold Unm at h; rw [Option.isNone_iff_eq_none.mp h] at hm'; cases hm'

end

end

end ProverAsm.Bus.X64.LayoutOf.StackOffsets
