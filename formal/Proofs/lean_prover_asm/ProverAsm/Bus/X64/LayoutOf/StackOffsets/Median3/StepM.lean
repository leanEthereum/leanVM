module

public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.Median3.StepK

/-!
# `median3_rec`: the median's block

`md_step`: the bounds checks of `*a` and `*b` pass, and the sizes of `*a`, `*b`, `*c` are regions at
their addresses (`ms`). `x_step`: the bounds check of `*c` passes, and the function returns one of
`a`, `b`, `c`, memory as it was but for the stack (`Median3Post`).
-/

namespace ProverAsm.Bus.X64.LayoutOf.StackOffsets.Median3

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Whir
open ProverX64V3Clmul.Verifier.StackOffsetsClosure0Closure0

set_option Elab.async false

@[expose] public section

/-- The facts at `ms`: `md`'s, RSI `sizes`' length. -/
def PMs [Kraken.Labels] (rt : Runtime) (σ : RtState) (c v : BitVec 64) (len slen : Nat) (g : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  PMd rt σ c v len g d ∧ g 33 = BitVec.ofNat 64 slen

/-- **A failed bounds check is refuted** by the index's bound. -/
theorem panic_false [Kraken.Labels] {env : Env} {x y : Sym}
    (h : (SBool.not (.cmp .ult .W64 x y)).eval env = true)
    (hxy : (x.eval env).toNat < (y.eval env).toNat) : False := by
  simp only [SBool.eval, CmpOp.apply, low, Bool.not_eq_true'] at h
  simp only [Width.bits, BitVec.setWidth_eq, BitVec.ult, decide_eq_false_iff_not] at h
  omega

theorem frameCut_md : FrameCut md := ⟨rfl, fun q hq => by simpa [md] using hq⟩
theorem frameCut_ms : FrameCut ms := ⟨rfl, fun q hq => by simpa [ms] using hq⟩

section
variable [Host] {rt : Runtime} {S : Nat} {σ : RtState} {sizes xs : List Nat}
  {v c sp : BitVec 64} {m0 : MachineData} {k : Nat}

omit [Host] in
/-- A word of `xs`, read from a region at it. -/
theorem load_elem [Kraken.Labels] (hpre : Median3Pre rt S σ sizes xs v c sp m0) {env : Env}
    {r : Nat} {p : BitVec 64} (hp : Elem v xs.length p) (hr : env.regions[r]? = some (p, 8))
    (hk : Keeps σ S m0 env.mem0) :
    ∃ i < xs.length, env.load r 0 8 = BitVec.ofNat 64 (xs.getD i 0) := by
  obtain ⟨i, hi, rfl⟩ := hp
  exact ⟨i, by omega, Sort4.load_elem hr (src_of hpre hk) (by omega)⟩

omit [Host] in
/-- `sizes`' length, the closure's second word, read from a region at the closure. -/
theorem load_len [Kraken.Labels] (hpre : Median3Pre rt S σ sizes xs v c sp m0) {env : Env}
    {r : Nat} (hr : env.regions[r]? = some (c, 16)) (hk : Keeps σ S m0 env.mem0) :
    env.load r 8 8 = BitVec.ofNat 64 sizes.length :=
  Coarsen.load_usize hr (clos_of hpre hk).2.2.1

omit [Host] in
/-- `sizes`' address, the closure's first word, read from a region at the closure. -/
theorem load_sp [Kraken.Labels] (hpre : Median3Pre rt S σ sizes xs v c sp m0) {env : Env}
    {r : Nat} (hr : env.regions[r]? = some (c, 16)) (hk : Keeps σ S m0 env.mem0) :
    env.load r 0 8 = sp := by
  have hu := (clos_of hpre hk).2.1
  rw [show c = c + BitVec.ofNat 64 0 by simp] at hu
  rw [Coarsen.load_usize hr hu, BitVec.ofNat_toNat, BitVec.setWidth_eq]

omit [Host] in
/-- A word of `xs` is an index of `sizes`. -/
theorem elem_lt [Kraken.Labels] (hpre : Median3Pre rt S σ sizes xs v c sp m0) {i : Nat} (hi : i < xs.length) :
    (BitVec.ofNat 64 (xs.getD i 0)).toNat < (BitVec.ofNat 64 sizes.length).toNat := by
  obtain ⟨-, hv, hxs, -⟩ := pre_parts hpre
  have hx : xs.getD i 0 < sizes.length := hxs _ (by
    rw [← List.getElem_eq_getD (h := hi)]; exact List.getElem_mem _)
  have hlen : sizes.length < 2 ^ 64 := by
    have := (sizes_of hpre (d := m0.dmem) fun _ _ => rfl).1
    unfold NoWrap at this; omega
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hlen]
  exact hx

omit [Host] in
/-- **The size of a word of `xs`**: its 8 bytes in `sizes` the function's own, not wrapping. -/
theorem size_mine [Kraken.Labels] (hpre : Median3Pre rt S σ sizes xs v c sp m0) {i : Nat} (hi : i < xs.length) :
    NoWrap (sp + BitVec.ofNat 64 (xs.getD i 0) * BitVec.ofNat 64 8) 8 ∧
      ∀ j < 8, Mine σ S m0 (sp + BitVec.ofNat 64 (xs.getD i 0) * BitVec.ofNat 64 8 +
        BitVec.ofNat 64 j) := by
  obtain ⟨-, -, hxs, -⟩ := pre_parts hpre
  have hx : xs.getD i 0 < sizes.length := hxs _ (by
    rw [← List.getElem_eq_getD (h := hi)]; exact List.getElem_mem _)
  have hnw : sp.toNat + 8 * sizes.length ≤ 2 ^ 64 := (sizes_of hpre (d := m0.dmem) fun _ _ => rfl).1
  rw [Sort4.ofNat_mul8]
  refine ⟨?_, fun j hj => ?_⟩
  · unfold NoWrap; rw [toNat_add_ofNat _ _ (by omega)]; omega
  · rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact mine_pre hpre (x := (sp, 8 * sizes.length)) (by simp [rsPre]) (by omega)

/-- **From the median's block to the sizes' loads.** -/
theorem md_step (hp : Placed code k) (hS : 64 ≤ S) (hpre : Median3Pre rt S σ sizes xs v c sp m0)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 64 (Out σ S m0) NoH md (PMd rt σ c v xs.length) g st (rtRel σ.own)) :
    Eventually (step1 Host.exe) (fun st' =>
      ∃ g', At2 k m0 64 (Out σ S m0) NoH ms (PMs rt σ c v xs.length sizes.length) g' st' (rtRel σ.own)) st := by
  obtain ⟨hdf, hinv, e18, e19, e20, e21⟩ := id hA.p
  obtain ⟨ia, hia, ha⟩ := e19
  obtain ⟨ib, hib, hb⟩ := e20
  obtain ⟨ic, hic, hcc⟩ := e21
  have z0 : BitVec.ofInt 64 0 = 0#64 := rfl
  have hkA := keeps_at hpre hS hA frameCut_md
  let E := md.envAt k g st.data
  have hb2 : E.regions[2]? = some (c, 16) := by show some (g 18, 16) = _; rw [e18]
  have L2 := load_len hpre hb2 hkA
  have L0 := load_sp hpre hb2 hkA
  have La : E.load 3 0 8 = BitVec.ofNat 64 (xs.getD ia 0) :=
    Sort4.load_elem (show some (g 19, 8) = _ by rw [ha]) (src_of hpre hkA) (by omega)
  have Lb : E.load 4 0 8 = BitVec.ofNat 64 (xs.getD ib 0) :=
    Sort4.load_elem (show some (g 20, 8) = _ by rw [hb]) (src_of hpre hkA) (by omega)
  have Lc : E.load 5 0 8 = BitVec.ofNat 64 (xs.getD ic 0) :=
    Sort4.load_elem (show some (g 21, 8) = _ by rw [hcc]) (src_of hpre hkA) (by omega)
  have hsz : ∀ x, BinOp.apply .add .W64 (E.load 2 0 8) (BinOp.apply .mul .W64 x (BitVec.ofNat 64 8)) =
      sp + x * BitVec.ofNat 64 8 := fun x => by
    simp only [BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq, L0]
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wMd ⟨trivial, trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_,
    trivial⟩
  · refine (panic_false hc.1 ?_).elim
    show (E.load 3 0 8).toNat < (E.load 2 8 8).toNat
    rw [La, L2]; exact elem_lt hpre (by omega)
  · refine (panic_false hc.1 ?_).elim
    show (E.load 4 0 8).toNat < (E.load 2 8 8).toNat
    rw [Lb, L2]; exact elem_lt hpre (by omega)
  · have hk : KeptRel (rtRel σ.own) m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
    have hkeep := keeps_leaf hpre hS hA frameCut_md hm wwMd
    set g' := gOf σMM E with hg'
    have e22 : g' 22 = sp + BitVec.ofNat 64 (xs.getD ia 0) * BitVec.ofNat 64 8 := by
      show BinOp.apply .add .W64 (E.load 2 0 8) (BinOp.apply .mul .W64 (E.load 3 0 8)
        (BitVec.ofNat 64 8)) = _
      rw [hsz, La]
    have e23 : g' 23 = sp + BitVec.ofNat 64 (xs.getD ib 0) * BitVec.ofNat 64 8 := by
      show BinOp.apply .add .W64 (E.load 2 0 8) (BinOp.apply .mul .W64 (E.load 4 0 8)
        (BitVec.ofNat 64 8)) = _
      rw [hsz, Lb]
    have e24 : g' 24 = sp + BitVec.ofNat 64 (xs.getD ic 0) * BitVec.ofNat 64 8 := by
      show BinOp.apply .add .W64 (E.load 2 0 8) (BinOp.apply .mul .W64 (E.load 5 0 8)
        (BitVec.ofNat 64 8)) = _
      rw [hsz, Lc]
    have Lc' : (ms.envAt k g' st'.data).load 5 0 8 = E.load 5 0 8 := by
      rw [Lc]
      exact Sort4.load_elem (show some (g 21, 8) = _ by rw [hcc]) (src_of hpre hkeep) (by omega)
    refine .done _ ⟨_, hA.nextF (B := ms) hm hpc (k0 := 18) (σ := σMM) (p := 6)
      (lim := [(0, 0, 64)]) okMdMs ?_ ?_ (fun q hq => by cases hq)
      (fun a h => .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel)
        (h.elim id False.elim)))
      ⟨⟨(Coarsen.df_leaf hm).trans hdf, inv_leaf hpre hS hA rfl hm wwMd hinv, e18,
        ⟨ia, hia, ha⟩, ⟨ib, hib, hb⟩, ⟨ic, hic, hcc⟩⟩, L2⟩⟩
    · refine fresh_mine hpre hS hk rfl (fun r hr bb n hbb => ?_) (fun r b2 n2 hb2 hro => ?_)
      · rw [Cut.regions_get] at hbb
        match r, hr, hbb with
        | 6, _, hbb =>
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbb).symm
          have := size_mine hpre (i := ia) (by omega)
          exact ⟨by decide, by decide, by show NoWrap (g' 22) 8; rw [e22]; exact this.1,
            fun j hj => by show Mine σ S m0 (g' 22 + _); rw [e22]; exact this.2 j hj⟩
        | 7, _, hbb =>
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbb).symm
          have := size_mine hpre (i := ib) (by omega)
          exact ⟨by decide, by decide, by show NoWrap (g' 23) 8; rw [e23]; exact this.1,
            fun j hj => by show Mine σ S m0 (g' 23 + _); rw [e23]; exact this.2 j hj⟩
        | 8, _, hbb =>
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbb).symm
          have := size_mine hpre (i := ic) (by omega)
          exact ⟨by decide, by decide, by show NoWrap (g' 24) 8; rw [e24]; exact this.1,
            fun j hj => by show Mine σ S m0 (g' 24 + _); rw [e24]; exact this.2 j hj⟩
        | r + 9, _, hbb => cases hbb
      · rw [Cut.regions_get] at hb2
        match r, hb2, hro with
        | 0, hb2, _ =>
          rw [← Option.some.inj hb2]
          exact congrArg (·, 72) (by show g 17 = _; rw [← hA.fixed.base]; simp)
        | 1, _, hro => exact absurd (by decide) hro
        | 2, _, hro => exact absurd (by decide) hro
        | 3, _, hro => exact absurd (by decide) hro
        | 4, _, hro => exact absurd (by decide) hro
        | 5, _, hro => exact absurd (by decide) hro
        | 6, _, hro => exact absurd (by decide) hro
        | 7, _, hro => exact absurd (by decide) hro
        | 8, _, hro => exact absurd (by decide) hro
        | r + 9, hb2, _ => cases hb2
    · intro q hq
      simp only [ms, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · show BinOp.apply .add .W64 (g' 34) (BinOp.apply .mul .W64 (g' 31) (BitVec.ofNat 64 8)) =
          g' 22 + BitVec.ofInt 64 0
        rw [z0, BitVec.add_zero]; rfl
      · show BinOp.apply .add .W64 (g' 34) (BinOp.apply .mul .W64 (g' 32) (BitVec.ofNat 64 8)) =
          g' 23 + BitVec.ofInt 64 0
        rw [z0, BitVec.add_zero]; rfl
      · show BinOp.apply .add .W64 (g' 34) (BinOp.apply .mul .W64 ((ms.envAt k g' st'.data).load 5 0 8)
          (BitVec.ofNat 64 8)) = g' 24 + BitVec.ofInt 64 0
        rw [z0, BitVec.add_zero, Lc']; rfl

end

end

end ProverAsm.Bus.X64.LayoutOf.StackOffsets.Median3
