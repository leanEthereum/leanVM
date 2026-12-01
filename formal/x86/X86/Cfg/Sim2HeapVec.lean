module

public import X86.Cfg.Sim2HeapLib
public import X86.Pilot.FromElemUsize

/-!
# Heap cuts: `vec![0usize; n]`

`At2H.fromElemUsize`: a call to `vec::from_elem_global::<usize>(out, 0, n)` from the frame's base, `out` 24 bytes of
the frame (`clim`): the vector's block, `8 n` bytes (empty for `n = 0`), `B`'s new heap range (`At2H.call`,
`CallEffH.one`). Its stack (`ZStk 48`) is `stack + 120` bytes of the window.
-/

namespace X86.Cfg

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.MallocKit X86.Pilot.ZeroedKit

@[expose] public section

section
variable [XHostV] [AllocModel] {k : Nat} {m0 : MachineData} {fsz c : Nat} {A B : Cut2H}
  {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st1 : MachineState} {S : SState}

/-- **A call to `vec![0usize; n]`** into `out`, bytes `o` to `o + 24` of the frame: `B`'s new heap range the block. -/
theorem At2H.fromElemUsize (hA : At2H k m0 fsz (allocO m0 fsz c) A P g st) (hw : AllocWin m0 fsz c) (hc : 120 ≤ c)
    (hal16 : (rspOf m0).toNat % 16 = 8) (hf16 : fsz % 16 = 0) (hm : Match (A.envAt k g st.data) S st1.data)
    {l : Label} {i : Nat} (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call l i))
    (hfe : Spec (Labels.label l) FromElemUsize.Pre FromElemUsize.Post) (hi : B.i = i) {σ0 : List (Nat × Sym)}
    {res : List (Reg64 × Nat)} {resM : List (Nat × Nat × Nat)} {lim : List (Nat × Nat × Nat)} {o : Nat}
    (hok : callOk2H σ0 res resM A B S lim [(0, o, o + 24)] = true) (hfc : frameCall A.toCut S fsz = true)
    (ho : 8 ≤ o) (ho2 : o + 24 ≤ fsz + 8) (hdi : reg st1.data .rdi = g 17 + BitVec.ofNat 64 o)
    (hsi : reg st1.data .rsi = 0) (hn8 : 8 * (reg st1.data .rdx).toNat ≤ 9223372036854775800)
    (hB : ∀ st2 : MachineState, FromElemUsize.Post st1.data st2.data →
      heapOf (B.heap.drop A.heap.length) (B.envAt k (gCH σ0 res resM A B S (A.envAt k g st.data) st2.data) st2.data) =
        [(FromElemUsize.blk st1.data st2.data, 8 * (reg st1.data .rdx).toNat)] ∧
      (∀ q ∈ B.aliases, q.1.eval (B.envAt k (gCH σ0 res resM A B S (A.envAt k g st.data) st2.data) st2.data) =
        (B.envAt k (gCH σ0 res resM A B S (A.envAt k g st.data) st2.data) st2.data).base q.2.1 +
          BitVec.ofInt 64 q.2.2) ∧
      P' (gCH σ0 res resM A B S (A.envAt k g st.data) st2.data) st2.data) :
    Eventually stepX
      (fun st2 => At2H k m0 fsz (allocO m0 fsz c) B P' (gCH σ0 res resM A B S (A.envAt k g st.data) st2.data) st2)
      st1 := by
  have w1 := hA.win hw hm hfc (K := stack + 80) (by omega)
  have w2 := hA.win hw hm hfc (K := 120) (by omega)
  have hr1 := hA.rsp_call hm hfc
  obtain ⟨hW, hF⟩ := hw.nat
  have hsp := hw.sp
  have hdf : st1.data.df = false := (hm.df.trans hA.df).trans hw.df
  have eWZ : WZ 48 st1.data = rspOf st1.data - BitVec.ofNat 64 (stack + 80) := by
    unfold WZ
    rw [show stack + 32 + 48 = stack + 80 by omega]
  have eZZ : ZZ 48 st1.data = rspOf st1.data - BitVec.ofNat 64 120 := rfl
  have h1 : (rspOf st1.data).toNat = (rspOf m0).toNat - fsz := by rw [hr1, hF]
  have hfc' := hfc
  simp only [frameCall, Bool.and_eq_true, beq_iff_eq] at hfc'
  have hb0 : (A.regions g)[0]? = some (g 17, fsz + 8) := by rw [Cut.regions_get, hfc'.1]; rfl
  have h17 : (g 17).toNat = (rspOf m0).toNat - fsz := by rw [hA.fixed.base_eq, hF]
  have hnw0 := hA.wf.noWrap 0 _ _ hb0
  unfold NoWrap at hnw0
  have hout : (g 17 + BitVec.ofNat 64 o).toNat = (g 17).toNat + o := toNat_add_ofNat _ _ (by omega)
  have hmap0 : Mapped st1.data.dmem (g 17) (fsz + 8) := fun j hj => (hm.kept hA.wf) _ (hA.wf.mapped 0 _ _ hb0 j hj)
  have aW := hA.argWin hw hm hfc (K := stack + 80) (by omega) hb0 (o := o) (len := 24) ho2 (by decide) (.inr ho)
  have aZ := hA.argWin hw hm hfc (K := 120) (by omega) hb0 (o := o) (len := 24) ho2 (by decide) (.inr ho)
  have aG := apart_within (b := g 17 + BitVec.ofNat 64 o) (n := 24) (by unfold Within; omega)
    (hA.outer 0 _ _ hb0 _ (reg_memO m0 fsz c))
  have stk : ZStk 48 st1.data :=
    { sp := by have := w1.1; omega
      zLo := w2.1
      al := by rw [h1]; omega
      wMap := by rw [eWZ, show stack + 40 + 48 = stack + 80 + 8 by omega]; exact w1.2.1
      wNw := by rw [eWZ, show stack + 40 + 48 = stack + 80 + 8 by omega]; exact w1.2.2.1
      wG := by rw [eWZ, show stack + 40 + 48 = stack + 80 + 8 by omega]; exact w1.2.2.2.1
      zMap := by rw [eZZ]; exact fun j hj => w2.2.1 j (by omega)
      zNw := by rw [eZZ]; exact w2.2.2.1.mono (by omega)
      zG := by
        rw [eZZ]
        have := w2.2.2.2.1
        unfold Apart at this ⊢
        omega
      df := hdf }
  have hpre : FromElemUsize.Pre st1.data :=
    ⟨stk, .inl hsi, hn8, by unfold FromElemUsize.outOf; rw [hdi]; exact hmap0.shift (by omega),
      by unfold FromElemUsize.outOf NoWrap; rw [hdi, hout]; omega,
      by unfold FromElemUsize.outOf; rw [hdi, eWZ, show stack + 88 = stack + 80 + 8 by omega]; exact aW,
      by
        unfold FromElemUsize.outOf
        rw [hdi, eZZ]
        unfold Apart at aZ ⊢
        omega,
      by unfold FromElemUsize.outOf; rw [hdi]; exact aG⟩
  refine At2H.call hA hm hpc hfe hpre hi hok fun st2 hq => ?_
  obtain ⟨hX, hal, hP⟩ := hB st2 hq
  obtain ⟨-, -, h0, hpos, hso, hsv⟩ := hq
  refine ⟨?_, hal, hP⟩
  rw [hX]
  have hwin : Mapped st1.data.dmem (winBase m0 fsz c) (stack + c) :=
    hw.map.of_kept (hA.kept.trans (hm.kept hA.wf))
  by_cases hn : FromElemUsize.nOf st1.data = 0
  · have hn' : (reg st1.data .rdx).toNat = 0 := hn
    rw [hn']
    refine CallEffH.one (hso.mono fun a ha => ?_) hsv (fun _ h => absurd h (Nat.not_lt_zero _))
      (fun _ h => absurd h (Nat.not_lt_zero _)) (by unfold NoWrap; omega) fun h => absurd h (Nat.lt_irrefl 0)
    rcases ha with ha | ha | ha | ha | ha
    · refine .inl ⟨_, List.mem_singleton_self _, g 17, fsz + 8, hb0, ?_⟩
      unfold FromElemUsize.outOf at ha
      rw [hdi, inRange_iff (by rw [hout]; omega), hout] at ha
      simp only
      omega
    · unfold FromElemUsize.nOf at ha
      rw [hn'] at ha
      exact .inr (.inr ha)
    · exact .inr (.inl ⟨_, reg_memO m0 fsz c, ha⟩)
    · rw [eWZ] at ha
      exact .inr (.inl (w1.2.2.2.2 a ha))
    · rw [eZZ] at ha
      exact .inr (.inl (w2.2.2.2.2 a (by unfold InRange at ha ⊢; omega)))
  · obtain ⟨-, -, hF, -, -⟩ := hpos hn
    obtain ⟨hnw, hnone, hmapb, hreg⟩ := hF
    have hn' : FromElemUsize.nOf st1.data = (reg st1.data .rdx).toNat := rfl
    rw [hn'] at hnw hnone hmapb hreg
    refine CallEffH.one (hso.mono fun a ha => ?_) hsv hnone hmapb hnw fun hn0 q hq => ?_
    · rcases ha with ha | ha | ha | ha | ha
      · refine .inl ⟨_, List.mem_singleton_self _, g 17, fsz + 8, hb0, ?_⟩
        unfold FromElemUsize.outOf at ha
        rw [hdi, inRange_iff (by rw [hout]; omega), hout] at ha
        simp only
        omega
      · exact .inr (.inr ha)
      · exact .inr (.inl ⟨_, reg_memO m0 fsz c, ha⟩)
      · rw [eWZ] at ha
        exact .inr (.inl (w1.2.2.2.2 a ha))
      · rw [eZZ] at ha
        exact .inr (.inl (w2.2.2.2.2 a (by unfold InRange at ha ⊢; omega)))
    · simp only [allocO, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · show Apart _ _ (winBase m0 fsz c) (stack + c)
        have hs := sep_fresh hwin hnone
        unfold SepH at hs
        rcases hs with hs | hs | hs
        · omega
        · omega
        · unfold Apart at hs ⊢
          omega
      · exact hreg

end

end

end X86.Cfg
