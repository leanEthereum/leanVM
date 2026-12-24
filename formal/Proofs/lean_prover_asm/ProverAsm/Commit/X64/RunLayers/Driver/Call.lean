module

public import ProverAsm.Commit.X64.RunLayers.Driver.Layer

/-!
# `run_layers`' driver: a closure's call

`clo_call`: a call leaf from a cut with `R8`'s regions, RSP at the frame's base, to a callee whose contract
returns or stops (`SpecOrStop`) and writes only `n` bytes of the buffer at `bl` and its scratch stack; on to a
cut `B` with the same regions, its facts given the callee's return.
-/

namespace ProverAsm.Commit.X64.RunLayers.Driver

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverX64V3Clmul.Ntt.AdditiveNttF64RunLayers

set_option Elab.async false

@[expose] public section

section
variable [Host] {k S : Nat} {a : RunLayersArgs} {m0 : MachineData}

omit [Host] in
/-- The ghosts after a call without results. -/
theorem gC_nil [Kraken.Labels] (σ : List (Nat × Sym)) (E : Env) (d : MachineData) :
    gC σ [] [] E d = gOf σ E := rfl

/-- **A closure's call** from a cut with `R8`'s regions and regions `X` apart from the buffer and the stack, RSP
at the frame's base. -/
theorem clo_call (h : RunLayersPre S a m0) (hS : 224 ≤ S) {A B : Cut2}
    {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st1 : MachineState}
    (hA : At2 k m0 224 (Out S a m0) NoH A P g st) (hG : G8 m0 g) (hb0 : Base S a m0 st.data)
    {X : List (BitVec 64 × Nat)} (hAR : A.regions g = R8 m0 ++ X)
    (hX : ∀ q ∈ X, ∀ i < q.2, ¬InRange a.bufPtr (bufLen a) (q.1 + BitVec.ofNat 64 i) ∧
      ((q.1 + BitVec.ofNat 64 i).toNat < (rspOf m0).toNat - S ∨ (rspOf m0).toNat ≤ (q.1 + BitVec.ofNat 64 i).toNat))
    {Sy : SState} (hm : Match (A.envAt k g st.data) Sy st1.data) {l : Label}
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call l B.i)) {Pc : MachineData → Prop}
    {Qc : MachineData → MachineData → Prop}
    (hspec : ∀ m, Pc m → Eventually (step1 Host.exe) (fun st ↦
      (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Qc m st.data) ∨ AtStop st)
      ⟨m, Kraken.Labels.label! l⟩) (hPc : Pc st1.data)
    (hBrs : B.rs = rs2) (hBal : B.aliases = argAl) (hBbd : B.bounds = [])
    {σ : List (Nat × Sym)} (hσ : ∀ q ∈ σ, 20 ≤ q.1)
    (hok : callOk2 σ [] [] A B 3 Sy [(0, 0, 224)] [] [] = true)
    (hcv : (A.dirty ++ [(0, 0, 224)] ++ []).all (covered σ (exOf [] []) A B) = true)
    (hrsp : Sy.reg .rsp = some (.ptr 0 0)) {Sc : Nat} (hSc : Sc + 224 ≤ S) {bl : BitVec 64} {n : Nat}
    (hbl : a.bufPtr.toNat ≤ bl.toNat ∧ bl.toNat + n ≤ a.bufPtr.toNat + bufLen a)
    (hQc : ∀ d2, Qc st1.data d2 →
      SameOutside st1.data.dmem d2.dmem (fun p ↦ InRange bl n p ∨ scratch st1.data Sc p) ∧
        Saved st1.data d2 ∧ d2.df = false)
    (hP' : ∀ d2 : MachineData, Base S a m0 d2 → Qc st1.data d2 → G8 m0 (gOf σ (A.envAt k g st.data)) →
      P' (gOf σ (A.envAt k g st.data)) d2) {Rel : (Nat → BitVec 64) → Prop}
    (hRel : Rel (gOf σ (A.envAt k g st.data))) :
    Eventually (step1 Host.exe) (fun s ↦ (∃ g', At2 k m0 224 (Out S a m0) NoH B P' g' s ∧ Rel g') ∨ AtStop s)
      st1 := by
  obtain ⟨hS0, hS1⟩ := stack_facts h
  obtain ⟨hbnw, hboff⟩ := buf_off h
  obtain ⟨hgnw, hgs, hgb⟩ := got_off h
  obtain ⟨ha, hanw, hap⟩ := args_off h
  have h224 := rsp_sub (x := rspOf m0) (n := 224) (by omega)
  let E := A.envAt k g st.data
  have h0 : E.regions[0]? = some (rspOf m0 - BitVec.ofNat 64 224, 232) := by
    show (A.regions g)[0]? = _; rw [hAR]; rfl
  have hw := writes_of_callOk2 hok
  have hk1 : Kept m0.dmem st1.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have hb1 := base_step hb0 rfl rfl hA.wf hm hw fun x hx => .inr (lim0_scr h hS h0 hx)
  have hrsp1 : rspOf st1.data = rspOf m0 - BitVec.ofNat 64 224 := by
    rw [rspOf, hm.regs .rsp _ hrsp]
    show E.base 0 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq h0]; exact BitVec.add_zero _
  have hscr : ∀ x, scratch st1.data Sc x → (rspOf m0).toNat - S ≤ x.toNat ∧ x.toNat < (rspOf m0).toNat - 224 :=
    fun x hx => by rw [scratch_iff (by rw [hrsp1, h224]; omega), hrsp1, h224] at hx; omega
  have hinb : ∀ x, InRange bl n x → InRange a.bufPtr (bufLen a) x := fun x hx => by
    rw [inRange_iff (by omega)] at hx; rw [inRange_iff hbnw]; omega
  have hlow : ∀ j, j < 20 → gOf σ E j = g j := fun j hj => gOf_below hj hσ
  have hG2 : G8 m0 (gOf σ E) := ⟨(hlow 18 (by omega)).trans hG.1, (hlow 19 (by omega)).trans hG.2⟩
  have hR2 : B.regions (gOf σ E) = R8 m0 := R8_of hBrs ((hlow 17 (by omega)).trans hA.fixed.base_eq) hG2
  refine Eventually.mono (hA.callS (B := B) (Stp := AtStop) hm hpc hspec hPc rfl (σ := σ) (res := []) (resM := [])
    (p := 3) (lim := [(0, 0, 224)]) (clim := []) (cp := [])
    (Rc := fun x => InRange bl n x ∨ scratch st1.data Sc x) hok fun st2 hq => ?_)
    fun s hs => hs.imp_left fun hs => ⟨_, hs, hRel⟩
  obtain ⟨hso, hsv, hdf⟩ := hQc st2.data hq
  have hb2 : Base S a m0 st2.data := ⟨hdf, (hb1.2.trans hso).mono fun x hx =>
    hx.elim id fun hx => hx.elim (fun hx => .inl (hinb x hx)) fun hx => .inr (by
      rw [scratch_iff hS0]; have := hscr x hx; omega)⟩
  refine ⟨⟨hso.mono fun x hx => .inr (.inl hx), fun x hx => ?_, fun r b nr hr i hi hx => ?_, hsv.2,
      fun r hr => hsv.1 r hr⟩,
    (fun c hc => by cases hc), fresh2_none (by rw [hBrs]; decide),
    (fun q hq => argAl_ok (by rw [gC_nil]; exact hR2) q (hBal ▸ hq)), (fun q hq => by rw [hBbd] at hq; cases hq),
    (fun x hx => hx.elim (fun hx => .inl (covered_all (gC_gok _ _ _ _ _) hcv hx)) fun hx => hx.elim),
    by rw [gC_nil]; exact hP' st2.data hb2 hq hG2⟩
  · rcases hx with hx | hx
    · exact .inl (.inr (hinb x hx))
    · exact .inl ((out_iff h hS).mpr (.inl (hscr x hx)))
  · have hr2 : (R8 m0 ++ X)[r]? = some (b, nr) := by rw [← hAR]; exact hr
    rcases Nat.lt_or_ge r 3 with hlt | h3
    swap
    · rw [List.getElem?_append_right (by simp [R8]; omega)] at hr2
      obtain ⟨hnb, hns⟩ := hX (b, nr) (List.mem_of_getElem? hr2) i hi
      dsimp only at hnb hns
      rcases hx with hx | hx
      · exact hnb (hinb _ hx)
      · have := hscr _ hx; omega
    have hr' : (R8 m0)[r]? = some (b, nr) := by
      rw [List.getElem?_append_left (by simp [R8]; omega)] at hr2; exact hr2
    rcases hx with hx | hx
    · have := hinb _ hx
      rw [inRange_iff hbnw] at this
      match r, hr', hlt with
      | 0, hr', _ => cases hr'; rw [toNat_add_ofNat _ _ (by rw [h224]; omega), h224] at this; omega
      | 1, hr', _ =>
        cases hr'; unfold Apart at hgb; rw [toNat_add_ofNat _ _ (by omega)] at this; omega
      | 2, hr', _ =>
        cases hr'; unfold Apart at hap; rw [ha] at hap; rw [toNat_add_ofNat _ _ (by omega), ha] at this; omega
    · have := hscr _ hx
      match r, hr', hlt with
      | 0, hr', _ => cases hr'; rw [toNat_add_ofNat _ _ (by rw [h224]; omega), h224] at this; omega
      | 1, hr', _ => cases hr'; rw [toNat_add_ofNat _ _ (by omega)] at this; omega
      | 2, hr', _ => cases hr'; rw [toNat_add_ofNat _ _ (by omega), ha] at this; omega

end

end

end ProverAsm.Commit.X64.RunLayers.Driver
