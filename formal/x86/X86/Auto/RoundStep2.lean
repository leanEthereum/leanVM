module

public import X86.Auto.RoundStep1

/-!
# `Sumcheck::round`: back from `mul`, to the join (the stack argument reloaded)
-/

namespace X86.Auto.Rnd

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.MallocKit X86.Pilot.PushKit
  X86.Pilot.ProverTr X86.Auto.V X86.Code.F.Round_2cec2052
open X86.Pilot.Round (selfOf psOf oneP t0 t1 t2 ch0 ch1 nv sent gF someOf z0 z1 o0 o1 i0 i1 v0 v1 invR prodN c1lo c1hi)
open X86.Pilot.KeccakF (rcL rcBytes tbl)

@[expose] public section

section
variable [XHostV] [AllocModel] {k : Nat} {m : MachineData}

omit [AllocModel] in
/-- **The stack arguments' aliases hold** at a cut keeping the region and `g 18 = rsp + 8`. -/
theorem stkAl_ok {m0 : MachineData} {O : List (BitVec 64 × Nat)} {A : Cut2H} {P : (Nat → BitVec 64)
    → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2H k m0 112 O A P g st) (hr0 : A.rs[0]? = some (17, 120))
    (hr3 : A.rs[2]? = some (18, 24)) (h18 : g 18 = rspOf m0 + BitVec.ofNat 64 8) :
    ∀ p ∈ stkAl, p.1.eval (A.envAt k g st.data) = (A.envAt k g st.data).base p.2.1 + BitVec.ofInt 64 p.2.2 := by
  have hb0 : (A.envAt k g st.data).regions[0]? = some (g 17, 120) := by
    show (A.regions g)[0]? = _
    rw [Cut.regions_get, hr0]
    rfl
  have hb3 : (A.envAt k g st.data).regions[2]? = some (g 18, 24) := by
    show (A.regions g)[2]? = _
    rw [Cut.regions_get, hr3]
    rfl
  have hbase : g 17 + BitVec.ofNat 64 112 = rspOf m0 := hA.fixed.base
  have e : g 17 = rspOf m0 - BitVec.ofNat 64 112 := by rw [← hbase]; exact (BitVec.add_sub_cancel _ _).symm
  intro p hp
  simp only [stkAl, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · show (Sym.ptr 0 ((120 : Nat) : Int)).eval _ = Env.base _ 2 + BitVec.ofInt 64 ((0 : Nat) : Int)
    rw [eval_ptr hb0, Env.base_eq hb3, BitVec.ofInt_natCast, h18, e]
    bv_omega
  · show (Sym.ptr 0 ((128 : Nat) : Int)).eval _ = Env.base _ 2 + BitVec.ofInt 64 ((8 : Nat) : Int)
    rw [eval_ptr hb0, Env.base_eq hb3, BitVec.ofInt_natCast, h18, e]
    bv_omega
  · show (Sym.ptr 0 ((136 : Nat) : Int)).eval _ = Env.base _ 2 + BitVec.ofInt 64 ((16 : Nat) : Int)
    rw [eval_ptr hb0, Env.base_eq hb3, BitVec.ofInt_natCast, h18, e]
    bv_omega

/-- **The stack arguments** (`rsp + 8`, 24 bytes) unchanged since the entry, and mapped. -/
theorem argKeep (hv : PreV m) {t : T} {ds : List (List (BitVec 64))} {d : DataMem} (h : Ps m t ds d) :
    SameOn m.dmem d (rspOf m + BitVec.ofNat 64 8, 24) ∧ Mapped d (rspOf m + BitVec.ofNat 64 8) 24 ∧
      NoWrap (rspOf m + BitVec.ofNat 64 8) 24 := by
  have g := geo hv
  have h0 := g.h0
  have hw0 := g.w0
  have hW := g.hW
  have e2 : (rspOf m + BitVec.ofNat 64 8).toNat = (rspOf m).toNat + 8 := toNat_add_ofNat _ _ (by omega_only [hw0])
  have hnw : NoWrap (W 760 m) (stack + 760) := by unfold NoWrap; omega_only [hw0, hW, h0]
  have hk : SameOn m.dmem d (rspOf m + BitVec.ofNat 64 8, 24) := stkKeep hv h (c := (rspOf m + BitVec.ofNat 64 8, 24))
    (by show Within _ _ _ _; unfold Within; omega_only [e2, hW, h0, hw0]) (fun a ha hin => by
      simp only [In] at ha hin
      rw [inRange_iff (by omega_only [e2, hw0])] at ha
      rw [inRange_iff (by unfold NoWrap at hnw; omega_only [hnw])] at hin
      omega_only [ha, hin, e2, hW, h0])
  refine ⟨hk, ?_, by unfold NoWrap; omega_only [e2, hw0]⟩
  have hm : Mapped m.dmem (rspOf m + BitVec.ofNat 64 8) 24 := by
    have := hv.ps.sepO.map (W 760 m, stack + 792) (by simp [own])
    have e : (rspOf m + BitVec.ofNat 64 8) = W 760 m + BitVec.ofNat 64 (stack + 768) := by
      apply BitVec.eq_of_toNat_eq
      have hWn : (W 760 m).toNat = (rspOf m).toNat - (stack + 760) := hW
      rw [e2, toNat_add_ofNat _ _ (by omega_only [hWn, h0, hw0])]
      omega_only [hWn, h0]
    rw [e]
    exact this.shift (o := stack + 768) (n' := 24) (by omega)
  exact mapped_same hm hk

/-- **Back from `mul`**: the reload of `infinity`'s high half, to the join. -/
theorem step2 (hp : Placed code k) (hv : PreV m) {st : MachineState} (hA : AtC2 k m st) :
    Eventually stepX (fun st' => AtC3 k m st') st := by
  obtain ⟨J, hJ, g, hA⟩ := hA
  obtain ⟨h18, hs, h22, h23, hps, hself⟩ := hA.p
  refine At2H.walkStk hp hA (stkAl_ok hA (by decide) (by decide) h18) w2 (by walk_ret) ?_
  auto_leaves
    cut (
      auto_toL hA c3 (I3 m) [I3, c1lo, c1hi, i0, i1, h22, h23, hs] with bN pre (
        have hfr := At2H.leafFr hA rfl hm (by decide +kernel)
        have hps1 := psLeaf2 hv hps hfr (hm.kept hA.wf)
        have hk := argKeep hv hps
        have hr3 : (c2.regions g)[2]? = some (g 18, 24) := by
          rw [Cut.regions_get]
          rfl
        have hmA : Mapped st.data.dmem (g 18) 24 := by rw [h18]; exact hk.2.1
        have l30 := ev_load (k := k) (c := c2.toCut) (g := g) (d := st.data) (o := 0) hr3 hmA (by decide)
        have hword : word st.data.dmem (g 18 + BitVec.ofNat 64 0) = word m.dmem (rspOf m + BitVec.ofNat 64 8) := by
          rw [h18, BitVec.add_zero, show (rspOf m + BitVec.ofNat 64 8) = (rspOf m + BitVec.ofNat 64 8, 24).1 from rfl]
          have := hk.1.word hk.2.2 (o := 0) (by show 0 + 8 ≤ 24; omega)
          simpa using this
        have hself' : SameOn m.dmem st'.data.dmem (selfOf m, 40) := fun a ha => (hps1.2 a ha).trans (hself a ha)
        skip)
      all_goals first | exact ⟨J, hJ, _, hB⟩ | simp)

end

end

end X86.Auto.Rnd
