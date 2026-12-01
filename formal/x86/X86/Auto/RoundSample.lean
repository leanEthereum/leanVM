module

public import X86.Auto.RoundStep3

/-!
# `Sumcheck::round`: the call to `sample`
-/

namespace X86.Auto.Rnd

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.MallocKit X86.Pilot.PushKit
  X86.Pilot.ProverTr X86.Auto.V X86.Code.F.Round_2cec2052
open X86.Pilot.Round (selfOf psOf oneP t0 t1 t2 ch0 ch1 nv sent gF someOf z0 z1 o0 o1 i0 i1 v0 v1 invR prodN c1lo c1hi)
open X86.Pilot.KeccakF (rcL rcBytes tbl rcBytes_length)

@[expose] public section

section
variable [XHostV] [AllocModel] {k : Nat} {m : MachineData}

/-- Back from `sample` (cut 5): the challenge in RAX:RDX. -/
def I5 (m : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  g 18 = rspOf m + BitVec.ofNat 64 8 ∧ g 24 = ch0 m ∧ g 25 = ch1 m ∧ Ps m (t2 m) (sent m) d.dmem ∧
    SameOn m.dmem d.dmem (selfOf m, 40) ∧ Cf m d.dmem

def AtC5 (k : Nat) (m : MachineData) (st : MachineState) : Prop :=
  ∃ J, J1 (E0 m) J ∧ ∃ g, At2H k (E0 m) 112 (OA m ++ J) c5 (I5 m) g st

/-- **`sample`'s precondition** at the call (RSP at `R 112`, `ps` in RDI). -/
theorem samplePre (hv : PreV m) {t : T} {ds : List (List (BitVec 64))} {d1 : MachineData} (h : Ps m t ds d1.dmem)
    (hsp : rspOf d1 = R 112 m) (hdi : reg d1 .rdi = psOf m) : SampleV.PreV t (ys0 m ++ ds) d1 := by
  have g := geo hv
  have h0 := g.h0
  have hW := g.hW
  have e1 : (R 112 m).toNat = (rspOf m).toNat - 112 := toNat_below (by omega_only [h0])
  have hsf : Sample.selfOf d1 = psOf m := hdi
  have hF : (Sample.F d1).toNat = (rspOf m).toNat - 112 - 304 := by
    unfold Sample.F
    rw [hsp, toNat_below (by omega_only [e1, h0]), e1]
  have wF : Wi (Sample.F d1, 312) (W 760 m, stack + 656) := by
    show Within _ _ _ _
    unfold Within
    omega_only [hF, hW, h0]
  have hV : PSV d1.dmem (SampleV.own d1) SampleV.ro (psOf m) t (ys0 m ++ ds) :=
    h.1.sub (I := [0, 3]) (J := [1]) (by decide) (.cons ⟨_, rfl, wF⟩ (.cons ⟨_, rfl, by
      show Wi (Sample.selfOf d1, 256) _
      rw [hsf]
      exact wi_refl _⟩ .nil)) (.cons ⟨_, rfl, wi_refl _⟩ .nil)
  refine ⟨?_, by rw [hsp, e1]; omega_only [h0], ?_⟩
  · rw [← hsf] at hV
    exact hV
  · exact bytes_same hv.rcAt (roKeep hv h (c := (tbl rcL, 192)) (by simp [ro]))
      (by rw [rcBytes_length]; exact Nat.le_refl _)

/-- **`sample`'s effect on the views**: the state after, `self` and the frame's other cells unchanged. -/
theorem samplePost (hv : PreV m) {t : T} {ds : List (List (BitVec 64))} {d1 d2 : MachineData} (h : Ps m t ds d1.dmem)
    (hsp : rspOf d1 = R 112 m) (hdi : reg d1 .rdi = psOf m) (hq : SampleV.PostV t (ys0 m ++ ds) d1 d2) :
    Ps m (SampleV.sampleT t) ds d2.dmem ∧ SameOn d1.dmem d2.dmem (selfOf m, 40) ∧
      SameOn d1.dmem d2.dmem (R 96 m, 48) := by
  have g := geo hv
  have h0 := g.h0
  have hw0 := g.w0
  have hW := g.hW
  have e1 : (R 112 m).toNat = (rspOf m).toNat - 112 := toNat_below (by omega_only [h0])
  have hsf : Sample.selfOf d1 = psOf m := hdi
  have hF : (Sample.F d1).toNat = (rspOf m).toNat - 112 - 304 := by
    unfold Sample.F
    rw [hsp, toNat_below (by omega_only [e1, h0]), e1]
  have hnwP : NoWrap (psOf m) 256 := hv.toClassic.pN
  have hnwW : NoWrap (W 760 m) (stack + 760) := by unfold NoWrap; omega_only [hw0, hW, h0]
  have wps : Wi (psOf m, 232) (psOf m, 256) := ⟨Nat.le_refl _, by dsimp only; omega_only []⟩
  have wF : Wi (Sample.F d1, 304) (W 760 m, stack + 656) := by
    show Within _ _ _ _
    unfold Within
    omega_only [hF, hW, h0]
  have wF' : Wi (Sample.F d1, 304) (W 760 m, stack + 760) := by
    show Within _ _ _ _
    unfold Within
    omega_only [hF, hW, h0]
  have hmov : VecMov d1.dmem d2.dmem (vS (psOf m)) 16 [(psOf m, 232), (Sample.F d1, 304)] := by
    have := hq.mov
    rw [hsf] at this
    exact this
  have hat : PSAt d2.dmem (psOf m) (SampleV.sampleT t) (ys0 m ++ ds) := by
    have := hq.ps
    rw [hsf] at this
    exact this
  obtain ⟨hV', hown, -⟩ := h.1.call hat hmov (I := [3, 0]) (.cons ⟨_, rfl, wps⟩ (.cons ⟨_, rfl, wF⟩ .nil))
  have hB := hown 1 _ rfl (by decide)
  have e2 : (R 104 m).toNat = (rspOf m).toNat - 104 := toNat_below (by omega_only [h0])
  have e3 : (R 96 m).toNat = (rspOf m).toNat - 96 := toNat_below (by omega_only [h0])
  have hnwB : NoWrap (R 104 m) 104 := by unfold NoWrap; omega_only [e2, hw0, h0]
  have wB : Wi (R 96 m, 48) (R 104 m, 104) := by
    show Within _ _ _ _
    unfold Within
    omega_only [e2, e3, h0]
  refine ⟨⟨hV', (h.2.trans hmov).mono fun a ⟨x, hx, h'⟩ => ?_⟩, hown 4 _ rfl (by decide),
    fun a ha => hB a (in_wi wB hnwB ha)⟩
  rcases List.mem_append.mp hx with hx | hx
  · exact ⟨x, hx, h'⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact ⟨(psOf m, 256), by simp [FS0], in_wi wps hnwP h'⟩
    · exact ⟨(W 760 m, stack + 760), by simp [FS0], in_wi wF' hnwW h'⟩

/-- **The call to `sample`**. -/
theorem step4 (hp : Placed code k)
    (hsm : ∀ t xs, Spec (Labels.label X86.Code.F.Sample_373eccbb.sym) (SampleV.PreV t xs) (SampleV.PostV t xs))
    (hv : PreV m) {st : MachineState} (hA : AtC4 k m st) : Eventually stepX (fun st' => AtC5 k m st') st := by
  obtain ⟨J, hJ, g, hA⟩ := hA
  obtain ⟨h18, hps, hself, hcf⟩ := hA.p
  refine hA.walk hp w4 (by walk_ret) ?_
  auto_leaves
    call (
      refine fun st1 hl => (At2H.callOJ hA hJ (allocWin hv) (hsm (t1 m) (ys0 m ++ sent m)) (σ0 := [])
        (res := [(.rax, 24), (.rdx, 25)]) (resM := []) (clim := [(0, 0, 8)]) ok45 rfl (K := 304) (by omega) ?_ ?_
        st1 hl).mono fun st2 ⟨J', hJ', h⟩ => ⟨J', hJ', _, h⟩
      · intro st1 hm hk hfoot hdf hrsp hK0 hWm hWn hWg
        have hfr := At2H.leafFr hA rfl hm (by decide +kernel)
        have hps1 := psLeaf2 hv hps hfr (hm.kept hA.wf)
        have hrsp' : rspOf st1.data = R 112 m := hrsp
        reg_of hm .rdi as hdi
        have e4 : g 4 = psOf m := Fixed.rsi (m0 := E0 m) hA.fixed
        exact samplePre hv hps1.1 hrsp' (hdi.trans e4)
      · intro st1 st2 hm hfoot hq
        have hfr := At2H.leafFr hA rfl hm (by decide +kernel)
        have hps1 := psLeaf2 hv hps hfr (hm.kept hA.wf)
        have hrsp0 := At2H.rsp_call hA hm (by decide +kernel : frameCall c4.toCut w4.S0 112 = true)
        have hrsp' : rspOf st1.data = R 112 m := hrsp0
        reg_of hm .rdi as hdi
        have e4 : g 4 = psOf m := Fixed.rsi (m0 := E0 m) hA.fixed
        have hdi' : reg st1.data .rdi = psOf m := hdi.trans e4
        obtain ⟨hps2, hself2, hB2⟩ := samplePost hv hps1.1 hrsp' hdi' hq
        have hmov : VecMov st1.data.dmem st2.data.dmem (vS (psOf m)) 16 ([(psOf m, 232)] ++ [(Sample.F st1.data,
            304)]) := by
          have := hq.mov
          have hsf : Sample.selfOf st1.data = psOf m := hdi'
          rw [hsf] at this
          exact this
        have hJ' : ∀ a, InBlk st1.data.dmem (vS (psOf m)) 16 a ∨ (∃ c ∈ [(psOf m, 232)], In c a) →
            st1.data.dmem.get? a = none ∨ InOuter J a := fun a ha =>
          jOrR hv hA (by decide) (by decide) (by decide) rfl (c0 := (psOf m, 232))
            ⟨Nat.le_refl _, by dsimp only; omega_only []⟩ hfr hps1.1 ha
        obtain ⟨h1, h2⟩ := VecMov.outer hmov hJ'
        refine ⟨h1.mono fun a h => ?_, hq.saved.1, h2, hq.saved.2.2, ?_⟩
        · rcases h with h | h | h | h
          · exact .inr (.inl h)
          · exact .inr (.inr (.inl h))
          · exact .inr (.inr (.inr (.inl h)))
          · exact .inr (.inr (.inr (.inr h)))
        · have hnwB : NoWrap (R 96 m) 48 := by
            have g := geo hv
            have e3 : (R 96 m).toNat = (rspOf m).toNat - 96 := toNat_below (by have := g.h0; omega_only [this])
            unfold NoWrap
            have := g.w0
            have := g.h0
            omega_only [e3, this, ‹(rspOf m).toNat + 32 ≤ 2 ^ 64›]
          have hcf2 : Cf m st2.data.dmem := Cf.keep hcf (fun a ha => (hB2 a ha).trans (leafKeepCf hA hm (by decide)
              (by decide +kernel) a ha)) hnwB
          have hself3 : SameOn m.dmem st2.data.dmem (selfOf m, 40) := fun a ha =>
            (hself2 a ha).trans ((hps1.2 a ha).trans (hself a ha))
          auto_vcl [I5, h18, hps2, hcf2, hself3]
          all_goals first | exact hq.rax | exact hq.rdx)

end

end

end X86.Auto.Rnd
