module

public import X86.Auto.RoundSample

/-!
# `Sumcheck::round`: the call to `poly_eval`
-/

namespace X86.Auto.Rnd

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.MallocKit X86.Pilot.PushKit
  X86.Pilot.ProverTr X86.Auto.V X86.Code.F.Round_2cec2052
open X86.Pilot.Round (selfOf psOf oneP t0 t1 t2 ch0 ch1 nv sent gF someOf z0 z1 o0 o1 i0 i1 v0 v1 invR prodN c1lo c1hi)
open X86.Pilot.KeccakF (rcL rcBytes tbl rcBytes_length)

@[expose] public section

section
variable [XHostV] [AllocModel] {k : Nat} {m : MachineData}

/-- Back from `poly_eval` (cut 6): the new `value` in RAX:RDX, the challenge in R14:R15. -/
def I6 (m : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  g 18 = rspOf m + BitVec.ofNat 64 8 ∧ g 24 = ch0 m ∧ g 25 = ch1 m ∧ g 26 = (nv m).extractLsb' 0 64 ∧
    g 27 = (nv m).extractLsb' 64 64 ∧ Ps m (t2 m) (sent m) d.dmem ∧ SameOn m.dmem d.dmem (selfOf m, 40)

def AtC6 (k : Nat) (m : MachineData) (st : MachineState) : Prop :=
  ∃ J, J1 (E0 m) J ∧ ∃ g, At2H k (E0 m) 112 (OA m ++ J) c6 (I6 m) g st

omit [AllocModel] in
/-- The coefficients' three values read from the frame, as the model's. -/
theorem coeffsOf {d1 : MachineData} (hsi : reg d1 .rsi = BitVec.ofNat 64 3) (hdi : reg d1 .rdi = R 96 m)
    (hf : Cf m d1.dmem) :
    PolyEval.coeffs d1 =
      [Model.pair (z1 m) (z0 m), Model.pair (c1hi m) (c1lo m), Model.pair (i1 m) (i0 m)] := by
  have w128 : ∀ o, word128 d1.dmem (R 96 m + BitVec.ofNat 64 o) =
      Model.pair (word d1.dmem (R 96 m + BitVec.ofNat 64 (o + 8))) (word d1.dmem (R 96 m + BitVec.ofNat 64 o)) :=
    fun o => by
      unfold word128
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have f0 : word d1.dmem (R 96 m + BitVec.ofNat 64 0) = z0 m := by rw [BitVec.add_zero]; exact hf.1
  unfold PolyEval.coeffs
  rw [hsi, hdi]
  show (List.range 3).map _ = _
  rw [show List.range 3 = [0, 1, 2] from rfl]
  simp only [List.map_cons, List.map_nil]
  rw [show 16 * 0 = 0 from rfl, show 16 * 1 = 16 from rfl, show 16 * 2 = 32 from rfl, w128 0, w128 16, w128 32]
  simp only [Nat.reduceAdd]
  rw [f0, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2]

omit [XHostV] in
theorem r96 {m : MachineData} (h0 : stack + 760 ≤ (rspOf m).toNat) : R 96 m = R 104 m + BitVec.ofNat 64 8 := by
  apply BitVec.eq_of_toNat_eq
  unfold R
  have := (rspOf m).isLt
  rw [toNat_add_ofNat _ _ (by rw [toNat_below (by omega_only [h0])]; omega_only [h0, this]),
    toNat_below (by omega_only [h0]), toNat_below (by omega_only [h0])]
  omega_only [h0]

/-- **`poly_eval`'s precondition** at the call (RSP at `R 112`, the coefficients at `R 96`, three of them). -/
theorem pePre (hv : PreV m) {t : T} {ds : List (List (BitVec 64))} {d1 : MachineData} (h : Ps m t ds d1.dmem)
    (hsp : rspOf d1 = R 112 m) (hsi : reg d1 .rsi = BitVec.ofNat 64 3) (hdi : reg d1 .rdi = R 96 m)
    (hWm : Mapped d1.dmem (rspOf d1 - BitVec.ofNat 64 64) 72) (hWn : NoWrap (rspOf d1 - BitVec.ofNat 64 64) 72) :
    X86.Auto.PE.Pre d1 := by
  have hc := hv.toClassic
  have g := geo hv
  have h0 := g.h0
  have hW := g.hW
  have hw0 := g.w0
  have e1 : (R 112 m).toNat = (rspOf m).toNat - 112 := toNat_below (by omega_only [h0])
  have e2 : (R 104 m).toNat = (rspOf m).toNat - 104 := toNat_below (by omega_only [h0])
  have e3 : (R 96 m).toNat = (rspOf m).toNat - 96 := toNat_below (by omega_only [h0])
  have hn3 : X86.Auto.PE.nOf d1 = 3 := by unfold X86.Auto.PE.nOf; rw [hsi]; rfl
  have hb : X86.Auto.PE.baseOf d1 = R 96 m := hdi
  have hWd : (rspOf d1 - BitVec.ofNat 64 64).toNat = (rspOf m).toNat - 112 - 64 := by
    rw [hsp, toNat_below (by omega_only [e1, h0]), e1]
  have hWd' : (X86.Auto.PE.W d1).toNat = (rspOf m).toNat - 112 - 64 := hWd
  have hnwB : NoWrap (R 96 m) 48 := by unfold NoWrap; omega_only [e3, hw0, h0]
  have wB : Wi (R 96 m, 48) (R 104 m, 104) := by
    show Within _ _ _ _
    unfold Within
    omega_only [e2, e3, h0]
  obtain ⟨hmap, -⟩ := fmKeepV hv h
  have hcm : Mapped d1.dmem (R 96 m) 48 := by
    have := h.1.sepO.map (R 104 m, 104) (by simp [ownI])
    rw [r96 h0]
    exact this.shift (o := 8) (n' := 48) (by omega_only [])
  refine ⟨by omega_only [hn3], by omega_only [hn3], ?_, ?_, hWm, hWn, ?_, hmap, hc.fmN, hv.fmA, ?_, ?_⟩
  · rw [hn3, hb]
    exact hcm
  · rw [hn3, hb]
    exact hnwB
  · rw [hn3, hb]
    unfold Apart
    show _ ∨ _
    omega_only [hWd', e3, h0]
  · have := hc.fmW
    unfold Apart at this ⊢
    show _ ∨ _
    rw [show X86.Auto.PE.tab = FieldMul.tableAddr from rfl]
    omega_only [this, hWd', hW, h0]
  · rw [hn3, hb]
    have hap := h.1.sepO.ro (R 104 m, 104) (by simp [ownI]) (FieldMul.tableAddr, 16) (by simp [ro])
    exact (ap_wi (wi_refl (FieldMul.tableAddr, 16)) wB (ap_symm hap)).apart (by omega_only []) (by omega_only [])

/-- **`poly_eval`'s value** is the new `value`. -/
theorem peAcc (hv : PreV m) {t : T} {ds : List (List (BitVec 64))} {d1 : MachineData} (h : Ps m t ds d1.dmem)
    (hsi : reg d1 .rsi = BitVec.ofNat 64 3) (hdi : reg d1 .rdi = R 96 m) (hcf : Cf m d1.dmem)
    (hdx : reg d1 .rdx = ch0 m) (hcx : reg d1 .rcx = ch1 m) : X86.Auto.PE.acc d1 0 = nv m := by
  have hw := (fmKeepV hv h).2
  have hf : word128 d1.dmem X86.Auto.PE.tab = gF m := hw.trans hv.fmV.symm
  unfold X86.Auto.PE.acc nv
  rw [hf, List.drop_zero, coeffsOf hsi hdi hcf]
  unfold PolyEval.point
  rw [hdx, hcx]

/-- **`poly_eval`'s effect on the views**: the window only. -/
theorem pePost (hv : PreV m) {t : T} {ds : List (List (BitVec 64))} {d1 d2 : MachineData} (h : Ps m t ds d1.dmem)
    (hsp : rspOf d1 = R 112 m) (hq : X86.Auto.PE.Post d1 d2) : Ps m t ds d2.dmem ∧ SameOn d1.dmem d2.dmem (selfOf m,
        40) := by
  have hs : SameOutside d1.dmem d2.dmem fun a => InRange (R 112 m - BitVec.ofNat 64 64) 64 a := by
    have := hq.2.2.1
    unfold X86.Auto.PE.W at this
    rw [hsp] at this
    exact this
  exact psWin hv h (K := 64) (by omega_only []) hs hq.2.2.2.2.1

/-- **The call to `poly_eval`**. -/
theorem step5 (hp : Placed code k)
    (hpe : Spec (Labels.label X86.Code.F.Multilinear_poly_eval_b6010970.sym) X86.Auto.PE.Pre X86.Auto.PE.Post)
    (hv : PreV m) {st : MachineState} (hA : AtC5 k m st) : Eventually stepX (fun st' => AtC6 k m st') st := by
  obtain ⟨J, hJ, g, hA⟩ := hA
  obtain ⟨h18, h24, h25, hps, hself, hcf⟩ := hA.p
  refine hA.walk hp w5 (by walk_ret) ?_
  auto_leaves
    call (
      refine fun st1 hl => (At2H.callOJ hA hJ (allocWin hv) hpe (σ0 := []) (res := [(.rax, 26), (.rdx, 27)])
        (resM := []) (clim := [(0, 0, 8)]) ok56 rfl (K := 64) (by omega) ?_ ?_ st1 hl).mono
        fun st2 ⟨J', hJ', h⟩ => ⟨J', hJ', _, h⟩
      · intro st1 hm hk hfoot hdf hrsp hK0 hWm hWn hWg
        have hfr := At2H.leafFr hA rfl hm (by decide +kernel)
        have hps1 := psLeaf2 hv hps hfr (hm.kept hA.wf)
        have hrsp' : rspOf st1.data = R 112 m := hrsp
        reg_of hm .rdi as hdi
        reg_of hm .rsi as hsi
        have e17 : g 17 = rspOf m - BitVec.ofNat 64 112 := Fixed.frame (m0 := E0 m) hA.fixed
        have hb0 : (c5.envAt k g st.data).regions[0]? = some (g 17, 120) := by
          show (c5.regions g)[0]? = _
          rw [Cut.regions_get, show c5.rs[0]? = some (17, 120) by decide]
          rfl
        have hdi' : reg st1.data .rdi = R 96 m := by
          show st1.data.regs.get64 .rdi = _
          rw [hdi]
          show (Sym.ptr 0 ((16 : Nat) : Int)).eval _ = _
          rw [eval_ptr hb0, e17]
          unfold R
          bv_omega
        exact pePre hv hps1.1 hrsp' hsi hdi' (by simpa using hWm) (by simpa using hWn)
      · intro st1 st2 hm hfoot hq
        have hfr := At2H.leafFr hA rfl hm (by decide +kernel)
        have hps1 := psLeaf2 hv hps hfr (hm.kept hA.wf)
        have hrsp0 := At2H.rsp_call hA hm (by decide +kernel : frameCall c5.toCut w5.S0 112 = true)
        have hrsp' : rspOf st1.data = R 112 m := hrsp0
        reg_of hm .rdi as hdi
        reg_of hm .rsi as hsi
        reg_of hm .rdx as hdx
        reg_of hm .rcx as hcx
        have e17 : g 17 = rspOf m - BitVec.ofNat 64 112 := Fixed.frame (m0 := E0 m) hA.fixed
        have hb0 : (c5.envAt k g st.data).regions[0]? = some (g 17, 120) := by
          show (c5.regions g)[0]? = _
          rw [Cut.regions_get, show c5.rs[0]? = some (17, 120) by decide]
          rfl
        have hdi' : reg st1.data .rdi = R 96 m := by
          show st1.data.regs.get64 .rdi = _
          rw [hdi]
          show (Sym.ptr 0 ((16 : Nat) : Int)).eval _ = _
          rw [eval_ptr hb0, e17]
          unfold R
          bv_omega
        have hcf1 : Cf m st1.data.dmem := by
          have hnwB : NoWrap (R 96 m) 48 := by
            have gg := geo hv
            have e3 : (R 96 m).toNat = (rspOf m).toNat - 96 := toNat_below (by have := gg.h0; omega_only [this])
            unfold NoWrap
            have := gg.w0
            have := gg.h0
            omega_only [e3, this, ‹(rspOf m).toNat + 32 ≤ 2 ^ 64›]
          exact Cf.keep hcf (leafKeepCf hA hm (by decide) (by decide +kernel)) hnwB
        have hdx' : reg st1.data .rdx = ch0 m := hdx.trans h24
        have hcx' : reg st1.data .rcx = ch1 m := hcx.trans h25
        obtain ⟨hps2, hself2⟩ := pePost hv hps1.1 hrsp' hq
        have hacc := peAcc hv hps1.1 hsi hdi' hcf1 hdx' hcx'
        have hself3 : SameOn m.dmem st2.data.dmem (selfOf m, 40) := fun a ha =>
          (hself2 a ha).trans ((hps1.2 a ha).trans (hself a ha))
        refine ⟨hq.2.2.1.mono fun a h => .inr (.inl h), hq.2.2.2.1, fun q _ h => hq.2.2.2.2.1 q h, hq.2.2.2.2.2, ?_⟩
        have hax : st2.data.regs.get64 .rax = (nv m).extractLsb' 0 64 := by rw [← hacc]; exact hq.1
        have hdx2 : st2.data.regs.get64 .rdx = (nv m).extractLsb' 64 64 := by rw [← hacc]; exact hq.2.1
        auto_vcl [I6, h18, h24, h25, hps2, hself3, hax, hdx2])

end

end

end X86.Auto.Rnd
