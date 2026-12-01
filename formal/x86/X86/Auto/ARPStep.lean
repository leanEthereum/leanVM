module

public import X86.Auto.ARPJ
public import X86.Auto.ARPCall
public import X86.Auto.ARPTail
public import X86.Auto.CallKit
public import X86.Auto.TailKit

/-!
# `add_round_poly`: the loop's steps
-/

namespace X86.Auto.ARP

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.MallocKit X86.Pilot.PushKit
  X86.Pilot.ProverTr X86.Auto.V X86.Code.F.Add_round_poly_7884dce4
open X86.Pilot.RoundPoly (selfOf xsP nOf vOf eqOf t0 doneL fixOf)

@[expose] public section

section
variable [XHostV] [AllocModel] {k : Nat} {m : MachineData}

/-- At the head, turn `j`. -/
def AtC1 (k : Nat) (m : MachineData) (j : Nat) (st : MachineState) : Prop :=
  ∃ J, J1 (E0 m) J ∧ ∃ g, At2H k (E0 m) 48 (OA m ++ J) c1 (I m j j) g st

/-- Back from `add_scalar` of coefficient `j`. -/
def AtC3 (k : Nat) (m : MachineData) (j : Nat) (st : MachineState) : Prop :=
  ∃ J, J1 (E0 m) J ∧ ∃ g, At2H k (E0 m) 48 (OA m ++ J) c3 (I m j (j + 1)) g st

/-- Coefficient `j`'s limbs at the call: the entry's. -/
theorem elemWord (hv : PreV m) {j : Nat} {J : List (BitVec 64 × Nat)} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2H k (E0 m) 48 (OA m ++ J) c2 (I m j j) g st) (e21 : g 21 = xsP m + BitVec.ofNat 64 (16 * j))
    {o : Nat} (ho : o + 8 ≤ 16) :
    (c2.envAt k g st.data).load 1 o 8 = word m.dmem (xsP m + BitVec.ofNat 64 (16 * j + o)) := by
  obtain ⟨h18, -, -, hj, hps⟩ := id hA.p
  have hH := heapC hv (c := c2) (by decide +kernel) hA h18
  have hb : (c2.regions g)[1]? = some (xsP m + BitVec.ofNat 64 (16 * j), 16) := by
    rw [Cut.regions_get]
    show some (g 21, 16) = _
    rw [e21]
  have hmap : Mapped st.data.dmem (xsP m + BitVec.ofNat 64 (16 * j)) 16 :=
    (hA.hmap (xsP m, 16 * nOf m) (by rw [hH]; simp)).shift (o := 16 * j) (n' := 16) (by omega)
  have kx := roKeep hv hps (c := (xsP m, 16 * nOf m)) (by simp [ro])
  have e : (Sym.load 1 o 8).eval (c2.envAt k g st.data) = (c2.envAt k g st.data).load 1 o 8 := rfl
  rw [← e, ev_load hb hmap ho, BitVec.add_assoc, ← BitVec.ofNat_add]
  refine word_congr fun i hi => ?_
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact kx _ (in_off _ (by omega))

theorem stepH (hp : Placed code k)
    (has : ∀ t xs, Spec (Labels.label RoundPoly.asL) (AddScalarV.PreV t xs) (AddScalarV.PostV t xs))
    (hgr : Spec (Labels.label RoundPoly.grL) GrindZ.PreV GrindZ.PostV) (hv : PreV m) {j : Nat} {st : MachineState}
    (hA : AtC1 k m j st) :
    Eventually stepX (fun st' => AtC1 k m (j + 1) st' ∨ AtC3 k m j st' ∨ Ret m st') st := by
  obtain ⟨J, hJ, g, hA⟩ := hA
  have hA2 := carve hv hA
  obtain ⟨h18, h19, h20, hj, hps⟩ := id hA2.p
  have hfit := hv.fit
  have hfx : fixOf m ≤ 1 := RoundPoly.fix_le m
  refine hA2.walk hp w2 (by walk_ret) ?_
  auto_leaves cut (
    auto_toL hA2 c1 (I m (j + 1) (j + 1)) [I, h18, h19, h20] with (Skel.idσ [18]) pre (
      conds hc [h18, h19, h20]
      have hjf : j = fixOf m := by omega
      have hlt : j + 1 < nOf m := by omega
      have hfr := At2H.leafFr hA2 rfl hm (by decide +kernel)
      have hPs : Ps m (doneL m (j + 1)) st'.data.dmem := by
        have e : (if j = fixOf m then ([] : List (List (BitVec 64))) else [RoundPoly.elemAt m j]) = [] := by
          simp [hjf]
        rw [RoundPoly.doneL_succ, e, List.append_nil]
        exact psLeaf hv hps (frWi hv) hfr (hm.kept hA2.wf)))
    call (first
     | (refine fun st1 hl => (At2H.callOJ hA2 hJ (allocWin hv) (has (observeAll (t0 m) (doneL m j))
          (ys0 m ++ doneL m j)) (σ0 := []) (res := []) (resM := [])
          (clim := [(0, 0, 8)]) okCall rfl (K := stack + 384) (by omega) ?_ ?_ st1 hl).mono
          fun st2 ⟨J', hJ', h⟩ => .inr (.inl ⟨J', hJ', _, h⟩)
        · intro st1 hm hk hfoot hdf hrsp hK0 hWm hWn hWg
          auto_args hA2 hm [.rdi]
          have hps1 := psLeaf hv hps (frWi hv) (At2H.leafFr hA2 rfl hm (by decide +kernel)) (hm.kept hA2.wf)
          exact callPreV hv (Nat.lt_of_le_of_lt (RoundPoly.doneL_len m j) hj) hps1 hdi hrsp hdf
        · intro st1 st2 hm hfoot hq
          auto_args hA2 hm [.rdi, .rsi, .rdx]
          have hfr := At2H.leafFr hA2 rfl hm (by decide +kernel)
          have hps1 := psLeaf hv hps (frWi hv) hfr (hm.kept hA2.wf)
          have hrsp0 : rspOf st1.data = rspOf (E0 m) - BitVec.ofNat 64 48 :=
            At2H.rsp_call hA2 hm (by decide +kernel : frameCall c2.toCut w2.S2 48 = true)
          have hrsp : rspOf st1.data = R 48 m := hrsp0
          have hH := heapC hv (c := c2) (by decide +kernel) hA2 h18
          obtain ⟨hF1, hR1, hK1, hD1⟩ := hq.effJ hdi fun a ha => jOr hv hA2 rfl (by decide +kernel) hH hfr hps1 ha
          have hc2 := hl.2.1
          conds hc2 [h19, h20]
          have hnf : j ≠ fixOf m := by omega
          have e21 := carve21 hA
          have hel : RoundPoly.elemAt m j = [reg st1.data .rsi, reg st1.data .rdx] := by
            rw [show reg st1.data .rsi = _ from hsi, show reg st1.data .rdx = _ from hdx,
              elemWord hv hA2 e21 (o := 0) (by decide), elemWord hv hA2 e21 (o := 8) (by decide)]
            unfold RoundPoly.elemAt elem
            rw [show List.range 2 = [0, 1] from rfl]
            simp only [List.map_cons, List.map_nil]
            rw [show 8 * (2 * j + 0) = 16 * j + 0 by omega, show 8 * (2 * j + 1) = 16 * j + 8 by omega]
          have hPs2 : Ps m (doneL m (j + 1)) st2.data.dmem := by
            have h2 := callPost hv hps1 hdi hrsp hq
            have e : (if j = fixOf m then ([] : List (List (BitVec 64))) else [RoundPoly.elemAt m j]) =
                [RoundPoly.elemAt m j] := by simp [hnf]
            rw [RoundPoly.doneL_succ, e, hel]
            exact h2
          refine ⟨hF1.mono fun a h => .inr h, hR1, hK1, hD1, ?_⟩
          auto_vcl [I, h18, h19, h20])
     | (intro st1 hl
        obtain ⟨hm, hc, hpc⟩ := hl
        conds hc [h18, h19, h20]
        have hjf : j = fixOf m := by omega
        have hn : j + 1 = nOf m := by omega
        have hfr := At2H.leafFr hA2 rfl hm (by decide +kernel)
        have htr3 : Ps m (doneL m (nOf m)) st1.data.dmem := by
          have e : (if j = fixOf m then ([] : List (List (BitVec 64))) else [RoundPoly.elemAt m j]) = [] := by
            simp [hjf]
          rw [← hn, RoundPoly.doneL_succ, e, List.append_nil]
          exact psLeaf hv hps (frWi hv) hfr (hm.kept hA2.wf)
        have hsp : rspOf st1.data = rspOf m :=
          (At2H.reg0 hA2 rfl hm 48 (by decide +kernel)).trans (below_add _ _)
        reg_of hm .rsi as hsi
        have hcs := At2H.savedOf hA2 hm (by decide +kernel)
        exact (outRetV hgr hv hpc hsp hsi hcs (hm.df.trans hA2.df) htr3).mono fun _ h => .inr (.inr h)))

theorem step3 (hp : Placed code k) (hgr : Spec (Labels.label RoundPoly.grL) GrindZ.PreV GrindZ.PostV)
    (hv : PreV m) {j : Nat} {st : MachineState} (hA : AtC3 k m j st) :
    Eventually stepX (fun st' => AtC1 k m (j + 1) st' ∨ Ret m st') st := by
  obtain ⟨J, hJ, g, hA⟩ := hA
  obtain ⟨h18, h19, h20, hj, hps⟩ := id hA.p
  have hfit := hv.fit
  refine hA.walk hp w3 (by walk_ret) ?_
  auto_leaves cut (
    auto_toL hA c1 (I m (j + 1) (j + 1)) [I, h18, h19, h20] with (Skel.idσ [18]) pre (
      conds hc [h18, h19, h20]
      have hlt : j + 1 < nOf m := by omega
      have hfr := At2H.leafFr hA rfl hm (by decide +kernel)
      have hPs : Ps m (doneL m (j + 1)) st'.data.dmem := psLeaf hv hps (frWi hv) hfr (hm.kept hA.wf)))
    call (
      intro st1 hl
      obtain ⟨hm, hc, hpc⟩ := hl
      conds hc [h18, h19, h20]
      have hn : j + 1 = nOf m := by omega
      have hfr := At2H.leafFr hA rfl hm (by decide +kernel)
      have htr3 : Ps m (doneL m (nOf m)) st1.data.dmem := by
        rw [← hn]
        exact psLeaf hv hps (frWi hv) hfr (hm.kept hA.wf)
      have hsp : rspOf st1.data = rspOf m :=
        (At2H.reg0 hA rfl hm 48 (by decide +kernel)).trans (below_add _ _)
      reg_of hm .rsi as hsi
      have hcs := At2H.savedOf hA hm (by decide +kernel)
      exact (outRetV hgr hv hpc hsp hsi hcs (hm.df.trans hA.df) htr3).mono fun _ h => .inr h)

/-- **The contract** of `add_round_poly`, `add_scalar`'s and `grind`'s (at zero bits) at their labels. -/
theorem spec (hp : Placed code k)
    (has : ∀ t xs, Spec (Labels.label RoundPoly.asL) (AddScalarV.PreV t xs) (AddScalarV.PostV t xs))
    (hgr : Spec (Labels.label RoundPoly.grL) GrindZ.PreV GrindZ.PostV) :
    Spec (Host.addrOf k) PreV PostV := by
  intro m hv
  refine (entryE hp hv).bind fun st0 ⟨g, hA⟩ => ?_
  refine loop (Q := Ret m) (fun n st => (∃ j, AtC1 k m j st ∧ n = 2 * (nOf m - j)) ∨
    (∃ j, AtC3 k m j st ∧ n = 2 * (nOf m - j) - 1)) (fun n st h => ?_)
    (.inl ⟨0, ⟨_, J1.xJ, g, hA⟩, rfl⟩)
  rcases h with ⟨j, hC, hn⟩ | ⟨j, hC, hn⟩
  · obtain ⟨J, hJ, g, hA⟩ := hC
    have hj := hA.p.2.2.2.1
    refine (stepH hp has hgr hv ⟨J, hJ, g, hA⟩).mono fun st' h => ?_
    rcases h with h | h | h
    · exact .inr ⟨2 * (nOf m - (j + 1)), by omega, .inl ⟨j + 1, h, rfl⟩⟩
    · exact .inr ⟨2 * (nOf m - j) - 1, by omega, .inr ⟨j, h, rfl⟩⟩
    · exact .inl h
  · obtain ⟨J, hJ, g, hA⟩ := hC
    have hj := hA.p.2.2.2.1
    refine (step3 hp hgr hv ⟨J, hJ, g, hA⟩).mono fun st' h => ?_
    rcases h with h | h
    · exact .inr ⟨2 * (nOf m - (j + 1)), by omega, .inl ⟨j + 1, h, rfl⟩⟩
    · exact .inl h

end

end

end X86.Auto.ARP
