module

public import X86.Auto.PfFB
public import X86.Pilot.AutoHintsPushVProgram
public meta import X86.Auto.PfFCuts
public meta import X86.Sym

/-!
# `Keccak256_path_fold_ec9af614`: the push's call
-/

namespace X86.Auto.PfF

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Auto.V X86.Pilot
open X86.Pilot.ADCallees (Strm vecV hPush)
open X86.Pilot.MallocKit (W)
open X86.Auto.Pfx (Dg dgAt)
open X86.Auto.PfFC (cE cH cM cB cP cD named vH vB bornC)
open X86.Code.F.Keccak256_path_fold_ec9af614

@[expose] public section

section
variable [XHost] [AllocModel] {k : Nat} {hs : List Strm} {m : MachineData}

/-- **After the push**: the hints hold the turn's entry, the block moved in; the leaf's block still the fold so far. -/
def IP (hs : List Strm) (m : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  (g 18).toNat < 10 ∧ g 19 = pathOf m + BitVec.ofNat 64 (16 * (g 18).toNat) ∧
    g 21 = pkP m ∧ g 22 = idxP m ∧ g 23 = cP m ∧
    HintsV d.dmem (ownS m) (ro m) (hOf m) (hsZ hs m ((g 18).toNat + 1)) ∧
    HintsMov m.dmem d.dmem (hOf m) hs (base, 0) (Fw m) (hsZ hs m ((g 18).toNat + 1)) ∧
    dgAt d.dmem (curOf m) = foldZ m (g 18).toNat ∧ Kp m d.dmem ∧
    (g 28, g 29) = (prZ m (g 18).toNat).1 ∧ (g 30, g 31) = (prZ m (g 18).toNat).2 ∧
    (∀ a, In (g 26, 32) a → InHints m.dmem (hOf m) hs a ∨ m.dmem.get? a = none) ∧
    g 32 = BitVec.ofNat 64 (9 - (g 18).toNat) ∧ g 34 = g 19

omit [XHost] [AllocModel] in
theorem hsZ_succ (hs : List Strm) (m : MachineData) (z : Nat) :
    hsZ hs m (z + 1) = hPush (hsZ hs m z) spNodes (entryF (prZ m z)) := rfl

/-- **The views after the push** from its postcondition. -/
theorem pushPost {J : List (BitVec 64 × Nat)} {g : Nat → BitVec 64} {st st1 : MachineState} {d' : MachineData}
    (hpre : PreV hs m) (hA : At2H k (E0 hs m) 232 (allocO m 232 cW ++ J) cB (IB hs m) g st)
    (hm : Match (cB.envAt k g st.data) vB.S1 st1.data)
    (hr : rspOf st1.data = rspOf (E0 hs m) - BitVec.ofNat 64 232 + BitVec.ofNat 64 8)
    (hq : HintsPush.PostV 1088 (hsZ hs m (g 18).toNat) st1.data d') :
    HintsV d'.dmem (ownS m) (ro m) (hOf m) (hsZ hs m ((g 18).toNat + 1)) ∧
      HintsMov m.dmem d'.dmem (hOf m) hs (base, 0) (Fw m) (hsZ hs m ((g 18).toNat + 1)) ∧
      dgAt d'.dmem (curOf m) = foldZ m (g 18).toNat ∧ Kp m d'.dmem := by
  obtain ⟨hV1, hM1, hlive, hK1, hown, hro⟩ := pushIn hpre hA hm
  obtain ⟨eH, eB, eNm, eV⟩ := pushEq hpre hA hm
  obtain ⟨⟨hz, h19, h21, h22, h23, hnz, hV, hM, hblk, -, hcur, hK, -, -⟩, h27⟩ := id hA.p
  obtain ⟨he, -, -⟩ := hq
  rw [eH, eB, eNm, eV] at he
  have hWw := wWi hpre hr
  have hWw0 : Wi (X86.Pilot.MallocKit.W 1088 st1.data, stack + 1088) (wnd m) :=
    ⟨hWw.1, by
      have h2 : (X86.Pilot.MallocKit.W 1088 st1.data).toNat + (stack + 1088 + 8) ≤
        (W FR m).toNat + (stack + 1096) := hWw.2
      show (X86.Pilot.MallocKit.W 1088 st1.data).toNat + (stack + 1088) ≤ (W FR m).toNat + (stack + 1096)
      omega_only [h2]⟩
  have hF : All2 (WIn (ownS m)) [4, 0] [(hOf m, 24), (X86.Pilot.MallocKit.W 1088 st1.data, stack + 1088)] := by
    exact .cons ⟨_, rfl, wi_refl _⟩ (.cons ⟨_, rfl, hWw0⟩ .nil)
  obtain ⟨hV2, hown2, hro2⟩ := HintsV.push hV1 he hF
  have hcnw : NoWrap (curOf m) 16 := hV.sep.nw (curOf m, 16) (by simp [ownS, own])
  have hM2 := (HintsMov.trans' hM1 he.mov (fun _ => not_in_empty) (fun a ha => hblk a (eB ▸ ha))).mono
    (F' := Fw m) fun a ⟨c, hc, h⟩ => by
      rcases List.mem_append.mp hc with hc | hc
      · exact ⟨c, hc, h⟩
      · rw [List.mem_singleton.mp hc] at h
        exact wndFm hpre hWw0 a h
  rw [hsZ_succ]
  refine ⟨hV2, hM2, ?_, Kp.mono hK1 hown2 hro2 (I := [4, 0]) (by decide)⟩
  rw [dgAt_keep (hown2 2 (curOf m, 16) rfl (by decide)) hcnw, dgAt_keep (hown 2 (curOf m, 16) rfl (by decide)) hcnw,
    hcur]

/-- **The push**: the block written, `Hints::push` moves it into the hints; back at the next instruction. -/
theorem stepPush (hp : Placed code k) (hpre : PreV hs m)
    (hpush : ∀ hs' : List Strm, Spec (Labels.label X86.Code.F.Push_e369d0fd.sym) (HintsPush.PreV 1088 hs')
      (HintsPush.PostV 1088 hs'))
    {J : List (BitVec 64 × Nat)} (hJ : J1 (E0 hs m) J) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2H k (E0 hs m) 232 (allocO m 232 cW ++ J) cB (IB hs m) g st) :
    Eventually (stepX) (fun st2 => ∃ J', J1 (E0 hs m) J' ∧ ∃ g',
      At2H k (E0 hs m) 232 (allocO m 232 cW ++ J') PfFC.cP (IP hs m) g' st2 ∧ g' 18 = g 18) st := by
  have hal : (rspOf (E0 hs m) - BitVec.ofNat 64 232).toNat % 2 ^ 4 = 0 := halF (m := m) hpre
  refine At2H.walkA hp hA rfl hal vB (by walk_ret) ?_
  auto_leaves (fail "no ret") (fail "no cut")
    (intro st1 hl
     refine (At2H.callOJL hA hJ (allocWinE hpre) (hpush _) (σ0 := []) (res := []) (resM := [])
       (clim := [(0, 0, 8), (4, 0, 32)]) (o := 8) (K := stack + 1088) PfFC.okPush rfl (by decide)
       (by show stack + 1088 ≤ stack + 1080 + 8; omega)
       (fun st1' hm hk hso hdf hr hK0 hWm hWn hWg => pushPre hpre hA hm hr (hdf.trans hpre.df))
       (fun st1' st2 hm hfoot hq => ?_) st1 hl).mono fun st2 ⟨J', hJ', h⟩ => ⟨J', hJ', _, h, by auto_ghosts⟩
     obtain ⟨hV1, hM1, hlive, hK1, hown, hro⟩ := pushIn hpre hA hm
     obtain ⟨eH, eB, eNm, eV⟩ := pushEq hpre hA hm
     have hrsp := At2H.rsp_callAt hA hm (by decide +kernel : frameCallAt cB.toCut vB.S1 232 8 = true)
     obtain ⟨⟨hz, h19, h21, h22, h23, hnz, -, -, hblk, -, -, -, hb0, hb1, h32, h34⟩, h27⟩ := id hA.p
     have hmov := hq.1.mov
     rw [eH, eB] at hmov
     obtain ⟨hso, hkp⟩ := HintsMov.outerB hmov (fun a ha => hdrJ hpre hA hm hV1 hM1 (.inl ha))
       (fun a ha => hdrJ hpre hA hm hV1 hM1 (.inr ha)) (R := InLim (cB.envAt k g st.data) [(0, 0, 8), (4, 0, 32)])
       fun a ha => .inr (At2H.inLimR hA (r := 4) (j := 27) (sz := 32) rfl (clim := [(0, 0, 8), (4, 0, 32)])
         (lo := 0) (hi := 32)
         (by simp) (by omega) (by rw [h27, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact ha))
     obtain ⟨hV2, hM2, hc2, hK2⟩ := pushPost hpre hA hm hrsp hq
     refine ⟨hso.mono fun a h => ?_, hq.2.1, hkp, hq.2.2, ?_⟩
     · rcases h with h | h | h | h | h
       · exact .inr (.inl h)
       · exact .inr (.inr (.inl h))
       · exact .inr (.inr (.inr (.inl h)))
       · exact .inr (.inr (.inr (.inr h)))
       · exact .inl h
     · unfold IP
       auto_ghosts
       exact ⟨hz, h19, h21, h22, h23, hV2, hM2, hc2, hK2, hb0, hb1, hblk, h32, h34⟩)
    (auto_no []
     exact hA.p.1.2.2.2.2.2.1 hc)

end

end

end X86.Auto.PfF
