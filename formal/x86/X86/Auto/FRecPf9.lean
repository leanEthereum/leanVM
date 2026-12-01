module

public import X86.Auto.FRecPf8
public import X86.Auto.LinkCall

/-!
# `fors_recover`: the call to `path_fold`

`path_fold(leaf, s, path, hints, node)` of tree `c`: its contract (`PfF.PreV`/`PostV` over the hints' views) crossed by
`At2H.callOJ`, the hints' header and cells among the outer ranges, its writes the window, the root's slot and the
leaf's block.
-/

namespace X86.Auto.FRec

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Auto.V X86.Pilot
open X86.Pilot.ADCallees (Strm)
open X86.Pilot.MallocKit (W)
open X86.Auto.Pfx (Dg dgAt dgB)
open X86.Auto.PfF (adrsF nmA spNodes hintsF foldF)
open X86.Auto.FRecC (cE cH cS cC cL cP cK vC vL vP vK)
open X86.Code.F.Fors_fors_recover_532f93ae

@[expose] public section

section
variable [XHostV] [AllocModel] {k : Nat} {hs : List Strm} {m : MachineData}

omit [XHostV] in
/-- **A hints-moving call that may free outer bytes**, its writes `F` inside `R`: what it changes, and data memory
outside `J` kept. -/
theorem HintsMov.outerR {d d' : DataMem} {v : BitVec 64} {hsA hs' : List Strm} {B : Rng} {F : List Rng}
    {J : List (BitVec 64 × Nat)} {R : BitVec 64 → Prop} (h : HintsMov d d' v hsA B F hs')
    (hH : ∀ a, In (v, 24) a → InOuter J a) (hI : ∀ a, InHints d v hsA a → InOuter J a)
    (hB : ∀ a, In B a → InOuter J a) (hF : ∀ a, (∃ c ∈ F, In c a) → R a) :
    SameOutside d d' (fun a => R a ∨ InRange base size a ∨ d.get? a = none ∨ InOuter J a) ∧
      ∀ a, ¬ InOuter J a → (d.get? a).isSome → (d'.get? a).isSome := by
  refine ⟨h.same.mono fun a ha => ?_, fun a ha => h.kept a fun h' => ha (hI a h')⟩
  rcases ha with h' | h' | h' | h' | h' | h'
  · exact .inr (.inr (.inr (hH a h')))
  · exact .inr (.inr (.inr (hI a h')))
  · exact .inr (.inr (.inr (hB a h')))
  · exact .inl (hF a h')
  · exact .inr (.inl h')
  · exact .inr (.inr (.inl h'))

omit [XHostV] [AllocModel] in
theorem wi_fr {x : BitVec 64} (hn : NoWrap x 568) (o l o' l' : Nat) (h1 : o' ≤ o) (h2 : o + l ≤ o' + l')
    (h3 : o' + l' ≤ 568) (hl : 0 < l') (hl2 : 0 < l) :
    Wi (x + BitVec.ofNat 64 o, l) (x + BitVec.ofNat 64 o', l') := by
  unfold NoWrap at hn
  show (x + BitVec.ofNat 64 o').toNat ≤ (x + BitVec.ofNat 64 o).toNat ∧
    (x + BitVec.ofNat 64 o).toNat + l ≤ (x + BitVec.ofNat 64 o').toNat + l'
  rw [toNat_add_ofNat _ _ (by omega_only [hn, h1, h2, h3, hl, hl2]), toNat_add_ofNat _ _ (by omega_only [hn, h1, h2,
    h3, hl, hl2])]
  omega_only [h1, h2]

omit [XHostV] [AllocModel] in
theorem nw_fr {x : BitVec 64} (hn : NoWrap x 568) (o' l' : Nat) (h3 : o' + l' ≤ 568) (hl : 0 < l') :
    NoWrap (x + BitVec.ofNat 64 o') l' := by
  unfold NoWrap at hn ⊢
  rw [toNat_add_ofNat _ _ (by omega_only [hn, h3, hl])]
  omega_only [hn, h3]

/-- The call's writes: the window, the root's slot, the leaf's block, the hints. -/
theorem pfFoot {J : List (BitVec 64 × Nat)} {g : Nat → BitVec 64} {st st1 st2 : MachineState}
    (hpre : PreV hs m) (hA : At2H k (E0 hs m) 560 (allocO m 560 cW ++ J) cL (IL hs m) g st)
    (hm : Match (cL.envAt k g st.data) vL.S0 st1.data)
    (hq : PfF.PostV (hintsC hs m (g 18).toNat) st1.data st2.data) :
    SameOutside st1.data.dmem st2.data.dmem fun a =>
      InLim (cL.envAt k g st.data) [(0, 0, 8), (0, 96, 128)] a ∨
        InRange (rspOf st1.data - BitVec.ofNat 64 (stack + 1312)) (stack + 1312) a ∨ InRange base size a ∨
          st1.data.dmem.get? a = none ∨ InOuter J a := by
  have hI := pfIL1 hpre hA hm
  obtain ⟨hdi, hsi, hdx, hr8, hr9, hcx⟩ := pfRegs hpre hA hm
  have hf17 : g 17 = rspOf m - BitVec.ofNat 64 560 := Fixed.frame (m0 := E0 hs m) hA.fixed
  obtain ⟨hq0, he, hq2, hq3⟩ := hq
  rw [show PfF.hOf st1.data = hF m from hr8] at he
  have hout := HintsMov.outerR (R := fun a => InLim (cL.envAt k g st.data) [(0, 0, 8), (0, 96, 128)] a ∨
      InRange (rspOf st1.data - BitVec.ofNat 64 (stack + 1312)) (stack + 1312) a) he.mov
    (fun a ha => pfHdrJ hpre hA hm hI.1.2.1 hI.1.2.2.1 (.inl ha))
    (fun a ha => pfHdrJ hpre hA hm hI.1.2.1 hI.1.2.2.1 (.inr ha)) (fun a ha => absurd ha not_in_empty) ?_
  · exact hout.1.mono fun a h => by
      rcases h with (h | h) | h | h | h
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr (.inl h)))
      · exact .inr (.inr (.inr (.inr h)))
  · intro a ⟨c, hc, h⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · exact .inr h
    · refine .inl ?_
      refine At2H.inLim0 hA rfl (clim := [(0, 0, 8), (0, 96, 128)]) (lo := 96) (hi := 128) (by simp) (by omega) ?_
      have hb : (cL.regions g)[0]? = some (g 17, 568) := by rw [Cut.regions_get]; rfl
      have hn := hA.wf.noWrap 0 (g 17) 568 hb
      rw [Fixed.frame (m0 := E0 hs m) hA.fixed] at hn
      have hn' : NoWrap (fb (E0 hs m) 560) 568 := hn
      rcases List.mem_cons.mp hc with rfl | hc
      · have hcur : PfF.curOf st1.data = fb (E0 hs m) 560 + BitVec.ofNat 64 112 := by
          show reg st1.data .rsi = _
          rw [hsi, ← fr_add hpre (o := 112) (x := 448) (by omega)]
          rfl
        rw [hcur] at h
        exact in_wi (wi_fr hn' 112 16 96 32 (by omega) (by omega) (by omega) (by omega) (by omega)) (nw_fr hn' 96 32
          (by omega) (by omega)) h
      · rw [List.mem_singleton.mp hc] at h
        have hout : PfF.outOf st1.data = fb (E0 hs m) 560 + BitVec.ofNat 64 96 := by
          show reg st1.data .rdi = _
          rw [hdi, ← fr_add hpre (o := 96) (x := 464) (by omega)]
          rfl
        rw [hout] at h
        exact in_wi (wi_fr hn' 96 16 96 32 (by omega) (by omega) (by omega) (by omega) (by omega)) (nw_fr hn' 96 32
          (by omega) (by omega)) h

end

end

end X86.Auto.FRec
