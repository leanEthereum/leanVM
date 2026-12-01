module

public import X86.Pilot.RV2CallsA
public import X86.Pilot.RVKcCallsB

/-!
# `whir::replay_whir`: `skip_scalars`, `Sponge::sample`, `replay_sumcheck`

As `RV2CallsA`: each callee's precondition from the replay's memory and the memory it returns as `replay_keccak`'s
model's step, the opening offset kept. `replay_sumcheck` with no challenges keeps the registry (its `ReplayScLv`
contract), and writes in `XT` and the registry.
-/

namespace X86.Pilot.RV2

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit
open X86.Model.Keccak X86.Model.Sponge
open X86.Pilot.SpongeModel (spongeOf len_pending spongeOf_congr)
open X86.Pilot.SkipScalars (absN elemAt)
open X86.Pilot.KeccakF (rcL rhoL piL rcBytes rhoBytes piBytes tbl)
open X86.Pilot.ReplaySc (nin0 nin_sub apart_in absN_congr)
open X86.Pilot.RVKc (skipScalars replaySumcheck rsIter stepRS_congr rsIter_off rsIter_pend)

@[expose] public section

variable [AllocModel] [XHostV]

theorem sscPre {m d1 : MachineData} (hpre : Pre m) {s : Sponge} {o oo : Nat} (hM : Mem m s o oo d1.dmem)
    (hg : X86.word d1.dmem (selfOf m) = 0) (hdi : reg d1 .rdi = selfOf m) (hsp : rspOf d1 = B m)
    (hdf : d1.df = false) : SkipScalars.Pre d1 := by
  have hs : SkipScalars.selfOf d1 = selfOf m := hdi
  have hpr : SkipScalars.prOf d1 = prOf m := by unfold SkipScalars.prOf; rw [hs]; exact pr_at hpre hM.fr
  have hlen : SkipScalars.lenN d1 = lenN m := by
    unfold SkipScalars.lenN; rw [hpr, hpre.pr.word hpre hM.fr (o := 16) (by decide)]; rfl
  have hbase : SkipScalars.baseOf d1 = baseOf m := by
    unfold SkipScalars.baseOf; rw [hpr, hpre.pr.word hpre hM.fr (o := 8) (by decide)]; rfl
  have hG : SkipScalars.G d1 = rspOf d1 - BitVec.ofNat 64 1064 := rfl
  obtain ⟨gM, gN⟩ := win_map hpre hM.ko hsp (k := 1064) (n := 1072) (by omega) (by omega)
  have h1128 := sp_B hpre hsp
  refine { ground := by rw [hs]; exact hg
           n4 := by rw [hs, ← len_pending, hM.sp]; exact hM.pend
           sMap := by rw [hs]; exact (hpre.sM.mono (by decide)).of_kept hM.ko
           sNw := by rw [hs]; exact hpre.sN.mono (by decide)
           pMap := by rw [hpr]; exact (hpre.pr.mapped hM.ko).mono (by decide)
           pNw := by rw [hpr]; exact hpre.pr.N.mono (by decide)
           pS := by rw [hpr, hs]; exact hpre.pr.S.mono (by omega) (by omega)
           pG := by
             rw [hpr, hG]; exact (win_apart hpre hsp (by omega) (by omega) hpre.pr.W).mono (by decide) (Nat.le_refl _)
           eMap := fun i _ hi => by rw [hlen] at hi; rw [hbase]; exact (hpre.el i hi).mapped hM.ko
           eNw := fun i _ hi => by rw [hlen] at hi; rw [hbase]; exact (hpre.el i hi).N
           eS := fun i _ hi => by
             rw [hlen] at hi; rw [hbase, hs]; exact (hpre.el i hi).S.mono (Nat.le_refl _) (by decide)
           eG := fun i _ hi => by
             rw [hlen] at hi; rw [hbase, hG]; exact win_apart hpre hsp (by omega) (by omega) (hpre.el i hi).W
           eP := fun i _ hi => by
             rw [hlen] at hi; rw [hbase, hpr]; exact (hpre.elP i hi).mono (Nat.le_refl _) (by decide)
           sp := by omega
           gMap := gM
           gNw := gN
           al := al_B hpre hsp
           df := hdf
           sG := by
             rw [hs, hG]
             exact (win_apart hpre hsp (by omega) (by omega) hpre.sW).mono (by decide) (Nat.le_refl _)
           rcAt := hpre.rc.bytes hpre hM.fr hpre.rcAt KeccakF.rcBytes_length
           rcNw := hpre.rc.N
           rcLo := hpre.rcLo
           rcG := by rw [hG]; exact win_apart hpre hsp (by omega) (by omega) hpre.rc.W
           rcS := by rw [hs]; exact hpre.rc.S.mono (Nat.le_refl _) (by decide)
           rhoAt := hpre.rho.bytes hpre hM.fr hpre.rhoAt KeccakF.rhoBytes_length
           rhoNw := hpre.rho.N
           rhoG := by rw [hG]; exact win_apart hpre hsp (by omega) (by omega) hpre.rho.W
           rhoS := by rw [hs]; exact hpre.rho.S.mono (Nat.le_refl _) (by decide)
           piAt := hpre.pi.bytes hpre hM.fr hpre.piAt KeccakF.piBytes_length
           piNw := hpre.pi.N
           piG := by rw [hG]; exact win_apart hpre hsp (by omega) (by omega) hpre.pi.W
           piS := by rw [hs]; exact hpre.pi.S.mono (Nat.le_refl _) (by decide)
           rhoPi := hpre.rhoPi }

/-- **Back from `skip_scalars`** at `c` scalars: the model's step. -/
theorem sscStep {m d1 d2 : MachineData} (hpre : Pre m) {s : Sponge} {o oo : Nat} (hM : Mem m s o oo d1.dmem)
    (hdi : reg d1 .rdi = selfOf m) (hsp : rspOf d1 = B m) {c : Nat} (hc : SkipScalars.cntOf d1 = c)
    (hq : SkipScalars.Post d1 d2) :
    reg d2 .rax = RVKc.resWord (skipScalars (zOf m) c (s, o)) ∧
      (∀ x, skipScalars (zOf m) c (s, o) = .ok x → Mem m x.1 x.2 oo d2.dmem) ∧
      X86.word d2.dmem (selfOf m) = 0 ∧ SameOutside d1.dmem d2.dmem (XT m) ∧ Saved d1 d2 := by
  have hs : SkipScalars.selfOf d1 = selfOf m := hdi
  have hpr : SkipScalars.prOf d1 = prOf m := by unfold SkipScalars.prOf; rw [hs]; exact pr_at hpre hM.fr
  have hlen : SkipScalars.lenN d1 = lenN m := by
    unfold SkipScalars.lenN; rw [hpr, hpre.pr.word hpre hM.fr (o := 16) (by decide)]; rfl
  have hbase : SkipScalars.baseOf d1 = baseOf m := by
    unfold SkipScalars.baseOf; rw [hpr, hpre.pr.word hpre hM.fr (o := 8) (by decide)]; rfl
  have hoff : SkipScalars.offN d1 = o := by unfold SkipScalars.offN; rw [hs]; exact off_nat hM
  have hL : lenN m < 2 ^ 64 := (X86.word m.dmem (prOf m + BitVec.ofNat 64 16)).isLt
  have hspN : ∀ t, t ≤ lenN m - o → SkipScalars.spN d1 t = absN m.dmem (baseOf m) s o t := fun t ht => by
    unfold SkipScalars.spN
    rw [hbase, hoff, hs, hM.sp]
    exact absN_congr t fun j hj => elw hpre hM.fr (by omega)
  obtain ⟨hok, hex, hgr, hfr, hsv⟩ := hq
  rw [hs] at hgr
  have hX : ∀ q, SkipScalars.Fr d1 q → XT m q := fun q h => by
    unfold SkipScalars.Fr at h
    rw [hs] at h
    rcases h with h | h | h
    · exact .inl h
    · exact .inr (.inl (by unfold InRange at *; omega))
    · exact win_xt hpre hsp (k := 1064) (n := 1064) (by omega) (by omega) h
  refine ⟨?_, fun x hx => ?_, hgr, hfr.mono hX, hsv⟩
  · unfold skipScalars
    by_cases hcl : c ≤ lenN m - o
    · obtain ⟨hax, -, -⟩ := hok (by rw [hc, hlen, hoff]; exact hcl)
      simp only [show (zOf m).L = lenN m from rfl, hcl, ↓reduceIte]
      exact hax
    · obtain ⟨hax, -, -⟩ := hex (by rw [hc, hlen, hoff]; omega)
      simp only [show (zOf m).L = lenN m from rfl, hcl, ↓reduceIte]
      exact hax
  · unfold skipScalars at hx
    by_cases hcl : c ≤ lenN m - o
    · simp only [show (zOf m).L = lenN m from rfl, hcl, ↓reduceIte, Except.ok.injEq] at hx
      subst hx
      obtain ⟨-, hof, hsg⟩ := hok (by rw [hc, hlen, hoff]; exact hcl)
      rw [hs, hoff, hc] at hof
      rw [hs, hc, hspN _ hcl] at hsg
      have hoo : X86.word d2.dmem (selfOf m + BitVec.ofNat 64 344) =
          X86.word d1.dmem (selfOf m + BitVec.ofNat 64 344) :=
        keepw hpre hfr (j := 344) (by omega) fun q h hin => by
          unfold SkipScalars.Fr at h
          rw [hs] at h
          rcases h with h | h | h
          · exact absurd hin (self_lo hpre (by omega) h)
          · exact absurd hin (self_mid hpre (o := 336) (by omega) (by omega) (by omega) h)
          · exact xt_st hpre (.inl (win_in hpre hsp (k := 1064) (by omega) (Nat.le_refl _) h))
      exact hM.through hpre hfr hX hsv.2.1 hsg (SkipScalars.absN_len hM.pend _) hof (by have := hM.olt; omega)
        (by rw [hoo]; exact hM.oow) hM.oolt
    · simp only [show (zOf m).L = lenN m from rfl, hcl, ↓reduceIte] at hx
      cases hx

/-! ## `Sponge::sample` -/

theorem smpPre {m d1 : MachineData} (hpre : Pre m) {s : Sponge} {o oo : Nat} (hM : Mem m s o oo d1.dmem)
    (hdi : reg d1 .rdi = selfOf m) (hsp : rspOf d1 = B m) (hdf : d1.df = false) : SpongeSample.Pre d1 := by
  have hs : Duplex.selfOf d1 = selfOf m := hdi
  have hF : SpongeSample.F d1 = rspOf d1 - BitVec.ofNat 64 936 := rfl
  obtain ⟨fM, fN⟩ := win_map hpre hM.ko hsp (k := 936) (n := 944) (by omega) (by omega)
  have h1128 := sp_B hpre hsp
  refine { n4 := by unfold Duplex.nOf; rw [hs, ← len_pending, hM.sp]; exact hM.pend
           sMap := by rw [hs]; exact (hpre.sM.mono (by decide)).of_kept hM.ko
           sNw := by rw [hs]; exact hpre.sN.mono (by decide)
           sp := by omega
           fMap := fM
           fNw := fN
           al := al_B hpre hsp
           df := hdf
           sF := by
             rw [hs, hF]
             exact (win_apart hpre hsp (by omega) (by omega) hpre.sW).mono (by decide) (Nat.le_refl _)
           rcAt := hpre.rc.bytes hpre hM.fr hpre.rcAt KeccakF.rcBytes_length
           rcNw := hpre.rc.N
           rcLo := hpre.rcLo
           rcF := by rw [hF]; exact win_apart hpre hsp (by omega) (by omega) hpre.rc.W
           rhoAt := hpre.rho.bytes hpre hM.fr hpre.rhoAt KeccakF.rhoBytes_length
           rhoNw := hpre.rho.N
           rhoF := by rw [hF]; exact win_apart hpre hsp (by omega) (by omega) hpre.rho.W
           piAt := hpre.pi.bytes hpre hM.fr hpre.piAt KeccakF.piBytes_length
           piNw := hpre.pi.N
           piF := by rw [hF]; exact win_apart hpre hsp (by omega) (by omega) hpre.pi.W
           rhoPi := hpre.rhoPi
           rcS := by rw [hs]; exact hpre.rc.S.mono (Nat.le_refl _) (by decide)
           rhoS := by rw [hs]; exact hpre.rho.S.mono (Nat.le_refl _) (by decide)
           piS := by rw [hs]; exact hpre.pi.S.mono (Nat.le_refl _) (by decide) }

/-- **Back from `sample`**: the model's step, the ground word zero. -/
theorem smpStep {m d1 d2 : MachineData} (hpre : Pre m) {s : Sponge} {o oo : Nat} (hM : Mem m s o oo d1.dmem)
    (hdi : reg d1 .rdi = selfOf m) (hsp : rspOf d1 = B m) (hdf : d1.df = false) (hq : SpongeSample.Post d1 d2) :
    Mem m (sample s).1 o oo d2.dmem ∧ X86.word d2.dmem (selfOf m) = 0 ∧ SameOutside d1.dmem d2.dmem (XT m) ∧
      Saved d1 d2 := by
  have hs : Duplex.selfOf d1 = selfOf m := hdi
  obtain ⟨hsg, -⟩ := SpongeModel.sample_spec (smpPre hpre hM hdi hsp hdf) hq
  rw [hs, hM.sp] at hsg
  have hgr := hq.1
  have hsv := hq.2.2.2
  rw [hs] at hgr
  have hF : SpongeSample.F d1 = rspOf d1 - BitVec.ofNat 64 936 := rfl
  have hfr : SameOutside d1.dmem d2.dmem fun q => InRange (selfOf m) 328 q ∨ InRange (rspOf d1 - BitVec.ofNat 64
      936) 936 q := by
    have := SkipSamples.smp_frame hq
    rw [hs, hF] at this
    exact this
  have hX : ∀ q, (InRange (selfOf m) 328 q ∨ InRange (rspOf d1 - BitVec.ofNat 64 936) 936 q) → XT m q :=
    fun q h => h.elim .inl fun h => win_xt hpre hsp (by omega) (by omega) h
  exact ⟨hM.through hpre hfr hX hsv.2.1 hsg (Nat.le_trans (sample_len _) hM.pend)
    (by rw [off_keep hpre hsp (by omega) hfr (j := 336) (by omega)]; exact hM.off) hM.olt
    (by rw [off_keep hpre hsp (by omega) hfr (j := 344) (by omega)]; exact hM.oow) hM.oolt, hgr, hfr.mono hX, hsv⟩

/-! ## `replay_sumcheck` -/

theorem W_d1 {m d1 : MachineData} (hpre : Pre m) (hsp : rspOf d1 = B m) : ReplaySc.W d1 = W m := by
  obtain ⟨hB, hW, h0, w0⟩ := geo hpre
  apply BitVec.eq_of_toNat_eq
  show (rspOf d1 - BitVec.ofNat 64 (stack + 1128)).toNat = _
  rw [hW, hsp, toNat_below (by rw [hB]; omega_only [h0]), hB]
  omega_only [h0]

theorem rsPre {m d1 : MachineData} (hpre : Pre m) {s : Sponge} {o oo : Nat} (hM : Mem m s o oo d1.dmem)
    (hg : X86.word d1.dmem (selfOf m) = 0) (hdi : reg d1 .rdi = selfOf m) (hsp : rspOf d1 = B m)
    (hdf : d1.df = false) (hcx : reg d1 .rcx = 0) (hc : 1 ≤ ReplaySc.cntOf d1) : ReplaySc.Pre d1 := by
  have hs : ReplaySc.selfOf d1 = selfOf m := hdi
  have hv : ¬ReplaySc.vOf d1 ≠ 0 := fun h => h hcx
  have hpr : ReplaySc.prOf d1 = prOf m := by unfold ReplaySc.prOf; rw [hs]; exact pr_at hpre hM.fr
  have hlen : ReplaySc.lenN d1 = lenN m := by
    unfold ReplaySc.lenN; rw [hpr, hpre.pr.word hpre hM.fr (o := 16) (by decide)]; rfl
  have hbase : ReplaySc.baseOf d1 = baseOf m := by
    unfold ReplaySc.baseOf; rw [hpr, hpre.pr.word hpre hM.fr (o := 8) (by decide)]; rfl
  have hW := W_d1 hpre hsp
  obtain ⟨hB, hW', h0, w0⟩ := geo hpre
  have hWm : ∀ {a : BitVec 64} {N : Nat}, Apart a N (W m) (stack + 1408) →
      Apart a N (ReplaySc.W d1) (stack + 1136) :=
    fun h => by rw [hW]; exact h.mono (Nat.le_refl _) (by omega_only [])
  have hstk : Stk 1128 d1 := by
    refine ⟨by rw [hsp, hB]; omega_only [h0], ?_, ?_, ?_, hdf⟩
    · show Mapped d1.dmem (ReplaySc.W d1) _
      rw [hW]; exact ((wMap hpre.stk).mono (by omega_only [])).of_kept hM.ko
    · show NoWrap (ReplaySc.W d1) _
      rw [hW]; exact (wNw hpre.stk).mono (by omega_only [])
    · show Apart (ReplaySc.W d1) _ _ _
      rw [hW]; exact (wG hpre.stk).mono (by omega_only []) (Nat.le_refl _)
  refine { stk := hstk
           al := al_B hpre hsp
           c1 := hc
           ground := by rw [hs]; exact hg
           n4 := by rw [hs, ← len_pending, hM.sp]; exact hM.pend
           sM := by rw [hs]; exact (hpre.sM.mono (by decide)).of_kept hM.ko
           sN := by rw [hs]; exact hpre.sN.mono (by decide)
           sW := by rw [hs]; exact hWm (hpre.sW.mono (by decide) (Nat.le_refl _))
           sG := by rw [hs]; exact hpre.sG.mono (by decide) (Nat.le_refl _)
           pM := by rw [hpr]; exact (hpre.pr.mapped hM.ko).mono (by decide)
           pN := by rw [hpr]; exact hpre.pr.N.mono (by decide)
           pS := by rw [hpr, hs]; exact hpre.pr.S.mono (by decide) (by decide)
           pW := by rw [hpr]; exact hWm (hpre.pr.W.mono (by decide) (Nat.le_refl _))
           pG := by rw [hpr]; exact hpre.pr.G.mono (by decide) (Nat.le_refl _)
           eM := fun i hi => by rw [hlen] at hi; rw [hbase]; exact (hpre.el i hi).mapped hM.ko
           eN := fun i hi => by rw [hlen] at hi; rw [hbase]; exact (hpre.el i hi).N
           eS := fun i hi => by
             rw [hlen] at hi; rw [hbase, hs]; exact (hpre.el i hi).S.mono (Nat.le_refl _) (by decide)
           eW := fun i hi => by rw [hlen] at hi; rw [hbase]; exact hWm (hpre.el i hi).W
           eP := fun i hi => by rw [hlen] at hi; rw [hbase, hpr]; exact (hpre.elP i hi).mono (Nat.le_refl _) (by decide)
           eG := fun i hi => by rw [hlen] at hi; rw [hbase]; exact (hpre.el i hi).G
           rcAt := hpre.rc.bytes hpre hM.fr hpre.rcAt KeccakF.rcBytes_length
           rcNw := hpre.rc.N
           rcLo := hpre.rcLo
           rcW := hWm hpre.rc.W
           rcS := by rw [hs]; exact hpre.rc.S.mono (Nat.le_refl _) (by decide)
           rcG := hpre.rc.G
           rhoAt := hpre.rho.bytes hpre hM.fr hpre.rhoAt KeccakF.rhoBytes_length
           rhoNw := hpre.rho.N
           rhoW := hWm hpre.rho.W
           rhoS := by rw [hs]; exact hpre.rho.S.mono (Nat.le_refl _) (by decide)
           rhoG := hpre.rho.G
           piAt := hpre.pi.bytes hpre hM.fr hpre.piAt KeccakF.piBytes_length
           piNw := hpre.pi.N
           piW := hWm hpre.pi.W
           piS := by rw [hs]; exact hpre.pi.S.mono (Nat.le_refl _) (by decide)
           piG := hpre.pi.G
           rhoPi := hpre.rhoPi
           vM := fun h => absurd h hv
           vN := fun h => absurd h hv
           vG := fun h => absurd h hv
           vW := fun h => absurd h hv
           vS := fun h => absurd h hv
           vP := fun h => absurd h hv
           vE := fun h => absurd h hv
           vRc := fun h => absurd h hv
           vRho := fun h => absurd h hv
           vPi := fun h => absurd h hv
           vec := fun h => absurd h hv
           bW := fun h => absurd h hv
           bS := fun h => absurd h hv
           bP := fun h => absurd h hv
           bE := fun h => absurd h hv
           bRc := fun h => absurd h hv
           bRho := fun h => absurd h hv
           bPi := fun h => absurd h hv
           fit := fun h => absurd h hv }

/-- **Back from `replay_sumcheck`** at `c` scalars a round and `R` rounds, the registry kept: the model's step. -/
theorem rsStep {m d1 d2 : MachineData} (hpre : Pre m) {s : Sponge} {o oo : Nat} (hM : Mem m s o oo d1.dmem)
    (hdi : reg d1 .rdi = selfOf m) (hsp : rspOf d1 = B m) (hcx : reg d1 .rcx = 0) {c R : Nat}
    (hc : ReplaySc.cntOf d1 = c) (hR : ReplaySc.rndOf d1 = R) (hq : ReplaySc.Post d1 d2)
    (hl : ∀ p, live d2.dmem p = live d1.dmem p) :
    reg d2 .rax = RVKc.resWord (replaySumcheck (zOf m) c R (s, o)) ∧
      (∀ x, replaySumcheck (zOf m) c R (s, o) = .ok x → Mem m x.1 x.2 oo d2.dmem) ∧
      X86.word d2.dmem (selfOf m) = 0 ∧ SameOutside d1.dmem d2.dmem (fun q => XT m q ∨ InRange base size q) ∧
      Saved d1 d2 := by
  have hs : ReplaySc.selfOf d1 = selfOf m := hdi
  have hv : ReplaySc.vOf d1 = 0 := hcx
  have hpr : ReplaySc.prOf d1 = prOf m := by unfold ReplaySc.prOf; rw [hs]; exact pr_at hpre hM.fr
  have hlen : ReplaySc.lenN d1 = lenN m := by
    unfold ReplaySc.lenN; rw [hpr, hpre.pr.word hpre hM.fr (o := 16) (by decide)]; rfl
  have hbase : ReplaySc.baseOf d1 = baseOf m := by
    unfold ReplaySc.baseOf; rw [hpr, hpre.pr.word hpre hM.fr (o := 8) (by decide)]; rfl
  have hoff : ReplaySc.offN d1 = o := by unfold ReplaySc.offN; rw [hs]; exact off_nat hM
  have hrun : ∀ t, ReplaySc.runRS d1 t = rsIter (zOf m) c t ⟨s, o, [], false⟩ := by
    intro t
    induction t with
    | zero => show (⟨_, _, [], false⟩ : ReplaySc.RS) = _; rw [hs, hM.sp, hoff]; rfl
    | succ t ih =>
      show ReplaySc.stepRS d1.dmem (ReplaySc.baseOf d1) (ReplaySc.lenN d1) (ReplaySc.c1Of d1) _ =
        ReplaySc.stepRS m.dmem (baseOf m) (lenN m) (c - 1) _
      rw [ih, hbase, hlen, show ReplaySc.c1Of d1 = c - 1 by unfold ReplaySc.c1Of; rw [hc]]
      exact stepRS_congr (fun i hi => elw hpre hM.fr hi) _
  obtain ⟨hax, hsg, hof, hgr, -, hfr, hsv⟩ := hq
  rw [hR, hrun] at hax hsg hof
  rw [hs] at hsg hof hgr
  have hX : ∀ q, ReplaySc.Fr d1 d2.dmem q → XT m q ∨ InRange base size q := fun q h => by
    rcases h with h | ⟨h, -⟩ | ⟨h, -⟩
    · rcases h with h | h | h | h | ⟨h, -⟩
      · rw [hs] at h; exact .inl (.inl h)
      · rw [hs] at h; exact .inl (.inr (.inl (by unfold InRange at *; omega)))
      · exact .inr h
      · rw [W_d1 hpre hsp] at h
        exact .inl (.inr (.inr (.inl (by unfold InRange at *; omega))))
      · exact absurd hv h
    · exact absurd hv h
    · exact absurd hv h
  have hXF : ∀ q, (XT m q ∨ InRange base size q) → Fr m q := fun q h =>
    h.elim (xt_fr hpre) fun h => .inr (.inr (.inr (.inl h)))
  have hoo : X86.word d2.dmem (selfOf m + BitVec.ofNat 64 344) = X86.word d1.dmem (selfOf m + BitVec.ofNat 64 344) :=
    keepw hpre hfr (j := 344) (by omega) fun q h hin => by
      rcases h with h | ⟨h, -⟩ | ⟨h, -⟩
      · rcases h with h | h | h | h | ⟨h, -⟩
        · rw [hs] at h; exact absurd hin (self_lo hpre (by omega) h)
        · rw [hs] at h; exact absurd hin (self_mid hpre (o := 336) (by omega) (by omega) (by omega) h)
        · exact .inr h
        · rw [W_d1 hpre hsp] at h
          exact .inl (by unfold InRange at *; omega)
        · exact absurd hv h
      · exact absurd hv h
      · exact absurd hv h
  have hsv' : Saved d1 d2 := ⟨hsv.1, fun q h => hsv.2.1 q (fun ⟨h', _⟩ => h' hv) h, hsv.2.2⟩
  have hfr' := hfr.mono hX
  refine ⟨?_, fun x hx => ?_, hgr, hfr', hsv'⟩
  · rw [hax]
    unfold replaySumcheck
    cases (rsIter (zOf m) c R ⟨s, o, [], false⟩).err <;> rfl
  · unfold replaySumcheck at hx
    revert hx
    cases he : (rsIter (zOf m) c R ⟨s, o, [], false⟩).err
    · intro hx
      simp only [Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at hx
      subst hx
      have hlt : (rsIter (zOf m) c R ⟨s, o, [], false⟩).off < 2 ^ 64 := by
        have h1 := rsIter_off (zOf m) c ⟨s, o, [], false⟩ R
        have h2 := hM.olt
        have h3 : lenN m < 2 ^ 64 := (X86.word m.dmem (prOf m + BitVec.ofNat 64 16)).isLt
        simp only [show (zOf m).L = lenN m from rfl] at h1
        show _ < 2 ^ 64
        omega
      exact hM.through' hfr (fun q h => hXF q (hX q h)) hl hsv'.2.1 hsg (rsIter_pend _ _ hM.pend R) hof hlt
        (by rw [hoo]; exact hM.oow) hM.oolt
    · intro hx
      simp only [↓reduceIte] at hx
      cases hx

end

end X86.Pilot.RV2
