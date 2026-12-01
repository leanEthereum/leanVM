module

public import X86.Pilot.RVKcCallsA
public import X86.Pilot.ReplaySc

/-!
# `keccak::replay_keccak`: `skip_scalars`, `Sponge::sample`, `replay_sumcheck`

As `RVKcCallsA`: each callee's precondition at its call from the replay's memory, and its result as the model's step.
`replay_sumcheck` is called with no challenges (RCX zero): its run (`ReplaySc.runRS`) over the machine's memory is
`rsIter` over the entry's, the stream scalars being kept.
-/

namespace X86.Pilot.RVKc

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit
open X86.Model.Keccak X86.Model.Sponge
open X86.Pilot.SpongeModel (spongeOf len_pending spongeOf_congr)
open X86.Pilot.SkipScalars (absN elemAt)
open X86.Pilot.KeccakF (rcL rhoL piL rcBytes rhoBytes piBytes tbl)
open X86.Pilot.ReplaySc (nin0 nin_sub apart_in absN_congr)

@[expose] public section

/-! ## The model of `replay_sumcheck` -/

/-- A round reads only the stream scalars below the end. -/
theorem stepRS_congr {d d' : DataMem} {b : BitVec 64} {L c : Nat}
    (h : ∀ i < L, X86.word d' (elemAt b i) = X86.word d (elemAt b i) ∧
      X86.word d' (elemAt b i + BitVec.ofNat 64 8) = X86.word d (elemAt b i + BitVec.ofNat 64 8))
    (r : ReplaySc.RS) : ReplaySc.stepRS d' b L c r = ReplaySc.stepRS d b L c r := by
  unfold ReplaySc.stepRS
  split
  · rfl
  · split
    · rw [absN_congr c fun j hj => h _ (by omega)]
    · rw [absN_congr _ fun j hj => h _ (by omega)]

theorem stepRS_off {d : DataMem} {b : BitVec 64} {L c : Nat} (r : ReplaySc.RS) :
    (ReplaySc.stepRS d b L c r).off ≤ max r.off L := by
  unfold ReplaySc.stepRS
  split
  · omega
  · split
    · show r.off + c ≤ _
      omega
    · show r.off + (L - r.off) ≤ _
      omega

theorem stepRS_pend {d : DataMem} {b : BitVec 64} {L c : Nat} {r : ReplaySc.RS} (h : r.s.pending.length ≤ 4) :
    (ReplaySc.stepRS d b L c r).s.pending.length ≤ 4 := by
  unfold ReplaySc.stepRS
  split
  · exact h
  · split
    · exact Nat.le_trans (sample_len _) (SkipScalars.absN_len h _)
    · exact SkipScalars.absN_len h _

theorem rsIter_off (z : Strm) (c : Nat) (r : ReplaySc.RS) : ∀ t, (rsIter z c t r).off ≤ max r.off z.L
  | 0 => Nat.le_max_left _ _
  | t + 1 => Nat.le_trans (stepRS_off _) (by have := rsIter_off z c r t; omega)

theorem rsIter_pend (z : Strm) (c : Nat) {r : ReplaySc.RS} (h : r.s.pending.length ≤ 4) :
    ∀ t, (rsIter z c t r).s.pending.length ≤ 4
  | 0 => h
  | t + 1 => stepRS_pend (rsIter_pend z c h t)

/-! ## `skip_scalars` -/

variable [AllocModel] [XHostV]

theorem sscPre {m d1 : MachineData} (hpre : Pre m) {s : Sponge} {o : Nat} (hM : Mem m s o d1.dmem)
    (hg : X86.word d1.dmem (selfOf m) = 0) (hdi : reg d1 .rdi = selfOf m) (hsp : rspOf d1 = B m)
    (hdf : d1.df = false) : SkipScalars.Pre d1 := by
  have hs : SkipScalars.selfOf d1 = selfOf m := hdi
  have hpr : SkipScalars.prOf d1 = prOf m := by unfold SkipScalars.prOf; rw [hs]; exact pr_at hpre hM.fr
  have hlen : SkipScalars.lenN d1 = lenN m := by
    unfold SkipScalars.lenN; rw [hpr, (ro_pr hpre).word hpre hM.fr (o := 16) (by decide)]; rfl
  have hbase : SkipScalars.baseOf d1 = baseOf m := by
    unfold SkipScalars.baseOf; rw [hpr, (ro_pr hpre).word hpre hM.fr (o := 8) (by decide)]; rfl
  have hG : SkipScalars.G d1 = rspOf d1 - BitVec.ofNat 64 1064 := rfl
  obtain ⟨gM, gN⟩ := win_map hpre hM.ko hsp (k := 1064) (n := 1072) (by decide) (by decide)
  have h1128 := sp_B hpre hsp
  refine { ground := by rw [hs]; exact hg
           n4 := by rw [hs, ← len_pending, hM.sp]; exact hM.pend
           sMap := by rw [hs]; exact (hpre.sM.mono (by decide)).of_kept hM.ko
           sNw := by rw [hs]; exact hpre.sN.mono (by decide)
           pMap := by rw [hpr]; exact (ro_pr hpre).mapped hM.ko
           pNw := by rw [hpr]; exact hpre.pN
           pS := by rw [hpr, hs]; exact hpre.pS.mono (Nat.le_refl _) (by decide)
           pG := by rw [hpr, hG]; exact win_apart hpre hsp (by decide) (by decide) hpre.pW
           eMap := fun i _ hi => by rw [hlen] at hi; rw [hbase]; exact (ro_el hpre hi).mapped hM.ko
           eNw := fun i _ hi => by rw [hlen] at hi; rw [hbase]; exact hpre.eN i hi
           eS := fun i _ hi => by
             rw [hlen] at hi; rw [hbase, hs]; exact (hpre.eS i hi).mono (Nat.le_refl _) (by decide)
           eG := fun i _ hi => by
             rw [hlen] at hi; rw [hbase, hG]; exact win_apart hpre hsp (by decide) (by decide) (hpre.eW i hi)
           eP := fun i _ hi => by rw [hlen] at hi; rw [hbase, hpr]; exact hpre.eP i hi
           sp := by omega
           gMap := gM
           gNw := gN
           al := al_B hpre hsp
           df := hdf
           sG := by
             rw [hs, hG]
             exact (win_apart hpre hsp (by decide) (by decide) hpre.sW).mono (by decide) (Nat.le_refl _)
           rcAt := (ro_rc hpre).bytes hpre hM.fr hpre.rcAt KeccakF.rcBytes_length
           rcNw := hpre.rcNw
           rcLo := hpre.rcLo
           rcG := by rw [hG]; exact win_apart hpre hsp (by decide) (by decide) hpre.rcW
           rcS := by rw [hs]; exact hpre.rcS.mono (Nat.le_refl _) (by decide)
           rhoAt := (ro_rho hpre).bytes hpre hM.fr hpre.rhoAt KeccakF.rhoBytes_length
           rhoNw := hpre.rhoNw
           rhoG := by rw [hG]; exact win_apart hpre hsp (by decide) (by decide) hpre.rhoW
           rhoS := by rw [hs]; exact hpre.rhoS.mono (Nat.le_refl _) (by decide)
           piAt := (ro_pi hpre).bytes hpre hM.fr hpre.piAt KeccakF.piBytes_length
           piNw := hpre.piNw
           piG := by rw [hG]; exact win_apart hpre hsp (by decide) (by decide) hpre.piW
           piS := by rw [hs]; exact hpre.piS.mono (Nat.le_refl _) (by decide)
           rhoPi := hpre.rhoPi }

/-- **Back from `skip_scalars`** at `c` scalars: the model's step. -/
theorem sscStep {m d1 d2 : MachineData} (hpre : Pre m) {s : Sponge} {o : Nat} (hM : Mem m s o d1.dmem)
    (hdi : reg d1 .rdi = selfOf m) (hsp : rspOf d1 = B m) {c : Nat} (hc : SkipScalars.cntOf d1 = c)
    (hq : SkipScalars.Post d1 d2) :
    reg d2 .rax = resWord (skipScalars (zOf m) c (s, o)) ∧
      (∀ x, skipScalars (zOf m) c (s, o) = .ok x → Mem m x.1 x.2 d2.dmem) ∧
      X86.word d2.dmem (selfOf m) = 0 ∧ SameOutside d1.dmem d2.dmem (XC m) ∧ Saved d1 d2 := by
  have hs : SkipScalars.selfOf d1 = selfOf m := hdi
  have hpr : SkipScalars.prOf d1 = prOf m := by unfold SkipScalars.prOf; rw [hs]; exact pr_at hpre hM.fr
  have hlen : SkipScalars.lenN d1 = lenN m := by
    unfold SkipScalars.lenN; rw [hpr, (ro_pr hpre).word hpre hM.fr (o := 16) (by decide)]; rfl
  have hbase : SkipScalars.baseOf d1 = baseOf m := by
    unfold SkipScalars.baseOf; rw [hpr, (ro_pr hpre).word hpre hM.fr (o := 8) (by decide)]; rfl
  have hoff : SkipScalars.offN d1 = o := by unfold SkipScalars.offN; rw [hs]; exact off_nat hM
  have hL : lenN m < 2 ^ 64 := (X86.word m.dmem (prOf m + BitVec.ofNat 64 16)).isLt
  have hspN : ∀ t, t ≤ lenN m - o → SkipScalars.spN d1 t = absN m.dmem (baseOf m) s o t := fun t ht => by
    unfold SkipScalars.spN
    rw [hbase, hoff, hs, hM.sp]
    exact absN_congr t fun j hj => elw hpre hM.fr (by omega)
  obtain ⟨hok, hex, hgr, hfr, hsv⟩ := hq
  rw [hs] at hgr
  have hX : ∀ q, SkipScalars.Fr d1 q → XC m q := fun q h => by
    unfold SkipScalars.Fr at h
    rw [hs] at h
    rcases h with h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact win_xc hpre hsp (k := 1064) (n := 1064) (by decide) (by decide) h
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
      exact hM.through hfr hX hsv.2.1 hsg (SkipScalars.absN_len hM.pend _) hof (by have := hM.olt; omega)
    · simp only [show (zOf m).L = lenN m from rfl, hcl, ↓reduceIte] at hx
      cases hx

/-! ## `Sponge::sample` -/

theorem smpPre {m d1 : MachineData} (hpre : Pre m) {s : Sponge} {o : Nat} (hM : Mem m s o d1.dmem)
    (hdi : reg d1 .rdi = selfOf m) (hsp : rspOf d1 = B m) (hdf : d1.df = false) : SpongeSample.Pre d1 := by
  have hs : Duplex.selfOf d1 = selfOf m := hdi
  have hF : SpongeSample.F d1 = rspOf d1 - BitVec.ofNat 64 936 := rfl
  obtain ⟨fM, fN⟩ := win_map hpre hM.ko hsp (k := 936) (n := 944) (by decide) (by decide)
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
             exact (win_apart hpre hsp (by decide) (by decide) hpre.sW).mono (by decide) (Nat.le_refl _)
           rcAt := (ro_rc hpre).bytes hpre hM.fr hpre.rcAt KeccakF.rcBytes_length
           rcNw := hpre.rcNw
           rcLo := hpre.rcLo
           rcF := by rw [hF]; exact win_apart hpre hsp (by decide) (by decide) hpre.rcW
           rhoAt := (ro_rho hpre).bytes hpre hM.fr hpre.rhoAt KeccakF.rhoBytes_length
           rhoNw := hpre.rhoNw
           rhoF := by rw [hF]; exact win_apart hpre hsp (by decide) (by decide) hpre.rhoW
           piAt := (ro_pi hpre).bytes hpre hM.fr hpre.piAt KeccakF.piBytes_length
           piNw := hpre.piNw
           piF := by rw [hF]; exact win_apart hpre hsp (by decide) (by decide) hpre.piW
           rhoPi := hpre.rhoPi
           rcS := by rw [hs]; exact hpre.rcS.mono (Nat.le_refl _) (by decide)
           rhoS := by rw [hs]; exact hpre.rhoS.mono (Nat.le_refl _) (by decide)
           piS := by rw [hs]; exact hpre.piS.mono (Nat.le_refl _) (by decide) }

/-- **Back from `sample`**: the model's step, the ground word zero. -/
theorem smpStep {m d1 d2 : MachineData} (hpre : Pre m) {s : Sponge} {o : Nat} (hM : Mem m s o d1.dmem)
    (hdi : reg d1 .rdi = selfOf m) (hsp : rspOf d1 = B m) (hdf : d1.df = false) (hq : SpongeSample.Post d1 d2) :
    Mem m (sample s).1 o d2.dmem ∧ X86.word d2.dmem (selfOf m) = 0 ∧ SameOutside d1.dmem d2.dmem (XC m) ∧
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
  have hX : ∀ q, (InRange (selfOf m) 328 q ∨ InRange (rspOf d1 - BitVec.ofNat 64 936) 936 q) → XC m q :=
    fun q h => h.elim .inl fun h => win_xc hpre hsp (by decide) (by decide) h
  exact ⟨hM.through hfr hX hsv.2.1 hsg (Nat.le_trans (sample_len _) hM.pend)
    (by rw [off_keep hpre hsp (by decide) hfr]; exact hM.off) hM.olt, hgr, hfr.mono hX, hsv⟩

/-! ## `replay_sumcheck` -/

theorem W_d1 {m d1 : MachineData} (hpre : Pre m) (hsp : rspOf d1 = B m) : ReplaySc.W d1 = W m := by
  obtain ⟨hB, hW, h0, w0⟩ := geo hpre
  apply BitVec.eq_of_toNat_eq
  show (rspOf d1 - BitVec.ofNat 64 (stack + 1128)).toNat = _
  rw [hW, hsp, toNat_below (by rw [hB]; omega_only [h0]), hB]
  omega_only [h0]

theorem rsPre {m d1 : MachineData} (hpre : Pre m) {s : Sponge} {o : Nat} (hM : Mem m s o d1.dmem)
    (hg : X86.word d1.dmem (selfOf m) = 0) (hdi : reg d1 .rdi = selfOf m) (hsp : rspOf d1 = B m)
    (hdf : d1.df = false) (hcx : reg d1 .rcx = 0) (hc : 1 ≤ ReplaySc.cntOf d1) : ReplaySc.Pre d1 := by
  have hs : ReplaySc.selfOf d1 = selfOf m := hdi
  have hv : ¬ReplaySc.vOf d1 ≠ 0 := fun h => h hcx
  have hpr : ReplaySc.prOf d1 = prOf m := by unfold ReplaySc.prOf; rw [hs]; exact pr_at hpre hM.fr
  have hlen : ReplaySc.lenN d1 = lenN m := by
    unfold ReplaySc.lenN; rw [hpr, (ro_pr hpre).word hpre hM.fr (o := 16) (by decide)]; rfl
  have hbase : ReplaySc.baseOf d1 = baseOf m := by
    unfold ReplaySc.baseOf; rw [hpr, (ro_pr hpre).word hpre hM.fr (o := 8) (by decide)]; rfl
  have hW := W_d1 hpre hsp
  obtain ⟨hB, hW', h0, w0⟩ := geo hpre
  have hWm : ∀ {a : BitVec 64} {N : Nat}, Apart a N (W m) (stack + 1216) → Apart a N (ReplaySc.W d1) (stack + 1136) :=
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
           pM := by rw [hpr]; exact (ro_pr hpre).mapped hM.ko
           pN := by rw [hpr]; exact hpre.pN
           pS := by rw [hpr, hs]; exact hpre.pS.mono (Nat.le_refl _) (by decide)
           pW := by rw [hpr]; exact hWm hpre.pW
           pG := by rw [hpr]; exact hpre.pG
           eM := fun i hi => by rw [hlen] at hi; rw [hbase]; exact (ro_el hpre hi).mapped hM.ko
           eN := fun i hi => by rw [hlen] at hi; rw [hbase]; exact hpre.eN i hi
           eS := fun i hi => by
             rw [hlen] at hi; rw [hbase, hs]; exact (hpre.eS i hi).mono (Nat.le_refl _) (by decide)
           eW := fun i hi => by rw [hlen] at hi; rw [hbase]; exact hWm (hpre.eW i hi)
           eP := fun i hi => by rw [hlen] at hi; rw [hbase, hpr]; exact hpre.eP i hi
           eG := fun i hi => by rw [hlen] at hi; rw [hbase]; exact hpre.eG i hi
           rcAt := (ro_rc hpre).bytes hpre hM.fr hpre.rcAt KeccakF.rcBytes_length
           rcNw := hpre.rcNw
           rcLo := hpre.rcLo
           rcW := hWm hpre.rcW
           rcS := by rw [hs]; exact hpre.rcS.mono (Nat.le_refl _) (by decide)
           rcG := hpre.rcG
           rhoAt := (ro_rho hpre).bytes hpre hM.fr hpre.rhoAt KeccakF.rhoBytes_length
           rhoNw := hpre.rhoNw
           rhoW := hWm hpre.rhoW
           rhoS := by rw [hs]; exact hpre.rhoS.mono (Nat.le_refl _) (by decide)
           rhoG := hpre.rhoG
           piAt := (ro_pi hpre).bytes hpre hM.fr hpre.piAt KeccakF.piBytes_length
           piNw := hpre.piNw
           piW := hWm hpre.piW
           piS := by rw [hs]; exact hpre.piS.mono (Nat.le_refl _) (by decide)
           piG := hpre.piG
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

/-- **Back from `replay_sumcheck`** at `c` scalars a round and `R` rounds: the model's step. -/
theorem rsStep {m d1 d2 : MachineData} (hpre : Pre m) {s : Sponge} {o : Nat} (hM : Mem m s o d1.dmem)
    (hdi : reg d1 .rdi = selfOf m) (hsp : rspOf d1 = B m) (hcx : reg d1 .rcx = 0) {c R : Nat}
    (hc : ReplaySc.cntOf d1 = c) (hR : ReplaySc.rndOf d1 = R) (hq : ReplaySc.Post d1 d2) :
    reg d2 .rax = resWord (replaySumcheck (zOf m) c R (s, o)) ∧
      (∀ x, replaySumcheck (zOf m) c R (s, o) = .ok x → Mem m x.1 x.2 d2.dmem) ∧
      X86.word d2.dmem (selfOf m) = 0 ∧ SameOutside d1.dmem d2.dmem (XC m) ∧ Saved d1 d2 := by
  have hs : ReplaySc.selfOf d1 = selfOf m := hdi
  have hv : ReplaySc.vOf d1 = 0 := hcx
  have hpr : ReplaySc.prOf d1 = prOf m := by unfold ReplaySc.prOf; rw [hs]; exact pr_at hpre hM.fr
  have hlen : ReplaySc.lenN d1 = lenN m := by
    unfold ReplaySc.lenN; rw [hpr, (ro_pr hpre).word hpre hM.fr (o := 16) (by decide)]; rfl
  have hbase : ReplaySc.baseOf d1 = baseOf m := by
    unfold ReplaySc.baseOf; rw [hpr, (ro_pr hpre).word hpre hM.fr (o := 8) (by decide)]; rfl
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
  have hX : ∀ q, ReplaySc.Fr d1 d2.dmem q → XC m q := fun q h => by
    rcases h with h | ⟨h, -⟩ | ⟨h, -⟩
    · rcases h with h | h | h | h | ⟨h, -⟩
      · rw [hs] at h; exact .inl h
      · rw [hs] at h; exact .inr (.inl h)
      · exact .inr (.inr (.inr h))
      · rw [W_d1 hpre hsp] at h
        exact .inr (.inr (.inl (by unfold InRange at *; omega)))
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
      exact hM.through hfr hX hsv'.2.1 hsg (rsIter_pend _ _ hM.pend R) hof hlt
    · intro hx
      simp only [↓reduceIte] at hx
      cases hx

end

end X86.Pilot.RVKc
