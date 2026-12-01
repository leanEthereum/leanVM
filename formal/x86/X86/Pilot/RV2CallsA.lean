module

public import X86.Pilot.RV2Pt
public import X86.Pilot.NextScalar

/-!
# `whir::replay_whir`: `grind_check`, `skip_samples`, `next_scalar`

At a call from the frame's base (the callee's RSP `B m`): the callee's precondition from the replay's memory, and the
memory it returns as `replay_keccak`'s model's step on the sponge and the stream offset, the opening offset kept. Every
callee writes only in `XT`: `grind_check` by `RVGrind.Post2`'s `PK`, `next_scalar` its result in the results' slot.
-/

namespace X86.Pilot.RV2

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit
open X86.Model.Keccak X86.Model.Sponge
open X86.Pilot.SpongeModel (spongeOf len_pending spongeOf_congr)
open X86.Pilot.SkipScalars (absN elemAt)
open X86.Pilot.KeccakF (rcL rhoL piL rcBytes rhoBytes piBytes tbl)
open X86.Pilot.ReplaySc (nin0 nin_sub apart_in)
open X86.Pilot.PushLoopKit (in_split)
open X86.Pilot.RVGrind (nonceSt)
open X86.Pilot.RVKc (grindCheck nextScalar c0 c1)

@[expose] public section

variable [AllocModel] [XHostV]

/-- The transcript's bytes a point keeps: the proof record's pointer, its words, the stream scalars. -/
theorem elemOf_eq {m : MachineData} (hpre : Pre m) {s : Sponge} {o oo : Nat} {d : DataMem} (hM : Mem m s o oo d) :
    X86.word d (X86.word d (selfOf m + BitVec.ofNat 64 328) + BitVec.ofNat 64 8) +
      X86.word d (selfOf m + BitVec.ofNat 64 336) <<< 4 = elemAt (baseOf m) o := by
  rw [pr_at hpre hM.fr, hpre.pr.word hpre hM.fr (o := 8) (by decide), hM.off]
  rfl

theorem len_eq {m : MachineData} (hpre : Pre m) {d : DataMem} (hf : SameOutside m.dmem d (Fr m)) :
    (X86.word d (X86.word d (selfOf m + BitVec.ofNat 64 328) + BitVec.ofNat 64 16)).toNat = lenN m := by
  rw [pr_at hpre hf, hpre.pr.word hpre hf (o := 16) (by decide)]
  rfl

theorem elw {m : MachineData} (hpre : Pre m) {d : DataMem} (hf : SameOutside m.dmem d (Fr m)) {i : Nat}
    (hi : i < lenN m) :
    X86.word d (elemAt (baseOf m) i) = X86.word m.dmem (elemAt (baseOf m) i) ∧
      X86.word d (elemAt (baseOf m) i + BitVec.ofNat 64 8) = X86.word m.dmem (elemAt (baseOf m) i + BitVec.ofNat 64
          8) := by
  have h0 := (hpre.el i hi).word hpre hf (o := 0) (by decide)
  rw [BitVec.add_zero] at h0
  exact ⟨h0, (hpre.el i hi).word hpre hf (o := 8) (by decide)⟩

omit [AllocModel] [XHostV] in
theorem olt_of {m : MachineData} {o : Nat} (h : o < lenN m) : o + 1 < 2 ^ 64 := by
  have := (X86.word m.dmem (prOf m + BitVec.ofNat 64 16)).isLt
  unfold lenN at h
  omega

omit [XHostV] in
theorem off_nat {m : MachineData} {s : Sponge} {o oo : Nat} {d : DataMem} (hM : Mem m s o oo d) :
    (X86.word d (selfOf m + BitVec.ofNat 64 336)).toNat = o := by
  rw [hM.off, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hM.olt]

/-! ## `grind_check` -/

theorem grindPre {m d1 : MachineData} (hpre : Pre m) {s : Sponge} {o oo : Nat} (hM : Mem m s o oo d1.dmem)
    (hg : X86.word d1.dmem (selfOf m) = 0) (hdi : reg d1 .rdi = selfOf m) (hsp : rspOf d1 = B m)
    (hdf : d1.df = false) (hb : GrindCheck.bitsOf d1 < 256) : GrindCheck.Pre d1 := by
  have hs : Duplex.selfOf d1 = selfOf m := hdi
  have hel : GrindCheck.elemOf d1 = elemAt (baseOf m) o := by
    unfold GrindCheck.elemOf GrindCheck.proofOf GrindCheck.offOf; rw [hs]; exact elemOf_eq hpre hM
  have hlen : GrindCheck.lenOf d1 = lenN m := by
    unfold GrindCheck.lenOf GrindCheck.proofOf; rw [hs]; exact len_eq hpre hM.fr
  have hoff : (GrindCheck.offOf d1).toNat = o := by unfold GrindCheck.offOf; rw [hs]; exact off_nat hM
  have hpr : GrindCheck.proofOf d1 = prOf m := by unfold GrindCheck.proofOf; rw [hs]; exact pr_at hpre hM.fr
  have hF : GrindCheck.F d1 = rspOf d1 - BitVec.ofNat 64 1000 := rfl
  obtain ⟨fM, fN⟩ := win_map hpre hM.ko hsp (k := 1000) (n := 1008) (by omega) (by omega)
  have h1128 := sp_B hpre hsp
  refine { ground := by rw [hs]; exact hg
           n4 := by unfold Duplex.nOf; rw [hs, ← len_pending, hM.sp]; exact hM.pend
           bits := hb
           sMap := by rw [hs]; exact hpre.sM.of_kept hM.ko
           sNw := by rw [hs]; exact hpre.sN
           pMap := by rw [hpr]; exact (hpre.pr.mapped hM.ko).mono (by decide)
           pNw := by rw [hpr]; exact hpre.pr.N.mono (by decide)
           pS := by rw [hpr, hs]; exact hpre.pr.S.mono (by decide) (Nat.le_refl _)
           pF := by
             rw [hpr, hF]; exact (win_apart hpre hsp (by omega) (by omega) hpre.pr.W).mono (by decide) (Nat.le_refl _)
           eMap := fun h => by
             rw [hoff, hlen] at h; rw [hel]; exact (hpre.el o h).mapped hM.ko
           eNw := fun h => by rw [hoff, hlen] at h; rw [hel]; exact (hpre.el o h).N
           eS := fun h => by rw [hoff, hlen] at h; rw [hel, hs]; exact (hpre.el o h).S
           eF := fun h => by
             rw [hoff, hlen] at h; rw [hel, hF]; exact win_apart hpre hsp (by omega) (by omega) (hpre.el o h).W
           eP := fun h => by rw [hoff, hlen] at h; rw [hel, hpr]; exact (hpre.elP o h).mono (Nat.le_refl _) (by decide)
           sp := by omega
           fMap := fM
           fNw := fN
           al := al_B hpre hsp
           df := hdf
           sF := by rw [hs, hF]; exact win_apart hpre hsp (by omega) (by omega) hpre.sW
           rcAt := hpre.rc.bytes hpre hM.fr hpre.rcAt KeccakF.rcBytes_length
           rcNw := hpre.rc.N
           rcLo := hpre.rcLo
           rcF := by rw [hF]; exact win_apart hpre hsp (by omega) (by omega) hpre.rc.W
           rcS := by rw [hs]; exact hpre.rc.S
           rhoAt := hpre.rho.bytes hpre hM.fr hpre.rhoAt KeccakF.rhoBytes_length
           rhoNw := hpre.rho.N
           rhoF := by rw [hF]; exact win_apart hpre hsp (by omega) (by omega) hpre.rho.W
           rhoS := by rw [hs]; exact hpre.rho.S
           piAt := hpre.pi.bytes hpre hM.fr hpre.piAt KeccakF.piBytes_length
           piNw := hpre.pi.N
           piF := by rw [hF]; exact win_apart hpre hsp (by omega) (by omega) hpre.pi.W
           piS := by rw [hs]; exact hpre.pi.S
           rhoPi := hpre.rhoPi }

/-- A byte of the transcript outside `XT` is one `PK` keeps. -/
theorem pk_or {m : MachineData} (hpre : Pre m) {q : BitVec 64} (hq : ¬XT m q) (hs : InRange (selfOf m) 360 q) :
    ∃ i, (328 ≤ i ∧ i < 336 ∨ 344 ≤ i ∧ i < 360) ∧ q = selfOf m + BitVec.ofNat 64 i := by
  obtain ⟨i, hi, rfl⟩ := in_split hs
  refine ⟨i, ?_, rfl⟩
  have s0 := hpre.sN
  unfold NoWrap at s0
  by_cases h1 : i < 328
  · refine absurd (.inl ?_) hq
    rw [inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)]
    omega
  by_cases h2 : 336 ≤ i ∧ i < 344
  · refine absurd (.inr (.inl ?_)) hq
    rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega),
      toNat_add_ofNat _ _ (by omega)]
    omega
  omega

/-- The offsets' words through a callee writing the sponge and its window below the frame's base. -/
theorem off_keep {m d1 : MachineData} (hpre : Pre m) (hsp : rspOf d1 = B m) {k : Nat} (hk : k ≤ stack + 1128)
    {d d' : DataMem} (hf : SameOutside d d' fun q => InRange (selfOf m) 328 q ∨ InRange (rspOf d1 - BitVec.ofNat 64
        k) k q) {j : Nat} (hj : 328 ≤ j ∧ j ≤ 352) :
    X86.word d' (selfOf m + BitVec.ofNat 64 j) = X86.word d (selfOf m + BitVec.ofNat 64 j) :=
  keepw hpre hf hj fun q h hin => h.elim (fun h => absurd hin (self_lo hpre hj h))
    fun h => .inl (by have := win_in hpre hsp hk (Nat.le_refl _) h; unfold InRange at this ⊢; omega)

/-- **Back from `grind_check`** at `b` bits: the model's step; on `Ok`, the ground word one if `b > 0`, else as it
was. -/
theorem grindStep {m d1 d2 : MachineData} (hpre : Pre m) {s : Sponge} {o oo : Nat} (hM : Mem m s o oo d1.dmem)
    (hg : X86.word d1.dmem (selfOf m) = 0) (hdi : reg d1 .rdi = selfOf m) (hsp : rspOf d1 = B m)
    (hdf : d1.df = false) {b : Nat} (hbits : GrindCheck.bitsOf d1 = b) (hb : b < 256) (hq : RVGrind.Post2 d1 d2) :
    reg d2 .rax = RVKc.resWord (grindCheck (zOf m) b (s, o)) ∧
      (∀ x, grindCheck (zOf m) b (s, o) = .ok x → Mem m x.1 x.2 oo d2.dmem ∧
        (b = 0 → X86.word d2.dmem (selfOf m) = 0)) ∧
      SameOutside d1.dmem d2.dmem (XT m) ∧ Saved d1 d2 := by
  have hpre1 := grindPre hpre hM hg hdi hsp hdf (by rw [hbits]; exact hb)
  have hs : Duplex.selfOf d1 = selfOf m := hdi
  have hel : GrindCheck.elemOf d1 = elemAt (baseOf m) o := by
    unfold GrindCheck.elemOf GrindCheck.proofOf GrindCheck.offOf; rw [hs]; exact elemOf_eq hpre hM
  have hlen : GrindCheck.lenOf d1 = lenN m := by
    unfold GrindCheck.lenOf GrindCheck.proofOf; rw [hs]; exact len_eq hpre hM.fr
  have hoff : (GrindCheck.offOf d1).toNat = o := by unfold GrindCheck.offOf; rw [hs]; exact off_nat hM
  have hchk : GrindCheck.checkedOf d1 = chkOf m := by
    unfold GrindCheck.checkedOf chkOf; rw [hs, chk_at hpre hM.fr]
  have hq' := hq
  obtain ⟨⟨hax, -, hfr, hsv⟩, hz, hpk⟩ := hq
  rw [hs] at hfr
  have hpk' : ∀ i, (328 ≤ i ∧ i < 336 ∨ 344 ≤ i ∧ i < 360) →
      d2.dmem.get? (selfOf m + BitVec.ofNat 64 i) = d1.dmem.get? (selfOf m + BitVec.ofNat 64 i) := fun i hi => by
    have h := hpk i hi
    rwa [hs] at h
  have hF : GrindCheck.F d1 = rspOf d1 - BitVec.ofNat 64 1000 := rfl
  rw [hF] at hfr
  have hxc : SameOutside d1.dmem d2.dmem (XT m) := fun q hq => by
    by_cases hin : InRange (selfOf m) 360 q
    · obtain ⟨i, hi, rfl⟩ := pk_or hpre hq hin
      exact hpk' i hi
    · exact hfr q fun h => h.elim hin fun h => hq (win_xt hpre hsp (by omega) (by omega) h)
  have hrax : reg d2 .rax = GrindCheck.res d1 := hax
  have hK : o < lenN m → GrindCheck.K d1 = (nonceSt s (c0 (zOf m) o) (c1 (zOf m) o)).state := fun hlt => by
    have hn0 : GrindCheck.n0Of d1 = c0 (zOf m) o := by unfold GrindCheck.n0Of; rw [hel]; exact (elw hpre hM.fr hlt).1
    have hn1 : GrindCheck.n1Of d1 = c1 (zOf m) o := by unfold GrindCheck.n1Of; rw [hel]; exact (elw hpre hM.fr hlt).2
    show keccakF1600 (GrindCheck.kIn d1) = keccakF1600 (duplexIn (absorb s (c0 (zOf m) o) (c1 (zOf m) o) 4))
    rw [RVGrind.kIn_eq d1 hpre1.n4, hs, hM.sp, hn0, hn1]
  refine ⟨?_, fun x hx => ?_, hxc, hsv⟩
  · rw [hrax]
    unfold GrindCheck.res grindCheck
    rw [hbits, hlen, hoff, hchk]
    by_cases hb0 : b = 0
    · simp only [hb0, ↓reduceIte]; rfl
    · simp only [hb0, ↓reduceIte]
      by_cases hL : lenN m ≤ o
      · simp only [show (zOf m).L = lenN m from rfl, hL, ↓reduceIte]; rfl
      · simp only [show (zOf m).L = lenN m from rfl, hL, ↓reduceIte, show (zOf m).chk = chkOf m from rfl]
        unfold GrindCheck.grindOk
        rw [hbits, hK (by omega)]
        generalize (chkOf m && _) = c
        cases c <;> rfl
  · unfold grindCheck at hx
    by_cases hb0 : b = 0
    · simp only [hb0, ↓reduceIte, Except.ok.injEq] at hx
      subst hx
      have hd := hz (by rw [hbits]; exact hb0)
      exact ⟨by rw [hd]; exact hM, fun _ => by rw [hd]; exact hg⟩
    · simp only [hb0, ↓reduceIte] at hx
      by_cases hL : (zOf m).L ≤ o
      · simp only [hL, ↓reduceIte] at hx
        cases hx
      · simp only [hL, ↓reduceIte] at hx
        have hlt : o < lenN m := by have := hL; simp only [show (zOf m).L = lenN m from rfl] at this; omega
        revert hx
        generalize ((zOf m).chk && _) = c
        cases c
        rotate_left
        · intro hx
          simp only [↓reduceIte] at hx
          cases hx
        · intro hx
          simp only [Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at hx
          subst hx
          have hn0 : GrindCheck.n0Of d1 = c0 (zOf m) o := by
            unfold GrindCheck.n0Of; rw [hel]; exact (elw hpre hM.fr hlt).1
          have hn1 : GrindCheck.n1Of d1 = c1 (zOf m) o := by
            unfold GrindCheck.n1Of; rw [hel]; exact (elw hpre hM.fr hlt).2
          obtain ⟨hsg, -, hof⟩ := RVGrind.grind_spec hpre1 hq' (by rw [hbits]; exact hb0)
            (by rw [hoff, hlen]; exact hlt)
          rw [hs, hM.sp, hn0, hn1] at hsg
          have hof' : X86.word d2.dmem (selfOf m + BitVec.ofNat 64 336) = BitVec.ofNat 64 (o + 1) := by
            rw [← hs, hof]
            unfold GrindCheck.offOf
            rw [hs, hM.off]
            have := olt_of hlt
            apply BitVec.eq_of_toNat_eq
            simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
            rw [show BitVec.toNat (1 : BitVec 64) = 1 from rfl]
            omega_only [this]
          have hoo : X86.word d2.dmem (selfOf m + BitVec.ofNat 64 344) = BitVec.ofNat 64 oo := by
            rw [← hM.oow]
            exact word_congr fun i hi => by
              rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hpk' (344 + i) (.inr ⟨by omega, by omega⟩)
          exact ⟨hM.through hpre hxc (fun q h => h) hsv.2.1 hsg (Nat.zero_le _) hof' (olt_of hlt) hoo hM.oolt,
            fun h => absurd h hb0⟩

/-! ## `skip_samples` -/

theorem sksPre {m d1 : MachineData} (hpre : Pre m) {s : Sponge} {o oo : Nat} (hM : Mem m s o oo d1.dmem)
    (hdi : reg d1 .rdi = selfOf m) (hsp : rspOf d1 = B m) (hdf : d1.df = false) : SkipSamples.Pre d1 := by
  have hs : Duplex.selfOf d1 = selfOf m := hdi
  have hF : SkipSamples.F d1 = rspOf d1 - BitVec.ofNat 64 968 := rfl
  obtain ⟨fM, fN⟩ := win_map hpre hM.ko hsp (k := 968) (n := 976) (by omega) (by omega)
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

/-- **Back from `skip_samples`** at `c > 0` samples: the model's step, the ground word zero. -/
theorem sksStep {m d1 d2 : MachineData} (hpre : Pre m) {s : Sponge} {o oo : Nat} (hM : Mem m s o oo d1.dmem)
    (hdi : reg d1 .rdi = selfOf m) (hsp : rspOf d1 = B m) {c : Nat} (hc : SkipSamples.cntOf d1 = c) (hc0 : c ≠ 0)
    (hq : RVSkipS.Post2 d1 d2) :
    Mem m (skip c s) o oo d2.dmem ∧ X86.word d2.dmem (selfOf m) = 0 ∧ SameOutside d1.dmem d2.dmem (XT m) ∧
      Saved d1 d2 := by
  have hs : Duplex.selfOf d1 = selfOf m := hdi
  obtain ⟨⟨hsg, hfr, hsv⟩, hz⟩ := hq
  rw [hs, hc, hM.sp] at hsg
  have hF : SkipSamples.F d1 = rspOf d1 - BitVec.ofNat 64 968 := rfl
  rw [hs, hF] at hfr
  have hX : ∀ q, (InRange (selfOf m) 328 q ∨ InRange (rspOf d1 - BitVec.ofNat 64 968) 968 q) → XT m q :=
    fun q h => h.elim .inl fun h => win_xt hpre hsp (by omega) (by omega) h
  have hz' := hz (by rw [hc]; exact hc0)
  rw [hs] at hz'
  exact ⟨hM.through hpre hfr hX hsv.2.1 hsg (skip_len _ hM.pend _)
    (by rw [off_keep hpre hsp (by omega) hfr (j := 336) (by omega)]; exact hM.off) hM.olt
    (by rw [off_keep hpre hsp (by omega) hfr (j := 344) (by omega)]; exact hM.oow) hM.oolt, hz', hfr.mono hX, hsv⟩

/-! ## `next_scalar` -/

theorem nsPre {m d1 : MachineData} (hpre : Pre m) {s : Sponge} {o oo : Nat} (hM : Mem m s o oo d1.dmem)
    (hg : X86.word d1.dmem (selfOf m) = 0) (hsi : reg d1 .rsi = selfOf m) (hdi : reg d1 .rdi = B m + BitVec.ofNat 64 64)
    (hsp : rspOf d1 = B m) (hdf : d1.df = false) : NextScalar.Pre d1 := by
  have hs : NextScalar.tsOf d1 = selfOf m := hsi
  have ho : NextScalar.outOf d1 = B m + BitVec.ofNat 64 64 := hdi
  have hel : NextScalar.elemOf d1 = elemAt (baseOf m) o := by
    unfold NextScalar.elemOf NextScalar.proofOf NextScalar.offOf; rw [hs]; exact elemOf_eq hpre hM
  have hlen : NextScalar.lenOf d1 = lenN m := by
    unfold NextScalar.lenOf NextScalar.proofOf; rw [hs]; exact len_eq hpre hM.fr
  have hoff : (NextScalar.offOf d1).toNat = o := by unfold NextScalar.offOf; rw [hs]; exact off_nat hM
  have hpr : NextScalar.proofOf d1 = prOf m := by unfold NextScalar.proofOf; rw [hs]; exact pr_at hpre hM.fr
  have hF : NextScalar.F d1 = rspOf d1 - BitVec.ofNat 64 1000 := rfl
  obtain ⟨fM, fN⟩ := win_map hpre hM.ko hsp (k := 1000) (n := 1008) (by omega) (by omega)
  have h1128 := sp_B hpre hsp
  have oF : Apart (B m + BitVec.ofNat 64 64) 24 (rspOf d1 - BitVec.ofNat 64 1000) 1008 := by
    have e := out_nat hpre
    have e2 := win_e hpre hsp (k := 1000) (by omega)
    obtain ⟨-, -, h0, -⟩ := geo hpre
    unfold Apart
    rw [e, e2]
    omega_only [h0]
  refine { ground := by rw [hs]; exact hg
           n4 := by unfold NextScalar.nOf; rw [hs, ← len_pending, hM.sp]; exact hM.pend
           sMap := by rw [hs]; exact (hpre.sM.mono (by decide)).of_kept hM.ko
           sNw := by rw [hs]; exact hpre.sN.mono (by decide)
           oMap := by rw [ho]; exact (out_ok hpre hM.ko (n := 24) (by decide) (by decide)).1
           oNw := by rw [ho]; exact (out_ok hpre hM.ko (n := 24) (by decide) (by decide)).2
           pMap := by rw [hpr]; exact (hpre.pr.mapped hM.ko).mono (by decide)
           pNw := by rw [hpr]; exact hpre.pr.N.mono (by decide)
           pS := by rw [hpr, hs]; exact hpre.pr.S.mono (by omega) (by omega)
           pF := by
             rw [hpr, hF]; exact (win_apart hpre hsp (by omega) (by omega) hpre.pr.W).mono (by decide) (Nat.le_refl _)
           oS := by rw [ho, hs]; exact (out_apart hpre hpre.sW (by decide)).mono (Nat.le_refl _) (by decide)
           oF := by rw [ho, hF]; exact oF
           oP := by rw [ho, hpr]; exact (out_apart hpre hpre.pr.W (by decide)).mono (Nat.le_refl _) (by decide)
           eMap := fun h => by
             rw [hoff, hlen] at h; rw [hel]; exact (hpre.el o h).mapped hM.ko
           eNw := fun h => by rw [hoff, hlen] at h; rw [hel]; exact (hpre.el o h).N
           eS := fun h => by
             rw [hoff, hlen] at h; rw [hel, hs]; exact ((hpre.el o h).S).mono (Nat.le_refl _) (by decide)
           eF := fun h => by
             rw [hoff, hlen] at h; rw [hel, hF]; exact win_apart hpre hsp (by omega) (by omega) (hpre.el o h).W
           eP := fun h => by rw [hoff, hlen] at h; rw [hel, hpr]; exact (hpre.elP o h).mono (Nat.le_refl _) (by decide)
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
           rcS := by rw [hs]; exact hpre.rc.S.mono (Nat.le_refl _) (by decide)
           rhoAt := hpre.rho.bytes hpre hM.fr hpre.rhoAt KeccakF.rhoBytes_length
           rhoNw := hpre.rho.N
           rhoF := by rw [hF]; exact win_apart hpre hsp (by omega) (by omega) hpre.rho.W
           rhoS := by rw [hs]; exact hpre.rho.S.mono (Nat.le_refl _) (by decide)
           piAt := hpre.pi.bytes hpre hM.fr hpre.piAt KeccakF.piBytes_length
           piNw := hpre.pi.N
           piF := by rw [hF]; exact win_apart hpre hsp (by omega) (by omega) hpre.pi.W
           piS := by rw [hs]; exact hpre.pi.S.mono (Nat.le_refl _) (by decide)
           rhoPi := hpre.rhoPi }

/-- **Back from `next_scalar`**: in bounds the tag word zero and the model's step; past the end the tag one and the
error word two; its writes in `XT`. -/
theorem nsStep {m d1 d2 : MachineData} (hpre : Pre m) {s : Sponge} {o oo : Nat} (hM : Mem m s o oo d1.dmem)
    (hg : X86.word d1.dmem (selfOf m) = 0) (hsi : reg d1 .rsi = selfOf m) (hdi : reg d1 .rdi = B m + BitVec.ofNat 64 64)
    (hsp : rspOf d1 = B m) (hq : NextScalar.Post d1 d2) :
    (o < lenN m → X86.word d2.dmem (B m + BitVec.ofNat 64 64) = 0 ∧
      nextScalar (zOf m) (s, o) = .ok (absorb s (c0 (zOf m) o) (c1 (zOf m) o) 1, o + 1) ∧
      Mem m (absorb s (c0 (zOf m) o) (c1 (zOf m) o) 1) (o + 1) oo d2.dmem) ∧
    (lenN m ≤ o → X86.word d2.dmem (B m + BitVec.ofNat 64 64) = 1 ∧
      X86.word d2.dmem (B m + BitVec.ofNat 64 64 + BitVec.ofNat 64 8) = 2 ∧ nextScalar (zOf m) (s, o) = .error 2) ∧
    X86.word d2.dmem (selfOf m) = 0 ∧ SameOutside d1.dmem d2.dmem (XT m) ∧ Saved d1 d2 := by
  have hs : NextScalar.tsOf d1 = selfOf m := hsi
  have ho : NextScalar.outOf d1 = B m + BitVec.ofNat 64 64 := hdi
  have hel : NextScalar.elemOf d1 = elemAt (baseOf m) o := by
    unfold NextScalar.elemOf NextScalar.proofOf NextScalar.offOf; rw [hs]; exact elemOf_eq hpre hM
  have hlen : NextScalar.lenOf d1 = lenN m := by
    unfold NextScalar.lenOf NextScalar.proofOf; rw [hs]; exact len_eq hpre hM.fr
  have hoff : (NextScalar.offOf d1).toNat = o := by unfold NextScalar.offOf; rw [hs]; exact off_nat hM
  have hF : NextScalar.F d1 = rspOf d1 - BitVec.ofNat 64 1000 := rfl
  obtain ⟨hok, hex, hgr, hfr, hsv⟩ := hq
  rw [hs, ho, hF] at hfr
  rw [hs] at hgr
  have hX : ∀ q, (InRange (B m + BitVec.ofNat 64 64) 24 q ∨ InRange (selfOf m) 328 q ∨
      InRange (selfOf m + BitVec.ofNat 64 336) 8 q ∨ InRange (rspOf d1 - BitVec.ofNat 64 1000) 1000 q) → XT m q :=
    fun q h => by
      rcases h with h | h | h | h
      · exact out_xt (by decide) h
      · exact .inl h
      · exact .inr (.inl (by unfold InRange at *; omega))
      · exact win_xt hpre hsp (by omega) (by omega) h
  have hoo : X86.word d2.dmem (selfOf m + BitVec.ofNat 64 344) = X86.word d1.dmem (selfOf m + BitVec.ofNat 64 344) :=
    keepw hpre hfr (j := 344) (by omega) fun q h hin => by
      rcases h with h | h | h | h
      · exact xt_st hpre (.inr (by unfold InRange at *; omega))
      · exact absurd hin (self_lo hpre (by omega) h)
      · exact absurd hin (self_mid hpre (o := 336) (by omega) (by omega) (by omega) h)
      · exact xt_st hpre (.inl (win_in hpre hsp (by omega) (Nat.le_refl _) h))
  refine ⟨fun hlt => ?_, fun hle => ?_, hgr.trans hg, hfr.mono hX, hsv⟩
  · obtain ⟨h0, h8, h16, hof, hsg⟩ := hok (by rw [hoff, hlen]; exact hlt)
    have hc0 : NextScalar.c0Of d1 = c0 (zOf m) o := by unfold NextScalar.c0Of; rw [hel]; exact (elw hpre hM.fr hlt).1
    have hc1 : NextScalar.c1Of d1 = c1 (zOf m) o := by unfold NextScalar.c1Of; rw [hel]; exact (elw hpre hM.fr hlt).2
    rw [hs, hM.sp, hc0, hc1] at hsg
    rw [ho] at h0
    have hof' : X86.word d2.dmem (selfOf m + BitVec.ofNat 64 336) = BitVec.ofNat 64 (o + 1) := by
      rw [← hs, hof]
      unfold NextScalar.offOf
      rw [hs, hM.off]
      have := olt_of hlt
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      rw [show BitVec.toNat (1 : BitVec 64) = 1 from rfl]
      omega_only [this]
    refine ⟨h0, ?_, hM.through hpre hfr hX hsv.2.1 hsg (NextScalar.absorb_len hM.pend _ _ _) hof' (olt_of hlt)
      (by rw [hoo]; exact hM.oow) hM.oolt⟩
    unfold nextScalar
    simp only [show (zOf m).L = lenN m from rfl, hlt, ↓reduceIte]
  · obtain ⟨h1, h2, -⟩ := hex (by rw [hoff, hlen]; exact hle)
    rw [ho] at h1 h2
    refine ⟨h1, h2, ?_⟩
    unfold nextScalar
    simp only [show (zOf m).L = lenN m from rfl, show ¬o < lenN m by omega, ↓reduceIte]

end

end X86.Pilot.RV2
