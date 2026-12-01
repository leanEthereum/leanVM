module

public import X86.Pilot.RVKcDefs
public import X86.Pilot.RVKcVals
public import X86.Pilot.NextScalar

/-!
# `keccak::replay_keccak`: `grind_check`, `skip_samples`, `next_scalar`

At a call from the frame's base (the callee's RSP `B m`): the callee's precondition from the replay's memory, and the
memory it returns as the model's step. Every callee writes only in `XC`: `grind_check` by `RVGrind.Post2`'s `PK`,
`next_scalar` its result in the frame's slot at 8.
-/

namespace X86.Pilot.RVKc

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit
open X86.Model.Keccak X86.Model.Sponge
open X86.Pilot.SpongeModel (spongeOf len_pending spongeOf_congr)
open X86.Pilot.SkipScalars (absN elemAt)
open X86.Pilot.KeccakF (rcL rhoL piL rcBytes rhoBytes piBytes tbl)
open X86.Pilot.ReplaySc (nin0 nin_sub apart_in)
open X86.Pilot.PushLoopKit (in_split)
open X86.Pilot.RVGrind (nonceSt)

@[expose] public section

variable [AllocModel] [XHostV]

theorem win_e {m d1 : MachineData} (hpre : Pre m) (hsp : rspOf d1 = B m) {k : Nat} (hk : k ≤ 1128) :
    (rspOf d1 - BitVec.ofNat 64 k).toNat = (rspOf m).toNat - 80 - k := by
  obtain ⟨hB, hW, h0, w0⟩ := geo hpre
  rw [hsp, toNat_below (by omega), hB]

/-- A callee's window below the frame's base lies in `XC`'s stack. -/
theorem win_in {m d1 : MachineData} (hpre : Pre m) (hsp : rspOf d1 = B m) {k n : Nat} (hk : k ≤ 1128)
    (hn : n ≤ k + 32) {q : BitVec 64} (h : InRange (rspOf d1 - BitVec.ofNat 64 k) n q) :
    InRange (W m) (stack + 1160) q := by
  obtain ⟨hB, hW, h0, w0⟩ := geo hpre
  have e := win_e hpre hsp hk
  unfold InRange at h ⊢
  rw [BitVec.toNat_sub] at h ⊢
  rw [e] at h
  have := q.isLt
  omega_only [h, e, hW, h0, w0, hk, hn, this]

theorem win_xc {m d1 : MachineData} (hpre : Pre m) (hsp : rspOf d1 = B m) {k n : Nat} (hk : k ≤ 1128)
    (hn : n ≤ k + 32) {q : BitVec 64} (h : InRange (rspOf d1 - BitVec.ofNat 64 k) n q) : XC m q :=
  .inr (.inr (.inl (win_in hpre hsp hk hn h)))

/-- What is apart from the stack is apart from a callee's window. -/
theorem win_apart {m d1 : MachineData} (hpre : Pre m) (hsp : rspOf d1 = B m) {k n : Nat} (hk : k ≤ 1128)
    (hn : n ≤ k + 88) {a : BitVec 64} {N : Nat} (h : Apart a N (W m) (stack + 1216)) :
    Apart a N (rspOf d1 - BitVec.ofNat 64 k) n := by
  obtain ⟨hB, hW, h0, w0⟩ := geo hpre
  have e := win_e hpre hsp hk
  exact apart_in h (by rw [e, hW]; omega) (by rw [e, hW]; omega)

theorem win_map {m d1 : MachineData} (hpre : Pre m) (hk : Kept m.dmem d1.dmem) (hsp : rspOf d1 = B m) {k n : Nat}
    (hk1 : k ≤ 1128) (hn : n ≤ k + 88) :
    Mapped d1.dmem (rspOf d1 - BitVec.ofNat 64 k) n ∧ NoWrap (rspOf d1 - BitVec.ofNat 64 k) n := by
  obtain ⟨hB, hW, h0, w0⟩ := geo hpre
  have e := win_e hpre hsp hk1
  exact part_ok (wMap hpre.stk) (wNw hpre.stk) hk (by rw [e, hW]; omega) (by rw [e, hW]; omega)

theorem al_B {m d1 : MachineData} (hpre : Pre m) (hsp : rspOf d1 = B m) : (rspOf d1).toNat % 16 = 8 := by
  obtain ⟨hB, -, h0, -⟩ := geo hpre
  have := hpre.al
  rw [hsp, hB]
  omega

theorem sp_B {m d1 : MachineData} (hpre : Pre m) (hsp : rspOf d1 = B m) : 1128 ≤ (rspOf d1).toNat := by
  obtain ⟨hB, -, h0, -⟩ := geo hpre
  rw [hsp, hB]
  omega

/-- A byte of the transcript's first `n` lies in it. -/
theorem self_sub {m : MachineData} (hpre : Pre m) {n : Nat} (hn : n ≤ 360) : NoWrap (selfOf m) n :=
  hpre.sN.mono hn

/-- The transcript's bytes a point keeps: the proof record's pointer, its words, the stream scalars. -/
theorem elemOf_eq {m : MachineData} (hpre : Pre m) {s : Sponge} {o : Nat} {d : DataMem} (hM : Mem m s o d) :
    X86.word d (X86.word d (selfOf m + BitVec.ofNat 64 328) + BitVec.ofNat 64 8) +
      X86.word d (selfOf m + BitVec.ofNat 64 336) <<< 4 = elemAt (baseOf m) o := by
  rw [pr_at hpre hM.fr, (ro_pr hpre).word hpre hM.fr (o := 8) (by decide), hM.off]
  rfl

theorem len_eq {m : MachineData} (hpre : Pre m) {d : DataMem} (hf : SameOutside m.dmem d (Fr m)) :
    (X86.word d (X86.word d (selfOf m + BitVec.ofNat 64 328) + BitVec.ofNat 64 16)).toNat = lenN m := by
  rw [pr_at hpre hf, (ro_pr hpre).word hpre hf (o := 16) (by decide)]
  rfl

theorem elw {m : MachineData} (hpre : Pre m) {d : DataMem} (hf : SameOutside m.dmem d (Fr m)) {i : Nat}
    (hi : i < lenN m) :
    X86.word d (elemAt (baseOf m) i) = X86.word m.dmem (elemAt (baseOf m) i) ∧
      X86.word d (elemAt (baseOf m) i + BitVec.ofNat 64 8) = X86.word m.dmem (elemAt (baseOf m) i + BitVec.ofNat 64
          8) := by
  have h0 := (ro_el hpre hi).word hpre hf (o := 0) (by decide)
  rw [BitVec.add_zero] at h0
  exact ⟨h0, (ro_el hpre hi).word hpre hf (o := 8) (by decide)⟩

omit [AllocModel] [XHostV] in
theorem olt_of {m : MachineData} {o : Nat} (h : o < lenN m) : o + 1 < 2 ^ 64 := by
  have := (X86.word m.dmem (prOf m + BitVec.ofNat 64 16)).isLt
  unfold lenN at h
  omega

omit [XHostV] in
theorem off_nat {m : MachineData} {s : Sponge} {o : Nat} {d : DataMem} (hM : Mem m s o d) :
    (X86.word d (selfOf m + BitVec.ofNat 64 336)).toNat = o := by
  rw [hM.off, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hM.olt]

/-! ## `grind_check` -/

theorem grindPre {m d1 : MachineData} (hpre : Pre m) {s : Sponge} {o : Nat} (hM : Mem m s o d1.dmem)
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
  obtain ⟨fM, fN⟩ := win_map hpre hM.ko hsp (k := 1000) (n := 1008) (by decide) (by decide)
  have h1128 := sp_B hpre hsp
  refine { ground := by rw [hs]; exact hg
           n4 := by unfold Duplex.nOf; rw [hs, ← len_pending, hM.sp]; exact hM.pend
           bits := hb
           sMap := by rw [hs]; exact hpre.sM.of_kept hM.ko
           sNw := by rw [hs]; exact hpre.sN
           pMap := by rw [hpr]; exact (ro_pr hpre).mapped hM.ko
           pNw := by rw [hpr]; exact hpre.pN
           pS := by rw [hpr, hs]; exact hpre.pS
           pF := by rw [hpr, hF]; exact win_apart hpre hsp (by decide) (by decide) hpre.pW
           eMap := fun h => by
             rw [hoff, hlen] at h; rw [hel]; exact (ro_el hpre h).mapped hM.ko
           eNw := fun h => by rw [hoff, hlen] at h; rw [hel]; exact hpre.eN o h
           eS := fun h => by rw [hoff, hlen] at h; rw [hel, hs]; exact hpre.eS o h
           eF := fun h => by
             rw [hoff, hlen] at h; rw [hel, hF]; exact win_apart hpre hsp (by decide) (by decide) (hpre.eW o h)
           eP := fun h => by rw [hoff, hlen] at h; rw [hel, hpr]; exact hpre.eP o h
           sp := by omega
           fMap := fM
           fNw := fN
           al := al_B hpre hsp
           df := hdf
           sF := by rw [hs, hF]; exact win_apart hpre hsp (by decide) (by decide) hpre.sW
           rcAt := (ro_rc hpre).bytes hpre hM.fr hpre.rcAt KeccakF.rcBytes_length
           rcNw := hpre.rcNw
           rcLo := hpre.rcLo
           rcF := by rw [hF]; exact win_apart hpre hsp (by decide) (by decide) hpre.rcW
           rcS := by rw [hs]; exact hpre.rcS
           rhoAt := (ro_rho hpre).bytes hpre hM.fr hpre.rhoAt KeccakF.rhoBytes_length
           rhoNw := hpre.rhoNw
           rhoF := by rw [hF]; exact win_apart hpre hsp (by decide) (by decide) hpre.rhoW
           rhoS := by rw [hs]; exact hpre.rhoS
           piAt := (ro_pi hpre).bytes hpre hM.fr hpre.piAt KeccakF.piBytes_length
           piNw := hpre.piNw
           piF := by rw [hF]; exact win_apart hpre hsp (by decide) (by decide) hpre.piW
           piS := by rw [hs]; exact hpre.piS
           rhoPi := hpre.rhoPi }

/-- A byte of the transcript outside `XC` is one `PK` keeps. -/
theorem pk_or {m : MachineData} (hpre : Pre m) {q : BitVec 64} (hq : ¬XC m q) (hs : InRange (selfOf m) 360 q) :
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

/-- **Back from `grind_check`** at `b` bits: the model's step; on `Ok`, the ground word one if `b > 0`, else as it
was. -/
theorem grindStep {m d1 d2 : MachineData} (hpre : Pre m) {s : Sponge} {o : Nat} (hM : Mem m s o d1.dmem)
    (hg : X86.word d1.dmem (selfOf m) = 0) (hdi : reg d1 .rdi = selfOf m) (hsp : rspOf d1 = B m)
    (hdf : d1.df = false) {b : Nat} (hbits : GrindCheck.bitsOf d1 = b) (hb : b < 256) (hq : RVGrind.Post2 d1 d2) :
    reg d2 .rax = resWord (grindCheck (zOf m) b (s, o)) ∧
      (∀ x, grindCheck (zOf m) b (s, o) = .ok x → Mem m x.1 x.2 d2.dmem ∧
        (b = 0 → X86.word d2.dmem (selfOf m) = 0)) ∧
      SameOutside d1.dmem d2.dmem (XC m) ∧ Saved d1 d2 := by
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
  have hxc : SameOutside d1.dmem d2.dmem (XC m) := fun q hq => by
    by_cases hin : InRange (selfOf m) 360 q
    · obtain ⟨i, hi, rfl⟩ := pk_or hpre hq hin
      exact hpk' i hi
    · exact hfr q fun h => h.elim hin fun h => hq (win_xc hpre hsp (by decide) (by decide) h)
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
          exact ⟨hM.through hxc (fun q h => h) hsv.2.1 hsg (Nat.zero_le _) hof' (olt_of hlt), fun h => absurd h hb0⟩

/-! ## `skip_samples` -/

theorem sksPre {m d1 : MachineData} (hpre : Pre m) {s : Sponge} {o : Nat} (hM : Mem m s o d1.dmem)
    (hdi : reg d1 .rdi = selfOf m) (hsp : rspOf d1 = B m) (hdf : d1.df = false) : SkipSamples.Pre d1 := by
  have hs : Duplex.selfOf d1 = selfOf m := hdi
  have hF : SkipSamples.F d1 = rspOf d1 - BitVec.ofNat 64 968 := rfl
  obtain ⟨fM, fN⟩ := win_map hpre hM.ko hsp (k := 968) (n := 976) (by decide) (by decide)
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

/-- The offset word misses a callee writing the sponge and its stack. -/
theorem off_keep {m d1 : MachineData} (hpre : Pre m) (hsp : rspOf d1 = B m) {k : Nat} (hk : k ≤ 1128)
    {d d' : DataMem} (hf : SameOutside d d' fun q => InRange (selfOf m) 328 q ∨ InRange (rspOf d1 - BitVec.ofNat 64
        k) k q) :
    X86.word d' (selfOf m + BitVec.ofNat 64 336) = X86.word d (selfOf m + BitVec.ofNat 64 336) := by
  have s0 := hpre.sN
  unfold NoWrap at s0
  refine hf.word fun i hi h => ?_
  rcases h with h | h
  · rw [inRange_iff (by omega), BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega)] at h
    omega
  · have h' := win_in hpre hsp hk (Nat.le_add_right _ _) h
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at h'
    exact nin0 (n := 360) hpre.sN (wNw hpre.stk) hpre.sW (by omega) (by omega) h'

/-- **Back from `skip_samples`** at `c > 0` samples: the model's step, the ground word zero. -/
theorem sksStep {m d1 d2 : MachineData} (hpre : Pre m) {s : Sponge} {o : Nat} (hM : Mem m s o d1.dmem)
    (hdi : reg d1 .rdi = selfOf m) (hsp : rspOf d1 = B m) {c : Nat} (hc : SkipSamples.cntOf d1 = c) (hc0 : c ≠ 0)
    (hq : RVSkipS.Post2 d1 d2) :
    Mem m (skip c s) o d2.dmem ∧ X86.word d2.dmem (selfOf m) = 0 ∧ SameOutside d1.dmem d2.dmem (XC m) ∧ Saved d1 d2
        := by
  have hs : Duplex.selfOf d1 = selfOf m := hdi
  obtain ⟨⟨hsg, hfr, hsv⟩, hz⟩ := hq
  rw [hs, hc, hM.sp] at hsg
  have hF : SkipSamples.F d1 = rspOf d1 - BitVec.ofNat 64 968 := rfl
  rw [hs, hF] at hfr
  have hX : ∀ q, (InRange (selfOf m) 328 q ∨ InRange (rspOf d1 - BitVec.ofNat 64 968) 968 q) → XC m q :=
    fun q h => h.elim .inl fun h => win_xc hpre hsp (by decide) (by decide) h
  have hz' := hz (by rw [hc]; exact hc0)
  rw [hs] at hz'
  exact ⟨hM.through hfr hX hsv.2.1 hsg (skip_len _ hM.pend _) (by rw [off_keep hpre hsp (by decide) hfr]; exact hM.off)
    hM.olt, hz', hfr.mono hX, hsv⟩

/-! ## `next_scalar` -/

theorem out_nat {m : MachineData} (hpre : Pre m) : (B m + BitVec.ofNat 64 8).toNat = (rspOf m).toNat - 72 := by
  obtain ⟨hB, hW, h0, w0⟩ := geo hpre
  rw [toNat_add_ofNat _ _ (by omega), hB]
  omega

theorem out_apart {m : MachineData} (hpre : Pre m) {a : BitVec 64} {N : Nat} (h : Apart a N (W m) (stack + 1216)) :
    Apart (B m + BitVec.ofNat 64 8) 24 a N := by
  obtain ⟨hB, hW, h0, w0⟩ := geo hpre
  have e := out_nat hpre
  exact (apart_in h (by rw [e, hW]; omega) (by rw [e, hW]; omega)).symm

theorem nsPre {m d1 : MachineData} (hpre : Pre m) {s : Sponge} {o : Nat} (hM : Mem m s o d1.dmem)
    (hg : X86.word d1.dmem (selfOf m) = 0) (hsi : reg d1 .rsi = selfOf m) (hdi : reg d1 .rdi = B m + BitVec.ofNat 64 8)
    (hsp : rspOf d1 = B m) (hdf : d1.df = false) : NextScalar.Pre d1 := by
  have hs : NextScalar.tsOf d1 = selfOf m := hsi
  have ho : NextScalar.outOf d1 = B m + BitVec.ofNat 64 8 := hdi
  have hel : NextScalar.elemOf d1 = elemAt (baseOf m) o := by
    unfold NextScalar.elemOf NextScalar.proofOf NextScalar.offOf; rw [hs]; exact elemOf_eq hpre hM
  have hlen : NextScalar.lenOf d1 = lenN m := by
    unfold NextScalar.lenOf NextScalar.proofOf; rw [hs]; exact len_eq hpre hM.fr
  have hoff : (NextScalar.offOf d1).toNat = o := by unfold NextScalar.offOf; rw [hs]; exact off_nat hM
  have hpr : NextScalar.proofOf d1 = prOf m := by unfold NextScalar.proofOf; rw [hs]; exact pr_at hpre hM.fr
  have hF : NextScalar.F d1 = rspOf d1 - BitVec.ofNat 64 1000 := rfl
  obtain ⟨fM, fN⟩ := win_map hpre hM.ko hsp (k := 1000) (n := 1008) (by decide) (by decide)
  obtain ⟨bM, bN⟩ := B_ok hpre hM.ko
  have h1128 := sp_B hpre hsp
  have oF : Apart (B m + BitVec.ofNat 64 8) 24 (rspOf d1 - BitVec.ofNat 64 1000) 1008 := by
    have e := out_nat hpre
    have e2 := win_e hpre hsp (k := 1000) (by decide)
    obtain ⟨-, -, h0, -⟩ := geo hpre
    unfold Apart
    rw [e, e2]
    omega
  refine { ground := by rw [hs]; exact hg
           n4 := by unfold NextScalar.nOf; rw [hs, ← len_pending, hM.sp]; exact hM.pend
           sMap := by rw [hs]; exact (hpre.sM.mono (by decide)).of_kept hM.ko
           sNw := by rw [hs]; exact hpre.sN.mono (by decide)
           oMap := by rw [ho]; exact bM.shift (by decide)
           oNw := by rw [ho]; exact bN.shift (by decide) (by decide)
           pMap := by rw [hpr]; exact (ro_pr hpre).mapped hM.ko
           pNw := by rw [hpr]; exact hpre.pN
           pS := by rw [hpr, hs]; exact hpre.pS.mono (Nat.le_refl _) (by decide)
           pF := by rw [hpr, hF]; exact win_apart hpre hsp (by decide) (by decide) hpre.pW
           oS := by rw [ho, hs]; exact (out_apart hpre hpre.sW).mono (Nat.le_refl _) (by decide)
           oF := by rw [ho, hF]; exact oF
           oP := by rw [ho, hpr]; exact out_apart hpre hpre.pW
           eMap := fun h => by
             rw [hoff, hlen] at h; rw [hel]; exact (ro_el hpre h).mapped hM.ko
           eNw := fun h => by rw [hoff, hlen] at h; rw [hel]; exact hpre.eN o h
           eS := fun h => by rw [hoff, hlen] at h; rw [hel, hs]; exact (hpre.eS o h).mono (Nat.le_refl _) (by decide)
           eF := fun h => by
             rw [hoff, hlen] at h; rw [hel, hF]; exact win_apart hpre hsp (by decide) (by decide) (hpre.eW o h)
           eP := fun h => by rw [hoff, hlen] at h; rw [hel, hpr]; exact hpre.eP o h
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
           rcS := by rw [hs]; exact hpre.rcS.mono (Nat.le_refl _) (by decide)
           rhoAt := (ro_rho hpre).bytes hpre hM.fr hpre.rhoAt KeccakF.rhoBytes_length
           rhoNw := hpre.rhoNw
           rhoF := by rw [hF]; exact win_apart hpre hsp (by decide) (by decide) hpre.rhoW
           rhoS := by rw [hs]; exact hpre.rhoS.mono (Nat.le_refl _) (by decide)
           piAt := (ro_pi hpre).bytes hpre hM.fr hpre.piAt KeccakF.piBytes_length
           piNw := hpre.piNw
           piF := by rw [hF]; exact win_apart hpre hsp (by decide) (by decide) hpre.piW
           piS := by rw [hs]; exact hpre.piS.mono (Nat.le_refl _) (by decide)
           rhoPi := hpre.rhoPi }

/-- The result slot lies in `XC`. -/
theorem out_xc {m : MachineData} (hpre : Pre m) {q : BitVec 64} (h : InRange (B m + BitVec.ofNat 64 8) 24 q) :
    XC m q := by
  obtain ⟨hB, hW, h0, w0⟩ := geo hpre
  have e := out_nat hpre
  refine .inr (.inr (.inl ?_))
  unfold InRange at h ⊢
  rw [BitVec.toNat_sub] at h ⊢
  rw [e] at h
  have := q.isLt
  omega_only [h, e, hW, h0, w0, this]

/-- **Back from `next_scalar`**: in bounds the tag word zero and the model's step; past the end the tag one and the
error word two; its writes in `XC`. -/
theorem nsStep {m d1 d2 : MachineData} (hpre : Pre m) {s : Sponge} {o : Nat} (hM : Mem m s o d1.dmem)
    (hg : X86.word d1.dmem (selfOf m) = 0) (hsi : reg d1 .rsi = selfOf m) (hdi : reg d1 .rdi = B m + BitVec.ofNat 64 8)
    (hsp : rspOf d1 = B m) (hq : NextScalar.Post d1 d2) :
    (o < lenN m → X86.word d2.dmem (B m + BitVec.ofNat 64 8) = 0 ∧
      nextScalar (zOf m) (s, o) = .ok (absorb s (c0 (zOf m) o) (c1 (zOf m) o) 1, o + 1) ∧
      Mem m (absorb s (c0 (zOf m) o) (c1 (zOf m) o) 1) (o + 1) d2.dmem) ∧
    (lenN m ≤ o → X86.word d2.dmem (B m + BitVec.ofNat 64 8) = 1 ∧
      X86.word d2.dmem (B m + BitVec.ofNat 64 8 + BitVec.ofNat 64 8) = 2 ∧ nextScalar (zOf m) (s, o) = .error 2) ∧
    X86.word d2.dmem (selfOf m) = 0 ∧ SameOutside d1.dmem d2.dmem (XC m) ∧ Saved d1 d2 := by
  have hs : NextScalar.tsOf d1 = selfOf m := hsi
  have ho : NextScalar.outOf d1 = B m + BitVec.ofNat 64 8 := hdi
  have hel : NextScalar.elemOf d1 = elemAt (baseOf m) o := by
    unfold NextScalar.elemOf NextScalar.proofOf NextScalar.offOf; rw [hs]; exact elemOf_eq hpre hM
  have hlen : NextScalar.lenOf d1 = lenN m := by
    unfold NextScalar.lenOf NextScalar.proofOf; rw [hs]; exact len_eq hpre hM.fr
  have hoff : (NextScalar.offOf d1).toNat = o := by unfold NextScalar.offOf; rw [hs]; exact off_nat hM
  have hF : NextScalar.F d1 = rspOf d1 - BitVec.ofNat 64 1000 := rfl
  obtain ⟨hok, hex, hgr, hfr, hsv⟩ := hq
  rw [hs, ho, hF] at hfr
  rw [hs] at hgr
  have hX : ∀ q, (InRange (B m + BitVec.ofNat 64 8) 24 q ∨ InRange (selfOf m) 328 q ∨
      InRange (selfOf m + BitVec.ofNat 64 336) 8 q ∨ InRange (rspOf d1 - BitVec.ofNat 64 1000) 1000 q) → XC m q :=
    fun q h => by
      rcases h with h | h | h | h
      · exact out_xc hpre h
      · exact .inl h
      · exact .inr (.inl h)
      · exact win_xc hpre hsp (by decide) (by decide) h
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
    refine ⟨h0, ?_, hM.through hfr hX hsv.2.1 hsg (NextScalar.absorb_len hM.pend _ _ _) hof' (olt_of hlt)⟩
    unfold nextScalar
    simp only [show (zOf m).L = lenN m from rfl, hlt, ↓reduceIte]
  · obtain ⟨h1, h2, -⟩ := hex (by rw [hoff, hlen]; exact hle)
    rw [ho] at h1 h2
    refine ⟨h1, h2, ?_⟩
    unfold nextScalar
    simp only [show (zOf m).L = lenN m from rfl, show ¬o < lenN m by omega, ↓reduceIte]

end

end X86.Pilot.RVKc
