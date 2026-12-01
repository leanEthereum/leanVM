module

public import X86.Pilot.RV2Alloc
public import X86.Pilot.MerklePaths

/-!
# `whir::replay_whir`: `merkle_paths`

`mpPre`, `mpStep`: `Transcript::merkle_paths(out = B + 64, transcript, block_length, queries, leaf_words)` from the
frame's base, at a level's power of two, its queries in their block: the result's tag and error word, the opening
offset advanced on `Ok`, as the model's `merk`.
-/

namespace X86.Pilot.RV2

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit
open X86.Model.Sponge
open X86.Pilot.SpongeModel (spongeOf spongeOf_congr len_pending)
open X86.Pilot.ReplaySc (nin0 nin_sub apart_in)
open X86.Pilot.PushLoopKit (in_split)

@[expose] public section

theorem ap_sub {a b : BitVec 64} {n N : Nat} (h : Apart a n b N) (hnw : NoWrap a n) {o k : Nat} (hk : o + k ≤ n)
    (hk0 : 0 < k := by decide) :
    Apart (a + BitVec.ofNat 64 o) k b N := by
  unfold NoWrap at hnw
  unfold Apart at h ⊢
  rw [toNat_add_ofNat _ _ (by omega)]
  omega

theorem all_range_congr {f g : Nat → Bool} {n : Nat} (h : ∀ j < n, f j = g j) :
    (List.range n).all f = (List.range n).all g := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true, List.mem_range]
  exact ⟨fun H j hj => (h j hj) ▸ H j hj, fun H j hj => (h j hj).symm ▸ H j hj⟩

theorem pow2_all : ∀ d : Fin 64,
    ((BitVec.ofNat 64 (2 ^ d.val) &&& (BitVec.ofNat 64 (2 ^ d.val) - 1)) == 0) = true := by
  decide +kernel

variable [AllocModel] [XHostV]

/-- The opening at offset `oo` as `merkle_paths` reads it at `d1`. -/
theorem mp_vec {m d1 : MachineData} (hpre : Pre m) {s : Sponge} {o oo : Nat} (hM : Mem m s o oo d1.dmem)
    (hsi : reg d1 .rsi = selfOf m) :
    MerklePaths.prfOf d1 = prOf m ∧ (MerklePaths.offOf d1).toNat = oo ∧
      (MerklePaths.ocOf d1).toNat = (wpOf m).oc ∧
      (oo < (wpOf m).oc → MerklePaths.vecOf d1 = (wpOf m).hd oo ∧ MerklePaths.pOf d1 = (wpOf m).pp oo ∧
        MerklePaths.plOf d1 = (wpOf m).pl oo) := by
  have hs : MerklePaths.selfOf d1 = selfOf m := hsi
  have hpr : MerklePaths.prfOf d1 = prOf m := by unfold MerklePaths.prfOf; rw [hs]; exact pr_at hpre hM.fr
  have hoff : (MerklePaths.offOf d1).toNat = oo := by
    unfold MerklePaths.offOf; rw [hs, hM.oow, lt64 hM.oolt]
  have hob : MerklePaths.obOf d1 = (wpOf m).ob := by
    unfold MerklePaths.obOf; rw [hpr]; exact hpre.pr.word hpre hM.fr (o := 32) (by decide)
  have hvec : MerklePaths.vecOf d1 = (wpOf m).hd oo := by unfold MerklePaths.vecOf; rw [hob, hoff]; rfl
  refine ⟨hpr, hoff, ?_, fun ho => ⟨hvec, ?_, ?_⟩⟩
  · unfold MerklePaths.ocOf; rw [hpr, hpre.pr.word hpre hM.fr (o := 40) (by decide)]; rfl
  · unfold MerklePaths.pOf; rw [hvec]; exact (hpre.hd oo ho).word hpre hM.fr (o := 8) (by decide)
  · unfold MerklePaths.plOf; rw [hvec, (hpre.hd oo ho).word hpre hM.fr (o := 16) (by decide)]; rfl

theorem mpPre {m d1 : MachineData} (hpre : Pre m) {s : Sponge} {o oo : Nat} (hM : Mem m s o oo d1.dmem)
    (hdi : reg d1 .rdi = B m + BitVec.ofNat 64 64) (hsi : reg d1 .rsi = selfOf m) (hsp : rspOf d1 = B m)
    (hdx : reg d1 .rdx ≠ 0) {q : BitVec 64} {qs : List (BitVec 64)} (hcx : reg d1 .rcx = q)
    (hr8 : reg d1 .r8 = BitVec.ofNat 64 qs.length) (hq : QB m q qs d1.dmem) (hq0 : 0 < qs.length) :
    MerklePaths.Pre d1 := by
  have hs : MerklePaths.selfOf d1 = selfOf m := hsi
  have ho : MerklePaths.outOf d1 = B m + BitVec.ofNat 64 64 := hdi
  have hqo : MerklePaths.qOf d1 = q := hcx
  obtain ⟨hpr, hoff, hoc, hv⟩ := mp_vec hpre hM hsi
  have hql : MerklePaths.qlOf d1 = qs.length := by
    have hw := hq.nw
    unfold NoWrap at hw
    unfold MerklePaths.qlOf
    rw [show d1.regs.get64 .r8 = _ from hr8, lt64 (n := qs.length) (by omega)]
  have hF : MerklePaths.F d1 = rspOf d1 - BitVec.ofNat 64 24 := rfl
  obtain ⟨fM, fN⟩ := win_map hpre hM.ko hsp (k := 24) (n := 32) (by omega) (by omega)
  obtain ⟨fM0, -⟩ := win_map hpre (Kept.refl _) hsp (k := 24) (n := 32) (by omega) (by omega)
  have h1128 := sp_B hpre hsp
  have e24 := win_e hpre hsp (k := 24) (by omega)
  have hFa : ∀ {a : BitVec 64} {N : Nat}, Apart a N (W m) (stack + 1408) → Apart (MerklePaths.F d1) 32 a N :=
    fun h => by rw [hF]; exact (win_apart hpre hsp (k := 24) (n := 32) (by omega) (by omega) h).symm
  have s328 := ap_sub hpre.sW hpre.sN (o := 328) (k := 24) (by decide)
  have p32 := ap_sub hpre.pr.W hpre.pr.N (o := 32) (k := 16) (by decide)
  have hn0 : 0 < 8 * qs.length := by omega
  obtain ⟨oM0, -⟩ := out_ok hpre (Kept.refl _) (n := 24) (by decide) (by decide)
  have sN := hpre.sN
  have pN := hpre.pr.N
  unfold NoWrap at sN pN
  refine { b0 := hdx
           kLo := by omega
           kMap := by rw [hF]; exact fM
           kNw := by rw [hF]; exact fN
           oMap := by rw [ho]; exact (out_ok hpre hM.ko (n := 24) (by decide) (by decide)).1
           oNw := by rw [ho]; exact (out_ok hpre hM.ko (n := 24) (by decide) (by decide)).2
           sMap := by rw [hs]; exact (hpre.sM.shift (by decide)).of_kept hM.ko
           sNw := by rw [hs]; exact hpre.sN.shift (by decide) (by decide)
           fMap := by rw [hpr]; exact ((hpre.pr.M.of_kept hM.ko).shift (by decide))
           fNw := by rw [hpr]; exact hpre.pr.N.shift (by decide) (by decide)
           qMap := by rw [hqo, hql]; exact hq.map
           qNw := by rw [hqo, hql]; exact hq.nw
           ko := by
             rw [ho, hF]
             unfold Apart
             rw [e24, out_nat hpre]
             have := (geo hpre).2.2.1
             omega
           ks := by rw [hs]; exact hFa s328
           kf := by rw [hpr]; exact hFa p32
           kq := by
             rw [hqo, hql, hF]
             exact (apart_fresh hn0 (by decide) hq.nw hq.fr fM0).symm
           os := by rw [ho, hs]; exact out_apart hpre s328 (by decide)
           of := by rw [ho, hpr]; exact out_apart hpre p32 (by decide)
           oq := by rw [ho, hqo, hql]; exact (apart_fresh hn0 (by decide) hq.nw hq.fr oM0).symm
           sf := by
             rw [hs, hpr]
             have a := hpre.pr.S
             unfold Apart at a ⊢
             rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]
             omega
           sq := by
             rw [hs, hqo, hql]
             exact (apart_fresh hn0 (by decide) hq.nw hq.fr (hpre.sM.shift (by decide))).symm
           vec := fun hin => ?_ }
  have hoo : oo < (wpOf m).oc := by
    unfold MerklePaths.inr at hin; rw [hoff, hoc] at hin; exact of_decide_eq_true hin
  obtain ⟨hvec, hp, hpl⟩ := hv hoo
  have hd := hpre.hd oo hoo
  have hpp := hpre.pp oo hoo
  have hdN := hd.N
  unfold NoWrap at hdN
  refine ⟨by rw [hvec]; exact hd.mapped hM.ko, by rw [hvec]; exact hd.N, by rw [hp, hpl]; exact hpp.mapped hM.ko,
    by rw [hp, hpl]; exact hpp.N, by rw [hvec]; exact hFa hd.W, ?_, ?_, by rw [hp, hpl]; exact hFa hpp.W,
    by rw [ho, hp, hpl]; exact out_apart hpre hpp.W (by decide), ?_, ?_⟩
  · rw [hs, hvec]; exact (ap_sub hd.S.symm hpre.sN (o := 328) (k := 24) (by decide))
  · rw [hpr, hvec]; exact (ap_sub (hpre.hdP oo hoo).symm hpre.pr.N (o := 32) (k := 16) (by decide))
  · rw [hs, hp, hpl]; exact (ap_sub hpp.S.symm hpre.sN (o := 328) (k := 24) (by decide))
  · rw [hqo, hql, hp, hpl]
    by_cases h0 : (wpOf m).pl oo = 0
    · rw [h0]
      rcases hpre.ppE oo hoo h0 with he | hm1
      · rw [he]
        unfold Apart
        right
        have := hq.al
        have : q ≠ 0 := hq.nz
        have : q.toNat ≠ 0 := fun h => this (BitVec.eq_of_toNat_eq h)
        show 8 % 2 ^ 64 + 56 * 0 ≤ q.toNat
        omega
      · have a := apart_fresh hn0 (by decide) hq.nw hq.fr hm1
        unfold Apart at a ⊢
        omega
    · exact apart_fresh hn0 (by omega) hq.nw hq.fr hpp.M

end

end X86.Pilot.RV2
