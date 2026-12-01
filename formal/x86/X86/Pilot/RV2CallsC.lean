module

public import X86.Pilot.RV2Mid1
public import X86.Pilot.WsqModel

/-!
# `whir::replay_whir`: `sample_queries`, and a callee that allocates

`sqPre`, `sqStep`: `sample_queries(out = B + 64, transcript, block_length, count)` from the frame's base, its result's
words and its fresh block. `after_alloc`: what a point keeps through a walk writing the frame and a callee writing in
`XT`, a block fresh at its call and the registry entry it adds.
-/

namespace X86.Pilot.RV2

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit
open X86.Model.Sponge
open X86.Pilot.SpongeModel (spongeOf len_pending)
open X86.Pilot.KeccakF (rcL rhoL piL rcBytes rhoBytes piBytes tbl)
open X86.Pilot.ReplaySc (nin0 nin_sub apart_in)
open X86.Pilot.PushLoopKit (in_split)

@[expose] public section

theorem go_pend {bl d cnt : Nat} : ∀ (f : Nat) (s : Sponge) (acc : List (BitVec 64)), s.pending.length ≤ 4 →
    (WsqModel.go bl d cnt f s acc).2.pending.length ≤ 4
  | 0, _, _, h => h
  | f + 1, s, acc, h => by
    unfold WsqModel.go
    split
    · exact go_pend f _ _ (Nat.le_trans (sample_len _) h)
    · exact h

variable [AllocModel] [XHostV]

/-- The frame apart from the registry. -/
theorem B_G {m : MachineData} (hpre : Pre m) : Apart (B m) 280 base size := by
  obtain ⟨hB, hW, h0, w0⟩ := geo hpre
  exact (apart_in (wG hpre.stk).symm (by rw [hB, hW]; omega_only [h0, w0]) (by rw [hB, hW]; omega_only [h0, w0])).symm

/-! ## `sample_queries` -/

theorem sqPre {m d1 : MachineData} (hpre : Pre m) {s : Sponge} {o oo : Nat} (hM : Mem m s o oo d1.dmem)
    (hdi : reg d1 .rdi = B m + BitVec.ofNat 64 64) (hsi : reg d1 .rsi = selfOf m) (hsp : rspOf d1 = B m)
    (hdf : d1.df = false) (hbl : 2 ≤ WsqModel.blOf d1) (hc : WsqModel.cntOf d1 ≤ 2 ^ 20) : WsqModel.Pre d1 := by
  have hs : WsqModel.selfOf d1 = selfOf m := hsi
  have ho : WsqModel.outOf d1 = B m + BitVec.ofNat 64 64 := hdi
  have hW : MallocKit.W 1080 d1 = rspOf d1 - BitVec.ofNat 64 (stack + 1080) := rfl
  obtain ⟨gM, gN⟩ := win_map hpre hM.ko hsp (k := stack + 1080) (n := stack + 1088) (by omega) (by omega)
  have h1128 := sp_B hpre hsp
  have hwin : ∀ {a : BitVec 64} {N : Nat}, Apart a N (W m) (stack + 1408) →
      Apart a N (MallocKit.W 1080 d1) (stack + 1088) :=
    fun h => by rw [hW]; exact win_apart hpre hsp (by omega) (by omega) h
  have e := win_e hpre hsp (k := stack + 1080) (by omega)
  refine { stk := ⟨by omega, gM.mono (by omega), gN.mono (by omega), ((hwin (wG hpre.stk).symm).symm).mono
             (by omega) (Nat.le_refl _), hdf⟩
           al := al_B hpre hsp
           bl2 := hbl
           c8 := by omega
           n4 := by rw [hs, ← len_pending, hM.sp]; exact hM.pend
           oMap := by rw [ho]; exact (out_ok hpre hM.ko (n := 24) (by decide) (by decide)).1
           oNw := by rw [ho]; exact (out_ok hpre hM.ko (n := 24) (by decide) (by decide)).2
           oW := by
             rw [ho, hW]
             unfold Apart
             rw [out_nat hpre, e]
             have := (geo hpre).2.2.1
             omega
           oG := by rw [ho]; exact out_apart hpre (wG hpre.stk).symm (by decide)
           sMap := by rw [hs]; exact (hpre.sM.mono (by decide)).of_kept hM.ko
           sNw := by rw [hs]; exact hpre.sN.mono (by decide)
           sW := by rw [hs]; exact hwin (hpre.sW.mono (by decide) (Nat.le_refl _))
           sG := by rw [hs]; exact hpre.sG.mono (by decide) (Nat.le_refl _)
           sO := by rw [hs, ho]; exact (out_apart hpre (hpre.sW.mono (by decide) (Nat.le_refl _)) (by decide)).symm
           rcAt := hpre.rc.bytes hpre hM.fr hpre.rcAt KeccakF.rcBytes_length
           rcNw := hpre.rc.N
           rcLo := hpre.rcLo
           rcW := hwin hpre.rc.W
           rcG := hpre.rc.G
           rcS := by rw [hs]; exact hpre.rc.S.mono (Nat.le_refl _) (by decide)
           rhoAt := hpre.rho.bytes hpre hM.fr hpre.rhoAt KeccakF.rhoBytes_length
           rhoNw := hpre.rho.N
           rhoW := hwin hpre.rho.W
           rhoG := hpre.rho.G
           rhoS := by rw [hs]; exact hpre.rho.S.mono (Nat.le_refl _) (by decide)
           piAt := hpre.pi.bytes hpre hM.fr hpre.piAt KeccakF.piBytes_length
           piNw := hpre.pi.N
           piW := hwin hpre.pi.W
           piG := hpre.pi.G
           piS := by rw [hs]; exact hpre.pi.S.mono (Nat.le_refl _) (by decide)
           rhoPi := hpre.rhoPi }

/-- **Back from `sample_queries`** at a power of two and a nonzero count: the result's words, its fresh block holding
the model's queries, the sponge after, the offsets kept; its writes in `XT`, the block and the registry. -/
theorem sqStep {m d1 d2 : MachineData} (hpre : Pre m) {s : Sponge} {o oo : Nat} (hM : Mem m s o oo d1.dmem)
    (hdi : reg d1 .rdi = B m + BitVec.ofNat 64 64) (hsi : reg d1 .rsi = selfOf m) (hsp : rspOf d1 = B m)
    {dd cnt : Nat} (hbl : WsqModel.blOf d1 = 2 ^ dd) (hc : WsqModel.cntOf d1 = cnt) (hc0 : cnt ≠ 0)
    (hq : WsqModel.Post d1 d2) :
    X86.word d2.dmem (B m + BitVec.ofNat 64 64) = BitVec.ofNat 64 cnt ∧
    X86.word d2.dmem (B m + BitVec.ofNat 64 80) = BitVec.ofNat 64 cnt ∧
    (WsqModel.queries (2 ^ dd) dd cnt s).1.length = cnt ∧ X86.word d2.dmem (B m + BitVec.ofNat 64 72) ≠ 0 ∧
    (X86.word d2.dmem (B m + BitVec.ofNat 64 72)).toNat % 8 = 0 ∧
    Fresh d1.dmem d2.dmem (X86.word d2.dmem (B m + BitVec.ofNat 64 72)) (8 * cnt) ∧
    Adds d1.dmem d2.dmem (X86.word d2.dmem (B m + BitVec.ofNat 64 72)) (8 * cnt) ∧
    (∀ t < cnt, X86.word d2.dmem (X86.word d2.dmem (B m + BitVec.ofNat 64 72) + BitVec.ofNat 64 (8 * t)) =
      (WsqModel.queries (2 ^ dd) dd cnt s).1.getD t 0) ∧
    spongeOf d2.dmem (selfOf m) = (WsqModel.queries (2 ^ dd) dd cnt s).2 ∧
    X86.word d2.dmem (selfOf m + BitVec.ofNat 64 336) = X86.word d1.dmem (selfOf m + BitVec.ofNat 64 336) ∧
    X86.word d2.dmem (selfOf m + BitVec.ofNat 64 344) = X86.word d1.dmem (selfOf m + BitVec.ofNat 64 344) ∧
    SameOutside d1.dmem d2.dmem (fun a => XT m a ∨
      InRange (X86.word d2.dmem (B m + BitVec.ofNat 64 72)) (8 * cnt) a ∨ InRange base size a) ∧ Saved d1 d2 := by
  have hs : WsqModel.selfOf d1 = selfOf m := hsi
  have ho : WsqModel.outOf d1 = B m + BitVec.ofNat 64 64 := hdi
  obtain ⟨-, hpow, hfr, hsv⟩ := hq
  obtain ⟨h0, h16, hlen, -, hnz, hsp'⟩ := hpow dd hbl
  have hres : WsqModel.res d1 dd = WsqModel.queries (2 ^ dd) dd cnt s := by
    unfold WsqModel.res; rw [hbl, hc, hs, hM.sp]
  have hrcx : reg d1 .rcx = BitVec.ofNat 64 cnt := by rw [← hc]; exact word_ofNat_toNat _
  have hcl : cnt < 2 ^ 64 := hc ▸ (reg d1 .rcx).isLt
  have hblk : WsqModel.blk d1 d2 = X86.word d2.dmem (B m + BitVec.ofNat 64 72) := by
    unfold WsqModel.blk; rw [ho, BitVec.add_assoc, ← BitVec.ofNat_add]
  obtain ⟨hq0, hal, hfresh, hadds, hvals⟩ := hnz (by rw [hc]; exact hc0)
  rw [hblk, hc] at hfresh hadds
  rw [hblk] at hq0 hal
  rw [hres] at hlen hsp' hvals
  rw [hc] at hlen hvals
  rw [hs] at hsp'
  rw [hblk] at hvals
  have hX : ∀ a, WsqModel.Wr d1 (WsqModel.blk d1 d2) a → XT m a ∨
      InRange (X86.word d2.dmem (B m + BitVec.ofNat 64 72)) (8 * cnt) a ∨ InRange base size a := fun a h => by
    unfold WsqModel.Wr at h
    rw [hblk, ho, hs] at h
    unfold WsqModel.cntOf at h
    rw [hrcx, lt64 hcl] at h
    rcases h with h | h | h | h | h
    · exact .inl (out_xt (by decide) h)
    · exact .inl (.inl h)
    · exact .inr (.inl h)
    · exact .inr (.inr h)
    · exact .inl (win_xt hpre hsp (k := stack + 1080) (n := stack + 1080) (by omega) (by omega) h)
  have s0 := hpre.sN
  unfold NoWrap at s0
  have hoff : ∀ j, 336 ≤ j → j ≤ 344 → X86.word d2.dmem (selfOf m + BitVec.ofNat 64 j) =
      X86.word d1.dmem (selfOf m + BitVec.ofNat 64 j) := fun j hj1 hj2 => hfr.word fun i hi hW => by
    have e : selfOf m + BitVec.ofNat 64 j + BitVec.ofNat 64 i = selfOf m + BitVec.ofNat 64 (j + i) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [e] at hW
    unfold WsqModel.Wr at hW
    rw [hblk, ho, hs] at hW
    unfold WsqModel.cntOf at hW
    rw [hrcx, lt64 hcl] at hW
    rcases hW with h | h | h | h | h
    · exact st_self hpre (i := j + i) (by omega) (xt_st hpre (.inr (by unfold InRange at *; omega)))
    · rw [inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)] at h
      omega
    · obtain ⟨t, ht, he⟩ := in_split h
      have h1 := hM.ko _ (hpre.sM (j + i) (by omega))
      rw [he, hfresh.2.1 t ht] at h1
      exact absurd h1 (by decide)
    · exact st_self hpre (i := j + i) (by omega) (.inr h)
    · exact st_self hpre (i := j + i) (by omega)
        (.inl (by have := win_in hpre hsp (k := stack + 1080) (n := stack + 1080) (by omega) (by omega) h
                  unfold InRange at *; omega))
  have h0' : X86.word d2.dmem (B m + BitVec.ofNat 64 64) = BitVec.ofNat 64 cnt := by rw [← ho, h0, hrcx]
  have h16' : X86.word d2.dmem (B m + BitVec.ofNat 64 80) = BitVec.ofNat 64 cnt := by
    rw [show B m + BitVec.ofNat 64 80 = WsqModel.outOf d1 + BitVec.ofNat 64 16 by
      rw [ho, BitVec.add_assoc, ← BitVec.ofNat_add], h16, hrcx]
  exact ⟨h0', h16', hlen, hq0, hal, hfresh, hadds, hvals, hsp', hoff 336 (by omega) (by omega),
    hoff 344 (by omega) (by omega), hfr.mono hX, hsv⟩

end

end X86.Pilot.RV2
