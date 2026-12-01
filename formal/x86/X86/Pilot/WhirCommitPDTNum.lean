module

public import X86.Pilot.WhirCommitPDTDefs

/-!
# `commit_words`: `top_layers`' numbers

`TNum`: with `split > log_inv_rate`, the codeword at least `CHUNK` words, `1 <= g <= 7`, `run = 2^(14 - g)`, the slab
`blk / 2^g`, `2^log_inv_rate` blocks, `n_runs = ceil(slab / run)`, the runs `2^log_inv_rate 2^g n_runs <= len`.
-/

namespace X86.Pilot.WhirCommit

open X86 X86.Sym X86.Alloc X86.AllocModel

@[expose] public section

/-- `top_layers`' numbers. -/
structure TNum (a : Args) : Prop where
  big : 16384 ≤ a.cwLen
  sp : a.split ≤ 7 ∧ a.split ≤ a.ld
  g1 : 1 ≤ a.tg
  g7 : a.tg ≤ 7
  run : a.run = 2 ^ (14 - a.tg)
  sl0 : 0 < a.slab
  blk : a.slab * 2 ^ a.tg = a.blk
  cl : a.blk * 2 ^ a.lir = a.cwLen
  nb : a.nb = 2 ^ a.lir
  cs : a.cwLen / a.slab = 2 ^ a.lir * 2 ^ a.tg
  nr1 : 1 ≤ a.nr
  nrHi : a.slab ≤ a.nr * a.run
  nrLo : a.nr * a.run < a.slab + a.run
  nrS : a.nr ≤ a.slab
  rc : a.rc = 2 ^ a.lir * 2 ^ a.tg * a.nr
  rcl : a.rc ≤ a.cwLen

section
variable [XHostV] [AllocModel]

theorem tnum {SX : Nat} {m : MachineData} (hpre : Pre SX m) (hs : (argsOf m).lir < (argsOf m).split) :
    TNum (argsOf m) := by
  have cn := cwN hpre
  have hrw := hpre.rw0
  have hll := hpre.lirl
  have hbig : 16384 ≤ (argsOf m).cwLen := by
    unfold Args.split at hs; split at hs <;> omega
  have hsp : (argsOf m).split = min 7 (argsOf m).ld := by
    unfold Args.split at hs ⊢
    simp only [show ¬(argsOf m).cwLen < 16384 by omega, ↓reduceIte] at hs ⊢
    omega
  have hsp7 : (argsOf m).split ≤ 7 ∧ (argsOf m).split ≤ (argsOf m).ld := by rw [hsp]; omega
  have g1 : 1 ≤ (argsOf m).tg := by unfold Args.tg; omega
  have g7 : (argsOf m).tg ≤ 7 := by unfold Args.tg; omega
  have hrun : (argsOf m).run = 2 ^ (14 - (argsOf m).tg) := by
    unfold Args.run
    have e : 16384 / 2 ^ (argsOf m).tg = 2 ^ (14 - (argsOf m).tg) := by
      rw [show (16384 : Nat) = 2 ^ 14 from rfl, Nat.pow_div (by omega) (by decide)]
    rw [e]
    have : 2 ^ 7 ≤ 2 ^ (14 - (argsOf m).tg) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hsl0 : 0 < (argsOf m).slab := by unfold Args.slab; exact Nat.mul_pos hrw (Nat.two_pow_pos _)
  have hblk : (argsOf m).slab * 2 ^ (argsOf m).tg = (argsOf m).blk := by
    unfold Args.slab Args.blk Args.tg
    rw [Nat.mul_assoc, ← Nat.pow_add]; congr 2; omega
  have hcl : (argsOf m).blk * 2 ^ (argsOf m).lir = (argsOf m).cwLen := by
    unfold Args.blk; rw [cn.cl, Nat.mul_assoc, ← Nat.pow_add]; congr 2; omega
  have hb0 : 0 < (argsOf m).blk := by rw [← hblk]; exact Nat.mul_pos hsl0 (Nat.two_pow_pos _)
  have hnb : (argsOf m).nb = 2 ^ (argsOf m).lir := by
    unfold Args.nb; rw [← hcl, Nat.mul_div_cancel_left _ hb0]
  have hcs : (argsOf m).cwLen / (argsOf m).slab = 2 ^ (argsOf m).lir * 2 ^ (argsOf m).tg := by
    rw [← hcl, ← hblk, Nat.mul_assoc, Nat.mul_div_cancel_left _ hsl0, Nat.mul_comm]
  have hr0 : 0 < (argsOf m).run := by rw [hrun]; exact Nat.two_pow_pos _
  have hdm := Nat.div_add_mod ((argsOf m).slab + (argsOf m).run - 1) (argsOf m).run
  have hml := Nat.mod_lt ((argsOf m).slab + (argsOf m).run - 1) hr0
  have hnr : (argsOf m).nr = ((argsOf m).slab + (argsOf m).run - 1) / (argsOf m).run := rfl
  rw [← hnr, Nat.mul_comm] at hdm
  have hhi : (argsOf m).slab ≤ (argsOf m).nr * (argsOf m).run := by omega
  have hlo : (argsOf m).nr * (argsOf m).run < (argsOf m).slab + (argsOf m).run := by omega
  have hnrS : (argsOf m).nr ≤ (argsOf m).slab := by
    rw [hnr]
    refine Nat.div_le_of_le_mul ?_
    have h1 : 1 * ((argsOf m).run - 1) ≤ (argsOf m).slab * ((argsOf m).run - 1) := Nat.mul_le_mul_right _ hsl0
    have h2 : (argsOf m).slab * ((argsOf m).run - 1) + (argsOf m).slab = (argsOf m).slab * (argsOf m).run := by
      rw [← Nat.mul_succ]; congr 1; omega
    have h3 : (argsOf m).run * (argsOf m).slab = (argsOf m).slab * (argsOf m).run := Nat.mul_comm _ _
    omega
  have hnr1 : 1 ≤ (argsOf m).nr := by
    refine Classical.byContradiction fun hc => ?_
    have h0 : (argsOf m).nr = 0 := by omega
    rw [h0, Nat.zero_mul] at hhi
    omega
  have hrc : (argsOf m).rc = 2 ^ (argsOf m).lir * 2 ^ (argsOf m).tg * (argsOf m).nr := by
    unfold Args.rc; rw [hcs]
  have hrcl : (argsOf m).rc ≤ (argsOf m).cwLen := by
    rw [hrc, ← hcl, ← hblk]
    have := Nat.mul_le_mul_left (2 ^ (argsOf m).lir * 2 ^ (argsOf m).tg) hnrS
    calc 2 ^ (argsOf m).lir * 2 ^ (argsOf m).tg * (argsOf m).nr
        ≤ 2 ^ (argsOf m).lir * 2 ^ (argsOf m).tg * (argsOf m).slab := this
      _ = (argsOf m).slab * 2 ^ (argsOf m).tg * 2 ^ (argsOf m).lir := by
        rw [Nat.mul_comm, Nat.mul_comm (2 ^ (argsOf m).lir), ← Nat.mul_assoc]
  exact ⟨hbig, hsp7, g1, g7, hrun, hsl0, hblk, hcl, hnb, hcs, hnr1, hhi, hlo, hnrS, hrc, hrcl⟩

omit [XHostV] [AllocModel] in
/-- Block `b`'s runs end within the runs. -/
theorem TNum.lenE {a : Args} (tn : TNum a) {b : Nat} (hb : b < a.nb) : (b + 1) * a.nr * 2 ^ a.tg ≤ a.rc := by
  rw [tn.rc, ← tn.nb, Nat.mul_right_comm a.nb]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hb)

omit [XHostV] [AllocModel] in
/-- Slab `s` of run `u` of block `b` lies within the runs. -/
theorem TNum.lenB {a : Args} (tn : TNum a) {b u s : Nat} (hb : b < a.nb) (hu : u < a.nr) (hs : s ≤ 2 ^ a.tg) :
    (b * a.nr + u) * 2 ^ a.tg + s ≤ a.rc := by
  have h1 : (b * a.nr + u + 1) * 2 ^ a.tg ≤ (b + 1) * a.nr * 2 ^ a.tg := by
    refine Nat.mul_le_mul_right _ ?_
    rw [Nat.succ_mul]; omega
  have h2 := tn.lenE hb
  have h3 : (b * a.nr + u + 1) * 2 ^ a.tg = (b * a.nr + u) * 2 ^ a.tg + 2 ^ a.tg := Nat.succ_mul _ _
  omega

end

end

end X86.Pilot.WhirCommit
