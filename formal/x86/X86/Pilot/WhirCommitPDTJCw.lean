module

public import X86.Pilot.WhirCommitPDTJAt2

/-!
# `top_layers`' codeword on the join

`cw_join`: if every task's runs hold `layers`' output (`TJF.res`) over the codeword `cw0` at the dispatch, the
codeword is `cwT`: word `w` lies in run `(b n_runs + u) 2^g + s` (`TNum.cover`), task `b n_runs + u`'s slab `s`, and
`cwT_col` reads it as `layers`' column with `self.twiddle = twP` (`twv_eq`).
-/

namespace X86.Pilot.WhirCommit

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.DispatchKit X86.Pilot.NC26Fam

@[expose] public section

section
variable [XHostV] [AllocModel]

/-- **The codeword `cwT`** on the join. -/
theorem cw_join {SX : Nat} {m d : MachineData} {d' : DataMem} {p q : BitVec 64} (hpre : Pre SX m)
    (hb : TB SX m p q d) (hcw : CwP m p d.dmem (argsOf m).cw0) (hac : Ac m d p q)
    (hres : ∀ t < nOf d, ∀ j < csA d, ∀ w < rlA d (csA d * t),
      word d' (rpA d (csA d * t + j) + BitVec.ofNat 64 (8 * w)) = outA d t j w) :
    CwP m p d' (argsOf m).cwT := by
  have cn := cwN hpre
  have tn := tnum hpre hb.sl
  have hn1 := tn.nr1
  have hpn := hb.cb.db.nw
  unfold NoWrap at hpn
  intro i hi
  obtain ⟨b, u, s, w, hbb, hu, hs, hw, rfl⟩ := tn.cover hi
  obtain ⟨wd1, wd2, wd3, -⟩ := tn.word_dec (b := b) hu hs hw
  have ht : b * (argsOf m).nr + u < nOf d := by
    rw [hac.n, ← tn.nb]
    have : (b + 1) * (argsOf m).nr ≤ (argsOf m).nb * (argsOf m).nr := Nat.mul_le_mul_right _ hbb
    rw [Nat.succ_mul] at this
    omega
  obtain ⟨dv, md⟩ := divmod (x := b) hu
  have hrc : ∀ k < 2 ^ (argsOf m).tg, 2 ^ (argsOf m).tg * (b * (argsOf m).nr + u) + k < (argsOf m).rc := by
    intro k hk
    have := TJF.task_lt (m := d) ht (j := k) (by rw [hac.cs]; exact hk)
    rwa [hac.cs, hac.n, Nat.mul_left_comm, ← Nat.mul_assoc, ← tn.rc] at this
  have hoff : ∀ k < 2 ^ (argsOf m).tg, (argsOf m).rOff (2 ^ (argsOf m).tg * (b * (argsOf m).nr + u) + k) =
      b * (argsOf m).blk + k * (argsOf m).slab + u * (argsOf m).run := fun k hk => by
    rw [(tn.run_task hk).1, dv, md]
  have hlen : (argsOf m).rLen (2 ^ (argsOf m).tg * (b * (argsOf m).nr + u)) =
      min ((u + 1) * (argsOf m).run) (argsOf m).slab - u * (argsOf m).run := by
    rw [← Nat.add_zero (2 ^ (argsOf m).tg * _), (tn.run_task (Nat.two_pow_pos _)).2, md]
  have hcl : (b + 1) * (argsOf m).blk ≤ (argsOf m).cwLen := by
    rw [← tn.cl, Nat.mul_comm (argsOf m).blk, ← tn.nb]; exact Nat.mul_le_mul_right _ hbb
  rw [Nat.succ_mul] at hcl
  have hidx : ∀ k < 2 ^ (argsOf m).tg, p + BitVec.ofNat 64 (8 * (argsOf m).rOff
      (2 ^ (argsOf m).tg * (b * (argsOf m).nr + u) + k)) + BitVec.ofNat 64 (8 * w) =
      p + BitVec.ofNat 64 (8 * (b * (argsOf m).blk + (k * (argsOf m).slab + (u * (argsOf m).run + w)))) :=
    fun k hk => by rw [hoff k hk, add_add]; congr 2; omega
  have h := hres _ ht s (by rw [hac.cs]; exact hs) w (by
    rw [hac.cs, hac.rl _ (by have := hrc 0 (Nat.two_pow_pos _); omega), hlen]; exact hw)
  rw [hac.cs, hac.rp _ (hrc s hs), hidx s hs] at h
  rw [h]
  unfold outA
  rw [hac.self, hac.gA, hac.lay, hac.nr, hac.cs, dv]
  have hsp := tn.sp
  have hg7 := tn.g7
  rw [NC26.preP_tw (tw' := fun L x => twP (argsOf m).ld L x) _ fun j hj x => by
    have hj' : (argsOf m).lir + j < (argsOf m).ld := by unfold Args.tg at hj; omega
    refine twv_eq (by rw [add_add]; exact hb.mf.dm) (by have := cn.ld; omega) hj' ?_ x
    rw [add_add]
    exact hb.mf.rows _ (by omega)]
  rw [Lay.colF_congr _ _ (fun k => (argsOf m).cw0 (b * (argsOf m).blk + (k * (argsOf m).slab +
      (u * (argsOf m).run + w)))) (2 ^ (argsOf m).tg) (fun x hx => (Lay.preP_mem _ (Nat.le_refl _) x hx).2)
      (fun k hk => by
        rw [hac.rp _ (hrc k hk), hidx k hk]
        have : k * (argsOf m).slab + (u * (argsOf m).run + w) < (argsOf m).blk := by
          have h1 : (k + 1) * (argsOf m).slab ≤ (argsOf m).slab * 2 ^ (argsOf m).tg := by
            rw [Nat.mul_comm (argsOf m).slab]; exact Nat.mul_le_mul_right _ hk
          rw [Nat.succ_mul] at h1
          have := tn.blk
          omega
        exact hcw _ (by omega)) s hs]
  exact (cwT_col (argsOf m) (Nat.le_of_lt hb.sl) hsp.2 (by unfold Args.tg at hg7; omega) b hs wd1).symm

end

end

end X86.Pilot.WhirCommit
