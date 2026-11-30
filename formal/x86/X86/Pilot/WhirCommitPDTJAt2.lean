module

public import X86.Pilot.WhirCommitPDTJAt
public import X86.Pilot.WhirCommitPDMTB2

/-!
# `top_layers`' dispatch entry: `TJF.At`

`at392`: at the dispatch of `New_call_26`, with `TB`, the runs (`RunsAt`), `butterfly`'s table and the closure's words
at `G + 336` (`self = G + 112`, `&layer = G + 312`, `&n_runs = G + 320`, the runs `q`, `2^g`, their count), the
family's entry facts `TJF.At` with the codeword's `8 len` bytes at `p` as the block.
-/

namespace X86.Pilot.WhirCommit

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.DispatchKit X86.Pilot.NC26Fam

@[expose] public section

section
variable [XHost] [AllocModel]

/-- The family's accessors at the dispatch. -/
structure Ac (m d : MachineData) (p q : BitVec 64) : Prop where
  self : selfA d = G m + BitVec.ofNat 64 112
  lay : NC26Fam.layN d = (argsOf m).lir
  nr : nrN d = (argsOf m).nr
  cs : csA d = 2 ^ (argsOf m).tg
  gA : gA d = (argsOf m).tg
  n : nOf d = 2 ^ (argsOf m).lir * (argsOf m).nr
  rp : ∀ k < (argsOf m).rc, rpA d k = p + BitVec.ofNat 64 (8 * (argsOf m).rOff k)
  rl : ∀ k < (argsOf m).rc, rlA d k = (argsOf m).rLen k
  la : layA d = G m + BitVec.ofNat 64 312
  na : nrA d = G m + BitVec.ofNat 64 320
  rs : rsA d = q
  tot : totA d = (argsOf m).rc

/-- **`TJF.At` at the dispatch**, and the accessors. -/
theorem at392 {SX : Nat} {m d : MachineData} {p q : BitVec 64} (hpre : Pre SX m) (hSX : 296 ≤ SX)
    (hb : TB SX m p q d) (hruns : RunsAt (argsOf m) p q (argsOf m).rc d.dmem) (hbf : Bfly SX m)
    (hl : 0 < (argsOf m).lir) (hdt : dataOf d = G m + BitVec.ofNat 64 336)
    (h0 : fw m d.dmem 336 = G m + BitVec.ofNat 64 112) (h8 : fw m d.dmem 344 = G m + BitVec.ofNat 64 312)
    (h16 : fw m d.dmem 352 = G m + BitVec.ofNat 64 320) (h24 : fw m d.dmem 360 = q)
    (h32 : fw m d.dmem 368 = BitVec.ofNat 64 (2 ^ (argsOf m).tg))
    (h40 : fw m d.dmem 376 = BitVec.ofNat 64 (argsOf m).rc) (hn : nOf d = (argsOf m).rc / 2 ^ (argsOf m).tg) :
    TJF.At d p (8 * (argsOf m).cwLen) ∧ Ac m d p q := by
  have g := geo hpre (by omega)
  have cn := cwN hpre
  have tn := tnum hpre hb.sl
  have hk := hb.fx.cf.kept
  obtain ⟨hBm, hBn⟩ := frame_ok hpre (by omega) hk
  have hBn' := hBn
  unfold NoWrap at hBn'
  have hit := cn.it
  have hcb := cn.cb
  have hdb := hb.cb.db
  have hob := blk_out hpre hdb (by have := cn.c0; omega)
  have hpn := hdb.nw
  unfold NoWrap at hpn
  have hpg := hdb.rg
  unfold Apart at hpg
  have hwG := g.wG
  -- the closure's words
  have cw : ∀ o, word d.dmem (ca d o) = fw m d.dmem (336 + o) := fun o => by
    show word d.dmem (dataOf d + _) = _
    rw [hdt, add_add]; rfl
  have hself : selfA d = G m + BitVec.ofNat 64 112 := by
    unfold selfA; rw [hdt]; exact h0
  have hlay : layA d = G m + BitVec.ofNat 64 312 := by unfold layA; rw [cw]; exact h8
  have hnrA : nrA d = G m + BitVec.ofNat 64 320 := by unfold nrA; rw [cw]; exact h16
  have hrs : rsA d = q := by unfold rsA; rw [cw]; exact h24
  have htt := hb.tt
  have hcs : csA d = 2 ^ (argsOf m).tg := by
    unfold csA; rw [cw, h32, tnl (by have := Nat.pow_le_pow_right (n := 2) (by decide) tn.g7; omega)]
  have htot : totA d = (argsOf m).rc := by
    unfold totA; rw [cw, h40, tnl (by have := tn.rcl; omega)]
  have w312 : fw m d.dmem 312 = BitVec.ofNat 64 (argsOf m).lir := by
    rw [fwB]; exact htt (328, BitVec.ofNat 64 (argsOf m).lir) (by simp [tT, tT0])
  have w320 : fw m d.dmem 320 = BitVec.ofNat 64 (argsOf m).nr := by
    rw [fwB]; exact htt (336, BitVec.ofNat 64 (argsOf m).nr) (by simp [tT, tT0])
  have hnrl : (argsOf m).nr ≤ (argsOf m).rc := by
    rw [tn.rc]; exact Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _))
  have hrcl := tn.rcl
  have hlayN : NC26Fam.layN d = (argsOf m).lir := by
    unfold NC26Fam.layN
    rw [hlay, show word d.dmem (G m + BitVec.ofNat 64 312) = fw m d.dmem 312 from rfl, w312,
      tnl (by have := cn.lir; omega)]
  have hnrN : nrN d = (argsOf m).nr := by
    unfold nrN
    rw [hnrA, show word d.dmem (G m + BitVec.ofNat 64 320) = fw m d.dmem 320 from rfl, w320, tnl (by omega)]
  have hgA : gA d = (argsOf m).tg := by unfold gA; rw [hcs, Nat.log2_two_pow]
  have hrc := tn.rc
  have hnN : nOf d = 2 ^ (argsOf m).lir * (argsOf m).nr := by
    rw [hn, hrc, Nat.mul_right_comm, Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
  have hcN : csA d * nOf d = (argsOf m).rc := by
    rw [hcs, hnN, hrc, Nat.mul_right_comm, Nat.mul_comm (2 ^ (argsOf m).tg)]
  have hrp : ∀ k < (argsOf m).rc, rpA d k = p + BitVec.ofNat 64 (8 * (argsOf m).rOff k) := fun k hk => by
    unfold rpA; rw [hrs]; exact (hruns k hk).1
  have hrl : ∀ k < (argsOf m).rc, rlA d k = (argsOf m).rLen k := fun k hk => by
    unfold rlA; rw [hrs, (hruns k hk).2, tnl (by have := tn.run_end hk; omega)]
  -- frame ranges
  have frA : ∀ o n, o + n ≤ 1152 → 0 < n → TJF.RdA d.dmem (G m + BitVec.ofNat 64 o) n p (8 * (argsOf m).cwLen) :=
    fun o n h1 h2 => by
      rw [G_off]
      obtain ⟨hmp, hnw⟩ := frame_part hBm hBn (Kept.refl _) (o := o + 16) (n := n) (by omega) h2
      have e := frame_nat hBn (o := o + 16) (by omega)
      refine ⟨hmp, hnw, ?_, ?_⟩ <;> unfold Apart <;> rw [e]
      · omega_only [hwG, g.hB, g.hW, g.sp, g.w0, h1, hSX]
      · omega_only [hob, g.hB, g.hW, g.sp, g.w0, h1, hit, hSX]
  -- the runs
  have runT : ∀ k < (argsOf m).rc, ∃ t j, j < 2 ^ (argsOf m).tg ∧ k = 2 ^ (argsOf m).tg * t + j := fun k _ =>
    ⟨k / 2 ^ (argsOf m).tg, k % 2 ^ (argsOf m).tg, Nat.mod_lt _ (Nat.two_pow_pos _), (Nat.div_add_mod _ _).symm⟩
  have rl0 : ∀ k < (argsOf m).rc, 0 < (argsOf m).rLen k := fun k hk => by
    obtain ⟨t, j, hj, rfl⟩ := runT k hk
    rw [(tn.run_task hj).2]
    exact (tn.rLen_lt (Nat.mod_lt _ (by have := tn.nr1; omega))).1
  have rnat : ∀ k < (argsOf m).rc, (p + BitVec.ofNat 64 (8 * (argsOf m).rOff k)).toNat =
      p.toNat + 8 * (argsOf m).rOff k := fun k hk =>
    toNat_add_ofNat _ _ (by have := tn.run_end hk; have := rl0 k hk; omega)
  have tbm := hbf.map.of_kept hk
  have tbx := notXf_of hpre (by omega) hbf.map hbf.w hbf.g hbf.nw
  have tbF := fresh_apart hbf.map hbf.nw hdb.fresh (by decide) (by have := cn.c0; omega)
  have hqp := hb.qp
  have hqn := hb.qb.nw
  have hqg := hb.qb.rg
  unfold Apart at hqp
  unfold NoWrap at hqn
  refine ⟨{
    env := by rw [hdt]; exact frA 336 48 (by omega) (by decide)
    lay := by rw [hlay]; exact frA 312 8 (by omega) (by decide)
    nr := by rw [hnrA]; exact frA 320 8 (by omega) (by decide)
    ln := by
      rw [hlay, hnrA, G_off, G_off]; unfold Apart
      rw [frame_nat hBn (o := 328) (by omega), frame_nat hBn (o := 336) (by omega)]; omega_only []
    rs := by
      rw [hrs, htot]
      exact ⟨hb.qb.map, hb.qb.nw, hqg, by unfold Apart; omega⟩
    self := by rw [hself]; exact frA 112 32 (by omega) (by decide)
    tb := ⟨tbm, hbf.nw, hbf.g, by unfold Apart; omega⟩
    g0 := by rw [hb.fx.fr.word fun i hi => tbx i (by omega)]; exact hbf.g0
    g1 := by
      rw [hb.fx.fr.word fun i hi => by rw [add_add]; exact tbx _ (by omega)]; exact hbf.g1
    rows := fun i hi => by
      rw [hgA] at hi
      rw [hself, hlayN]
      have := tn.sp
      unfold Args.tg at hi
      exact rowA_of hpre hb (by omega) (by omega)
    l1 := by rw [hlayN]; exact hl
    nr0 := by rw [hnrN]; exact tn.nr1
    pw := by rw [hgA, hcs]
    g32 := by rw [hgA]; have := tn.g7; omega
    full := by rw [hcN, htot]; exact Nat.le_refl _
    lenEq := fun t ht j hj => by
      rw [hcs] at hj ⊢
      have h1 : 2 ^ (argsOf m).tg * t + j < (argsOf m).rc := by
        rw [← hcN, hcs]; have := TJF.task_lt (m := d) ht (by rw [hcs]; exact hj); rwa [hcs] at this
      have h2 : 2 ^ (argsOf m).tg * t < (argsOf m).rc := by omega
      rw [hrl _ h1, hrl _ h2]
      exact tn.rLen_task hj
    Llt := fun t ht => by
      have h2 : 2 ^ (argsOf m).tg * t < (argsOf m).rc := by
        rw [← hcN, hcs]
        have := TJF.task_lt (m := d) (j := 0) ht (by rw [hcs]; exact Nat.two_pow_pos _)
        rwa [hcs, Nat.add_zero] at this
      rw [hcs, hrl _ h2, ← Nat.add_zero (2 ^ (argsOf m).tg * t), (tn.run_task (Nat.two_pow_pos _)).2]
      have := (tn.rLen_lt (u := t % (argsOf m).nr) (Nat.mod_lt _ (by have := tn.nr1; omega))).2
      have := tn.run
      have : 2 ^ (14 - (argsOf m).tg) ≤ 2 ^ 14 := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    rl0 := fun k hk => by rw [hcN] at hk; rw [hrl k hk]; exact rl0 k hk
    rin := fun k hk => by
      rw [hcN] at hk
      rw [hrp k hk, hrl k hk, rnat k hk]
      have := tn.run_end hk
      omega
    cMap := by
      have h := hdb.map.shift (o := 0) (n' := 8 * (argsOf m).cwLen) (by omega)
      rwa [BitVec.add_zero] at h
    cNw := by unfold NoWrap; omega
    cG := by unfold Apart; omega
    disj := fun k k' hk hk' hne => by
      rw [hcN] at hk hk'
      rw [hrp k hk, hrp k' hk', hrl k hk, hrl k' hk']
      unfold Apart
      rw [rnat k hk, rnat k' hk']
      refine Classical.byContradiction fun hc => hne ?_
      have l0 := rl0 k hk
      have l0' := rl0 k' hk'
      rcases Nat.le_total ((argsOf m).rOff k) ((argsOf m).rOff k') with h | h
      · exact tn.run_inj hk hk' (w := (argsOf m).rOff k' - (argsOf m).rOff k) (w' := 0) (by omega) l0' (by omega)
      · exact tn.run_inj hk hk' (w := 0) (w' := (argsOf m).rOff k - (argsOf m).rOff k') l0 (by omega) (by omega) },
    hself, hlayN, hnrN, hcs, hgA, hnN, hrp, hrl, hlay, hnrA, hrs, htot⟩

end

end

end X86.Pilot.WhirCommit
