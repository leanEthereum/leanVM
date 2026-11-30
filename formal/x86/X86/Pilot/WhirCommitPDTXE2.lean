module

public import X86.Pilot.WhirCommitPDTXE1
public import X86.Pilot.WhirCommitPDMTB2

/-!
# `transform`'s dispatch entry: `TXF.At`

`XN`: the blocks' numbers (`2^split` blocks of `slab` words, `out`s of `2^bR` digests). `atX`: at the dispatch of
`New_call_27`, with `XB`, the pairs (`ElAt`), `butterfly`'s table, `done`'s vtable and the closure's words at
`G + 336` (`self = G + 112`, `&num_ntts = G + 304`, `&split = G + 208`, `done = G + 288`, the vtable, the pairs `q`,
the chunk 1, the count), the family's entry facts `TXF.At` with the codeword's block at `p` and the leaves.
-/

namespace X86.Pilot.WhirCommit

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.DispatchKit X86.Pilot.NC27Fam
open X86.Pilot.HashManyCall (Tabs TabsAp)

@[expose] public section

/-- The blocks' numbers. -/
structure XN (a : Args) : Prop where
  sl : a.lir ≤ a.split
  sd : a.split ≤ a.ld
  ld : a.ld ≤ 56
  rw0 : 0 < a.rw
  nb : a.nbk * 2 ^ a.bR = 2 ^ a.ld
  sl0 : a.slab = a.rw * 2 ^ a.bR
  cl : a.cwLen = a.slab * a.nbk
  cb : 8 * a.cwLen < 2 ^ 60
  it : a.cwLen ≤ 4096 * a.items
  ib : 32768 * a.items < 2 ^ 61
  rbI : 8 * a.rw ≤ a.img
  l63 : a.img * 2 ^ a.bR < 2 ^ 63

section
variable [XHost] [AllocModel]

theorem xnE {SX : Nat} {m : MachineData} (hpre : Pre SX m) : XN (argsOf m) := by
  have cn := cwN hpre
  have hl := hpre.lirl
  have hb := hpre.bnd
  have hrl := hpre.rwl
  have hsp : (argsOf m).lir ≤ (argsOf m).split ∧ (argsOf m).split ≤ (argsOf m).ld := by
    unfold Args.split; split <;> omega
  have hnb : (argsOf m).nbk * 2 ^ (argsOf m).bR = 2 ^ (argsOf m).ld := by
    unfold Args.nbk Args.bR; rw [← Nat.pow_add]; congr 1; omega
  have hp : 2 ^ (argsOf m).bR ≤ 2 ^ (argsOf m).ld := Nat.pow_le_pow_right (by decide) (by unfold Args.bR; omega)
  have hzb : 136 * (argsOf m).zb ≤ 8 * (argsOf m).lw - 8 * (argsOf m).rw := by
    unfold Args.zb; exact Nat.mul_div_le _ _
  have him : (argsOf m).img ≤ 8 * (argsOf m).lw := by unfold Args.img; omega
  have h1 : (argsOf m).img * 2 ^ (argsOf m).bR ≤ 8 * (argsOf m).lw * 2 ^ (argsOf m).ld :=
    Nat.mul_le_mul him hp
  refine ⟨hsp.1, hsp.2, cn.ld, hpre.rw0, hnb, rfl, ?_, cn.cb, cn.it.1, cn.ib, ?_, ?_⟩
  · rw [cn.cl, Args.slab, Nat.mul_assoc, ← hnb, Nat.mul_comm (2 ^ _)]; rfl
  · unfold Args.img; omega
  · have : 8 * (argsOf m).lw * 2 ^ (argsOf m).ld ≤ 64 * (argsOf m).lw * 2 ^ (argsOf m).ld :=
      Nat.mul_le_mul_right _ (by omega)
    omega

/-- A twiddle row of `self` lies in the rows' block. -/
theorem rowX_in {SX : Nat} {m d : MachineData} {p : BitVec 64} (hpre : Pre SX m) (hb : TQ0 SX m p d) {L : Nat}
    (hL1 : 0 < L) (hL : L < (argsOf m).ld) :
    (fw m d.dmem 112).toNat ≠ 0 ∧
      (fw m d.dmem 120).toNat ≤ (TransformCache.rowAt d.dmem (G m + BitVec.ofNat 64 112) L).toNat ∧
      (TransformCache.rowAt d.dmem (G m + BitVec.ofNat 64 112) L).toNat + 8 * L ≤
        (fw m d.dmem 120).toNat + 8 * (fw m d.dmem 112).toNat := by
  have cn := cwN hpre
  have hmf := hb.mf
  have hdm : word d.dmem (G m + BitVec.ofNat 64 112 + BitVec.ofNat 64 24) = BitVec.ofNat 64 (argsOf m).ld := by
    rw [add_add]; exact hmf.dm
  have h8 : word d.dmem (G m + BitVec.ofNat 64 112 + BitVec.ofNat 64 8) = fw m d.dmem 120 := by rw [add_add]; rfl
  have hre := row_eq hdm (by have := cn.ld; omega) hL
  rw [h8] at hre
  have hs := rowAt_succ (dim := (argsOf m).ld) (i := (argsOf m).ld - L - 1) (by omega)
  have hmo := rowAt_mono (dim := (argsOf m).ld) (i := (argsOf m).ld - L - 1 + 1) (by omega)
  have hrc := hmf.rc
  have hcb := hmf.cb
  have h0 : (fw m d.dmem 112).toNat ≠ 0 := by omega
  have hbn := (hmf.rbk h0).nw
  unfold NoWrap at hbn
  rw [hre, toNat_add_ofNat _ _ (by omega)]
  omega

/-- The family's accessors at the dispatch. -/
structure Acx (m d : MachineData) (p q : BitVec 64) : Prop where
  self : selfA d = G m + BitVec.ofNat 64 112
  nn : nnN d = (argsOf m).rw
  spl : splN d = (argsOf m).split
  hs : hsA d = G m + BitVec.ofNat 64 864
  bk : bkA d = q
  cs : csA d = 1
  n : nOf d = (argsOf m).nbk
  bN : bNA d (argsOf m).bR = (argsOf m).slab
  bT : ∀ t < (argsOf m).nbk, bTA d t = p + BitVec.ofNat 64 (8 * ((argsOf m).slab * t))
  oT : ∀ t < (argsOf m).nbk, oTA d t = fw m d.dmem 176 + BitVec.ofNat 64 (32 * (t * 2 ^ (argsOf m).bR))
  nnA : nnA d = G m + BitVec.ofNat 64 304
  spA : spA d = G m + BitVec.ofNat 64 208
  clo : cloA d = G m + BitVec.ofNat 64 288
  vt : vtA d = (Labels.label vtL).toBitVec
  tot : totA d = (argsOf m).nbk

/-- **`TXF.At` at the dispatch**, and the accessors. -/
theorem atX {SX : Nat} {m d : MachineData} {p q : BitVec 64} (hpre : Pre SX m) (hSX : 296 ≤ SX)
    (hb : XB SX m p q d) (hel : ElAt (argsOf m) p (fw m d.dmem 176) q (argsOf m).nbk d.dmem) (hbf : Bfly SX m)
    (hvt : Vt SX m) (htr : ∀ d p n, live d p = some n → p.toNat + n < 2 ^ 64) (hl : 0 < (argsOf m).lir)
    (hdt : dataOf d = G m + BitVec.ofNat 64 336)
    (h0 : fw m d.dmem 336 = G m + BitVec.ofNat 64 112) (h8 : fw m d.dmem 344 = G m + BitVec.ofNat 64 304)
    (h16 : fw m d.dmem 352 = G m + BitVec.ofNat 64 208) (h24 : fw m d.dmem 360 = G m + BitVec.ofNat 64 288)
    (h32 : fw m d.dmem 368 = (Labels.label vtL).toBitVec) (h40 : fw m d.dmem 376 = q)
    (h48 : fw m d.dmem 384 = BitVec.ofNat 64 1) (h56 : fw m d.dmem 392 = BitVec.ofNat 64 (argsOf m).nbk)
    (hn : nOf d = (argsOf m).nbk) :
    TXF.At (argsOf m).bR d p (32768 * (argsOf m).items) (fw m d.dmem 176) (32 * 2 ^ (argsOf m).ld) ∧
      Acx m d p q := by
  have g := geo hpre (by omega)
  have cn := cwN hpre
  have xn := xnE hpre
  have hk := hb.fx.cf.kept
  obtain ⟨hBm, hBn⟩ := frame_ok hpre (by omega) hk
  have hBn' := hBn
  unfold NoWrap at hBn'
  have hit := cn.it
  have hdb := hb.cb.db
  have hob := blk_out hpre hdb (by have := cn.c0; omega)
  have hpn := hdb.nw
  unfold NoWrap at hpn
  have hpg := hdb.rg
  unfold Apart at hpg
  have hlb := hb.mf.lb
  have hpw := Nat.two_pow_pos (argsOf m).ld
  have hol := blk_out hpre hlb (by omega)
  have hln := hlb.nw
  unfold NoWrap at hln
  have hlg := hlb.rg
  unfold Apart at hlg
  have hpl := hb.cb.aL
  unfold Apart at hpl
  have hwG := g.wG
  have cw : ∀ o, word d.dmem (ca d o) = fw m d.dmem (336 + o) := fun o => by
    show word d.dmem (dataOf d + _) = _
    rw [hdt, add_add]; rfl
  have hself : selfA d = G m + BitVec.ofNat 64 112 := by unfold selfA; rw [hdt]; exact h0
  have hnnA : nnA d = G m + BitVec.ofNat 64 304 := by unfold nnA; rw [cw]; exact h8
  have hspA : spA d = G m + BitVec.ofNat 64 208 := by unfold spA; rw [cw]; exact h16
  have hcloA : cloA d = G m + BitVec.ofNat 64 288 := by unfold cloA; rw [cw]; exact h24
  have hvtA : vtA d = (Labels.label vtL).toBitVec := by unfold vtA; rw [cw]; exact h32
  have hbkA : bkA d = q := by unfold bkA; rw [cw]; exact h40
  have hcs : csA d = 1 := by unfold csA; rw [cw, h48]; rfl
  have hnbl : (argsOf m).nbk < 2 ^ 60 := by
    have := Nat.pow_le_pow_right (n := 2) (by decide) xn.sd; unfold Args.nbk; have := xn.ld
    have : 2 ^ (argsOf m).ld ≤ 2 ^ 56 := Nat.pow_le_pow_right (by decide) xn.ld
    omega
  have htot : totA d = (argsOf m).nbk := by unfold totA; rw [cw, h56, tnl (by omega)]
  have hnnN : nnN d = (argsOf m).rw := by
    unfold nnN; rw [hnnA]; show (fw m d.dmem 304).toNat = _; rw [hb.n304, tnl (by
      have : (argsOf m).rw ≤ (argsOf m).cwLen := by rw [cn.cl]; exact Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
      have := cn.cb; omega)]
  have hspN : splN d = (argsOf m).split := by
    unfold splN; rw [hspA]; show (fw m d.dmem 208).toNat = _; rw [hb.n208, tnl (by have := xn.ld; have := xn.sd; omega)]
  have hhs : hsA d = G m + BitVec.ofNat 64 864 := by
    unfold hsA; rw [hcloA]; exact hb.mf.ha
  have hbN : bNA d (argsOf m).bR = (argsOf m).slab := by unfold bNA; rw [hnnN, xn.sl0]
  have hsl : (argsOf m).slab * (argsOf m).nbk = (argsOf m).cwLen := xn.cl.symm
  have hbT : ∀ t < (argsOf m).nbk, bTA d t = p + BitVec.ofNat 64 (8 * ((argsOf m).slab * t)) := fun t ht => by
    unfold bTA; rw [hbkA, hcs, Nat.one_mul]; exact (hel t ht).1
  have hoT : ∀ t < (argsOf m).nbk, oTA d t = fw m d.dmem 176 + BitVec.ofNat 64 (32 * (t * 2 ^ (argsOf m).bR)) :=
    fun t ht => by unfold oTA; rw [hbkA, hcs, Nat.one_mul]; exact (hel t ht).2.2.1
  have tle : ∀ t < (argsOf m).nbk, (argsOf m).slab * (t + 1) ≤ (argsOf m).cwLen := fun t ht => by
    rw [← hsl]; exact Nat.mul_le_mul_left _ ht
  have tle2 : ∀ t < (argsOf m).nbk, (t + 1) * 2 ^ (argsOf m).bR ≤ 2 ^ (argsOf m).ld := fun t ht => by
    rw [← xn.nb]; exact Nat.mul_le_mul_right _ ht
  have bnat : ∀ t < (argsOf m).nbk, (p + BitVec.ofNat 64 (8 * ((argsOf m).slab * t))).toNat =
      p.toNat + 8 * ((argsOf m).slab * t) := fun t ht => toNat_add_ofNat _ _ (by
        have := tle t ht; rw [Nat.mul_succ] at this
        have : 0 < (argsOf m).slab := by rw [xn.sl0]; exact Nat.mul_pos xn.rw0 (Nat.two_pow_pos _)
        have := hit.1; omega)
  have onat : ∀ t < (argsOf m).nbk, (fw m d.dmem 176 + BitVec.ofNat 64 (32 * (t * 2 ^ (argsOf m).bR))).toNat =
      (fw m d.dmem 176).toNat + 32 * (t * 2 ^ (argsOf m).bR) := fun t ht => toNat_add_ofNat _ _ (by
        have := tle2 t ht; rw [Nat.succ_mul] at this
        have := Nat.two_pow_pos (argsOf m).bR; omega)
  -- frame ranges
  have frA : ∀ o n, o + n ≤ 1152 → 0 < n →
      TXF.RdB d.dmem (G m + BitVec.ofNat 64 o) n p (32768 * (argsOf m).items) (fw m d.dmem 176)
        (32 * 2 ^ (argsOf m).ld) := fun o n h1 h2 => by
    rw [G_off]
    obtain ⟨hmp, hnw⟩ := frame_part hBm hBn (Kept.refl _) (o := o + 16) (n := n) (by omega) h2
    have e := frame_nat hBn (o := o + 16) (by omega)
    refine ⟨hmp, hnw, ?_, ?_, ?_⟩ <;> unfold Apart <;> rw [e]
    · omega_only [hwG, g.hB, g.hW, g.sp, g.w0, h1, hSX]
    · omega_only [hob, g.hB, g.hW, g.sp, g.w0, h1, hit, hSX]
    · omega_only [hol, g.hB, g.hW, g.sp, g.w0, h1, hSX]
  -- ranges mapped at the entry
  have entA : ∀ {a : BitVec 64} {n : Nat}, Mapped m.dmem a n → NoWrap a n → 0 < n → Apart a n base size →
      TXF.RdB d.dmem a n p (32768 * (argsOf m).items) (fw m d.dmem 176) (32 * 2 ^ (argsOf m).ld) :=
    fun hm hnw hn hg => by
      have f1 := fresh_apart hm hnw hdb.fresh hn (by have := cn.c0; omega)
      have f2 := fresh_apart hm hnw hlb.fresh hn (by omega)
      exact ⟨hm.of_kept hk, hnw, hg, by unfold Apart; omega, by unfold Apart; omega⟩
  have tbR := entA hbf.map hbf.nw (by decide) hbf.g
  have vtR := entA hvt.map hvt.nw (by decide) hvt.g
  have tbx := notXf_of hpre (by omega) hbf.map hbf.w hbf.g hbf.nw
  have vtx := notXf_of hpre (by omega) hvt.map hvt.w hvt.g hvt.nw
  have ht := hpre.tabs
  have tMap : ∀ {a : BitVec 64} {bs : List UInt8}, BytesAt m.dmem a bs → Mapped m.dmem a bs.length :=
    fun h => Mapped.of_bytesAt h
  have tAp : ∀ {a : BitVec 64} {n : Nat}, Mapped m.dmem a n → NoWrap a n → 0 < n →
      Apart a n p (32768 * (argsOf m).items) ∧ Apart a n (fw m d.dmem 176) (32 * 2 ^ (argsOf m).ld) :=
    fun hm hnw hn => by
      have f1 := fresh_apart hm hnw hdb.fresh hn (by have := cn.c0; omega)
      have f2 := fresh_apart hm hnw hlb.fresh hn (by omega)
      exact ⟨by unfold Apart; omega, by unfold Apart; omega⟩
  have mrc := tMap ht.rcAt
  have mm0 := tMap ht.m0At
  have mm1 := tMap ht.m1At
  have me := tMap ht.eAt
  rw [HashManyCall.rc_len] at mrc
  rw [HashManyCall.m0_len] at mm0
  rw [HashManyCall.m1_len] at mm1
  rw [HashManyCall.e_len] at me
  have arc := tAp mrc ht.rcNw (by decide)
  have am0 := tAp mm0 ht.m0Nw (by decide)
  have am1 := tAp mm1 ht.m1Nw (by decide)
  have ae := tAp me ht.eNw (by decide)
  have tabsD : Tabs d.dmem := ht.keep hb.fx.fr (notXf_of hpre (by omega) mrc hpre.tW.rc hpre.tG.rc ht.rcNw)
    (notXf_of hpre (by omega) mm0 hpre.tW.m0 hpre.tG.m0 ht.m0Nw)
    (notXf_of hpre (by omega) mm1 hpre.tW.m1 hpre.tG.m1 ht.m1Nw)
    (notXf_of hpre (by omega) me hpre.tW.e hpre.tG.e ht.eNw)
  have hqp := hb.qp
  have hqL := hb.qL
  have hqn := hb.qb.nw
  have hqo := blk_out hpre hb.qb (by unfold Args.nbk; have := Nat.two_pow_pos (argsOf m).split; omega)
  unfold Apart at hqp hqL
  unfold NoWrap at hqn
  have hfr : ∀ o, o + 8 ≤ 1152 → (G m + BitVec.ofNat 64 o).toNat = (B0 m).toNat + 16 + o := fun o ho => by
    rw [G_off]; have := frame_nat hBn (o := o + 16) (by omega); omega
  have hrwc : 8 * (argsOf m).rw < 2 ^ 64 := by
    have : (argsOf m).rw ≤ (argsOf m).cwLen := by rw [cn.cl]; exact Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
    have := cn.cb; omega
  have himc : (argsOf m).img < 2 ^ 64 := by
    have := xn.l63; have := Nat.two_pow_pos (argsOf m).bR
    have : (argsOf m).img ≤ (argsOf m).img * 2 ^ (argsOf m).bR := Nat.le_mul_of_pos_right _ this
    omega
  have hR64 : 2 ^ (argsOf m).bR ≤ 2 ^ 56 := Nat.pow_le_pow_right (by decide) (by unfold Args.bR; have := xn.ld; omega)
  refine ⟨{
    env := by rw [hdt]; exact frA 336 64 (by omega) (by decide)
    nn := by rw [hnnA]; exact frA 304 8 (by omega) (by decide)
    sp := by rw [hspA]; exact frA 208 8 (by omega) (by decide)
    bn := by
      rw [hbkA, htot, hnnA]; unfold Apart; rw [hfr 304 (by omega)]
      omega_only [hqo, g.hB, g.hW, g.sp, g.w0, hSX]
    bs := by
      rw [hbkA, htot, hspA]; unfold Apart; rw [hfr 208 (by omega)]
      omega_only [hqo, g.hB, g.hW, g.sp, g.w0, hSX]
    ns := by rw [hnnA, hspA]; unfold Apart; rw [hfr 304 (by omega), hfr 208 (by omega)]; omega_only []
    bk := by
      rw [hbkA, htot]
      exact ⟨hb.qb.map, hb.qb.nw, hb.qb.rg, by unfold Apart; omega, by unfold Apart; omega⟩
    self := by rw [hself]; exact frA 112 32 (by omega) (by decide)
    sp1 := by rw [hspN]; have := xn.sl; omega
    rows := fun j hj => by
      rw [hself, hspN]
      exact (rowX_of hpre hb.toTQ0 (L := (argsOf m).split + j) (by have := xn.sl; omega)
        (by unfold Args.bR at hj; omega)).1
    rowSt := fun j hj => by
      rw [hself, hspN]
      exact (rowX_of hpre hb.toTQ0 (L := (argsOf m).split + j) (by have := xn.sl; omega)
        (by unfold Args.bR at hj; omega)).2.1
    rowLy := fun j hj => by
      rw [hself, hspN]
      exact (rowX_of hpre hb.toTQ0 (L := (argsOf m).split + j) (by have := xn.sl; omega)
        (by unfold Args.bR at hj; omega)).2.2
    tb := tbR
    g0 := by rw [hb.fx.fr.word fun i hi => tbx i (by omega)]; exact hbf.g0
    g1 := by rw [hb.fx.fr.word fun i hi => by rw [add_add]; exact tbx _ (by omega)]; exact hbf.g1
    clo := by rw [hcloA]; exact frA 288 8 (by omega) (by decide)
    vt := by rw [hvtA]; exact vtR
    vcl := by
      rw [hvtA, hb.fx.fr.word fun i hi => by
        rw [show (40#64 : BitVec 64) = BitVec.ofNat 64 40 from rfl, add_add]; exact vtx _ (by omega)]
      exact hvt.cl
    hs := by rw [hhs]; exact frA 864 216 (by omega) (by decide)
    rb := by
      unfold LeafHash.rbOf; rw [hhs, add_add, hnnN]
      show (fw m d.dmem 1064).toNat = _
      rw [hb.mf.rb, tnl hrwc]
    rbI := by
      unfold LeafHash.rbOf LeafHash.imOf; rw [hhs, add_add, add_add]
      show (fw m d.dmem 1064).toNat ≤ (fw m d.dmem 1072).toNat
      rw [hb.mf.rb, hb.mf.im, tnl hrwc, tnl himc]
      exact xn.rbI
    l63 := by
      unfold LeafHash.imOf; rw [hhs, add_add]
      show (fw m d.dmem 1072).toNat * _ < _
      rw [hb.mf.im, tnl himc]
      exact xn.l63
    tabs := tabsD
    tG := hpre.tG
    t1 := ⟨arc.1, am0.1, am1.1, ae.1⟩
    t2 := ⟨arc.2, am0.2, am1.2, ae.2⟩
    top := htr
    cs1 := hcs
    full := by rw [hn, htot]; exact Nat.le_refl _
    nn1 := by rw [hnnN]; exact xn.rw0
    lenLt := by rw [hbN]; have := tle 0 (by unfold Args.nbk; exact Nat.two_pow_pos _); have := cn.cb; omega
    o63 := by unfold NC27.oN; omega
    bl := fun t ht' => by
      rw [hn] at ht'
      rw [hbkA, hcs, Nat.one_mul, (hel t ht').2.1, hbN, tnl (by have := tle 0 (by omega); omega)]
    ol := fun t ht' => by
      rw [hn] at ht'
      rw [hbkA, hcs, Nat.one_mul, (hel t ht').2.2.2, tnl (by omega)]
    bin := fun t ht' => by
      rw [hn] at ht'
      rw [hbT t ht', hbN, bnat t ht']
      have := tle t ht'
      rw [Nat.mul_succ] at this
      omega
    oin := fun t ht' => by
      rw [hn] at ht'
      rw [hoT t ht', onat t ht']
      have := tle2 t ht'
      rw [Nat.succ_mul] at this
      unfold NC27.oN
      omega
    bb := fun t t' ht1 ht2 hne => by
      rw [hn] at ht1 ht2
      rw [hbT t ht1, hbT t' ht2, hbN]
      unfold Apart
      rw [bnat t ht1, bnat t' ht2]
      rcases Nat.lt_or_gt_of_ne hne with h | h
      · have := Nat.mul_le_mul_left (argsOf m).slab (Nat.succ_le_of_lt h)
        rw [Nat.mul_succ] at this; omega
      · have := Nat.mul_le_mul_left (argsOf m).slab (Nat.succ_le_of_lt h)
        rw [Nat.mul_succ] at this; omega
    oo := fun t t' ht1 ht2 hne => by
      rw [hn] at ht1 ht2
      rw [hoT t ht1, hoT t' ht2]
      unfold Apart NC27.oN
      rw [onat t ht1, onat t' ht2]
      rcases Nat.lt_or_gt_of_ne hne with h | h
      · have := Nat.mul_le_mul_right (2 ^ (argsOf m).bR) (Nat.succ_le_of_lt h)
        rw [Nat.succ_mul] at this; omega
      · have := Nat.mul_le_mul_right (2 ^ (argsOf m).bR) (Nat.succ_le_of_lt h)
        rw [Nat.succ_mul] at this; omega
    c1M := hdb.map
    c1N := hdb.nw
    c1G := hdb.rg
    c2M := hlb.map
    c2N := hlb.nw
    c2G := hlb.rg
    c12 := hb.cb.aL }, hself, hnnN, hspN, hhs, hbkA, hcs, hn, hbN, hbT, hoT, hnnA, hspA, hcloA, hvtA, htot⟩

end

end

end X86.Pilot.WhirCommit
