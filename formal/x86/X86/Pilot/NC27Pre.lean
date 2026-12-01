module

public import X86.Pilot.NC27Kit
public import X86.Pilot.TransformCacheKit

/-!
# `New_call_27`: `transform_block`'s precondition at task `t`'s call, and its result as the task's

From the task's precondition, the call's registers and stack arguments (task `t`'s element, `num_ntts`, `split`, `t`,
`done`), RSP at `B`, and memory changed only where tasks `[s, t)` write: `tfbPre`. `transform_block`'s block at the
end over the call's memory is the task's over the entry's (`T_eq`).
-/

namespace X86.Pilot.NC27

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Cfg X86.Pilot.TransformCache X86.Pilot.LeafHash
open X86.Pilot.HashManyCall (Tabs TabsAp)

@[expose] public section

section
variable [AllocModel] [XHostV]

/-- The arguments `transform_block` gets at task `t`'s call. -/
structure Args (R : Nat) (m : MachineData) (t : Nat) (d : MachineData) : Prop where
  lo : sOf m ≤ t
  lt : t < eOf m
  di : reg d .rdi = selfP m
  si : reg d .rsi = bT m t
  dx : reg d .rdx = blW m t
  cx : reg d .rcx = oT m t
  r8 : reg d .r8 = olW m t
  r9 : reg d .r9 = word m.dmem (nnP m)
  sp : rspOf d = B m
  w8 : word d.dmem (B m + BitVec.ofNat 64 8) = word m.dmem (spP m)
  w16 : word d.dmem (B m + BitVec.ofNat 64 16) = BitVec.ofNat 64 t
  w24 : word d.dmem (B m + BitVec.ofNat 64 24) = cloP m
  w32 : word d.dmem (B m + BitVec.ofNat 64 32) = vtP m
  df : d.df = false
  kept : Kept m.dmem d.dmem
  fr : SameOutside m.dmem d.dmem (Wr R m t)

variable {R : Nat} {m d : MachineData} {t : Nat}

omit [XHostV] in
theorem Args.tle (h : Args R m t d) : t ≤ eOf m := Nat.le_of_lt h.lt

/-- A range the task reads, by its facts, misses what tasks `[s, t)` write. -/
theorem notWr_of (hpre : Pre R m) {a : BitVec 64} {n : Nat} (ht : t ≤ eOf m) (hnw : NoWrap a n)
    (hmap : Mapped m.dmem a n) (hk : Apart a n (K R m) (wsz R + 136)) (hg : Apart a n base size)
    (hb : ∀ t', sOf m ≤ t' → t' < eOf m → Apart a n (bT m t') (8 * bN m R))
    (ho : ∀ t', sOf m ≤ t' → t' < eOf m → Apart a n (oT m t') (oN R)) :
    ∀ i < n, ¬Wr R m t (a + BitVec.ofNat 64 i) :=
  ap_notWr hpre ⟨hmap, hnw, hk, hg, hb, ho⟩ ht

omit [AllocModel] [XHostV] in
theorem bytes_map {d : DataMem} {a : BitVec 64} {bs : List UInt8} (h : BytesAt d a bs) : Mapped d a bs.length :=
  fun i hi => by rw [h i hi]; rfl

/-- `hash_many`'s tables at the call. -/
theorem Args.tabs (hpre : Pre R m) (h : Args R m t d) : Tabs d.dmem := by
  have ht := hpre.tabs
  have k := hpre.tK
  have g := hpre.tG
  have bt := fun t' h1 h2 => (hpre.blk t' h1 h2).tb
  have ot := fun t' h1 h2 => (hpre.out t' h1 h2).tb
  refine ht.keep h.fr ?_ ?_ ?_ ?_
  · exact notWr_of hpre h.tle ht.rcNw (HashManyCall.rc_len ▸ bytes_map ht.rcAt) k.rc g.rc
      (fun t' h1 h2 => (bt t' h1 h2).rc) (fun t' h1 h2 => (ot t' h1 h2).rc)
  · exact notWr_of hpre h.tle ht.m0Nw (HashManyCall.m0_len ▸ bytes_map ht.m0At) k.m0 g.m0
      (fun t' h1 h2 => (bt t' h1 h2).m0) (fun t' h1 h2 => (ot t' h1 h2).m0)
  · exact notWr_of hpre h.tle ht.m1Nw (HashManyCall.m1_len ▸ bytes_map ht.m1At) k.m1 g.m1
      (fun t' h1 h2 => (bt t' h1 h2).m1) (fun t' h1 h2 => (ot t' h1 h2).m1)
  · exact notWr_of hpre h.tle ht.eNw (HashManyCall.e_len ▸ bytes_map ht.eAt) k.e g.e
      (fun t' h1 h2 => (bt t' h1 h2).e) (fun t' h1 h2 => (ot t' h1 h2).e)

omit [AllocModel] in
theorem TabsAp.mono' {a : BitVec 64} {n n' : Nat} (h : TabsAp a n) (hn : n' ≤ n) : TabsAp a n' :=
  ⟨h.rc.mono (Nat.le_refl _) hn, h.m0.mono (Nat.le_refl _) hn, h.m1.mono (Nat.le_refl _) hn,
    h.e.mono (Nat.le_refl _) hn⟩

omit [XHostV] in
theorem Args.nnOf (h : Args R m t d) : TfB.nnOf d = nn m := by unfold TfB.nnOf nn; rw [h.r9]

theorem Args.lenOf (hpre : Pre R m) (h : Args R m t d) : TfB.lenOf d = bN m R := by
  unfold TfB.lenOf; rw [h.dx]; exact hpre.bl t h.lo h.lt

theorem Args.rOf (hpre : Pre R m) (h : Args R m t d) : TfB.rOf d = R := by
  unfold TfB.rOf
  rw [h.lenOf hpre, h.nnOf, bN, Nat.mul_div_cancel_left _ (by have := hpre.nn1; omega), Nat.log2_two_pow]

theorem Args.wsz (hpre : Pre R m) (h : Args R m t d) : TfB.wsz d = wsz R := by
  unfold TfB.wsz NC27.wsz; rw [h.rOf hpre]

theorem Args.W (hpre : Pre R m) (h : Args R m t d) : TfB.W d = K R m := by
  obtain ⟨g0, g1, g2, g3⟩ := geo hpre
  apply BitVec.eq_of_toNat_eq
  unfold TfB.W
  rw [h.wsz hpre, toNat_below (by rw [h.sp]; omega_only [g1, g2]), h.sp, g1, g0]
  omega

omit [XHostV] in
theorem Args.layOf (h : Args R m t d) : TfB.layOf d = spl m := by
  unfold TfB.layOf spl; rw [show rspOf d + 8#64 = B m + BitVec.ofNat 64 8 by rw [h.sp], h.w8]

omit [XHostV] in
theorem Args.idxOf (h : Args R m t d) : TfB.idxOf d = BitVec.ofNat 64 t := by
  unfold TfB.idxOf; rw [show rspOf d + 16#64 = B m + BitVec.ofNat 64 16 by rw [h.sp], h.w16]

omit [XHostV] in
theorem Args.cloOf (h : Args R m t d) : TfB.cloOf d = cloP m := by
  unfold TfB.cloOf; rw [show rspOf d + 24#64 = B m + BitVec.ofNat 64 24 by rw [h.sp], h.w24]

omit [XHostV] in
theorem Args.vtOf (h : Args R m t d) : TfB.vtOf d = vtP m := by
  unfold TfB.vtOf; rw [show rspOf d + 32#64 = B m + BitVec.ofNat 64 32 by rw [h.sp], h.w32]

theorem Args.hsOf (hpre : Pre R m) (h : Args R m t d) : TfB.hsOf d = hsP m := by
  unfold TfB.hsOf hsP; rw [h.cloOf]; exact ap_word0 hpre hpre.clo h.tle h.fr (by omega)

theorem Args.oN (hpre : Pre R m) (h : Args R m t d) : TfB.oN d = oN R := by unfold TfB.oN NC27.oN; rw [h.rOf hpre]

/-- A range the task reads: `transform_block`'s `Ap` at the call. -/
theorem Args.ap (hpre : Pre R m) (h : Args R m t d) {a : BitVec 64} {n : Nat} (ha : Ap R m a n) : TfB.Ap d a n := by
  refine ⟨ha.map.of_kept h.kept, ha.nw, ?_, ?_, ?_, ha.g⟩
  · unfold TfB.blkOf; rw [h.si, h.lenOf hpre]; exact ha.b t h.lo h.lt
  · unfold TfB.outOf; rw [h.cx, h.oN hpre]; exact ha.o t h.lo h.lt
  · unfold TfB.wN; rw [h.W hpre, h.wsz hpre]; exact ha.ks.mono (Nat.le_refl _) (by omega)

/-- The task's row `j` at the call: the entry's. -/
theorem Args.row (hpre : Pre R m) (h : Args R m t d) (L : Nat) :
    rowAt d.dmem (selfP m) L = rowAt m.dmem (selfP m) L ∧ startAt d.dmem (selfP m) L = startAt m.dmem (selfP m) L ∧
      word d.dmem (selfP m + BitVec.ofNat 64 16) = word m.dmem (selfP m + BitVec.ofNat 64 16) :=
  rowAt_congr h.fr (ap_notWr hpre hpre.self h.tle) L

/-- **`transform_block`'s precondition** at task `t`'s call. -/
theorem tfbPre (hpre : Pre R m) (h : Args R m t d) : TfB.Pre d := by
  obtain ⟨g0, g1, g2, g3⟩ := geo hpre
  have hb := hpre.blk t h.lo h.lt
  have ho := hpre.out t h.lo h.lt
  have hr := h.rOf hpre
  have hL := h.lenOf hpre
  have hW := h.W hpre
  have hz := h.wsz hpre
  have hO := h.oN hpre
  have hsi : TfB.blkOf d = bT m t := h.si
  have hcx : TfB.outOf d = oT m t := h.cx
  have hdi : TfB.selfOf d = selfP m := h.di
  have hsp : (rspOf d).toNat = (rspOf m).toNat - 128 := by rw [h.sp, g1]
  have hrs := hpre.al
  refine ⟨by rw [h.nnOf]; exact hpre.nn1, by rw [hL, hr, h.nnOf]; rfl, by rw [hL]; exact hpre.lenLt,
    by unfold TfB.olOf; rw [h.r8, hpre.ol t h.lo h.lt, hr], by rw [hsi, hL]; exact hb.map.of_kept h.kept,
    by rw [hsi, hL]; exact hb.nw, by rw [hcx, hO]; exact ho.map.of_kept h.kept, by rw [hcx, hO]; exact ho.nw,
    by rw [hsi, hL, hcx, hO]; exact hpre.bo t t h.lo h.lt h.lo h.lt, by rw [hz, hsp]; omega_only [g2],
    by rw [hsp]; omega_only [hrs, g2], ?_, ?_, ?_, ?_, ?_, ?_, ?_, hpre.top, h.df, ?_, ?_, ?_, ?_, ?_,
    by rw [ap_word0 hpre hpre.tb h.tle h.fr (by omega)]; exact hpre.g0,
    by rw [ap_word hpre hpre.tb h.tle h.fr (by omega)]; exact hpre.g1, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    by rw [hO]; exact hpre.o63, h.tabs hpre, ?_, ?_, ?_, hpre.tG⟩
  · unfold TfB.wN; rw [hW, hz]; exact (hpre.kMap.mono (by omega)).of_kept h.kept
  · unfold TfB.wN; rw [hW, hz]; exact hpre.kNw.mono (by omega)
  · unfold TfB.wN; rw [hW, hz]; exact hpre.kG.mono (by omega) (Nat.le_refl _)
  · unfold TfB.wN; rw [hW, hz, hsi, hL]; exact hb.ks.mono (Nat.le_refl _) (by omega)
  · unfold TfB.wN; rw [hW, hz, hcx, hO]; exact ho.ks.mono (Nat.le_refl _) (by omega)
  · rw [hsi, hL]; exact hb.g
  · rw [hcx, hO]; exact ho.g
  · rw [hdi]; exact h.ap hpre hpre.self
  · intro j hj
    rw [hr] at hj
    rw [hdi, h.layOf, (h.row hpre (spl m + j)).1]
    exact h.ap hpre (hpre.rows j hj)
  · intro j hj
    rw [hr] at hj
    rw [hdi, h.layOf, (h.row hpre (spl m + j)).2.1, (h.row hpre (spl m + j)).2.2]
    exact hpre.rowSt j hj
  · intro j hj
    rw [hr] at hj
    rw [hdi, h.layOf, (h.row hpre (spl m + j)).2.1, (h.row hpre (spl m + j)).2.2]
    exact hpre.rowLy j hj
  · exact h.ap hpre hpre.tb
  · rw [h.cloOf]; exact h.ap hpre hpre.clo
  · rw [h.vtOf]; exact h.ap hpre hpre.vt
  · rw [h.vtOf]
    have := ap_word hpre hpre.vt h.tle h.fr (o := 40) (by omega)
    rw [show vtP m + 40#64 = vtP m + BitVec.ofNat 64 40 from rfl, this]
    exact hpre.vcl
  · rw [h.hsOf hpre]; exact h.ap hpre hpre.hs
  · rw [h.hsOf hpre, h.nnOf]
    unfold rbOf
    rw [ap_word hpre hpre.hs h.tle h.fr (by omega)]
    exact hpre.rb
  · rw [h.hsOf hpre]
    unfold rbOf imOf
    rw [ap_word hpre hpre.hs h.tle h.fr (by omega), ap_word hpre hpre.hs h.tle h.fr (by omega)]
    exact hpre.rbI
  · rw [h.hsOf hpre, hr]
    unfold imOf
    rw [ap_word hpre hpre.hs h.tle h.fr (by omega)]
    exact hpre.l63
  · unfold TfB.wN; rw [hW, hz]; exact TabsAp.mono' hpre.tK (by omega)
  · rw [hcx, hO]; exact ho.tb
  · rw [hsi, hL]; exact hb.tb

/-- **`transform_block`'s block at the end** over the call's memory: the task's. -/
theorem T_eq (hpre : Pre R m) (h : Args R m t d) {i : Nat} (hi : i < bN m R) : TfB.T d i = TT m R t i := by
  unfold TfB.T TT
  rw [h.nnOf, h.rOf hpre, h.layOf, h.idxOf]
  have hb : bN m R = nn m * 2 ^ R := rfl
  rw [tic_congr _ _ _ _ _ _ (fun i => word m.dmem (bT m t + BitVec.ofNat 64 (8 * i))) (fun j hj => ?_) i (hb ▸ hi)]
  · refine tic_tw _ _ _ _ _ (fun j hj x => ?_) _ _ _
    unfold TfB.tw tw
    rw [show TfB.selfOf d = selfP m from h.di]
    exact twv_congr h.fr (ap_notWr hpre hpre.self h.tle) (ap_notWr hpre (hpre.rows j hj) h.tle) x
  · unfold TfB.blkAt
    rw [show TfB.blkOf d = bT m t from h.si]
    exact TransformCache.word_off h.fr (by omega) (blk_notWr hpre h.lo (Nat.le_refl _) h.lt)

end

end

end X86.Pilot.NC27
