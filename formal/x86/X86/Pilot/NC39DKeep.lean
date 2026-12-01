module

public import X86.Pilot.NC39DKit

/-!
# `eq_sums`' fold block task: a row's invariant through frame writes

`Hc` and `VT` through a walk writing frame words that miss the words they read (`avoids`), and through a step that
writes nothing.
-/

namespace X86.Pilot.NC39DKeep

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.NC39Model X86.Pilot.NC39DKit

@[expose] public section

variable [AllocModel] [XHostV]

theorem not_fr {m : MachineData} (hpre : Pre m) {lim : List (Nat × Nat × Nat)} (h : avoids lim = true) {o : Nat}
    (ho : 16 ≤ o ∧ o + 8 ≤ 48 ∨ 104 ≤ o ∧ o + 8 ≤ 216 ∨ 280 ≤ o ∧ o + 8 ≤ 336) {j : Nat} (hj : j < 8) :
    ¬Fr m lim (G m + BitVec.ofNat 64 o + BitVec.ofNat 64 j) := fun ⟨p, hp, h1, h2⟩ => by
  have := List.all_eq_true.mp (avoids_off h ho) p hp
  simp only [Bool.or_eq_true, decide_eq_true_eq] at this
  rw [add_off, gk hpre (by omega)] at h1 h2
  omega

theorem cf_keep {m : MachineData} (hpre : Pre m) {lim : List (Nat × Nat × Nat)} (h : avoids lim = true)
    {d d' : MachineData} (hcf : CallFrame m (G m) (ws m) d) (hf : SameOutside d.dmem d'.dmem (Fr m lim))
    (hdf : d'.df = d.df) (hk : Kept d.dmem d'.dmem) : CallFrame m (G m) (ws m) d' :=
  hcf.keep hf (fun p hp j hj => by
    have ho : p.1 ∈ [40, 136, 144, 280, 288, 296, 304, 312, 320, 328] := by
      rw [← ws_offs m]; exact List.mem_map_of_mem hp
    refine not_fr hpre h ?_ hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    omega) hdf hk

theorem out_word {m : MachineData} (hpre : Pre m) {lim : List (Nat × Nat × Nat)} (h : avoids lim = true)
    {d d' : DataMem} (hf : SameOutside d d' (Fr m lim)) {b' : Nat} (h1 : sOf m ≤ b') (h2 : b' < eOf m) {o : Nat}
    (ho : o + 8 ≤ 24) : word d' (outE m b' + BitVec.ofNat 64 o) = word d (outE m b' + BitVec.ofNat 64 o) :=
  have hh := out_far hpre h1 h2 ho
  keep_far hpre (avoids_in h) hf hh.1 hh.2

theorem out_word0 {m : MachineData} (hpre : Pre m) {lim : List (Nat × Nat × Nat)} (h : avoids lim = true)
    {d d' : DataMem} (hf : SameOutside d d' (Fr m lim)) {b' : Nat} (h1 : sOf m ≤ b') (h2 : b' < eOf m) :
    word d' (outE m b') = word d (outE m b') := by
  have := out_word hpre h hf h1 h2 (o := 0) (by decide)
  rwa [BitVec.add_zero] at this

theorem slotP_keep {m : MachineData} (hpre : Pre m) {lim : List (Nat × Nat × Nat)} (h : avoids lim = true)
    {d d' : DataMem} (hf : SameOutside d d' (Fr m lim)) {b' : Nat} (h1 : sOf m ≤ b') (h2 : b' < eOf m) :
    slotP m d' b' = slotP m d b' := out_word hpre h hf h1 h2 (by decide)

theorem w128_blk {m : MachineData} (hpre : Pre m) {lim : List (Nat × Nat × Nat)} (h : avoids lim = true)
    {d d' : DataMem} (hf : SameOutside d d' (Fr m lim)) {d0 : DataMem} {p : BitVec 64} {n : Nat}
    (hB : Blk m d0 p n) {o : Nat} (ho : o + 16 ≤ n) :
    word128 d' (p + BitVec.ofNat 64 o) = word128 d (p + BitVec.ofNat 64 o) := by
  unfold word128
  rw [add_off, keep_blk hpre (avoids_in h) hf hB ho, keep_blk hpre (avoids_in h) hf hB (by omega)]

theorem done_keep {m : MachineData} (hpre : Pre m) {lim : List (Nat × Nat × Nat)} (h : avoids lim = true)
    {d d' : DataMem} (hf : SameOutside d d' (Fr m lim)) (hk : Kept d d') {b : Nat} (hb : b ≤ eOf m)
    (hD : Done m d b) : Done m d' b := by
  have hl := keep_live hpre (avoids_in h) hf
  refine ⟨fun b' h1 h2 => ?_, fun b1 b2 h1 h12 h2 hn => ?_⟩
  · have hS := hD.slot b' h1 h2
    have hp := slotP_keep hpre h hf h1 (by omega)
    refine ⟨(out_word0 hpre h hf h1 (by omega)).trans hS.cap, (out_word hpre h hf h1 (by omega) (by decide)).trans
      hS.len, fun hz => hp.trans (hS.z hz), fun hz => hp ▸ Blk.keep (hS.blk hz) hk hl, fun t ht => ?_⟩
    rw [hp, w128_blk hpre h hf (hS.blk (by omega)) (by omega)]
    exact hS.val t ht
  · rw [slotP_keep hpre h hf h1 (by omega), slotP_keep hpre h hf (by omega) (by omega)]
    exact hD.ap b1 b2 h1 h12 h2 hn

theorem bs_keep {m : MachineData} (hpre : Pre m) {lim : List (Nat × Nat × Nat)} (h : avoids lim = true)
    {d d' : MachineData} (hf : SameOutside d.dmem d'.dmem (Fr m lim)) (hdf : d'.df = d.df)
    (hk : Kept d.dmem d'.dmem) {b : Nat} (hb : b ≤ eOf m) (hB : Bs m b d) : Bs m b d' :=
  ⟨cf_keep hpre h hB.cf hf hdf hk, done_keep hpre h hf hk hb hB.done,
    (hB.frame.trans hf).mono fun _ hq => hq.elim id fun hq => .inr (.inr (.inl (fr_T hpre (avoids_in h) hq).1))⟩

theorem acc_keep {m : MachineData} (hpre : Pre m) {lim : List (Nat × Nat × Nat)} (h : avoids lim = true)
    {d d' : DataMem} (hf : SameOutside d d' (Fr m lim)) (hk : Kept d d') {b : Nat} (hb : b ≤ eOf m) {p : BitVec 64}
    (hA : Acc m b p d) : Acc m b p d' :=
  ⟨(keep_rd hpre h hf (by omega)).trans hA.ptr, (keep_rd hpre h hf (by omega)).trans hA.len,
    (keep_rd hpre h hf (by omega)).trans hA.cap, hA.z,
    fun hn => Blk.keep (hA.blk hn) hk (keep_live hpre (avoids_in h) hf),
    fun b' h1 h2 hn => by rw [slotP_keep hpre h hf h1 (by omega)]; exact hA.ap b' h1 h2 hn⟩

theorem hc_keep {m : MachineData} (hpre : Pre m) {lim : List (Nat × Nat × Nat)} (h : avoids lim = true)
    {d d' : MachineData} (hf : SameOutside d.dmem d'.dmem (Fr m lim)) (hdf : d'.df = d.df)
    (hk : Kept d.dmem d'.dmem) (hrg : Rg m d') {b i hh : Nat} {p : BitVec 64} (hH : Hc m b i hh p d) :
    Hc m b i hh p d' := by
  have hR := hH.rw
  have hK := hR.bk
  have hb : b ≤ eOf m := Nat.le_of_lt hK.lt
  have kw : ∀ o, (16 ≤ o ∧ o + 8 ≤ 48 ∨ 104 ≤ o ∧ o + 8 ≤ 216 ∨ 280 ≤ o ∧ o + 8 ≤ 336) → fwd m d' o = fwd m d o :=
    fun o ho => keep_rd hpre h hf ho
  exact ⟨⟨⟨hK.ge, hK.lt, bs_keep hpre h hf hdf hk hb hK.bs, hrg, acc_keep hpre h hf hk hb hK.acc,
      (kw 104 (by omega)).trans hK.w104, (kw 120 (by omega)).trans hK.w120, (kw 128 (by omega)).trans hK.w128⟩,
    (kw 112 (by omega)).trans hR.w112, hR.lohi, (kw 152 (by omega)).trans hR.w152,
    (kw 160 (by omega)).trans hR.w160, (kw 176 (by omega)).trans hR.w176⟩, hH.i1, hH.i2,
    (kw 168 (by omega)).trans hH.w168, (kw 184 (by omega)).trans hH.w184, (kw 192 (by omega)).trans hH.w192,
    (kw 200 (by omega)).trans hH.w200, (kw 208 (by omega)).trans hH.w208, hH.hge, hH.hlt⟩

theorem vt_keep {m : MachineData} (hpre : Pre m) {lim : List (Nat × Nat × Nat)} (h : avoids lim = true)
    {d d' : DataMem} (hf : SameOutside d d' (Fr m lim)) {b : Nat} {p : BitVec 64} (hA : Acc m b p d)
    {i hh t : Nat} (hV : VT m b i hh t p d) : VT m b i hh t p d' := fun t' ht => by
  rw [w128_blk hpre h hf (hA.blk (by omega)) (by omega)]
  exact hV t' ht

theorem hc_eq {m : MachineData} (hpre : Pre m) {d d' : MachineData} (he : d'.dmem = d.dmem) (hdf : d'.df = d.df)
    (hrg : Rg m d') {b i hh : Nat} {p : BitVec 64} (hH : Hc m b i hh p d) : Hc m b i hh p d' :=
  hc_keep hpre (lim := []) rfl (SameOutside.of_eq he _) hdf (by rw [he]; exact Kept.refl _) hrg hH

end

end X86.Pilot.NC39DKeep
