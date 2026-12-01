module

public import X86.Pilot.NC10RowKit
public import X86.Pilot.NC10RowPre
public import X86.Pilot.Memcpy
public import X86.Spec.CallStep

/-!
# `New_call_10`'s row: a write of the window and the row's slots, a `memcpy` into them

`XW`: the window and the frame (`memcpy`'s red zone lies below the frame) and slots `k0 .. k0 + n` of row `i`.
`Fix.slotsW` and `SlotsW.keepW` carry a row through such a write; `mc_slots` is a `memcpy` from an object the row
reads into the slots, from a call leaf whose walk wrote the frame alone.
-/

namespace X86.Pilot.NC10RowCall

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.NC10Model X86.Pilot.NC10StageModel X86.Pilot.NC10StageKit
open X86.Pilot.NC10Stage2Kit X86.Pilot.NC10RowModel X86.Pilot.NC10RowCuts X86.Pilot.NC10Entry X86.Pilot.NC10RowKit
open X86.Pilot.NC10RowPre

@[expose] public section

section
variable [AllocModel]

/-- The window, the frame and row `i`'s slots `k0 .. k0 + n`. -/
def XW (m : MachineData) (p : BitVec 64) (i k0 n : Nat) (x : BitVec 64) : Prop :=
  InRange (WB m) (WIN + 384) x ∨ InRange (vP m p i + BitVec.ofNat 64 (8 * k0)) (8 * n) x

theorem win_ge : 512 ≤ WIN := Nat.le_add_left _ _

theorem w_some {m : MachineData} (hpre : Pre m) {x : BitVec 64} (h : InRange (WB m) (WIN + 384) x) :
    (m.dmem.get? x).isSome :=
  mapped_in hpre.fMap (h.mono (by omega))

theorem w_reg {m : MachineData} (hpre : Pre m) {x : BitVec 64} (h : InRange (WB m) (WIN + 384) x) :
    ¬InRange base size x :=
  not_in hpre.fNw base_nw hpre.fR (h.mono (by omega))

theorem w_col {m : MachineData} (hpre : Pre m) {t k : Nat} (ht : InT m t) (hk : k < nch m t) {i : Nat}
    (hi : i < colN m t k) {x : BitVec 64} (h : InRange (WB m) (WIN + 384) x) :
    ¬InRange (colP m t k + BitVec.ofNat 64 (8 * i)) 8 x := fun hx =>
  not_in hpre.fNw (hpre.colNw t ht k hk) (hpre.fCol t ht k hk) (h.mono (by omega))
    (in_sub (hpre.colNw t ht k hk) (by omega) hx)

theorem xw_none {m : MachineData} {d : DataMem} {c p : BitVec 64} (hS : Stg m d c p) (hc : c ≠ 0)
    {i k0 n : Nat} (hi : i < 64) (hk : k0 + n ≤ widthOf m) {x : BitVec 64} (hx : XW m p i k0 n x) :
    InRange (WB m) (WIN + 384) x ∨ m.dmem.get? x = none :=
  hx.elim .inl fun hx => .inr (stg_none hS hc (xs_in hS hc hi hk hx))

theorem xw_reg {m : MachineData} (hpre : Pre m) {d : DataMem} {c p : BitVec 64} (hS : Stg m d c p) (hc : c ≠ 0)
    {i k0 n : Nat} (hi : i < 64) (hk : k0 + n ≤ widthOf m) {x : BitVec 64} (hx : XW m p i k0 n x) :
    ¬InRange base size x := by
  rcases hx with hx | hx
  · exact w_reg hpre hx
  · exact not_in (hS.blk hc).2.1 (base_nw (self := ‹AllocModel›)) (hS.blk hc).2.2.2.1 (xs_in hS hc hi hk hx)

theorem xw_word {m : MachineData} {d d' : DataMem} {c p : BitVec 64} (hS : Stg m d c p) (hc : c ≠ 0)
    {i k0 n : Nat} (hi : i < 64) (hk : k0 + n ≤ widthOf m) (hf : SameOutside d d' (XW m p i k0 n)) {a : BitVec 64}
    (hW : ∀ x, InRange (WB m) (WIN + 384) x → ¬InRange a 8 x) (hm : ∀ x, InRange a 8 x → (m.dmem.get? x).isSome) :
    word d' a = word d a :=
  word_keep hf fun x hx hx' => (xw_none hS hc hi hk hx).elim (fun h => hW x h hx') fun h => by
    have := hm x hx'
    rw [h] at this
    exact absurd this (by decide)

theorem xw_stg {m : MachineData} (hpre : Pre m) {d d' : DataMem} {c p : BitVec 64} (hS : Stg m d c p) (hc : c ≠ 0)
    {i k0 n : Nat} (hi : i < 64) (hk : k0 + n ≤ widthOf m) (hf : SameOutside d d' (XW m p i k0 n)) {a : Nat}
    (ha : a + 8 ≤ 8 * c.toNat) (hd : a + 8 ≤ 8 * (widthOf m * i + k0) ∨ 8 * (widthOf m * i + k0 + n) ≤ a) :
    word d' (p + BitVec.ofNat 64 a) = word d (p + BitVec.ofNat 64 a) := by
  have hg := hS.ge
  have h1 : widthOf m * (i + 1) ≤ widthOf m * 64 := Nat.mul_le_mul_left _ (by omega)
  rw [Nat.mul_succ] at h1
  refine word_keep hf fun x hx hx' => ?_
  rcases hx with hx | hx
  · have hin := blk_in (hS.blk hc).2.1 ha hx'
    have := w_some hpre hx
    rw [stg_none hS hc hin] at this
    exact absurd this (by decide)
  · rw [vP_add] at hx
    exact blk_dis (hS.blk hc).2.1 ha (by omega) (by omega) hx hx'

/-- **A row's `Fix` through a write** of the window, the frame and slots `k0 .. k0 + n` of row `i`. -/
theorem _root_.X86.Pilot.NC10RowCuts.Fix.slotsW {cv : Cv} {m : MachineData} (hpre : Pre m) (hb : BPc m) {t j : Nat}
    {c p : BitVec 64} {i : Nat} {st st' : MachineState} (h : Fix cv m t j c p i st) {k0 n : Nat}
    (hk : k0 + n ≤ widthOf m) (hf : SameOutside st.data.dmem st'.data.dmem (XW m p i k0 n))
    (hkp : Kept st.data.dmem st'.data.dmem) (hsp : rspOf st'.data = G m + BitVec.ofNat 64 8) :
    Fix cv m t j c p i st' := by
  have ht : InT m t := ⟨h.lo, h.hi⟩
  obtain ⟨s1, s2, s3⟩ := sl_le h.jlt
  have hi : i < 64 := by have := h.ilt; omega
  have hc := stg_c h.stg hb.wPos
  have hcol : ∀ t', InT m t' → ∀ k < nch m t', ∀ i', i' < colN m t' k →
      word st'.data.dmem (colP m t' k + BitVec.ofNat 64 (8 * i')) =
        word st.data.dmem (colP m t' k + BitVec.ofNat 64 (8 * i')) := fun t' ht' k hk' i' hi' =>
    xw_word h.stg hc hi hk hf (fun _ hx => w_col hpre ht' hk' hi' hx) fun _ hx => col_some hpre ht' hk' hi' hx
  refine ⟨h.lo, h.hi, h.jlt, h.ilt, hsp, h.stg.keep hkp (live_keep hf fun x hx => xw_reg hpre h.stg hc hi hk hx),
    (h.frame.trans hf).mono fun x hx => hx.elim id fun hx =>
      (xw_none h.stg hc hi hk hx).elim .inl fun h => .inr (.inr (.inl h)),
    fun t' h1 h2 k hk' i' hi' hl => ?_, fun k hk' i' hi' hl => ?_, fun i' hi' k hk' => ?_⟩
  · have ht' : InT m t' := ⟨h1, by have := h.hi; omega⟩
    have := hpre.colLen t' ht' k hk'
    exact (hcol t' ht' k hk' i' (by omega)).trans (h.done t' h1 h2 k hk' i' hi' hl)
  · have := hpre.colLen t ht k hk'
    exact (hcol t ht k hk' i' (by omega)).trans (h.cur k hk' i' hi' hl)
  · have hn := hb.nchW t ht
    have hg := h.stg.ge
    have h1 : widthOf m * (i' + 1) ≤ widthOf m * i := Nat.mul_le_mul_left _ (by omega)
    have h2 : widthOf m * (i + 1) ≤ widthOf m * 64 := Nat.mul_le_mul_left _ (by omega)
    rw [Nat.mul_succ] at h1 h2
    exact (xw_stg hpre h.stg hc hi hk hf (a := 8 * (widthOf m * i' + k)) (by omega) (.inl (by omega))).trans
      (h.stgd i' hi' k hk')

/-- **Slots written before, through a write** of the window and others. -/
theorem SlotsW.keepW {cv : Cv} {m : MachineData} (hpre : Pre m) {t j : Nat} {c p : BitVec 64} {i : Nat}
    {st st' : MachineState} (h : Fix cv m t j c p i st) (hb : BPc m) {k0 n : Nat} (hk : k0 + n ≤ widthOf m)
    (hf : SameOutside st.data.dmem st'.data.dmem (XW m p i k0 n)) {R : Nat} {D : Nat → Prop}
    (hD : ∀ k, D k → k < k0 ∨ k0 + n ≤ k) (hs : SlotsW cv m R (vP m p i) D st.data.dmem) :
    SlotsW cv m R (vP m p i) D st'.data.dmem := fun k hkw hk' => by
  obtain ⟨s1, s2, s3⟩ := sl_le h.jlt
  have hi : i < 64 := by have := h.ilt; omega
  have hc := stg_c h.stg hb.wPos
  have hg := h.stg.ge
  have h2 : widthOf m * (i + 1) ≤ widthOf m * 64 := Nat.mul_le_mul_left _ (by omega)
  rw [Nat.mul_succ] at h2
  have hs' := hs k hkw hk'
  rw [vP_add] at hs' ⊢
  have hd : 8 * (widthOf m * i + k) + 8 ≤ 8 * (widthOf m * i + k0) ∨
      8 * (widthOf m * i + k0 + n) ≤ 8 * (widthOf m * i + k) := by
    rcases hD k hk' with h' | h'
    · exact .inl (by omega)
    · exact .inr (by omega)
  exact (xw_stg hpre h.stg hc hi hk hf (by omega) hd).trans hs'

/-- Slots `k0 .. k0 + n` of row `i` as numbers: in `staged`, data memory, not wrapping. -/
theorem slots_nat {m : MachineData} {d : DataMem} {c p : BitVec 64} (hS : Stg m d c p) (hc : c ≠ 0) {i k0 n : Nat}
    (hi : i < 64) (hk' : k0 < widthOf m) (hk : k0 + n ≤ widthOf m) :
    (vP m p i + BitVec.ofNat 64 (8 * k0)).toNat = p.toNat + 8 * (widthOf m * i + k0) ∧
    8 * (widthOf m * i + k0 + n) ≤ 8 * c.toNat ∧ p.toNat + 8 * c.toNat ≤ 2 ^ 64 ∧
    Mapped d (vP m p i + BitVec.ofNat 64 (8 * k0)) (8 * n) := by
  have hg := hS.ge
  have h1 : widthOf m * (i + 1) ≤ widthOf m * 64 := Nat.mul_le_mul_left _ (by omega)
  rw [Nat.mul_succ] at h1
  have hN := (hS.blk hc).2.1
  unfold NoWrap at hN
  have e : (vP m p i + BitVec.ofNat 64 (8 * k0)).toNat = p.toNat + 8 * (widthOf m * i + k0) := by
    rw [vP_add, toNat_add_ofNat _ _ (by omega)]
  exact ⟨e, by omega, hN, mapped_sub (hS.blk hc).2.2.1 (hS.blk hc).2.1 (by omega) (by omega)⟩

end

section
variable [AllocModel] [XHostV]

/-- **A `memcpy` of `n` words into slots `k0 ..` of row `i`** from an object the row reads, at a call leaf whose
walk from `st0` wrote the frame alone: the row's `Fix` and the frame's words carried, the slots the object's words. -/
theorem mc_slots {k i' : Nat} (hmc : Spec (Labels.label "memcpy") Memcpy.Pre Memcpy.Post) {cv : Cv} {m : MachineData}
    (hpre : Pre m) (hb : BPc m) (hal : (rspOf m).toNat % 16 = 8) {t j : Nat} {c p : BitVec 64} {i : Nat}
    {ws : List (Nat × BitVec 64)} {env : Env} {st0 st : MachineState} (hF : Fix cv m t j c p i st0)
    (hf0 : SameOutside st0.data.dmem st.data.dmem (InRange (G m) 384)) (hk0 : Kept st0.data.dmem st.data.dmem)
    (hcf : CallFrame m (G m) ws st.data) (hws : ∀ q ∈ ws, q.1 + 8 ≤ 392)
    (hpc : Stop.Ok env k st (.call "memcpy" i')) (hsp : rspOf st.data = G m) {k0 n : Nat}
    (hk' : k0 < widthOf m) (hkn : k0 + n ≤ widthOf m) {a : BitVec 64} (ha : RO m a (8 * n))
    (hdi : st.data.regs.get64 .rdi = vP m p i + BitVec.ofNat 64 (8 * k0)) (hsi : st.data.regs.get64 .rsi = a)
    (hdx : st.data.regs.get64 .rdx = BitVec.ofNat 64 (8 * n)) {R : MachineState → Prop}
    (cont : ∀ st', st'.pc = Host.addrOf (k + i') → rspOf st'.data = G m + BitVec.ofNat 64 8 →
      (∀ r, calleeSaved r = true → st'.data.regs.get64 r = st.data.regs.get64 r) → CallFrame m (G m) ws st'.data →
      Fix cv m t j c p i st' → SameOutside st0.data.dmem st'.data.dmem (XW m p i k0 n) →
      (∀ q < n, word st'.data.dmem (vP m p i + BitVec.ofNat 64 (8 * (k0 + q))) =
        word m.dmem (a + BitVec.ofNat 64 (8 * q))) →
      Eventually (stepX) R st') :
    Eventually (stepX) R st := by
  obtain ⟨g0, g1, g2⟩ := geo hpre
  have wg := win_ge
  have hfN := hpre.fNw
  unfold NoWrap at hfN
  have hS := hF.stg.keep hk0 (live_keep hf0 fun _ => g_reg hpre)
  have hc := stg_c hS hb.wPos
  have hi : i < 64 := by have := hF.ilt; have := sl_le hF.jlt; omega
  obtain ⟨de, dle, dN, dM⟩ := slots_nat hS hc hi hk' hkn
  have aN := ha.nw
  unfold NoWrap at aN
  have aW := ha.win
  unfold Apart at aW
  have sa : n = 0 ∨ p.toNat + 8 * c.toNat ≤ a.toNat ∨ a.toNat + 8 * n ≤ p.toNat := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · exact .inl h0
    · have a1 := stg_apart hS hc ha.map (by omega)
      unfold Apart at a1
      exact .inr a1
  have sw := stg_apart hS hc hpre.fMap (by omega)
  unfold Apart at sw
  have hz : (G m - BitVec.ofNat 64 40).toNat = (G m).toNat - 40 := toNat_below (by omega)
  have hlen : Memcpy.len st.data = 8 * n := by
    show (st.data.regs.get64 .rdx).toNat = 8 * n
    rw [hdx, BitVec.toNat_ofNat]
    have := hpre.wBig
    show 8 * n % 2 ^ 64 = 8 * n
    omega_only [this, hkn]
  have hdst : Memcpy.dst st.data = vP m p i + BitVec.ofNat 64 (8 * k0) := hdi
  have hsrc : Memcpy.src st.data = a := hsi
  have hzone : Memcpy.zone st.data = G m - BitVec.ofNat 64 40 := by
    unfold Memcpy.zone
    rw [hsp]
  have hzm : Mapped st.data.dmem (G m - BitVec.ofNat 64 40) 48 :=
    (mapped_sub hpre.fMap hpre.fNw (by omega) (by omega)).of_kept hcf.kept
  have hP : Memcpy.Pre st.data := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hdst, hlen]; exact dM
    · rw [hdst, hlen]; unfold NoWrap; omega
    · rw [hsrc, hlen]; exact ha.map.of_kept hcf.kept
    · rw [hsrc, hlen]; exact ha.nw
    · rw [hdst, hsrc, hlen]; unfold Apart; omega
    · rw [hzone]; exact hzm
    · rw [hzone]; unfold NoWrap; omega
    · rw [hdst, hlen, hzone]; unfold Apart; omega
    · rw [hsrc, hlen, hzone]; unfold Apart; omega
    · rw [hsp]; omega
    · exact hcf.df.trans hpre.df
  refine CallFrame.step hcf hpc hmc hP (X := fun x => InRange (vP m p i + BitVec.ofNat 64 (8 * k0)) (8 * n) x ∨
    InRange (G m - BitVec.ofNat 64 40) 40 x) (fun d' hq => ⟨hq.2.2.1.mono fun x h => by
      rwa [hdst, hlen, hzone] at h, hq.2.2.2⟩) (fun q hq jj hj => ?_) fun st' hpc' hsp' hq hcf' hcs => ?_
  · have hq8 := hws q hq
    have e : (G m + BitVec.ofNat 64 q.1 + BitVec.ofNat 64 jj).toNat = (G m).toNat + q.1 + jj := by
      rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)]
    rintro (h | h)
    · rw [inRange_iff (by omega), de, e] at h
      omega
    · rw [inRange_iff (by omega), hz, e] at h
      omega
  · have hf1 : SameOutside st.data.dmem st'.data.dmem (fun x => InRange (vP m p i + BitVec.ofNat 64 (8 * k0)) (8 * n)
        x ∨ InRange (G m - BitVec.ofNat 64 40) 40 x) := hq.2.2.1.mono fun x h => by rwa [hdst, hlen, hzone] at h
    have hf : SameOutside st0.data.dmem st'.data.dmem (XW m p i k0 n) := (hf0.trans hf1).mono fun x hx => by
      rcases hx with hx | hx | hx
      · rw [inRange_iff (by omega_only [g2])] at hx
        exact .inl ((inRange_iff (by omega_only [hfN])).mpr (by omega_only [hx, g1]))
      · exact .inr hx
      · rw [inRange_iff (by omega_only [hz, g1, g2, wg]), hz] at hx
        exact .inl ((inRange_iff (by omega_only [hfN])).mpr (by omega_only [hx, g1, wg]))
    have hk1 : Kept st.data.dmem st'.data.dmem := hq.2.2.2.2.1
    have hsp1 : rspOf st'.data = G m + BitVec.ofNat 64 8 := by rw [hsp', hsp]
    have hF1 := hF.slotsW hpre hb hkn hf (hk0.trans hk1) hsp1
    refine cont st' hpc' hsp1 hcs hcf' hF1 hf fun q hq' => ?_
    have hbt := hq.1
    rw [hdst, hsrc, hlen] at hbt
    have hw := word_of_bytesOf hbt (ha.map.of_kept hcf.kept) (dM.of_kept hk1) (o := 8 * q) (by omega)
    rw [← add_ofNat_add, show 8 * k0 + 8 * q = 8 * (k0 + q) by omega] at hw
    rw [hw]
    have hfr : SameOutside m.dmem st.data.dmem (XT m (t + 1)) :=
      (hF.frame.trans hf0).mono fun x hx => hx.elim id (g_xt hpre)
    exact ha.word hpre hF.hi hfr (by omega)

end

end

end X86.Pilot.NC10RowCall
