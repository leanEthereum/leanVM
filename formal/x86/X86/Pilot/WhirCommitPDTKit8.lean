module

public import X86.Pilot.WhirCommitPDTKit7

/-!
# `commit_words`: a run pushed

`LN.push`: the run loop's facts through a change of the runs' length (`G + 32`), slab `s`'s `ChunksMut` and the runs'
slot `len`, the slot written: `LN` with `len + 1` runs.
-/

namespace X86.Pilot.WhirCommit

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel

@[expose] public section

/-- The block loop's frame words but the runs' length. -/
def lbW' : List Nat := [16, 24, 152, 248, 256, 240, 232, 216, 80, 160]

section
variable [XHostV] [AllocModel]

/-- **A run pushed.** -/
theorem LN.push {SX : Nat} {m : MachineData} {p q sb : BitVec 64} {b len : Nat} {d d' : MachineData}
    (hpre : Pre SX m) (hSX : 16 ≤ SX) (h : LN SX m p q b sb len d) (hcf : CallFrame m (G m) (ws m) d')
    {X : BitVec 64 → Prop} (hf : SameOutside d.dmem d'.dmem X) (hk : Kept d.dmem d'.dmem)
    (hlv : ∀ x, (d.dmem.get? x).isSome → live d'.dmem x = live d.dmem x) (hrsp : rspOf d' = G m)
    (hlen : len + 1 ≤ (argsOf m).rc) {s : Nat} (hs : s < 2 ^ (argsOf m).tg)
    (hX : ∀ x, X x → ((B0 m).toNat + 48 ≤ x.toNat ∧ x.toNat < (B0 m).toNat + 56) ∨
      InRange (sb + BitVec.ofNat 64 (24 * s)) 24 x ∨ InRange (q + BitVec.ofNat 64 (16 * len)) 16 x)
    (hln : fw m d'.dmem 32 = BitVec.ofNat 64 (len + 1))
    (he0 : word d'.dmem (q + BitVec.ofNat 64 (16 * len)) = p + BitVec.ofNat 64 (8 * (argsOf m).rOff len))
    (he8 : word d'.dmem (q + BitVec.ofNat 64 (16 * len + 8)) = BitVec.ofNat 64 ((argsOf m).rLen len))
    (hrg : RegInv d.dmem → RegInv d'.dmem) : LN SX m p q b sb (len + 1) d' := by
  have g := geo hpre hSX
  have hl := h.lb
  have hb := hl.tb
  have hsk := h.sk
  have hsn := hsk.bk.nw
  have hqn := hb.qb.nw
  have hpn := hb.cb.db.nw
  unfold NoWrap at hsn hqn hpn
  have aqp := hb.qp
  have asq := hsk.sq
  have asp := hsk.sp
  unfold Apart at aqp asq asp
  have hsf := blk_out hpre hsk.bk (by have := Nat.two_pow_pos (argsOf m).tg; omega)
  have hqf := blk_out hpre hb.qb (by have := hb.rc0; omega)
  have hpg : 24 * s + 24 ≤ 24 * 2 ^ (argsOf m).tg := by omega
  have e1 : (sb + BitVec.ofNat 64 (24 * s)).toNat = sb.toNat + 24 * s := toNat_add_ofNat _ _ (by omega)
  have e2 : (q + BitVec.ofNat 64 (16 * len)).toNat = q.toNat + 16 * len := toNat_add_ofNat _ _ (by omega)
  have hsl : ∀ x, InRange (sb + BitVec.ofNat 64 (24 * s)) 24 x → InRange sb (24 * 2 ^ (argsOf m).tg) x := by
    intro x hx; rw [inRange_iff (by rw [e1]; omega), e1] at hx; rw [inRange_iff hsn]; omega
  have hql : ∀ x, InRange (q + BitVec.ofNat 64 (16 * len)) 16 x → InRange q (16 * (argsOf m).rc) x := by
    intro x hx; rw [inRange_iff (by rw [e2]; omega), e2] at hx; rw [inRange_iff hqn]; omega
  have hX' : ∀ x, X x → Xf SX m x ∧ NotW (tqW ++ lbW' ++ lnW) m d.dmem x ∧
      ¬InRange p (32768 * (argsOf m).items) x := by
    intro x hx
    rcases hX x hx with hx | hx | hx
    · have hk0 := hb.fx.cf.kept
      refine ⟨xf_of_fr hpre hSX (by omega) (by omega), ⟨fun o ho hx' => ?_, fun hi => ?_, fun h0 hi => ?_⟩,
        fun hi => ?_⟩
      · rcases ho with ho | ho | ho | ho
        · simp only [tqW, tq0W, lbW', lnW, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
            or_false] at ho
          omega
        · omega
        · omega
        · omega
      · have hl' := hb.mf.lb
        have := blk_out hpre hl' (by have := Nat.two_pow_pos (argsOf m).ld; omega)
        have hnw := hl'.nw
        unfold NoWrap at hnw
        rw [inRange_iff hnw] at hi
        omega_only [hi, hx, this, g.hB, g.hW, g.sp, hSX]
      · have hl' := hb.mf.rbk h0
        have := blk_out hpre hl' (by omega)
        have hnw := hl'.nw
        unfold NoWrap at hnw
        rw [inRange_iff hnw] at hi
        omega_only [hi, hx, this, g.hB, g.hW, g.sp, hSX]
      · have := blk_out hpre hb.cb.db (by have := (cwN hpre).c0; have := (cwN hpre).it; omega)
        rw [inRange_iff hpn] at hi
        omega_only [hi, hx, this, g.hB, g.hW, g.sp, hSX]
    · obtain ⟨h1, h2, -, h4⟩ := notB_sb hpre hSX hb hsk (l := tqW ++ lbW' ++ lnW) (by decide) (hsl x hx)
      exact ⟨h1, h2, h4⟩
    · have hx' := hql x hx
      refine ⟨(notTQ_blk hpre hSX hb.mf (l := tqW ++ lbW' ++ lnW) (by decide) hb.qb hb.qL hb.qR hx').1,
        (notTQ_blk hpre hSX hb.mf (l := tqW ++ lbW' ++ lnW) (by decide) hb.qb hb.qL hb.qR hx').2, fun hi => ?_⟩
      rw [inRange_iff hqn] at hx'
      rw [inRange_iff hpn] at hi
      omega
  have hTQ : ∀ x, X x → Xf SX m x ∧ NotTQ m d.dmem x := fun x hx =>
    ⟨(hX' x hx).1, (hX' x hx).2.1.sub fun _ ho => List.mem_append_left _ (List.mem_append_left _ ho)⟩
  have hnq : ∀ x, X x → ∀ e < len, ¬InRange (q + BitVec.ofNat 64 (16 * e)) 16 x := by
    intro x hx e he hi
    have he1 : (q + BitVec.ofNat 64 (16 * e)).toNat = q.toNat + 16 * e := toNat_add_ofNat _ _ (by omega)
    rw [inRange_iff (by rw [he1]; omega), he1] at hi
    rcases hX x hx with hx | hx | hx
    · omega_only [hi, hx, hqf, g.hB, g.hW, g.sp, hSX, he, hlen]
    · rw [inRange_iff (by rw [e1]; omega), e1] at hx; omega
    · rw [inRange_iff (by rw [e2]; omega), e2] at hx; omega
  refine ⟨⟨hb.keep hpre hSX hcf hf hk hlv hTQ hrg, hrsp, hl.cw.keep hpre hb.cb.db.nw hf fun x hx => (hX' x hx).2.2,
    hl.lt, tbl_keep hpre hSX (l := tqW ++ lbW' ++ lnW) (by decide) (by rfl) hl.tl hf fun x hx => (hX' x hx).2.1,
    hln, fun e he => ?_⟩, hsk.keep hpre hSX hf hk hlv fun x hx => (hTQ x hx).2,
    tbl_keep hpre hSX (l := tqW ++ lbW' ++ lnW) (by decide) (by rfl) h.tn hf fun x hx => (hX' x hx).2.1⟩
  rcases Nat.lt_or_ge e len with he' | he'
  · obtain ⟨r0, r8⟩ := hl.runs e he'
    have hw : ∀ o, o + 8 ≤ 16 → word d'.dmem (q + BitVec.ofNat 64 (16 * e + o)) =
        word d.dmem (q + BitVec.ofNat 64 (16 * e + o)) := fun o ho =>
      hf.word fun j hj hx => hnq _ hx e he' (by
        rw [← add_ofNat_add, show 16 * e + o + j = 16 * e + (o + j) by omega, add_ofNat_add _ (16 * e)]
        exact inRange_add (by unfold NoWrap; rw [toNat_add_ofNat _ _ (by omega)]; omega) (by omega))
    refine ⟨?_, by rw [hw 8 (by omega)]; exact r8⟩
    have := hw 0 (by omega)
    rw [Nat.add_zero] at this
    rw [this]; exact r0
  · obtain rfl : e = len := by omega
    exact ⟨he0, he8⟩

end

end

end X86.Pilot.WhirCommit
