module

public import X86.Pilot.WhirCommitPDTKit6

/-!
# `commit_words`: the block loop's facts through a walk writing a slab's `ChunksMut`

`notB_sb`: a byte of the slabs' block is off `TQ`'s frame words, the codeword's and the runs' blocks. `LB.walk2`:
through a walk with the frame as region 0 and part of the slabs' block as region 1, writing both.
-/

namespace X86.Pilot.WhirCommit

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel

@[expose] public section

section
variable [XHostV] [AllocModel]

theorem notB_sb {SX : Nat} {m : MachineData} {p q sb : BitVec 64} {d : MachineData} (hpre : Pre SX m)
    (hSX : 16 ≤ SX) (h : TB SX m p q d) (hs : SB m p q sb d.dmem) {l : List Nat}
    (hl8 : l.all (fun o => decide (o + 8 ≤ 864)) = true) {x : BitVec 64}
    (hx : InRange sb (24 * 2 ^ (argsOf m).tg) x) :
    Xf SX m x ∧ NotW l m d.dmem x ∧ ¬InRange q (16 * (argsOf m).rc) x ∧
      ¬InRange p (32768 * (argsOf m).items) x := by
  have hn := hs.bk.nw
  have hq := h.qb.nw
  have hp := h.cb.db.nw
  have aq := hs.sq
  have ap := hs.sp
  unfold NoWrap at hn hq hp
  unfold Apart at aq ap
  refine ⟨(notTQ_blk hpre hSX h.mf hl8 hs.bk hs.sL hs.sR hx).1, (notTQ_blk hpre hSX h.mf hl8 hs.bk hs.sL hs.sR hx).2,
    fun hi => ?_, fun hi => ?_⟩
  · rw [inRange_iff hn] at hx; rw [inRange_iff hq] at hi; omega
  · rw [inRange_iff hn] at hx; rw [inRange_iff hp] at hi; omega

/-- **`LB` through a walk** writing region 0 (the frame) and region 1 (`n` bytes at `a` in the slabs' block). -/
theorem LB.walk2 [Labels] {SX : Nat} {m : MachineData} {p q sb : BitVec 64} {b len : Nat} {d : MachineData}
    (hpre : Pre SX m) (hSX : 16 ≤ SX) (h : LB SX m p q b len d) (hs : SB m p q sb d.dmem) {a : BitVec 64} {n : Nat}
    (hin : sb.toNat ≤ a.toNat ∧ a.toNat + n ≤ sb.toNat + 24 * 2 ^ (argsOf m).tg) {vars : Nat → BitVec 64}
    {ret : BitVec 64} {S : SState} {st : MachineState} {lim : List (Nat × Nat × Nat)}
    (hm : Match (Env.ofMachine d [(B0 m, 1168), (a, n)] vars ret) S st.data)
    (hwf : (Env.ofMachine d [(B0 m, 1168), (a, n)] vars ret).WF) (hww : writesWithin S lim = true)
    (hl : lim.all (fun p => p.1 == 0 || (p.1 == 1 && decide (p.2.2 ≤ n))) = true)
    (hav : wordsAvoid ((ws m).map fun p => (p.1 + 16, p.2)) 0 1168 lim = true)
    (hw : limW (tqW ++ lbW) (lim.filter fun p => p.1 == 0) = true) (hrsp : rspOf st.data = G m)
    (hlen : len ≤ (argsOf m).rc) :
    LB SX m p q b len st.data ∧ SameOutside d.dmem st.data.dmem (fun x =>
      (∃ r ∈ lim.filter (fun p => p.1 == 0), (B0 m).toNat + r.2.1 ≤ x.toNat ∧ x.toNat < (B0 m).toNat + r.2.2) ∨
        InRange a n x) ∧ ∀ x, live st.data.dmem x = live d.dmem x := by
  have g := geo hpre hSX
  have hsn := hs.bk.nw
  unfold NoWrap at hsn
  have hk := h.tb.fx.cf.kept
  have hsf := blk_out hpre hs.bk (by have := Nat.two_pow_pos (argsOf m).tg; omega)
  have han : a.toNat + n ≤ 2 ^ 64 := by omega
  have hf2 : SameOutside d.dmem st.data.dmem (fun x =>
      (∃ r ∈ lim.filter (fun p => p.1 == 0), (B0 m).toNat + r.2.1 ≤ x.toNat ∧ x.toNat < (B0 m).toNat + r.2.2) ∨
        InRange a n x) := by
    refine (hm.sameOutside_within hwf hww).mono fun x ⟨r, hr, bb, sz, hb, h1, h2⟩ => ?_
    have hr' := List.all_eq_true.mp hl r hr
    simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq] at hr'
    simp only [Env.ofMachine_regions] at hb
    rcases hr' with h0 | ⟨h1', h2'⟩
    · rw [h0] at hb
      simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, -⟩ := hb
      exact .inl ⟨r, List.mem_filter.mpr ⟨hr, by simp [h0]⟩, h1, h2⟩
    · rw [h1'] at hb
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, -⟩ := hb
      right
      rw [inRange_iff han]
      omega
  have hf : SameOutside d.dmem st.data.dmem (fun x =>
      (∃ r ∈ lim.filter (fun p => p.1 == 0), (B0 m).toNat + r.2.1 ≤ x.toNat ∧ x.toNat < (B0 m).toNat + r.2.2) ∨
        InRange sb (24 * 2 ^ (argsOf m).tg) x) := hf2.mono fun x hx => hx.imp id fun hx => by
    rw [inRange_iff han] at hx; rw [inRange_iff hsn]; omega
  have hcf : CallFrame m (G m) (ws m) st.data := by
    have hw' : WordsAt d.dmem (B0 m) ((ws m).map fun p => (p.1 + 16, p.2)) := fun pp hp => by
      obtain ⟨qq, hq, rfl⟩ := List.mem_map.mp hp
      rw [← h.tb.fx.cf.words qq hq, G_off]
    have hap : ∀ r ∈ lim, r.1 ≠ 0 → ∀ bb sz', [(B0 m, 1168), (a, n)][r.1]? = some (bb, sz') →
        Apart bb r.2.2 (B0 m) 1168 := fun r hr h0 bb sz' hb => by
      have hr' := List.all_eq_true.mp hl r hr
      simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq] at hr'
      rcases hr' with h0' | ⟨h1', h2'⟩
      · exact absurd h0' h0
      · rw [h1'] at hb
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, -⟩ := hb
        unfold Apart
        omega_only [hin.1, hin.2, h2', hsf, g.hB, g.hW, g.sp, hSX]
    have hc : CallFrame d (B0 m) ((ws m).map fun p => (p.1 + 16, p.2)) st.data :=
      CallFrame.walk ⟨hw', rfl, Kept.refl _⟩ hm hwf hww (r := 0) (sz := 1168) List.getElem?_cons_zero hav hap
    refine ⟨fun qq hq => ?_, hm.df.trans h.tb.fx.cf.df, h.tb.fx.cf.kept.trans (hm.kept hwf)⟩
    rw [G_off]
    exact hc.words (qq.1 + 16, qq.2) (List.mem_map.mpr ⟨qq, hq, rfl⟩)
  have hw0 : limW (tqW ++ lbW) (lim.filter fun p => p.1 == 0) = true := hw
  have hlv0 : ∀ x, live st.data.dmem x = live d.dmem x := MallocKit.live_eq hf fun i hi hx => by
    have e : (base + BitVec.ofNat 64 i).toNat = base.toNat + i := toNat_add_ofNat _ _ (by omega_only [g.b0, hi])
    rcases hx with ⟨r, hr, h1, h2⟩ | hx
    · have := List.all_eq_true.mp hw0 r hr
      simp only [Bool.and_eq_true, decide_eq_true_eq] at this
      rw [e] at h1 h2
      omega_only [h1, h2, this.1, hi, g.hB, g.hW, g.sp, g.w0, g.wG, hSX]
    · have hrg := hs.bk.rg
      unfold Apart at hrg
      rw [inRange_iff hsn, e] at hx
      omega
  exact ⟨h.keep hpre hSX hcf hf (hm.kept hwf) (fun x _ => hlv0 x) hrsp hlen
    (fun x hx => hx.elim (fun h' => notB_lim hpre hSX h.tb hw0 h')
      (fun h' => notB_sb hpre hSX h.tb hs (by decide) h')) (rgOf hlv0 (hm.kept hwf)), hf2, hlv0⟩

end

end

end X86.Pilot.WhirCommit
