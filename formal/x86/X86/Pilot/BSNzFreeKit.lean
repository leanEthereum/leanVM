module

public import X86.Pilot.BSNz38
public import X86.Pilot.BSNzFree
public import X86.Pilot.BSNzAlloc

/-!
# `deferred::bytecode_sums`: a cut through a walk to `free`

`free_cut`: from a cut's state (`NFix`), a walk writing only its return address at the frame's 8, then `free(p)` of a
block allocated since the entry: the continuation gets `NFix` again, the words outside `p`'s block, the registry and
`free`'s stack (`FreeAfter.wd`), the frame's words from 16 on (`fw`), and every other block allocated since the entry
with its words (`blk`, `bw`).
-/

namespace X86.Pilot.BS

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit

@[expose] public section

variable [XHostV] [AllocModel]

/-- What a cut keeps through a walk and `free(p)`. -/
structure FreeAfter (D : Nat) (m : MachineData) (d d2 : MachineData) (p : BitVec 64) (np : Nat) : Prop where
  nf : NFix D m d2
  wd : ∀ a : BitVec 64, a.toNat + 8 ≤ 2 ^ 64 → (a.toNat + 8 ≤ p.toNat ∨ p.toNat + np ≤ a.toNat) →
    (a.toNat + 8 ≤ base.toNat ∨ base.toNat + size ≤ a.toNat) →
    (a.toNat + 8 ≤ (rspOf m).toNat - 224 - stack ∨ (rspOf m).toNat - 216 ≤ a.toNat) → word d2.dmem a = word d.dmem a
  fw : ∀ o, 16 ≤ o → o + 8 ≤ 240 → word d2.dmem (B m + BitVec.ofNat 64 o) = word d.dmem (B m + BitVec.ofNat 64 o)
  blk : ∀ q n, NBlk m q n d.dmem → 0 < n → Apart q n p np → NBlk m q n d2.dmem
  bw : ∀ q n, NBlk m q n d.dmem → 0 < n → Apart q n p np → ∀ i, i + 8 ≤ n →
    word d2.dmem (q + BitVec.ofNat 64 i) = word d.dmem (q + BitVec.ofNat 64 i)

/-- **A walk writing the frame's 8, then `free(p)`**, from a cut. -/
theorem free_cut {k i : Nat} {env : Env} {st st1 : MachineState} {R : MachineState → Prop} {D : Nat}
    {m : MachineData} (hpre : Pre D m) (hfr : Spec (Labels.label "free") FreePre FreePost) (hnf : NFix D m st.data)
    (hk1 : Kept st.data.dmem st1.data.dmem)
    (hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (B m + BitVec.ofNat 64 8) 8))
    (hcf1 : CallFrame m (B m) (ws m) st1.data) (hpc1 : Stop.Ok env k st1 (.call "free" i))
    (hsp1 : rspOf st1.data = B m + BitVec.ofNat 64 8) {p : BitVec 64} {np : Nat} (hdi : reg st1.data .rdi = p)
    (hb : NBlk m p np st.data.dmem) (hn : 0 < np)
    (cont : ∀ st2, st2.pc = Host.addrOf (k + i) →
      (∀ r, calleeSaved r = true → st2.data.regs.get64 r = st1.data.regs.get64 r) →
      FreeAfter D m st.data st2.data p np → Eventually stepX R st2) : Eventually stepX R st1 := by
  obtain ⟨hB, hW, h0, h1⟩ := geo hpre
  obtain ⟨hBm, hBn, hBg⟩ := B_ok hpre
  have hk := hnf.cf.kept
  have hkm : Kept m.dmem st1.data.dmem := hk.trans hk1
  have hk0 : stack + 1248 ≤ Kw D + 224 := by unfold Kw; omega
  have hap := hb.apW hpre hn
  have hen := hb.fresh.1
  unfold NoWrap at hen
  unfold Apart at hap hBg
  have hf1B : SameOutside st.data.dmem st1.data.dmem (InRange (B m) 232) := hf1.mono fun q hq => by
    rw [inRange_iff (by rw [fa0 hpre (by decide)]; omega_only [h0, h1, hk0]), fa0 hpre (by decide)] at hq
    rw [inRange_iff (by omega_only [hB, h0, h1, hk0]), hB]
    omega_only [hq]
  have hl1 : ∀ q, live st1.data.dmem q = live st.data.dmem q := live_frame hpre hf1B
  have hb1 : NBlk m p np st1.data.dmem := hb.keep hk1 (hl1 p)
  have hw1 : ∀ a : BitVec 64, a.toNat + 8 ≤ 2 ^ 64 → (a.toNat + 8 ≤ (rspOf m).toNat - 224 ∨
      (rspOf m).toNat - 216 ≤ a.toNat) → word st1.data.dmem a = word st.data.dmem a := fun a ha ha' =>
    keepW hf1 ha fun q hq => by
      rw [inRange_iff (by rw [fa0 hpre (by decide)]; omega_only [h0, h1, hk0]), fa0 hpre (by decide)] at hq
      omega_only [hq, ha', h0, hk0]
  refine free_step hpre hfr hcf1 hpc1 hsp1 hdi hb1 hn
    fun st2 hpc2 hsp2 hcf2 hcs2 hfr2 hlv2 hko2 => cont st2 hpc2 hcs2 ?_
  have hw2 : ∀ a : BitVec 64, a.toNat + 8 ≤ 2 ^ 64 → (a.toNat + 8 ≤ p.toNat ∨ p.toNat + np ≤ a.toNat) →
      (a.toNat + 8 ≤ base.toNat ∨ base.toNat + size ≤ a.toNat) →
      (a.toNat + 8 ≤ (rspOf m).toNat - 224 - stack ∨ (rspOf m).toNat - 216 ≤ a.toNat) →
      word st2.data.dmem a = word st.data.dmem a := fun a ha h1' h2' h3' =>
    (free_keepW hpre hsp1 hb.fresh.1 hfr2 ha h1' h2' (by omega_only [h3'])).trans
      (hw1 a ha (by omega_only [h3']))
  have hfw : ∀ o, 16 ≤ o → o + 8 ≤ 240 →
      word st2.data.dmem (B m + BitVec.ofNat 64 o) = word st.data.dmem (B m + BitVec.ofNat 64 o) := fun o ho1 ho2 => by
    have e1 := fa0 hpre (o := o) (by omega_only [ho2])
    refine hw2 _ (by omega_only [e1, h0, h1, ho2, hk0]) ?_ ?_ ?_
    · rw [e1]; omega_only [hap, hW, h0, hk0, ho2]
    · rw [e1]; rw [hB] at hBg; omega_only [hBg, h0, hk0, ho2]
    · rw [e1]; omega_only [h0, hk0, ho1]
  have hne : ∀ q, (m.dmem.get? q).isSome → q ≠ p := fun q hq he => by
    have := hb.fresh.2.1 0 hn
    rw [BitVec.add_zero, ← he] at this
    rw [this] at hq
    exact absurd hq (by decide)
  have hblk : ∀ q n, NBlk m q n st.data.dmem → 0 < n → Apart q n p np → NBlk m q n st2.data.dmem :=
    fun q n hq hn' hqp => by
      have hqn := hq.fresh.1
      have hqp' := hqp
      unfold NoWrap at hqn
      unfold Apart at hqp'
      have hqe : q ≠ p := fun he => by rw [he] at hqp'; omega_only [hqp', hn, hn']
      refine ⟨hq.ne, ⟨hq.fresh.1, hq.fresh.2.1, fun j hj => hko2 _ (fun hx => ?_)
        (hq.fresh.2.2.1.of_kept hk1 j hj), hq.fresh.2.2.2⟩, (hlv2 q hqe).trans ((hl1 q).trans hq.lv)⟩
      rw [inRange_iff hen, toNat_add_ofNat _ _ (by omega_only [hqn, hj])] at hx
      omega_only [hx, hqp', hj]
  refine ⟨⟨hsp2, hcf2, ?_, ?_, (hfw 80 (by decide) (by decide)).trans hnf.out⟩, hw2, hfw, hblk, ?_⟩
  · refine ((hnf.fr.trans hf1B).trans hfr2).mono fun q hq => ?_
    rcases hq with ((hq | hq) | hq | hq | hq)
    · exact hq
    · exact .inl (frame_in hpre hq)
    · exact .inr (.inr (fresh_in hb.fresh hq))
    · exact .inr (.inl hq)
    · obtain ⟨hwn', -, -, -⟩ := win_ok hpre hkm hsp1
      refine .inl ?_
      rw [inRange_iff (by omega_only [hwn', h0, h1, hk0]), hwn'] at hq
      rw [inRange_iff (by omega_only [hW, h0, h1, hk0]), hW]
      omega_only [hq, h0, hk0]
  · intro q hq
    rw [hlv2 q (hne q hq), hl1 q]
    exact hnf.lv q hq
  · intro q n hq hn' hqp j hj
    have hqn := hq.fresh.1
    have hqg := hq.fresh.2.2.2
    have hqw := hq.apW hpre hn'
    unfold NoWrap at hqn
    unfold Apart at hqp hqg hqw
    have ea : (q + BitVec.ofNat 64 j).toNat = q.toNat + j := toNat_add_ofNat _ _ (by omega_only [hqn, hj])
    exact hw2 _ (by omega_only [ea, hqn, hj]) (by rw [ea]; omega_only [hqp, hj])
      (by rw [ea]; omega_only [hqg, hj]) (by rw [ea]; omega_only [hqw, hW, h0, hk0, hj])

omit [XHostV] [AllocModel] in
/-- A header through steps keeping the frame's words from 16 on. -/
theorem Hd.fw {m : MachineData} {o c : Nat} {p : BitVec 64} {l : Nat} {d d2 : DataMem} (h : Hd m o c p l d)
    (fw : ∀ o, 16 ≤ o → o + 8 ≤ 240 → word d2 (B m + BitVec.ofNat 64 o) = word d (B m + BitVec.ofNat 64 o))
    (h1 : 16 ≤ o) (h2 : o + 24 ≤ 240) : Hd m o c p l d2 :=
  ⟨(fw o h1 (by omega)).trans h.1, (fw (o + 8) (by omega) (by omega)).trans h.2.1,
    (fw (o + 16) (by omega) (by omega)).trans h.2.2⟩

omit [XHostV] in
/-- The weights through `free` of a block apart from them. -/
theorem Wts.free {D : Nat} {m : MachineData} {w : BitVec 64} {d d2 : MachineData} {p : BitVec 64} {np : Nat}
    (h : Wts m w d.dmem) (fa : FreeAfter D m d d2 p np) (hn : 0 < nW m) (hap : Apart w (16 * nW m) p np) :
    Wts m w d2.dmem :=
  ⟨h.hd.fw fa.fw (by decide) (by decide), fa.blk w _ h.bk (by omega) hap, fun i hi j hj =>
    (fa.bw w _ h.bk (by omega) hap _ (by omega)).trans (h.val i hi j hj)⟩

omit [XHostV] in
/-- Slot values through `free` of a block apart from them. -/
theorem AccV.free {D : Nat} {m : MachineData} {a : BitVec 64} {d d2 : MachineData} {p : BitVec 64} {np : Nat}
    {c : Nat → Nat → BitVec 64} (h : AccV a d.dmem c) (fa : FreeAfter D m d d2 p np) (hb : NBlk m a 32768 d.dmem)
    (hap : Apart a 32768 p np) : AccV a d2.dmem c := fun t ht j hj =>
  (fa.bw a _ hb (by decide) hap _ (by omega)).trans (h t ht j hj)

end

end X86.Pilot.BS
