module

public import X86.Pilot.BSNzFreeKit

/-!
# `deferred::bytecode_sums`: a cut through a walk to `__rust_alloc`

`alloc_cut`: from a cut's state (`NFix`), a walk writing only its return address at the frame's 8, then
`__rust_alloc(n, 8)`: the continuation gets `NFix` again, the frame's words from 16 on, the new block (`NBlk`), every
block allocated since the entry with its words, apart from the new one (`AllocAfter`).
-/

namespace X86.Pilot.BS

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit

@[expose] public section

variable [XHostV] [AllocModel]

/-- What a cut keeps through a walk and `__rust_alloc`, the new block `p`. -/
structure AllocAfter (D : Nat) (m : MachineData) (d d2 : MachineData) (p : BitVec 64) (np : Nat) : Prop where
  nf : NFix D m d2
  fw : ∀ o, 16 ≤ o → o + 8 ≤ 240 → word d2.dmem (B m + BitVec.ofNat 64 o) = word d.dmem (B m + BitVec.ofNat 64 o)
  bk : NBlk m p np d2.dmem
  blk : ∀ q n, NBlk m q n d.dmem → 0 < n → NBlk m q n d2.dmem
  ap : ∀ q n, NBlk m q n d.dmem → 0 < n → Apart p np q n
  bw : ∀ q n, NBlk m q n d.dmem → 0 < n → ∀ i, i + 8 ≤ n →
    word d2.dmem (q + BitVec.ofNat 64 i) = word d.dmem (q + BitVec.ofNat 64 i)

/-- **A walk writing the frame's 8, then `__rust_alloc(n, 8)`**, from a cut. -/
theorem alloc_cut {k i : Nat} {env : Env} {st st1 : MachineState} {R : MachineState → Prop} {D : Nat}
    {m : MachineData} (hpre : Pre D m) (hra : Spec (Labels.label raL) RustAlloc.Pre (NonNull RustAlloc.Post))
    (hnf : NFix D m st.data) (hk1 : Kept st.data.dmem st1.data.dmem)
    (hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (B m + BitVec.ofNat 64 8) 8))
    (hcf1 : CallFrame m (B m) (ws m) st1.data) (hpc1 : Stop.Ok env k st1 (.call raL i))
    (hsp1 : rspOf st1.data = B m + BitVec.ofNat 64 8) {n : Nat} (hdi : (reg st1.data .rdi).toNat = n)
    (hsi : reg st1.data .rsi = BitVec.ofNat 64 8) (hn : 0 < n)
    (cont : ∀ st2, st2.pc = Host.addrOf (k + i) →
      (∀ r, calleeSaved r = true → st2.data.regs.get64 r = st1.data.regs.get64 r) →
      AllocAfter D m st.data st2.data (reg st2.data .rax) n → Eventually stepX R st2) : Eventually stepX R st1 := by
  obtain ⟨hB, hW, h0, h1⟩ := geo hpre
  obtain ⟨hBm, hBn, hBg⟩ := B_ok hpre
  have hk := hnf.cf.kept
  have hkm : Kept m.dmem st1.data.dmem := hk.trans hk1
  have hk0 : stack + 1248 ≤ Kw D + 224 := by unfold Kw; omega
  have hf1B : SameOutside st.data.dmem st1.data.dmem (InRange (B m) 232) := hf1.mono fun q hq => by
    rw [inRange_iff (by rw [fa0 hpre (by decide)]; omega_only [h0, h1, hk0]), fa0 hpre (by decide)] at hq
    rw [inRange_iff (by omega_only [hB, h0, h1, hk0]), hB]
    omega_only [hq]
  have hl1 : ∀ q, live st1.data.dmem q = live st.data.dmem q := live_frame hpre hf1B
  have hw1 : ∀ a : BitVec 64, a.toNat + 8 ≤ 2 ^ 64 → (a.toNat + 8 ≤ (rspOf m).toNat - 224 ∨
      (rspOf m).toNat - 216 ≤ a.toNat) → word st1.data.dmem a = word st.data.dmem a := fun a ha ha' =>
    keepW hf1 ha fun q hq => by
      rw [inRange_iff (by rw [fa0 hpre (by decide)]; omega_only [h0, h1, hk0]), fa0 hpre (by decide)] at hq
      omega_only [hq, ha', h0, hk0]
  refine ralloc_step hpre hra hcf1 hpc1 hsp1 hdi hsi hn
    fun st2 hpc2 hsp2 hcf2 hcs2 hbk hfr2 hlv2 hk2 hF hwn2 => cont st2 hpc2 hcs2 ?_
  have hfw : ∀ o, 16 ≤ o → o + 8 ≤ 240 →
      word st2.data.dmem (B m + BitVec.ofNat 64 o) = word st.data.dmem (B m + BitVec.ofNat 64 o) := fun o ho1 ho2 => by
    have e1 := fa0 hpre (o := o) (by omega_only [ho2])
    rw [alloc_fword hpre hbk hfr2 hwn2 (by omega_only [ho1]) ho2]
    exact hw1 _ (by omega_only [e1, h0, h1, ho2, hk0]) (by rw [e1]; omega_only [h0, hk0, ho1])
  have hmq : ∀ q n, NBlk m q n st.data.dmem → 0 < n → Mapped st1.data.dmem q n := fun q n hq _ =>
    hq.fresh.2.2.1.of_kept hk1
  have hap : ∀ q n0, NBlk m q n0 st.data.dmem → 0 < n0 → Apart (reg st2.data .rax) n q n0 := fun q n0 hq hn0 =>
    fresh_apart hF hn (hmq q n0 hq hn0) hn0 hq.fresh.1
  refine ⟨⟨hsp2, hcf2, ?_, ?_, (hfw 80 (by decide) (by decide)).trans hnf.out⟩, hfw, hbk, fun q n0 hq hn0 => ?_, hap,
    fun q n0 hq hn0 j hj => ?_⟩
  · refine ((hnf.fr.trans hf1B).trans hfr2).mono fun q hq => ?_
    rcases hq with ((hq | hq) | hq | hq | hq)
    · exact hq
    · exact .inl (frame_in hpre hq)
    · exact .inr (.inr (fresh_in hbk.fresh hq))
    · exact .inr (.inl hq)
    · refine .inl ?_
      rw [inRange_iff (by omega_only [hwn2, h0, h1, hk0]), hwn2] at hq
      rw [inRange_iff (by omega_only [hW, h0, h1, hk0]), hW]
      omega_only [hq, h0, hk0]
  · intro q hq
    rw [hlv2 q (hkm q hq), hl1 q]
    exact hnf.lv q hq
  · have hq0 : (st1.data.dmem.get? q).isSome := by
      have := hmq q n0 hq hn0 0 hn0
      rwa [BitVec.add_zero] at this
    exact ⟨hq.ne, ⟨hq.fresh.1, hq.fresh.2.1, hq.fresh.2.2.1.of_kept (hk1.trans hk2), hq.fresh.2.2.2⟩,
      (hlv2 q hq0).trans ((hl1 q).trans hq.lv)⟩
  · have hqn := hq.fresh.1
    have hqg := hq.fresh.2.2.2
    have hqw := hq.apW hpre hn0
    have hpq := hap q n0 hq hn0
    have b0 := base_nw (self := ‹AllocModel›)
    have hbn := hbk.fresh.1
    unfold NoWrap at hqn b0 hbn
    unfold Apart at hqg hqw hpq
    have ea : (q + BitVec.ofNat 64 j).toNat = q.toNat + j := toNat_add_ofNat _ _ (by omega_only [hqn, hj])
    have e2 : word st2.data.dmem (q + BitVec.ofNat 64 j) = word st1.data.dmem (q + BitVec.ofNat 64 j) := by
      refine keepW hfr2 (by omega_only [ea, hqn, hj]) fun x hx => ?_
      rw [ea]
      rcases hx with hx | hx | hx
      · rw [inRange_iff hbn] at hx; omega_only [hx, hpq, hj]
      · rw [inRange_iff b0] at hx; omega_only [hx, hqg, hj]
      · rw [inRange_iff (by omega_only [hwn2, h0, h1, hk0]), hwn2] at hx
        omega_only [hx, hqw, hW, h0, hk0, hj]
    rw [e2]
    exact hw1 _ (by omega_only [ea, hqn, hj]) (by rw [ea]; omega_only [hqw, hW, h0, hk0, hj])

omit [XHostV] in
/-- The weights through `__rust_alloc`. -/
theorem Wts.alloc {D : Nat} {m : MachineData} {w : BitVec 64} {d d2 : MachineData} {p : BitVec 64} {np : Nat}
    (h : Wts m w d.dmem) (aa : AllocAfter D m d d2 p np) (hn : 0 < nW m) : Wts m w d2.dmem :=
  ⟨h.hd.fw aa.fw (by decide) (by decide), aa.blk w _ h.bk (by omega), fun i hi j hj =>
    (aa.bw w _ h.bk (by omega) _ (by omega)).trans (h.val i hi j hj)⟩

omit [XHostV] in
/-- Slot values through `__rust_alloc`. -/
theorem AccV.alloc {D : Nat} {m : MachineData} {a : BitVec 64} {d d2 : MachineData} {p : BitVec 64} {np : Nat}
    {c : Nat → Nat → BitVec 64} (h : AccV a d.dmem c) (aa : AllocAfter D m d d2 p np) (hb : NBlk m a 32768 d.dmem) :
    AccV a d2.dmem c := fun t ht j hj =>
  (aa.bw a _ hb (by decide) _ (by omega)).trans (h t ht j hj)

end

end X86.Pilot.BS
