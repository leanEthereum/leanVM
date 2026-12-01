module

public import X86.Pilot.StackOpenBasis479P
public import X86.Pilot.StackOpenBasis442

/-!
# `stack_open::open`'s basis: the rows' cuts through a step writing the stack below frame 80

`rk_stk`: a step writing only stack bytes and keeping the frame from 80 keeps `FixB`, the table (`TabR`), `gamma`'s
vector (header, elements, ownership), the base and the blocks `InBlk` reads.
-/

namespace X86.Pilot.StackOpenBasis

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Cfg
  X86.Pilot.StackOpenModel X86.Pilot.StackOpenDefs X86.Pilot.StackOpenCuts X86.Pilot.StackOpenPs
  X86.Pilot.StackOpenSpec X86.Pilot.StackOpenHead X86.Pilot.StackOpenBasis309

@[expose] public section

section
variable [XHostV] [AllocModel]

omit [XHostV] [AllocModel] in
/-- A frame range from 80 is in the one from 80. -/
theorem inR80 {m : MachineData} {o n : Nat} (h1 : 80 ≤ o) (h2 : o + n ≤ 5424) {q : BitVec 64}
    (hq : InRange (at' (B m) o) n q) : InRange (at' (B m) 80) 5344 q := by
  rw [show at' (B m) o = at' (at' (B m) 80) (o - 80) by rw [at2]; congr 2; omega] at hq
  exact inR_shift hq (by omega)

/-- **The rows' cuts' memory through a step writing stack bytes below frame 80.** -/
theorem rk_stk {C : Callees} {K : Nat} {m : MachineData} (hpre : Pre C K m) {lam : V} {phi : List V} {c l : Nat}
    {st st1 : MachineState} (fx : FixB C K m lam phi st) (tb : TabR m lam c l st.data.dmem)
    (gO : OwnV m st.data.dmem (at' (B m) 688) 16)
    (base : ∃ sb, BaseA C K m lam phi sb st ∧
      ∀ q, InBlk st.data.dmem (at' (B m) 688) 16 q → sb.data.dmem.get? q = none)
    (hf : SameOutside st.data.dmem st1.data.dmem (InStk K m)) (hk : Kept st.data.dmem st1.data.dmem)
    (hsp : rspOf st1.data = B m) (hcf : CallFrame (mE m) (B m) (svWs m) st1.data)
    (kF : ∀ q, InRange (at' (B m) 80) 5344 q → st1.data.dmem.get? q = st.data.dmem.get? q) :
    FixB C K m lam phi st1 ∧ TabR m lam c l st1.data.dmem ∧ OwnV m st1.data.dmem (at' (B m) 688) 16 ∧
      vecE st1.data.dmem (at' (B m) 688) = vecE st.data.dmem (at' (B m) 688) ∧
      lenAt st1.data.dmem (at' (B m) 688) = lenAt st.data.dmem (at' (B m) 688) ∧
      ptrAt st1.data.dmem (at' (B m) 688) = ptrAt st.data.dmem (at' (B m) 688) ∧
      word st1.data.dmem (at' (B m) 688) = word st.data.dmem (at' (B m) 688) ∧
      ptrAt st1.data.dmem (at' (B m) 560) = ptrAt st.data.dmem (at' (B m) 560) ∧
      lenAt st1.data.dmem (at' (B m) 560) = lenAt st.data.dmem (at' (B m) 560) ∧
      ptrAt st1.data.dmem (at' (B m) 1128) = ptrAt st.data.dmem (at' (B m) 1128) ∧
      InBlk st1.data.dmem (at' (B m) 688) 16 = InBlk st.data.dmem (at' (B m) 688) 16 ∧
      InBlk st1.data.dmem (at' (B m) 560) 16 = InBlk st.data.dmem (at' (B m) 560) 16 ∧
      (∃ sb, BaseA C K m lam phi sb st1 ∧
        ∀ q, InBlk st1.data.dmem (at' (B m) 688) 16 q → sb.data.dmem.get? q = none) := by
  have hl1 : ∀ q, live st1.data.dmem q = live st.data.dmem q := live_stk hpre hf
  have hfW : SameOutside st.data.dmem st1.data.dmem (WrC K m st.data.dmem) := hf.mono fun q h => .inl h
  have hri : Alloc.RegInv st1.data.dmem := Reg0Alloc.regInv_same fx.bd.ri hl1 hk
  have kB : ∀ o n, 80 ≤ o → o + n ≤ 5424 → ∀ q, InRange (at' (B m) o) n q →
      st1.data.dmem.get? q = st.data.dmem.get? q := fun o n h1 h2 q hq => kF q (inR80 h1 h2 hq)
  have kZ : ∀ o, 80 ≤ o → o + 8 ≤ 5424 → word st1.data.dmem (at' (B m) o) = word st.data.dmem (at' (B m) o) :=
    fun o h1 h2 => by
    obtain ⟨-, fN, -⟩ := frameP hpre (o := o) (n := 8) h2 (by decide)
    exact word_congr fun j hj => kB o 8 h1 h2 _ (inRange_add fN hj)
  have kw : ∀ o, KeepB o → o ≠ 64 → o ≠ 96 → word st1.data.dmem (at' (B m) o) = word st.data.dmem (at' (B m) o) :=
    fun o ho h64 _ => by
    have h := keepB_ex ho h64
    have h' := keepB_le ho
    exact kZ o (by omega) (by omega)
  have k1128 := kB 1128 24 (by decide) (by decide)
  have k560 := kB 560 24 (by decide) (by decide)
  have k688 := kB 688 24 (by decide) (by decide)
  have fx1 := FixB.moveW hpre fx hfW hk hsp hcf (fun q _ => hl1 q) hri kw (kZ 136 (by decide) (by decide))
    (kZ 624 (by decide) (by decide)) k1128
  obtain ⟨own1, t1⟩ := terms_keepC hpre tb.own tb.terms rfl hfW hk (fun q _ => hl1 q)
    (kB 304 80 (by decide) (by decide))
  obtain ⟨aO1, ael⟩ := OwnV.keepC hpre tb.aO (by decide) hfW hk (fun q _ => hl1 q) k560
  obtain ⟨gO1, gel⟩ := OwnV.keepC hpre gO (by decide) hfW hk (fun q _ => hl1 q) k688
  obtain ⟨p1128, -⟩ := hdr_in (a := at' (B m) 1128) (o := 0) (by decide) k1128
  obtain ⟨p560, l560⟩ := hdr_in (a := at' (B m) 560) (o := 0) (by decide) k560
  obtain ⟨p688, l688⟩ := hdr_in (a := at' (B m) 688) (o := 0) (by decide) k688
  rw [show at' (at' (B m) 1128) 0 = at' (B m) 1128 from BitVec.add_zero _] at p1128
  rw [show at' (at' (B m) 560) 0 = at' (B m) 560 from BitVec.add_zero _] at p560 l560
  rw [show at' (at' (B m) 688) 0 = at' (B m) 688 from BitVec.add_zero _] at p688 l688
  have w688 := kZ 688 (by decide) (by decide)
  have bG : InBlk st1.data.dmem (at' (B m) 688) 16 = InBlk st.data.dmem (at' (B m) 688) 16 := by
    unfold InBlk capAt; rw [p688, w688]
  have bA : InBlk st1.data.dmem (at' (B m) 560) 16 = InBlk st.data.dmem (at' (B m) 560) 16 := by
    unfold InBlk capAt; rw [p560, kZ 560 (by decide) (by decide)]
  obtain ⟨sb, hb, hg⟩ := base
  have kb : ∀ q, InRange (at' (B m) 1128) 24 q ∨ InRange (at' (B m) 304) 24 q ∨ InRange (at' (B m) 352) 24 q →
      st1.data.dmem.get? q = st.data.dmem.get? q := fun q hq => by
    rcases hq with hq | hq | hq
    · exact k1128 q hq
    · exact kB 304 24 (by decide) (by decide) q hq
    · exact kB 352 24 (by decide) (by decide) q hq
  have s1 := hb.since.step (hfW.mono fun q h => .inl h) (fun q _ h => hk q h) (fun q _ => hl1 q) kw
    (kZ 136 (by decide) (by decide)) (kZ 624 (by decide) (by decide)) kb
  refine ⟨fx1, ⟨t1, own1, (vecE_keep tb.aO.vec k560 ael).trans tb.aV, aO1, (kZ 80 (by decide) (by decide)).trans
    tb.w80⟩, gO1, vecE_keep gO.vec k688 gel, l688, p688, w688, p560, l560, p1128, bG, bA,
    ⟨sb, ⟨hb.fx, hb.terms, hb.own, s1, fun q hq => (kB 304 80 (by decide) (by decide) q hq).trans (hb.kt q hq),
      fun q hq => hb.aF q (by rw [← bA]; exact hq)⟩,
      fun q hq => hg q (by rw [← bG]; exact hq)⟩⟩

omit [AllocModel] in
/-- **`RowW` through a change** keeping its frame words, the powers' and `A`'s headers and `lambda_c`'s low word. -/
theorem RowW.keep {m : MachineData} {c : Nat} {d d' : DataMem} (h : RowW m c d)
    (hw : ∀ o, o = 8 ∨ o = 16 ∨ o = 24 ∨ o = 48 ∨ o = 56 ∨ o = 64 ∨ o = 96 ∨ o = 128 →
      word d' (at' (B m) o) = word d (at' (B m) o))
    (p1128 : ptrAt d' (at' (B m) 1128) = ptrAt d (at' (B m) 1128))
    (p560 : ptrAt d' (at' (B m) 560) = ptrAt d (at' (B m) 560))
    (l560 : lenAt d' (at' (B m) 560) = lenAt d (at' (B m) 560))
    (hl : word d' (at' (ptrAt d (at' (B m) 1128)) (16 * (nPts m + c))) =
      word d (at' (ptrAt d (at' (B m) 1128)) (16 * (nPts m + c)))) : RowW m c d' := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hw 128 (by simp), h.w128, p1128]
  · rw [hw 48 (by simp)]; exact h.w48
  · rw [hw 64 (by simp), h.w64, p560]
  · rw [hw 24 (by simp), h.w24, l560]
  · rw [hw 16 (by simp)]; exact h.w16
  · rw [hw 96 (by simp)]; exact h.w96
  · rw [hw 56 (by simp)]; exact h.w56
  · rw [hw 8 (by simp), h.w8, p1128, hl]

/-- **`lambda_c`'s words through stack writes.** -/
theorem lamW_stk {C : Callees} {K : Nat} {m : MachineData} (hpre : Pre C K m) {lam : V} {phi : List V} {c : Nat}
    {st st1 : MachineState} (fx : FixB C K m lam phi st) (hc : c < clN m + 1)
    (hf : SameOutside st.data.dmem st1.data.dmem (InStk K m)) {o : Nat} (ho : o + 8 ≤ 16) :
    word st1.data.dmem (at' (lamP m st.data.dmem c) o) = word st.data.dmem (at' (lamP m st.data.dmem c) o) := by
  obtain ⟨-, lN, lE, -⟩ := lam_blk fx hc
  refine word_congr fun j hj => hf _ fun h => ?_
  have hq : InRange (lamP m st.data.dmem c) 16 (at' (lamP m st.data.dmem c) o + BitVec.ofNat 64 j) := by
    rw [show at' (lamP m st.data.dmem c) o + BitVec.ofNat 64 j = lamP m st.data.dmem c + BitVec.ofNat 64 (o + j) by
      simp only [at']; rw [BitVec.add_assoc, ← BitVec.ofNat_add]]
    exact inRange_add lN (by omega)
  have := inStk_mE hpre h
  rw [lE _ hq] at this
  exact absurd this (by decide)

end

end

end X86.Pilot.StackOpenBasis
