module

public import X86.Pilot.ADX9

/-!
# `aggregate_deferred_claims`'s exit: between the pushes

`hsF`: the vectors the exit frees, in the frees' order. `XP j H pre B c` (at directive `j`): what the pushes keep,
the hints `H` at 184 with blocks `B`, the challenges' block `c`, extra blocks `pre` (the value's). `xp_push`: `XP`
after `Hints::push`.
-/

namespace X86.Pilot.ADX

open X86 X86.Model X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ADModel X86.Pilot.ADCallees X86.Pilot.ADDefs X86.Pilot.ADCuts X86.Pilot.SampleVecModel
open X86.Pilot.ADKit X86.Pilot.ADCallPre X86.Pilot.ADGrind X86.Pilot.ADLow X86.Pilot.ADHigh X86.Pilot.STHPush

@[expose] public section

/-- The vectors the exit frees, in the frees' order. -/
def hsF (m : MachineData) : List (BitVec 64) := [fa m 80, fa m 208, fa m 128, fa m 104, sv m]

theorem hsF_hd {m : MachineData} :
    ∀ v ∈ hsF m, v = sv m ∨ ∃ o, v = fa m o ∧ 40 ≤ o ∧ o + 24 ≤ 1000 ∧ (o + 24 ≤ 184 ∨ 208 ≤ o) := by
  intro v hv
  simp only [hsF, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl
  · exact .inr ⟨80, rfl, by decide, by decide, by decide⟩
  · exact .inr ⟨208, rfl, by decide, by decide, by decide⟩
  · exact .inr ⟨128, rfl, by decide, by decide, by decide⟩
  · exact .inr ⟨104, rfl, by decide, by decide, by decide⟩
  · exact .inl rfl

section
variable [XHostV] [AllocModel] {K Kc D : Nat} {m : MachineData}

/-- **Between the pushes** (542 to 558). -/
structure XP (k K : Nat) (m : MachineData) (n j : Nat) (H : List Strm) (pre B : List (BitVec 64 × Nat))
    (c : BitVec 64 × Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + j)
  bd : Body K m st
  nonce : IsNonce (f1 (inOf m)) lamBits n
  rbp : st.data.regs.get64 .rbp = sv m
  r14 : st.data.regs.get64 .r14 = ptrAt st.data.dmem (fa m 128)
  val : st.data.regs.get64 .r12 ++ st.data.regs.get64 .r15 = (run gS (inOf m) n).value
  ws : WordsAt st.data.dmem (G m)
    [(16, ptrAt st.data.dmem (fa m 104)), (32, ptrAt st.data.dmem (fa m 208)), (152, outOf m)]
  hp : Heap K m st.data.dmem (hsF m) (pre ++ B ++ [c])
  exn : ∀ r ∈ pre ++ B ++ [c], r.2 ≠ 0 → Mapped st.data.dmem r.1 r.2 ∧ NoWrap r.1 r.2
  hh : HintsAt st.data.dmem (fa m 184) H
  hb : hBlksOf st.data.dmem (fa m 184) H = B
  cv : VecAt st.data.dmem (fa m 56) 16
  cs : vecV st.data.dmem (fa m 56) = (run gS (inOf m) n).chs
  hc : blkR st.data.dmem (fa m 56) 16 = c

/-- **`XP` after `Hints::push`** (hints at 184, the entry at frame offset `o`). -/
theorem xp_push (hpre : Pre K Kc m) {k n j : Nat} {st1 st2 : MachineState} {Hs : List Strm} {o : Nat}
    {c : BitVec 64 × Nat} {st : MachineState} (hB : Body K m st) {X : BitVec 64 → Prop}
    (hf1 : SameOutside st.data.dmem st1.data.dmem X)
    (hX : ∀ q, X q → Lo K m q ∨ m.dmem.get? q = none ∨ InRange (sBlk m).1 (sBlk m).2 q)
    (hk1 : Kept st.data.dmem st1.data.dmem) (hdf1 : st1.data.df = st.data.df)
    (hlv1 : ∀ q, live st1.data.dmem q = live st.data.dmem q) (hsp1 : rspOf st1.data = R0 m)
    (hn : IsNonce (f1 (inOf m)) lamBits n)
    (hH1 : Heap K m st1.data.dmem (hsF m)
      (blkR st1.data.dmem (fa m o) 16 :: hBlksOf st1.data.dmem (fa m 184) Hs ++ [c]))
    (hh1 : HintsAt st1.data.dmem (fa m 184) Hs) (hev1 : VecAt st1.data.dmem (fa m o) 16)
    (hcm : c.2 ≠ 0 → Mapped st1.data.dmem c.1 c.2 ∧ NoWrap c.1 c.2) (hcv : VecAt st1.data.dmem (fa m 56) 16)
    (hcs : vecV st1.data.dmem (fa m 56) = (run gS (inOf m) n).chs) (hcc : blkR st1.data.dmem (fa m 56) 16 = c)
    (hdi : reg st1.data .rdi = fa m 184) (hcx : reg st1.data .rcx = fa m o)
    (hbp : st1.data.regs.get64 .rbp = sv m) (h14 : st1.data.regs.get64 .r14 = ptrAt st1.data.dmem (fa m 128))
    (hval : st1.data.regs.get64 .r12 ++ st1.data.regs.get64 .r15 = (run gS (inOf m) n).value)
    (hws : WordsAt st1.data.dmem (G m)
      [(16, ptrAt st1.data.dmem (fa m 104)), (32, ptrAt st1.data.dmem (fa m 208)), (152, outOf m)])
    (hpc2 : st2.pc = Host.addrOf (k + j)) (hsp2 : rspOf st2.data = rspOf st1.data + 8#64)
    (hq : STHLv.Post Kc Hs st1.data st2.data) :
    XP k K m n j (hPush Hs (HPush.nameOf st1.data) (vecV st1.data.dmem (fa m o))) []
      (hBlksOf st2.data.dmem (fa m 184) (hPush Hs (HPush.nameOf st1.data) (vecV st1.data.dmem (fa m o)))) c st2 ∧
      ∀ r, calleeSaved r = true → reg st2.data r = reg st1.data r := by
  obtain ⟨hr0, h4, hal, hw4⟩ := r0_nat hpre
  obtain ⟨h1, h2, h3, hw, hg, hs', hr, h8⟩ := geo hpre
  have hL2 := hq.2.1
  have eH : HPush.hOf st1.data = fa m 184 := hdi
  have eE : HPush.eOf st1.data = fa m o := hcx
  simp only [eH, eE] at hL2
  obtain ⟨hB2, hH2, hh2, hfr, hbk, hcs2, hdf2⟩ :=
    push_after (pc' := st2.pc) hpre hB hf1 hX hk1 hdf1 hlv1 hsp1 hsF_hd hH1 hh1
    hev1 hcm hdi hcx hsp2 hq
  have hwd : ∀ o', o' + 8 ≤ 1000 → (o' + 8 ≤ 184 ∨ 208 ≤ o') →
      word st2.data.dmem (fa m o') = word st1.data.dmem (fa m o') := fun o' ho1 ho2 =>
    word_congr fun i hi => by
      have e := faI_nat hpre (o := o') (i := i) (by omega)
      have e0 := (fa_win hpre (o := 184) (n := 24) (by decide)).1
      exact hfr _ (by omega_only [e, hi]) (by omega_only [e, hi, hr, h4, ho1]) (by omega_only [e, e0, hi, ho2])
  have hpt : ∀ o', o' + 16 ≤ 1000 → (o' + 16 ≤ 184 ∨ 208 ≤ o') →
      ptrAt st2.data.dmem (fa m o') = ptrAt st1.data.dmem (fa m o') := fun o' ho1 ho2 => by
    unfold ptrAt; rw [fa_off]; exact hwd (o' + 8) (by omega) (by omega)
  have hkb : ∀ o', o' + 24 ≤ 1000 → (o' + 24 ≤ 184 ∨ 208 ≤ o') → KB st1.data.dmem st2.data.dmem (fa m o') 24 :=
    fun o' ho1 ho2 i hi => by
      have e := faI_nat hpre (o := o') (i := i) (by omega)
      have e0 := (fa_win hpre (o := 184) (n := 24) (by decide)).1
      exact hfr _ (by omega_only [e, hi]) (by omega_only [e, hi, hr, h4, ho1]) (by omega_only [e, e0, hi, ho2])
  obtain ⟨hcv2, hcs2', hcb2⟩ := vec_bk hcv (hkb 56 (by decide) (by decide)) (by rw [hcc]; exact hbk)
  refine ⟨⟨hpc2, hB2, hn, (hcs2 .rbp rfl).trans hbp, ?_, ?_, ?_, by simpa only [List.nil_append] using hH2,
    fun r hr h0 => ?_, hh2, rfl, hcv2, hcs2'.trans hcs, hcb2.trans hcc⟩, hcs2⟩
  · rw [hpt 128 (by decide) (by decide)]; exact (hcs2 .r14 rfl).trans h14
  · have a : st2.data.regs.get64 .r12 = st1.data.regs.get64 .r12 := hcs2 .r12 rfl
    have b : st2.data.regs.get64 .r15 = st1.data.regs.get64 .r15 := hcs2 .r15 rfl
    rw [a, b]; exact hval
  · rw [hpt 104 (by decide) (by decide), hpt 208 (by decide) (by decide)]
    intro p hp
    rw [← hws p hp]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact hwd 16 (by decide) (by decide)
    · exact hwd 32 (by decide) (by decide)
    · exact hwd 152 (by decide) (by decide)
  · simp only [List.nil_append, List.mem_append, List.mem_singleton] at hr
    rcases hr with hr | rfl
    · obtain ⟨a, b, -, -⟩ := hL2 r hr h0
      exact ⟨b, a⟩
    · obtain ⟨cm, cn⟩ := hcm h0
      exact ⟨fun i hi => by rw [(hbk h0).1 i hi]; exact cm i hi, cn⟩

end

end

end X86.Pilot.ADX
