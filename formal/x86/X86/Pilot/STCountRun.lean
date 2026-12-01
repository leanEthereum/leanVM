module

public import X86.Pilot.STCountSpec
public import X86.Pilot.AllocZeroed
public meta import X86.Code.F.Push_count_d778356d
public meta import X86.Sym

/-!
# `Hints::push_count`: from `g_pow`'s return

`mid`: walk `wC` (the block's two words, the header) to `Hints::push`, `KC` at its call; `tail`: walk `wD`, the pops,
the frame's words kept across `Hints::push` by `STKAt.after`.
-/

namespace X86.Pilot.STCount

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.STKAt
  X86.Pilot.STCountWalks X86.Code.F.Push_count_d778356d

@[expose] public section

variable [AllocModel] [XHostV]

/-- From `Hints::push`'s return: the pops, the return. -/
theorem tail {k : Nat} (hp : Placed code k) {m m4 : MachineData} (hpre : Pre m) {p : BitVec 64} (hKC : KC m m4 p)
    (hcf : CallFrame m (R 80 m) (ws m) m4) (hbp : reg m4 .rbp = reg m .rbp) (hdf : m4.df = m.df)
    {st5 : MachineState} (hpc : st5.pc = Host.addrOf (k + 29)) (hsp : rspOf st5.data = R 80 m + 8#64)
    (hq : STPush.PostF m4 st5.data) :
    Eventually stepX (fun st => st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post m st.data) st5 := by
  have hs := hpre.stk
  obtain ⟨-, hRn⟩ := (Stk.mono hs (by omega) : Stk 80 m).frame
  have hq' := hq
  obtain ⟨⟨_, _, _, _, _, hcs, _, hdf5⟩, hfP⟩ := hq'
  obtain ⟨hRm5, hwa⟩ := after hKC hs hpre.far hfP
  have hws5 : WordsAt st5.data.dmem (R 80 m) (ws m) := hwa (ws m) (fun q hq => by
    simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> simp) hcf.words
  let ED := Env.ofMachine st5.data [(R 80 m, 88)] (fun _ => 0) 0
  have hwfD : ED.WF := Env.wf_of ⟨⟨hRm5, hRn⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hmD : Match ED SD st5.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hsp.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
  ok_split wD_ok with hspD hpopD hwwD hrD
  have hw5 : ∀ {o : Nat} {v : BitVec 64}, (o, v) ∈ ws m → word st5.data.dmem (R 80 m + BitVec.ofNat 64 o) = v :=
    fun h => hws5 _ h
  refine walk_then hp wD hwfD (by walk_ret) hpc hmD ⟨fun st6 ⟨hm6, _, hpc6⟩ => .done _ ?_, trivial⟩
  refine ⟨exit_ret (r := 0) rfl hRm5 (o := 80) (by decide) (hw5 (by simp [ws])) hpc6,
    exit_rsp hm6 rfl hspD (k := 88) (by rw [← r_add 80 m, BitVec.add_assoc, ← BitVec.ofNat_add]),
    m4, p, st5.data, hKC, hq,
    (hm6.sameOutside_within hwfD hwwD).mono fun q ⟨pr, hpr, _⟩ => by simp at hpr,
    exit_saved hm6 rfl hRm5 hpopD (fun p hp => ?_) (fun q hq hn => ?_), hm6.df.trans (hdf5.trans hdf)⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide, hw5 (by simp [ws])⟩
    · exact ⟨by decide, hw5 (by simp [ws])⟩
    · exact ⟨by decide, hw5 (by simp [ws])⟩
    · exact ⟨by decide, hw5 (by simp [ws])⟩
    · exact ⟨by decide, hw5 (by simp [ws])⟩
  · have := calleeSaved_mem hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd (by simp) hn
    · exact (hcs .rbp rfl).trans hbp
    · exact absurd (by simp) hn
    · exact absurd (by simp) hn
    · exact absurd (by simp) hn
    · exact absurd (by simp) hn

/-- **Back from `g_pow`** (directive 18): the block `p` fresh since the entry, RAX `g_pow(n)`, the registers
`wC` reads the entry's; walk `wC` to `Hints::push`, then `tail`. -/
theorem mid {k : Nat} (hp : Placed code k) (hpu : Spec (Labels.label pushL) STPush.Pre STPush.PostF)
    {m : MachineData} (hpre : Pre m) {p : BitVec 64} (hp0 : p ≠ 0) (h16 : p.toNat % 16 = 0) {st3 : MachineState}
    (hpc3 : st3.pc = Host.addrOf (k + 18)) (hsp3 : rspOf st3.data = R 80 m + BitVec.ofNat 64 8)
    (hF : Fresh m.dmem st3.data.dmem p 16) (hadd : Adds m.dmem st3.data.dmem p 16)
    (hfr : SameOutside m.dmem st3.data.dmem (fun q => InRange p 16 q ∨ InRange base size q ∨
      InRange (W (80 + 328) m) (stack + (80 + 328)) q)) (hk3 : Kept m.dmem st3.data.dmem)
    (hcf3 : CallFrame m (R 80 m) (ws m) st3.data) (h12 : reg st3.data .r12 = p)
    (hax : reg st3.data .rax = cntW m.dmem (nOf m)) (h15 : reg st3.data .r15 = reg m .rdi)
    (h14 : reg st3.data .r14 = reg m .rsi) (hbx : reg st3.data .rbx = reg m .rdx)
    (hbp : reg st3.data .rbp = reg m .rbp) :
    Eventually stepX (fun st => st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post m st.data) st3 := by
  have hs := hpre.stk
  have hs80 : Stk 80 m := Stk.mono hs (by omega)
  obtain ⟨hRm, hRn⟩ := hs80.frame
  have hRG := hs80.frameG
  have hR : (R 80 m).toNat = (rspOf m).toNat - 80 := hs80.nat.2
  obtain ⟨hWb, -⟩ := hs.nat
  have hs0 := hs.sp
  have w0 := hs.wNw
  unfold NoWrap at w0
  have hrl := (rspOf m).isLt
  have hRm3 : Mapped st3.data.dmem (R 80 m) 88 := hRm.of_kept hk3
  have aRp : Apart (R 80 m) 88 p 16 := (AllocZeroed.fresh_apart hF (by decide) hRm (by decide) hRn).symm
  let EC := Env.ofMachine st3.data [(R 80 m, 88), (p, 16)] (fun _ => 0) (Host.addrOf (k + 29)).toBitVec
  have hwfC : EC.WF := Env.wf_of ⟨⟨hRm3, hRn⟩, ⟨hF.2.2.1, hF.1⟩, trivial⟩
    (List.Pairwise.cons (by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro _ rfl
      exact aRp) (List.pairwise_singleton _ _))
  have hmC : Match EC SC st3.data := match_ofMachine ⟨rfl, rfl, trivial⟩
    ⟨hsp3.trans (eval_ptr rfl 8).symm, h12.trans (ptr0 rfl).symm, trivial⟩ trivial trivial trivial
  ok_split wC_ok with hspC hcxC hdiC hsiC hdxC hkC hc16 hc24 hc32 hb0 hb8 hwwC hrC
  refine walk_then hp wC hwfC (by walk_ret) hpc3 hmC ⟨fun st4 ⟨hm4, _, hpc4⟩ => ?_, trivial⟩
  have hR40 : NoWrap (R 80 m) 40 := hRn.mono (by omega)
  have hfC : SameOutside st3.data.dmem st4.data.dmem (fun q => InRange (R 80 m) 40 q ∨ InRange p 16 q) :=
    (hm4.sameOutside_within hwfC hwwC).mono fun q ⟨pr, hpr, b, sz, hb, h1, h2⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
      rcases hpr with rfl | rfl
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
        dsimp only at h1 h2
        exact .inl ((inRange_iff hR40).mpr ⟨by omega, by omega⟩)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
        dsimp only at h1 h2
        exact .inr ((inRange_iff hF.1).mpr ⟨by omega, by omega⟩)
  have hk4 : Kept m.dmem st4.data.dmem := hk3.trans (hm4.kept hwfC)
  have hcf4 : CallFrame m (R 80 m) (ws m) st4.data := hcf3.keep hfC (fun q hq j hj hx => by
    have ho : 40 ≤ q.1 ∧ q.1 ≤ 80 := by
      simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
    rcases hx with hx | hx
    · rw [inRange_iff hR40, toNat_add_ofNat _ _ (by omega_only [hR, hs0, hrl, ho, hj, hWb, w0])] at hx
      omega
    · exact RustAlloc.not_fresh hF (hRm _ (by omega)) hx) hm4.df (hm4.kept hwfC)
  have hwC : ∀ o, o + 8 ≤ 88 → word st4.data.dmem (R 80 m + BitVec.ofNat 64 o) =
      (loadSym wC.S0.mem 0 o 8).eval EC := fun o ho => hm4.word hwfC (r := 0) (sz := 88) (by rw [hrC]; rfl) rfl ho
  have hpC : ∀ o, o + 8 ≤ 16 → word st4.data.dmem (p + BitVec.ofNat 64 o) =
      (loadSym wC.S0.mem 1 o 8).eval EC := fun o ho => hm4.word hwfC (r := 1) (sz := 16) (by rw [hrC]; rfl) rfl ho
  have hkC' : ∀ q ∈ kept5, reg st4.data q = reg st3.data q := fun q hq =>
    hm4.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp hkC q hq))
  have hsp4 : rspOf st4.data = R 80 m := (hm4.regs .rsp _ hspC).trans (ptr0 rfl)
  have hcx4 : reg st4.data .rcx = R 80 m + BitVec.ofNat 64 16 := (hm4.regs .rcx _ hcxC).trans (eval_ptr rfl 16)
  have e24 : R 80 m + BitVec.ofNat 64 16 + BitVec.ofNat 64 8 = R 80 m + BitVec.ofNat 64 24 := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have e32 : R 80 m + BitVec.ofNat 64 16 + BitVec.ofNat 64 16 = R 80 m + BitVec.ofNat 64 32 := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hp1 : (Sym.ptr 1 0).eval EC = p := ptr0 rfl
  have hent : STPush.ewords st4.data = [BitVec.ofNat 64 1, p, BitVec.ofNat 64 1] := by
    show [word st4.data.dmem (reg st4.data .rcx), word st4.data.dmem (reg st4.data .rcx + BitVec.ofNat 64 8),
      word st4.data.dmem (reg st4.data .rcx + BitVec.ofNat 64 16)] = _
    rw [hcx4, e24, e32, hwC 16 (by decide), hwC 24 (by decide), hwC 32 (by decide), hc16, hc24, hc32, hp1]
    rfl
  have hlv : ∀ q, live st4.data.dmem q = live st3.data.dmem q := live_eq hfC fun i hi hx =>
    hx.elim (fun h => not_inRange_of_apart (hRG.mono (by omega) (Nat.le_refl _)).symm base_nw hR40 hi h)
      fun h => not_inRange_of_apart hF.2.2.2.symm base_nw hF.1 hi h
  have hinc : ∀ q, InRange (R 80 m) 40 q → InRange (W (80 + 328) m) (stack + (80 + 328)) q := fun q h => by
    rw [inRange_iff (by omega_only [hR, hs0, hrl])] at h
    rw [inRange_iff (by omega_only [hWb, hs0, hrl])]
    omega_only [h, hR, hWb, hs0]
  have hKC : KC m st4.data p := by
    refine ⟨hsp4, hcx4, (hm4.regs .rdi _ hdiC).trans h15, (hm4.regs .rsi _ hsiC).trans h14,
      (hm4.regs .rdx _ hdxC).trans hbx, hm4.df.trans (hcf3.df.trans hs.df), hent, hp0, h16,
      ⟨hF.1, hF.2.1, hF.2.2.1.of_kept (hm4.kept hwfC), hF.2.2.2⟩,
      ⟨by rw [hlv]; exact hadd.1, fun q hq => (hlv q).trans (hadd.2 q hq), hadd.3⟩, ?_, ?_,
      (hfr.trans hfC).mono fun q hq => ?_, hk4⟩
    · have h := hpC 0 (by decide)
      rw [BitVec.add_zero] at h
      rw [h, hb0]
      exact hax
    · rw [hpC 8 (by decide), hb8]
      rfl
    · rcases hq with (h | h | h) | (h | h)
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr h)
      · exact .inr (.inr (hinc q h))
      · exact .inl h
  exact call_leaf hpc4 hpu (hpre.pu _ _ hKC) fun st5 hpc5 hsp5 hq5 =>
    tail hp hpre hKC hcf4 ((hkC' .rbp (by simp [kept5])).trans hbp) (hm4.df.trans hcf3.df) hpc5
      (hsp5.trans (by rw [hsp4])) hq5

end

end X86.Pilot.STCount
