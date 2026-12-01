module

public import X86.Pilot.SpecExtendTail
public meta import X86.Sym

/-!
# `Vec<u8>::spec_extend` from a slice: `memcpy` and the return

`fromMc`: from `memcpy`'s call (`AtMc`), its contract, then the walk `wC` (`len += n`, the pops, the return), then
the postcondition.
-/

namespace X86.Pilot.SpecExtend

open X86.Sym X86.Code.F.Spec_extend_0f894c1a X86.Alloc X86.AllocModel X86.Pilot.ExtKit X86.Pilot.MallocKit

@[expose] public section

/-- A frame word's bytes, as numbers. -/
theorem fw {m : MachineData} {p : Nat × BitVec 64} (hp : p ∈ ws m) : 16 ≤ p.1 ∧ p.1 ≤ 48 := by
  simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl <;> simp

section
variable [AllocModel] [XHostV]

/-- What `memcpy` keeps, as the walk back needs it. -/
structure AfterMc (m : MachineData) (st st1 : MachineState) : Prop where
  rsp : rspOf st1.data = F m + BitVec.ofNat 64 8
  rbx : reg st1.data .rbx = selfOf m
  r12 : reg st1.data .r12 = word m.dmem (selfOf m + BitVec.ofNat 64 16)
  r14 : reg st1.data .r14 = nB m
  rbp : reg st1.data .rbp = reg m .rbp
  r13 : reg st1.data .r13 = reg m .r13
  by1 : bytesOf st1.data.dmem (ptrW st.data.dmem (selfOf m) + BitVec.ofNat 64 (lenOf m)) (nOf m) =
    bytesOf st.data.dmem (srcOf m) (nOf m)
  f1 : SameOutside st.data.dmem st1.data.dmem
    (fun q => InRange (ptrW st.data.dmem (selfOf m) + BitVec.ofNat 64 (lenOf m)) (nOf m) q ∨
      InRange (F m - BitVec.ofNat 64 40) 40 q)
  k1 : Kept st.data.dmem st1.data.dmem
  df : st1.data.df = st.data.df

theorem afterMc {k : Nat} {m : MachineData} {st : MachineState} (hA : AtMc k m st) {st1 : MachineState}
    (hsp1 : rspOf st1.data = rspOf st.data + 8#64) (hq : Memcpy.Post st.data st1.data) : AfterMc m st st1 := by
  obtain ⟨hby, -, hf1, hsv1⟩ := hq
  have hd : Memcpy.dst st.data = ptrW st.data.dmem (selfOf m) + BitVec.ofNat 64 (lenOf m) := hA.rdi
  have hs : Memcpy.src st.data = srcOf m := hA.rsi
  have hl : Memcpy.len st.data = nOf m := by unfold Memcpy.len; rw [hA.rdx]; rfl
  have hz : Memcpy.zone st.data = F m - BitVec.ofNat 64 40 := by unfold Memcpy.zone; rw [hA.rsp]
  rw [hd, hs, hl] at hby
  rw [hd, hl, hz] at hf1
  exact ⟨by rw [hsp1, hA.rsp], (hsv1.1 .rbx rfl).trans hA.rbx, (hsv1.1 .r12 rfl).trans hA.r12,
    (hsv1.1 .r14 rfl).trans hA.r14, (hsv1.1 .rbp rfl).trans hA.rbp, (hsv1.1 .r13 rfl).trans hA.r13, hby, hf1,
    hsv1.2.1, hsv1.2.2⟩

/-- The return's postcondition, the walk back run. -/
def Ret (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post m st.data

/-- **From `memcpy`'s call** to the return. -/
theorem fromMc {k : Nat} (hp : Placed code k) (hmc : Spec (Labels.label "memcpy") Memcpy.Pre Memcpy.Post)
    {m : MachineData} (h : Pre m) (st : MachineState) (hA : AtMc k m st) :
    Eventually (stepX) (Ret m) st := by
  have g := mcGeo h hA
  obtain ⟨hZ, hW, hF, hE, hsp⟩ := fz h
  have hn : 0 < nOf m := Nat.pos_of_ne_zero hA.n0
  have hpc0 : Stop.Ok (Env.ofMachine st.data [] (fun _ => 0) 0) k st (.call "memcpy" 23) := ⟨hA.pc, hA.ret⟩
  refine call_leaf hpc0 hmc (mcPre h hA) fun st1 hpc1 hsp1 hq => ?_
  have hB := afterMc hA hsp1 hq
  -- numbers
  have sN := h.hdr.sNw
  have sW := h.hdr.sW
  have sG := h.hdr.sG
  have pN := g.pNw
  have pW := g.pW
  have pS := g.pS
  have pG := g.pG
  have bN := h.bNw
  have wN := h.wNw
  have wG := h.wG
  have b0 := base_nw (self := ‹AllocModel›)
  have hle := g.le
  unfold NoWrap at sN pN bN wN b0
  unfold Apart at sW sG pW pS pG wG
  have hL : lenOf m ≤ capW st.data.dmem (selfOf m) * 1 := by omega
  have hWn : NoWrap (WS m) (stack + 248) := h.wNw.mono (Nat.add_le_add_left (by decide) _)
  -- the frame and the header at `st` and `st1`
  have hFW1 : (WS m).toNat ≤ (F m).toNat := by omega
  have hFW2 : (F m).toNat + 56 ≤ (WS m).toNat + (stack + 256) := by omega
  have hFm : Mapped st.data.dmem (F m) 56 := fun i hi =>
    hA.data _ (win_not_old h hFW1 hFW2 i hi) (mapped_sub h.wMap h.wNw hFW1 hFW2 i hi)
  have hSm : Mapped st.data.dmem (selfOf m) 24 := fun i hi => hA.data _ (not_old h h.hdr.sNw (fun hc => by
    obtain ⟨-, -, -, -, -, -, hap⟩ := h.hdr.own hc
    exact hap.symm) i hi) (h.hdr.sMap i hi)
  have hFm1 := hFm.of_kept hB.k1
  have hSm1 := hSm.of_kept hB.k1
  have hFn : NoWrap (F m) 56 := nw_in h.wNw hFW2
  have aFS : Apart (F m) 56 (selfOf m) 24 := apart_in h.hdr.sW.symm hFW1 hFW2
  let EC := Env.ofMachine st1.data [(F m, 56), (selfOf m, 24)] (fun _ => 0) 0
  have hwfC : EC.WF := Env.wf_of ⟨⟨hFm1, hFn⟩, ⟨hSm1, h.hdr.sNw⟩, trivial⟩ (List.pairwise_pair.mpr aFS)
  have hmC : Match EC SB st1.data := match_ofMachine ⟨rfl, rfl, trivial⟩
    ⟨hB.rsp.trans (eval_ptr rfl 8).symm, hB.rbx.trans (ptr0 rfl).symm, trivial⟩ trivial trivial trivial
  -- the words kept by `memcpy`
  have hw1 : WordsAt st1.data.dmem (F m) (ws m) := hA.words.keep hB.f1 fun p hp i hi hx => by
    obtain ⟨h1, h2⟩ := fw hp
    have e1 : (F m + BitVec.ofNat 64 p.1).toNat = (F m).toNat + p.1 := toNat_add_ofNat _ _ (by omega)
    have ea : (F m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 i).toNat = (F m).toNat + p.1 + i := by
      rw [toNat_add_ofNat _ _ (by omega), e1]
    rcases hx with hx | hx
    · rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), ea, toNat_add_ofNat _ _ (by omega)] at hx
      omega
    · rw [inRange_iff (by omega), ea, hZ] at hx
      omega
  ok_split wC_ok with hspC hpopC hwC hwwC hrC
  refine walk_then hp wC hwfC (by walk_ret) hpc1 hmC ⟨fun st2 ⟨hm2, _, hpc2⟩ => .done _ ?_, trivial⟩
  have hfC : SameOutside st1.data.dmem st2.data.dmem (InRange (selfOf m + BitVec.ofNat 64 16) 8) :=
    hm2.sameOutside_range hwfC hwwC (r := 1) (sz := 24) (lo := 16) (hi := 24) rfl h.hdr.sNw (by decide)
  have hk2 : Kept st1.data.dmem st2.data.dmem := hm2.kept hwfC
  -- the header's capacity and pointer through `memcpy` and the walk back
  have hsx : ∀ i < 16, ¬(InRange (ptrW st.data.dmem (selfOf m) + BitVec.ofNat 64 (lenOf m)) (nOf m)
      (selfOf m + BitVec.ofNat 64 i) ∨ InRange (F m - BitVec.ofNat 64 40) 40 (selfOf m + BitVec.ofNat 64 i)) := by
    intro i hi hx
    rcases hx with hx | hx
    · rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega),
        toNat_add_ofNat _ _ (by omega)] at hx
      omega
    · rw [inRange_iff (by omega), hZ, toNat_add_ofNat _ _ (by omega)] at hx
      omega
  have hsy : ∀ i < 16, ¬InRange (selfOf m + BitVec.ofNat 64 16) 8 (selfOf m + BitVec.ofNat 64 i) := by
    intro i hi hx
    rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega),
      toNat_add_ofNat _ _ (by omega)] at hx
    omega
  have hp1 : ptrW st1.data.dmem (selfOf m) = ptrW st.data.dmem (selfOf m) := by
    unfold ptrW
    refine hB.f1.word fun j hj => ?_
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hsx _ (by omega)
  have hp2 : ptrW st2.data.dmem (selfOf m) = ptrW st.data.dmem (selfOf m) := by
    rw [← hp1]
    unfold ptrW
    refine hfC.word fun j hj => ?_
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hsy _ (by omega)
  have hc1 : capW st1.data.dmem (selfOf m) = capW st.data.dmem (selfOf m) := by
    unfold capW; rw [hB.f1.word fun j hj => hsx j (by omega)]
  have hc2 : capW st2.data.dmem (selfOf m) = capW st.data.dmem (selfOf m) := by
    rw [← hc1]; unfold capW; rw [hfC.word fun j hj => hsy j (by omega)]
  refine ⟨exit_ret (r := 0) rfl hFm1 (o := 48) (by decide) (hw1 (48, word m.dmem (rspOf m)) (by simp [ws])) hpc2,
    exit_rsp hm2 rfl hspC (k := 56) (f56 m), ?room, ?len, ?bytes, ?frame, ?saved⟩
  case room =>
    have hLW : lenW m.dmem (selfOf m) * 1 = lenOf m := Nat.mul_one _
    refine (hA.room.post hB.f1 hB.k1 hsx (fun i hi hx => ?_) (fun i hi hx => ?_)).post hfC hk2 hsy
      (fun i hi hx => ?_) (fun i hi hx => ?_)
    · rw [hLW] at hi
      rcases hx with hx | hx
      · rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega),
          toNat_add_ofNat _ _ (by omega)] at hx
        omega
      · rw [inRange_iff (by omega), hZ, toNat_add_ofNat _ _ (by omega)] at hx
        omega
    · rcases hx with hx | hx
      · rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega),
          toNat_add_ofNat _ _ (by omega)] at hx
        omega
      · rw [inRange_iff (by omega), hZ, toNat_add_ofNat _ _ (by omega)] at hx
        omega
    · rw [hp1] at hx
      rw [hLW] at hi
      rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega),
        toNat_add_ofNat _ _ (by omega)] at hx
      omega
    · rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega),
        toNat_add_ofNat _ _ (by omega)] at hx
      omega
  case len =>
    rw [hm2.word hwfC (r := 1) (sz := 24) (by rw [hrC]; rfl) rfl (by decide), hwC]
    show reg st1.data .r14 + reg st1.data .r12 = _
    rw [hB.r14, hB.r12]
    exact (ofNat_add_toNat _ _).symm
  case bytes =>
    rw [hp2, SameOutside.bytesOf hfC fun i hi hx => by
      rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega),
        toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega),
        toNat_add_ofNat _ _ (by omega)] at hx
      omega, hB.by1]
    refine SameOutside.bytesOf hA.frame fun i hi hx => ?_
    have bW := h.bW
    have bS := h.bS
    have bG := h.bG
    have pB := g.pB
    unfold Apart at bW bS bG pB
    rcases hx with hx | hx | hx | hx | hx
    · rw [inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)] at hx; omega
    · exact not_old h h.bNw h.bO i hi hx
    · rw [inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)] at hx; omega
    · rw [inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)] at hx; omega
    · rw [inRange_iff hWn, toNat_add_ofNat _ _ (by omega)] at hx; omega
  case frame =>
    refine ((hA.frame.trans hB.f1).trans hfC).mono fun q hq => ?_
    unfold Chg
    rw [hp2, hc2]
    rcases hq with (hq | hq) | hq
    · exact hq
    · rcases hq with hq | hq
      · refine .inr (.inr (.inl ?_))
        rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at hq
        rw [inRange_iff (by omega)]
        omega
      · refine .inr (.inr (.inr (.inr ?_)))
        rw [inRange_iff (by omega), hZ] at hq
        rw [inRange_iff hWn]
        omega
    · refine .inl ?_
      rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at hq
      rw [inRange_iff (by omega)]
      omega
  case saved =>
    refine ⟨exit_saved hm2 rfl hFm1 hpopC (fun p hp => ?_) (fun q hq hn => ?_),
      fun q hq hs => hk2 _ (hB.k1 _ (hA.data q hq hs)), ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · exact ⟨by decide, hw1 (16, reg m .rbx) (by simp [ws])⟩
      · exact ⟨by decide, hw1 (24, reg m .r12) (by simp [ws])⟩
      · exact ⟨by decide, hw1 (32, reg m .r14) (by simp [ws])⟩
      · exact ⟨by decide, hw1 (40, reg m .r15) (by simp [ws])⟩
    · have := calleeSaved_mem hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at this
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd (by simp) hn
      · exact hB.rbp
      · exact absurd (by simp) hn
      · exact hB.r13
      · exact absurd (by simp) hn
      · exact absurd (by simp) hn
    · rw [hm2.df]
      show st1.data.df = m.df
      rw [hB.df, hA.df, h.df]

end

end

end X86.Pilot.SpecExtend
