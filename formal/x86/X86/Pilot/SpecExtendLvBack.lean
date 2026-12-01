module

public import X86.Pilot.SpecExtendLvMid
public import X86.Pilot.SpecExtendBack
public meta import X86.Sym

/-!
# `Vec<u8>::spec_extend` from a slice: back from `grow_amortized`, the registry carried

`liveG`: `LiveK` after `grow_amortized`, from its `Moved` (the old block of size `oszW`, zero for no buffer).
`fromGLv`: `fromG`, carrying it to `fromAt17Lv`.
-/

namespace X86.Pilot.SpecExtend

open X86.Sym X86.Code.F.Spec_extend_0f894c1a X86.Alloc X86.AllocModel X86.Pilot.ExtKit X86.Pilot.MallocKit

@[expose] public section

section
variable [AllocModel] [XHostV]

/-- The registry after `grow_amortized`: its block moved from the old one, of size zero when the capacity is. -/
theorem liveG {k : Nat} {m : MachineData} (h : Pre m) {st1 st2 : MachineState} (hA : AtG k m st1)
    (hq : GrowAmortized.PostNN st1.data st2.data) : LiveK m st2.data.dmem := by
  obtain ⟨hZ, hW, hF, hE, hsp⟩ := fz h
  have hs1 : GrowAmortized.selfOf st1.data = selfOf m := hA.rdi
  have hc0 := atG_hdr h hA (o := 0) (by decide)
  rw [BitVec.add_zero] at hc0
  have hcap1 : GrowAmortized.capOf st1.data = capOf m := by unfold GrowAmortized.capOf; rw [hs1, hc0]; rfl
  have hptr1 : GrowAmortized.ptrOf st1.data = ptrOf m := by
    unfold GrowAmortized.ptrOf; rw [hs1, atG_hdr h hA (by decide)]; rfl
  have he1 : GrowAmortized.elemOf st1.data = 1 := by unfold GrowAmortized.elemOf; rw [hA.r8]; rfl
  have hosz : GrowAmortized.osz st1.data = oszW 1 m.dmem (selfOf m) := by
    unfold GrowAmortized.osz oszW; rw [hcap1, he1]; rfl
  obtain ⟨⟨hok, -, -⟩, hrax⟩ := hq
  obtain ⟨-, -, hmv, -⟩ := hok hrax
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hoth⟩ := hmv
  rw [hptr1, hosz, hs1] at hoth
  have sN := h.hdr.sNw
  have sW := h.hdr.sW
  have b0 := base_nw (self := ‹AllocModel›)
  have wG := h.wG
  unfold NoWrap at sN b0
  unfold Apart at sW wG
  have hl1 := live_eq hA.f fun i hi hx => by
    rw [inRange_iff (by rw [hF]; omega), hF, toNat_add_ofNat _ _ (by omega)] at hx; omega
  intro q h1 h2
  refine (hoth q (fun ho => h1 fun hc => ho ?_) h2).trans (hl1 q)
  have hc' : capW m.dmem (selfOf m) = 0 := hc
  unfold oszW
  simp only [hc', ↓reduceIte]

/-- **Back from `grow_amortized`** to the return: `fromG`, the registry's entries carried. -/
theorem fromGLv {k : Nat} (hp : Placed code k)
    (hga : Spec (Labels.label gaL) GrowAmortized.PreNN GrowAmortized.PostNN)
    (hmc : Spec (Labels.label "memcpy") Memcpy.Pre Memcpy.Post) {m : MachineData} (h : Pre m) (st1 : MachineState)
    (hA : AtG k m st1) : Eventually (stepX) (RetLv m) st1 := by
  have hpc0 : Stop.Ok (Env.ofMachine st1.data [] (fun _ => 0) 0) k st1 (.call gaL 39) := ⟨hA.pc, hA.ret⟩
  refine call_leaf hpc0 hga (growPre h hA) fun st2 hpc2 hsp2 hq => ?_
  have hB := afterG h hA hq
  obtain ⟨hZ, hW, hF, hE, hsp⟩ := fz h
  have hn0 : nOf m ≠ 0 := by have := hA.grows; omega
  have g := roomGeo h hB.room hn0
  have hd2 : ∀ q, ¬Old m q → (m.dmem.get? q).isSome → (st2.data.dmem.get? q).isSome :=
    fun q hq hs => hB.data q hq (hA.k1 q hs)
  obtain ⟨hFm, hSm⟩ := fsMapped h hd2
  have hFW1 : (WS m).toNat ≤ (F m).toNat := by omega
  have hFW2 : (F m).toNat + 56 ≤ (WS m).toNat + (stack + 256) := by omega
  have hFn : NoWrap (F m) 56 := nw_in h.wNw hFW2
  have aFS : Apart (F m) 56 (selfOf m) 24 := apart_in h.hdr.sW.symm hFW1 hFW2
  let EG := Env.ofMachine st2.data [(F m, 56), (selfOf m, 24)] (fun _ => 0) 0
  have hwf : EG.WF := Env.wf_of ⟨⟨hFm, hFn⟩, ⟨hSm, h.hdr.sNw⟩, trivial⟩ (List.pairwise_pair.mpr aFS)
  have hm : Match EG SB st2.data := match_ofMachine ⟨rfl, rfl, trivial⟩
    ⟨(hsp2.trans (by rw [hA.rsp])).trans (eval_ptr rfl 8).symm,
      ((hB.regs .rbx rfl).trans hA.rbx).trans (ptr0 rfl).symm, trivial⟩ trivial trivial trivial
  ok_split wG_ok with hat hww
  unfold at17 at hat
  ok_split hat with hsp3 hbx3 h123 h143 h153 hkk3 hrg3
  refine walk_then hp wG hwf (by walk_ret) hpc2 hm ⟨fun _ ⟨_, hc, _⟩ => ?_,
    fun st3 ⟨hm3, _, hpc3⟩ => fromAt17Lv hp hmc h st3 ?_ ?_, trivial⟩
  · exfalso
    have h' : (!(CmpOp.apply .eq .W64 (reg st2.data .rax) (BitVec.ofNat 64 18446744073709551615))) = true := hc.1
    rw [hB.rax] at h'
    exact absurd h' (by decide)
  have hf3 : SameOutside st2.data.dmem st3.data.dmem (fun _ => False) :=
    (hm3.sameOutside_within hwf hww).mono fun q ⟨p, hp, _⟩ => by simp at hp
  have hk3 : Kept st2.data.dmem st3.data.dmem := hm3.kept hwf
  have sN := h.hdr.sNw
  have sW := h.hdr.sW
  have sG := h.hdr.sG
  have wGa := h.wG
  have pS := g.pS
  have pN := g.pNw
  have pW := g.pW
  have b0 := base_nw (self := ‹AllocModel›)
  unfold NoWrap at sN b0 pN
  unfold Apart at sW sG wGa pS pW
  have h16 : word st2.data.dmem (selfOf m + BitVec.ofNat 64 16) = word m.dmem (selfOf m + BitVec.ofNat 64 16) := by
    rw [← atG_hdr h hA (by decide)]
    refine hB.f.word fun j hj hx => ?_
    have ea : (selfOf m + BitVec.ofNat 64 16 + BitVec.ofNat 64 j).toNat = (selfOf m).toNat + 16 + j := by
      rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)]
    rcases hx with hx | hx | hx | hx | hx
    · rw [inRange_iff (by omega), ea] at hx; omega
    · refine not_old h h.hdr.sNw (fun hc => ?_) (16 + j) (by omega) ?_
      · obtain ⟨-, -, -, -, -, -, hap⟩ := h.hdr.own hc
        exact hap.symm
      · rwa [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
    · rw [inRange_iff (by omega), ea] at hx; omega
    · rw [inRange_iff (by omega), ea] at hx; omega
    · rw [inRange_iff (h.wNw.mono (Nat.add_le_add_left (by decide) _)), ea] at hx; omega
  have hreg : ∀ q s, wG.S1.reg q = some s → reg st3.data q = s.eval EG := fun q s hq => hm3.regs q s hq
  have hp3 : ptrW st3.data.dmem (selfOf m) = ptrW st2.data.dmem (selfOf m) := by unfold ptrW; exact hf3.word (by simp)
  have hc3 : capW st3.data.dmem (selfOf m) = capW st2.data.dmem (selfOf m) := by
    unfold capW; rw [hf3.word (by simp)]
  refine ⟨hpc3, hn0, (hreg _ _ hsp3).trans (eval_ptr rfl 8), (hreg _ _ hbx3).trans (ptr0 rfl), ?_,
    (hreg _ _ h143).trans ((hB.regs .r14 rfl).trans hA.r14), (hreg _ _ h153).trans ((hB.regs .r15 rfl).trans hA.r15),
    (hreg _ _ (beq_iff_eq.mp (List.all_eq_true.mp hkk3 .rbp (by simp [kept2])))).trans
      ((hB.regs .rbp rfl).trans hA.rbp),
    (hreg _ _ (beq_iff_eq.mp (List.all_eq_true.mp hkk3 .r13 (by simp [kept2])))).trans
      ((hB.regs .r13 rfl).trans hA.r13),
    hB.room.post hf3 hk3 (fun _ _ h => h) (fun _ _ h => h) (fun _ _ h => h), by rw [hf3.word (by simp)]; exact h16,
    ((hA.f.trans hB.f).trans hf3).mono fun q hq => ?_, (hA.words.keep hB.f fun p hp i hi hx => ?_).keep hf3 (by simp),
    fun q hq hs => hk3 _ (hd2 q hq hs), by rw [hm3.df]; exact hB.df.trans hA.df⟩
  · rw [hreg _ _ h123]
    show EG.load 1 16 8 = _
    rw [load_eq (r := 1) rfl hSm (by decide), h16]
  · unfold Chg
    rw [hp3, hc3]
    rcases hq with (hq | hq | hq | hq | hq | hq) | hq
    · refine .inr (.inr (.inr (.inr ?_)))
      rw [inRange_iff (by omega), hF] at hq
      rw [inRange_iff (h.wNw.mono (Nat.add_le_add_left (by decide) _))]
      omega
    · exact .inl (hq.mono (by decide))
    · exact .inr (.inl hq)
    · exact .inr (.inr (.inl hq))
    · exact .inr (.inr (.inr (.inl hq)))
    · exact .inr (.inr (.inr (.inr (hq.mono (Nat.add_le_add_left (by decide) _)))))
    · exact absurd hq id
  · obtain ⟨h1, h2⟩ := fw hp
    have e1 : (F m + BitVec.ofNat 64 p.1).toNat = (F m).toNat + p.1 := toNat_add_ofNat _ _ (by omega)
    have ea : (F m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 i).toNat = (F m).toNat + p.1 + i := by
      rw [toNat_add_ofNat _ _ (by omega), e1]
    rcases hx with hx | hx | hx | hx | hx
    · rw [inRange_iff (by omega), ea] at hx; omega
    · exact win_not_old h (b := F m) hFW1 hFW2 (p.1 + i) (by omega)
        (by rwa [BitVec.add_assoc, ← BitVec.ofNat_add] at hx)
    · rw [inRange_iff (by omega), ea] at hx; omega
    · rw [inRange_iff (by omega), ea] at hx; omega
    · rw [inRange_iff (h.wNw.mono (Nat.add_le_add_left (by decide) _)), ea] at hx; omega

  · exact (liveG h hA hq).post (X := fun _ => False)
      ((hm3.sameOutside_within hwf hww).mono fun q ⟨p, hp, _⟩ => by simp at hp) (fun _ _ h => h) fun _ _ h => h

end

end

end X86.Pilot.SpecExtend
