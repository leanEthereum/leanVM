module

public import X86.Pilot.SpecExtendWithGrow
public meta import X86.Sym

/-!
# `Vec<F128>::spec_extend_with`: back from `grow_amortized`

`fromG`: `grow_amortized`'s contract from allocators that succeed (`afterG`), the walk back (`wG`, its `ud2` refuted
by `Ok`) to the loop's head, then `fromHead`.
-/

namespace X86.Pilot.SpecExtendWith

open X86.Sym X86.Code.F.Spec_extend_with_c4986e68 X86.Alloc X86.AllocModel X86.Pilot.ExtKit X86.Pilot.MallocKit

@[expose] public section

theorem ofNat_toNat' (x : BitVec 64) : BitVec.ofNat 64 x.toNat = x := BitVec.eq_of_toNat_eq (by simp)

/-- A frame word's bytes, as numbers. -/
theorem fw {m : MachineData} {p : Nat × BitVec 64} (hp : p ∈ ws m) : 8 ≤ p.1 ∧ p.1 ≤ 32 := by
  simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> simp

section
variable [AllocModel] [XHostV]

/-- **Back from `grow_amortized`** to the return. -/
theorem fromG {k : Nat} (hp : Placed code k)
    (hga : Spec (Labels.label gaL) GrowAmortized.PreNN GrowAmortized.PostNN) {m : MachineData} (h : Pre m)
    (st1 : MachineState) (hA : AtG k m st1) : Eventually (stepX) (Ret m) st1 := by
  have hpc0 : Stop.Ok (Env.ofMachine st1.data [] (fun _ => 0) 0) k st1 (.call gaL 40) := ⟨hA.pc, hA.ret⟩
  refine call_leaf hpc0 hga (growPre h hA) fun st2 hpc2 hsp2 hq => ?_
  have hB := afterG h hA hq
  obtain ⟨hW, hF, hE, hsp⟩ := fz h
  have hn0 : nOf m ≠ 0 := by have := hA.grows; omega
  have g := roomGeo h hB.room hn0
  have hd2 : ∀ q, ¬Old m q → (m.dmem.get? q).isSome → (st2.data.dmem.get? q).isSome :=
    fun q hq hs => hB.data q hq (hA.k1 q hs)
  obtain ⟨hFm, hSm⟩ := fsMapped h hd2
  obtain ⟨hFn, aFS⟩ := frame_geo h
  have hFW1 : (WS m).toNat ≤ (F m).toNat := by omega
  have hFW2 : (F m).toNat + 40 ≤ (WS m).toNat + (stack + 240) := by omega
  let EG := Env.ofMachine st2.data [(F m, 40), (selfOf m, 24)] (fun _ => 0) 0
  have hwf : EG.WF := Env.wf_of ⟨⟨hFm, hFn⟩, ⟨hSm, h.hdr.sNw⟩, trivial⟩ (List.pairwise_pair.mpr aFS)
  have hm : Match EG SB st2.data := match_ofMachine ⟨rfl, rfl, trivial⟩
    ⟨(hsp2.trans (by rw [hA.rsp])).trans (eval_ptr rfl 8).symm,
      ((hB.regs .rbx rfl).trans hA.rbx).trans (ptr0 rfl).symm, trivial⟩ trivial trivial trivial
  ok_split wG_ok with hat hww
  unfold at21 at hat
  ok_split hat with hax3 hcx3 hsi3 hsp3 hbx3 h143 h153 hkk3 hrg3
  refine walk_then hp wG hwf (by walk_ret) hpc2 hm ⟨fun _ ⟨_, hc, _⟩ => ?_,
    fun st3 ⟨hm3, _, hpc3⟩ => fromHead hp h (i := 0) st3 ?_, trivial⟩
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
    · refine hdr_not_old h (16 + j) (by omega) ?_
      rwa [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
    · rw [inRange_iff (by omega), ea] at hx; omega
    · rw [inRange_iff (by omega), ea] at hx; omega
    · rw [inRange_iff (h.wNw.mono (Nat.add_le_add_left (by decide) _)), ea] at hx; omega
  have hreg : ∀ q s, wG.S1.reg q = some s → reg st3.data q = s.eval EG := fun q s hq => hm3.regs q s hq
  have hp3 : ptrW st3.data.dmem (selfOf m) = ptrW st2.data.dmem (selfOf m) := by unfold ptrW; exact hf3.word (by simp)
  have hc3 : capW st3.data.dmem (selfOf m) = capW st2.data.dmem (selfOf m) := by
    unfold capW; rw [hf3.word (by simp)]
  refine ⟨hpc3, by omega, ?_, ?_, ?_, (hreg _ _ hsp3).trans (eval_ptr rfl 8),
    (hreg _ _ hbx3).trans (ptr0 rfl), (hreg _ _ h143).trans ((hB.regs .r14 rfl).trans hA.r14),
    (hreg _ _ h153).trans ((hB.regs .r15 rfl).trans hA.r15),
    fun q hq => (hreg _ _ (beq_iff_eq.mp (List.all_eq_true.mp hkk3 q hq))).trans ((hB.regs q (by
      simp only [kept3, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl <;> rfl)).trans (hA.kept q hq)),
    hB.room.post hf3 hk3 (fun _ _ h => h) (fun _ _ h => h) (fun _ _ h => h), by rw [hf3.word (by simp)]; exact h16,
    fun t ht => absurd ht (Nat.not_lt_zero _), ((hA.f.trans hB.f).trans hf3).mono fun q hq => ?_,
    (hA.words.keep hB.f fun p hp i hi hx => ?_).keep hf3 (by simp), fun q hq hs => hk3 _ (hd2 q hq hs),
    by rw [hm3.df]; exact hB.df.trans hA.df⟩
  · rw [hreg _ _ hax3]
    show BinOp.apply .add .W64 (BitVec.ofNat 64 8) (BinOp.apply .add .W64 (BinOp.apply .shl .W64 (EG.load 1 16 8)
      (BitVec.ofNat 64 4)) (EG.load 1 8 8)) = _
    rw [load_eq (r := 1) (off := 8) rfl hSm (by decide), load_eq (r := 1) (off := 16) rfl hSm (by decide), h16]
    unfold slot
    rw [hp3]
    exact end16_eq _ _
  · rw [hreg _ _ hcx3, Nat.sub_zero]
    exact (hB.regs .r14 rfl).trans (hA.r14.trans (ofNat_toNat' _).symm)
  · rw [hreg _ _ hsi3]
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

end

end

end X86.Pilot.SpecExtendWith
