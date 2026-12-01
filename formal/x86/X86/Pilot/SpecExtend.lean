module

public import X86.Pilot.SpecExtendBack
public meta import X86.Sym

/-!
# Pilot: `<Vec<u8> as SpecExtend<&u8, slice::Iter<u8>>>::spec_extend`

`v.extend_from_slice(s)` for `Vec<u8>` (`lean_xmss`'s copy; `crates/lean_xmss`): `grow_amortized` when `n` exceeds
`cap - len`, then `memcpy` of the slice past the elements, `len += n`. Walks joined by `grow_amortized`'s contract
from allocators that succeed (`GrowAmortized.PostNN`) and `memcpy`'s; the room made stated by `ExtKit.Room`.
-/

namespace X86.Pilot.SpecExtend

open X86.Sym X86.Code.F.Spec_extend_0f894c1a X86.Alloc X86.AllocModel X86.Pilot.ExtKit X86.Pilot.MallocKit

@[expose] public section

section
variable [AllocModel] [XHostV]

/-- **Back from `grow_amortized`** to the return. -/
theorem fromG {k : Nat} (hp : Placed code k)
    (hga : Spec (Labels.label gaL) GrowAmortized.PreNN GrowAmortized.PostNN)
    (hmc : Spec (Labels.label "memcpy") Memcpy.Pre Memcpy.Post) {m : MachineData} (h : Pre m) (st1 : MachineState)
    (hA : AtG k m st1) : Eventually (stepX) (Ret m) st1 := by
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
    fun st3 ⟨hm3, _, hpc3⟩ => fromAt17 hp hmc h st3 ?_, trivial⟩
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

/-- The frame's words after the entry walk. -/
theorem wordsA {k : Nat} {m : MachineData} (h : Pre m) {S : SState} {st : MachineState}
    (hm : Match (Env.ofMachine m [(F m, 56), (selfOf m, 24)] (fun _ => 0) (Host.addrOf (k + 39)).toBitVec) S st.data)
    (hwf : (Env.ofMachine m [(F m, 56), (selfOf m, 24)] (fun _ => 0) (Host.addrOf (k + 39)).toBitVec).WF)
    (hf : frameOk S = true) (hr : S.regions = [56, 24]) : WordsAt st.data.dmem (F m) (ws m) := by
  have hFm := (frame_ok h (Kept.refl _)).1
  unfold frameOk at hf
  ok_split hf with h16 h24 h32 h40 h48
  have hw : ∀ o, o + 8 ≤ 56 → word st.data.dmem (F m + BitVec.ofNat 64 o) =
      (loadSym S.mem 0 o 8).eval (Env.ofMachine m [(F m, 56), (selfOf m, 24)] (fun _ => 0)
        (Host.addrOf (k + 39)).toBitVec) := fun o ho => hm.word hwf (r := 0) (sz := 56) (by rw [hr]; rfl) rfl ho
  intro p hp
  simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · rw [hw 16 (by decide), h16]; rfl
  · rw [hw 24 (by decide), h24]; rfl
  · rw [hw 32 (by decide), h32]; rfl
  · rw [hw 40 (by decide), h40]; rfl
  · rw [hw 48 (by decide), h48]
    show (Env.ofMachine m _ _ _).load 0 48 8 = _
    rw [load_eq (r := 0) rfl hFm (by decide), f48]

/-- **The contract**: placed anywhere, `spec_extend` appends the slice, growing the buffer as `grow_amortized`
does. -/
theorem spec {k : Nat} (hp : Placed code k)
    (hga : Spec (Labels.label gaL) GrowAmortized.PreNN GrowAmortized.PostNN)
    (hmc : Spec (Labels.label "memcpy") Memcpy.Pre Memcpy.Post) : Spec (Host.addrOf k) Pre Post := by
  intro m h
  obtain ⟨hZ, hW, hF, hE, hsp⟩ := fz h
  obtain ⟨hFm, hFn, -⟩ := frame_ok h (Kept.refl _)
  have hFW1 : (WS m).toNat ≤ (F m).toNat := by omega
  have hFW2 : (F m).toNat + 56 ≤ (WS m).toNat + (stack + 256) := by omega
  have aFS : Apart (F m) 56 (selfOf m) 24 := apart_in h.hdr.sW.symm hFW1 hFW2
  let EA := Env.ofMachine m [(F m, 56), (selfOf m, 24)] (fun _ => 0) (Host.addrOf (k + 39)).toBitVec
  have hwf : EA.WF := Env.wf_of ⟨⟨hFm, hFn⟩, ⟨h.hdr.sMap, h.hdr.sNw⟩, trivial⟩ (List.pairwise_pair.mpr aFS)
  have hm : Match EA SA m := match_ofMachine ⟨rfl, rfl, trivial⟩
    ⟨((eval_ptr rfl 48).trans (f48 m)).symm, (ptr0 rfl).symm, trivial⟩ trivial trivial trivial
  have sN := h.hdr.sNw
  have sW := h.hdr.sW
  have sG := h.hdr.sG
  have wGa := h.wG
  have b0 := base_nw (self := ‹AllocModel›)
  unfold NoWrap at sN b0
  unfold Apart at sW sG wGa
  have hsF : ∀ i < 24, ¬InRange (F m) 48 (selfOf m + BitVec.ofNat 64 i) := fun i hi hx => by
    rw [inRange_iff (by omega), hF, toNat_add_ofNat _ _ (by omega)] at hx; omega
  have hgF : ∀ i < size, ¬InRange (F m) 48 (base + BitVec.ofNat 64 i) := fun i hi hx => by
    rw [inRange_iff (by omega), hF, toNat_add_ofNat _ _ (by omega)] at hx; omega
  have hbF : ∀ i < lenW m.dmem (selfOf m) * 1, ¬InRange (F m) 48 (ptrW m.dmem (selfOf m) + BitVec.ofNat 64 i) := by
    intro i hi hx
    have hl := h.hdr.lenle
    have hc : capW m.dmem (selfOf m) ≠ 0 := by intro h0; rw [h0] at hl; omega
    obtain ⟨-, -, -, hnw, -, hw, -⟩ := h.hdr.own hc
    unfold NoWrap at hnw
    unfold Apart at hw
    rw [inRange_iff (by omega), hF, toNat_add_ofNat _ _ (by omega)] at hx
    omega
  have hFwin : ∀ q, InRange (F m) 48 q → InRange (WS m) (stack + 248) q := fun q hq => by
    rw [inRange_iff (by omega), hF] at hq
    rw [inRange_iff (h.wNw.mono (Nat.add_le_add_left (by decide) _))]
    omega
  ok_split wA0_ok with hdi hsi hdx hcx hr8 hsp0 hbx h12 h14 h15 hkk hfo hww hrg
  ok_split wA1_ok with hsp1 hpop1 hl1 hww1 hrg1
  ok_split wA2_ok with hat2 hfo2 hww2
  unfold at17 at hat2
  ok_split hat2 with hsp2 hbx2 h122 h142 h152 hkk2 hrg2
  refine walk_then hp wA hwf (by walk_ret) rfl hm ⟨fun st1 ⟨hm1, hc, hpc1⟩ => fromG hp hga hmc h st1 ?_,
    fun st1 ⟨hm1, hc, hpc1⟩ => .done _ ?_, fun st1 ⟨hm1, hc, hpc1⟩ => fromAt17 hp hmc h st1 ?_, trivial⟩
  · -- growth
    have hreg : ∀ q s, wA.S0.reg q = some s → reg st1.data q = s.eval EA := fun q s hq => hm1.regs q s hq
    have hf1 : SameOutside m.dmem st1.data.dmem (InRange (F m) 48) := by
      have h' := hm1.sameOutside_range hwf hww (r := 0) (sz := 56) (lo := 0) (hi := 48) rfl (hFn.mono (by omega))
        (by decide)
      simp only [BitVec.add_zero, Nat.sub_zero] at h'
      exact h'
    refine ⟨hpc1.1, hpc1.2, (grC_eval h rfl hc.1).mp rfl, (hreg _ _ hsp0).trans (ptr0 rfl),
      (hreg _ _ hdi).trans (ptr0 rfl), ?_, (hreg _ _ hdx).trans nS_eval, (hreg _ _ hcx), (hreg _ _ hr8),
      (hreg _ _ hbx).trans (ptr0 rfl), (hreg _ _ h14).trans nS_eval, hreg _ _ h15,
      hreg _ _ (beq_iff_eq.mp (List.all_eq_true.mp hkk .rbp (by simp [kept2]))),
      hreg _ _ (beq_iff_eq.mp (List.all_eq_true.mp hkk .r13 (by simp [kept2]))), hf1, hm1.kept hwf,
      wordsA h hm1 hwf hfo hrg, by rw [hm1.df]; exact h.df⟩
    rw [hreg _ _ hsi]
    show EA.load 1 16 8 = _
    rw [load_eq (r := 1) rfl h.hdr.sMap (by decide)]
  · -- `n = 0`, no growth: the return
    have hn0 : nOf m = 0 := (eq_eval hc.1).mp rfl
    have hf1 : SameOutside m.dmem st1.data.dmem (fun q => InRange (F m) 48 q ∨
        InRange (selfOf m + BitVec.ofNat 64 16) 8 q) :=
      (hm1.sameOutside_within hwf hww1).mono fun q ⟨pr, hpr, b, sz, hb, h1, h2⟩ => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
        rcases hpr with rfl | rfl
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
          dsimp only at h1 h2
          exact .inl ((inRange_iff (by omega)).mpr ⟨by omega, by omega⟩)
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
          dsimp only at h1 h2
          refine .inr ((inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega)).mpr ?_)
          rw [toNat_add_ofNat _ _ (by omega)]
          omega
    have hk1 : Kept m.dmem st1.data.dmem := hm1.kept hwf
    have hs16 : ∀ i < 16, ¬InRange (selfOf m + BitVec.ofNat 64 16) 8 (selfOf m + BitVec.ofNat 64 i) := by
      intro i hi hx
      rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega),
        toNat_add_ofNat _ _ (by omega)] at hx
      omega
    have hR : Room 1 (nOf m) m.dmem st1.data.dmem (selfOf m) := by
      refine (Room.refl h.hdr (by rw [hn0]; exact h.hdr.lenle)).post hf1 hk1
        (fun i hi hx => hx.elim (hsF i (by omega)) (hs16 i hi)) (fun i hi hx => hx.elim (hbF i hi) ?_)
        (fun i hi hx => hx.elim (hgF i hi) ?_)
      · have hl := h.hdr.lenle
        have hc : capW m.dmem (selfOf m) ≠ 0 := by intro h0; rw [h0] at hl; omega
        obtain ⟨-, -, -, hnw, -, -, hss⟩ := h.hdr.own hc
        unfold NoWrap at hnw
        unfold Apart at hss
        rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega),
          toNat_add_ofNat _ _ (by omega)]
        omega
      · rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega),
          toNat_add_ofNat _ _ (by omega)]
        omega
    have hp1 : ptrW st1.data.dmem (selfOf m) = ptrW m.dmem (selfOf m) := by
      unfold ptrW
      refine hf1.word fun j hj hx => ?_
      rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
      exact hx.elim (hsF _ (by omega)) (hs16 _ (by omega))
    have hc1 : capW st1.data.dmem (selfOf m) = capW m.dmem (selfOf m) := by
      unfold capW
      rw [hf1.word fun j hj hx => hx.elim (hsF j (by omega)) (hs16 j (by omega))]
    refine ⟨exit_ret (r := 0) rfl hFm (o := 48) (by decide) (by rw [f48]) hpc1,
      exit_rsp hm1 rfl hsp1 (k := 56) (f56 m), hR, ?_, by rw [hn0]; rfl, hf1.mono fun q hq => ?_,
      exit_saved hm1 rfl hFm hpop1 (fun p hp => by simp at hp) (fun q _ _ => rfl), fun q _ hs => hk1 _ hs,
      by rw [hm1.df]; rfl⟩
    · rw [hm1.word hwf (r := 1) (sz := 24) (by rw [hrg1]; rfl) rfl (by decide), hl1]
      show nS.eval EA + EA.load 1 16 8 = _
      rw [nS_eval, load_eq (r := 1) rfl h.hdr.sMap (by decide)]
      exact (ofNat_add_toNat _ _).symm
    · unfold Chg
      rw [hp1, hc1]
      rcases hq with hq | hq
      · exact .inr (.inr (.inr (.inr (hFwin q hq))))
      · refine .inl ?_
        rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at hq
        rw [inRange_iff (by omega)]
        omega
  · -- no growth, `n ≠ 0`
    have hreg : ∀ q s, wA.S2.reg q = some s → reg st1.data q = s.eval EA := fun q s hq => hm1.regs q s hq
    have hn0 : nOf m ≠ 0 := fun h0 => absurd ((eq_eval hc.1).mpr h0) (by decide)
    have hng : ¬(capOf m - lenOf m < nOf m) := fun hg => absurd ((grC_eval h rfl hc.2.1).mpr hg) (by decide)
    have hf1 : SameOutside m.dmem st1.data.dmem (InRange (F m) 48) := by
      have h' := hm1.sameOutside_range hwf hww2 (r := 0) (sz := 56) (lo := 0) (hi := 48) rfl (hFn.mono (by omega))
        (by decide)
      simp only [BitVec.add_zero, Nat.sub_zero] at h'
      exact h'
    have hk1 : Kept m.dmem st1.data.dmem := hm1.kept hwf
    have hl := h.hdr.lenle
    have hr : lenW m.dmem (selfOf m) + nOf m ≤ capW m.dmem (selfOf m) := by unfold capOf lenOf at hng; omega
    have hp1 : ptrW st1.data.dmem (selfOf m) = ptrW m.dmem (selfOf m) := by
      unfold ptrW
      refine hf1.word fun j hj => ?_
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hsF _ (by omega)
    have hc1 : capW st1.data.dmem (selfOf m) = capW m.dmem (selfOf m) := by
      unfold capW; rw [hf1.word fun j hj => hsF j (by omega)]
    refine ⟨hpc1, hn0, (hreg _ _ hsp2).trans (eval_ptr rfl 8), (hreg _ _ hbx2).trans (ptr0 rfl), ?_,
      (hreg _ _ h142).trans nS_eval, hreg _ _ h152,
      hreg _ _ (beq_iff_eq.mp (List.all_eq_true.mp hkk2 .rbp (by simp [kept2]))),
      hreg _ _ (beq_iff_eq.mp (List.all_eq_true.mp hkk2 .r13 (by simp [kept2]))),
      (Room.refl h.hdr hr).post hf1 hk1 (fun i hi => hsF i (by omega)) hbF hgF,
      hf1.word fun j hj => by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hsF _ (by omega),
      hf1.mono fun q hq => ?_, wordsA h hm1 hwf hfo2 hrg2, fun q _ hs => hk1 _ hs, by rw [hm1.df]; exact h.df⟩
    · rw [hreg _ _ h122]
      show EA.load 1 16 8 = _
      rw [load_eq (r := 1) rfl h.hdr.sMap (by decide)]
    · unfold Chg
      rw [hp1, hc1]
      exact .inr (.inr (.inr (.inr (hFwin q hq))))

end

end

end X86.Pilot.SpecExtend
