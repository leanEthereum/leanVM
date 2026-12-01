module

public import X86.Pilot.SpecExtendWithBack
public meta import X86.Sym

/-!
# Pilot: `<Vec<F128> as SpecExtendWith<F128>>::spec_extend_with`

`v.extend_with(n, value)` for `F128` (`stable_pcs`'s copy, the value's second word folded to zero): `grow_amortized`
when `n` exceeds `cap - len`, then `n` copies of `(value, 0)` past the elements, `len += n`. Walks joined by
`grow_amortized`'s contract from allocators that succeed (`GrowAmortized.PostNN`) and the fill loop's invariant
(`LHead`); the room made stated by `ExtKit.Room`.
-/

namespace X86.Pilot.SpecExtendWith

open X86.Sym X86.Code.F.Spec_extend_with_c4986e68 X86.Alloc X86.AllocModel X86.Pilot.ExtKit X86.Pilot.MallocKit

@[expose] public section

section
variable [AllocModel] [XHostV]

/-- The frame's words after the entry walk. -/
theorem wordsA {r : BitVec 64} {m : MachineData} (h : Pre m) {S : SState} {st : MachineState}
    (hm : Match (Env.ofMachine m [(F m, 40), (selfOf m, 24)] (fun _ => 0) r) S st.data)
    (hwf : (Env.ofMachine m [(F m, 40), (selfOf m, 24)] (fun _ => 0) r).WF)
    (hf : frameOk S = true) (hr : S.regions = [40, 24]) : WordsAt st.data.dmem (F m) (ws m) := by
  have hFm := (fsMapped h (fun _ _ hs => hs)).1
  unfold frameOk at hf
  ok_split hf with h8 h16 h24 h32
  have hw : ∀ o, o + 8 ≤ 40 → word st.data.dmem (F m + BitVec.ofNat 64 o) =
      (loadSym S.mem 0 o 8).eval (Env.ofMachine m [(F m, 40), (selfOf m, 24)] (fun _ => 0) r) :=
    fun o ho => hm.word hwf (r := 0) (sz := 40) (by rw [hr]; rfl) rfl ho
  intro p hp
  simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · rw [hw 8 (by decide), h8]; rfl
  · rw [hw 16 (by decide), h16]; rfl
  · rw [hw 24 (by decide), h24]; rfl
  · rw [hw 32 (by decide), h32]
    show (Env.ofMachine m _ _ _).load 0 32 8 = _
    rw [load_eq (r := 0) rfl hFm (by decide), f32]

/-- **The contract**: placed anywhere, `spec_extend_with` appends `n` copies of the value, growing the buffer as
`grow_amortized` does. -/
theorem spec {k : Nat} (hp : Placed code k)
    (hga : Spec (Labels.label gaL) GrowAmortized.PreNN GrowAmortized.PostNN) : Spec (Host.addrOf k) Pre Post := by
  intro m h
  obtain ⟨hW, hF, hE, hsp⟩ := fz h
  obtain ⟨hFm, hSm⟩ := fsMapped h (fun _ _ hs => hs)
  obtain ⟨hFn, aFS⟩ := frame_geo h
  let EA := Env.ofMachine m [(F m, 40), (selfOf m, 24)] (fun _ => 0) (Host.addrOf (k + 40)).toBitVec
  have hwf : EA.WF := Env.wf_of ⟨⟨hFm, hFn⟩, ⟨hSm, h.hdr.sNw⟩, trivial⟩ (List.pairwise_pair.mpr aFS)
  have hm : Match EA SA m := match_ofMachine ⟨rfl, rfl, trivial⟩
    ⟨((eval_ptr rfl 32).trans (f32 m)).symm, (ptr0 rfl).symm, trivial⟩ trivial trivial trivial
  have sN := h.hdr.sNw
  have sW := h.hdr.sW
  have sG := h.hdr.sG
  have wGa := h.wG
  have b0 := base_nw (self := ‹AllocModel›)
  unfold NoWrap at sN b0
  unfold Apart at sW sG wGa
  have hsF : ∀ i < 24, ¬InRange (F m) 32 (selfOf m + BitVec.ofNat 64 i) := fun i hi hx => by
    rw [inRange_iff (by omega), hF, toNat_add_ofNat _ _ (by omega)] at hx; omega
  have hgF : ∀ i < size, ¬InRange (F m) 32 (base + BitVec.ofNat 64 i) := fun i hi hx => by
    rw [inRange_iff (by omega), hF, toNat_add_ofNat _ _ (by omega)] at hx; omega
  have hbF : ∀ i < lenW m.dmem (selfOf m) * 16, ¬InRange (F m) 32 (ptrW m.dmem (selfOf m) + BitVec.ofNat 64 i) := by
    intro i hi hx
    have hl := h.hdr.lenle
    have hc : capW m.dmem (selfOf m) ≠ 0 := by intro h0; rw [h0] at hl; omega
    obtain ⟨-, -, -, hnw, -, hw, -⟩ := h.hdr.own hc
    unfold NoWrap at hnw
    unfold Apart at hw
    rw [inRange_iff (by omega), hF, toNat_add_ofNat _ _ (by omega)] at hx
    omega
  have hFwin : ∀ q, InRange (F m) 32 q → InRange (WS m) (stack + 232) q := fun q hq => by
    rw [inRange_iff (by omega), hF] at hq
    rw [inRange_iff (h.wNw.mono (Nat.add_le_add_left (by decide) _))]
    omega
  have hframe : ∀ (S : SState) (st1 : MachineState), Match EA S st1.data →
      writesWithin S [(0, 8, 32)] = true → SameOutside m.dmem st1.data.dmem (InRange (F m) 32) := by
    intro S st1 hm1 hww
    have h' := hm1.sameOutside_range hwf hww (r := 0) (sz := 40) (lo := 0) (hi := 32) rfl (hFn.mono (by omega))
      (by decide)
    simp only [BitVec.add_zero, Nat.sub_zero] at h'
    exact h'
  have hhdr : ∀ d, SameOutside m.dmem d (InRange (F m) 32) →
      ptrW d (selfOf m) = ptrW m.dmem (selfOf m) ∧ capW d (selfOf m) = capW m.dmem (selfOf m) ∧
        word d (selfOf m + BitVec.ofNat 64 16) = word m.dmem (selfOf m + BitVec.ofNat 64 16) := by
    intro d hf
    refine ⟨?_, ?_, hf.word fun j hj => by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hsF _ (by omega)⟩
    · unfold ptrW
      exact hf.word fun j hj => by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hsF _ (by omega)
    · unfold capW; rw [hf.word fun j hj => hsF j (by omega)]
  ok_split wA0_ok with hsp0 hpop0 hww0 hrg0
  ok_split wA1_ok with hdi hsi hdx hcx hr8 hsp1 hbx h14 h15 hkk hfo hww hrg
  ok_split wA2_ok with hat2 hfo2 hww2
  unfold at21 at hat2
  ok_split hat2 with hax2 hcx2 hsi2 hsp2 hbx2 h142 h152 hkk2 hrg2
  refine walk_then hp wA hwf (by walk_ret) rfl hm ⟨fun st1 ⟨hm1, hc, hpc1⟩ => .done _ ?_,
    fun st1 ⟨hm1, hc, hpc1⟩ => fromG hp hga h st1 ?_, fun st1 ⟨hm1, hc, hpc1⟩ => fromHead hp h (i := 0) st1 ?_,
    trivial⟩
  · -- `n = 0`: the return
    have hn0 : nOf m = 0 := (n0_eval hc.1).mp rfl
    have hww0' : writesWithin wA.S0 [(0, 8, 32)] = true := hww0
    have hf1 := hframe _ _ hm1 hww0'
    have hk1 : Kept m.dmem st1.data.dmem := hm1.kept hwf
    obtain ⟨-, -, hl1⟩ := hhdr _ hf1
    refine ⟨exit_ret (r := 0) rfl hFm (o := 32) (by decide) (by rw [f32]) hpc1,
      exit_rsp hm1 rfl hsp0 (k := 40) (f40 m),
      (Room.refl h.hdr (by rw [hn0]; exact h.hdr.lenle)).post hf1 hk1 (fun i hi => hsF i (by omega)) hbF hgF, ?_,
      fun t ht => absurd ht (by omega), hf1.mono fun q hq => .inr (.inr (.inr (.inr (hFwin q hq)))),
      exit_saved hm1 rfl hFm hpop0 (fun p hp => by simp at hp) (fun q _ _ => rfl), fun q _ hs => hk1 _ hs,
      by rw [hm1.df]; rfl⟩
    rw [hl1, hn0, Nat.add_zero]
    exact (ofNat_toNat' _).symm
  · -- growth
    have hreg : ∀ q s, wA.S1.reg q = some s → reg st1.data q = s.eval EA := fun q s hq => hm1.regs q s hq
    have hww' : writesWithin wA.S1 [(0, 0, 32)] = true := hww
    have hf1 : SameOutside m.dmem st1.data.dmem (InRange (F m) 32) := by
      have h' := hm1.sameOutside_range hwf hww' (r := 0) (sz := 40) (lo := 0) (hi := 32) rfl (hFn.mono (by omega))
        (by decide)
      simp only [BitVec.add_zero, Nat.sub_zero] at h'
      exact h'
    refine ⟨hpc1.1, hpc1.2, (grC_eval h rfl hc.1).mp rfl, (hreg _ _ hsp1).trans (ptr0 rfl),
      (hreg _ _ hdi).trans (ptr0 rfl), ?_, hreg _ _ hdx, hreg _ _ hcx, hreg _ _ hr8, (hreg _ _ hbx).trans (ptr0 rfl),
      hreg _ _ h14, hreg _ _ h15, fun q hq => hreg _ _ (beq_iff_eq.mp (List.all_eq_true.mp hkk q hq)), hf1,
      hm1.kept hwf,
      wordsA h hm1 hwf hfo hrg, by rw [hm1.df]; exact h.df⟩
    rw [hreg _ _ hsi]
    show EA.load 1 16 8 = _
    rw [load_eq (r := 1) rfl h.hdr.sMap (by decide)]
  · -- no growth, `n ≠ 0`: the loop's head
    have hreg : ∀ q s, wA.S2.reg q = some s → reg st1.data q = s.eval EA := fun q s hq => hm1.regs q s hq
    have hn0 : nOf m ≠ 0 := fun h0 => absurd ((n0_eval hc.2.1).mpr h0) (by decide)
    have hng : ¬(capOf m - lenOf m < nOf m) := fun hg => absurd ((grC_eval h rfl hc.1).mpr hg) (by decide)
    have hf1 := hframe _ _ hm1 hww2
    have hk1 : Kept m.dmem st1.data.dmem := hm1.kept hwf
    obtain ⟨hp1, -, hl1⟩ := hhdr _ hf1
    have hl := h.hdr.lenle
    have hr : lenW m.dmem (selfOf m) + nOf m ≤ capW m.dmem (selfOf m) := by unfold capOf lenOf at hng; omega
    refine ⟨hpc1, by omega, ?_, ?_, ?_, (hreg _ _ hsp2).trans (eval_ptr rfl 8),
      (hreg _ _ hbx2).trans (ptr0 rfl), hreg _ _ h142, hreg _ _ h152,
      fun q hq => hreg _ _ (beq_iff_eq.mp (List.all_eq_true.mp hkk2 q hq)),
      (Room.refl h.hdr hr).post hf1 hk1 (fun i hi => hsF i (by omega)) hbF hgF, hl1,
      fun t ht => absurd ht (Nat.not_lt_zero _),
      hf1.mono fun q hq => .inr (.inr (.inr (.inr (hFwin q hq)))), wordsA h hm1 hwf hfo2 hrg2,
      fun q _ hs => hk1 _ hs, by rw [hm1.df]; exact h.df⟩
    · rw [hreg _ _ hax2]
      show BinOp.apply .add .W64 (BitVec.ofNat 64 8) (BinOp.apply .add .W64 (BinOp.apply .shl .W64 (EA.load 1 16 8)
        (BitVec.ofNat 64 4)) (EA.load 1 8 8)) = _
      rw [load_eq (r := 1) (off := 8) rfl hSm (by decide), load_eq (r := 1) (off := 16) rfl hSm (by decide)]
      unfold slot
      rw [hp1]
      exact end16_eq _ _
    · rw [hreg _ _ hcx2, Nat.sub_zero]
      exact (ofNat_toNat' _).symm
    · rw [hreg _ _ hsi2]
      show EA.load 1 16 8 = _
      rw [load_eq (r := 1) rfl hSm (by decide)]

end

end

end X86.Pilot.SpecExtendWith
