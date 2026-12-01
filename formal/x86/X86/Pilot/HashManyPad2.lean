module

public import X86.Pilot.HashManyPad
public import X86.Pilot.HashManyBlock
public import X86.Cfg.Tac

/-!
# Pilot: `hash_many_from_state_uninit`, the padding and the last permutation

The padding's walk (`wV`, one per tail word count `w`): lane `w` of each state with the partial word and the padding
byte, `END_BIT` into lane 16 (`vlanes`: every lane the final block XORed into the state after the whole blocks); then
`lanes::permute::<Avx2>`, whose states are the four digests' (`vstep`).
-/

namespace X86.Pilot.HashMany

open X86.Sym X86.Model.Keccak X86.Code.F.Lanes_hash_many_from_state_uninit_ef7f690a
open X86.Pilot.KeccakF (rcL rcBytes tbl lanesAt)
open X86.Pilot.PermuteAvx2 (m0L m1L maskBytes)
open X86.Pilot.HashFromState (xorBlock)

@[expose] public section

/-- A walk's writes within wider ranges. -/
theorem writesWithin_mono {S : SState} {lim lim' : List (Nat × Nat × Nat)} (h : writesWithin S lim = true)
    (hl : ∀ p ∈ lim, ∃ q ∈ lim', q.1 = p.1 ∧ q.2.1 ≤ p.2.1 ∧ p.2.2 ≤ q.2.2) :
    writesWithin S lim' = true := by
  unfold writesWithin at h ⊢
  rw [List.all_eq_true] at h ⊢
  intro w hw
  obtain ⟨p, hp, hc⟩ := List.any_eq_true.mp (h w hw)
  obtain ⟨q, hq, h1, h2, h3⟩ := hl p hp
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
  exact List.any_eq_true.mpr ⟨q, hq, by
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
    exact ⟨⟨by omega, by omega⟩, by omega⟩⟩

/-- Lane `j` of input `i`'s last permutation's input. -/
def padLane (m : MachineData) (i j : Nat) : BitVec 64 :=
  if j < 17 then (lane (Ab m i (nbOf m)) j).toBitVec ^^^ tailAt m.dmem (inp m i) (lenOf m) j
  else (lane (Ab m i (nbOf m)) j).toBitVec

section
variable [XHostV]

/-- The padding's environment: the whole frame, the pushes, lane `w` with the partial words as variables. -/
def EV (k : Nat) (m d : MachineData) (g : Nat) : Env :=
  Env.ofMachine d [(G m, 2944), (SA m, 56)] (vw m g) (Host.addrOf (k + 260)).toBitVec

theorem ev_wf {k : Nat} {m : MachineData} (hpre : Pre m) {g : Nat} {st : MachineState} (hV : V251 k m g st) :
    (EV k m st.data g).WF := by
  have P := pn hpre
  obtain ⟨gsa, gf, gg, gt, glo, ghi⟩ := P.geo
  obtain ⟨hmG, hnG⟩ := mapG hpre hV.gc.cf.kept (n := 2944) (by decide)
  obtain ⟨hmS, hnS⟩ := mapSA hpre hV.gc.cf.kept
  simp only [EV]
  env_wf

theorem ev_match {k : Nat} {m : MachineData} (hpre : Pre m) {g : Nat} {st : MachineState} (hV : V251 k m g st) :
    Match (EV k m st.data g) (SV (wOf m)) st.data := by
  have P := pn hpre
  obtain ⟨gsa, gf, gg, gt, glo, ghi⟩ := P.geo
  have hm0 : Match (EV k m st.data g) (init [2944, 56] [(.rsp, .ptr 0 1024), (.r14, .ptr 0 (2112 + 32 * wOf m))])
      st.data := match_ofMachine ⟨rfl, rfl, trivial⟩
    ⟨hV.gc.rsp.trans (by rw [fG]; exact (eval_ptr rfl 1024).symm), hV.r14.trans (by
      rw [fo, show 1024 + (1088 + 32 * wOf m) = 2112 + 32 * wOf m by omega]; exact (eval_ptr rfl _).symm), trivial⟩
    trivial trivial trivial
  exact (hm0.withAlign (r := 0) (k := 5) (by align_omega)).withVReg .mm0 (hV.z0.trans rfl)

/-- **The padding's lanes**: every lane of each state, the final block XORed into the state after the whole
blocks. -/
theorem vlanes {k : Nat} {m : MachineData} (hpre : Pre m) {g : Nat} {st : MachineState} (hV : V251 k m g st)
    {lf : Leaf} (hE : vLeaf (wOf m) lf = true) {st1 : MachineState} (hm1 : Match (EV k m st.data g) lf.S st1.data) :
    ∀ j < 25, ∀ s < 4,
      word st1.data.dmem (G m + BitVec.ofNat 64 (2112 + 32 * j + 8 * s)) = padLane m (4 * g + s) j := by
  have P := pn hpre
  obtain ⟨gsa, gf, gg, gt, glo, ghi⟩ := P.geo
  have hgc := hV.gc
  have hlt := hgc.lt
  obtain ⟨hmG, hnG⟩ := mapG hpre hgc.cf.kept (n := 2944) (by decide)
  have g0 := hnG
  unfold NoWrap at g0
  have hwl : wOf m < 17 := by unfold wOf; omega
  have hwf := ev_wf hpre hV
  unfold vLeaf at hE
  ok_split hE with hcd hstop hreg hdi hsp hkp hall hww
  have hfr := X86.Cfg.frR hm1 hwf hww (r := 0) rfl rfl
  simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left] at hfr
  have hld : ∀ o, o + 8 ≤ 2944 → (EV k m st.data g).load 0 o 8 = word st.data.dmem (G m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq (r := 0) rfl hmG ho
  have hW : ∀ o, o + 8 ≤ 2944 →
      word st1.data.dmem (G m + BitVec.ofNat 64 o) = (loadSym lf.S.mem 0 o 8).eval (EV k m st.data g) :=
    fun o ho => hm1.word hwf (r := 0) (sz := 2944) (by rw [hreg]; rfl) rfl ho
  have hxor : ∀ a b : BitVec 64, BinOp.apply .xor .W64 a b = a ^^^ b := fun a b => by
    simp only [BinOp.apply, low_W64, ext_W64]
  have hcw : ∀ s < 4, (EV k m st.data g).load 0 (1280 + 8 * s) 8 = padV m ∧
      (EV k m st.data g).load 0 (1248 + 8 * s) 8 = endV := by
    intro s hs
    rw [hld _ (by omega), hld _ (by omega)]
    rcases (show s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 by omega) with rfl | rfl | rfl | rfl <;>
      exact ⟨hgc.cc.word_at (by simp [cs, gw]), hgc.cc.word_at (by simp [cs, gw])⟩
  have hold : ∀ j < 25, ∀ s < 4, word st.data.dmem (G m + BitVec.ofNat 64 (2112 + 32 * j + 8 * s)) =
      stK m (4 * g + s) (nbOf m) (wOf m) j := by
    intro j hj s hs
    have h := hV.st j hj s hs
    rwa [fo, show 1024 + (1088 + 32 * j + 8 * s) = 2112 + 32 * j + 8 * s by omega] at h
  intro j hj s hs
  have hc := List.all_eq_true.mp hall s (List.mem_range.mpr hs)
  by_cases hjw : j = wOf m
  · subst hjw
    by_cases hw16 : wOf m < 16
    · simp only [hw16, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hc
      obtain ⟨hc1, -⟩ := hc
      have ht : tailAt m.dmem (inp m (4 * g + s)) (lenOf m) (wOf m) = pw m (4 * g + s) ^^^ padV m := by
        rw [tail_w]; simp only [show wOf m ≠ 16 by omega, ↓reduceIte]; exact BitVec.xor_zero
      rw [hW _ (by omega), hc1]
      show BinOp.apply .xor .W64 (vw m g s) ((EV k m st.data g).load 0 (1280 + 8 * s) 8) = _
      rw [(hcw s hs).1, hxor]
      simp only [padLane, hwl, ↓reduceIte, ht, vw, BitVec.xor_assoc]
    · have hw : wOf m = 16 := by omega
      simp only [hw16, ↓reduceIte, beq_iff_eq] at hc
      have ht : tailAt m.dmem (inp m (4 * g + s)) (lenOf m) (wOf m) = pw m (4 * g + s) ^^^ padV m ^^^ endV := by
        rw [tail_w]; simp [hw]
      rw [show 2112 + 32 * wOf m + 8 * s = 2624 + 8 * s by omega, hW _ (by omega), hc]
      show BinOp.apply .xor .W64 ((EV k m st.data g).load 0 (1248 + 8 * s) 8)
        (BinOp.apply .xor .W64 (vw m g s) ((EV k m st.data g).load 0 (1280 + 8 * s) 8)) = _
      rw [(hcw s hs).1, (hcw s hs).2, hxor, hxor]
      simp only [padLane, hwl, ↓reduceIte, ht, vw]
      rw [BitVec.xor_comm endV]
      simp only [BitVec.xor_assoc]
  · by_cases h16 : j = 16
    · subst h16
      have hw16 : wOf m < 16 := by omega
      simp only [hw16, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hc
      obtain ⟨-, hc2⟩ := hc
      rw [show 2112 + 32 * 16 + 8 * s = 2624 + 8 * s by omega, hW _ (by omega), hc2]
      show BinOp.apply .xor .W64 ((EV k m st.data g).load 0 (1248 + 8 * s) 8)
        ((EV k m st.data g).load 0 (2624 + 8 * s) 8) = _
      rw [(hcw s hs).2, hld _ (by omega), show 2624 + 8 * s = 2112 + 32 * 16 + 8 * s by omega,
        hold 16 (by decide) s hs, hxor]
      simp only [padLane, stK, tail_16 hw16, show ¬16 < wOf m by omega, ↓reduceIte, Nat.reduceLT]
      exact BitVec.xor_comm _ _
    · rw [X86.Cfg.keepW hfr (by rw [toNat_add_ofNat _ _ (by omega)]; omega) fun p hp => by
        rw [toNat_add_ofNat _ _ (by omega)]; omega, hold j hj s hs]
      unfold padLane stK
      by_cases hjl : j < wOf m
      · have hb : 136 * nbOf m + 8 * j + 8 ≤ lenOf m := by unfold nbOf wOf at *; omega
        rw [tail_lt (mapIn hpre (Kept.refl m.dmem) (i := 4 * g + s) (by omega) hb).1 hjl]
        simp only [hjl, show j < 17 by omega, ↓reduceIte]
      · by_cases h17 : j < 17
        · rw [tail_gt (by omega) (by omega)]
          simp only [hjl, h17, ↓reduceIte]
          exact BitVec.xor_zero.symm
        · simp only [hjl, h17, ↓reduceIte]

end

end

end X86.Pilot.HashMany
