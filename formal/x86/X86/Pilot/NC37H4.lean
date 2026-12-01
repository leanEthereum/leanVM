module

public import X86.Pilot.NC37H3
public import X86.Pilot.NC37FKit

/-!
# `induce_basis`' tables task: `high[j]`'s store

`w209b`'s environment (`e209`: the frame and `high[j]`) and what its leaves keep (`s209`): `high[..j + 1]` stored, the
query's blocks, `low` and the second tensor, the frame's table.
-/

namespace X86.Pilot.NC37Model

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.TensorModel
open X86.Code.F.New_call_ccde8afd X86.Pilot.NC37Walks

@[expose] public section

section
variable [XHostV] [AllocModel]

/-- The store's environment: the frame, `high[j]`. -/
abbrev E209 (m d : MachineData) (pH : BitVec 64) (j : Nat) (r : BitVec 64) : Env :=
  Env.ofMachine d [(B m, 384), (pH + BitVec.ofNat 64 (16 * j), 16)] (fun _ => 0) r

theorem e209 {k : Nat} {m : MachineData} (hpre : Pre m) {i : Nat} {p : BitVec 64} {cL : Nat} {pL : BitVec 64}
    {c2 : Nat} {p2 pH : BitVec 64} {j : Nat} {st : MachineState} (hC : C209 k m i p cL pL c2 p2 pH j st)
    (r : BitVec 64) :
    (E209 m st.data pH j r).WF ∧ Match (E209 m st.data pH j r) S209b st.data ∧
      Apart (pH + BitVec.ofNat 64 (16 * j)) 16 (B m) 384 := by
  obtain ⟨g0, g1, g2, g3⟩ := geo hpre
  have hq := hC.q
  have hk := hq.bs.cf.kept
  have hjn := hC.jn
  obtain ⟨hFm, hFn⟩ := frame_ok hpre hk
  have hBH := hq.fb.blk (pH, nH m * 16) (by simp)
  have hpH : 0 < nH m * 16 := by have := nH_pos m; omega
  have hn := hBH.nw
  unfold NoWrap at hn
  have eh : (pH + BitVec.ofNat 64 (16 * j)).toNat = pH.toNat + 16 * j :=
    toNat_add_ofNat _ _ (by omega_only [hn, hjn])
  have hM : Mapped st.data.dmem (pH + BitVec.ofNat 64 (16 * j)) 16 := hBH.map.shift (by omega_only [hjn])
  have hN : NoWrap (pH + BitVec.ofNat 64 (16 * j)) 16 := NoWrap.shift hBH.nw (by omega_only [hjn]) (by decide)
  have aw := blk_win hpre hBH hpH
  unfold Apart at aw
  have g1' : (Wn m).toNat + (stack + 664) = (rspOf m).toNat := by rw [g1]; exact Nat.sub_add_cancel g0
  have g2' : (B m).toNat + 376 = (rspOf m).toNat := by rw [g2]; exact Nat.sub_add_cancel (by omega_only [g0])
  have hap1 : Apart (pH + BitVec.ofNat 64 (16 * j)) 16 (B m) 384 := by
    unfold Apart
    rw [eh]
    omega_only [aw, g1', g2', hjn]
  have hwf : (E209 m st.data pH j r).WF := by
    have a := hap1
    unfold Apart at a
    rw [eh] at a
    env_with [⟨hFm, hFn⟩, ⟨hM, hN⟩] [g0, g2, g3, a, eh]
  have hal0 : ((E209 m st.data pH j r).base 0).toNat % 2 ^ 4 = 0 := by
    rw [Env.base_eq (b := B m) (n := 384) rfl, g2]
    have := hpre.al
    omega_only [this, g0]
  have h0 : Match (E209 m st.data pH j r) (init [384, 16] [(.r12, .ptr 0 288), (.rsp, .ptr 0 16)]) st.data :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hq.r12.trans (eval_ptr rfl 288).symm, hq.rsp.trans (eval_ptr rfl 16).symm,
      trivial⟩ trivial trivial trivial
  refine ⟨hwf, (h0.withAlign hal0).withAlias ?_, hap1⟩
  show BinOp.apply .add .W64 (st.data.regs.get64 .rbx)
    (BinOp.apply .shl .W64 (st.data.regs.get64 .r15) (BitVec.ofNat 64 4)) = _
  rw [Env.base_eq (b := pH + BitVec.ofNat 64 (16 * j)) (n := 16) rfl, BitVec.ofInt_ofNat, BitVec.add_zero,
    show st.data.regs.get64 .rbx = pH from hC.rbx, show st.data.regs.get64 .r15 = BitVec.ofNat 64 j from hC.r15,
    shl4N]
  simp only [BinOp.apply, low_W64, ext_W64]

/-- **What `w209b`'s leaves keep**: `high[..j + 1]` stored, `Bs`, the blocks, `low` and the second tensor, the
frame's table. -/
theorem s209 {k : Nat} {m : MachineData} (hpre : Pre m) {i : Nat} {p : BitVec 64} {cL : Nat} {pL : BitVec 64}
    {c2 : Nat} {p2 pH : BitVec 64} {j : Nat} {st : MachineState} (hC : C209 k m i p cL pL c2 p2 pH j st)
    {r : BitVec 64} (hwf : (E209 m st.data pH j r).WF) (hap1 : Apart (pH + BitVec.ofNat 64 (16 * j)) 16 (B m) 384)
    {S : SState} {st' : MachineState} (hm1 : Match (E209 m st.data pH j r) S st'.data)
    (hww : writesWithin S [(0, 8, 16), (1, 0, 16)] = true) (hr : S.regions = [384, 16])
    (h0 : loadSym S.mem 1 0 8 = .load 0 112 8) (h8 : loadSym S.mem 1 8 8 = .load 0 120 8) :
    Bs m i st'.data ∧ FB m i (bl3 m p cL pL c2 p2 ++ [(pH, nH m * 16)]) st'.data.dmem ∧
      WordsAt st'.data.dmem (B m) (tbH m i cL pL c2 p2 pH) ∧ LH m i cL pL c2 p2 st'.data.dmem ∧
      ∀ j' < j + 1, ∀ h < 2, word st'.data.dmem (pH + BitVec.ofNat 64 (16 * j' + 8 * h)) = hiW m i j' h := by
  obtain ⟨g0, g1, g2, g3⟩ := geo hpre
  have hq := hC.q
  have hk := hq.bs.cf.kept
  have hie := hq.ie
  have hjn := hC.jn
  obtain ⟨hFm, hFn⟩ := frame_ok hpre hk
  have mH : (pH, nH m * 16) ∈ bl3 m p cL pL c2 p2 ++ [(pH, nH m * 16)] := by simp
  have hBH := hq.fb.blk _ mH
  have hn := hBH.nw
  unfold NoWrap at hn
  have eh : (pH + BitVec.ofNat 64 (16 * j)).toNat = pH.toNat + 16 * j :=
    toNat_add_ofNat _ _ (by omega_only [hn, hjn])
  have e8 := fr_nat hpre (o := 8) (by decide)
  have hsubR : ∀ a, InRange (pH + BitVec.ofNat 64 (16 * j)) 16 a → InRange pH (nH m * 16) a := fun a h => by
    rw [inRange_iff (by rw [eh]; omega_only [hn, hjn]), eh] at h
    rw [inRange_iff hn]
    omega_only [h, hjn]
  have hX : ∀ a, (∃ q ∈ [(0, 8, 16), (1, 0, 16)], ∃ b sz, (E209 m st.data pH j r).regions[q.1]? = some (b, sz) ∧
      b.toNat + q.2.1 ≤ a.toNat ∧ a.toNat < b.toNat + q.2.2) →
      (Wr m st.data.dmem i a ∧ ¬InRange base size a) ∧
        (InRange (B m + BitVec.ofNat 64 8) 8 a ∨ InRange (pH + BitVec.ofNat 64 (16 * j)) 16 a) := by
    rintro a ⟨q, hq', b, sz, hb, h1, h2⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
    rcases hq' with rfl | rfl
    · have hw := wr_frame hpre (d := st.data) (vars := fun _ => 0) (ret := r)
        (R := [(B m, 384), (pH + BitVec.ofNat 64 (16 * j), 16)]) rfl (lim := [(0, 8, 16)]) (by decide)
        ⟨(0, 8, 16), List.mem_singleton_self _, b, sz, hb, h1, h2⟩
      simp only [Env.ofMachine_regions, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      refine ⟨⟨.inr (.inr (.inl hw.1)), hw.2⟩, .inl ?_⟩
      rw [inRange_iff (by rw [e8]; omega_only [g0, g2, g3]), e8]
      dsimp only at h1 h2
      omega_only [h1, h2]
    · simp only [Env.ofMachine_regions, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
        Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      have hin : InRange (pH + BitVec.ofNat 64 (16 * j)) 16 a := by
        rw [inRange_iff (by rw [eh]; omega_only [hn, hjn]), eh]
        dsimp only at h1 h2
        rw [eh] at h1 h2
        omega_only [h1, h2]
      exact ⟨⟨hq.fb.wr hq.bs.done mH (hsubR a hin), not_both hBH.rg hBH.nw base_nw (hsubR a hin)⟩, .inr hin⟩
  have hf1 := hm1.sameOutside_within hwf hww
  have hk1 : Kept st.data.dmem st'.data.dmem := hm1.kept hwf
  have hlv := live_nreg hf1 fun a h => (hX a h).1.2
  have hapR : ∀ q ∈ ([(0, 8, 16), (1, 0, 16)] : List (Nat × Nat × Nat)), q.1 ≠ 0 → ∀ b sz',
      [(B m, 384), (pH + BitVec.ofNat 64 (16 * j), 16)][q.1]? = some (b, sz') → Apart b q.2.2 (B m) 384 := by
    intro q hq' hne b sz' hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
    rcases hq' with rfl | rfl
    · exact absurd rfl hne
    · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      exact hap1
  have hcf1 := CallFrame.walk hq.bs.cf hm1 hwf hww (r := 0) (sz := 384) rfl (by simp [wordsAvoid, ws]) hapR
  have hbw : ∀ y ∈ bl3 m p cL pL c2 p2, ∀ o, o + 8 ≤ y.2 →
      word st'.data.dmem (y.1 + BitVec.ofNat 64 o) = word st.data.dmem (y.1 + BitVec.ofNat 64 o) := by
    intro y hy o ho
    have hy' : y ∈ bl3 m p cL pL c2 p2 ++ [(pH, nH m * 16)] := List.mem_append_left _ hy
    have hYH := (List.pairwise_append.mp hq.fb.pw).2.2 y hy (pH, nH m * 16) (List.mem_singleton_self _)
    refine hq.fb.word hf1 hy' (fun a ha hx => ?_) ho
    rcases (hX a hx).2 with h | h
    · exact blk_notCall hpre (hq.fb.blk y hy') ha (o := 8) (n' := 8) (by decide) (.inr (.inr (.inr h)))
    · exact not_both hYH (hq.fb.blk y hy').nw hBH.nw ha (hsubR a h)
  have hld : ∀ o, o + 8 ≤ 384 → (E209 m st.data pH j r).load 0 o 8 = word st.data.dmem (B m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq (r := 0) rfl hFm ho
  refine ⟨hq.bs.gen hpre (Nat.le_of_lt hie) hcf1 (keptX_of hk1) hf1 (fun a h => (hX a h).1.1) (fun a _ => hlv a)
      (fun _ _ _ x _ => hlv x.1),
    hq.fb.gen hpre (Nat.le_of_lt hie) hk hf1 (fun a h => (hX a h).1.1)
      (fun x hx => (hq.fb.blk x hx).map.of_kept hk1) (fun x _ => hlv x.1),
    WordsAt.walk (X86.Cfg.WordsAt.sub hq.tw fun q hq' => List.mem_append_left _ hq') hm1 hwf hww (r := 0) (sz := 384)
      rfl (by simp [wordsAvoid, tbH, tb167, vecT]) hapR,
    ⟨hC.lh.c63, hC.lh.le, ?_, hC.lh.c63', hC.lh.le2, ?_⟩, fun j' hj' h hh => ?_⟩
  · rw [vals_of (hbw (pL, cL * 8) (by simp [bl3])) (by have := hC.lh.le; dsimp only; omega)]
    exact hC.lh.lv
  · rw [vals_of (hbw (p2, c2 * 8) (by simp [bl3])) (by have := hC.lh.le2; dsimp only; omega)]
    exact hC.lh.hv
  rcases Nat.lt_succ_iff_lt_or_eq.mp hj' with hlt | rfl
  · rw [hf1.word fun t ht hx => ?_]
    · exact hC.hw j' hlt h hh
    have ea : (pH + BitVec.ofNat 64 (16 * j' + 8 * h) + BitVec.ofNat 64 t).toNat =
        pH.toNat + (16 * j' + 8 * h + t) := by
      rw [← add_ofNat_add, toNat_add_ofNat _ _ (by omega_only [hn, hlt, hjn, hh, ht])]
    have hin : InRange pH (nH m * 16) (pH + BitVec.ofNat 64 (16 * j' + 8 * h) + BitVec.ofNat 64 t) := by
      rw [inRange_iff hn, ea]
      omega_only [hlt, hjn, hh, ht]
    rcases (hX _ hx).2 with h' | h'
    · exact blk_notCall hpre hBH hin (o := 8) (n' := 8) (by decide) (.inr (.inr (.inr h')))
    · rw [inRange_iff (by rw [eh]; omega_only [hn, hjn]), eh, ea] at h'
      omega_only [h', hlt, hh, ht]
  · have hm0 := hm1.word hwf (r := 1) (sz := 16) (by rw [hr]; rfl) rfl (show 0 + 8 ≤ 16 by decide)
    have hm8 := hm1.word hwf (r := 1) (sz := 16) (by rw [hr]; rfl) rfl (show 8 + 8 ≤ 16 by decide)
    rw [h0, add_ofNat_zero] at hm0
    rw [h8, ← add_ofNat_add] at hm8
    have t112 := hq.tw (112, hiW m i j' 0) (by simp)
    have t120 := hq.tw (120, hiW m i j' 1) (by simp)
    rcases (show h = 0 ∨ h = 1 by omega) with rfl | rfl
    · rw [show 16 * j' + 8 * 0 = 16 * j' by omega, hm0]
      exact (hld 112 (by decide)).trans t112
    · rw [show 16 * j' + 8 * 1 = 16 * j' + 8 by omega, hm8]
      exact (hld 120 (by decide)).trans t120

end

end

end X86.Pilot.NC37Model
