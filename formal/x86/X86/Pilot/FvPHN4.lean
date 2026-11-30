module

public import X86.Pilot.FvPHN3

/-!
# `leanvm_fv_prove`'s guest: the new group's element stored (296 to 307), `StoreC`

`ops_apartN`: the instructions' block apart from the groups'. `s296`: `w296` (the element: pc, a vector of capacity
and length 1 over the stored `RHint`; the count one more), `hs_new`, the model one record further. `storeC`.
-/

namespace X86.Pilot.FvPH

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.PushKit
open X86.Pilot.DropCoord (bufB szOf capOf ptrOf lenOf mem_buf SameB)
open X86.Pilot.Drop4 (eAt vv)
open X86.Pilot.NodeAggModel X86.Pilot.FvPModel X86.Pilot.FvPDefs X86.Pilot.FvPCuts X86.Pilot.FvPOwn
open X86.Pilot.FvPG (FW)
open X86.Pilot.FvPHCWalks
open X86.Code.F.Leanvm_fv_prove (code jumps)

@[expose] public section

section
variable [XHost] [AllocModel] {k K Kn Kc : Nat} {M : Ms} {m : MachineData}

omit [XHost] in
/-- **The instructions' block**, if any: owned, apart from the groups'. -/
theorem ops_apartN {d : DataMem} {F : List (BitVec 64 × Nat)} {hs : List (Nat × List HintV)}
    {ops : List (List Nat)} (hS : HS m d F) (hh : HintsAt d (fa m 6384) hs) (ho : OpsAt d (fa m 480) ops)
    (hcap0 : capAt d (fa m 6384) ≠ 0) (hc : capAt d (fa m 480) ≠ 0) :
    OwnF m d (ptrAt d (fa m 480), capAt d (fa m 480) * 40) ∧
      FvPPg.DistR (ptrAt d (fa m 6384), capAt d (fa m 6384) * 32) (ptrAt d (fa m 480), capAt d (fa m 480) * 40) := by
  obtain ⟨hHb, -⟩ := hints_own hS hh hcap0
  have hOb := bufB480 ho hc
  have hbl_d : hbl m d = Drop4.blks d (ptrAt d (fa m 6384)) hs.length ++ bufB d (fa m 6384) ++
      bufB d (fa m 480) := by
    unfold hbl; rw [← hh.len, len_fa, ptr_fa]
  have hown := hS.own
  have hdist := hS.dist
  rw [hbl_d, hHb, hOb] at hown hdist
  have hX := (List.pairwise_append.mp (List.pairwise_append.mp hdist).1).2.2
  exact ⟨hown _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _))),
    hX _ (List.mem_append_right _ (List.mem_singleton_self _)) _ (List.mem_singleton_self _)⟩

/-- **The new group's element stored** (296 to 307). -/
theorem s296 (hp : Placed code k) (hpre : Pre K Kn M m) {j : Nat} {hd : List Nat} {ops : List (List Nat)} {l : Nat}
    {hs : List (Nat × List HintV)} {rest : List UInt8} {pc : Nat} {h : HintV} {rest2 : List UInt8}
    {st : MachineState} (hA : A296 k K m j hd ops l hs rest pc h rest2 st) :
    Eventually stepX (A307 k K m j hd) st := by
  have hB := hA.bd
  have hk := hB.kept
  obtain ⟨cap, ptr, hS, htg, hrb⟩ := hA.vec
  have hh := hA.hl.hints
  have hroom := hA.room
  obtain ⟨-, enw, efr, eap⟩ := elN_ok hS hh hA.room
  have hwf := E296_wf hpre hk hS hh hA.room 0
  have hm := m296 hpre hk hB.rsp hA.r15 0
  ok_split f296 with sp rg ww l0 l8 l16 l24 l6416 l40 di
  refine walk_then hp w296 hwf (by walk_ret) hA.pc' hm ⟨fun st1 hh1 => ?_, trivial⟩
  obtain ⟨hm1, -, hpc1⟩ := hh1
  have hX := xn_of hwf enw hm1 ww
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hsp1 : rspOf st1.data = G m := (hm1.regs .rsp _ sp).trans ((eval_ptr rfl 16).trans (by bv_omega))
  have g := FvPG.g16_nat hpre
  obtain ⟨n1, n2, -⟩ := nums hpre
  have hkl := hpre.kLo
  unfold frame at hkl
  have hB1 := FvPG.bodyX hB st1.pc hsp1 hm1.df hX (fun q hq => by
    rcases hq with ⟨p, hp, a, b⟩ | hq
    · simp only [lim296, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> dsimp only at a b <;> exact FvPG.win_q hpre (by omega) (by omega)
    · obtain ⟨i, hi, rfl⟩ := ByteVecKit.of_inRange hq
      exact FvPG.none_wr hpre (efr i hi)) hk1
  have hlv : ∀ q, live st1.data.dmem q = live st.data.dmem q := congrFun (live_congr fun i hi => hX _ (by
    rintro (hq | hq)
    · exact (FvPG.fw_data hpre hq (by decide)).2 i hi rfl
    · exact not_inRange_of_apart eap.symm base_nw enw hi hq))
  have nX : ∀ o, o < 19608 → (o < 24 ∨ 32 ≤ o) ∧ (o < 6400 ∨ 6408 ≤ o) →
      ¬XN m (eAt (ptrAt st.data.dmem (fa m 6384)) hs.length) (fa m o) := fun o h1 h2 => xn_fa hpre efr h1 h2
  have fw : ∀ o, o + 8 ≤ 19608 → (o + 8 ≤ 24 ∨ 32 ≤ o) ∧ (o + 8 ≤ 6400 ∨ 6408 ≤ o) →
      word st1.data.dmem (fa m o) = word st.data.dmem (fa m o) := fun o h1 h2 =>
    hX.word fun i hi => by rw [FvPNode.fa_add]; exact nX _ (by omega) (by omega)
  have fwN : ∀ o n, o + n ≤ 19608 → (o + n ≤ 24 ∨ 32 ≤ o) ∧ (o + n ≤ 6400 ∨ 6408 ≤ o) →
      wordN st1.data.dmem (fa m o) n = wordN st.data.dmem (fa m o) n := fun o n h1 h2 =>
    wordN_congr fun i hi => hX _ (by rw [FvPNode.fa_add]; exact nX _ (by omega) (by omega))
  have wn : ∀ o o' n, o + 16 = o' → o' + n ≤ 19680 → n ≤ 8 →
      wordN st1.data.dmem (fa m o) n = (loadSym w296.S0.mem 0 o' n).eval (E296 m st.data hs.length 0) :=
    fun o o' n he ho hn => by rw [← FvPOut.fa_ptr, he]; exact FvPG.wN_of hm1 hwf rfl ho hn
  have hpcv : (Sym.load 0 96 4).eval (E296 m st.data hs.length 0) = BitVec.ofNat 64 pc :=
    (ldN hpre hk _ 0 (o := 80) (w := 4) (by decide)).trans hA.s80
  -- the element
  have e1 : (E296 m st.data hs.length 0).regions[1]? =
      some (eAt (ptrAt st.data.dmem (fa m 6384)) hs.length, 32) := rfl
  have ew : ∀ o, o + 8 ≤ 32 → word st1.data.dmem (eAt (ptrAt st.data.dmem (fa m 6384)) hs.length +
      BitVec.ofNat 64 o) = (loadSym w296.S0.mem 1 o 8).eval (E296 m st.data hs.length 0) := fun o ho =>
    Sym.Match.word hm1 hwf (r := 1) (by rw [rg]; rfl) e1 ho
  have hpcW : wordN st1.data.dmem (eAt (ptrAt st.data.dmem (fa m 6384)) hs.length) 4 = BitVec.ofNat 64 pc := by
    have := FvPG.wN_r hm1 hwf (r := 1) e1 (o := 0) (n := 4) (by decide) (by decide)
    rw [BitVec.add_zero, l0, hpcv] at this
    exact this
  have w6400 : word st1.data.dmem (fa m 6400) = BitVec.ofNat 64 (hs.length + 1) := by
    rw [show word st1.data.dmem (fa m 6400) = _ from wn 6400 6416 8 rfl (by decide) (by decide), l6416]
    show BinOp.apply .add .W64 (reg st.data .rbp) (BitVec.ofNat 64 1) = _
    rw [hA.rbp]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [← BitVec.ofNat_add]
  have w24 : word st1.data.dmem (fa m 24) = word st.data.dmem (fa m 6392) := by
    rw [show word st1.data.dmem (fa m 24) = _ from wn 24 40 8 rfl (by decide) (by decide), l40]
    exact ldW hpre hk _ 0 (o := 6392) (by decide)
  obtain ⟨hHS, hHi⟩ := hs_new hS hh hA.room (by rw [htg]; exact hA.t16) hrb
    (fun q hq hne => hX q fun hx => hne (xn_fresh hpre hq hx)) hpcW (by rw [ew 8 (by decide), l8]; rfl)
    (by rw [ew 16 (by decide), l16]; rfl) (by rw [ew 24 (by decide), l24]; rfl)
    (fw 6384 (by decide) (by decide)) (fw 6392 (by decide) (by decide)) w6400 (fw 480 (by decide) (by decide))
    (fw 488 (by decide) (by decide)) hlv hk1 hA.pc32 h hA.dec
  rw [← push_new hA.nw h] at hHi
  -- the loop's facts
  have hops1 : OpsAt st1.data.dmem (fa m 480) ops := by
    refine FvPG.OpsAt.keep hA.hl.ops hX (fun i hi => ?_) (fun hc0 i hi => ?_) hlv hk1
    · rw [FvPNode.fa_add]; exact nX _ (by omega) (by omega)
    · obtain ⟨hO, hD⟩ := ops_apartN hS hh hA.hl.ops (by omega) hc0
      rintro (hq | hq)
      · have := (FvPG.fw_data hpre hq (by decide)).1
        rw [hO.2.2.2.2.2.2 i hi] at this
        cases this
      · have hE := (hints_own hS hh (by omega)).2
        have := off_out hO.2.2.2.1 hE.2.2.2.1 (o := 0) (k := capAt st.data.dmem (fa m 480) * 40)
          (o' := 32 * hs.length) (w := 32) (by dsimp only; omega) (by dsimp only; omega) (.inl hD.2.symm) i hi
        rw [BitVec.add_zero] at this
        exact this hq
  have hrd1 : RdAt m st1.data.dmem rest2 := ⟨hA.rd.ws.keep hX fun p hp i hi hq => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    have hp1 : 10608 ≤ p.1 ∧ p.1 ≤ 10616 := by
      rcases hp with rfl | rfl <;> exact ⟨Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩
    exact nX (p.1 + i) (by omega) (by omega) (by rw [← FvPG.fa_eq]; exact hq), hA.rd.le, hA.rd.sfx⟩
  obtain ⟨hw, h112, h104⟩ := hA.hl.hd
  have hhd1 : HdAt m st1.data.dmem hd := ⟨hw.keep hX fun p hp i hi hq => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    have hp1 : 32 ≤ p.1 ∧ p.1 ≤ 264 := by
      rcases hp with rfl | rfl | rfl | rfl | rfl <;> exact ⟨Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩
    exact nX (p.1 + i) (by omega) (by omega) (by rw [← FvPG.fa_eq]; exact hq),
    by rw [fwN 112 4 (by decide) (by decide)]; exact h112, by rw [fwN 104 4 (by decide) (by decide)]; exact h104⟩
  have hrdi : lo32 (reg st1.data .rdi) = pc := by
    rw [show reg st1.data .rdi = _ from hm1.regs .rdi _ di, hpcv]
    unfold lo32
    rw [BitVec.toNat_ofNat]
    have := hA.pc32
    omega
  exact .done _ ⟨hpc1, hB1, ⟨(hd, ops, pc, pushHint hs pc h), rest2, hintsPre_succ hA.hl.run hA.step, rfl, hrd1,
    hhd1, hops1, hHi, hrdi⟩, hA.hl.lt, hHS, by rw [w24, fw 6392 (by decide) (by decide)],
    by rw [fwN 56 4 (by decide) (by decide)]; exact hA.s56⟩

/-- **`StoreC`**: a new group (`malloc`, the record, the groups' `grow_one` if full, the element). -/
theorem storeC : StoreC M k K Kn Kc := fun hp hc _ hpre _ _ _ _ _ _ _ _ _ _ hP hnw =>
  Eventually.bind (s213C hp hpre hP hnw) fun _ hA =>
    Eventually.bind (s264 hp hc hpre hA) fun _ hA2 =>
      Eventually.bind (s274 hp hc hpre hA2) fun _ hA3 => s296 hp hpre hA3

end

end

end X86.Pilot.FvPH
