module

public import X86.Pilot.FvPGOpGrow4

/-!
# `leanvm_fv_prove`'s guest: back from `grow_one` at 107

`G107`: the vector grown (its contents moved, the block fresh since the entry, aligned to 8), the fields in their
slots. `afterGrow`: from `w92`'s call leaf and `grow_one`'s contract (`growPost`).
-/

namespace X86.Pilot.FvPG

open X86 X86.Sym X86.Code X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.ADCallees
open X86.Pilot.FvPModel X86.Pilot.FvPDefs X86.Pilot.FvPCuts X86.Pilot.FvPOwn X86.Pilot.FvPOut X86.Pilot.FvPGOpWalks
open X86.Pilot.GrowKit
open X86.Code.F.Leanvm_fv_prove (code jumps)

@[expose] public section

section
variable [XHost] [AllocModel] {k K Kn Kc : Nat} {M : Ms} {m : MachineData}

/-- **Back from `grow_one` at 107.** -/
structure G107 (k K : Nat) (m : MachineData) (i : Nat) (hd : List Nat) (ops : List (List Nat)) (rest : List UInt8)
    (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 107)
  bd : Body K m st
  ls : LS m i hd ops rest st.data
  lt : lenAt st.data.dmem (fa m 480) < capAt st.data.dmem (fa m 480)
  r12 : reg st.data .r12 = BitVec.ofNat 64 (32 + 40 * i)
  r13 : reg st.data .r13 = BitVec.ofNat 64 i
  len : 48 ≤ rest.length
  ok : opOk (opW rest) = true
  rd : RdAt m st.data.dmem (rest.drop 48)
  sl : SlotsOp m st.data (opW rest)

/-- **Back from `grow_one`.** -/
theorem afterGrow (hpre : Pre K Kn M m) {i : Nat} {hd : List Nat} {ops : List (List Nat)} {rest : List UInt8}
    {st st1 st2 : MachineState} (hA : A92 k K m i hd ops rest st)
    (hs01 : SameOutside st.data.dmem st1.data.dmem (FW m lim92)) (hk1 : Kept st.data.dmem st1.data.dmem)
    (hsp1 : rspOf st1.data = G m - 8#64) (hdi1 : reg st1.data .rdi = fa m 480) (hdf1 : st1.data.df = st.data.df)
    (h12 : reg st1.data .r12 = reg st.data .r12) (h13 : reg st1.data .r13 = reg st.data .r13)
    (hsl1 : SlotsOp m st1.data (opW rest)) (hfull : reg st.data .r13 = word st.data.dmem (fa m 480))
    (hpc2 : st2.pc = Host.addrOf (k + 107)) (hsp2 : rspOf st2.data = rspOf st1.data + 8#64)
    (hpost : GrowOne.Post 8 40 st1.data st2.data) : G107 k K m i hd ops rest st2 := by
  have hB := hA.bd
  have hk := hB.kept
  have hls1 := LS.keep hpre hA.ls hs01 (by decide) hk1
  have hrd1 := RdAt.keep hpre hA.rd hs01 (by decide)
  have hk1' := hk.trans hk1
  obtain ⟨hli, hi⟩ := len_i hls1
  have hc01 := fw_word hpre hs01 (ps := prot) (by decide) (r := (496, 520)) (by simp [prot]) (o := 480) (by decide)
    (by decide) (by decide)
  have hfull1 : lenAt st1.data.dmem (fa m 480) = capAt st1.data.dmem (fa m 480) := by
    rw [hli]
    unfold capAt
    rw [hc01, ← hfull, hA.r13, BitVec.toNat_ofNat]
    omega
  obtain ⟨hfit, -, -, -, hwN, -, hvM, hvN, hvG, hvW, -⟩ := gFacts hpre hls1 hk1' hsp1 hfull1
  obtain ⟨hV2, hcap2, hlen2, -, hMv, hso, hsv⟩ := growPost hdi1 hls1.ops.vec hfull1 hfit (by decide)
    (show (40 : Nat) = 8 * 5 from rfl) (by decide) hvM hvN hvG hvW hwN hpost
  have hso' : SameOutside st1.data.dmem st2.data.dmem (gx m st1.data st2.data) := hso
  have hk2 : Kept m.dmem st2.data.dmem := fun q hq => hsv.2.1 q (old_none hls1 hq) (hk1' q hq)
  have hsp2' : rspOf st2.data = G m := by rw [hsp2, hsp1]; exact BitVec.sub_add_cancel _ _
  have g := g16_nat hpre
  obtain ⟨n1, n2, -⟩ := nums hpre
  have hl92 : ∀ p ∈ lim92, 8 ≤ p.2.1 ∧ p.2.2 ≤ 19624 := by decide
  have hB2 := bodyX' hB st2.pc hsp2' (hsv.2.2.trans hdf1) (hs01.trans hso') (fun q hq => by
    rcases hq with ⟨p, hp, a, b⟩ | h
    · have := hl92 p hp
      exact win_q hpre (by omega) (by omega)
    · exact gx_wr hpre hls1 hk1' hsp1 hMv h) hk2
  have gf : ∀ o, o < 19608 → (o < 480 ∨ 496 ≤ o) → ¬gx m st1.data st2.data (fa m o) := fun o h1 h2 =>
    gx_frame hpre hls1 hk1' hsp1 hMv h1 h2
  have wk : ∀ o, o + 8 ≤ 19608 → (o + 8 ≤ 480 ∨ 496 ≤ o) → word st2.data.dmem (fa m o) = word st1.data.dmem (fa m o) :=
    fun o h1 h2 => hso'.word fun j hj => by rw [FvPNode.fa_add]; exact gf _ (by omega) (by omega)
  have wkN : ∀ o n, o + n ≤ 19608 → (o + n ≤ 480 ∨ 496 ≤ o) →
      wordN st2.data.dmem (fa m o) n = wordN st1.data.dmem (fa m o) n :=
    fun o n h1 h2 => wordN_congr fun j hj => hso' _ (by rw [FvPNode.fa_add]; exact gf _ (by omega) (by omega))
  have hcap : capAt st2.data.dmem (fa m 480) = ncap 40 i := by rw [hcap2, ← hfull1, hli]
  have hn : i + 1 ≤ ncap 40 i := by unfold ncap; omega
  have hn63 : ncap 40 i * 40 < 2 ^ 63 := by rw [← hcap]; exact hV2.capOk
  obtain ⟨hw, h112, h104⟩ := hls1.hd
  have hd2 : HdAt m st2.data.dmem hd := by
    refine ⟨fun p hp => ?_, by rw [wkN 112 4 (by decide) (by decide)]; exact h112,
      by rw [wkN 104 4 (by decide) (by decide)]; exact h104⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · rw [show G m + BitVec.ofNat 64 32 = fa m 32 from rfl, wk 32 (by decide) (by decide)]; exact wAt hw (.head _)
    · rw [show G m + BitVec.ofNat 64 48 = fa m 48 from rfl, wk 48 (by decide) (by decide)]
      exact wAt hw (.tail _ (.head _))
    · rw [show G m + BitVec.ofNat 64 88 = fa m 88 from rfl, wk 88 (by decide) (by decide)]
      exact wAt hw (.tail _ (.tail _ (.head _)))
    · rw [show G m + BitVec.ofNat 64 256 = fa m 256 from rfl, wk 256 (by decide) (by decide)]
      exact wAt hw (.tail _ (.tail _ (.tail _ (.head _))))
    · rw [show G m + BitVec.ofNat 64 264 = fa m 264 from rfl, wk 264 (by decide) (by decide)]
      exact wAt hw (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
  have hops2 : OpsAt st2.data.dmem (fa m 480) ops := by
    refine ⟨hV2, hlen2.trans hls1.ops.len, fun j hj => OpM.shift (hls1.ops.op j hj) fun t ht => ?_,
      fun _ => hMv.2.2.2.2.1⟩
    have hl := hls1.ops.len
    have hc0 : capAt st1.data.dmem (fa m 480) ≠ 0 := by omega
    have hb : blkAt st1.data.dmem (fa m 480) 40 = capAt st1.data.dmem (fa m 480) * 40 := by
      unfold blkAt; rw [iteF hc0]
    rw [← add_ofNat_add, ← add_ofNat_add]
    refine hMv.2.2.2.2.2.1 (40 * j + t) ?_
    rw [hb, ← hfull1, hli]
    omega
  have hfr2 : capAt st2.data.dmem (fa m 480) ≠ 0 → ∀ j < capAt st2.data.dmem (fa m 480) * 40,
      m.dmem.get? (ptrAt st2.data.dmem (fa m 480) + BitVec.ofNat 64 j) = none := fun _ j hj => by
    rw [hcap] at hj
    cases e : m.dmem.get? (ptrAt st2.data.dmem (fa m 480) + BitVec.ofNat 64 j) with
    | none => rfl
    | some y =>
      refine absurd (inRange_at (a := ptrAt st2.data.dmem (fa m 480)) hj (by omega)) ?_
      have := new_none hls1 hk1' hMv (q := ptrAt st2.data.dmem (fa m 480) + BitVec.ofNat 64 j) (by rw [e]; rfl)
      rwa [← hfull1, hli] at this
  refine ⟨hpc2, hB2, ⟨hls1.run, hls1.lt, hd2, hops2, hfr2⟩, ?_, by rw [hsv.1 .r12 rfl, h12]; exact hA.r12,
    by rw [hsv.1 .r13 rfl, h13]; exact hA.r13, hA.len, hA.ok, ⟨hrd1.ws.keep hso' fun p hp j hj hq => ?_, hrd1.le,
      hrd1.sfx⟩, hsl1.keep (fun o n hon => ?_) (wk 56 (by decide) (by decide)) hsv.1⟩
  · rw [hlen2, hli, hcap]; omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact gf (10608 + j) (by omega) (by omega) (by rw [← fa_eq]; exact hq)
    · exact gf (10616 + j) (by omega) (by omega) (by rw [← fa_eq]; exact hq)
  · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hon
    rcases hon with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      exact wkN _ _ (by decide) (by decide)

end

end

end X86.Pilot.FvPG
