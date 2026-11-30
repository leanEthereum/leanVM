module

public import X86.Pilot.ADWt6
import all X86.Pilot.ADWalks
public meta import X86.Code.F.Deferred_aggregate_deferred_claims
public meta import X86.Sym

/-!
# `aggregate_deferred_claims`'s weights: the table freed (493 to 497)
-/

namespace X86.Pilot.ADWt

open X86 X86.Model X86.Model.Keccak X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit
open X86.Pilot.MallocKit X86.Pilot.ADModel X86.Pilot.ADCallees X86.Pilot.ADDefs X86.Pilot.ADCuts X86.Pilot.ADKit
open X86.Pilot.ADKit2 X86.Pilot.ADCallPre X86.Pilot.ADEntry X86.Pilot.ADChild X86.Pilot.ADGrind X86.Pilot.ADLow
open X86.Pilot.SampleVecModel X86.Pilot.ADWalks X86.Code.F.Deferred_aggregate_deferred_claims

@[expose] public section

section
variable [XHost] [AllocModel] {K Kc D : Nat} {m : MachineData}

omit [XHost] [AllocModel] in
theorem hs5_hdr40 : ∀ v ∈ hs5 m, v = sv m ∨ ∃ o, v = fa m o ∧ 40 ≤ o ∧ o + 24 ≤ 1000 := by
  intro v hv
  simp only [hs5, hs3, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact .inl rfl
  · exact .inr ⟨232, rfl, by decide, by decide⟩
  · exact .inr ⟨56, rfl, by decide, by decide⟩
  · exact .inr ⟨104, rfl, by decide, by decide⟩
  · exact .inr ⟨128, rfl, by decide, by decide⟩
  · exact .inr ⟨208, rfl, by decide, by decide⟩
  · exact .inr ⟨80, rfl, by decide, by decide⟩

/-- **The weights' loop's foot** (497): the table freed. -/
structure A497 (k K : Nat) (m : MachineData) (n i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 497)
  bd : Body K m st
  nonce : IsNonce (f1 (inOf m)) lamBits n
  lt : i < nc m
  rbp : st.data.regs.get64 .rbp = BitVec.ofNat 64 (40 * i)
  r12 : st.data.regs.get64 .r12 = ptrAt st.data.dmem (fa m 104) + BitVec.ofNat 64 (8 + 16 * i)
  r13 : st.data.regs.get64 .r13 = BitVec.ofNat 64 (40 * nc m)
  ws : WordsAt st.data.dmem (G m) (ws5 m st.data.dmem)
  fs : FsAt m st.data.dmem (rlo gS (inOf m) n 10).2.2.1
  hp : Heap K m st.data.dmem (hs5 m) []
  ms : vecV st.data.dmem (fa m 232) = ofW (BitVec.ofNat 64 n) :: (rlo gS (inOf m) n 10).1
  cs : vecV st.data.dmem (fa m 56) = (rlo gS (inOf m) n 10).2.1
  lo : Lo m n st.data.dmem
  rw : vecV st.data.dmem (fa m 128) = rows0 gS (inOf m) n
  wt : vecV st.data.dmem (fa m 80) = wtsTo gS (inOf m) (rlo gS (inOf m) n 10).2.2.2.2 (i + 1)

/-- **The table freed** (493 to 497). -/
theorem step493 {k : Nat} (hp : Placed code k) (hc : Calls Kc D) (hpre : Pre K Kc m) {n i : Nat}
    {st : MachineState} (hA : A493 k K m n i st) : Eventually stepX (A497 k K m n i) st := by
  obtain ⟨hr0, h4, hal, hw4⟩ := r0_nat hpre
  obtain ⟨h1, h2, h3, hw, hg, hs, hr, h8⟩ := geo hpre
  have hR := r0_map hpre hA.bd.ko
  let E := Env.ofMachine st.data [(R0 m, 1032)] (fun _ => 0) (Host.addrOf (k + 497)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨hR, trivial⟩ (List.pairwise_singleton _ _)
  have hrsp : rspOf st.data = R0 m + BitVec.ofNat 64 8 := hA.bd.rsp.trans (r0_8 m).symm
  have hm : Match E S493 st.data := by match_with using [S493] [hrsp] []
  ok_split w493_ok with k0 bp0 sp0 r120 m0 rg0 k1 ax1 cx1 bp1 sp1 r121 m1 rg1 k2 ax2 bx2 cx2 bp2 sp2 r122 r132 r142
    r152 m2 rg2 c3 k3 di3 sp3 ra3 ww3 rg3
  have hcap : E.load 0 264 8 = BitVec.ofNat 64 (capAt st.data.dmem (fa m 256)) := by
    rw [load_eq (r := 0) rfl hR.1 (by decide), r0_fa m (o := 256) rfl]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat]; exact (Nat.mod_eq_of_lt (word st.data.dmem (fa m 256)).isLt).symm
  have hc0 := hA.ec
  have hcl : capAt st.data.dmem (fa m 256) < 2 ^ 64 := (word st.data.dmem (fa m 256)).isLt
  have hl168 : E.load 0 168 8 = BitVec.ofNat 64 (vars m) := by
    rw [load_eq (r := 0) rfl hR.1 (by decide), r0_fa m (o := 160) rfl]
    exact hA.ws (160, BitVec.ofNat 64 (vars m)) (by simp [ws5])
  have hi := hA.lt
  have hnc := hpre.c2
  have hnp := hpre.n32
  have hv17 := hpre.v17
  have hv40 := hpre.v40
  have hb1 : 40 * nc m < 2 ^ 64 := by omega
  have hb2 : 40 * i + 40 < 2 ^ 64 := by omega
  walk_open hp w493 hwf hA.pc hm [hcap, hA.rbp, hA.r13, hl168] [hc0, hcl, hb1, hb2, hv17, hv40]
    as st1 hm1 hc1 hpc1
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hf1 : SameOutside st.data.dmem st1.data.dmem (InLim m [(0, 0, 8)]) := frR hm1 hwf ww3 (r := 0) rfl (by decide)
  have hl : ∀ q, InLim m [(0, 0, 8)] q → (R0 m).toNat ≤ q.toNat ∧ q.toNat < (R0 m).toNat + 40 :=
    fun q ⟨p, hp, x, y⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; dsimp only at x y; omega
  have hl8 : ∀ q, InLim m [(0, 0, 8)] q → (R0 m).toNat ≤ q.toNat ∧ q.toNat < (R0 m).toNat + 8 :=
    fun q ⟨p, hp, x, y⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; dsimp only at x y; omega
  have hsp1 : rspOf st1.data = R0 m := (reg_of hm1 sp3).trans (ptr0 rfl)
  have hvE := hA.ev
  obtain ⟨-, -, hME, hNE, -, -⟩ := hvE.own hc0
  have ebE : blkR st.data.dmem (fa m 256) 16 = (ptrAt st.data.dmem (fa m 256), capAt st.data.dmem (fa m 256) * 16) := by
    unfold blkR blkAt; rw [ite_eq_right hc0]
  have hdi1 : reg st1.data .rdi = (blkR st.data.dmem (fa m 256) 16).1 :=
    (reg_of hm1 di3).trans (hA.rbx.trans (by rw [ebE]))
  have hx0 : (blkR st.data.dmem (fa m 256) 16).2 ≠ 0 := by rw [ebE]; dsimp only; omega
  have hxn : NoWrap (blkR st.data.dmem (fa m 256) 16).1 (blkR st.data.dmem (fa m 256) 16).2 := by rw [ebE]; exact hNE
  have hlim : ∀ q, InLim m [(0, 0, 8)] q → (W K m).toNat ≤ q.toNat ∧ q.toNat < (rspOf m).toNat + 8 := fun q h => by
    have := hl q h; omega
  have hH1 := heap_lo hpre hA.hp hf1 hlim (fun v hv j hj hx => by
    have := hl8 _ hx
    rcases hs5_hdr40 v hv with rfl | ⟨o, rfl, ho, ho'⟩
    · exact sv_win hpre (hlim _ hx) j hj rfl
    · rw [faI_nat hpre (by omega)] at this; omega) hk1
  refine call_leaf hpc1 hc.fr (free_pre hpre hH1 ((win_map hpre hA.bd.ko).of_kept hk1)
    (hm1.df.trans (hA.bd.df.trans hpre.df)) hsp1 hdi1 hx0 hxn (by rw [ebE]; exact hME.of_kept hk1))
    fun st2 hpc2 hsp2 hq => .done _ ?_
  obtain ⟨hB2, hH2, hvk, -, hfrk, hsv2, -⟩ := free_gen2 hpre hA.bd hA.hp hs5_hdr40
    (fun r hr _ => by simp at hr) hx0 hxn hf1 hl hk1 hm1.df hsp1 hdi1 hsp2 hq
  have hwd : ∀ o, o + 8 ≤ 1000 → word st2.data.dmem (fa m o) = word st.data.dmem (fa m o) := fun o ho =>
    word_congr fun j hj => by
      have e := faI_nat hpre (o := o) (i := j) (by omega)
      rw [hfrk _ (by omega_only [e, hr, h4, ho]) (by omega_only [e, hr, h4, ho, hj])]
      exact hf1 _ fun hx => by have := hl8 _ hx; omega_only [this, e, hr, h4, ho, hj]
  have hp104 : ptrAt st2.data.dmem (fa m 104) = ptrAt st.data.dmem (fa m 104) := by
    unfold ptrAt; rw [fa_off]; exact hwd 112 (by decide)
  refine ⟨hpc2, hB2, hA.nonce, hA.lt, ?_, ?_, ?_, ?_, ?_, hH2, (hvk _ (by simp [hs5, hs3])).trans hA.ms,
    (hvk _ (by simp [hs5, hs3])).trans hA.cs,
    ⟨(hvk _ (by simp [hs5, hs3])).trans hA.lo.us, (hvk _ (by simp [hs5, hs3])).trans hA.lo.lw,
      (hvk _ (by simp [hs5, hs3])).trans hA.lo.le⟩,
    (hvk _ (by simp [hs5, hs3])).trans hA.rw, (hvk _ (by simp [hs5, hs3])).trans hA.wt⟩
  · exact (hsv2 .rbp rfl).trans ((reg_cs hm1 c3 rfl).trans hA.rbp)
  · rw [hp104]; exact (hsv2 .r12 rfl).trans ((reg_cs hm1 c3 rfl).trans hA.r12)
  · exact (hsv2 .r13 rfl).trans ((reg_cs hm1 c3 rfl).trans hA.r13)
  · rw [ws5_eq fun o ho => hwd o (by omega)]
    intro p hp
    rw [← hA.ws p hp]
    exact hwd p.1 (by have := ws5_le hp; omega)
  · refine fsAt_keep hA.fs (X := fun q => ¬((R0 m).toNat + 8 ≤ q.toNat ∧ q.toNat < (rspOf m).toNat + 8))
      (fun q hq => ?_) fun j hj hx => hx ⟨by rw [fs_nat hpre hj]; omega, by rw [fs_nat hpre hj]; omega⟩
    obtain ⟨a, b⟩ := Classical.not_not.mp hq
    rw [hfrk q (by omega) b]
    exact hf1 _ fun hx => by have := hl8 _ hx; omega

end

end

end X86.Pilot.ADWt
