module

public import X86.Pilot.ADRows4
import all X86.Pilot.ADWalks
public meta import X86.Code.F.Deferred_aggregate_deferred_claims
public meta import X86.Sym

/-!
# `aggregate_deferred_claims`'s rows: the table freed (356 to 360)

The walk `w356` (the table's capacity is not zero) and `free` of the table: `B360`.
-/

namespace X86.Pilot.ADRows

open X86 X86.Model X86.Model.Keccak X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit
open X86.Pilot.MallocKit X86.Pilot.ADModel X86.Pilot.ADCallees X86.Pilot.ADDefs X86.Pilot.ADCuts X86.Pilot.ADKit
open X86.Pilot.ADKit2 X86.Pilot.ADCallPre X86.Pilot.ADEntry X86.Pilot.ADChild X86.Pilot.ADGrind X86.Pilot.ADLow
open X86.Pilot.ADHigh X86.Pilot.ADLR X86.Pilot.ADWt X86.Pilot.SampleVecModel
open X86.Pilot.ADWalks X86.Code.F.Deferred_aggregate_deferred_claims

@[expose] public section

/-- The headers after the low `eq` copy. -/
def hs6 (m : MachineData) : List (BitVec 64) := hs3 m ++ [fa m 128] ++ [fa m 208]

theorem hs6_hdr {m : MachineData} : ∀ v ∈ hs6 m, v = sv m ∨ ∃ o, v = fa m o ∧ 40 ≤ o ∧ o + 24 ≤ 1000 :=
  fun v hv => by
  simp only [hs6, hs3, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
  · exact .inl rfl
  · exact .inr ⟨232, rfl, by decide, by decide⟩
  · exact .inr ⟨56, rfl, by decide, by decide⟩
  · exact .inr ⟨104, rfl, by decide, by decide⟩
  · exact .inr ⟨128, rfl, by decide, by decide⟩
  · exact .inr ⟨208, rfl, by decide, by decide⟩

theorem hs6_cases {m : MachineData} : ∀ v ∈ hs6 m, v = sv m ∨ v = fa m 232 ∨ v = fa m 56 ∨ v = fa m 104 ∨
    v = fa m 128 ∨ v = fa m 208 := fun v hv => by
  simp only [hs6, hs3, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hv
  exact hv

section
variable [XHost] [AllocModel] {K Kc D : Nat} {m : MachineData}

/-- **The table freed** (360). -/
structure B360 (k K : Nat) (m : MachineData) (n : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 360)
  rc : RC K m n st
  hp : Heap K m st.data.dmem (hs6 m) []
  le : vecV st.data.dmem (fa m 208) = eqT gS (rlo gS (inOf m) n 10).2.1
  rw : vecV st.data.dmem (fa m 128) = List.replicate (nW m / 2 ^ 10) 0
  rbp : st.data.regs.get64 .rbp = BitVec.ofNat 64 (nW m / 2 ^ 14)
  r12 : st.data.regs.get64 .r12 = BitVec.ofNat 64 (nW m)
  r13 : st.data.regs.get64 .r13 = fa m 104
  r14 : st.data.regs.get64 .r14 = fa m 256

/-- **`free` of the table** (356 to 360). -/
theorem step356 {k : Nat} (hp : Placed code k) (hc : Calls Kc D) (hpre : Pre K Kc m) {n : Nat} {st : MachineState}
    (hA : B356 k K m n st) : Eventually stepX (B360 k K m n) st := by
  obtain ⟨hr0, h4, hal, hw4⟩ := r0_nat hpre
  obtain ⟨h1, h2, h3, hw, -, -, hr, -⟩ := geo hpre
  have hR := r0_map hpre hA.rc.bd.ko
  let E := Env.ofMachine st.data [(R0 m, 1032)] (fun _ => 0) (Host.addrOf (k + 360)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨hR, trivial⟩ (List.pairwise_singleton _ _)
  have hrsp : rspOf st.data = R0 m + BitVec.ofNat 64 8 := hA.rc.bd.rsp.trans (r0_8 m).symm
  have h14 : st.data.regs.get64 .r14 = R0 m + BitVec.ofNat 64 264 := hA.r14.trans (r0_fa m rfl).symm
  have h13 : st.data.regs.get64 .r13 = R0 m + BitVec.ofNat 64 112 := hA.r13.trans (r0_fa m rfl).symm
  have hm : Match E S356 st.data := by match_with using [S356] [hrsp, h13, h14] []
  ok_split w356_ok with k0 ax0 sp0 r130 r140 r150 m0 rg0 k1 ax1 cx1 di1 sp1 r131 r141 r151 l881 l2001 l1921 ww1 rg1
    k2 cx2 dx2 di2 sp2 r132 r142 r152 l882 l2002 l1922 ww2 rg2 k3 di3 sp3 r133 r143 ra3 ww3 rg3
  have hTV := hA.tv
  have hcap0 : capAt st.data.dmem (fa m 256) ≠ 0 := by have := hTV.le; rw [hA.tl] at this; omega
  have hcap : E.load 0 264 8 = BitVec.ofNat 64 (capAt st.data.dmem (fa m 256)) := by
    rw [load_eq (r := 0) rfl hR.1 (by decide), r0_fa m (o := 256) rfl]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat]; exact (Nat.mod_eq_of_lt (word st.data.dmem (fa m 256)).isLt).symm
  have hcl : capAt st.data.dmem (fa m 256) < 2 ^ 64 := (word st.data.dmem (fa m 256)).isLt
  have hcnd := fun {b : Bool} => ld_cond E (b := b) hcl hcap
  refine walk_then hp w356 hwf (by walk_ret) hA.pc hm ⟨fun st1 ⟨hm1, hc1, hpc1⟩ => ?_,
    fun st1 ⟨hm1, hc1, hpc1⟩ => ?_, fun st1 ⟨hm1, hc1, hpc1⟩ => ?_, fun st1 ⟨hm1, hc1, hpc1⟩ => ?_, trivial⟩
  · exfalso; have := hcnd hc1.2.1; simp [hcap0] at this
  · exfalso; have := hcnd hc1.2.2.1; simp [hcap0] at this
  · exfalso; have := hcnd hc1.2.2.1; simp [hcap0] at this
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hf1 : SameOutside st.data.dmem st1.data.dmem (InLim m [(0, 0, 8)]) := frR hm1 hwf ww3 (r := 0) rfl (by decide)
  have hl : ∀ q, InLim m [(0, 0, 8)] q → (R0 m).toNat ≤ q.toNat ∧ q.toNat < (R0 m).toNat + 40 :=
    fun q ⟨p, hp, x, y⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; dsimp only at x y; omega
  have hl8 : ∀ q, InLim m [(0, 0, 8)] q → (R0 m).toNat ≤ q.toNat ∧ q.toNat < (R0 m).toNat + 8 :=
    fun q ⟨p, hp, x, y⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; dsimp only at x y; omega
  have hsp1 : rspOf st1.data = R0 m := (reg_of hm1 sp3).trans (ptr0 rfl)
  obtain ⟨-, -, hME, hNE, -, -⟩ := hTV.own hcap0
  have ebE : blkR st.data.dmem (fa m 256) 16 = (ptrAt st.data.dmem (fa m 256), capAt st.data.dmem (fa m 256) * 16) := by
    unfold blkR blkAt; rw [ite_eq_right hcap0]
  have hdi1 : reg st1.data .rdi = (blkR st.data.dmem (fa m 256) 16).1 :=
    (reg_of hm1 di3).trans (show st.data.regs.get64 .rbx = _ from hA.rbx.trans (by rw [ebE]))
  have hx0 : (blkR st.data.dmem (fa m 256) 16).2 ≠ 0 := by rw [ebE]; dsimp only; omega
  have hxn : NoWrap (blkR st.data.dmem (fa m 256) 16).1 (blkR st.data.dmem (fa m 256) 16).2 := by rw [ebE]; exact hNE
  have hlim : ∀ q, InLim m [(0, 0, 8)] q → (W K m).toNat ≤ q.toNat ∧ q.toNat < (rspOf m).toNat + 8 := fun q h => by
    have := hl q h; omega
  have hH1 := heap_lo hpre hA.hp hf1 hlim (fun v hv j hj hx => by
    have := hl8 _ hx
    rcases hs6_hdr v hv with rfl | ⟨o, rfl, ho, ho'⟩
    · exact sv_win hpre (hlim _ hx) j hj rfl
    · rw [faI_nat hpre (by omega)] at this; omega) hk1
  refine call_leaf hpc1 hc.fr (free_pre hpre hH1 ((win_map hpre hA.rc.bd.ko).of_kept hk1)
    (hm1.df.trans (hA.rc.bd.df.trans hpre.df)) hsp1 hdi1 hx0 hxn (by rw [ebE]; exact hME.of_kept hk1))
    fun st2 hpc2 hsp2 hq => .done _ ?_
  obtain ⟨hB2, hH2, hvk, -, hfrk, hsv2, -⟩ := free_gen2 hpre hA.rc.bd hA.hp hs6_hdr
    (fun r hr _ => by simp at hr) hx0 hxn hf1 hl hk1 hm1.df hsp1 hdi1 hsp2 hq
  have hrc : RC K m n st2 := RC.keep hpre hA.rc hB2
    (fun v hv => hvk v (List.mem_append_left _ (List.mem_append_left _ hv))) fun q hq => by
      unfold InFr at hq
      rw [hfrk q (by omega) (by omega)]
      exact hf1 q fun hx => by have := hl8 q hx; omega
  refine ⟨hpc2, hrc, hH2, (hvk _ (by simp)).trans hA.le, (hvk _ (by simp)).trans hA.rw, ?_, ?_, ?_, ?_⟩
  · exact (hsv2 .rbp rfl).trans ((reg_all hm1 k3 (by simp)).trans hA.rbp)
  · exact (hsv2 .r12 rfl).trans ((reg_all hm1 k3 (by simp)).trans hA.r12)
  · exact (hsv2 .r13 rfl).trans ((reg_of hm1 r133).trans ((eval_ptr rfl 112).trans (r0_fa m rfl)))
  · exact (hsv2 .r14 rfl).trans ((reg_of hm1 r143).trans ((eval_ptr rfl 264).trans (r0_fa m rfl)))

end

end

end X86.Pilot.ADRows
