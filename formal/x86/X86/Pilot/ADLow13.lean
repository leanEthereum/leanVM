module

public import X86.Pilot.ADLow12
import all X86.Pilot.ADLowWalks
import all X86.Pilot.ADWalks
public meta import X86.Code.F.Deferred_aggregate_deferred_claims
public meta import X86.Sym

/-!
# `aggregate_deferred_claims`'s low weights: `powers`' block freed, to the low rounds (314 to 326); `lowOk`
-/

namespace X86.Pilot.ADLow

open X86 X86.Model X86.Model.Keccak X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit
open X86.Pilot.MallocKit X86.Pilot.ADModel X86.Pilot.ADCallees X86.Pilot.ADDefs X86.Pilot.ADCuts X86.Pilot.ADKit
open X86.Pilot.ADKit2 X86.Pilot.ADCallPre X86.Pilot.ADEntry X86.Pilot.ADChild X86.Pilot.ADGrind
open X86.Pilot.SampleVecModel X86.Pilot.ADLowW X86.Code.F.Deferred_aggregate_deferred_claims

@[expose] public section

section
variable [XHost] [AllocModel] {K Kc D : Nat} {m : MachineData}

/-- **`powers`' block freed** (319). -/
structure L319 (k K : Nat) (m : MachineData) (n : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 319)
  bd : Body K m st
  ws : WordsAt st.data.dmem (G m) ((160, BitVec.ofNat 64 (vars m)) :: wsT m)
  fs : FsAt m st.data.dmem (gl (inOf m) n).1
  hp : Heap K m st.data.dmem (hs3 m) []
  ms : vecV st.data.dmem (fa m 232) = [ofW (BitVec.ofNat 64 n)]
  cs : vecV st.data.dmem (fa m 56) = []
  lw : vecV st.data.dmem (fa m 104) = lowWTo gS (inOf m) (gl (inOf m) n).2 (nc m)
  sm : SumsAt m st.data.dmem

/-- **`powers`' block freed** (314 to 319). -/
theorem step314 {k : Nat} (hp : Placed code k) (hc : Calls Kc D) (hpre : Pre K Kc m) {n : Nat} {P : BitVec 64 × Nat}
    {st : MachineState} (hA : L314 k K m n P 314 [(P.1, 16 * P.2)] st) : Eventually stepX (L319 k K m n) st := by
  obtain ⟨hr0, h4, hal, hw4⟩ := r0_nat hpre
  obtain ⟨h1, h2, h3, hw, hg, hs, hr, h8⟩ := geo hpre
  have hR := r0_map hpre hA.bd.ko
  let E := Env.ofMachine st.data [(R0 m, 1032)] (fun _ => 0) (Host.addrOf (k + 319)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨hR, trivial⟩ (List.pairwise_singleton _ _)
  have hrsp : rspOf st.data = R0 m + BitVec.ofNat 64 8 := hA.bd.rsp.trans (r0_8 m).symm
  have hm : Match E S314 st.data := by match_with using [S314] [hrsp] []
  ok_split wl314_ok with a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 c1 k1 di1 sp1 rt1 ww1 rg1
  have hl184 : E.load 0 184 8 = BitVec.ofNat 64 P.2 := by
    rw [load_eq (r := 0) rfl hR.1 (by decide), r0_fa m (o := 176) rfl]
    exact hA.ws _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have hP1 := hA.p1
  have hPn := hA.pnw
  unfold NoWrap at hPn
  have hPl : P.2 < 2 ^ 64 := by omega
  walk_open hp wl314 hwf hA.pc hm [hl184] [hP1, hPl] as st1 hm1 hc1 hpc1
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hf1 : SameOutside st.data.dmem st1.data.dmem (InLim m [(0, 0, 8)]) := frR hm1 hwf ww1 (r := 0) rfl (by decide)
  have hl8 : ∀ q, InLim m [(0, 0, 8)] q → (R0 m).toNat ≤ q.toNat ∧ q.toNat < (R0 m).toNat + 8 :=
    fun q ⟨p, hp, x, y⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; dsimp only at x y; omega
  have hl : ∀ q, InLim m [(0, 0, 8)] q → (R0 m).toNat ≤ q.toNat ∧ q.toNat < (R0 m).toNat + 40 := fun q h => by
    have := hl8 q h; omega
  have hsp1 : rspOf st1.data = R0 m := (reg_of hm1 sp1).trans (ptr0 rfl)
  have hdi1 : reg st1.data .rdi = (P.1, 16 * P.2).1 := (reg_of hm1 di1).trans (by
    show E.load 0 56 8 = _
    rw [load_eq (r := 0) rfl hR.1 (by decide), r0_fa m (o := 48) rfl]
    exact hA.ws _ (List.mem_cons_self ..))
  have hlim : ∀ q, InLim m [(0, 0, 8)] q → (W K m).toNat ≤ q.toNat ∧ q.toNat < (rspOf m).toNat + 8 := fun q h => by
    have := hl q h; omega
  have hH1 := heap_lo hpre hA.hp hf1 hlim (fun v hv j hj hx => by
    have := hl8 _ hx
    rcases hs3_hdr40 v hv with rfl | ⟨o, rfl, ho, ho'⟩
    · exact sv_win hpre (hlim _ hx) j hj rfl
    · rw [faI_nat hpre (by omega)] at this; omega) hk1
  have hx0 : (P.1, 16 * P.2).2 ≠ 0 := by dsimp only; omega
  refine call_leaf hpc1 hc.fr (free_pre hpre hH1 ((win_map hpre hA.bd.ko).of_kept hk1)
    (hm1.df.trans (hA.bd.df.trans hpre.df)) hsp1 hdi1 hx0 hA.pnw (hA.pmap.of_kept hk1))
    fun st2 hpc2 hsp2 hq => .done _ ?_
  obtain ⟨hB2, hH2, hsm2, hvk, -, hfrk, -, -⟩ := free_gen hpre hA.bd hA.hp hA.sm (by simp [hs3]) hs3_hdr40
    (fun r hr => by simp at hr) hx0 hA.pnw hf1 hl hk1 hm1.df hsp1 hdi1 hsp2 hq
  have hS : SameOutside st.data.dmem st2.data.dmem (fun q => ¬(st2.data.dmem.get? q = st.data.dmem.get? q)) :=
    fun q hq => Classical.byContradiction fun h => hq h
  have hby : ∀ q, (R0 m).toNat + 8 ≤ q.toNat → q.toNat < (rspOf m).toNat + 8 →
      st2.data.dmem.get? q = st.data.dmem.get? q := fun q a b => by
    rw [hfrk q (by omega) b]; exact hf1 _ fun h => by have := hl8 _ h; omega
  refine ⟨hpc2, hB2, fun q hq => ?_, fsAt_keep hA.fs hS fun j hj hx => hx (hby _ (by rw [fs_nat hpre hj]; omega)
    (by rw [fs_nat hpre hj]; omega)), hH2, (hvk _ (by simp [hs3])).trans hA.ms, (hvk _ (by simp [hs3])).trans hA.cs,
    (hvk _ (by simp [hs3])).trans hA.lw, hsm2⟩
  have hb : q.1 ≤ 168 := by
    simp only [wsT, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> simp
  refine (word_congr fun j hj => hby _ ?_ ?_).trans (hA.ws q (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hq)))
  · show (R0 m).toNat + 8 ≤ (fa m q.1 + BitVec.ofNat 64 j).toNat
    rw [faI_nat hpre (by omega)]; omega
  · show (fa m q.1 + BitVec.ofNat 64 j).toNat < (rspOf m).toNat + 8
    rw [faI_nat hpre (by omega)]; omega

end

end

end X86.Pilot.ADLow
