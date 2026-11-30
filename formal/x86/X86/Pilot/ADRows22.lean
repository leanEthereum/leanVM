module

public import X86.Pilot.ADRows21
import all X86.Pilot.ADRw
public meta import X86.Code.F.Deferred_aggregate_deferred_claims
public meta import X86.Sym

/-!
# `aggregate_deferred_claims`'s rows: the weights' vector (450 to 455)

The walk `v450` (`B451`); the walk `v451` (the rows' length at frame offset 24) and `from_elem` of the weights'
`16 P` zeros at frame offset 80 (`B455`).
-/

namespace X86.Pilot.ADRows

open X86 X86.Model X86.Model.Keccak X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit
open X86.Pilot.MallocKit X86.Pilot.ADModel X86.Pilot.ADCallees X86.Pilot.ADDefs X86.Pilot.ADCuts X86.Pilot.ADKit
open X86.Pilot.ADKit2 X86.Pilot.ADCallPre X86.Pilot.ADEntry X86.Pilot.ADChild X86.Pilot.ADGrind X86.Pilot.ADLow
open X86.Pilot.ADHigh X86.Pilot.ADLR X86.Pilot.ADWt X86.Pilot.SampleVecModel
open X86.Pilot.ADRw X86.Code.F.Deferred_aggregate_deferred_claims

@[expose] public section

section
variable [XHost] [AllocModel] {K Kc D : Nat} {m : MachineData}

/-- **Before the weights' vector** (451): RSI the rows' length. -/
structure B451 (k K : Nat) (m : MachineData) (n : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 451)
  rc : RC K m n st
  hp : Heap K m st.data.dmem (hs6 m) []
  le : vecV st.data.dmem (fa m 208) = eqT gS (rlo gS (inOf m) n 10).2.1
  rw : vecV st.data.dmem (fa m 128) = rows0 gS (inOf m) n
  rsi : st.data.regs.get64 .rsi = BitVec.ofNat 64 (16 * per m)
  ws : WordsAt st.data.dmem (G m) [(32, ptrAt st.data.dmem (fa m 208))]

theorem step450 {k : Nat} (hp : Placed code k) (hpre : Pre K Kc m) {n : Nat} {st : MachineState}
    (hA : B450 k K m n st) : Eventually stepX (B451 k K m n) st := by
  have hR := r0_map hpre hA.rc.bd.ko
  let E := Env.ofMachine st.data [(R0 m, 1032)] (fun _ => 0) (Host.addrOf (k + 451)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨hR, trivial⟩ (List.pairwise_singleton _ _)
  have hrsp : rspOf st.data = R0 m + BitVec.ofNat 64 8 := hA.rc.bd.rsp.trans (r0_8 m).symm
  have hm : Match E T450 st.data := by match_with using [T450] [hrsp] []
  ok_split v450_ok with c0 k0 si0 sp0 m0 rg0
  walk_open hp v450 hwf hA.pc hm [] [] as st1 hm1 hc1 hpc1
  have hd : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf m0
  have hsp1 : rspOf st1.data = G m := (reg_of hm1 sp0).trans ((eval_ptr rfl 8).trans (r0_8 m))
  exact .done _ ⟨hpc1, hA.rc.same hpre hd hm1.df hsp1, by rw [hd]; exact hA.hp, by rw [hd]; exact hA.le,
    by rw [hd]; exact hA.rw, (reg_of hm1 si0).trans hA.rbx, by rw [hd]; exact hA.ws⟩

/-- **The weights' vector** (455): `16 P` zeros at 80, the rows' length at frame offset 24. -/
structure B455 (k K : Nat) (m : MachineData) (n : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 455)
  rc : RC K m n st
  hp : Heap K m st.data.dmem (hs6 m ++ [fa m 80]) []
  le : vecV st.data.dmem (fa m 208) = eqT gS (rlo gS (inOf m) n 10).2.1
  rw : vecV st.data.dmem (fa m 128) = rows0 gS (inOf m) n
  wt : vecV st.data.dmem (fa m 80) = List.replicate (16 * per m) 0
  ws : WordsAt st.data.dmem (G m) [(24, BitVec.ofNat 64 (16 * per m)), (32, ptrAt st.data.dmem (fa m 208))]

theorem step451 {k : Nat} (hp : Placed code k) (hc : Calls Kc D) (hpre : Pre K Kc m) {n : Nat} {st : MachineState}
    (hA : B451 k K m n st) : Eventually stepX (B455 k K m n) st := by
  obtain ⟨hr0, h4, hal, hw4⟩ := r0_nat hpre
  obtain ⟨h1, h2, h3, hw, -, -, hr, -⟩ := geo hpre
  obtain ⟨eN, p8, p26, -⟩ := per_facts hpre
  have hR := r0_map hpre hA.rc.bd.ko
  let E := Env.ofMachine st.data [(R0 m, 1032)] (fun _ => 0) (Host.addrOf (k + 455)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨hR, trivial⟩ (List.pairwise_singleton _ _)
  have hrsp : rspOf st.data = R0 m + BitVec.ofNat 64 8 := hA.rc.bd.rsp.trans (r0_8 m).symm
  have hm : Match E T451 st.data := by match_with using [T451] [hrsp] []
  ok_split v451_ok with c0 k0 di0 sp0 ra0 l32 ww0 rg0
  walk_open hp v451 hwf hA.pc hm [] [] as st1 hm1 hc1 hpc1
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hf1 : SameOutside st.data.dmem st1.data.dmem (InLim m [(0, 0, 8), (0, 32, 40)]) :=
    frR hm1 hwf ww0 (r := 0) rfl (by decide)
  have hlim : ∀ q, InLim m [(0, 0, 8), (0, 32, 40)] q → (R0 m).toNat ≤ q.toNat ∧ q.toNat < (R0 m).toNat + 40 ∧
      ¬((R0 m).toNat + 8 ≤ q.toNat ∧ q.toNat < (R0 m).toNat + 32) :=
    fun q ⟨p, hp, x, y⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> dsimp only at x y <;> omega
  have hsp1 : rspOf st1.data = R0 m := (reg_of hm1 sp0).trans (ptr0 rfl)
  have hdi1 : reg st1.data .rdi = fa m 80 := (reg_of hm1 di0).trans ((eval_ptr rfl 88).trans (r0_fa m rfl))
  have hsi1 : reg st1.data .rsi = BitVec.ofNat 64 (16 * per m) := (reg_all hm1 k0 (by simp)).trans hA.rsi
  have hko1 : KeptOut m.dmem st1.data.dmem (InRange (sBlk m).1 (sBlk m).2) := hA.rc.bd.ko.trans hk1
  have hH1 : Heap K m st1.data.dmem (hs6 m) [] := heap_lo hpre hA.hp hf1
    (fun q h => by have := hlim q h; omega) (fun v hv j hj hx => by
      have := hlim _ hx
      rcases hs6_hdr v hv with rfl | ⟨o, rfl, ho, ho'⟩
      · exact sv_win hpre (q := sv m + BitVec.ofNat 64 j) ⟨by omega, by omega⟩ j hj rfl
      · rw [faI_nat hpre (by omega)] at this; omega) hk1
  have hlv1 : ∀ q, live st1.data.dmem q = live st.data.dmem q := fun q =>
    live_eq hf1 (fun i hi hx => win_reg hpre (by have := hlim _ hx; omega) (by have := hlim _ hx; omega) i hi rfl) q
  have hn16 : 16 * (reg st1.data .rsi).toNat ≤ 9223372036854775800 := by
    rw [hsi1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  refine call_leaf hpc1 hc.fe (fe_pre hpre (win_map hpre hko1) (by rw [hm1.df]; exact hA.rc.bd.df.trans hpre.df)
    hsp1 (by decide) hdi1 hn16) fun st2 hpc2 hsp2 hq => .done _ ?_
  obtain ⟨hB2, hH2, -, hz2, hvs2, hfr2, -, -⟩ := fe_gen hpre hA.rc.bd (o := 80) (by decide) (hs := hs6 m)
    (fun v hv => by
      rcases hs6_cases v hv with h | h | h | h | h | h
      · exact .inl h
      · exact .inr ⟨232, h, by decide, by decide⟩
      · exact .inr ⟨56, h, by decide, by decide⟩
      · exact .inr ⟨104, h, by decide, by decide⟩
      · exact .inr ⟨128, h, by decide, by decide⟩
      · exact .inr ⟨208, h, by decide, by decide⟩) hH1 hf1 (lim_lo hpre (by decide)) hk1 hm1.df hlv1 hsp1 hdi1
    hsp2 hq
  have hkp : ∀ q, (R0 m).toNat + 8 ≤ q.toNat → q.toNat < (rspOf m).toNat + 8 →
      ¬((R0 m).toNat + 88 ≤ q.toNat ∧ q.toNat < (R0 m).toNat + 112) →
      ¬((R0 m).toNat + 32 ≤ q.toNat ∧ q.toNat < (R0 m).toNat + 40) →
      st2.data.dmem.get? q = st.data.dmem.get? q := fun q a b c d => by
    rw [hfr2 q a b c]
    exact hf1 q fun hx => by have := hlim q hx; omega
  have hvk1 : ∀ v ∈ hs6 m, vecV st1.data.dmem v = vecV st.data.dmem v := fun v hv =>
    vecV_keep hf1 (fun i hi hx => by
      have := hlim _ hx
      rcases hs6_cases v hv with rfl | rfl | rfl | rfl | rfl | rfl
      · exact sv_win hpre (q := sv m + BitVec.ofNat 64 i) ⟨by omega, by omega⟩ i hi rfl
      all_goals rw [faI_nat hpre (by omega)] at this; omega) fun i hi hx => by
      obtain ⟨-, -, hout⟩ := elem_ok hpre hA.hp hv hi
      have := hlim _ hx
      omega
  have hvk : ∀ v ∈ hs6 m, vecV st2.data.dmem v = vecV st.data.dmem v := fun v hv => (hvs2 v hv).trans (hvk1 v hv)
  have hrc : RC K m n st2 := RC.keep hpre hA.rc hB2
    (fun v hv => hvk v (List.mem_append_left _ (List.mem_append_left _ hv))) fun q hq => by
      unfold InFr at hq; exact hkp q (by omega) (by omega) (by omega) (by omega)
  have hwd : ∀ o, o + 8 ≤ 1000 → (o + 8 ≤ 24 ∨ 32 ≤ o) → (o + 8 ≤ 80 ∨ 104 ≤ o) →
      word st2.data.dmem (fa m o) = word st.data.dmem (fa m o) := fun o a b c => word_congr fun j hj => by
    have e := faI_nat hpre (o := o) (i := j) (by omega)
    exact hkp _ (by omega) (by omega) (by omega) (by omega)
  have hp208 : ptrAt st2.data.dmem (fa m 208) = ptrAt st.data.dmem (fa m 208) := by
    unfold ptrAt; rw [fa_off]; exact hwd 216 (by decide) (by decide) (by decide)
  have h24 : word st2.data.dmem (fa m 24) = BitVec.ofNat 64 (16 * per m) := by
    rw [show word st2.data.dmem (fa m 24) = word st1.data.dmem (fa m 24) from word_congr fun j hj => by
      have e := faI_nat hpre (o := 24) (i := j) (by omega)
      exact hfr2 _ (by omega) (by omega) (by omega)]
    rw [← r0_add m 24, hm1.word hwf (r := 0) (sz' := 1032) (by rw [rg0]; rfl) rfl (by decide), l32]
    exact hA.rsi
  refine ⟨hpc2, hrc, hH2, (hvk (fa m 208) (List.mem_append_right _ (List.mem_singleton_self _))).trans hA.le,
    (hvk (fa m 128) (List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _)))).trans hA.rw,
    by rw [hz2, hsi1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)], ?_⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact h24
  · rw [hp208]; exact (hwd 32 (by decide) (by decide) (by decide)).trans (hA.ws (32, _) (List.mem_singleton_self _))

end

end

end X86.Pilot.ADRows
