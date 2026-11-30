module

public import X86.Pilot.ADRows20
import all X86.Pilot.ADRw
public meta import X86.Code.F.Deferred_aggregate_deferred_claims
public meta import X86.Sym

/-!
# `aggregate_deferred_claims`'s rows: the buffer freed (435 to 451)

The copy loop by `Sym.loop` (`copyLoop`); the walk `v444` (the capacity is not zero) and `free` of the buffer
(`B450`); the walk `v450` (`B451`).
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

/-- **The copy loop** (435 to 444). -/
theorem copyLoop {k : Nat} (hp : Placed code k) (hpre : Pre K Kc m) {n t : Nat} {P : BitVec 64}
    {st : MachineState} (h : L435 k K m n P t st) : Eventually stepX (B444 k K m n P) st :=
  Sym.loop (Q := B444 k K m n P) (fun r st => ∃ t, r = 13 * per m - t ∧ L435 k K m n P t st)
    (fun _ st ⟨t, hr, ht⟩ => Eventually.mono (turn435 hp hpre ht) fun st' h' =>
      h'.elim (fun h' => .inr ⟨_, by have := ht.tl; have := h'.tl; omega, t + 1, rfl, h'⟩) fun h' => .inl h'.2)
    ⟨t, rfl, h⟩

/-- **The buffer freed** (450): RBX the rows' length. -/
structure B450 (k K : Nat) (m : MachineData) (n : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 450)
  rc : RC K m n st
  hp : Heap K m st.data.dmem (hs6 m) []
  le : vecV st.data.dmem (fa m 208) = eqT gS (rlo gS (inOf m) n 10).2.1
  rw : vecV st.data.dmem (fa m 128) = rows0 gS (inOf m) n
  rbx : st.data.regs.get64 .rbx = BitVec.ofNat 64 (16 * per m)
  ws : WordsAt st.data.dmem (G m) [(32, ptrAt st.data.dmem (fa m 208))]

/-- **`free` of the buffer** (444 to 450). -/
theorem step444 {k : Nat} (hp : Placed code k) (hc : Calls Kc D) (hpre : Pre K Kc m) {n : Nat} {P : BitVec 64}
    {st : MachineState} (hA : B444 k K m n P st) : Eventually stepX (B450 k K m n) st := by
  obtain ⟨hr0, h4, hal, hw4⟩ := r0_nat hpre
  obtain ⟨h1, h2, h3, hw, -, -, hr, -⟩ := geo hpre
  obtain ⟨eN, p8, p26, -⟩ := per_facts hpre
  have hR := r0_map hpre hA.rc.bd.ko
  let E := Env.ofMachine st.data [(R0 m, 1032)] (fun _ => 0) (Host.addrOf (k + 450)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨hR, trivial⟩ (List.pairwise_singleton _ _)
  have hrsp : rspOf st.data = R0 m + BitVec.ofNat 64 8 := hA.rc.bd.rsp.trans (r0_8 m).symm
  have hm : Match E T444 st.data := by match_with using [T444] [hrsp] []
  ok_split v444_ok with c0 k0 sp0 m0 rg0 k1 bx1 di1 sp1 ra1 ww1 rg1
  have hl8 : E.load 0 8 8 = BitVec.ofNat 64 (13 * per m) := by
    rw [load_eq (r := 0) rfl hR.1 (by decide), r0_fa m (o := 0) rfl]
    exact hA.ws (0, _) (List.mem_cons_self ..)
  have hcnd := fun {b : Bool} => ld_cond E (b := b) (by omega : 13 * per m < 2 ^ 64) hl8
  refine walk_then hp v444 hwf (by walk_ret) hA.pc hm ⟨fun st1 ⟨hm1, hc1, hpc1⟩ => ?_,
    fun st1 ⟨hm1, hc1, hpc1⟩ => ?_, trivial⟩
  · exfalso; have := hcnd hc1.1; simp at this; omega
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hf1 : SameOutside st.data.dmem st1.data.dmem (InLim m [(0, 0, 8)]) := frR hm1 hwf ww1 (r := 0) rfl (by decide)
  have hl : ∀ q, InLim m [(0, 0, 8)] q → (R0 m).toNat ≤ q.toNat ∧ q.toNat < (R0 m).toNat + 40 :=
    fun q ⟨p, hp, x, y⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; dsimp only at x y; omega
  have hl8' : ∀ q, InLim m [(0, 0, 8)] q → (R0 m).toNat ≤ q.toNat ∧ q.toNat < (R0 m).toNat + 8 :=
    fun q ⟨p, hp, x, y⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; dsimp only at x y; omega
  have hsp1 : rspOf st1.data = R0 m := (reg_of hm1 sp1).trans (ptr0 rfl)
  have hdi1 : reg st1.data .rdi = (P, 208 * per m).1 := (reg_of hm1 di1).trans hA.rbx
  have hlim : ∀ q, InLim m [(0, 0, 8)] q → (W K m).toNat ≤ q.toNat ∧ q.toNat < (rspOf m).toNat + 8 := fun q h => by
    have := hl q h; omega
  have hH1 := heap_lo hpre hA.hp hf1 hlim (fun v hv j hj hx => by
    have := hl8' _ hx
    rcases hs6_hdr v hv with rfl | ⟨o, rfl, ho, ho'⟩
    · exact sv_win hpre (hlim _ hx) j hj rfl
    · rw [faI_nat hpre (by omega)] at this; omega) hk1
  refine call_leaf hpc1 hc.fr (free_pre hpre hH1 ((win_map hpre hA.rc.bd.ko).of_kept hk1)
    (hm1.df.trans (hA.rc.bd.df.trans hpre.df)) hsp1 hdi1 (by dsimp only; omega) hA.pn (hA.pm.of_kept hk1))
    fun st2 hpc2 hsp2 hq => .done _ ?_
  obtain ⟨hB2, hH2, hvk, -, hfrk, hsv2, -⟩ := free_gen2 hpre hA.rc.bd hA.hp hs6_hdr
    (fun r hr _ => by simp at hr) (by dsimp only; omega) hA.pn hf1 hl hk1 hm1.df hsp1 hdi1 hsp2 hq
  have hwd : ∀ o, o + 8 ≤ 1000 → word st2.data.dmem (fa m o) = word st.data.dmem (fa m o) := fun o ho =>
    word_congr fun j hj => by
      have e := faI_nat hpre (o := o) (i := j) (by omega)
      rw [hfrk _ (by omega) (by omega)]
      exact hf1 _ fun hx => by have := hl8' _ hx; omega
  have hrc : RC K m n st2 := RC.keep hpre hA.rc hB2
    (fun v hv => hvk v (List.mem_append_left _ (List.mem_append_left _ hv))) fun q hq => by
      unfold InFr at hq
      rw [hfrk q (by omega) (by omega)]
      exact hf1 q fun hx => by have := hl8' q hx; omega
  have hp208 : ptrAt st2.data.dmem (fa m 208) = ptrAt st.data.dmem (fa m 208) := by
    unfold ptrAt; rw [fa_off]; exact hwd 216 (by decide)
  refine ⟨hpc2, hrc, hH2, (hvk (fa m 208) (List.mem_append_right _ (List.mem_singleton_self _))).trans hA.le,
    (hvk (fa m 128) (List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _)))).trans hA.rw,
    (hsv2 .rbx rfl).trans ((reg_of hm1 bx1).trans hA.rsi), ?_⟩
  rw [hp208]
  intro p hp
  rw [List.mem_singleton] at hp
  subst hp
  exact (hwd 32 (by decide)).trans (hA.ws (32, _) (List.mem_cons_of_mem _ (List.mem_cons_self ..)))

end

end

end X86.Pilot.ADRows
