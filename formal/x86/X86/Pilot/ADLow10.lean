module

public import X86.Pilot.ADLow9
import all X86.Pilot.ADLowWalks
public meta import X86.Code.F.Deferred_aggregate_deferred_claims
public meta import X86.Sym

/-!
# `aggregate_deferred_claims`'s low weights: the table freed (302 to 306)
-/

namespace X86.Pilot.ADLow

open X86 X86.Model X86.Model.Keccak X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit
open X86.Pilot.MallocKit X86.Pilot.ADModel X86.Pilot.ADCallees X86.Pilot.ADDefs X86.Pilot.ADCuts X86.Pilot.ADKit
open X86.Pilot.ADKit2 X86.Pilot.ADCallPre X86.Pilot.ADEntry X86.Pilot.ADChild X86.Pilot.ADGrind
open X86.Pilot.SampleVecModel X86.Pilot.ADLowW X86.Code.F.Deferred_aggregate_deferred_claims

@[expose] public section

section
variable [XHost] [AllocModel] {K Kc D : Nat} {m : MachineData}

/-- **After the table's `free`** (306) at claim `i`. -/
structure A306 (k K : Nat) (m : MachineData) (n i : Nat) (P : BitVec 64 × Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 306)
  bd : Body K m st
  lt : i < nc m
  r13 : st.data.regs.get64 .r13 = BitVec.ofNat 64 (40 * i)
  rbp : st.data.regs.get64 .rbp = BitVec.ofNat 64 (1024 * i)
  r15 : st.data.regs.get64 .r15 = P.1 + BitVec.ofNat 64 (16 * i)
  r14 : st.data.regs.get64 .r14 = BitVec.ofNat 64 (16 * (nc m - i))
  ws : WordsAt st.data.dmem (G m) ((0, BitVec.ofNat 64 (1024 * nc m + 1024 - 1024 * (i + 1))) ::
    (8, ptrAt st.data.dmem (fa m 104) + BitVec.ofNat 64 (16384 * i)) :: wsR m P)
  fs : FsAt m st.data.dmem (gl (inOf m) n).1
  pw : nc m ≤ P.2 ∧ ∀ t < nc m,
    word128 st.data.dmem (P.1 + BitVec.ofNat 64 (16 * t)) = FieldPowers.powF gS (gl (inOf m) n).2 t
  hp : Heap K m st.data.dmem (hs3 m) [(P.1, 16 * P.2)]
  pnw : NoWrap P.1 (16 * P.2)
  pmap : Mapped st.data.dmem P.1 (16 * P.2)
  ms : vecV st.data.dmem (fa m 232) = [ofW (BitVec.ofNat 64 n)]
  cs : vecV st.data.dmem (fa m 56) = []
  lw : vecV st.data.dmem (fa m 104) = lowWTo gS (inOf m) (gl (inOf m) n).2 (i + 1)
  sm : SumsAt m st.data.dmem

omit [XHost] [AllocModel] in
theorem hs3_hdr40 : ∀ v ∈ hs3 m, v = sv m ∨ ∃ o, v = fa m o ∧ 40 ≤ o ∧ o + 24 ≤ 1000 := by
  intro v hv
  simp only [hs3, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl
  · exact .inl rfl
  · exact .inr ⟨232, rfl, by decide, by decide⟩
  · exact .inr ⟨56, rfl, by decide, by decide⟩
  · exact .inr ⟨104, rfl, by decide, by decide⟩

/-- **The table freed** (302 to 306). -/
theorem step302 {k : Nat} (hp : Placed code k) (hc : Calls Kc D) (hpre : Pre K Kc m) {n i : Nat}
    {P : BitVec 64 × Nat} {st : MachineState} (hA : A302 k K m n i P st) : Eventually stepX (A306 k K m n i P) st := by
  obtain ⟨hr0, h4, hal, hw4⟩ := r0_nat hpre
  obtain ⟨h1, h2, h3, hw, hg, hs, hr, h8⟩ := geo hpre
  have hR := r0_map hpre hA.bd.ko
  let E := Env.ofMachine st.data [(R0 m, 1032)] (fun _ => 0) (Host.addrOf (k + 306)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨hR, trivial⟩ (List.pairwise_singleton _ _)
  have hrsp : rspOf st.data = R0 m + BitVec.ofNat 64 8 := hA.bd.rsp.trans (r0_8 m).symm
  have hm : Match E S302 st.data := by match_with using [S302] [hrsp] []
  ok_split wl302_ok with a1 a2 a3 a4 a5 c1 k1 di1 sp1 rt1 ww1 rg1
  have hcap : E.load 0 264 8 = BitVec.ofNat 64 (capAt st.data.dmem (fa m 256)) := by
    rw [load_eq (r := 0) rfl hR.1 (by decide), r0_fa m (o := 256) rfl]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat]; exact (Nat.mod_eq_of_lt (word st.data.dmem (fa m 256)).isLt).symm
  have hc0 := hA.ec
  have hcl : capAt st.data.dmem (fa m 256) < 2 ^ 64 := (word st.data.dmem (fa m 256)).isLt
  walk_open hp wl302 hwf hA.pc hm [hcap] [hc0, hcl] as st1 hm1 hc1 hpc1
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hf1 : SameOutside st.data.dmem st1.data.dmem (InLim m [(0, 0, 8)]) := frR hm1 hwf ww1 (r := 0) rfl (by decide)
  have hl : ∀ q, InLim m [(0, 0, 8)] q → (R0 m).toNat ≤ q.toNat ∧ q.toNat < (R0 m).toNat + 40 :=
    fun q ⟨p, hp, x, y⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; dsimp only at x y; omega
  have hl8 : ∀ q, InLim m [(0, 0, 8)] q → (R0 m).toNat ≤ q.toNat ∧ q.toNat < (R0 m).toNat + 8 :=
    fun q ⟨p, hp, x, y⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; dsimp only at x y; omega
  have hsp1 : rspOf st1.data = R0 m := (reg_of hm1 sp1).trans (ptr0 rfl)
  have hvE := hA.ev
  have hleE := hvE.le
  obtain ⟨-, -, hME, hNE, -, -⟩ := hvE.own hc0
  have ebE : blkR st.data.dmem (fa m 256) 16 = (ptrAt st.data.dmem (fa m 256), capAt st.data.dmem (fa m 256) * 16) := by
    unfold blkR blkAt; rw [ite_eq_right hc0]
  have hdi1 : reg st1.data .rdi = (blkR st.data.dmem (fa m 256) 16).1 :=
    (reg_of hm1 di1).trans (hA.rbx.trans (by rw [ebE]))
  have hx0 : (blkR st.data.dmem (fa m 256) 16).2 ≠ 0 := by rw [ebE]; dsimp only; omega
  have hxn : NoWrap (blkR st.data.dmem (fa m 256) 16).1 (blkR st.data.dmem (fa m 256) 16).2 := by rw [ebE]; exact hNE
  have hlim : ∀ q, InLim m [(0, 0, 8)] q → (W K m).toNat ≤ q.toNat ∧ q.toNat < (rspOf m).toNat + 8 := fun q h => by
    have := hl q h; omega
  have hH1 := heap_lo hpre hA.hp hf1 hlim (fun v hv j hj hx => by
    have := hl _ hx
    rcases hs3_hdr40 v hv with rfl | ⟨o, rfl, ho, ho'⟩
    · exact sv_win hpre (hlim _ hx) j hj rfl
    · rw [faI_nat hpre (by omega)] at this; omega) hk1
  refine call_leaf hpc1 hc.fr (free_pre hpre hH1 ((win_map hpre hA.bd.ko).of_kept hk1)
    (hm1.df.trans (hA.bd.df.trans hpre.df)) hsp1 hdi1 hx0 hxn (by rw [ebE]; exact hME.of_kept hk1))
    fun st2 hpc2 hsp2 hq => .done _ ?_
  obtain ⟨hB2, hH2, hsm2, hvk, hexk, hfrk, hsv2, -⟩ := free_gen hpre hA.bd hA.hp hA.sm (by simp [hs3]) hs3_hdr40
    (fun r hr _ => by rw [List.mem_singleton] at hr; subst hr; exact hA.pnw) hx0 hxn hf1 hl hk1 hm1.df hsp1 hdi1
    hsp2 hq
  have hwd : ∀ o, o + 8 ≤ 1000 → word st2.data.dmem (fa m o) = word st.data.dmem (fa m o) := fun o ho =>
    word_congr fun j hj => by
      have e := faI_nat hpre (o := o) (i := j) (by omega)
      rw [hfrk _ (by omega_only [e, hr, h4, ho]) (by omega_only [e, hr, h4, ho, hj])]
      exact hf1 _ fun hx => by have := hl8 _ hx; omega_only [this, e, hr, h4, ho, hj]
  have hplw : ptrAt st2.data.dmem (fa m 104) = ptrAt st.data.dmem (fa m 104) := by
    unfold ptrAt; rw [fa_off]; exact hwd 112 (by decide)
  refine ⟨hpc2, hB2, hA.lt, ?_, ?_, ?_, ?_, fun q hq => ?_, ?_, ⟨hA.pw.1, fun t ht => ?_⟩, hH2, hA.pnw,
    fun j hj => by rw [hexk _ (List.mem_singleton_self _) j hj]; exact hA.pmap j hj,
    (hvk _ (by simp [hs3])).trans hA.ms, (hvk _ (by simp [hs3])).trans hA.cs, (hvk _ (by simp [hs3])).trans hA.lw,
    hsm2⟩
  · exact (hsv2 .r13 rfl).trans ((reg_cs hm1 c1 rfl).trans hA.r13)
  · exact (hsv2 .rbp rfl).trans ((reg_cs hm1 c1 rfl).trans hA.rbp)
  · exact (hsv2 .r15 rfl).trans ((reg_cs hm1 c1 rfl).trans hA.r15)
  · exact (hsv2 .r14 rfl).trans ((reg_cs hm1 c1 rfl).trans hA.r14)
  · rw [hplw] at hq
    have hb : q.1 ≤ 176 := by
      simp only [List.mem_cons] at hq
      rcases hq with rfl | rfl | hq
      · simp
      · simp
      · exact (wsR_le hq).2
    show word _ (fa m q.1) = q.2
    rw [hwd q.1 (by omega)]
    exact hA.ws q hq
  · exact fsAt_keep hA.fs (X := fun q => ¬(st2.data.dmem.get? q = st.data.dmem.get? q)) (fun q hq =>
      Classical.byContradiction fun h => hq h) fun j hj hx => hx (by
        rw [hfrk _ (by rw [fs_nat hpre hj]; omega) (by rw [fs_nat hpre hj]; omega)]
        exact hf1 _ fun h => by have := hl8 _ h; rw [fs_nat hpre hj] at this; omega)
  · refine (word128_congr fun jj hjj => ?_).trans (hA.pw.2 t ht)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hexk _ (List.mem_singleton_self _) _ (by have := hA.pw.1; omega)

end

end

end X86.Pilot.ADLow
