module

public import X86.Pilot.ADX6
import all X86.Pilot.ADXw
public meta import X86.Code.F.Deferred_aggregate_deferred_claims
public meta import X86.Sym

/-!
# `aggregate_deferred_claims`'s exit: `sums`' free (589), the return (594), the frees composed (`xf_done`)
-/

namespace X86.Pilot.ADX

open X86 X86.Model X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ADModel X86.Pilot.ADCallees X86.Pilot.ADDefs X86.Pilot.ADCuts X86.Pilot.SampleVecModel
open X86.Pilot.ADKit X86.Pilot.ADCallPre X86.Pilot.ADGrind X86.Pilot.ADLow X86.Pilot.ADHigh
open X86.Pilot.ADEntry X86.Pilot.ADXw X86.Code.F.Deferred_aggregate_deferred_claims

@[expose] public section

section
variable [XHost] [AllocModel] {K Kc D : Nat} {m : MachineData}

/-- **`sums`' free** (589 to 593, or 594 when empty). -/
theorem step589 {k : Nat} (hp : Placed code k) (hc : Calls Kc D) (hpre : Pre K Kc m) {n : Nat}
    {hs : List (BitVec 64)} {EX : List (BitVec 64 × Nat)} {st : MachineState}
    (hA : XF k K m n 589 (sv m :: hs) EX st) :
    Eventually stepX (fun st' => XF k K m n 594 hs EX st' ∨ XF k K m n 593 hs EX st') st := by
  obtain ⟨h1, h2, h3, hw, -, -, hr, h8⟩ := geo hpre
  have hR := r0_map hpre hA.bd.ko
  have hsn := hpre.sNw
  unfold NoWrap at hsn
  have hSm : Mapped st.data.dmem (sv m) 16 := fun i hi =>
    fix_map hpre hA.bd.ko (sv m, 24) (by simp [fixL]) (X86.Pilot.ADWt.sv_ne_base hpre) i (by dsimp only; omega)
  have aW : Apart (W K m) (stack + K + 8) (sv m) 24 := Sep.ap hpre.wSep (i := 1) (j := 3) (by decide)
    (by simp [wrL]) (by show stack + K + 8 ≠ 0; omega) (by simp [wrL])
  have aA : Apart (rspOf m + 8#64) 16 (sv m) 24 := Sep.ap hpre.wSep (i := 2) (j := 3) (by decide)
    (by simp [wrL]) (by simp [wrL]) (by simp [wrL])
  unfold Apart at aW aA
  rw [h8] at aA
  have hr0 : (sv m).toNat + 16 ≤ (R0 m).toNat ∨ (R0 m).toNat + 1032 ≤ (sv m).toNat := by omega
  let E := Env.ofMachine st.data [(R0 m, 1032), (sv m, 16)] (fun _ => 0) (Host.addrOf (k + 593)).toBitVec
  have hwf : E.WF := by env_with [hR, ⟨hSm, by unfold NoWrap; omega⟩] [hr0]
  have hrsp : rspOf st.data = R0 m + BitVec.ofNat 64 8 := hA.bd.rsp.trans (r0_8 m).symm
  have halias : (Sym.reg .rbp).eval E = E.base 1 + BitVec.ofInt 64 0 := hA.rbp.trans (ptr0 (env := E) (r := 1) rfl).symm
  have hm : Match E X589 st.data := by
    match_with using [X589] [hrsp] []
    all_goals exact halias
  ok_split x589_ok with k0 sp0 m0 rg0 k1 di1 sp1 ra1 ww1 rg1
  have hcap : E.load 1 0 8 = word st.data.dmem (sv m) := by
    rw [load_eq (r := 1) rfl hSm (by decide), BitVec.add_zero]
  have hptr : E.load 1 8 8 = ptrAt st.data.dmem (sv m) := load_eq (r := 1) rfl hSm (by decide)
  refine walk_then hp x589 hwf (by walk_ret) hA.pc hm ⟨fun st1 ⟨hm1, hc1, hpc1⟩ => ?_,
    fun st1 ⟨hm1, hc1, hpc1⟩ => ?_, trivial⟩
  · exact .done _ (.inl (xf_drop (xf_walk hpre hA (hm1.dmem_eq hwf m0) hm1.df
      ((reg_of hm1 sp0).trans (eval_ptr rfl 8)) (reg_all hm1 k0 (by simp)) (reg_all hm1 k0 (by simp)) hpc1)))
  · have hc0 : capAt st.data.dmem (sv m) ≠ 0 := by
      have := cnd0 E hcap hc1.1
      unfold capAt; intro h; rw [h] at this; simp at this
    have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
    have hf1 : SameOutside st.data.dmem st1.data.dmem (InLim m [(0, 0, 8)]) :=
      frR hm1 hwf ww1 (r := 0) rfl (by decide)
    have hsp1 : rspOf st1.data = R0 m := (reg_of hm1 sp1).trans (ptr0 rfl)
    have hdi1 : reg st1.data .rdi = ptrAt st.data.dmem (sv m) := (reg_of hm1 di1).trans hptr
    exact call_leaf hpc1 hc.fr (xf_pre hpre hA hc0 hf1 hk1 hm1.df hsp1 hdi1) fun st2 hpc2 hsp2 hq =>
      .done _ (.inr (xf_free hpre hA hc0 hf1 hk1 hm1.df hsp1 hdi1 (cs_keep hm1 k1) hpc2 hsp2 hq))

/-- **The return** (594). -/
theorem step594 {k : Nat} (hp : Placed code k) (hpre : Pre K Kc m) {n : Nat} {EX : List (BitVec 64 × Nat)}
    {st : MachineState} (hA : XF k K m n 594 [] EX st) : Eventually stepX (Done K m) st := by
  obtain ⟨h1, h2, h3, hw, -, hs, hr, h8⟩ := geo hpre
  have hR := r0_map hpre hA.bd.ko
  let E := Env.ofMachine st.data [(R0 m, 1032)] (fun _ => 0) (Host.addrOf (k + 594)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨hR, trivial⟩ (List.pairwise_singleton _ _)
  have hrsp : rspOf st.data = R0 m + BitVec.ofNat 64 8 := hA.bd.rsp.trans (r0_8 m).symm
  have hm : Match E X594 st.data := by match_with using [X594] [hrsp] []
  ok_split x594_ok with k0 bx0 bp0 sp0 r120 r130 r140 r150 m0 rg0
  have hsa : ∀ o, o ≤ 48 → R0 m + BitVec.ofNat 64 (960 + o) = SA m + BitVec.ofNat 64 o := fun o ho => by
    apply BitVec.eq_of_toNat_eq
    rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega), hr, hs]
    omega
  have hwd : ∀ p ∈ svWs m, word st.data.dmem (R0 m + BitVec.ofNat 64 (960 + p.1)) = p.2 := fun p hp => by
    have hp1 : p.1 ≤ 48 := by
      simp only [svWs, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    rw [hsa _ hp1]
    exact hA.bd.saves p hp
  have hld : ∀ p ∈ svWs m, E.load 0 (960 + p.1) 8 = p.2 := fun p hp => by
    have hp1 : p.1 ≤ 48 := by
      simp only [svWs, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    rw [load_eq (r := 0) rfl hR.1 (by omega)]
    exact hwd p hp
  have hra : word st.data.dmem (rspOf m) = word m.dmem (rspOf m) := by
    have hw : word st.data.dmem (SA m + BitVec.ofNat 64 48) = word m.dmem (rspOf m) :=
      hA.bd.saves (48, word m.dmem (rspOf m)) (by simp [svWs])
    rwa [show SA m + BitVec.ofNat 64 48 = rspOf m from BitVec.sub_add_cancel _ _] at hw
  refine walk_then hp x594 hwf (by walk_ret) hA.pc hm ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  have hd : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf m0
  have hcs : ∀ r, calleeSaved r = true → reg st1.data r = reg m r := by
    intro r hr
    cases r <;> first | exact absurd hr (by decide) | skip
    · exact (reg_of hm1 bx0).trans (hld (0, reg m .rbx) (by simp [svWs]))
    · exact (reg_of hm1 bp0).trans (hld (40, reg m .rbp) (by simp [svWs]))
    · exact (reg_of hm1 r120).trans (hld (8, reg m .r12) (by simp [svWs]))
    · exact (reg_of hm1 r130).trans (hld (16, reg m .r13) (by simp [svWs]))
    · exact (reg_of hm1 r140).trans (hld (24, reg m .r14) (by simp [svWs]))
    · exact (reg_of hm1 r150).trans (hld (32, reg m .r15) (by simp [svWs]))
  refine .done _ ⟨exit_ret (r := 0) rfl hR.1 (o := 1008) (by decide) ?_ hpc1, exit_rsp hm1 rfl sp0 (k := 1016) ?_,
    ⟨n, hA.nonce, by rw [hd]; exact hA.out⟩, by rw [hd]; exact hA.bd.fr, by rw [hd]; exact hra, fun q hq hn => by
      rw [hd]; exact hA.bd.lv q hq hn,
    hcs, fun q hq hq' => by rw [hd]; exact hA.bd.ko q hq hq', hm1.df.trans hA.bd.df⟩
  · exact hwd (48, word m.dmem (rspOf m)) (by simp [svWs])
  · apply BitVec.eq_of_toNat_eq
    rw [toNat_add_ofNat _ _ (by omega), h8, hr]
    omega

omit [AllocModel] in
/-- The two leaves of a free, joined. -/
theorem join {A B : MachineState → Prop} {st : MachineState} (h : Eventually stepX (fun s => A s ∨ B s) st)
    (hb : ∀ s, B s → Eventually stepX A s) : Eventually stepX A st :=
  Eventually.bind h fun s hs => hs.elim (fun h => .done _ h) (hb s)

/-- **The frees composed** (569 to the return). -/
theorem xf_done {k : Nat} (hp : Placed code k) (hc : Calls Kc D) (hpre : Pre K Kc m) {n : Nat}
    {EX : List (BitVec 64 × Nat)} {st : MachineState}
    (hA : XF k K m n 569 [fa m 80, fa m 208, fa m 128, fa m 104, sv m] EX st) : Eventually stepX (Done K m) st :=
  Eventually.bind (join (step569 hp hc hpre hA) fun _ h => step573 hp hpre h) fun _ h1 =>
  Eventually.bind (join (step574 hp hc hpre h1) fun _ h => step578 hp hpre h) fun _ h2 =>
  Eventually.bind (join (step579 hp hc hpre h2) fun _ h => step583 hp hpre h) fun _ h3 =>
  Eventually.bind (join (step584 hp hc hpre h3) fun _ h => step588 hp hpre h) fun _ h4 =>
  Eventually.bind (join (step589 hp hc hpre h4) fun _ h => step593 hp hpre h) fun _ h5 =>
  step594 hp hpre h5

end

end

end X86.Pilot.ADX
