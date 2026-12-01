module

public import X86.Pilot.GFrTail2
public meta import X86.Code.F.Grind_from_836b3d50
public meta import X86.Sym

/-!
# `grind_from`: the exit

`w85`: the rate's sixteen lanes zeroed, nothing pending, the challenge's tag one and its words the permutation's first
two lanes, `Some(n0)`, the pops and the return: `GrindN.GFPost` (`tail3`).
-/

namespace X86.Pilot.GFr

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Model.Keccak X86.Pilot.ProverTr
  X86.Pilot.GrindN X86.Pilot.GFrWalks X86.Code.F.Grind_from_836b3d50
open X86.Pilot.KeccakF (rcL rcBytes rcBytes_length tbl lanesAt)
open X86.Pilot.AddScalar (selfOf keep_of)

@[expose] public section

section
variable [AllocModel] [XHostV]

/-- The return with `GFPost`. -/
def Ret (K : Nat) (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ GFPost K m st.data

/-- **The exit.** -/
theorem tail3 {K D k : Nat} (hp : Placed code k) {m : MachineData} (h : Pre K D m) {n0 : Nat}
    (hl : IsNonce (tIn m) (bitsOf m) (frmOf m) n0) {st : MachineState} (hH : A85 K k m n0 st) :
    Eventually stepX (Ret K m) st := by
  obtain ⟨hG, hW, h0, k6, ww, sN, sW, wG, sG, b0⟩ := geo h
  obtain ⟨fM, fN⟩ := frm_ok h
  have hk0 := hH.tf.kept
  let E := Env.ofMachine st.data [(G m, 632), (selfOf m, 232)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨fM.of_kept hk0, fN⟩, ⟨h.gf.sM.of_kept hk0, h.gf.sN⟩, trivial⟩
    (List.pairwise_pair.mpr (by show Apart (G m) 632 (selfOf m) 232; unfold Apart; omega))
  have hm : Match E S85 st.data := by
    have h0' : Match E (init [632, 232] [(.rsp, .ptr 0 8)]) st.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hH.rsp.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
    refine (h0'.withAlias ?_).withAlias ?_
    · show reg st.data .r15 = E.base 1 + BitVec.ofInt 64 0
      rw [hH.r15, Env.base_eq (b := selfOf m) (n := 232) rfl]
      exact (BitVec.add_zero _).symm
    · show reg st.data .rbx = E.base 1 + BitVec.ofInt 64 24
      rw [hH.rbx, Env.base_eq (b := selfOf m) (n := 232) rfl]
      rfl
  ok_split w85_0 with hk hax hbx hdx hbp hsp h12 h13 h14 h15 l16 l8 l0 l224 hz hww hrg
  refine walk_then hp w85 hwf (by walk_ret) hH.pc hm ⟨fun st1 ⟨hm1, _, hpc1⟩ => .done _ ?_, trivial⟩
  have hS : ∀ o, o + 8 ≤ 232 → word st1.data.dmem (selfOf m + BitVec.ofNat 64 o) =
      (loadSym w85.S0.mem 1 o 8).eval E := fun o ho => hm1.word hwf (r := 1) (sz := 232) (by rw [hrg]; rfl) rfl ho
  have hL1 : ∀ o, o + 8 ≤ 232 → E.load 1 o 8 = word st.data.dmem (selfOf m + BitVec.ofNat 64 o) := fun o ho =>
    load_eq (r := 1) rfl (h.gf.sM.of_kept hk0) ho
  have hL0 : ∀ o, o + 8 ≤ 632 → E.load 0 o 8 = word st.data.dmem (G m + BitVec.ofNat 64 o) := fun o ho =>
    load_eq (r := 0) rfl (fM.of_kept hk0) ho
  have hf1 := X86.Match.sameOutside_lim hm1 hwf hww (r := 1) (b := selfOf m) (sz := 232) rfl h.gf.sN (by decide)
  have hin : ∀ q, (∃ p ∈ [(1, 0, 152), (1, 224, 232)],
      InRange (selfOf m + BitVec.ofNat 64 p.2.1) (p.2.2 - p.2.1) q) →
      (selfOf m).toNat ≤ q.toNat ∧ q.toNat < (selfOf m).toNat + 152 ∨
      (selfOf m).toNat + 224 ≤ q.toNat ∧ q.toNat < (selfOf m).toNat + 232 := fun q ⟨p, hpl, hr⟩ => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpl
    rcases hpl with rfl | rfl <;> simp only at hr <;>
      rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at hr <;>
      omega
  have hzl : ∀ j < 16, loadSym w85.S0.mem 1 (24 + 8 * j) 8 = .lit 0 := fun j hj => by
    exact beq_iff_eq.mp (List.all_eq_true.mp hz j (List.mem_range.mpr hj))
  have hws := hH.tf.ws
  have hword : ∀ p ∈ wsF m, E.load 0 p.1 8 = p.2 := fun p hp => by
    have ho : p.1 + 8 ≤ 632 := by
      simp only [wsF, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    rw [hL0 _ ho]
    exact hws p hp
  refine ⟨exit_ret (r := 0) rfl (fM.of_kept hk0) (o := 624) (by omega)
      (hws (624, word m.dmem (rspOf m)) (by simp [wsF])) hpc1,
    exit_rsp hm1 (r := 0) (sz := 632) rfl hsp
      (by rw [← g624, BitVec.add_assoc]; rfl),
    n0, hl, reg_of hm1 hax, (reg_of hm1 hdx).trans hH.rbp, ⟨⟨fun j hj => ?_, ?_⟩, ?_, ?_, ?_⟩, ?_, fun q => ?_,
    ?_⟩
  · -- the lanes
    by_cases h16 : j < 16
    · rw [hS _ (by omega), hzl j h16]
      unfold grindT
      simp only [h16, ite_true]
      rfl
    · rw [hf1.word fun i hi hr => by
        have := hin _ hr
        rw [← add_ofNat_add, toNat_add_ofNat _ _ (by omega)] at this
        omega]
      refine (hH.ln j hj).trans ?_
      unfold grindT
      simp only [h16, ite_false]
  · rw [hS _ (by omega), l224]
    rfl
  · rw [← BitVec.add_zero (selfOf m), hS _ (by omega), l0]
    rfl
  · rw [hS _ (by omega), l8]
    show E.load 1 24 8 = _
    rw [hL1 _ (by omega), hH.ln 0 (by omega)]
  · rw [hS _ (by omega), l16]
    show E.load 1 32 8 = _
    rw [hL1 _ (by omega), hH.ln 1 (by omega)]
  · refine (hH.tf.fr.trans hf1).mono fun q hq => ?_
    rcases hq with (hq | hq | hq) | hq
    · exact .inr (.inr hq)
    · exact .inr (.inl hq)
    · exact .inl hq
    · refine .inl ?_
      have := hin _ hq
      rw [inRange_iff (by omega)]
      omega
  · rw [live_eq hf1 fun i hi hr => by
      have := hin _ hr
      rw [toNat_add_ofNat _ _ (by omega)] at this
      omega]
    exact hH.tf.lv q
  · refine ⟨fun q hq => ?_, hk0.trans (hm1.kept hwf), hm1.df.trans hH.tf.df⟩
    have := calleeSaved_mem hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (reg_of hm1 hbx).trans (hword (576, reg m .rbx) (by simp [wsF]))
    · exact (reg_of hm1 hbp).trans (hword (616, reg m .rbp) (by simp [wsF]))
    · exact (reg_of hm1 h12).trans (hword (584, reg m .r12) (by simp [wsF]))
    · exact (reg_of hm1 h13).trans (hword (592, reg m .r13) (by simp [wsF]))
    · exact (reg_of hm1 h14).trans (hword (600, reg m .r14) (by simp [wsF]))
    · exact (reg_of hm1 h15).trans (hword (608, reg m .r15) (by simp [wsF]))

end

end

end X86.Pilot.GFr
