module

public import X86.Pilot.AddTermGrow
public import X86.Pilot.AddTermHead
public import X86.Pilot.AddTermTurn
public meta import X86.Code.F.Constraints_add_term_8066f1a7
public meta import X86.Sym

/-!
# `constraints::add_term`: the push and the contract

The capacity test (`full`: room, or `grow_one`), the store of `[c, lo, hi]` and the length (`store`), and the contract
(`spec`): the scan a loop over the elements passed.
-/

namespace X86.Pilot.AddTerm

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.AddTermWalks
  X86.Code.F.Constraints_add_term_8066f1a7

@[expose] public section

theorem cap_test [Labels] {E : Env} {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (h1 : E.regs .r13 = BitVec.ofNat 64 a) (h2 : E.load 1 0 8 = BitVec.ofNat 64 b) :
    (SBool.not (SBool.cmp .eq .W64 (.reg .r13) (.load 1 0 8))).eval E = !decide (a = b) := by
  show (!(CmpOp.apply .eq .W64 (E.regs .r13) (E.load 1 0 8))) = _
  rw [h1, h2, eqN, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

variable [AllocModel] [XHostV]

/-- **The capacity test**: the store's point, through `grow_one` when full. -/
theorem full {k : Nat} (hp : Placed code k) (hg : Spec (Labels.label growL) (GrowOne.PreNN 8 24) (GrowOne.Post 8 24))
    {m : MachineData} (hpre : Pre m) {st : MachineState} (hpc : st.pc = Host.addrOf (k + 26))
    (hH : Hd m (lenM m) st) : Eventually (stepX) (fun st' => st'.pc = Host.addrOf (k + 32) ∧ St m st') st := by
  obtain ⟨hB, hW, h0, w0, vN, vW, wG, vG, b0⟩ := geo hpre
  obtain ⟨hBm0, hBn⟩ := frame_ok hpre.stk
  obtain ⟨hV, hv0, hv8, hv16, hl⟩ := hdr_keep hpre hH.fr hH.cf.kept
  have hBm : Mapped st.data.dmem (B m) 56 := hBm0.of_kept hH.cf.kept
  have hvM : Mapped st.data.dmem (vOf m) 24 := hpre.vM.of_kept hH.cf.kept
  have vB' := vB hpre
  unfold Apart at vB'
  have hrsp := hH.rsp
  have hr14 := hH.r14
  have hr13 := hH.r13
  have hlen := len24 hpre
  have hcapOk : capM m * 24 < 2 ^ 63 := hpre.vec.capOk
  let E := Env.ofMachine st.data [(B m, 56), (vOf m, 24)] (fun _ => 0) (Host.addrOf (k + 31)).toBitVec
  have hwf : E.WF := by env_auto
  have hm : Match E SP st.data := by match_auto using [SP] [hrsp, hr14]
  ok_split wP_ok with hk0 hsp0 hmem0 hr0 hcs1 hk1 hdi1 hsp1 hw1 hww1 hr1
  have hcap : E.load 1 0 8 = BitVec.ofNat 64 (capM m) := by
    rw [load_eq (r := 1) rfl hvM (by decide), BitVec.add_zero, hv0]
    unfold capM capAt
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have ht := cap_test (E := E) (a := lenM m) (b := capM m) (by omega) (by omega) hr13 hcap
  refine walk_then hp wP hwf (by walk_ret) hpc hm ⟨fun st' ⟨hm', hc, hpc'⟩ => ?_, fun st' ⟨hm', hc, hpc'⟩ => ?_,
    trivial⟩
  · have hne : lenM m ≠ capM m := by
      have h := hc.1
      dsimp only at h
      rw [ht] at h
      simpa using h
    have hH' := hH.move (fun q hq => keep_of hm' hk0 hq) ((reg_of hm' hsp0).trans ((eval_ptr rfl 8).trans hrsp.symm))
      (hm'.dmem_eq hwf hmem0) hm'.df
    exact .done _ ⟨hpc', noGrow hpre hH' hne⟩
  · have hfull : lenM m = capM m := by
      have h := hc.1
      dsimp only at h
      rw [ht] at h
      simpa using h
    have hf : SameOutside st.data.dmem st'.data.dmem (InRange (B m) 8) := by
      have h := hm'.sameOutside_range hwf hww1 (r := 0) (sz := 56) (lo := 0) (hi := 8) rfl (hBn.mono (by omega))
        (by decide)
      simp only [BitVec.add_zero, Nat.sub_zero] at h
      exact h
    have hfr1 : SameOutside m.dmem st'.data.dmem (InRange (B m) 48) :=
      (hH.fr.trans hf).mono fun q h => h.elim id fun h => by
        have hBn' := hBn
        unfold NoWrap at hBn'
        revert h
        range_omega
    have hk1' : Kept m.dmem st'.data.dmem := hH.cf.kept.trans (hm'.kept hwf)
    have hsp1' : rspOf st'.data = B m := (reg_of hm' hsp1).trans (ptr0 rfl)
    have hdi : reg st'.data .rdi = vOf m := (reg_of hm' hdi1).trans hr14
    have hcs : ∀ q, calleeSaved q = true → reg st'.data q = reg st.data q := fun q hq => reg_cs hm' hcs1 hq
    have hws : WordsAt st'.data.dmem (B m) (ws m) := hH.cf.words.keep hf fun p hp i hi => by
      have ho : 8 ≤ p.1 ∧ p.1 ≤ 48 := by
        simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
      unfold NoWrap at hBn
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      range_omega
    exact call_leaf hpc' hg (callPre hpre hdi hsp1' hfr1 hk1' (hm'.df.trans hH.cf.df) hfull)
      fun st2 hpc2 hsp2 hq => afterCall hp hpre hfull hH.miss hdi hsp1' hfr1 hk1' (hm'.df.trans hH.cf.df) hws
        ((hcs _ rfl).trans hH.rbx) ((hcs _ rfl).trans hH.r12) ((hcs _ rfl).trans hr13) ((hcs _ rfl).trans hr14)
        ((hcs _ rfl).trans hH.r15) ((hcs _ rfl).trans hH.rbp) hpc2 hsp2 hq

omit [AllocModel] [XHostV] in
theorem b56 (m : MachineData) : B m + BitVec.ofNat 64 56 = rspOf m + 8#64 := by
  unfold B; rw [← r_add 48 m, BitVec.add_assoc]; rfl

omit [AllocModel] [XHostV] in
theorem none_c {m : MachineData} (hmiss : ∀ t < lenM m, word m.dmem (slot m t) ≠ cOf m) :
    ∀ x ∈ xsOf m, x.head? ≠ some (cOf m) := by
  intro x hx
  simp only [xsOf, elems, List.mem_map, List.mem_range] at hx
  obtain ⟨t, ht, rfl⟩ := hx
  rw [elem3]
  exact fun h => hmiss t ht (Option.some.inj h)


end

end X86.Pilot.AddTerm
