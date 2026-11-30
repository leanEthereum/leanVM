module

public import X86.Pilot.NewCall0SSteps27
public import X86.Pilot.NewCall0SSteps9
import all X86.Pilot.NewCall0W4
public meta import X86.Code.F.New_call
public meta import X86.Sym

/-!
# `__aggregate_with`'s witness task (`New_call`): the digits' pushes' loop exit

`s1055`: after hint `g`'s push, the next hint (back to 1038) or, after the 22nd, `free` of the hints' vector's block
(R13), apart from the hints' blocks (`DB`), to 1063. The leaf with no block is refuted by its capacity (at least 22).
-/

namespace X86.Pilot.NewCall0SSteps28

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Code.F.New_call X86.Pilot.NewCall0Model
  X86.Pilot.ADCallees X86.Pilot.NewCall0Steps1 X86.Pilot.NewCall0XModel X86.Pilot.NewCall0XCuts X86.Pilot.NewCall0XKit
  X86.Pilot.NewCall0XKit2 X86.Pilot.NewCall0SModel X86.Pilot.NewCall0SCuts X86.Pilot.NewCall0SComp
  X86.Pilot.NewCall0SKit X86.Pilot.NewCall0SKit2 X86.Pilot.NewCall0SKit4 X86.Pilot.NewCall0SKit7
  X86.Pilot.NewCall0SKit16 X86.Pilot.NewCall0XSteps2 X86.Pilot.NewCall0SSteps9 X86.Pilot.NewCall0SSteps14
  X86.Pilot.NewCall0W4

@[expose] public section

variable [AllocModel] [XHost] {m : MachineData} {i : Nat} {d0 : DataMem}

/-- **The next hint, or freeing the hints' vector** (1055 to 1038 or 1063). -/
theorem s1055 {k : Nat} (hp : Placed code k) (hfree : Spec (Labels.label "free") FreePre FreePost) : S1055 k := by
  intro m hpre _ i d0 ⟨l, g⟩ st hX
  dsimp only at hX
  obtain ⟨g0, -, g2, g3, g4, g5, g6⟩ := geo hpre
  have hK : KS = 65536 := rfl
  have hkm := hX.sh.sb.cf.kept
  obtain ⟨hmR, -⟩ := mapR hpre hkm
  have hg : g < 22 := hX.gk.lt
  have hC := hX.gk.cap
  have fb13 := hX.gk.blk
  have nw13 := fb13.nw
  unfold NoWrap at nw13
  have hClt := (word st.data.dmem (SP m + BitVec.ofNat 64 24)).isLt
  let E := Env.ofMachine st.data [(R m, 3392)] (fun _ => 0) (Host.addrOf (k + 1063)).toBitVec
  have hwf : E.WF := env0 hpre hkm _
  have hm : Match E S1055 st.data := by
    have h0 : Match E (init [3392] [(.rsp, .ptr 0 16)]) st.data :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨hX.sh.sb.rsp.trans (eval_ptr rfl 16).symm, trivial⟩ trivial trivial trivial
    exact h0.withAlign (r := 0) (k := 4) (by rw [Env.base_eq (b := R m) (n := 3392) rfl]; omega_only [g5])
  have hP352 : (st.data.regs.get64 .r13).toNat + 352 ≤ 2 ^ 64 := by omega
  have hbx : st.data.regs.get64 .rbx = BitVec.ofNat 64 ((st.data.regs.get64 .r13).toNat + 16 * g) := by
    rw [hX.gk.rbx]
    exact (toN _).trans (congrArg (BitVec.ofNat 64) (toNat_add_ofNat _ _ (by omega)))
  have hr14 : st.data.regs.get64 .r14 = BitVec.ofNat 64 ((st.data.regs.get64 .r13).toNat + 352) := by
    rw [hX.gk.r14, BitVec.ofNat_add, ← toN]
  have h40 : E.load 0 40 8 = BitVec.ofNat 64 (word st.data.dmem (SP m + BitVec.ofNat 64 24)).toNat := by
    rw [load_eq (r := 0) rfl hmR (by decide), ← sp_r m 24]
    exact toN _
  have hsum : BinOp.apply .add .W64 (BitVec.ofNat 64 16) (E.regs .rbx) =
      BitVec.ofNat 64 (16 + ((st.data.regs.get64 .r13).toNat + 16 * g)) := by
    rw [show E.regs .rbx = _ from hbx]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [← BitVec.ofNat_add]
  have hr14' : E.regs .r14 = BitVec.ofNat 64 ((st.data.regs.get64 .r13).toNat + 352) := hr14
  ok_split w1055_ok with kp0 bx0 sp0 mem0 rg0 kp1 bx1 sp1 r121 r151 mem1 rg1 kp rbx rdi sp ra ww rg
  walk_open hp w1055 hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
  all_goals simp only [CondsOk, AllOf, SBool.eval, Sym.eval, and_true, hsum, hr14', h40, eqN, BitVec.toNat_ofNat,
    Nat.reducePow, Bool.not_eq_true', Bool.not_eq_false', decide_eq_false_iff_not, decide_eq_true_eq] at hc1
  · -- The next hint.
    have hne : g + 1 ≠ 22 := by omega_only [hc1, hP352, hg]
    have he : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf mem0
    have hsp : rspOf st1.data = SP m := (reg_of hm1 sp0).trans (eval_ptr rfl 16)
    have e13 : st1.data.regs.get64 .r13 = st.data.regs.get64 .r13 := reg_all hm1 kp0 (q := .r13) (by simp)
    refine .done _ (.inl ⟨hpc1, sh_dmem hX.sh he hm1.df hsp, ⟨?_, by omega, by rw [he]; exact hC, ?_, ?_, ?_, ?_⟩,
      ?_⟩)
    · exact pk_wz hpre (d := st.data) (lim := []) (fun _ _ => by rw [he]) (by decide) hX.gk.pk
        (reg_all hm1 kp0 (q := .rbp) (by simp))
    · rw [he, e13]; exact hX.gk.els
    · rw [he, e13]; exact hX.gk.blk
    · rw [reg_all hm1 kp0 (q := .r14) (by simp), e13]; exact hX.gk.r14
    · rw [reg_of hm1 bx0, e13]
      show BinOp.apply .add .W64 (BitVec.ofNat 64 16) (st.data.regs.get64 .rbx) = _
      rw [hX.gk.rbx]
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [BitVec.add_comm, BitVec.add_assoc, ← BitVec.ofNat_add]
      congr 2
    · show BSep m st1.data.dmem _ (st1.data.regs.get64 .r13) _
      rw [he, e13]
      exact hX.db
  · -- No block: refuted by the capacity.
    exfalso
    omega_only [hc1, hC, hClt]
  · -- `free` of the vector's block.
    have heq : g + 1 = 22 := by omega_only [hc1, hP352, hg]
    have hdb : DB m i l 22 st.data := heq ▸ hX.db
    have hsh : SH m i d0 (hsDig m.dmem (sT m i) l (enL m i l) 22 (hsOf m i l)) st := heq ▸ hX.sh
    have hk1 := hm1.kept hwf
    have hf1 := frR hm1 hwf ww (r := 0) rfl (by decide)
    have hlv1 : live st1.data.dmem = live st.data.dmem := live_walk hpre hf1 (by decide)
    have hrdi : reg st1.data .rdi = st.data.regs.get64 .r13 := reg_of hm1 rdi
    have hsp1 : rspOf st1.data = R m + BitVec.ofNat 64 8 := (reg_of hm1 sp).trans (eval_ptr rfl 8)
    have hR8 : (R m + BitVec.ofNat 64 8).toNat = (R m).toNat + 8 := r_off hpre (by decide)
    have hst : stack < 2 ^ 64 := by omega
    have hwin : (win st1.data).toNat = (R m).toNat + 8 - stack := by
      unfold win
      rw [hsp1, BitVec.toNat_sub, hR8, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hst]
      omega
    have hW := part_ok hpre.kMap hpre.kNw (hkm.trans hk1) (b := win st1.data) (n := stack + 8)
      (by omega) (by omega)
    have hW0 := part_ok (z_d0 hpre hX.sh.sb) hpre.kNw (Kept.refl _) (b := win st1.data) (n := stack + 8)
      (by omega) (by omega)
    have hkG := hpre.kG
    unfold Apart at hkG
    have hbnw := base_nw (self := ‹AllocModel›)
    unfold NoWrap at hbnw
    have hpw : Apart (st.data.regs.get64 .r13) ((word st.data.dmem (SP m + BitVec.ofNat 64 24)).toNat * 16)
        (win st1.data) (stack + 8) :=
      apart_fresh fb13.pos (by omega) fb13.nw fb13.fresh hW0.1
    have hpre1 : FreePre st1.data := by
      refine ⟨⟨by rw [hsp1, hR8]; omega, hW.1, hW.2, ?_, hm1.df.trans (hX.sh.sb.cf.df.trans hpre.df)⟩,
        .inr ⟨(word st.data.dmem (SP m + BitVec.ofNat 64 24)).toNat * 16, ?_⟩⟩
      · unfold Apart
        omega
      · rw [Owned, hrdi, hlv1]
        exact ⟨fb13.lv, fb13.map.of_kept hk1, fb13.nw, fb13.rg, hpw⟩
    refine call_leaf hpc1 hfree hpre1 fun st2 hpc2 hsp2 hQ => .done _ (.inr ?_)
    obtain ⟨hf2, hcs, hk2, hdf2, hlv2⟩ := free_post (n := (word st.data.dmem (SP m + BitVec.ofNat 64 24)).toNat * 16)
      (by rw [hrdi, hlv1]; exact fb13.lv) hQ
    rw [hrdi] at hf2 hk2 hlv2
    have hpd0 : d0.get? (st.data.regs.get64 .r13) = none := by
      have := fb13.fresh 0 fb13.pos
      rwa [BitVec.add_zero] at this
    have hw2 := hpw
    unfold Apart at hw2
    have hfr0 : ∀ q, (Z m).toNat ≤ q.toNat → q.toNat < (R m).toNat + 3392 → (d0.get? q).isSome := fun q h1 h2 =>
      NewCall0SKit6.z_get hpre hX.sh.sb (by rw [inRange_iff g4]; omega)
    have hsp2' : rspOf st2.data = SP m := by rw [hsp2, hsp1, BitVec.add_assoc]; rfl
    have hB2 : SB m i d0 st2 := by
      refine sb_move hpre hX.sh.sb (hf1.trans hf2) (fun q hq => ?_) (fun q hq => ?_) (fun q hq => ?_)
        (hdf2.trans hm1.df) hsp2' (fun q hq => ?_)
      · rcases hq with ⟨q', hq', h1, h2⟩ | hq | hq | hq
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
          subst hq'
          dsimp only at h1 h2
          exact .inl (r_in_Z hpre (by omega) (by omega))
        · exact .inr (.inr (fresh_at fb13.fresh hq))
        · exact .inr (.inl hq)
        · rw [inRange_iff (x := win st1.data) (by omega), hwin] at hq
          exact .inl (by rw [inRange_iff g4]; omega)
      · rcases hq with ⟨q', hq', h1, h2⟩ | hq | hq | hq
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
          subst hq'
          dsimp only at h1 h2
          intro o ho
          have : 832 ≤ o := by simp only [xbO, List.mem_cons, List.not_mem_nil, or_false] at ho; omega
          omega
        · exact fresh_sbO hpre hX.sh.sb fb13.pos fb13.nw fb13.fresh hq
        · intro o ho
          have : o + 8 ≤ 3392 := by simp only [xbO, List.mem_cons, List.not_mem_nil, or_false] at ho; omega
          rw [inRange_iff hbnw] at hq
          omega
        · intro o ho
          have : 832 ≤ o := by simp only [xbO, List.mem_cons, List.not_mem_nil, or_false] at ho; omega
          rw [inRange_iff (x := win st1.data) (by omega), hwin] at hq
          omega
      · have h1 := hk1 q (hX.sh.sb.kp q hq)
        refine hk2 q (fun hin => ?_) h1
        rw [fresh_at fb13.fresh hin] at hq
        exact absurd hq (by decide)
      · have hne : q ≠ st.data.regs.get64 .r13 := fun e => by
          rw [e, hpd0] at hq
          exact absurd hq (by decide)
        rw [hlv2 q hne, hlv1]
    -- The hints through the walk and `free`: their blocks are apart from the freed one.
    have hH2 := NewCall0XKit9.hat_move2 hsh.h (hf1.trans hf2) (fun j hj hy => ?_) (fun r hr hr0 j hj hy => ?_)
      (fun r hr hr0 => ?_)
    rotate_left
    · have e : SP m + BitVec.ofNat 64 96 + BitVec.ofNat 64 j = R m + BitVec.ofNat 64 (112 + j) := by
        rw [sp_r, BitVec.add_assoc, ← BitVec.ofNat_add]
      have ht : (R m + BitVec.ofNat 64 (112 + j)).toNat = (R m).toNat + 112 + j := by
        rw [r_off hpre (by omega)]
        omega
      rw [e] at hy
      rcases hy with ⟨q', hq', h1, h2⟩ | hy | hy | hy
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
        subst hq'
        dsimp only at h1 h2
        omega
      · have := hfr0 (R m + BitVec.ofNat 64 (112 + j)) (by omega) (by omega)
        rw [fresh_at fb13.fresh hy] at this
        exact absurd this (by decide)
      · exact z_not_reg hpre (q := R m + BitVec.ofNat 64 (112 + j)) (by omega) (by omega) _ hy
          (inRange_at base _).symm
      · rw [inRange_iff (x := win st1.data) (by omega), hwin] at hy
        omega
    · have fr := hsh.h.2.2 r hr hr0
      have hz := fr.fresh j hj
      rcases hy with ⟨q', hq', h1, h2⟩ | hy | hy | hy
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
        subst hq'
        dsimp only at h1 h2
        have := hfr0 (r.1 + BitVec.ofNat 64 j) (by omega) (by omega)
        rw [hz] at this
        exact absurd this (by decide)
      · exact not_in_of_apart fr.nw fb13.nw (by have := hdb r hr hr0; unfold Apart at this ⊢; omega) hj hy
      · exact not_in_of_apart fr.nw base_nw fr.rg hj hy
      · rw [inRange_iff (x := win st1.data) (by omega), hwin] at hy
        have := hfr0 (r.1 + BitVec.ofNat 64 j) (by omega) (by omega)
        rw [hz] at this
        exact absurd this (by decide)
    · have fr := hsh.h.2.2 r hr hr0
      have hne : r.1 ≠ st.data.regs.get64 .r13 := fun e => by
        have := hdb r hr hr0
        unfold Apart at this
        rw [e] at this
        have := fr.pos
        omega
      rw [hlv2 r.1 hne, hlv1]
    have hfA : SameOutside st.data.dmem st2.data.dmem (WZ m [(0, 8, 16)]) := fun q hq =>
      (hf1.trans hf2) q fun hy => by
        simp only [WZ, WY, List.mem_cons, List.not_mem_nil, or_false, exists_eq_left, not_or, Nat.not_lt,
          Nat.not_le] at hq
        rcases hy with ⟨q', hq', h1, h2⟩ | hy | hy | hy
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
          subst hq'
          dsimp only at h1 h2
          omega
        · have := hfr0 q (by omega) (by omega)
          rw [fresh_at fb13.fresh hy] at this
          exact absurd this (by decide)
        · exact z_not_reg hpre (q := q) (by omega) (by omega) _ hy (inRange_at base q).symm
        · rw [inRange_iff (x := win st1.data) (by omega), hwin] at hy
          omega
    exact ⟨hpc2, ⟨hB2, hH2.1⟩, pk_wz hpre hfA (by decide) hX.gk.pk
      ((hcs .rbp rfl).trans (reg_all hm1 kp (q := .rbp) (by simp)))⟩

end

end X86.Pilot.NewCall0SSteps28
