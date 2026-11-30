module

public import X86.Pilot.NodeAggRawS1
import all X86.Pilot.NodeAggWalksRaw
public meta import X86.Code.F.Node_aggregate_with
public meta import X86.Sym

/-!
# `Node::__aggregate_with`: the raw leanSPHINCS claims' vector reserved (349)

Walk `wR349` reads the vector's pointer (also to 104) and length (0) back: with no raw signer to 383, else the copy
loop's head (362, claim 0 next). `ResSOk`.
-/

namespace X86.Pilot.NodeAggRaw

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.ADCallees
open X86.Pilot.NodeAggModel X86.Pilot.NodeAggCallees X86.Pilot.NodeAggDefs X86.Pilot.NodeAggCuts
open X86.Pilot.NodeAggKit X86.Pilot.NodeAggStepDa X86.Pilot.NodeAggStepLists X86.Pilot.NodeAggSortEnd
open X86.Pilot.NodeAggWalks X86.Code.F.Node_aggregate_with

@[expose] public section

variable [XHost] [AllocModel] {F : Fns} {k K Kc D : Nat} {m : MachineData}

/-- **The raw leanSPHINCS claims' vector reserved** (349): to 383 with no raw signer, else to 362. -/
theorem resSOk : ResSOk F k K Kc D := by
  intro hp hc m hpre st hA
  have hB := hA.bd
  have hs := hA.inv.1
  have hL := hA.inv.2
  obtain ⟨h1, h2, h3, hw, hg, hs', hr, h8⟩ := geo hpre
  have hns := nrs64 hpre
  have hR := r0_map hpre hB.ko
  have hal := hpre.al
  let E := Env.ofMachine st.data [(R0 m, 1424)] (fun _ => 0) (Host.addrOf (k + 362)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨hR, trivial⟩ (List.pairwise_singleton _ _)
  have hrsp : st.data.regs.get64 .rsp = R0 m + BitVec.ofNat 64 32 := hB.rsp.trans (r0_g m).symm
  have hr14 : st.data.regs.get64 .r14 = R0 m + BitVec.ofNat 64 960 := hL.r14.trans (r0_fa m 928).symm
  have hm : Match E R349 st.data := by match_with using [R349] [hrsp, hr14] [hr, hal, h1, h2]
  have hld : ∀ o, o + 40 ≤ 1424 → E.load 0 (o + 32) 8 = word st.data.dmem (fa m o) := fun o ho => by
    rw [load_eq (r := 0) rfl hR.1 (by omega), r0_fa]
  have l976 : E.load 0 976 8 = BitVec.ofNat 64 0 := (hld 944 (by omega)).trans (len0 hL.len)
  have l968 : E.load 0 968 8 = PushKit.ptrAt st.data.dmem (fa m 928) := (hld 936 (by omega)).trans (ptr928 _)
  have h13 : E.regs .r13 = BitVec.ofNat 64 (nRs m) := hL.r13
  -- The word at 104, common to both leaves.
  have com : ∀ {S : SState} {st1 : MachineState}, Match E S st1.data → writesWithin S [(0, 136, 144)] = true →
      S.regions = [1424] → loadSym S.mem 0 136 8 = .load 0 968 8 →
      SameOutside st.data.dmem st1.data.dmem (FrB m 104 112) ∧
        M362 m st1.data.dmem (st.data.regs.get64 .rbp) ∧
        PushKit.ptrAt st1.data.dmem (fa m 928) = PushKit.ptrAt st.data.dmem (fa m 928) := by
    intro S st1 hm1 ww rg l136
    have hf : SameOutside st.data.dmem st1.data.dmem (FrB m 104 112) :=
      (frR hm1 hwf ww (r := 0) rfl (by decide)).mono fun q ⟨p, hp, a, b⟩ => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        subst hp
        dsimp only at a b
        exact ⟨win_some hpre (by omega) (by omega), by omega, by omega⟩
    have w104 : word st1.data.dmem (fa m 104) = PushKit.ptrAt st.data.dmem (fa m 928) := by
      rw [← r0_fa m 104, hm1.word hwf (r := 0) (sz' := 1424) (by rw [rg]; rfl) rfl (by omega), l136]
      exact l968
    refine ⟨hf, m362_of hpre hL hf (hm1.kept hwf) w104, ?_⟩
    unfold PushKit.ptrAt; rw [fa_add]; exact frB_word hpre hf (by omega) (by omega)
  ok_split wR349_ok with k0 di0 sp0 r80 r140 l0 ww0 rg0 k1 ax1 cx1 dx1 si1 di1 sp1 r81 r131 r141 r151 l1 ww1 rg1
  walk_open hp wR349 hwf hA.pc hm [] [] as st1 hm1 hc1 hpc1
  · have hn0 : nRs m = 0 := by
      have h := hc1.1
      simp only [SBool.eval, Sym.eval, andZ, h13, eqN, BitVec.toNat_ofNat, decide_eq_true_eq] at h
      rw [Nat.mod_eq_of_lt (by omega)] at h
      exact h
    obtain ⟨hf, hM, hP⟩ := com hm1 ww0 rg0 l0
    have hsp1 : rspOf st1.data = G m := (reg_of hm1 sp0).trans ((eval_ptr rfl 32).trans (r0_g m))
    have hbp : st1.data.regs.get64 .rbp = st.data.regs.get64 .rbp := reg_all hm1 k0 (q := .rbp) (by simp)
    have hB1 : Body K m st1 := body_lo hpre hB hf (fun q h => by
        obtain ⟨-, a, b⟩ := h; exact ⟨by omega, by omega⟩) (hm1.kept hwf) hm1.df hsp1
    refine .done _ (.inr ⟨hpc1, hB1, hs, (reg_all hm1 k0 (q := .rbx) (by simp)).trans hL.rbx, ?_,
      (reg_all hm1 k0 (q := .r12) (by simp)).trans hL.r12, by rw [hbp]; exact hM, ?_⟩)
    · rw [reg_of hm1 r80, hn0]; exact l976
    · intro t ht; rw [hn0] at ht; exact absurd ht (Nat.not_lt_zero _)
  · have hn0 : 0 < nRs m := by
      have h := hc1.1
      simp only [SBool.eval, Sym.eval, andZ, h13, eqN, BitVec.toNat_ofNat, decide_eq_false_iff_not] at h
      rw [Nat.mod_eq_of_lt (by omega)] at h
      omega
    obtain ⟨hf, hM, hP⟩ := com hm1 ww1 rg1 l1
    have hsp1 : rspOf st1.data = G m := (reg_of hm1 sp1).trans ((eval_ptr rfl 32).trans (r0_g m))
    have hbp : st1.data.regs.get64 .rbp = st.data.regs.get64 .rbp := reg_all hm1 k1 (q := .rbp) (by simp)
    have hB1 : Body K m st1 := body_lo hpre hB hf (fun q h => by
        obtain ⟨-, a, b⟩ := h; exact ⟨by omega, by omega⟩) (hm1.kept hwf) hm1.df hsp1
    refine .done _ (.inl ⟨hpc1, hB1, hs, hn0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by rw [hbp]; exact hM,
      ?_⟩)
    · rw [reg_of hm1 ax1]; exact (eval_ptr rfl 768).trans (r0_fa m 736)
    · rw [reg_of hm1 cx1]; exact (eval_ptr rfl 432).trans (r0_fa m 400)
    · rw [reg_of hm1 dx1, hP]
      show BinOp.apply .add .W64 (E.load 0 968 8) (BinOp.apply .shl .W64 (E.load 0 976 8) (BitVec.ofNat 64 6)) = _
      rw [l968, l976, shl6' (by decide)]
      simp only [BinOp.apply, low_W64, ext_W64]
    · rw [reg_of hm1 si1]; rfl
    · rw [reg_of hm1 di1, hP]; exact l968
    · rw [reg_of hm1 r81]; exact l976
    · exact (reg_all hm1 k1 (q := .rbx) (by simp)).trans hL.rbx
    · exact (reg_all hm1 k1 (q := .r12) (by simp)).trans hL.r12
    · rw [reg_of hm1 r131]
      show UnOp.apply .neg .W64 (E.regs .r13) = _
      rw [h13]
      simp only [UnOp.apply, low_W64, ext_W64]
      exact (BitVec.zero_sub _).symm
    · rw [reg_of hm1 r141]; exact (eval_ptr rfl 960).trans (r0_fa m 928)
    · rw [reg_of hm1 r151]
      show BinOp.apply .add .W64 (BitVec.ofNat 64 32) (E.regs .r15) = _
      rw [show E.regs .r15 = _ from hL.r15]
      simp only [BinOp.apply, low_W64, ext_W64]
      exact BitVec.add_comm _ _
    · intro t ht; exact absurd ht (Nat.not_lt_zero _)

end

end X86.Pilot.NodeAggRaw
