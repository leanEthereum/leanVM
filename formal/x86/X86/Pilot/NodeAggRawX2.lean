module

public import X86.Pilot.NodeAggRawX1
import all X86.Pilot.NodeAggWalksRaw
public meta import X86.Code.F.Node_aggregate_with
public meta import X86.Sym

/-!
# `Node::__aggregate_with`: the raw leanXMSS claims' vector reserved (273)

Walk `wR273` reads the vector's pointer and length (0) back: with no raw signer to 311, else the copy loop's head
(287, claim 0 next). `ResXOk`.
-/

namespace X86.Pilot.NodeAggRaw

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.ADCallees
open X86.Pilot.NodeAggModel X86.Pilot.NodeAggCallees X86.Pilot.NodeAggDefs X86.Pilot.NodeAggCuts
open X86.Pilot.NodeAggKit X86.Pilot.NodeAggStepDa X86.Pilot.NodeAggStepLists X86.Pilot.NodeAggSortEnd
open X86.Pilot.NodeAggWalks X86.Code.F.Node_aggregate_with

@[expose] public section

variable [XHost] [AllocModel] {F : Fns} {k K Kc D : Nat} {m : MachineData}

omit [XHost] [AllocModel] in
/-- The vector at 928's length word, 0. -/
theorem len0 {d : DataMem} (h : lenAt d (fa m 928) = 0) : word d (fa m 944) = 0 := by
  apply BitVec.eq_of_toNat_eq
  unfold lenAt at h
  rw [fa_add] at h
  exact h

omit [XHost] [AllocModel] in
theorem ptr928 (d : DataMem) : word d (fa m 936) = PushKit.ptrAt d (fa m 928) := by
  unfold PushKit.ptrAt; rw [fa_add]

/-- **The raw leanXMSS claims' vector reserved** (273): to 311 with no raw signer, else to 287. -/
theorem resXOk : ResXOk F k K Kc D := by
  intro hp hc m hpre st hA
  have hB := hA.bd
  have hs := hA.inv.1
  have hL := hA.inv.2
  obtain ⟨h1, h2, h3, hw, hg, hs', hr, h8⟩ := geo hpre
  have hnx := nrx_lt hpre
  have hR := r0_map hpre hB.ko
  have hal := hpre.al
  let E := Env.ofMachine st.data [(R0 m, 1424)] (fun _ => 0) (Host.addrOf (k + 287)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨hR, trivial⟩ (List.pairwise_singleton _ _)
  have hrsp : st.data.regs.get64 .rsp = R0 m + BitVec.ofNat 64 32 := hB.rsp.trans (r0_g m).symm
  have hr14 : st.data.regs.get64 .r14 = R0 m + BitVec.ofNat 64 960 := hL.r14.trans (r0_fa m 928).symm
  have hm : Match E R273 st.data := by match_with using [R273] [hrsp, hr14] [hr, hal, h1, h2]
  have hld : ∀ o, o + 40 ≤ 1424 → E.load 0 (o + 32) 8 = word st.data.dmem (fa m o) := fun o ho => by
    rw [load_eq (r := 0) rfl hR.1 (by omega), r0_fa]
  have l976 : E.load 0 976 8 = BitVec.ofNat 64 0 := (hld 944 (by omega)).trans (len0 hL.mem.len)
  have l968 : E.load 0 968 8 = PushKit.ptrAt st.data.dmem (fa m 928) := (hld 936 (by omega)).trans (ptr928 _)
  have l80 : E.load 0 80 8 = rsH m := (hld 48 (by omega)).trans (hL.mem.ws (48, rsH m) (by simp))
  have hbx : E.regs .rbx = BitVec.ofNat 64 (nRx m) := hL.rbx
  ok_split wR273_ok with k0 bx0 di0 bp0 sp0 r80 r140 m0 rg0 k1 ax1 bx1 cx1 dx1 si1 di1 bp1 sp1 r81 r141 r151 m1 rg1
  walk_open hp wR273 hwf hA.pc hm [] [] as st1 hm1 hc1 hpc1
  · have hn0 : nRx m = 0 := by
      have h := hc1.1
      simp only [SBool.eval, Sym.eval, andZ, hbx, eqN, BitVec.toNat_ofNat, decide_eq_true_eq] at h
      rw [Nat.mod_eq_of_lt (by omega)] at h
      exact h
    have hdm : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf m0
    have hsp1 : rspOf st1.data = G m := (reg_of hm1 sp0).trans ((eval_ptr rfl 32).trans (r0_g m))
    have hB1 : Body K m st1 := body_r0 hpre hB (lim := []) (fun q _ => by rw [hdm]) (by decide)
      (hm1.kept hwf) hm1.df hsp1
    refine .done _ (.inr ⟨hpc1, hB1, hs, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩)
    · rw [reg_of hm1 bx0]; show E.load 0 976 8 = _; rw [l976, hn0]
    · rw [reg_of hm1 bp0, hdm]; exact l968
    · rw [reg_of hm1 r80]; exact l80
    · exact (reg_all hm1 k0 (q := .r12) (by simp)).trans hL.r12
    · exact (reg_all hm1 k0 (q := .r13) (by simp)).trans hL.r13
    · rw [hdm]; exact hL.mem
    · intro t ht; rw [hn0] at ht; exact absurd ht (Nat.not_lt_zero _)
  · have hn0 : 0 < nRx m := by
      have h := hc1.1
      simp only [SBool.eval, Sym.eval, andZ, hbx, eqN, BitVec.toNat_ofNat,
        decide_eq_false_iff_not] at h
      rw [Nat.mod_eq_of_lt (by omega)] at h
      omega
    have hdm : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf m1
    have hsp1 : rspOf st1.data = G m := (reg_of hm1 sp1).trans ((eval_ptr rfl 32).trans (r0_g m))
    have hB1 : Body K m st1 := body_r0 hpre hB (lim := []) (fun q _ => by rw [hdm]) (by decide)
      (hm1.kept hwf) hm1.df hsp1
    refine .done _ (.inl ⟨hpc1, hB1, hs, hn0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩)
    · rw [reg_of hm1 ax1]; exact (eval_ptr rfl 768).trans (r0_fa m 736)
    · rw [reg_of hm1 cx1]; exact (eval_ptr rfl 432).trans (r0_fa m 400)
    · rw [reg_of hm1 dx1, hdm]
      show BinOp.apply .add .W64 (E.load 0 968 8) (BinOp.apply .shl .W64 (E.load 0 976 8) (BitVec.ofNat 64 6)) = _
      rw [l968, l976, shl6' (by decide)]
      simp only [BinOp.apply, low_W64, ext_W64]
    · rw [reg_of hm1 di1]
      show UnOp.apply .neg .W64 (E.regs .rbx) = _
      rw [hbx]
      simp only [UnOp.apply, low_W64, ext_W64]
      exact (BitVec.zero_sub _).symm
    · rw [reg_of hm1 si1]; rfl
    · rw [reg_of hm1 bx1]; exact l976
    · rw [reg_of hm1 bp1, hdm]; exact l968
    · rw [reg_of hm1 r81]; exact l80
    · exact (reg_all hm1 k1 (q := .r12) (by simp)).trans hL.r12
    · exact (reg_all hm1 k1 (q := .r13) (by simp)).trans hL.r13
    · rw [reg_of hm1 r151]
      show BinOp.apply .add .W64 (BitVec.ofNat 64 32) (E.regs .r15) = _
      rw [show E.regs .r15 = _ from hL.r15]
      simp only [BinOp.apply, low_W64, ext_W64]
      exact BitVec.add_comm _ _
    · rw [hdm]; exact hL.mem
    · intro t ht; exact absurd ht (Nat.not_lt_zero _)

end

end X86.Pilot.NodeAggRaw
