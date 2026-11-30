module

public import X86.Pilot.ADChild1
import all X86.Pilot.ADWalks
public meta import X86.Code.F.Deferred_aggregate_deferred_claims
public meta import X86.Sym

/-!
# `aggregate_deferred_claims`'s children: the claims' heads

After the public input (98): the child is not the last's padding (`nc = 2 npi > 2 i`), its claims' end stored at 0,
the claims' loop at 110 (`L110 j`, claims `< j` absorbed, `step98`); a claim's point opened (`step110`, its length
`vars > 0`), the coordinates' loop at 118 (`L118 j t`, `t` coordinates absorbed).
-/

namespace X86.Pilot.ADChild

open X86 X86.Model X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ADModel X86.Pilot.ADCallees X86.Pilot.ADDefs X86.Pilot.ADCuts X86.Pilot.ADKit X86.Pilot.ADKit2
open X86.Pilot.ADCallPre X86.Pilot.ADEntry X86.Pilot.ADWalks X86.Code.F.Deferred_aggregate_deferred_claims
open X86.Pilot.SampleVecModel

@[expose] public section

theorem shl4 (i : Nat) : BinOp.apply .shl .W64 (BitVec.ofNat 64 i) (BitVec.ofNat 64 4) = BitVec.ofNat 64 (16 * i) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [show shiftCount Width.W64 (BitVec.ofNat 64 4) = 4 from rfl]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Width.bits]
  omega

/-- The child's first claim, `claims + 80 i`. -/
theorem clS_eval [Labels] (E : Env) {c : BitVec 64} {i : Nat} (h48 : E.load 0 48 8 = c)
    (h16 : E.load 0 16 8 = BitVec.ofNat 64 i) : clS.eval E = c + BitVec.ofNat 64 (80 * i) := by
  simp only [clS, Sym.eval, h48, h16]
  rw [mulN, addN, shl4, show 16 * (i + i * 4) = 80 * i by omega]
  simp only [BinOp.apply, low_W64, ext_W64]

/-- The child's claims' end, `claims + 80 i + 80`. -/
theorem endS_eval [Labels] (E : Env) {c : BitVec 64} {i : Nat} (h48 : E.load 0 48 8 = c)
    (h16 : E.load 0 16 8 = BitVec.ofNat 64 i) (h13 : E.regs .r13 = BitVec.ofNat 64 2) :
    endS.eval E = c + BitVec.ofNat 64 (80 * i + 80) := by
  have hc := clS_eval E h48 h16
  simp only [endS, Sym.eval] at hc ⊢
  rw [hc, h13, mulN, addN, trunc_eq (by decide), mulN]
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

section
variable [XHost] [AllocModel] {K Kc D : Nat} {m : MachineData}

/-- **The claims' loop** (110) at claim `j` of child `i`. -/
structure L110 (k K : Nat) (m : MachineData) (i j : Nat) (st : MachineState) : Prop extends CB K m i st where
  pc : st.pc = Host.addrOf (k + 110)
  lt2 : j < 2
  w8 : word st.data.dmem (fa m 8) = BitVec.ofNat 64 i
  w0 : word st.data.dmem (fa m 0) = cla m (2 * i + 2)
  rbx : st.data.regs.get64 .rbx = cla m (2 * i + j)
  r12 : st.data.regs.get64 .r12 = BitVec.ofNat 64 (2 + j * (vars m + 1))
  fs : FsAt m st.data.dmem (obsAll (f0 (inOf m))
    (cellsTo (inOf m) i ++ [(inOf m).pi i 0, (inOf m).pi i 1] ++ clTo (inOf m) i j))

/-- **To the claims** (98 to 110): the padding's branch refuted (`nc ≠ 2 i`), the claims' end stored at 0. -/
theorem step98 {k : Nat} (hp : Placed code k) (hpre : Pre K Kc m) {i : Nat} {st : MachineState}
    (hA : A98 k K m i st) : Eventually stepX (L110 k K m i 0) st := by
  obtain ⟨-, h4, hal, hw4⟩ := r0_nat hpre
  obtain ⟨-, -, h3, -, -, -, hr, -⟩ := geo hpre
  have hR := r0_map hpre hA.bd.ko
  let E := Env.ofMachine st.data [(R0 m, 1032)] (fun _ => 0) (Host.addrOf (k + 110)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨hR, trivial⟩ (List.pairwise_singleton _ _)
  have hrsp : rspOf st.data = R0 m + BitVec.ofNat 64 8 := hA.bd.rsp.trans (r0_8 m).symm
  have hr14 : st.data.regs.get64 .r14 = R0 m + BitVec.ofNat 64 496 := hA.r14.trans (r0_fa m rfl).symm
  have hm : Match E S98 st.data := by match_with using [S98] [hrsp, hr14] []
  have hnc : E.load 0 1016 8 = BitVec.ofNat 64 (nc m) := nc_load hpre hA.bd
  have hrbp := hA.rbp
  have hn64 := nc_lt m
  have hc2 := hpre.c2
  have hlt := hA.lt
  have hn32 := hpre.n32
  have h16 : E.load 0 16 8 = BitVec.ofNat 64 i := by
    rw [load_eq (r := 0) rfl hR.1 (by decide), r0_fa m (o := 8) rfl]
    exact hA.w8
  have h32 : E.load 0 32 8 = BitVec.ofNat 64 (npi m) := by
    rw [load_eq (r := 0) rfl hR.1 (by decide), r0_fa m (o := 24) rfl]
    exact hA.ws (24, BitVec.ofNat 64 (npi m)) (by simp only [List.mem_cons, true_or, or_true])
  ok_split w98_ok with k0 a0 sp0 r120 r140 mem0 rg0 k1 a1 sp1 r121 r141 mem1 rg1 k2 bx2 sp2 r122 r142 ww2 rg2
  ok_split w98_cl with cl2 end2
  walk_open hp w98 hwf hA.pc hm [hnc, hrbp, h16, h32] [hn64, hc2, hlt, hn32] as st1 hm1 hc1 hpc1
  have hk1 := hm1.kept hwf
  have hf1 : SameOutside st.data.dmem st1.data.dmem (InLim m [(0, 8, 16)]) := frR hm1 hwf ww2 (r := 0) rfl (by decide)
  have h48 : E.load 0 48 8 = clP m := by
    rw [load_eq (r := 0) rfl hR.1 (by decide), r0_fa m (o := 40) rfl]
    exact hA.ws (40, clP m) (by simp [wsT])
  refine .done _ ⟨cb_keep hpre hA.toCB hf1 (fun q h => ?_) hk1 hm1.df ?_ ?_, hpc1, by decide, ?_, ?_, ?_, ?_, ?_⟩
  · have := lim_cb h (by decide); exact ⟨by omega, by omega, by omega⟩
  · exact (reg_of hm1 sp2).trans ((eval_ptr rfl 8).trans (r0_8 m))
  · exact (reg_of hm1 r142).trans ((eval_ptr rfl 496).trans hr14.symm)
  · rw [← r0_fa m (o := 8) rfl, lim_word hf1 (by omega) (by decide) (by decide), r0_fa m rfl]
    exact hA.w8
  · rw [← r0_fa m (o := 0) rfl, hm1.word hwf (r := 0) (sz' := 1032) (by rw [rg2]; rfl) rfl (by decide), end2,
      endS_eval E h48 h16 hA.r13]
    show _ = clP m + BitVec.ofNat 64 (40 * (2 * i + 2))
    rw [show 40 * (2 * i + 2) = 80 * i + 80 by omega]
  · rw [reg_of hm1 cl2, clS_eval E h48 h16]
    show _ = clP m + BitVec.ofNat 64 (40 * (2 * i + 0))
    rw [show 40 * (2 * i + 0) = 80 * i by omega]
  · rw [reg_of hm1 r122, Nat.zero_mul, Nat.add_zero]
    rfl
  · have := fs_low hpre hA.fs hf1 fun q h => (lim_cb h (by decide)).2.1
    show FsAt m _ (obsAll _ (_ ++ []))
    rw [List.append_nil]
    exact this

/-- **The coordinates' loop** (118) at coordinate `t` of claim `j` of child `i`. -/
structure L118 (k K : Nat) (m : MachineData) (i j t : Nat) (st : MachineState) : Prop extends CB K m i st where
  pc : st.pc = Host.addrOf (k + 118)
  lt2 : j < 2
  tl : t < vars m
  w8 : word st.data.dmem (fa m 8) = BitVec.ofNat 64 i
  w0 : word st.data.dmem (fa m 0) = cla m (2 * i + 2)
  rbx : st.data.regs.get64 .rbx = cla m (2 * i + j)
  r12 : st.data.regs.get64 .r12 = BitVec.ofNat 64 (2 + j * (vars m + 1))
  rax : st.data.regs.get64 .rax = ptP m (2 * i + j) + BitVec.ofNat 64 (16 * t)
  rbp : st.data.regs.get64 .rbp = ptP m (2 * i + j) + BitVec.ofNat 64 (16 * vars m)
  r15 : st.data.regs.get64 .r15 = BitVec.ofNat 64 (vars m)
  fs : FsAt m st.data.dmem (obsAll (f0 (inOf m))
    (cellsTo (inOf m) i ++ [(inOf m).pi i 0, (inOf m).pi i 1] ++ clTo (inOf m) i j ++
      ((inOf m).pt (2 * i + j)).take t))

/-- Claim `c`. -/
theorem cl_part (hpre : Pre K Kc m) {st : MachineState} (hB : Body K m st) {c : Nat} (hc : c < nc m) :
    RoPart m st.data.dmem (cla m c) 40 := by
  have hr : (clP m, 40 * nc m) ∈ roL m := by simp [roL]
  have hN := (hpre.roMap _ hr).2
  unfold NoWrap at hN
  dsimp only at hN
  refine ro_part hpre hB hr ?_ ?_ (by decide) <;> dsimp only <;> unfold cla <;>
    rw [toNat_add_ofNat _ _ (by omega)] <;> omega

omit [XHost] [AllocModel] in
theorem word_toNat (x : BitVec 64) : x = BitVec.ofNat 64 x.toNat :=
  BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt x.isLt])

/-- **A claim's point opened** (110 to 118): its length `vars`, not zero. -/
theorem step110 {k : Nat} (hp : Placed code k) (hpre : Pre K Kc m) {i j : Nat} {st : MachineState}
    (hA : L110 k K m i j st) : Eventually stepX (L118 k K m i j 0) st := by
  obtain ⟨-, h4, hal, hw4⟩ := r0_nat hpre
  obtain ⟨-, -, h3, -, -, -, hr, -⟩ := geo hpre
  have hc : 2 * i + j < nc m := by have := hA.lt; have := hA.lt2; have := hpre.c2; omega
  have hR := r0_map hpre hA.bd.ko
  have hP := cl_part hpre hA.bd hc
  let E := Env.ofMachine st.data [(R0 m, 1032), (cla m (2 * i + j), 40)] (fun _ => 0)
    (Host.addrOf (k + 135)).toBitVec
  have hwf : E.WF := by env_with [hR, ⟨hP.map, hP.nw⟩] [hP.r0]
  have hrsp : rspOf st.data = R0 m + BitVec.ofNat 64 8 := hA.bd.rsp.trans (r0_8 m).symm
  have hr14 : st.data.regs.get64 .r14 = R0 m + BitVec.ofNat 64 496 := hA.r14.trans (r0_fa m rfl).symm
  have halias : (Sym.reg .rbx).eval E = E.base 1 + BitVec.ofInt 64 0 := hA.rbx.trans (ptr0 (env := E) (r := 1) rfl).symm
  have hm : Match E S110 st.data := by
    match_with using [S110] [hrsp, hr14] []
    all_goals exact halias
  have hl16 : E.load 1 16 8 = BitVec.ofNat 64 (vars m) := by
    rw [load_eq (r := 1) rfl hP.map (by decide), hP.word (o := 16) (by decide), word_toNat (word _ _)]
    exact congrArg (BitVec.ofNat 64) (hpre.ptLen _ hc)
  have hl8 : E.load 1 8 8 = ptP m (2 * i + j) := by
    rw [load_eq (r := 1) rfl hP.map (by decide), hP.word (o := 8) (by decide)]
    rfl
  have v17 := hpre.v17
  have v40 := hpre.v40
  ok_split w110_ok with k0 cx0 dx0 si0 di0 sp0 r130 r140 r150 m0 ww0 rg0 k1 ax1 bp1 sp1 r141 r151 mem1 rg1
  walk_open hp w110 hwf hA.pc hm [hl16, andZ] [v17, v40] as st1 hm1 hc1 hpc1
  have hd : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf mem1
  refine .done _ ⟨cb_keep hpre hA.toCB (X := fun _ => False) (fun q _ => by rw [hd]) (fun _ h => h.elim)
    (by rw [hd]; exact Kept.refl _) hm1.df ((reg_of hm1 sp1).trans ((eval_ptr rfl 8).trans (r0_8 m)))
    ((reg_of hm1 r141).trans ((eval_ptr rfl 496).trans hr14.symm)), hpc1, hA.lt2, by omega, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  · rw [hd]; exact hA.w8
  · rw [hd]; exact hA.w0
  · rw [reg_all hm1 k1 (by simp)]; exact hA.rbx
  · rw [reg_all hm1 k1 (by simp)]; exact hA.r12
  · rw [reg_of hm1 ax1, Nat.mul_zero, BitVec.add_zero]
    exact hl8
  · rw [reg_of hm1 bp1]
    show BinOp.apply .add .W64 (E.load 1 8 8) (BinOp.apply .shl .W64 (E.load 1 16 8) (BitVec.ofNat 64 4)) = _
    rw [hl8, hl16, shl4]
    simp only [BinOp.apply, low_W64, ext_W64]
  · rw [reg_of hm1 r151]; exact hl16
  · rw [hd, List.take_zero, List.append_nil]; exact hA.fs

end

end

end X86.Pilot.ADChild
