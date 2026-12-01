module

public import X86.Pilot.WdcLoopKit

/-!
# `derive_config`: the table's read and the first `malloc` (`folds`' block)
-/

namespace X86.Pilot.WdcAlloc

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Cfg X86.Code.F.Whir_derive_config_72b21fcd
open X86.Pilot.WdcWalks X86.Pilot.WdcModel X86.Pilot.WdcKit X86.Pilot.WdcEntryKit X86.Pilot.WdcKit2
open X86.Pilot.WdcLoopKit (walkFr)

@[expose] public section

section
variable [AllocModel] [XHostV]

/-- The words after the table's read: the pushes, the return address, `queries`. -/
def wsA (m : MachineData) : List (Nat × BitVec 64) := ws0 m ++ [(72, qp m), (80, ql m)]

/-- Back from the first `malloc` (directive 44): `folds`' block at RAX. -/
structure At44 (k : Nat) (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 44)
  sh : Shape m
  rsp : rspOf st.data = B m + BitVec.ofNat 64 16
  rbx : st.data.regs.get64 .rbx = outOf m
  r13 : st.data.regs.get64 .r13 = reg m .rdx
  r14 : st.data.regs.get64 .r14 = reg m .rsi
  cf : CallFrame m (B m) (wsA m) st.data
  blk : Blk m st.data.dmem (st.data.regs.get64 .rax) 1
  fr : SameOutside m.dmem st.data.dmem (Wr m)

/-- The table's entry, kept since the entry. -/
theorem tbl_keep {m : MachineData} (hpre : Pre m) {d : DataMem} (hf : SameOutside m.dmem d (Wr m)) {o : Nat}
    (ho : o + 8 ≤ 16) (hs : Shape m) :
    word d (ent m + BitVec.ofNat 64 o) = word m.dmem (ent m + BitVec.ofNat 64 o) := by
  obtain ⟨s1, s2, s3, s4⟩ := hs
  have tW := hpre.tW
  have tN := hpre.tNw
  have tG := hpre.tG
  have tO := hpre.tO
  have oN := hpre.oNw
  have b0 := base_nw (self := ‹AllocModel›)
  have wN := hpre.stk.wNw
  unfold Apart at tW tG tO
  unfold NoWrap at tN oN b0 wN
  unfold rOf at s1 s2
  unfold nOf at s3 s4
  have he : (ent m).toNat = T.toNat + (240 * (rOf m - 1) + 16 * (nOf m - 16)) := by
    unfold ent; rw [toNat_add_ofNat _ _ (by unfold rOf nOf; omega)]
  unfold rOf nOf at he
  refine hf.word fun i hi h => ?_
  have ha : (ent m + BitVec.ofNat 64 o + BitVec.ofNat 64 i).toNat = (ent m).toNat + o + i := by
    rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)]
  rcases h with h | h | h | h
  · rw [inRange_iff oN, ha] at h; omega_only [h, tO, he, s1, s2, s3, s4, hi, ho]
  · rw [inRange_iff b0, ha] at h; omega_only [h, tG, he, s1, s2, s3, s4, hi, ho]
  · rw [inRange_iff (by omega_only [wN]), ha] at h; omega_only [h, tW, he, s1, s2, s3, s4, hi, ho]
  · have := hpre.tMap ((ent m).toNat - T.toNat + o + i) (by omega)
    rw [show T + BitVec.ofNat 64 ((ent m).toNat - T.toNat + o + i) = ent m + BitVec.ofNat 64 o + BitVec.ofNat 64 i from
      BitVec.eq_of_toNat_eq (by rw [ha, toNat_add_ofNat _ _ (by omega)]; omega), h] at this
    exact absurd this (by decide)

/-- **The table's read and the first `malloc`**. -/
theorem stepT {k : Nat} (hp : Placed code k) (hmal : Spec (Labels.label "malloc") MallocPre (NonNull MallocPost))
    {m : MachineData} (hpre : Pre m) {st : MachineState} (hT : AtT k m st) :
    Eventually (stepX) (At44 k m) st := by
  obtain ⟨hB, hW, h0, h8, hal⟩ := geo hpre
  obtain ⟨fm, fn, fg⟩ := frame_ok hpre
  have hsh := hT.sh
  obtain ⟨s1, s2, s3, s4⟩ := hT.sh
  have hk := hT.cf.kept
  have tW := hpre.tW
  have tN := hpre.tNw
  unfold Apart at tW
  unfold NoWrap at tN
  simp only [rOf, nOf] at s1 s2 s3 s4
  have he : (ent m).toNat = T.toNat + (240 * (rOf m - 1) + 16 * (nOf m - 16)) := by
    unfold ent; rw [toNat_add_ofNat _ _ (by unfold rOf nOf; omega)]
  unfold rOf nOf at he
  obtain ⟨em, en⟩ := part_ok hpre.tMap hpre.tNw hk (b := ent m) (n := 16) (by omega) (by omega)
  let E := Env.ofMachine st.data [(B m, 208), (ent m, 16)] (fun _ => 0) (Host.addrOf (k + 44)).toBitVec
  have hwf : E.WF := by env_with [⟨fm.of_kept hk, fn⟩, ⟨em, en⟩] [hB, hW, h0, tW, he, s1, s2, s3, s4]
  have hsh4 : BinOp.apply .shl .W64 (BitVec.ofNat 64 (nOf m - 16)) (BitVec.ofNat 64 4) =
      BitVec.ofNat 64 (16 * (nOf m - 16)) := shl4 ⟨nOf m - 16, by unfold nOf; omega⟩
  have hra := hT.rax
  have hrc := hT.rcx
  have hrs := hT.rsp
  have hm : Match E WdcWalks.ST st.data := by
    match_with using [WdcWalks.ST] [hrs, hra, hrc, hsh4, ent] [hB, hal, tN, s1, s2, s3, s4]
    all_goals
      show BinOp.apply .add .W64 (st.data.regs.get64 .rax) (BinOp.apply .shl .W64 (st.data.regs.get64 .rcx)
        (BitVec.ofNat 64 4)) = _
      rw [Env.base_eq (b := ent m) (n := 16) rfl, show st.data.regs.get64 .rax = _ from hra,
        show st.data.regs.get64 .rcx = _ from hrc, hsh4, ofInt_natLit, add_ofNat_zero]
      unfold ent
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  ok_split wT_ok with tax tdx tdi tsp tkp tsv tra tww trg
  walk_keep hp wT hwf hT.pc hm as st1 hm1 hc1 hpc1
  have hk1 : Kept m.dmem st1.data.dmem := hk.trans (hm1.kept hwf)
  have hsp1 : rspOf st1.data = B m + BitVec.ofNat 64 8 := by reg_fast [] []
  have hdf1 : st1.data.df = m.df := hm1.df.trans hT.cf.df
  have hdi : (st1.data.regs.get64 .rdi).toNat = 8 := by rw [reg_of hm1 tdi]; rfl
  have hcf1 : CallFrame m (B m) (ws0 m) st1.data := CallFrame.walk1 hT.cf hm1 hwf tww (r := 0) rfl rfl rfl
  have hw := words_walk hm1 hwf (r := 0) (sz' := 208) (by rw [trg]; rfl) rfl tsv
  have e1 : (Sym.load 1 0 8).eval E = qp m := (load_eq rfl em (by decide)).trans (by
    rw [tbl_keep hpre hT.fr (o := 0) (by decide) hsh]; unfold qp; rw [add_ofNat_zero])
  have e2 : (Sym.load 1 8 8).eval E = ql m := (load_eq rfl em (by decide)).trans (by
    rw [tbl_keep hpre hT.fr (o := 8) (by decide) hsh]; rfl)
  have h72 : WordsAt st1.data.dmem (B m) [(72, qp m), (80, ql m)] := by
    rw [← e1, ← e2]
    exact hw
  have hcfA : CallFrame m (B m) (wsA m) st1.data := ⟨WordsAt.append hcf1.words h72, hcf1.df, hcf1.kept⟩
  have hfw : SameOutside st.data.dmem st1.data.dmem (InRange (B m) 200) := by
    refine walkFr hm1 hwf tww fun q hq b sz hb a h1 h2 => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> cases hb <;> simp -failIfUnchanged only at h1 h2 <;>
      exact (inRange_iff (by omega)).mpr ⟨by omega, by omega⟩
  refine call_leaf hpc1 hmal (baseAt hpre hk1 hdf1 hsp1) fun st2 hpc2 hsp2 hq => .done _ ?_
  obtain ⟨hbL, hfL, hfr, -, hsv⟩ := mallocBack hk1 hdi hq
  refine ⟨hpc2, hsh, rsp_back hsp1 hsp2, (hsv.1 .rbx rfl).trans ((reg_all hm1 tkp (by simp)).trans hT.rbx),
    (hsv.1 .r13 rfl).trans ((reg_all hm1 tkp (by simp)).trans hT.r13),
    (hsv.1 .r14 rfl).trans ((reg_all hm1 tkp (by simp)).trans hT.r14),
    hcfA.call hsv hfr (mallocX hpre hk1 hsp1 hfL (offs_of [152, 160, 168, 176, 184, 192, 200, 72, 80] rfl rfl)), hbL,
    ((hT.fr.trans hfw).trans hfr).mono fun q hq => ?_⟩
  rcases hq with (hq | hq) | hq
  · exact hq
  · exact b_win hpre hq
  · exact mallocWr hpre hk1 hsp1 hfL hq

end

end

end X86.Pilot.WdcAlloc
