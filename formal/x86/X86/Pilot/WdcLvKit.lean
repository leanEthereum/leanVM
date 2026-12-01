module

public import X86.Pilot.WdcSpec

/-!
# `derive_config` with the registry kept: the invariant, the entry, the table's read

`LvI m d`: every entry of the registry at a byte that was data memory at the entry is as it was. The function's
blocks are fresh (no byte of them data memory at the entry), so its `malloc`s, `grow_one`s and `free`s keep it, and its
walks write no registry byte. `PostLv` is `Post` with it. The steps are `WdcSpec`'s, each carrying it.
-/

namespace X86.Pilot.WdcLv

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Cfg X86.Code.F.Whir_derive_config_72b21fcd
open X86.Pilot.WdcWalks X86.Pilot.WdcModel X86.Pilot.WdcKit X86.Pilot.WdcEntryKit X86.Pilot.WdcKit2
open X86.Pilot.WdcAlloc X86.Pilot.WdcEntry X86.Pilot.WdcExit2
open X86.Pilot.WdcLoopKit (walkFr)

@[expose] public section

section
variable [AllocModel]

/-- Every entry of the registry at a byte of the entry's data memory, as at the entry. -/
def LvI (m : MachineData) (d : DataMem) : Prop := ∀ q, (m.dmem.get? q).isSome → live d q = live m.dmem q

theorem LvI.start (m : MachineData) : LvI m m.dmem := fun _ _ => rfl

theorem LvI.same {m : MachineData} {d d' : DataMem} (h : LvI m d) (hl : ∀ q, live d' q = live d q) : LvI m d' :=
  fun q hq => (hl q).trans (h q hq)

theorem LvI.add {m : MachineData} {d d' : DataMem} {p : BitVec 64} (h : LvI m d) (hp : m.dmem.get? p = none)
    (hl : ∀ q, q ≠ p → live d' q = live d q) : LvI m d' := fun q hq =>
  (hl q fun e => by rw [e, hp] at hq; exact absurd hq (by decide)).trans (h q hq)

/-- A block's first byte was not data memory at the entry. -/
theorem blk0 {m : MachineData} {d : DataMem} {p : BitVec 64} {c : Nat} (hb : Blk m d p c) (hc : 0 < c) :
    m.dmem.get? p = none := by
  have := hb.fr 0 (by omega)
  rwa [add_ofNat_zero] at this

/-- Through a `malloc(8)` whose block was not data memory. -/
theorem lv_malloc {m : MachineData} {d1 d2 : DataMem} {p : BitVec 64} (h : LvI m d1)
    (hk : Kept m.dmem d1) (hf : ∀ i < 8, d1.get? (p + BitVec.ofNat 64 i) = none)
    (hl : ∀ q, q ≠ p → live d2 q = live d1 q) : LvI m d2 :=
  h.add (none_of_kept hk (by have := hf 0 (by decide); rwa [add_ofNat_zero] at this)) hl

end

section
variable [AllocModel] [XHostV]

/-- `Post`, and every entry of the registry at a byte of the entry's data memory kept. -/
def PostLv (m m' : MachineData) : Prop := Post m m' ∧ LvI m m'.dmem

def RetLv (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ PostLv m st.data

theorem retLv {m : MachineData} {st : MachineState} (h : Ret m st) (hl : LvI m st.data.dmem) : RetLv m st :=
  ⟨h.1, h.2.1, h.2.2, hl⟩

/-- An `Err(WhirShape)` leaf keeps the registry. -/
theorem errLv {m : MachineData} (hpre : Pre m) {S : SState} {st : MachineState} (hm : Match (EE m) S st.data)
    (hwf : (EE m).WF) (hok : errOk S = true) : LvI m st.data.dmem := by
  unfold errOk at hok
  ok_split hok with hcs hsp h0 h8 hww hrg
  obtain ⟨fm, fn, fg⟩ := frame_ok hpre
  exact (LvI.start m).same (live_walk hm hwf hww (allOf2 (fg.mono (by decide) (Nat.le_refl _))
    (hpre.oG.mono (by decide) (Nat.le_refl _))))

/-- **The entry**, the registry kept. -/
theorem entryLv {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) :
    Eventually (stepX) (fun st => RetLv m st ∨ (AtT k m st ∧ LvI m st.data.dmem)) ⟨m, Host.addrOf k⟩ := by
  have tN := hpre.tNw
  have t0 : T.toNat ≠ 0 := fun h => hpre.t0 (BitVec.eq_of_toNat_eq h)
  unfold NoWrap at tN
  have hwf := EE_wf hpre
  have hm := EE_match hpre
  obtain ⟨fm, fn, fg⟩ := frame_ok hpre
  ok_split wE_ok with e0 e1 e3 sbx scx sax ssp s13 s14 skp ssv sww srg
  walk_keep hp wE hwf rfl hm as st1 hm1 hc1 hpc1
  · refine .done _ (.inl (retLv (errLeaf hpre hm1 hwf e0 hpc1 fun ⟨s1, s2, s3, s4⟩ => ?_) (errLv hpre hm1 hwf e0)))
    simp only [rOf, nOf, reg] at s1 s2 s3 s4
    cnd hc1
    omega_only [hc1, s1]
  · refine .done _ (.inl (retLv (errLeaf hpre hm1 hwf e0 hpc1 fun ⟨s1, s2, s3, s4⟩ => ?_) (errLv hpre hm1 hwf e0)))
    simp only [rOf, nOf, reg] at s1 s2 s3 s4
    cnd hc1
    omega_only [hc1, s3]
  · refine .done _ (.inl (retLv (errLeaf hpre hm1 hwf e0 hpc1 fun ⟨s1, s2, s3, s4⟩ => ?_) (errLv hpre hm1 hwf e0)))
    simp only [rOf, nOf, reg] at s1 s2 s3 s4
    cnd hc1
    omega_only [hc1, s2]
  · refine .done _ (.inl (retLv (errLeaf hpre hm1 hwf e1 hpc1 fun ⟨s1, s2, s3, s4⟩ => ?_) (errLv hpre hm1 hwf e1)))
    simp only [rOf, nOf, reg] at s1 s2 s3 s4
    have h := hc1.1
    simp only [SBool.eval, Sym.eval, Env.ofMachine_regs, lblT, andZ, row_eval _ _ s1 s2, eqN,
      decide_eq_true_eq] at h
    rw [toNat_add_ofNat _ _ (by omega), BitVec.toNat_ofNat, Nat.zero_mod] at h
    omega_only [h, t0]
  · have r0 := hc1.2.2.2.2.1
    have r4 := hc1.2.2.1
    have n16 := hc1.2.2.2.1
    have n30 := hc1.1
    cnd r0
    cnd r4
    cnd n16
    have s3 : 16 ≤ (m.regs.get64 .rsi).toNat := by omega_only [n16]
    simp only [SBool.eval, Sym.eval, Env.ofMachine_regs, c_n30 _ s3, decide_eq_true_eq] at n30
    refine .done _ (.inr ⟨leafT hpre hwf hm1 hpc1 ⟨?_, ?_, ?_, ?_⟩,
      (LvI.start m).same (live_walk hm1 hwf sww (allOf1 (fg.mono (by decide) (Nat.le_refl _))))⟩)
    all_goals simp only [rOf, nOf, reg]
    · omega_only [r0]
    · omega_only [r4]
    · exact s3
    · omega_only [n30]
  · refine .done _ (.inl (retLv (errLeaf hpre hm1 hwf e3 hpc1 fun ⟨s1, s2, s3, s4⟩ => ?_) (errLv hpre hm1 hwf e3)))
    simp only [rOf, nOf, reg] at s1 s2 s3 s4
    have h := hc1.1
    simp only [SBool.eval, Sym.eval, Env.ofMachine_regs, c_n30 _ s3, decide_eq_false_iff_not] at h
    omega_only [h, s4]

/-- **The table's read and the first `malloc`**, the registry kept. -/
theorem stepTLv {k : Nat} (hp : Placed code k) (hmal : Spec (Labels.label "malloc") MallocPre (NonNull MallocPost))
    {m : MachineData} (hpre : Pre m) {st : MachineState} (hT : AtT k m st) (hinv : LvI m st.data.dmem) :
    Eventually (stepX) (fun s => At44 k m s ∧ LvI m s.data.dmem) st := by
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
  have hl1 := live_walk hm1 hwf tww (allOf2 (fg.mono (by decide) (Nat.le_refl _))
    (fg.mono (by decide) (Nat.le_refl _)))
  refine call_leaf hpc1 hmal (baseAt hpre hk1 hdf1 hsp1) fun st2 hpc2 hsp2 hq => .done _ ?_
  obtain ⟨hbL, hfL, hfr, hlv, hsv⟩ := mallocBack hk1 hdi hq
  refine ⟨⟨hpc2, hsh, rsp_back hsp1 hsp2, (hsv.1 .rbx rfl).trans ((reg_all hm1 tkp (by simp)).trans hT.rbx),
    (hsv.1 .r13 rfl).trans ((reg_all hm1 tkp (by simp)).trans hT.r13),
    (hsv.1 .r14 rfl).trans ((reg_all hm1 tkp (by simp)).trans hT.r14),
    hcfA.call hsv hfr (mallocX hpre hk1 hsp1 hfL (offs_of [152, 160, 168, 176, 184, 192, 200, 72, 80] rfl rfl)), hbL,
    ((hT.fr.trans hfw).trans hfr).mono fun q hq => ?_⟩, lv_malloc (hinv.same hl1) hk1 hfL hlv⟩
  rcases hq with (hq | hq) | hq
  · exact hq
  · exact b_win hpre hq
  · exact mallocWr hpre hk1 hsp1 hfL hq

end

end

end X86.Pilot.WdcLv
