module

public import X86.Pilot.WdcAlloc

/-!
# `derive_config`: `folds = vec![6]`, the second `malloc`, `log_inv_rates = vec![rate]`, to the loop's head
-/

namespace X86.Pilot.WdcAlloc2

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Cfg X86.Code.F.Whir_derive_config
open X86.Pilot.WdcWalks X86.Pilot.WdcModel X86.Pilot.WdcKit X86.Pilot.WdcEntryKit X86.Pilot.WdcKit2
open X86.Pilot.WdcAlloc
open X86.Pilot.WdcLoopKit (walkFr)

@[expose] public section

section
variable [AllocModel] [Host]

/-- The words after `folds`' header: `folds = vec![6]` at `pF`, `out`. -/
def wsF (m : MachineData) (pF : BitVec 64) : List (Nat × BitVec 64) :=
  wsA m ++ [(16, BitVec.ofNat 64 1), (24, pF), (32, BitVec.ofNat 64 1), (40, outOf m)]

/-- Back from the second `malloc` (directive 55): `folds` at `pF`, `log_inv_rates`' block at RAX. -/
structure At55 (k : Nat) (m : MachineData) (pF : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 55)
  sh : Shape m
  rsp : rspOf st.data = B m + BitVec.ofNat 64 16
  rbp : st.data.regs.get64 .rbp = BitVec.ofNat 64 1
  r13 : st.data.regs.get64 .r13 = reg m .rdx
  r14 : st.data.regs.get64 .r14 = reg m .rsi
  r15 : st.data.regs.get64 .r15 = pF
  cf : CallFrame m (B m) (wsF m pF) st.data
  bF : Blk m st.data.dmem pF 1
  vF : word st.data.dmem pF = BitVec.ofNat 64 6
  bL : Blk m st.data.dmem (st.data.regs.get64 .rax) 1
  ap : Apart pF 8 (st.data.regs.get64 .rax) 8
  fr : SameOutside m.dmem st.data.dmem (Wr m)

omit [Host] in
/-- A one-word block apart from the frame, its bytes in `Wr`. -/
theorem blkWr {m : MachineData} {d : DataMem} {p q : BitVec 64} (hb : Blk m d p 1) (h : InRange p 8 q) : Wr m q :=
  .inr (.inr (.inr (fresh_byte hb.fr h)))

/-- **`folds = vec![6]` and the second `malloc`**. -/
theorem stepA {k : Nat} (hp : Placed code k) (hmal : Spec (Labels.label "malloc") MallocPre (NonNull MallocPost))
    {m : MachineData} (hpre : Pre m) {st : MachineState} (hA : At44 k m st) :
    Eventually (step1 Host.exe) (fun st => ∃ pF, At55 k m pF st) st := by
  obtain ⟨hB, hW, h0, h8, hal⟩ := geo hpre
  obtain ⟨fm, fn, fg⟩ := frame_ok hpre
  have hk := hA.cf.kept
  have hb := hA.blk
  have bn := hb.nw
  unfold NoWrap at bn
  have aBF : Apart (st.data.regs.get64 .rax) (1 * 8) (B m) 208 := blk_out hb fm fn (by decide) (by decide)
  have aBF' := aBF
  unfold Apart at aBF'
  let E := Env.ofMachine st.data [(B m, 208), (st.data.regs.get64 .rax, 8)] (fun _ => 0)
    (Host.addrOf (k + 55)).toBitVec
  have hwf : E.WF := by env_with [⟨fm.of_kept hk, fn⟩, ⟨hb.map, hb.nw⟩] [hB, h0, h8, aBF', bn]
  have hrs : st.data.regs.get64 .rsp = B m + BitVec.ofNat 64 16 := hA.rsp
  have hm : Match E SM st.data := by match_with using [SM] [hrs] [hB, hal]
  walk_keep hp wA hwf hA.pc hm as st1 hm1 hc1 hpc1
  all_goals try (exfalso; cnd hc1; exact hb.nz (BitVec.eq_of_toNat_eq hc1))
  ok_split wA_ok with adi abp asp a15 akp asv a10 ara aww arg
  have hk1 : Kept m.dmem st1.data.dmem := hk.trans (hm1.kept hwf)
  have hsp1 : rspOf st1.data = B m + BitVec.ofNat 64 8 := by reg_fast [] []
  have hdf1 : st1.data.df = m.df := hm1.df.trans hA.cf.df
  have hdi : (st1.data.regs.get64 .rdi).toNat = 8 := by rw [reg_of hm1 adi]; rfl
  have hcf1 : CallFrame m (B m) (wsA m) st1.data :=
    CallFrame.walkA hA.cf hm1 hwf aww (r := 0) rfl rfl (allOf2 (.inl rfl) (.inr aBF))
  have hw : WordsAt st1.data.dmem (B m) [(16, BitVec.ofNat 64 1), (24, st.data.regs.get64 .rax),
      (32, BitVec.ofNat 64 1), (40, st.data.regs.get64 .rbx)] :=
    words_walk hm1 hwf (r := 0) (sz' := 208) (by rw [arg]; rfl) rfl asv
  rw [hA.rbx] at hw
  have h6 := hm1.word hwf (r := 1) (o := 0) (by rw [arg]; rfl) rfl (by decide)
  rw [a10, add_ofNat_zero] at h6
  have hl1 := live_walk hm1 hwf aww (allOf2 (fg.mono (by decide) (Nat.le_refl _)) hb.ag)
  have hbF1 : Blk m st1.data.dmem (st.data.regs.get64 .rax) 1 := blk_keep hb (hm1.kept hwf) (hl1 _)
  have hfw : SameOutside st.data.dmem st1.data.dmem
      (fun q => InRange (B m) 200 q ∨ InRange (st.data.regs.get64 .rax) 8 q) := by
    refine walkFr hm1 hwf aww fun q hq b sz hb a h1 h2 => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> cases hb <;> simp -failIfUnchanged only at h1 h2
    · exact .inl ((inRange_iff (by omega)).mpr ⟨by omega, by omega⟩)
    · exact .inr ((inRange_iff bn).mpr ⟨by omega, by omega⟩)
  have hcfF : CallFrame m (B m) (wsF m (st.data.regs.get64 .rax)) st1.data :=
    ⟨WordsAt.append hcf1.words hw, hcf1.df, hcf1.kept⟩
  have hr15 : st1.data.regs.get64 .r15 = st.data.regs.get64 .rax := reg_of hm1 a15
  have hrbp : st1.data.regs.get64 .rbp = BitVec.ofNat 64 1 := reg_of hm1 abp
  obtain ⟨wm, -, -⟩ := win_part hpre (b := win st1.data) (n := stack)
    (by obtain ⟨hw', hs⟩ := winAt hpre hsp1; omega) (by obtain ⟨hw', hs⟩ := winAt hpre hsp1; omega)
  refine call_leaf hpc1 hmal (baseAt hpre hk1 hdf1 hsp1) fun st2 hpc2 hsp2 hq => .done _ ⟨st.data.regs.get64 .rax, ?_⟩
  obtain ⟨hbL, hfL, hfr, hlv, hsv⟩ := mallocBack hk1 hdi hq
  have hX : ∀ i < 1 * 8, ¬(InRange base size (st.data.regs.get64 .rax + BitVec.ofNat 64 i) ∨
      InRange (win st1.data) stack (st.data.regs.get64 .rax + BitVec.ofNat 64 i)) := fun i hi h =>
    h.elim (not_inRange_of_apart hb.ag hb.nw base_nw hi) (notIn_mapped wm (hb.fr i hi))
  obtain ⟨hbF2, hap2, -⟩ := blk_malloc hbF1 (by decide) hfL hfr hX hlv
  refine ⟨hpc2, hA.sh, rsp_back hsp1 hsp2, (hsv.1 .rbp rfl).trans hrbp,
    (hsv.1 .r13 rfl).trans ((reg_all hm1 akp (by simp)).trans hA.r13),
    (hsv.1 .r14 rfl).trans ((reg_all hm1 akp (by simp)).trans hA.r14), (hsv.1 .r15 rfl).trans hr15,
    hcfF.call hsv hfr (mallocX hpre hk1 hsp1 hfL (offs_of [152, 160, 168, 176, 184, 192, 200, 72, 80, 16, 24, 32, 40]
      rfl rfl)), hbF2,
    (hfr.word fun i hi h => h.elim (notIn_fresh hfL (hbF1.map i hi)) (hX i hi)).trans h6, hbL, hap2,
    ((hA.fr.trans hfw).trans hfr).mono fun q hq => ?_⟩
  rcases hq with (hq | hq | hq) | hq
  · exact hq
  · exact b_win hpre hq
  · exact blkWr hb hq
  · exact mallocWr hpre hk1 hsp1 hfL hq

omit [AllocModel] in
/-- The words at the loop's head from `wsF`, the walk's, and the exit test. -/
theorem wsH {m d : MachineData} {pF pL : BitVec 64}
    (h1 : WordsAt d.dmem (B m) (wsF m pF))
    (h2 : WordsAt d.dmem (B m) [(48, BitVec.ofNat 64 1), (56, pL), (64, BitVec.ofNat 64 1), (88, nx m)]) :
    WordsAt d.dmem (B m) (ws m) ∧ WordsAt d.dmem (B m) (hdr 1 pF 1 1 pL 1) := by
  have h := WordsAt.append h1 h2
  constructor
  · intro p hp
    simp only [ws, ws0, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with (rfl | rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl)
    all_goals exact h _ (by simp [wsF, wsA, ws0])
  · intro p hp
    simp only [hdr, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact h _ (by simp [wsF, wsA, ws0])

/-- **`log_inv_rates = vec![rate]`, to the loop's head** with one of each. -/
theorem stepB {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {pF : BitVec 64} {st : MachineState}
    (hA : At55 k m pF st) : Eventually (step1 Host.exe) (AtH k m 1) st := by
  obtain ⟨hB, hW, h0, h8, hal⟩ := geo hpre
  obtain ⟨fm, fn, fg⟩ := frame_ok hpre
  have hk := hA.cf.kept
  have hb := hA.bL
  have bn := hb.nw
  unfold NoWrap at bn
  have aBF : Apart (st.data.regs.get64 .rax) (1 * 8) (B m) 208 := blk_out hb fm fn (by decide) (by decide)
  have aBF' := aBF
  unfold Apart at aBF'
  obtain ⟨s1, s2, s3, s4⟩ := hA.sh
  let E := Env.ofMachine st.data [(B m, 208), (st.data.regs.get64 .rax, 8)] (fun _ => 0) 0
  have hwf : E.WF := by env_with [⟨fm.of_kept hk, fn⟩, ⟨hb.map, hb.nw⟩] [hB, h0, h8, aBF', bn]
  have hrs : st.data.regs.get64 .rsp = B m + BitVec.ofNat 64 16 := hA.rsp
  have hm : Match E SM st.data := by match_with using [SM] [hrs] [hB, hal]
  walk_keep hp wB hwf hA.pc hm as st1 hm1 hc1 hpc1
  all_goals try (exfalso; cnd hc1; exact hb.nz (BitVec.eq_of_toNat_eq hc1))
  ok_split wB_ok with bax bsp b12 bkp bsv b0 bww brg
  have hl1 := live_walk hm1 hwf bww (allOf3 (fg.mono (by decide) (Nat.le_refl _)) (fg.mono (by decide)
    (Nat.le_refl _)) hb.ag)
  have hcf1 : CallFrame m (B m) (wsF m pF) st1.data :=
    CallFrame.walkA hA.cf hm1 hwf bww (r := 0) rfl rfl (allOf3 (.inl rfl) (.inl rfl) (.inr aBF))
  have h14 : st.data.regs.get64 .r14 = reg m .rsi := hA.r14
  have hnx : nxS.eval E = nx m := by
    simp only [nxS, Sym.eval]
    rw [show E.regs .r14 = reg m .rsi from h14, nx_eval _ s3 s4]
    rfl
  have hw : WordsAt st1.data.dmem (B m) [(48, st.data.regs.get64 .rbp), (56, st.data.regs.get64 .rax),
      (64, st.data.regs.get64 .rbp), (88, nxS.eval E)] :=
    words_walk hm1 hwf (r := 0) (sz' := 208) (by rw [brg]; rfl) rfl bsv
  rw [hA.rbp, hnx] at hw
  obtain ⟨hws, hhd⟩ := wsH hcf1.words hw
  have hvL := hm1.word hwf (r := 1) (o := 0) (by rw [brg]; rfl) rfl (by decide)
  rw [b0, add_ofNat_zero] at hvL
  have hfw : SameOutside st.data.dmem st1.data.dmem
      (fun q => InRange (B m) 200 q ∨ InRange (st.data.regs.get64 .rax) 8 q) := by
    refine walkFr hm1 hwf bww fun q hq b sz hb a h1 h2 => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> cases hb <;> simp -failIfUnchanged only at h1 h2
    · exact .inl ((inRange_iff (by omega)).mpr ⟨by omega, by omega⟩)
    · exact .inl ((inRange_iff (by omega)).mpr ⟨by omega, by omega⟩)
    · exact .inr ((inRange_iff bn).mpr ⟨by omega, by omega⟩)
  have aF : Apart pF (1 * 8) (B m) 208 := blk_out hA.bF fm fn (by decide) (by decide)
  have hX : ∀ i < 8, ¬(InRange (B m) 200 (pF + BitVec.ofNat 64 i) ∨
      InRange (st.data.regs.get64 .rax) 8 (pF + BitVec.ofNat 64 i)) := fun i hi h =>
    h.elim (not_inRange_of_apart (aF.mono (Nat.le_refl _) (by decide)) hA.bF.nw (fn.mono (by decide)) hi)
      (not_inRange_of_apart hA.ap hA.bF.nw hb.nw hi)
  have hvF : word st1.data.dmem pF = BitVec.ofNat 64 6 := (hfw.word hX).trans hA.vF
  have e0 : BitVec.ofNat 64 (rateAt (rOf m) 0) = reg m .rdx := by
    rw [show rateAt (rOf m) 0 = (reg m .rdx).toNat from Nat.add_zero _, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  refine .done _ ⟨hpc1, Nat.le_refl _, by unfold rounds; omega, ⟨1, pF, 1, st.data.regs.get64 .rax,
    ⟨hA.sh, ⟨hws, hcf1.df, hcf1.kept⟩, hhd, blk_keep hA.bF (hm1.kept hwf) (hl1 _), blk_keep hb (hm1.kept hwf) (hl1 _),
      hA.ap, Nat.le_refl _, Nat.le_refl _, by decide, by decide, fun i hi => ?_, fun i hi => ?_,
      (hA.fr.trans hfw).mono fun q hq => ?_⟩,
    (reg_all hm1 bkp (by simp)).trans hA.rbp, reg_of hm1 b12, (reg_all hm1 bkp (by simp)).trans hA.r15⟩,
    by reg_fast [] [], reg_of hm1 bax⟩
  · obtain rfl : i = 0 := by omega
    rw [Nat.mul_zero, add_ofNat_zero]
    exact hvF
  · obtain rfl : i = 0 := by omega
    rw [Nat.mul_zero, add_ofNat_zero, e0]
    exact hvL.trans hA.r13
  · rcases hq with hq | hq | hq
    · exact hq
    · exact b_win hpre hq
    · exact blkWr hb hq

end

end

end X86.Pilot.WdcAlloc2
