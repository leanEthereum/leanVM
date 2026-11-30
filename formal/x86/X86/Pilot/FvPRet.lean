module

public import X86.Pilot.FvPSteps
public import X86.Pilot.FvPRetWalks
public import X86.Spec.EnvKit
public import X86.Sym.ByteChain

/-!
# `leanvm_fv_prove`: the exit's steps

`retOk` (`FvPCuts.RetOk`): from the epilogue (1104) with the answer's word in RBX, the walk `wR` returns with the
contract's postcondition: RAX the word, the saves popped (`exit_saved`), the frame and data memory as `Body` keeps them.
`errOk` (`FvPCuts.ErrOk`): from the code table's load (1102) with the error's index in RAX, `wE` reaches the epilogue
with RBX the table's word, the error's code: the table's bytes from the image (`Loaded.bytesAt`), kept by `Body`'s
frame since the table is apart from every writable range (`ImgApart`).
-/

namespace X86.Pilot.FvPRet

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.ADCallees X86.Pilot.FvPModel
open X86.Pilot.FvPDefs X86.Pilot.FvPCuts X86.Pilot.FvPRetWalks
open X86.Code.F.Leanvm_fv_prove (code jumps)

@[expose] public section

/-! ## Frame arithmetic -/

theorem g_add (m : MachineData) (o : Nat) :
    G m + BitVec.ofNat 64 (19608 + o) = SA m + BitVec.ofNat 64 o := by
  unfold G SA
  apply BitVec.eq_of_toNat_eq
  have := (rspOf m).isLt
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

theorem g_top (m : MachineData) : G m + BitVec.ofNat 64 19664 = rspOf m + 8#64 := by
  unfold G
  apply BitVec.eq_of_toNat_eq
  have := (rspOf m).isLt
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

section
variable [XHost] [AllocModel]

/-- The frame from RSP to the return address's end: data memory, not wrapping. -/
theorem frame_ok {K Kn : Nat} {M : Ms} {m : MachineData} (hpre : Pre K Kn M m) {d : DataMem}
    (hk : Kept m.dmem d) : Mapped d (G m) 19664 ∧ NoWrap (G m) 19664 := by
  have hst := hpre.stk
  have hsp := hst.sp
  have hwn := hst.wNw
  have hK := hpre.kLo
  unfold frame at hK
  rw [NoWrap] at hwn
  have hW : (W K m).toNat = (rspOf m).toNat - (stack + K) := toNat_below hsp
  have hG : (G m).toNat = (rspOf m).toNat - 19656 := toNat_below (by omega)
  exact part_ok hst.wMap hst.wNw hk (by omega) (by omega)

/-! ## The epilogue -/

theorem retOk {M : Ms} {k K Kn Kc : Nat} : RetOk M k K Kn Kc := by
  intro hp _ m hpre st hA
  obtain ⟨hmap, hnw⟩ := frame_ok hpre hA.bd.kept
  let E := Env.ofMachine st.data [(G m, 19664)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨hmap, hnw⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E SR st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hA.bd.rsp.trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm, trivial⟩
      trivial trivial trivial
  ok_split wR_ok with hsp hpo hmem hrax
  refine walk_then hp wR hwf (by walk_ret) hA.pc hm ⟨fun st' ⟨hm', _, hpc'⟩ => .done _ ?_, trivial⟩
  have hd : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf hmem
  have hsv := hA.bd.saves
  have hw : ∀ (o : Nat) (r : BitVec 64), (o, r) ∈ svWs m →
      word st.data.dmem (G m + BitVec.ofNat 64 (19608 + o)) = r := fun o r hr => by
    rw [g_add m o]
    exact hsv _ hr
  refine ⟨exit_ret rfl hmap (by decide) (hw 48 _ (by simp [svWs])) hpc',
    exit_rsp hm' rfl hsp (g_top m), ⟨⟨(hm'.regs .rax _ hrax).trans hA.inv.1, fun out h => hd ▸ hA.inv.2 out h⟩,
      hd ▸ hA.bd.fr, exit_saved hm' rfl hmap hpo (fun p hp => ?_)
        (fun q hq hn => (hn (by cases q <;> simp_all [calleeSaved, pops])).elim), hd ▸ hA.bd.kept,
      hm'.df.trans hA.bd.df⟩⟩
  simp only [pops, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide, hw 0 _ (by simp [svWs])⟩
  · exact ⟨by decide, hw 8 _ (by simp [svWs])⟩
  · exact ⟨by decide, hw 16 _ (by simp [svWs])⟩
  · exact ⟨by decide, hw 24 _ (by simp [svWs])⟩
  · exact ⟨by decide, hw 32 _ (by simp [svWs])⟩
  · exact ⟨by decide, hw 40 _ (by simp [svWs])⟩

/-! ## The code table -/

/-- The table's address. -/
def swA : BitVec 64 := (Labels.label swL).toBitVec

/-- The table's bytes: `-4`, `-1`, `-2`, `-3` (`Err.code` at `Err.idx`). -/
def swBytes : List UInt8 :=
  [252, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255,
    254, 255, 255, 255, 255, 255, 255, 255, 253, 255, 255, 255, 255, 255, 255, 255]

omit [XHost] [AllocModel] in
theorem sw_find : ((X86.Code.image.find swL).map fun p => (usizes p.1, decide (p.2 + 32 ≤ 2 ^ 63))) =
    some (32, true) := by
  decide +kernel

/-- The table: its bytes, not wrapping, apart from the output, the window and the registry. -/
theorem sw_facts {K Kn : Nat} {M : Ms} {m : MachineData} (hpre : Pre K Kn M m) :
    BytesAt m.dmem swA swBytes ∧ NoWrap swA 32 ∧ Apart swA 32 (oP m) (oN m) ∧
      Apart swA 32 (W K m) (stack + K + 8) ∧ Apart swA 32 base size := by
  have hb : BytesAt m.dmem swA swBytes := Loaded.bytesAt hpre.image (by decide +kernel)
  have hf0 := sw_find
  cases hf : X86.Code.image.find swL with
  | none => rw [hf] at hf0; cases hf0
  | some p =>
    obtain ⟨ds, a⟩ := p
    rw [hf] at hf0
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, decide_eq_true_eq] at hf0
    obtain ⟨hu, ha⟩ := hf0
    have hl : Labels.label swL = Int64.ofNat a := DataTree.All.find hpre.atBinary hf
    have hn : swA.toNat = a := by
      unfold swA
      rw [hl, Int64.toBitVec_ofNat', BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hO := DataTree.All.find hpre.imgO hf
    have hW := DataTree.All.find hpre.imgW hf
    have hR := DataTree.All.find hpre.imgR hf
    simp only [hu] at hO hW hR
    exact ⟨hb, by unfold NoWrap; omega, hO, hW, hR⟩

omit [XHost] [AllocModel] in
/-- A word of bytes at `a`: their first eight, little-endian. -/
theorem word_of_bytesAt {d : DataMem} {a : BitVec 64} {bs : List UInt8} (h : BytesAt d a bs) (hl : 8 ≤ bs.length) :
    word d a = BitVec.ofNat 64 (Nat.ofBytes (bs.take 8)) := by
  rw [word_eq fun i hi => by rw [h i (by omega)]; rfl]
  congr 2
  refine List.ext_getElem (by simp; omega) fun i h1 _ => ?_
  simp only [List.length_map, List.length_range] at h1
  simp only [List.getElem_map, List.getElem_range, List.getElem_take]
  rw [h i (by omega)]
  rfl

omit [AllocModel] in
/-- The table's word at an error's index is the error's code. -/
theorem sw_word {d : DataMem} (h : BytesAt d swA swBytes) (e : Err) :
    word d (swA + BitVec.ofNat 64 (8 * e.idx)) = BitVec.ofInt 64 e.code := by
  rw [word_of_bytesAt (h.drop _) (by cases e <;> decide)]
  cases e <;> decide

theorem errOk {M : Ms} {k K Kn Kc : Nat} : ErrOk M k K Kn Kc := by
  intro hp _ m hpre e st hA
  obtain ⟨hans, hrax⟩ := hA.inv
  obtain ⟨hb, hnw, hO, hW, hR⟩ := sw_facts hpre
  have hoN := hpre.oNw
  have hwN := hpre.stk.wNw
  have hbs : BytesAt st.data.dmem swA swBytes := hb.of_sameOutside hA.bd.fr fun i hi => by
    have hi' : i < 32 := hi
    rintro (⟨r, hr, hin⟩ | hn)
    · simp only [wrL, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact Apart.notIn0 hO.symm hoN hnw (Nat.le_refl _) hi' hin
      · exact Apart.notIn0 hW.symm hwN hnw (by omega) hi' hin
      · exact Apart.notIn0 hR.symm base_nw hnw (Nat.le_refl _) hi' hin
    · rw [hb i hi] at hn
      cases hn
  have hmap : Mapped st.data.dmem swA 32 := Mapped.of_bytesAt hbs
  have hi : e.idx < 4 := by cases e <;> decide
  have hok := e_ok e.idx hi
  unfold eOkB at hok
  split at hok
  · rename_i lv hw
    let E := Env.ofMachine st.data [(swA, 32)] (fun _ => 0) 0
    have hwf : E.WF := Env.wf_of ⟨⟨hmap, hnw⟩, trivial⟩ (List.pairwise_singleton _ _)
    have hm : Match E (SE e.idx) st.data := match_ofMachine ⟨rfl, trivial⟩ ⟨hrax, trivial⟩
      ⟨Env.base_eq rfl, trivial⟩ trivial trivial
    have hlf : ∀ lf ∈ lv, lf.stop = .at 1104 ∧ lf.S.reg .rsp = some (.reg .rsp) ∧
        lf.S.reg .rbx = some (.load 0 (8 * e.idx) 8) ∧ lf.S.mem = [] := fun lf h => by
      have := List.all_eq_true.mp hok lf h
      simp only [eLeafOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at this
      exact ⟨this.1.1.1, this.1.1.2, this.1.2, this.2⟩
    refine walk_cases hp hw hwf (fun lf h => by rw [(hlf lf h).1]; trivial) hA.pc hm fun lf h st' hh => ?_
    obtain ⟨hst, hsp, hbx, hmem⟩ := hlf lf h
    obtain ⟨hm', _, hpc'⟩ := hh
    rw [hst] at hpc'
    have hd : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf hmem
    refine .done _ ⟨hpc', ⟨(hm'.regs .rsp _ hsp).trans hA.bd.rsp, hd ▸ hA.bd.saves, hm'.df.trans hA.bd.df,
      hd ▸ hA.bd.fr, hd ▸ hA.bd.kept⟩, ?_, fun out h => by rw [hans] at h; cases h⟩
    refine (hm'.regs .rbx _ hbx).trans ?_
    rw [hans]
    show E.load 0 (8 * e.idx) 8 = _
    rw [load_eq rfl hmap (by cases e <;> decide)]
    exact sw_word hbs e
  · cases hok

end

end

end X86.Pilot.FvPRet
