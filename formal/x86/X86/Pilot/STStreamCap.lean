module

public import X86.Pilot.STStreamGrown
public import X86.Code.F.Grow_one_8ca521be
public meta import X86.Code.F.Stream_8ace1ff9
public meta import X86.Sym

/-!
# `Hints::stream`: the capacity test

From directive 64 (`Z`): the store's point 70 (`St`), directly when the vector has room (`noGrow`), else through
`grow_one` (`afterGrow`) and the pointer's reload (`reload`).
-/

namespace X86.Pilot.STStream

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.STStreamWalks
  X86.Code.F.Stream_8ace1ff9

@[expose] public section

def growL : Label := X86.Code.F.Grow_one_8ca521be.sym

variable [AllocModel]

/-- `St0` over a machine with the same memory, DF, RSP and push registers. -/
theorem St0.same {m d d' : MachineData} {q : BitVec 64} (h : St0 m q d) (hd : d'.dmem = d.dmem)
    (hdf : d'.df = d.df) (hsp : rspOf d' = rspOf d)
    (hk : ∀ r ∈ [Reg64.rbx, .r15, .r14, .rbp, .r12], reg d' r = reg d r) : St0 m q d' := by
  obtain ⟨regs', st', dmem'⟩ := d'
  dsimp only at hd
  subst hd
  exact ⟨(hk _ (by simp)).trans h.rbx, (hk _ (by simp)).trans h.r15, (hk _ (by simp)).trans h.r14,
    (hk _ (by simp)).trans h.rbp, (hk _ (by simp)).trans h.r12, hsp.trans h.rsp, h.slot, h.vec, h.len, h.lt, h.xs,
    h.nb, h.ol, h.lv, h.qq, h.q1, h.bW, h.bq, h.words, hdf.trans h.df, h.ko, h.fr, h.none, h.qnz⟩

/-- The frame is data memory after the capacity test. -/
theorem frame_m {m : MachineData} (hpre : Pre m) {q : BitVec 64} {d : MachineData} (hS : St0 m q d) :
    Mapped d.dmem (B m) 72 := by
  obtain ⟨hB, hW, h0, -, -, -, -, -, -⟩ := geo hpre
  exact fun i hi => hS.ko _ (oldOut hpre (frame_ok hpre).2 (fun hc' => by
    have bW := hpre.bW hc'
    unfold Apart at bW ⊢
    omega_only [bW, hB, hW, h0]) i hi) ((frame_ok hpre).1 i hi)

/-- The header is data memory after the capacity test. -/
theorem hdr_m {m : MachineData} (hpre : Pre m) {q : BitVec 64} {d : MachineData} (hS : St0 m q d) :
    Mapped d.dmem (vOf m) 24 :=
  fun i hi => hS.ko _ (oldOut hpre hpre.vN (fun hc' => (hpre.vec.own hc').2.2.2.2.2) i hi) (hpre.vM i hi)

variable [XHostV]

/-- **The pointer's reload** after `grow_one`. -/
theorem reload {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {q : BitVec 64} {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + 69)) (hS : St0 m q st.data) :
    Eventually (stepX) (fun st' => st'.pc = Host.addrOf (k + 70) ∧ St m q st'.data) st := by
  obtain ⟨hB, hW, h0, w0, -, b0, vN, vW, vG⟩ := geo hpre
  have hBm := frame_m hpre hS
  have hvM := hdr_m hpre hS
  have hBn := (frame_ok hpre).2
  have hBn' := hBn
  unfold NoWrap at hBn'
  have bv : (B m).toNat + 72 ≤ (vOf m).toNat ∨ (vOf m).toNat + 24 ≤ (B m).toNat := by
    omega_only [vW, hB, hW, h0]
  have hrsp := hS.rsp
  have hbx := hS.rbx
  let E := Env.ofMachine st.data [(B m, 72), (vOf m, 24)] (fun _ => 0) 0
  have hwf : E.WF := by env_with [⟨hBm, hBn⟩, ⟨hvM, hpre.vN⟩] [bv, hBn', vN]
  have hm : Match E SG st.data := by match_with using [SG] [hrsp, hbx] []
  ok_split wP_ok with p13 pbx psp pk pmem
  refine walk_then hp wP hwf (by walk_ret) hpc hm ⟨fun st' ⟨hm', _, hpc'⟩ => .done _ ⟨hpc', ?_⟩, trivial⟩
  have hd := hm'.dmem_eq hwf pmem
  refine ⟨hS.same hd hm'.df ((reg_of hm' psp).trans ((eval_ptr rfl 8).trans hrsp.symm)) fun r hr => ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact (reg_of hm' pbx).trans ((ptr0 rfl).trans hbx.symm)
    all_goals exact reg_all hm' pk (by simp)
  · refine (reg_of hm' p13).trans ?_
    rw [hd]
    exact load_eq (r := 1) rfl hvM (by decide)

/-- **The capacity test**: the store's point, through `grow_one` when full. -/
theorem from64 {k : Nat} (hp : Placed code k)
    (hg : Spec (Labels.label growL) (GrowOne.PreNN 8 48) (GrowOne.Post 8 48)) {m : MachineData} (hpre : Pre m)
    {q : BitVec 64} {st : MachineState} (hpc : st.pc = Host.addrOf (k + 64)) (hZ : Z m q st.data) :
    Eventually (stepX) (fun st' => st'.pc = Host.addrOf (k + 70) ∧ St m q st'.data) st := by
  obtain ⟨hB, hW, h0, w0, -, b0, vN, vW, vG⟩ := geo hpre
  have hBm := (frame_ok hpre).1.of_kept hZ.kept
  have hBn := (frame_ok hpre).2
  have hvM := hpre.vM.of_kept hZ.kept
  have hBn' := hBn
  unfold NoWrap at hBn'
  have bv : (B m).toNat + 72 ≤ (vOf m).toNat ∨ (vOf m).toNat + 24 ≤ (B m).toNat := by
    omega_only [vW, hB, hW, h0]
  have hrsp := hZ.rsp
  have hbx := hZ.rbx
  let E := Env.ofMachine st.data [(B m, 72), (vOf m, 24)] (fun _ => 0) (Host.addrOf (k + 69)).toBitVec
  have hwf : E.WF := by env_with [⟨hBm, hBn⟩, ⟨hvM, hpre.vN⟩] [bv, hBn', vN]
  have hm : Match E SG st.data := by match_with using [SG] [hrsp, hbx] []
  ok_split wG_ok with g0bx g0sp g0k g0mem g1bx g1di g1sp g1k g1ra g1ww g1rg
  have hh := hdr_Z hpre hZ
  have hcap : E.load 1 0 8 = BitVec.ofNat 64 (capM m) := by
    rw [load_eq (r := 1) rfl hvM (by decide), BitVec.add_zero, word_congr fun i hi => hh i (by omega)]
    unfold capM capAt
    rw [ofNat_toNat]
  have hl8 := hpre.vec.capOk
  have hle := hpre.vec.le
  have hbp : st.data.regs.get64 .rbp = BitVec.ofNat 64 (lenM m) := hZ.rbp
  have ht : (SBool.not (SBool.cmp .eq .W64 (.reg .rbp) (.load 1 0 8))).eval E = !decide (lenM m = capM m) := by
    show (!(CmpOp.apply .eq .W64 (st.data.regs.get64 .rbp) (E.load 1 0 8))) = _
    rw [hbp, hcap, eqN, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold lenM capM at *; omega),
      Nat.mod_eq_of_lt (by unfold capM at *; omega)]
  refine walk_then hp wG hwf (by walk_ret) hpc hm ⟨fun st' ⟨hm', hc, hpc'⟩ => ?_,
    fun st' ⟨hm', hc, hpc'⟩ => ?_, trivial⟩
  · have hne : lenM m ≠ capM m := by
      have h := hc.1
      dsimp only at h
      rw [ht] at h
      simpa using h
    have hk : ∀ r ∈ [Reg64.rbp, .r12, .r13, .r14, .r15], reg st'.data r = reg st.data r := fun r hr =>
      reg_all hm' g0k hr
    exact .done _ ⟨hpc', noGrow hpre hZ (hm'.dmem_eq hwf g0mem) hm'.df ((reg_of hm' g0bx).trans (ptr0 rfl))
      ((hk .r15 (by simp)).trans hZ.r15) ((hk .r14 (by simp)).trans hZ.r14) ((hk .rbp (by simp)).trans hZ.rbp)
      ((hk .r12 (by simp)).trans hZ.r12) ((hk .r13 (by simp)).trans hZ.r13)
      ((reg_of hm' g0sp).trans (eval_ptr rfl 8)) hne⟩
  · have hfull : lenM m = capM m := by
      have h := hc.1
      dsimp only at h
      rw [ht] at h
      simpa using h
    have hf : SameOutside st.data.dmem st'.data.dmem (InRange (B m) 8) := by
      have h := hm'.sameOutside_range hwf g1ww (r := 0) (sz := 72) (lo := 0) (hi := 8) rfl (hBn.mono (by decide))
        (by decide)
      simp only [BitVec.add_zero, Nat.sub_zero] at h
      exact h
    have hk1 : Kept st.data.dmem st'.data.dmem := hm'.kept hwf
    have hsp1 : rspOf st'.data = B m := (reg_of hm' g1sp).trans (ptr0 rfl)
    have hdi : reg st'.data .rdi = vOf m := (reg_of hm' g1di).trans (ptr0 rfl)
    have hk : ∀ r ∈ [Reg64.rbp, .r12, .r13, .r14, .r15], reg st'.data r = reg st.data r := fun r hr =>
      reg_all hm' g1k hr
    exact call_leaf hpc' hg (growPre1 hpre hZ hf hk1 hm'.df hsp1 hdi hfull) fun st2 hpc2 hsp2 hq =>
      reload hp hpre hpc2 (afterGrow hpre hZ hf hk1 hm'.df hsp1 hdi ((reg_of hm' g1bx).trans (ptr0 rfl))
        ((hk .r15 (by simp)).trans hZ.r15) ((hk .r14 (by simp)).trans hZ.r14) ((hk .rbp (by simp)).trans hZ.rbp)
        ((hk .r12 (by simp)).trans hZ.r12) hfull hsp2 hq)

end

end X86.Pilot.STStream
