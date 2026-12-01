module

public import X86.Pilot.ReplayScGrow
public import X86.Code.F.Grow_one_24935e26

/-!
# `transcript::replay_sumcheck`: the capacity's test

From `P27`: the store's point (`St`) when the vector has room, else `grow_one` (`growPre'`, `growMem`) and then the
store's point.
-/

namespace X86.Pilot.ReplaySc

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.PushLoopKit
open X86.Pilot.ReplayScWalks X86.Code.F.Transcript_replay_sumcheck_d20929a6
open X86.Model.Sponge

@[expose] public section

def growL : Label := X86.Code.F.Grow_one_24935e26.sym

theorem err_prev {m : MachineData} {t : Nat} (h : (runRS m (t + 1)).err = false) : (runRS m t).err = false := by
  cases h' : (runRS m t).err with
  | false => rfl
  | true => rw [run_stop h' 1] at h; rw [h'] at h; exact h

variable [AllocModel] [XHostV]

/-- **At the store**: the vector with room, its length in R12, the challenge in RBX:RBP. -/
structure St (k : Nat) (m : MachineData) (t : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 35)
  hv : vOf m ≠ 0
  lt : t < rndOf m
  ok : (runRS m (t + 1)).err = false
  r15 : reg st.data .r15 = BitVec.ofNat 64 (rndOf m - t)
  chs : (runRS m (t + 1)).chs = (runRS m t).chs ++ [[reg st.data .rbx, reg st.data .rbp]]
  r12 : reg st.data .r12 = word st.data.dmem (vOf m + BitVec.ofNat 64 16)
  r13 : reg st.data .r13 = BitVec.ofNat 64 (c1Of m)
  r14 : reg st.data .r14 = vOf m
  rsp : rspOf st.data = B m + BitVec.ofNat 64 8
  words : WordsAt st.data.dmem (B m) (ws m)
  df : st.data.df = m.df
  mem : Mem m (runRS m (t + 1)).s (runRS m (t + 1)).off (runRS m t).chs st.data.dmem
  room : lenAt st.data.dmem (vOf m) < capAt st.data.dmem (vOf m)

/-- A walk's environment over the frame and the header. -/
abbrev E2 (m d : MachineData) (ret : BitVec 64) : Env :=
  Env.ofMachine d [(B m, 72), (vOf m, 24)] (fun _ => 0) ret

theorem hdr_map {m : MachineData} (hpre : Pre m) (hv : vOf m ≠ 0) {s : Sponge} {o : Nat}
    {chs : List (List (BitVec 64))} {d : DataMem} (hM : Mem m s o chs d) : Mapped d (vOf m) 24 :=
  fun i hi => hM.ko _ (hdr_ob hpre hv i hi) (hpre.vM hv i hi)

theorem bv_apart {m : MachineData} (hpre : Pre m) (hv : vOf m ≠ 0) : Apart (B m) 72 (vOf m) 24 := by
  obtain ⟨hB, hW, h0, w0⟩ := geo hpre
  exact (apart_in (hpre.vW hv) (c := B m) (k := 72) (by omega) (by omega)).symm

theorem E2_ok {m : MachineData} (hpre : Pre m) (hv : vOf m ≠ 0) {s : Sponge} {o : Nat}
    {chs : List (List (BitVec 64))} {st : MachineState} (h : Pt m s o chs st) (ret : BitVec 64) :
    (E2 m st.data ret).WF ∧ Match (E2 m st.data ret) SP st.data := by
  obtain ⟨hBm, hBn⟩ := B_ok hpre h.mem
  have hBv := bv_apart hpre hv
  have hrsp := h.rsp
  have hr14 := h.r14
  refine ⟨Env.wf_of ⟨⟨hBm, hBn⟩, ⟨hdr_map hpre hv h.mem, hpre.vN hv⟩, trivial⟩ (by simp [hBv]), ?_⟩
  match_with using [SP] [hrsp, hr14] []

omit [AllocModel] in
/-- The capacity's test. -/
theorem cap_test' {m d : MachineData} {ret : BitVec 64} (hvM : Mapped d.dmem (vOf m) 24) :
    (SBool.not (SBool.cmp .eq .W64 (.load 1 16 8) (.load 1 0 8))).eval (E2 m d ret) =
      !decide (lenAt d.dmem (vOf m) = capAt d.dmem (vOf m)) := by
  show (!(CmpOp.apply .eq .W64 ((E2 m d ret).load 1 16 8) ((E2 m d ret).load 1 0 8))) = _
  rw [load_eq (r := 1) rfl hvM (by decide), load_eq (r := 1) rfl hvM (by decide), BitVec.add_zero, eqN]
  rfl

/-- **The capacity's test**: the store's point, through `grow_one` when full. -/
theorem turnC {k : Nat} (hp : Placed code k) (hg : Spec (Labels.label growL) (GrowOne.PreNN 8 16) (GrowOne.Post 8 16))
    {m : MachineData} (hpre : Pre m) {t : Nat} {st : MachineState} (hA : P27 k m t st) :
    Eventually stepX (St k m t) st := by
  have hP := hA.pt
  have hv := hA.hv
  obtain ⟨hwf, hm⟩ := E2_ok hpre hv hP (Host.addrOf (k + 35)).toBitVec
  obtain ⟨hBm, hBn⟩ := B_ok hpre hP.mem
  have hvM := hdr_map hpre hv hP.mem
  ok_split wP_ok with sbx sbp s12 s13 ssp sks smem sbx1 sbp1 s121 s131 sdi1 ssp1 sks1 sret1 sww1 srg1
  have hct := cap_test' (ret := (Host.addrOf (k + 35)).toBitVec) hvM
  have hl12 : (E2 m st.data (Host.addrOf (k + 35)).toBitVec).load 1 16 8 =
      word st.data.dmem (vOf m + BitVec.ofNat 64 16) := load_eq (r := 1) rfl hvM (by decide)
  refine walk_then hp wP hwf (by walk_ret) hA.pc hm ⟨fun st' ⟨hm', hc', hpc'⟩ => .done _ ?_,
    fun st1 ⟨hm1, hc1, hpc1⟩ => ?_, trivial⟩
  · -- room
    have h1 := hc'.1
    dsimp only at h1
    rw [hct] at h1
    simp only [Bool.not_eq_true', decide_eq_false_iff_not] at h1
    have hd : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf smem
    have hbx : reg st'.data .rbx = reg st.data .rax := reg_of hm' sbx
    have hbp : reg st'.data .rbp = reg st.data .rdx := reg_of hm' sbp
    refine ⟨hpc', hv, hA.lt, hA.ok, (reg_all hm' sks (by simp)).trans hA.r15, by rw [hbx, hbp]; exact hA.chs,
      by rw [hd, show reg st'.data .r12 = _ from reg_of hm' s12]; exact hl12,
      (reg_of hm' s13).trans hP.r12, (reg_all hm' sks (by simp)).trans hP.r14,
      (reg_of hm' ssp).trans (eval_ptr rfl 8), by rw [hd]; exact hP.words, hm'.df.trans hP.df,
      by rw [hd]; exact hP.mem, by rw [hd]; have := (hP.mem.vec hv).vec.le; omega⟩
  · -- full: `grow_one`
    have h1 := hc1.1
    dsimp only at h1
    rw [hct] at h1
    simp only [Bool.not_eq_false', decide_eq_true_eq] at h1
    have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (B m) 8) := by
      have h := hm1.sameOutside_range hwf sww1 (r := 0) (sz := 72) (lo := 0) (hi := 8) rfl (hBn.mono (by decide))
        (by decide)
      simp only [BitVec.add_zero, Nat.sub_zero] at h
      exact h
    have hM1 := hP.mem.slot hpre hf1 (hm1.kept hwf)
    have hw1 := words_slot hpre hP.words hf1
    have hhdr : ∀ o, o + 8 ≤ 24 → word st1.data.dmem (vOf m + BitVec.ofNat 64 o) =
        word st.data.dmem (vOf m + BitVec.ofNat 64 o) := fun o ho => hf1.word fun i hi h => by
      have hq : InRange (vOf m) 24 (vOf m + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact inRange_add (hpre.vN hv) (by omega)
      exact apart_nin (bv_apart hpre hv) hBn (hpre.vN hv) hq (by decide) h
    have hlen1 : lenAt st1.data.dmem (vOf m) = lenAt st.data.dmem (vOf m) := by
      unfold lenAt; rw [hhdr 16 (by decide)]
    have hcap1 : capAt st1.data.dmem (vOf m) = capAt st.data.dmem (vOf m) := by
      unfold capAt
      have := hhdr 0 (by decide)
      rw [BitVec.add_zero] at this
      rw [this]
    have hdi : reg st1.data .rdi = vOf m := (reg_of hm1 sdi1).trans hP.r14
    have hsp1 : rspOf st1.data = B m := (reg_of hm1 ssp1).trans ((eval_ptr rfl 0).trans (BitVec.add_zero _))
    have hdf1 : st1.data.df = false := hm1.df.trans (hP.df.trans hpre.stk.df)
    have hfull : lenAt st1.data.dmem (vOf m) = capAt st1.data.dmem (vOf m) := by rw [hlen1, hcap1]; exact h1
    have hfit : ncap 16 (capAt st1.data.dmem (vOf m)) * 16 ≤ 2 ^ 63 - 8 := by
      have hl := hM1.len hv
      rw [run_len t (err_prev hA.ok)] at hl
      have := ncap16 (capAt st1.data.dmem (vOf m))
      have := hpre.fit hv
      have := hA.lt
      omega
    refine call_leaf hpc1 hg (growPre' hpre hv hM1 hdi hsp1 hfit hdf1) fun st2 hpc2 hsp2 hq => .done _ ?_
    obtain ⟨hM2, hlen2, hroom, hw2, hS⟩ := growMem hpre hv hM1 hw1 hdi hsp1 hfull hfit hq
    have hbx : reg st1.data .rbx = reg st.data .rax := reg_of hm1 sbx1
    have hbp : reg st1.data .rbp = reg st.data .rdx := reg_of hm1 sbp1
    refine ⟨hpc2, hv, hA.lt, hA.ok, (hS.1 .r15 rfl).trans ((reg_all hm1 sks1 (by simp)).trans hA.r15),
      by rw [hS.1 .rbx rfl, hS.1 .rbp rfl, hbx, hbp]; exact hA.chs, ?_, (hS.1 .r13 rfl).trans ((reg_of hm1 s131).trans
      hP.r12), (hS.1 .r14 rfl).trans ((reg_all hm1 sks1 (by simp)).trans hP.r14), by rw [hsp2, hsp1], hw2,
      hS.2.2.trans (hm1.df.trans hP.df), hM2, hroom⟩
    rw [hS.1 .r12 rfl]
    refine (reg_of hm1 s121).trans (hl12.trans ?_)
    rw [← hhdr 16 (by decide)]
    apply BitVec.eq_of_toNat_eq
    exact hlen2.symm

end

end X86.Pilot.ReplaySc
