module

public import X86.Pilot.LayoutBuildColHead

/-!
# `cpu::layout::build`: a filled column's window (`colMid`)

`wK1` from `AtK c` (region 1 the column's window entry): the window's length is the height (`Checks.cols`, else the
trap), its pointer the first chunk; the tasks' loop's start (`AtIk 0`). `vecs_apart`: the tasks' buffers pairwise apart.
-/

namespace X86.Pilot.LayoutBuild

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.LayoutBuildKWalks X86.Cfg
open X86.Code.F.Layout_build (code jumps)

@[expose] public section

/-- Two tasks' buffers of a `Disj` list. -/
theorem vecs_apart {L : List (BitVec 64 × Nat)} {T : BitVec 64} {n : Nat} {vp : Nat → BitVec 64} {N w : Nat}
    (hd : Disj (L ++ (T, n) :: vecs vp N w)) {i i' : Nat} (hi : i < N) (hi' : i' < N) (hne : i ≠ i')
    (hw : w ≠ 0) : Apart (vp i) (16 * w) (vp i') (16 * w) := by
  have h1 := (List.pairwise_cons.mp (List.pairwise_append.mp hd).2.1).2
  unfold vecs at h1
  have hp := List.pairwise_iff_getElem.mp (List.pairwise_map.mp h1)
  rcases Nat.lt_or_gt_of_ne hne with hl | hl
  · have := hp i i' (by simp; omega) (by simp; omega) hl
    simp only [List.getElem_range] at this
    exact this (by omega) (by omega)
  · have := hp i' i (by simp; omega) (by simp; omega) hl
    simp only [List.getElem_range] at this
    exact (this (by omega) (by omega)).symm

/-- The tasks' vector apart from a task's buffer. -/
theorem vecs_apartT {L : List (BitVec 64 × Nat)} {T : BitVec 64} {n : Nat} {vp : Nat → BitVec 64} {N w : Nat}
    (hd : Disj (L ++ (T, n) :: vecs vp N w)) {i : Nat} (hi : i < N) (hn : n ≠ 0) (hw : w ≠ 0) :
    Apart T n (vp i) (16 * w) :=
  (List.pairwise_cons.mp (List.pairwise_append.mp hd).2.1).1 _ (mem_vecs hi) hn (by omega)

section
variable [AllocModel] [XHost]

/-- The windows' buffer: its bytes not data memory at the entry, apart from the frame. -/
theorem wp_frame {D : Nat} {TP : MachineData → Prop} {m : MachineData} (h : Pre D TP m) {V : Vals} {B : Bufs}
    {d : MachineData} (hb : Body D V m B d) :
    Mapped d.dmem B.Wp (16 * 158) ∧
      (B.Wp.toNat + 16 * 158 ≤ (B0 m).toNat ∨ (B0 m).toNat + 760 ≤ B.Wp.toNat) := by
  obtain ⟨b0m, -, -⟩ := reg0 h
  have nc := h.ck.nc
  have wO := hb.own' (p := B.Wp) (n := 16 * ncol m) (by simp [Bufs.list])
  obtain ⟨-, -, wm, wnw, -, wnone⟩ := wO.2 (by rw [nc]; decide)
  rw [nc] at wm wnw wnone
  have ap := fApart wnone wnw b0m (by decide) (by decide)
  unfold Apart at ap
  exact ⟨wm, ap⟩

/-- **The column's window**: `wK1` from `AtK c` to the tasks' loop. -/
theorem colMid {D k : Nat} {TP : MachineData → Prop} {V : Vals} (hp : Placed code k) {m : MachineData} {B : Bufs}
    {t : Nat} {Pd : BitVec 64} {pcap : Nat} {T : BitVec 64} {vp : Nat → BitVec 64} {c : Nat} {st : MachineState}
    (h : Pre D TP m) (hA : AtK D V k m B t Pd pcap T vp c st) :
    Eventually stepX (AtIk D V k m B t Pd pcap T vp c 0) st := by
  have hN := nums h
  obtain ⟨b0m, b0n, -⟩ := reg0 h
  have hT := hA.ts
  have hk0 := hT.bd.cf.kept
  have t6 := hT.t6
  have hc := hA.clt
  obtain ⟨tsum, etb, etw, sse, sew, tws, stw⟩ := lcol_fin ⟨t, t6⟩
  dsimp only at tsum etb etw sse sew tws stw
  have hl : lcol t c < twid t := by unfold lcol; split <;> omega
  have hg : tbase t + lcol t c < 158 := by omega
  obtain ⟨eg, w1, wnw⟩ := wpN h hT.bd (x := tbase t + lcol t c) hg
  obtain ⟨wm, wap⟩ := wp_frame h hT.bd
  have nb := b0n
  unfold NoWrap at nb
  have hwf : (Env.ofMachine st.data [(B0 m, 760), (went B t c, 16)] (fun _ => 0) 0).WF := by
    env_with [⟨b0m.of_kept hk0, b0n⟩, ⟨wm.shift (by omega), by unfold NoWrap; omega⟩]
      [eg, wap, nb, wnw, hg] using [went]
  have hrsp : st.data.regs.get64 .rsp = B0 m + BitVec.ofNat 64 8 := hA.rsp.trans (fB hN).symm
  have hrdx : st.data.regs.get64 .rdx = went B t c := hA.rdx
  have hm : Match (Env.ofMachine st.data [(B0 m, 760), (went B t c, 16)] (fun _ => 0) 0) SK1 st.data := by
    match_with using [SK1] [hrsp] []
    all_goals (show st.data.regs.get64 .rdx = _
               rw [hrdx, Env.base_eq (r := 1) rfl, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero])
  -- The window's words.
  have hwl := h.ck.cols t t6 (lcol t c) (by rw [← etw]; exact hl) (by unfold lcol; split <;> omega)
  rw [← etb] at hwl
  obtain ⟨wlen, wptrE⟩ := hT.bd.wins (tbase t + lcol t c) (by rw [h.ck.nc]; exact hg)
  have hht1 : 1 ≤ ht m t := Nat.one_le_two_pow
  have l8 : (Env.ofMachine st.data [(B0 m, 760), (went B t c, 16)] (fun _ => 0) 0).load 1 8 8 =
      BitVec.ofNat 64 (ht m t) := by
    rw [load_eq (r := 1) rfl (by unfold went; exact wm.shift (by omega)) (by decide), went, BitVec.add_assoc,
      ← BitVec.ofNat_add, wlen, hwl]
  have l0 : (Env.ofMachine st.data [(B0 m, 760), (went B t c, 16)] (fun _ => 0) 0).load 1 0 8 =
      chunkP m B t c 0 := by
    rw [load_eq (r := 1) rfl (by unfold went; exact wm.shift (by omega)) (by decide), BitVec.add_zero, went]
    unfold chunkP
    rw [Nat.mul_zero, BitVec.add_zero]
    unfold wptr
    exact wptrE (by rw [hwl]; omega)
  ok_split wK1_ok with a_k a_bp a_sp a_12 a_14 a_m a_rg
  walk_open hp wK1 hwf hA.pc hm [] [] as st1 hm1 hc1 hpc1
  · exfalso
    have c1 := hc1.1
    change (!CmpOp.apply .eq .W64 (st.data.regs.get64 .rbx) (Sym.eval _ (.load 1 8 8))) = true at c1
    rw [show (Sym.load 1 8 8).eval (Env.ofMachine st.data [(B0 m, 760), (went B t c, 16)] (fun _ => 0) 0) = _
      from l8, show st.data.regs.get64 .rbx = _ from hA.rbx] at c1
    simp [CmpOp.apply, low_W64] at c1
  have hd1 : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf a_m
  have hdf : st1.data.df = st.data.df := hm1.df
  have hk2 : Kept st.data.dmem st1.data.dmem := by rw [hd1]; exact Kept.refl _
  have l24 : (Env.ofMachine st.data [(B0 m, 760), (went B t c, 16)] (fun _ => 0) 0).load 0 24 8 =
      BitVec.ofNat 64 (nT m t) := by
    rw [load_eq (r := 0) rfl (b0m.of_kept hk0) (by decide), show 24 = 16 + 8 from rfl, ← f_b0]
    exact hT.fw (16, BitVec.ofNat 64 (nT m t)) (by simp [LK])
  refine .done _ ⟨hpc1, ?_, hc, (hm1.regs .rsp _ a_sp).trans ((eval_ptr rfl 8).trans (fB hN)), ?_,
    (hm1.regs .rbp _ a_bp).trans l0, ?_, ?_,
    TS.frame h hT ⟨by rw [hd1]; exact hT.bd.cf.words, by rw [hdf]; exact hT.bd.cf.df, by rw [hd1]; exact hk0⟩ hk2
      (fun a _ => by rw [hd1]) (by rw [hd1]; exact hT.fw) (by rw [hd1]; exact hT.ordAt), ?_⟩
  · unfold nT nChunks chunk
    omega
  · exact (keepR' hm1 a_k (show Reg64.rbx ∈ _ by simp)).trans (by rw [Nat.mul_zero, Nat.sub_zero]; exact hA.rbx)
  · exact (hm1.regs .r14 _ a_14).trans (by rw [Nat.mul_zero, BitVec.add_zero]; exact hA.r12)
  · exact (hm1.regs .r12 _ a_12).trans (by rw [Nat.sub_zero]; exact l24)
  · rw [hd1]
    intro i hi
    obtain ⟨h1, h2, h3, h4⟩ := hA.tasks i hi
    simp only [Nat.not_lt_zero, ↓reduceIte]
    exact ⟨h1, h2, h3, h4⟩

end

end

end X86.Pilot.LayoutBuild
