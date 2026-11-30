module

public import X86.Pilot.NC35TurnRingTFD
public import X86.Pilot.NC35TurnRingTWFA
import all X86.Pilot.NC35TurnRingTWF

/-!
# `Terms::project`'s pool task (`New_call_35`): the fold's turns

One outer turn of the fold (542 to 542, or 562 after the last, `turn`) by its decided walk (`fT_some`): output element
`i`'s two words, the `XOR` over the eight tables of the entry at column `j`'s byte `i`, stored at frame
`1696 + 16 i`. The loop (`fold`): from turn 0 to past the last.
-/

namespace X86.Pilot.NC35TurnRingTF

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_35 X86.Pilot.NC35Model X86.Pilot.NC35Body
open X86.Pilot.NC35Steps1 X86.Pilot.NC35Steps2 X86.Pilot.NC35BodyWalks X86.Pilot.NC35BodyKit X86.Pilot.NC35BodyPre2
open X86.Pilot.NC35TurnDefs X86.Pilot.NC35TurnKit X86.Pilot.NC35TurnRingTDefs X86.Pilot.NC35TurnRingTW
open X86.Pilot.NC35TurnRingTWF X86.Pilot.NC35TurnRingTWFA X86.Pilot.NC35TurnRingTFD
open X86.Pilot.NC35FinRingKit (InWin walk_win win_cover win_stk win_fr fwd_winP)

@[expose] public section

/-- A table index is below 4081. -/
theorem idx_lt [Labels] (E : Env) (o : Nat) : ((idxS o).eval E).toNat < 4081 := by
  rw [show (idxS o).eval E = BinOp.apply .shl .W32 (UnOp.apply (.zext .W8) .W32 (E.load 0 o 1))
    (BitVec.ofNat 64 4) from rfl, idx_val]
  omega

/-- A pointer at a frame offset `4800 + i`. -/
theorem ptr_i [Labels] {E : Env} {b : BitVec 64} {sz : Nat} (h : E.regions[0]? = some (b, sz)) (i : Nat) :
    (Sym.ptr 0 (4800 + (i : Int))).eval E = b + BitVec.ofNat 64 (4800 + i) := by
  rw [show (4800 + (i : Int)) = ((4800 + i : Nat) : Int) by omega]
  exact eval_ptr h _

variable [AllocModel] [XHost]

/-- The tables: mapped, apart from the frame. -/
theorem tblRegion {m : MachineData} (hpre : Pre m) (hP : BP m) {d : DataMem} (hk : Kept m.dmem d) {b : Nat}
    (hb : b < rgN m) :
    Mapped d (tbP m b) 32768 ∧ NoWrap (tbP m b) 32768 ∧ Apart (F m) 5920 (tbP m b) 32768 := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  obtain ⟨f0, f1, f2⟩ := geoF hpre
  obtain ⟨m1, n1⟩ := ro_map hP (o := .tbl b) hb hk
  have z1 := (hP.ro (.tbl b) hb).2.2.1
  dsimp only [oAt] at m1 n1 z1
  unfold Apart at z1
  exact ⟨m1, n1, by unfold Apart; omega_only [z1, f1, f2, g0, g1]⟩

/-- **A turn of the fold** (542 to 542 or 562). -/
theorem turn {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) (hP : BP m) {t h : Nat}
    {d0 : DataMem} {A : Alc} {b i : Nat} (st : MachineState) (hL : L542 k m t h d0 A b i st) :
    Eventually (stepX) (fun st' => L542 k m t h d0 A b (i + 1) st' ∨ L562 k m t h d0 A b st') st := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  obtain ⟨f0, f1, f2⟩ := geoF hpre
  have hG := hL.rg
  have hF := hG.fx
  have hD := hF.fd hL.r12
  have hB := hF.bd
  have hk := hB.cf.kept
  have hb := hG.lt
  have hi := hL.lt
  obtain ⟨hmF, hnF⟩ := mapF hpre hk
  obtain ⟨mT, nT, aT⟩ := tblRegion hpre hP hk hb
  let E := Env.ofMachine st.data [(F m, 5920), (tbP m b, 32768)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨hmF, hnF⟩, ⟨mT, nT⟩, trivial⟩ (List.pairwise_pair.mpr aT)
  have hrsp : st.data.regs.get64 .rsp = F m + BitVec.ofNat 64 32 := by rw [rsp_fold, hB.rsp, f32]
  have hal : (F m).toNat % 2 ^ 5 = 0 := by omega_only [f0, g2, g3]
  have hrcx : st.data.regs.get64 .rcx = (Sym.ptr 0 (4800 + (i : Int))).eval E := by
    rw [hL.rcx, ptr_i rfl, show 4800 + i = (4768 + i) + 32 by omega, f_g]
  have hrax : st.data.regs.get64 .rax = tbP m b + BitVec.ofNat 64 0 := by rw [BitVec.add_zero]; exact hL.rax
  have h0 : Match E ((init [5920, 32768] [(.rsp, .ptr 0 32), (.rcx, .ptr 0 (4800 + (i : Int))),
      (.rdx, .lit (16 * i)), (.rax, .ptr 1 0)]).withAlign 0 5) st.data := by
    match_with [hrsp, hrcx, hL.rdx, hrax] [hal]
  have hmB : ∀ n ≤ 8, Match E ((List.range n).foldl (fun S j => S.withBound (idxS (4800 + 64 * j + i)) 4081)
      ((init [5920, 32768] [(.rsp, .ptr 0 32), (.rcx, .ptr 0 (4800 + (i : Int))), (.rdx, .lit (16 * i)),
        (.rax, .ptr 1 0)]).withAlign 0 5)) st.data := by
    intro n hn
    induction n with
    | zero => exact h0
    | succ n ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      exact (ih (by omega)).withBound (idx_lt E _)
  have hm : Match E (S542 i) st.data := hmB 8 (Nat.le_refl _)
  obtain ⟨lf, hfe, hE⟩ := fT_some hi
  simp only [fLeaf, Bool.and_eq_true, beq_iff_eq] at hE
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hstop, hreg⟩, hsp1⟩, hax1⟩, hcx1⟩, hdx1⟩, hkp⟩, hw0⟩, hw1⟩, hww⟩ := hE
  refine walk_then hp hfe hwf ⟨by show Stop.RetOk E k lf.stop; rw [hstop]; trivial, trivial⟩ hL.pc hm
    ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  rw [hstop] at hpc1
  have hraw := frR hm1 hwf hww (r := 0) rfl rfl
  have hfW := walk_win hpre hraw (by
    simp only [List.all_cons, List.all_nil, Bool.and_true, decide_eq_true_eq]; omega_only [hi])
  have hfI : SameOutside st.data.dmem st1.data.dmem (InWin m [(1696 + 16 * i, 1712 + 16 * i)]) :=
    win_cover hfW fun w hw => by
      simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hw
      subst hw
      exact ⟨_, .head _, by omega_only [], by omega_only [], by omega_only [hi]⟩
  have hfB : SameOutside st.data.dmem st1.data.dmem (InWin m [(1696, 2720)]) :=
    win_cover hfI fun w hw => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      subst hw
      exact ⟨_, .head _, by omega_only [], by omega_only [hi], by omega_only []⟩
  have hkr : ∀ q ∈ [Reg64.rbx, .rbp, .r12, .r13, .r15], st1.data.regs.get64 q = st.data.regs.get64 q :=
    fun q hq => reg_all hm1 hkp hq
  have hD1 := fd_stk hpre hD hfB (fun q h => win_stk hpre h) _ (fun q h => win_fr h) (by decide +kernel)
    (by decide +kernel) (hm1.kept hwf) hm1.df ((reg_of hm1 hsp1).trans ((eval_ptr rfl 32).trans (f32 m)))
    ((hkr .rbp (by simp)).trans hB.rbp) ((hkr .r15 (by simp)).trans hB.r15) ((hkr .r12 (by simp)).trans hL.r12)
  have hrg : Rg m t h d0 A b st1 := ⟨Fd.fdR hD1, hb, (hkr .rbx (by simp)).trans hG.rbx,
    (fwd_winP hpre hfB (o := 96) (by decide) (by decide +kernel)).trans hG.w96,
    (fwd_winP hpre hfB (o := 128) (by decide) (by decide +kernel)).trans hG.w128,
    (fwd_winP hpre hfB (o := 176) (by decide) (by decide +kernel)).trans hG.w176⟩
  have hps := ps_stk hpre hB.k0 hB.heap hfB (fun q h => win_stk hpre h) hL.ps
  -- The column bytes and the tables as the walk reads them.
  have hcb : ∀ j < 8, (E.load 0 (4800 + 64 * j + i) 1).toNat = colByte (blk m t h) i j := fun j hj => by
    rw [load1, Env.base_eq rfl, show 4800 + 64 * j + i = (4768 + 64 * j + i) + 32 by omega, f_g]
    exact hL.col j hj i hi
  have htb : ∀ c < 2, ∀ j < 8, ∀ x < 256, E.load 1 (4096 * j + 8 * c + 16 * x) 8 =
      word m.dmem (tbP m b + BitVec.ofNat 64 (4096 * j + 16 * x + 8 * c)) := fun c hc j hj x hx => by
    rw [load_eq (r := 1) rfl mT (by omega_only [hc, hj, hx]), show 4096 * j + 8 * c + 16 * x =
      4096 * j + 16 * x + 8 * c by omega]
    exact ro_w hpre hP (o := .tbl b) hb hB (j := 4096 * j + 16 * x + 8 * c)
      (by dsimp only [oAt]; omega_only [hc, hj, hx])
  have hnew : ∀ c < 2, fwd m st1.data.dmem (1696 + 16 * i + 8 * c) =
      foldW m.dmem (tbP m b) (blk m t h) (2 * i + c) := fun c hc => by
    unfold fwd
    rw [← f_g, hm1.word hwf (r := 0) (sz := 5920) (by rw [hreg]; rfl) rfl (by omega_only [hc, hi]), foldW_eq _ _ _ hc,
      ← foldF_eval hcb (htb c hc) 8 (Nat.le_refl _)]
    obtain rfl | rfl : c = 0 ∨ c = 1 := by omega
    · rw [show 1696 + 16 * i + 8 * 0 + 32 = 1728 + 16 * i by omega, hw0]
    · rw [show 1696 + 16 * i + 8 * 1 + 32 = 1736 + 16 * i by omega, hw1]
  have hdone : ∀ i' < i + 1, ∀ c < 2, fwd m st1.data.dmem (1696 + 16 * i' + 8 * c) =
      foldW m.dmem (tbP m b) (blk m t h) (2 * i' + c) := fun i' hi' c hc => by
    rcases Nat.lt_or_ge i' i with a | a
    · refine (fwd_winP hpre hfI (by omega_only [a, hi, hc]) fun w hw => ?_).trans (hL.done i' a c hc)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      subst hw
      exact .inl (by omega_only [a, hc])
    · obtain rfl : i' = i := by omega_only [a, hi']
      exact hnew c hc
  by_cases h63 : i < 63
  · simp only [h63, ↓reduceIte] at hpc1
    refine .done _ (.inl ⟨hpc1, hrg, (hkr .r12 (by simp)).trans hL.r12, (hkr .r13 (by simp)).trans hL.r13, hL.nz,
      hL.untag, hps, fun j hj n hn => ?_, by omega_only [h63], ?_, ?_, reg_of hm1 hdx1, hdone⟩)
    · have hl : ∀ w ∈ [(1696, 2720)], w.2 ≤ 4768 := by decide
      rw [col_keep hpre hfB hl hj hn]
      exact hL.col j hj n hn
    · rw [reg_of hm1 hax1, show (Sym.ptr 1 0).eval E = E.base 1 + BitVec.ofInt 64 0 from rfl, Env.base_eq rfl,
        BitVec.ofInt_ofNat, BitVec.add_zero]
    · rw [reg_of hm1 hcx1, ptr_i rfl, show 4800 + (i + 1) = (4768 + (i + 1)) + 32 by omega, f_g]
  · simp only [h63, ↓reduceIte] at hpc1
    obtain rfl : i = 63 := by omega_only [h63, hi]
    exact .done _ (.inr ⟨hpc1, hrg, (hkr .r13 (by simp)).trans hL.r13, hL.nz, hL.untag, hps, hdone⟩)

/-- **The fold's loop** (542 at turn `i` to 562). -/
theorem fold {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) (hP : BP m) {t h : Nat}
    {d0 : DataMem} {A : Alc} {b : Nat} :
    ∀ n i, 64 - i = n → ∀ st, L542 k m t h d0 A b i st → Eventually (stepX) (L562 k m t h d0 A b) st := by
  intro n
  induction n with
  | zero => intro i hn st hL; have := hL.lt; omega
  | succ n ih =>
    intro i hn st hL
    refine X86.Eventually.bind (turn hp hpre hP st hL) fun st' h' => ?_
    rcases h' with h' | h'
    · exact ih (i + 1) (by omega) st' h'
    · exact .done _ h'

end

end X86.Pilot.NC35TurnRingTF
