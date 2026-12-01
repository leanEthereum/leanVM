module

public import X86.Pilot.NC10RowTrace
public import X86.Pilot.NC10RowOpKit

/-!
# `New_call_10`'s row: one operand (`w170`)

`v[2 + n] = stacked_bytecode[(4 + n) prog.len + pc]` past its bounds check; after the last operand, the counts' bounds
from the switch tables (`NC10RowOpKit`), to the counts loop.
-/

namespace X86.Pilot.NC10RowOp

open X86.Sym X86.Alloc X86.AllocModel X86.Cfg X86.Code.F.New_call_f142c997 X86.Pilot.NC10Model X86.Pilot.NC10StageModel
open X86.Pilot.NC10Entry X86.Pilot.NC10StageKit X86.Pilot.NC10StageCols X86.Pilot.NC10RowModel X86.Pilot.NC10RowCuts
open X86.Pilot.NC10RowKit X86.Pilot.NC10RowPre X86.Pilot.NC10RowCall X86.Pilot.NC10RowHead X86.Pilot.NC10RowTab
open X86.Pilot.NC10RowLoopWalks X86.Pilot.NC10RowCnt X86.Pilot.NC10Stage2Kit X86.Pilot.NC10RowTrace
open X86.Pilot.NC10RowOpKit

@[expose] public section

/-- Adding `-8`. -/
theorem addNeg8 {x : Nat} (h1 : 8 ≤ x) :
    BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551608) (BitVec.ofNat 64 x) = BitVec.ofNat 64 (x - 8) := by
  obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le h1
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [Nat.add_sub_cancel_left, BitVec.ofNat_add, ← BitVec.add_assoc,
    show BitVec.ofNat 64 18446744073709551608 + BitVec.ofNat 64 8 = 0 by decide]
  exact BitVec.zero_add _

theorem addNeg8' {x : Nat} (h1 : 8 ≤ x) :
    BinOp.apply .add .W64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 18446744073709551608) = BitVec.ofNat 64 (x - 8) := by
  rw [← addNeg8 h1]
  simp only [BinOp.apply, low_W64, ext_W64]
  exact BitVec.add_comm _ _

variable [AllocModel] [XHostV]

/-- The operand's environment: `program`, the stacked bytecode's word, the slot (and two after), the counts' tables'
entries. -/
abbrev E170 (d m : MachineData) (p : BitVec 64) (i R n : Nat) : Env :=
  Env.ofMachine d [(G m, 392), (fw m 32, 128), (pw m 112 + BitVec.ofNat 64 (8 * ((4 + n) * plen m + pcOf m R)), 8),
    (vP m p i + BitVec.ofNat 64 (8 * (2 + n)), 24), (swA ".805" + BitVec.ofNat 64 (tabOf m), 1),
    (swA ".806" + BitVec.ofNat 64 (tabOf m), 1)] (fun _ => 0) 0

/-- The operand's environment is well formed. -/
theorem wf170 {k : Nat} {m : MachineData} (hpre : Pre m) (hb : BPc m) (hr : BPr m)
    {t j : Nat} {c p : BitVec 64} {i n : Nat} {st : MachineState} (h : At170 k rcv m t j c p i n st) :
    (E170 st.data m p i (rowOf t j i) n).WF := by
  have hF := h.fix
  have hR := h.lt
  have hn := h.nlt
  obtain ⟨g1, g2, g3⟩ := geoN hpre
  have heo : t + 1 ≤ eOf m := hF.hi
  have hk := h.cf.kept
  have hw := h.cf.words
  have htab := hr.tab
  have hW := hr.width
  obtain ⟨o1, o2, o3, o4, o5, o6, o7⟩ := op_cs _ htab
  obtain ⟨w2, w3⟩ := op2 _ htab
  have hi : i < 64 := by have := hF.ilt; have := sl_le hF.jlt; omega
  have hS := hF.stg
  have hc := stg_c hS hb.wPos
  have wg := win_ge
  have hK := hr.opnd _ hR n (by omega)
  have nK : (pw m 120).toNat < 2 ^ 64 := BitVec.isLt _
  have nL : plen m < 2 ^ 64 := BitVec.isLt _
  obtain ⟨de, dle, dN, dM⟩ := slots_nat hS hc hi (k0 := 2 + n) (n := 3) (by omega) (by omega)
  have rP := hr.prog
  have rK := hr.stk.sub' (o := 8 * ((4 + n) * plen m + pcOf m (rowOf t j i))) (w := 8) (by omega) (by omega)
  have r4 := hr.sw3.sub' (o := tabOf m) (w := 1) (by omega) (by omega)
  have r5 := hr.sw4.sub' (o := tabOf m) (w := 1) (by omega) (by omega)
  have eK := part_nat hr.stk.nw (o := 8 * ((4 + n) * plen m + pcOf m (rowOf t j i))) (by omega)
  have e4 := part_nat hr.sw3.nw (o := tabOf m) (by omega)
  have e5 := part_nat hr.sw4.nw (o := tabOf m) (by omega)
  have s0 := stg_apart hS hc hpre.fMap (by omega)
  have s1 := stg_apart hS hc hr.prog.map (by omega)
  have s2 := stg_apart hS hc hr.stk.map (by omega)
  have s4 := stg_apart hS hc hr.sw3.map (by omega)
  have s5 := stg_apart hS hc hr.sw4.map (by omega)
  have qab := hr.apart 10 11 (by decide) (by simp [objs])
  have qaf := hr.apart 10 15 (by decide) (by simp [objs])
  have qag := hr.apart 10 16 (by decide) (by simp [objs])
  have qbf := hr.apart 11 15 (by decide) (by simp [objs])
  have qbg := hr.apart 11 16 (by decide) (by simp [objs])
  have qfg := hr.apart 15 16 (by decide) (by simp [objs])
  simp only [objs, List.getElem_cons_succ, List.getElem_cons_zero, Apart] at qab qaf qag qbf qbg qfg
  unfold Apart at s0 s1 s2 s4 s5
  have hwf : (E170 st.data m p i (rowOf t j i) n).WF := by
    refine Env.wf_of ?_ ?_
    · simp only [Env.ofMachine_regions, Env.ofMachine_mem0, AllOf]
      exact ⟨⟨(frame_ok hpre).1.of_kept hk, (frame_ok hpre).2⟩, ⟨rP.map.of_kept hk, rP.nw⟩,
        ⟨rK.map.of_kept hk, rK.nw⟩, ⟨dM, by unfold NoWrap; omega⟩, ⟨r4.map.of_kept hk, r4.nw⟩,
        ⟨r5.map.of_kept hk, r5.nw⟩, trivial⟩
    have p01 : Apart (G m) 392 (fw m 32) 128 := g_apart hpre rP.win
    have p02 : Apart (G m) 392 (pw m 112 + BitVec.ofNat 64 (8 * ((4 + n) * plen m + pcOf m (rowOf t j i)))) 8 :=
      g_apart hpre rK.win
    have p03 : Apart (G m) 392 (vP m p i + BitVec.ofNat 64 (8 * (2 + n))) 24 :=
      ap_num rfl de (by omega_only [s0, g1, dle, wg])
    have p04 : Apart (G m) 392 (swA ".805" + BitVec.ofNat 64 (tabOf m)) 1 := g_apart hpre r4.win
    have p05 : Apart (G m) 392 (swA ".806" + BitVec.ofNat 64 (tabOf m)) 1 := g_apart hpre r5.win
    have p12 : Apart (fw m 32) 128 (pw m 112 + BitVec.ofNat 64 (8 * ((4 + n) * plen m + pcOf m (rowOf t j i)))) 8 :=
      ap_num rfl eK (by omega_only [qab, hK])
    have p13 : Apart (fw m 32) 128 (vP m p i + BitVec.ofNat 64 (8 * (2 + n))) 24 :=
      ap_num rfl de (by omega_only [s1, dle])
    have p14 : Apart (fw m 32) 128 (swA ".805" + BitVec.ofNat 64 (tabOf m)) 1 := ap_num rfl e4 (by omega_only [qaf,
        htab])
    have p15 : Apart (fw m 32) 128 (swA ".806" + BitVec.ofNat 64 (tabOf m)) 1 := ap_num rfl e5 (by omega_only [qag,
        htab])
    have p23 : Apart (pw m 112 + BitVec.ofNat 64 (8 * ((4 + n) * plen m + pcOf m (rowOf t j i)))) 8
      (vP m p i + BitVec.ofNat 64 (8 * (2 + n))) 24 := ap_num eK de (by omega_only [s2, dle, hK])
    have p24 : Apart (pw m 112 + BitVec.ofNat 64 (8 * ((4 + n) * plen m + pcOf m (rowOf t j i)))) 8
      (swA ".805" + BitVec.ofNat 64 (tabOf m)) 1 := ap_num eK e4 (by omega_only [qbf, hK, htab])
    have p25 : Apart (pw m 112 + BitVec.ofNat 64 (8 * ((4 + n) * plen m + pcOf m (rowOf t j i)))) 8
      (swA ".806" + BitVec.ofNat 64 (tabOf m)) 1 := ap_num eK e5 (by omega_only [qbg, hK, htab])
    have p34 : Apart (vP m p i + BitVec.ofNat 64 (8 * (2 + n))) 24 (swA ".805" + BitVec.ofNat 64 (tabOf m)) 1 :=
      ap_num de e4 (by omega_only [s4, dle, htab])
    have p35 : Apart (vP m p i + BitVec.ofNat 64 (8 * (2 + n))) 24 (swA ".806" + BitVec.ofNat 64 (tabOf m)) 1 :=
      ap_num de e5 (by omega_only [s5, dle, htab])
    have p45 : Apart (swA ".805" + BitVec.ofNat 64 (tabOf m)) 1 (swA ".806" + BitVec.ofNat 64 (tabOf m)) 1 :=
      ap_num e4 e5 (by omega_only [qfg, htab])
    simp only [Env.ofMachine_regions, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true, false_implies, implies_true]
    exact ⟨⟨p01, p02, p03, p04, p05⟩, ⟨p12, p13, p14, p15⟩, ⟨p23, p24, p25⟩, ⟨p34, p35⟩, p45⟩
  exact hwf

/-- The operand's walk's start state matches. -/
theorem m170 {k : Nat} {m : MachineData} (hpre : Pre m) (hb : BPc m) (hr : BPr m)
    (hbt : BPt m) {t j : Nat} {c p : BitVec 64} {i n : Nat} {st : MachineState} (h : At170 k rcv m t j c p i n st) :
    Match (E170 st.data m p i (rowOf t j i) n) S170 st.data := by
  have hF := h.fix
  have hR := h.lt
  have hn := h.nlt
  obtain ⟨g1, g2, g3⟩ := geoN hpre
  have heo : t + 1 ≤ eOf m := hF.hi
  have hk := h.cf.kept
  have hw := h.cf.words
  have htab := hr.tab
  have hW := hr.width
  obtain ⟨o1, o2, o3, o4, o5, o6, o7⟩ := op_cs _ htab
  obtain ⟨w2, w3⟩ := op2 _ htab
  have hi : i < 64 := by have := hF.ilt; have := sl_le hF.jlt; omega
  have hS := hF.stg
  have hc := stg_c hS hb.wPos
  have wg := win_ge
  have hK := hr.opnd _ hR n (by omega)
  have nK : (pw m 120).toNat < 2 ^ 64 := BitVec.isLt _
  have nL : plen m < 2 ^ 64 := BitVec.isLt _
  obtain ⟨de, dle, dN, dM⟩ := slots_nat hS hc hi (k0 := 2 + n) (n := 3) (by omega) (by omega)
  have rP := hr.prog
  have rK := hr.stk.sub' (o := 8 * ((4 + n) * plen m + pcOf m (rowOf t j i))) (w := 8) (by omega) (by omega)
  have r4 := hr.sw3.sub' (o := tabOf m) (w := 1) (by omega) (by omega)
  have r5 := hr.sw4.sub' (o := tabOf m) (w := 1) (by omega) (by omega)
  have eK := part_nat hr.stk.nw (o := 8 * ((4 + n) * plen m + pcOf m (rowOf t j i))) (by omega)
  have e4 := part_nat hr.sw3.nw (o := tabOf m) (by omega)
  have e5 := part_nat hr.sw4.nw (o := tabOf m) (by omega)
  have s0 := stg_apart hS hc hpre.fMap (by omega)
  have s1 := stg_apart hS hc hr.prog.map (by omega)
  have s2 := stg_apart hS hc hr.stk.map (by omega)
  have s4 := stg_apart hS hc hr.sw3.map (by omega)
  have s5 := stg_apart hS hc hr.sw4.map (by omega)
  have qab := hr.apart 10 11 (by decide) (by simp [objs])
  have qaf := hr.apart 10 15 (by decide) (by simp [objs])
  have qag := hr.apart 10 16 (by decide) (by simp [objs])
  have qbf := hr.apart 11 15 (by decide) (by simp [objs])
  have qbg := hr.apart 11 16 (by decide) (by simp [objs])
  have qfg := hr.apart 15 16 (by decide) (by simp [objs])
  simp only [objs, List.getElem_cons_succ, List.getElem_cons_zero, Apart] at qab qaf qag qbf qbg qfg
  unfold Apart at s0 s1 s2 s4 s5
  have fm : Mapped st.data.dmem (G m) 392 := (frame_ok hpre).1.of_kept hk
  have hbE : tabOf m < cntEndB.length := htab
  have hbS : tabOf m < cntStartB.length := htab
  have l116 : (E170 st.data m p i (rowOf t j i) n).load 1 16 8 = BitVec.ofNat 64 (plen m) := by
    rw [load_eq (r := 1) rfl (rP.map.of_kept hk) (by decide), rP.word hpre heo hF.frame (by decide)]
    exact wN _ _ _
  have l1112 : (E170 st.data m p i (rowOf t j i) n).load 1 112 8 = pw m 112 := by
    rw [load_eq (r := 1) rfl (rP.map.of_kept hk) (by decide), rP.word hpre heo hF.frame (by decide)]
    rfl
  have l1120 : (E170 st.data m p i (rowOf t j i) n).load 1 120 8 = BitVec.ofNat 64 (pw m 120).toNat := by
    rw [load_eq (r := 1) rfl (rP.map.of_kept hk) (by decide), rP.word hpre heo hF.frame (by decide)]
    exact wN _ _ _
  have l20 : (E170 st.data m p i (rowOf t j i) n).load 2 0 8 = opnd m (rowOf t j i) n := by
    rw [load_eq (r := 2) rfl (rK.map.of_kept hk) (by decide), rK.word hpre heo hF.frame (by decide),
      BitVec.add_zero]
    rfl
  have l4 : (E170 st.data m p i (rowOf t j i) n).load 4 0 1 = BitVec.ofNat 64 (tget cntEndT (tabOf m)) := by
    rw [load_eqN (r := 4) rfl (r4.map.of_kept hk) (by decide), r4.wordN hpre heo hF.frame (by decide),
      BitVec.add_zero, tbyte hbt.sw3 hbE, cntEndB_eq _ hbE]
  have l5 : (E170 st.data m p i (rowOf t j i) n).load 5 0 1 = BitVec.ofNat 64 (tget cntStartT (tabOf m)) := by
    rw [load_eqN (r := 5) rfl (r5.map.of_kept hk) (by decide), r5.wordN hpre heo hF.frame (by decide),
      BitVec.add_zero, tbyte hbt.sw4 hbS, cntStartB_eq _ hbS]
  have hr10 : st.data.regs.get64 .r10 = fw m 32 := h.r10
  have hrdi : st.data.regs.get64 .rdi = BitVec.ofNat 64 (pcOf m (rowOf t j i)) := h.rdi
  have hrdx : st.data.regs.get64 .rdx = BitVec.ofNat 64 (4 + n) := h.rdx
  have hr13 : st.data.regs.get64 .r13 = vP m p i := h.r13
  have hrcx : st.data.regs.get64 .rcx = BitVec.ofNat 64 (tabOf m) := h.rcx
  have hr14 : st.data.regs.get64 .r14 = BitVec.ofNat 64 (tget widthT (tabOf m)) := h.r14.trans (by rw [hW])
  have hrbp : st.data.regs.get64 .rbp = BitVec.ofNat 64 (tget rowLenT (tabOf m)) := h.rbp
  have hr15 : st.data.regs.get64 .r15 = BitVec.ofNat 64 (8 * (tget opEndT (tabOf m) - 2 - n)) := h.r15
  have hm : Match (E170 st.data m p i (rowOf t j i) n) S170 st.data := by
    match_with using [S170] [hF.rsp] [g2]
    · show BinOp.apply .add .W64 ((E170 st.data m p i (rowOf t j i) n).load 1 112 8) (BinOp.apply .mul .W64
        (BinOp.apply .add .W64 (st.data.regs.get64 .rdi) (BinOp.apply .mul .W64
          ((E170 st.data m p i (rowOf t j i) n).load 1 16 8) (st.data.regs.get64 .rdx))) (BitVec.ofNat 64 8)) =
        _ + BitVec.ofInt 64 0
      rw [l1112, hrdi, l116, hrdx, mulN, addN, mulN, BitVec.ofInt_ofNat, BitVec.add_zero, Env.base_eq (r := 2) rfl]
      simp only [BinOp.apply, low_W64, ext_W64]
      congr 2
      rw [Nat.mul_comm (plen m), Nat.add_comm (pcOf m _), Nat.mul_comm _ 8]
    · show BinOp.apply .add .W64 (st.data.regs.get64 .r13) (BinOp.apply .mul .W64 (st.data.regs.get64 .rdx)
        (BitVec.ofNat 64 8)) = _ + BitVec.ofInt 64 16
      rw [hr13, hrdx, mulN, BitVec.ofInt_ofNat, Env.base_eq (r := 3) rfl]
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [show (4 + n) * 8 = 8 * (2 + n) + 16 by omega, BitVec.ofNat_add, ← BitVec.add_assoc]
    · show BinOp.apply .add .W64 (st.data.regs.get64 .rcx) (Labels.label (swL ".805")).toBitVec =
        _ + BitVec.ofInt 64 0
      rw [hrcx, BitVec.ofInt_ofNat, BitVec.add_zero, Env.base_eq (r := 4) rfl]
      simp only [BinOp.apply, low_W64, ext_W64]
      exact BitVec.add_comm _ _
    · show BinOp.apply .add .W64 (st.data.regs.get64 .rcx) (Labels.label (swL ".806")).toBitVec =
        _ + BitVec.ofInt 64 0
      rw [hrcx, BitVec.ofInt_ofNat, BitVec.add_zero, Env.base_eq (r := 5) rfl]
      simp only [BinOp.apply, low_W64, ext_W64]
      exact BitVec.add_comm _ _
  exact hm

end

end X86.Pilot.NC10RowOp
