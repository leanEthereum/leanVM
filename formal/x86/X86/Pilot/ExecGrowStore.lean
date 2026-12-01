module

public import X86.Pilot.ExecGrowStoreMem
public meta import X86.Code.F.Grow_f4b3744c
public meta import X86.Sym

/-!
# `cpu::execute::Mem::grow`: the store

The walk `wS`: the page's descriptor to slot `L`, the length `L + 1`, then the loop's head again or the return.
-/

namespace X86.Pilot.ExecGrow

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.GrowKit
  X86.Pilot.ExecPages X86.Pilot.ExecGrowWalks X86.Code.F.Grow_f4b3744c

@[expose] public section

variable [AllocModel] [XHostV]

/-- The return after the store, the step from the head's memory `h`. -/
def Done (m : MachineData) (h : DataMem) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ (∀ q, calleeSaved q = true → reg st.data q = reg m q) ∧
    st.data.df = m.df ∧ Step m h st.data.dmem ∧ HdM m st.data.dmem ∧ lenAt h (MOf m) = idxOf m / 65536

/-- The loop's head again, the step from `h`. -/
def Again (m : MachineData) (h : DataMem) (st : MachineState) (k : Nat) : Prop :=
  st.pc = Host.addrOf (k + 13) ∧ Fx m st.data ∧
    reg st.data .r15 = BitVec.ofNat 64 (lenAt st.data.dmem (MOf m)) ∧
    lenAt st.data.dmem (MOf m) ≤ idxOf m / 65536 ∧ HdM m st.data.dmem ∧ Step m h st.data.dmem

/-- **The store**: the descriptor written, the head again or the return. -/
theorem store {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {h : DataMem} {p : BitVec 64}
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + 36)) (hS : St36 m h p st.data) :
    Eventually (stepX) (fun st' => Done m h st' ∨ Again m h st' k) st := by
  obtain ⟨hF0, hW, h0, w0, mN, mW, wG, mG, b0, al, fw⟩ := geo hpre
  have hh := hS.hh
  obtain ⟨c0, pN, room, cap, am⟩ := stN hS
  have hwN : NoWrap (W 296 m) (stack + 304) := by unfold NoWrap; exec_omega
  have hFm : Mapped st.data.dmem (F m) 96 := mapped_sub hS.wM hwN (by omega) (by exec_omega)
  have hFn : NoWrap (F m) 96 := by unfold NoWrap; exec_omega
  have hMm : Mapped st.data.dmem (MOf m) 24 := hS.mM.mono (by decide)
  have hlt := hS.lt
  have hidx := hpre.idx
  obtain ⟨-, -, o3, -, -, -⟩ := hS.vec.own c0
  have hsM : Mapped st.data.dmem (ptrAt st.data.dmem (MOf m) + BitVec.ofNat 64 (24 * lenAt h (MOf m))) 24 :=
    mapped_sub o3 pN (by rw [toNat_add_ofNat _ _ (by omega)]; omega) (by rw [toNat_add_ofNat _ _ (by omega)]; omega)
  have hsv : (ptrAt st.data.dmem (MOf m) + BitVec.ofNat 64 (24 * lenAt h (MOf m))).toNat =
      (ptrAt st.data.dmem (MOf m)).toNat + 24 * lenAt h (MOf m) := toNat_add_ofNat _ _ (by omega)
  have aW := hS.aW
  unfold Apart at aW
  have hFM : Apart (F m) 96 (MOf m) 24 := by unfold Apart; exec_omega
  have hFS : Apart (F m) 96 (ptrAt st.data.dmem (MOf m) + BitVec.ofNat 64 (24 * lenAt h (MOf m))) 24 := by
    unfold Apart; rw [hsv]; exec_omega
  have hMS : Apart (MOf m) 24 (ptrAt st.data.dmem (MOf m) + BitVec.ofNat 64 (24 * lenAt h (MOf m))) 24 := by
    unfold Apart; rw [hsv]; omega
  have hrsp := hS.fx.rsp
  have hr14 : reg st.data .r14 = MOf m := hS.fx.r14
  have hr15 : st.data.regs.get64 .r15 = BitVec.ofNat 64 (lenAt h (MOf m)) := hS.r15
  let E := Env.ofMachine st.data [(F m, 96), (MOf m, 24),
    (ptrAt st.data.dmem (MOf m) + BitVec.ofNat 64 (24 * lenAt h (MOf m)), 24)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨hFm, hFn⟩, ⟨hMm, hpre.mN.mono (n' := 24) (by decide)⟩,
    ⟨hsM, by unfold NoWrap; rw [hsv]; omega⟩, trivial⟩ (by simp [E, hFM, hFS, hMS])
  have hptr : E.load 1 8 8 = ptrAt st.data.dmem (MOf m) := load_eq (r := 1) rfl hMm (by decide)
  have hm : Match E SS st.data := by match_auto using [SS, slotS] [hrsp, hr14, hptr, hr15]
  ok_split wS_ok with hk0 hsp0 h150 hl0 hs80 hs00 hs160 hww0 hr0 hk1 hsp1 hpop1 hl1 hs81 hs01 hs161 hww1 hr1
  have hl16 : E.load 0 16 8 = BitVec.ofNat 64 65536 := by
    rw [load_eq (r := 0) rfl hFm (by decide)]; exact hS.loc (16, _) (by simp)
  have hl24 : E.load 0 24 8 = p := by rw [load_eq (r := 0) rfl hFm (by decide)]; exact hS.loc (24, p) (by simp)
  have hl32 : E.load 0 32 8 = BitVec.ofNat 64 65536 := by
    rw [load_eq (r := 0) rfl hFm (by decide)]; exact hS.loc (32, _) (by simp)
  have hL1 : BinOp.apply .add .W64 (BitVec.ofNat 64 (lenAt h (MOf m))) (BitVec.ofNat 64 1) =
      BitVec.ofNat 64 (lenAt h (MOf m) + 1) := by
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.ofNat_add]
  -- the store's memory, either side
  have key : ∀ {S : SState} {d : MachineData}, Match E S d → S.regions = [96, 24, 24] →
      writesWithin S [(1, 16, 24), (2, 0, 24)] = true → loadSym S.mem 1 16 8 = .bin .add .W64 (.reg .r15) (.lit 1) →
      loadSym S.mem 2 0 8 = .load 0 16 8 → loadSym S.mem 2 8 8 = .load 0 24 8 → loadSym S.mem 2 16 8 = .load 0 32 8 →
      StoreAt m h p st.data d.dmem := fun {S d} hm' hr hww hl hs0 hs8 hs16 => by
    have hW8 : ∀ r b o, (r = 1 ∧ b = MOf m ∨ r = 2 ∧
        b = ptrAt st.data.dmem (MOf m) + BitVec.ofNat 64 (24 * lenAt h (MOf m))) → o + 8 ≤ 24 →
        word d.dmem (b + BitVec.ofNat 64 o) = (loadSym S.mem r o 8).eval E := fun r b o hrb ho => by
      rcases hrb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hm'.word hwf (r := 1) (sz := 24) (by rw [hr]; rfl) rfl ho
      · exact hm'.word hwf (r := 2) (sz := 24) (by rw [hr]; rfl) rfl ho
    refine ⟨hS, hm'.kept hwf, (hm'.sameOutside_within hwf hww).mono fun a ⟨q, hq, b, sz, hb, h1, h2⟩ => ?_, ?_,
      ?_, ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · simp only [E, Env.ofMachine_regions, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
          Prod.mk.injEq] at hb
        obtain ⟨rfl, -⟩ := hb
        refine .inl ?_
        rw [inRange_add_iff (by omega)]
        exact ⟨h1, by omega⟩
      · simp only [E, Env.ofMachine_regions, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
          Prod.mk.injEq] at hb
        obtain ⟨rfl, -⟩ := hb
        refine .inr ?_
        rw [inRange_iff (by rw [hsv]; omega)]
        exact ⟨by omega, by omega⟩
    · rw [hW8 1 _ 16 (.inl ⟨rfl, rfl⟩) (by decide), hl]
      show BinOp.apply .add .W64 (st.data.regs.get64 .r15) (BitVec.ofNat 64 1) = _
      rw [hr15, hL1]
    · have := hW8 2 _ 0 (.inr ⟨rfl, rfl⟩) (by decide)
      rw [BitVec.add_zero] at this
      rw [this, hs0]; exact hl16
    · rw [hW8 2 _ 8 (.inr ⟨rfl, rfl⟩) (by decide), hs8]; exact hl24
    · rw [hW8 2 _ 16 (.inr ⟨rfl, rfl⟩) (by decide), hs16]; exact hl32
  walk_leaves hp wS hwf hpc hm []
  · -- the head again
    have hT := key hm' hr0 hww0 hl0 hs00 hs80 hs160
    obtain ⟨⟨hG, hlen, hus, hX⟩, hH⟩ := storeStep hpre hT
    have hne : lenAt h (MOf m) ≠ idxOf m / 65536 := by
      leaf_nat hc [hr15, show st.data.regs.get64 .rbx = BitVec.ofNat 64 (idxOf m / 65536) from hS.fx.rbx]
    have hcs : ∀ q ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14], reg st'.data q = reg st.data q := fun q hq =>
      reg_all hm' hk0 hq
    refine .done _ (.inr ⟨hpc', ⟨by rw [hcs _ (by simp)]; exact hS.fx.rbx, by rw [hcs _ (by simp)]; exact hr14,
      by rw [hcs _ (by simp)]; exact hS.fx.rbp, by rw [hcs _ (by simp)]; exact hS.fx.r12,
      by rw [hcs _ (by simp)]; exact hS.fx.r13, (reg_of hm' hsp0).trans (eval_ptr rfl 16), ?_,
      hm'.df.trans hS.fx.df⟩, ?_, by rw [hlen]; omega, hH, hG, hlen, hus, hX⟩)
    · exact hS.fx.words.keep hT.f fun q hq i hi hx => by
        have ho : 64 ≤ q.1 ∧ q.1 ≤ 88 := by
          simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl | rfl | rfl <;> simp
        rcases hx with hx | hx <;> revert hx <;> exec_range
    · refine (reg_of hm' h150).trans ?_
      rw [hlen]
      show BinOp.apply .add .W64 (st.data.regs.get64 .r15) (BitVec.ofNat 64 1) = _
      rw [hr15, hL1]
  · -- the return
    have hT := key hm' hr1 hww1 hl1 hs01 hs81 hs161
    obtain ⟨hstep, hH⟩ := storeStep hpre hT
    have heq : lenAt h (MOf m) = idxOf m / 65536 := by
      leaf_nat hc [hr15, show st.data.regs.get64 .rbx = BitVec.ofNat 64 (idxOf m / 65536) from hS.fx.rbx]
    have hwd : ∀ q ∈ ws m, word st.data.dmem (F m + BitVec.ofNat 64 q.1) = q.2 := hS.fx.words
    refine .done _ (.inl ⟨exit_ret (r := 0) (o := 88) rfl hFm (by decide) (hwd (88, word m.dmem (rspOf m))
      (by simp [ws])) hpc',
      (reg_of hm' hsp1).trans ((eval_ptr rfl 96).trans (f96 m)),
      exit_saved hm' (r := 0) rfl hFm hpop1 (fun q hq => ?_) (fun q hq hn => ?_), hm'.df.trans hS.fx.df, hstep,
      hH, heq⟩)
    · simp only [pops, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · exact ⟨by decide, hwd (64, reg m .rbx) (by simp [ws])⟩
      · exact ⟨by decide, hwd (72, reg m .r14) (by simp [ws])⟩
      · exact ⟨by decide, hwd (80, reg m .r15) (by simp [ws])⟩
    · have hq' := calleeSaved_mem hq
      simp only [pops, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq' hn
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd (.inl rfl) hn
      · exact hS.fx.rbp
      · exact hS.fx.r12
      · exact hS.fx.r13
      · exact absurd (.inr (.inl rfl)) hn
      · exact absurd (.inr (.inr rfl)) hn

end

end X86.Pilot.ExecGrow
