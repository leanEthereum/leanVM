module

public import X86.Pilot.NC37H1

/-!
# `induce_basis`' tables task: into the products loop

`w167` back from `high`'s `__rust_alloc`: the null check refuted (`Blk.ne`), `high`'s length and pointer and the
second tensor's end into the frame, `&weights[i]` into R14 (`toL180`).
-/

namespace X86.Pilot.NC37Model

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.TensorModel
open X86.Code.F.New_call_ccde8afd X86.Pilot.NC37Walks

@[expose] public section

section
variable [XHostV] [AllocModel]

/-- **Into the products loop** from `__rust_alloc`'s return. -/
theorem toL180 {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {i : Nat} {p : BitVec 64} {cL : Nat}
    {pL : BitVec 64} {c2 : Nat} {p2 : BitVec 64} (st : MachineState) (hC : C167 k m i p cL pL c2 p2 st) :
    Eventually (stepX) (L180 k m i p cL pL c2 p2 (reg st.data .rax) 0) st := by
  have hq := hC.q
  have hn1 := nH_pos m
  obtain ⟨hwf, hm, hld⟩ := e0 hpre hq (Host.addrOf (k + 180)).toBitVec
  have htw : WordsAt st.data.dmem (B m) (tb167 m i cL pL c2 p2) := hq.tw
  have l24 : (E0 m st.data (Host.addrOf (k + 180)).toBitVec).load 0 24 8 = BitVec.ofNat 64 i :=
    (hld 24 (by decide)).trans (htw (24, BitVec.ofNat 64 i) (by simp [tb167]))
  have l136 : (E0 m st.data (Host.addrOf (k + 180)).toBitVec).load 0 136 8 = wP m :=
    (hld 136 (by decide)).trans (hq.bs.fw (136, wP m) (by simp [NC37Model.fw]))
  have hne : reg st.data .rax ≠ 0 := (hq.fb.blk (reg st.data .rax, nH m * 16) (by simp)).ne
  refine walk_then hp w167 hwf ?_ hC.pc hm ?_
  · simp +zetaDelta -failIfUnchanged only [AllOf, Stop.RetOk, and_true]
    all_goals first | exact trivial | with_reducible rfl | rfl
  simp only [AllOf, and_true]
  ok_split w167_ok with o1 o2 o3 o4 o5 o6 o7 o8 o9 o10 o11 o12 o13 o14 o15 o16 o17 o18
  refine ⟨fun st1 hl => ?_, fun st1 hl => ?_⟩
  · exfalso
    have c := hl.2.1.1
    dsimp only at c
    rw [ev_cmp, ev_bin, ev_reg, and_self64, ev_lit, eqN] at c
    simp only [decide_eq_true_eq] at c
    exact hne (BitVec.eq_of_toNat_eq c)
  have hm1 : Match (E0 m st.data (Host.addrOf (k + 180)).toBitVec) w167.S1 st1.data := hl.1
  obtain ⟨hbs1, hfb1, htw1, hbw1, -, -⟩ := qs_frame hpre hq rfl hm1 hwf o17 (by decide)
    (by simp [wordsAvoid, ws]) htw (by simp [wordsAvoid, tb167, vecT])
  have hW : ∀ o, o + 8 ≤ 384 → word st1.data.dmem (B m + BitVec.ofNat 64 o) =
      (loadSym w167.S1.mem 0 o 8).eval (E0 m st.data (Host.addrOf (k + 180)).toBitVec) :=
    fun o ho => hm1.word hwf (r := 0) (sz := 384) (by rw [o18]; rfl) rfl ho
  have hend : (Sym.bin .add .W64 (.reg .r13) (.bin .mul .W64 (.reg .r14) (.lit 8))).eval
      (E0 m st.data (Host.addrOf (k + 180)).toBitVec) = p2 + BitVec.ofNat 64 (8 * nH m) := by
    rw [ev_bin, ev_bin, ev_reg, ev_reg, ev_lit, show (E0 m st.data (Host.addrOf (k + 180)).toBitVec).regs .r13 = p2
      from hC.r13, show (E0 m st.data (Host.addrOf (k + 180)).toBitVec).regs .r14 = BitVec.ofNat 64 (nH m) from hC.r14,
      mulN]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [Nat.mul_comm]
  refine .done _ ⟨hl.2.2, ⟨hq.si, hq.ie, hbs1, (hm1.regs .rsp _ o9).trans (eval_ptr rfl 16),
      (hm1.regs .r12 _ o10).trans (eval_ptr rfl 288), hfb1, X86.Cfg.WordsAt.append htw1 fun q hq' => ?_⟩,
    hn1, (hm1.regs .rbx _ o8).trans rfl, ?_, ?_, hm1.regs .r15 _ o12,
    (hm1.regs .rbp (.reg .rbp) (keeps_reg o6 (by simp))).trans hC.rbp,
    ⟨hC.lh.c63, hC.lh.le, ?_, hC.lh.c63', hC.lh.le2, ?_⟩, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
    rcases hq' with rfl | rfl | rfl
    · rw [hW 88 (by decide), o15]; exact hC.r14
    · rw [hW 96 (by decide), o14]; rfl
    · rw [hW 200 (by decide), o16]; exact hend
  · exact ((hm1.regs .r13 (.reg .r13) (keeps_reg o6 (by simp))).trans hC.r13).trans
      (by rw [Nat.mul_zero, add_ofNat_zero])
  · refine (hm1.regs .r14 _ o11).trans ?_
    rw [ev_bin, ev_bin, ev_load, ev_load, ev_lit, l136, l24, shl4N]
    rfl
  · rw [vals_of (hbw1 (pL, cL * 8) (by simp [bl3])) (by have := hC.lh.le; dsimp only; omega)]
    exact hC.lh.lv
  · rw [vals_of (hbw1 (p2, c2 * 8) (by simp [bl3])) (by have := hC.lh.le2; dsimp only; omega)]
    exact hC.lh.hv

end

end

end X86.Pilot.NC37Model
