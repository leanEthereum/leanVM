module

public import X86.Pilot.ExecScalarsLinkKit
public import X86.Pilot.ExecScalarsLinkWalks

/-!
# `cpu::execute::execute_scalars`: into the link

`l0`: `wL0` from `ML` (927), the pairs `(a2, a3)`, `(a3, a2)` at frame offsets 80 to 96 and `a2` at 16, to turn 0's
head (`LT`).
-/

namespace X86.Pilot.ExecScalarsLink

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.ExecPages X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsCuts X86.Pilot.ExecScalarsKeep
open X86.Pilot.ExecScalarsCongr X86.Pilot.ExecScalarsMemCall X86.Pilot.ExecScalarsMemSpec
open X86.Pilot.ExecScalarsMemAt X86.Pilot.ExecScalarsXorDefs X86.Pilot.ExecScalarsDerefDefs
open X86.Pilot.ExecScalarsDerefM X86.Pilot.ExecScalarsHeadStep
open X86.Code.F.Execute_execute_scalars

@[expose] public section

theorem keeps_reg [Labels] {d0 : MachineData} {R : List (BitVec 64 × Nat)} {vars : Nat → BitVec 64}
    {ret : BitVec 64} {S : SState} {d : MachineData} (hm : Match (Env.ofMachine d0 R vars ret) S d)
    {l : List Reg64} (h : keeps S l = true) {q : Reg64} (hq : q ∈ l) : d.regs.get64 q = d0.regs.get64 q :=
  reg_of hm (beq_iff_eq.mp (List.all_eq_true.mp h q hq))

variable [AllocModel] [XHost] {S : Sem} (GR : GRep S)

theorem l0 {k : Nat} (hp : Placed code k) {m : MachineData} {s : StW S.G} {st : MachineState} {a1 a2 a3 : Nat}
    {mw : MemW} {g : S.G} (hX : ML GR k m s a1 a2 a3 mw g st) (tg : TG mw a2 a3 0) :
    Eventually stepX (LT GR k m s a1 a2 a3 mw g 0) st := by
  have kk := hX.kk
  have bd := kk.bd
  have hs := bd.stk
  have hF8 := f8_map hs bd
  let E := Env.ofMachine st.data [(F8 m, 1752)] (fun _ => 0) 0
  have hwf : E.WF := by env_with [hF8] []
  have hrsp8 : st.data.regs.get64 .rsp = F8 m + BitVec.ofNat 64 8 := bd.rsp.trans (f8_add hs).symm
  have hm : Match E ExecScalarsXor.SF st.data := by
    match_with using [ExecScalarsXor.SF] [hrsp8] []
  walk_open hp wL0 hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
  ok_split wL0_f with g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11
  have hf1 := frR hm1 hwf g3 (r := 0) rfl (by decide)
  have hscr : SameOutside st.data.dmem st1.data.dmem (Scr m) := hf1.mono fun q hq => scr_of8 hs (by decide) hq
  have hrsp1 : rspOf st1.data = Fr m := (reg_of hm1 g1).trans ((eval_ptr rfl 8).trans (f8_add hs))
  obtain ⟨b1, d1⟩ := keep_scr bd kk.dec hscr (hm1.kept hwf) hm1.df (hrsp1.trans bd.rsp.symm)
  have hkp : ∀ q ∈ [Reg64.rbp, .r12, .r13, .r14, .r15], st1.data.regs.get64 q = st.data.regs.get64 q :=
    fun q hq => keeps_reg hm1 g11 hq
  have mk := kk.mv b1 d1 (fun o ho => walk_agree hs hf1 (o := o) (n := 8) (by
      simp only [mkW, List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl | rfl | rfl | rfl <;> decide) (by
      simp only [mkW, List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl | rfl | rfl | rfl <;> decide))
    (walk_agree hs hf1 (by decide) (by decide)) fun q hq => hkp q (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl <;> simp)
  have hcell : ∀ o (v : Sym), o + 4 ≤ 1744 → loadSym wL0.S0.mem 0 (8 + o) 4 = v →
      u32 st1.data.dmem (at' (Fr m) o) = (v.eval E).toNat := fun o v h0 hv => by
    unfold u32
    rw [← f8_at hs o, match_wordN hm1 hwf (r := 0) (sz := 1752) (by rw [g2]; rfl) rfl (by omega) (by decide), hv]
  have h12 : st.data.regs.get64 .r12 = BitVec.ofNat 64 a2 := kk.r12
  have hbx : st.data.regs.get64 .rbx = BitVec.ofNat 64 a3 := hX.rbx
  have hb : a2 < 268435456 := kk.kp.b28
  have hc : a3 < 268435456 := kk.kp.c28
  have tr32 : ∀ {x : Nat}, x < 268435456 → (UnOp.apply .trunc .W32 (BitVec.ofNat 64 x)).toNat = x := fun hx => by
    rw [trunc_ofNat (by omega), BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  have u12 : ((Sym.un .trunc .W32 (.reg .r12)).eval E).toNat = a2 := by
    show (UnOp.apply .trunc .W32 (st.data.regs.get64 .r12)).toNat = _
    rw [h12, tr32 hb]
  have ubx : ((Sym.un .trunc .W32 (.reg .rbx)).eval E).toNat = a3 := by
    show (UnOp.apply .trunc .W32 (st.data.regs.get64 .rbx)).toNat = _
    rw [hbx, tr32 hc]
  refine .done _ ⟨hpc1, ⟨mk.bd, mk.dec, mk.jt, mk.kp, mk.w416, mk.w8, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, tg⟩
  · rw [← f8_at hs 16, Match.word hm1 hwf (r := 0) (sz := 1752) (by rw [g2]; rfl) rfl (by decide), g4]
    exact h12
  · rw [hcell 80 _ (by decide) g5, u12]
  · rw [hcell 84 _ (by decide) g6, ubx]
  · rw [hcell 88 _ (by decide) g7, ubx]
  · rw [hcell 92 _ (by decide) g8, u12]
  · rw [reg, hkp .rbp (by simp)]
    exact hX.rbp
  · rw [reg, reg_of hm1 g9]; rfl
  · rw [reg, reg_of hm1 g10]; rfl

end

end X86.Pilot.ExecScalarsLink
