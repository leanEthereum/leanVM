module

public import X86.Pilot.WhirRow8
public import X86.Pilot.MbuFrame
public import X86.Cfg.SpecWExec
public import X86.Cfg.SpecWLeaf

/-!
# `whir_lanes::row` (both) and `mul_base_unreduced` with its frame, every step's writes confined

`row` writes nothing (one walk with no write); `mul_base_unreduced` writes only its output (`exec_thenW`, the block's
writes decided by `run_w`).
-/

namespace X86.Pilot.WhirRow

open X86.Sym X86.Code.F.Whir_lanes_row_5dede984

@[expose] public section

/-- What every step may write: nothing. -/
abbrev Wt (_ : MachineData) : BitVec 64 → Prop := fun _ => False

section
variable [XHostV]

/-- **The contract**: placed anywhere, `row` returns the row's slice, or the empty slice. -/
theorem specW {k : Nat} (hp : Placed code k) : SpecW (Host.addrOf k) Pre Wt Post := by
  intro m ⟨hmap, hnw⟩
  let E := Env.ofMachine m [(rspOf m, 8)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨hmap, hnw⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E R0 m :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm, trivial⟩ trivial trivial trivial
  have hok := rA_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨hax, hdx⟩, hsp⟩, hcs⟩, hmem⟩ := hok
  have hbad : okS.eval E = !bad m := by
    rw [okS_eval]
    show (!((!(BitVec.ult (eS.eval E) (E.regs .rsi)) && !(eS.eval E == E.regs .rsi)) ||
      BitVec.ult (eS.eval E) (sS.eval E))) = _
    rw [gt_iff]
    unfold bad
    show _ = !(BitVec.ult (eS.eval E) (sS.eval E) || BitVec.ult (E.regs .rsi) (eS.eval E))
    rw [Bool.or_comm]
  refine walk_thenW hp rA hwf (by walk_ret) ⟨written_none hmem, trivial⟩ rfl hm
    ⟨fun st' ⟨hm', _, hpc'⟩ => .done _ ?_, trivial⟩
  have hd : st'.data.dmem = m.dmem := Match.dmem_eq hm' hwf hmem
  obtain ⟨hpcR, hspR⟩ := hm'.ret_frame (r := 0) (sz := 8) rfl hmap (by decide) rfl hsp hpc'
  refine ⟨hpcR, hspR, ?_, ?_, hd, hm'.calleeSaved hcs, hd ▸ Kept.refl _, hm'.df⟩
  · rw [hm'.regs .rax _ hax]
    show (if okS.eval E then BinOp.apply .add .W64 (E.regs .rdi) (BinOp.apply .shl .W64 (sS.eval E) (BitVec.ofNat 64 4))
      else BitVec.ofNat 64 8) = _
    rw [hbad]
    cases bad m
    · simp only [Bool.not_false, ↓reduceIte, BinOp.apply, low_W64, ext_W64,
        show shiftCount .W64 (BitVec.ofNat 64 4) = 4 from rfl]
      rfl
    · rfl
  · rw [hm'.regs .rdx _ hdx]
    show (if (SBool.not okS).eval E then BitVec.ofNat 64 0 else E.regs .rdx) = _
    rw [show (SBool.not okS).eval E = !okS.eval E from rfl, hbad]
    cases bad m <;> rfl

end

end

end X86.Pilot.WhirRow

namespace X86.Pilot.WhirRow8

open X86.Sym X86.Code.F.Whir_lanes_row_47b037e3

@[expose] public section

/-- What every step may write: nothing. -/
abbrev Wt (_ : MachineData) : BitVec 64 → Prop := fun _ => False

section
variable [XHostV]

/-- **The contract**, every step writing nothing. -/
theorem specW {k : Nat} (hp : Placed code k) : SpecW (Host.addrOf k) Pre Wt Post := by
  intro m ⟨hmap, hnw⟩
  let E := Env.ofMachine m [(rspOf m, 8)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨hmap, hnw⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E R0 m :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm, trivial⟩ trivial trivial trivial
  have hok := rA_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨hax, hdx⟩, hsp⟩, hcs⟩, hmem⟩ := hok
  have hbad : okS.eval E = !bad m := by
    rw [okS_eval]
    show (!((!(BitVec.ult (eS.eval E) (E.regs .rsi)) && !(eS.eval E == E.regs .rsi)) ||
      BitVec.ult (eS.eval E) (sS.eval E))) = _
    rw [X86.Pilot.WhirRow.gt_iff]
    unfold bad
    show _ = !(BitVec.ult (eS.eval E) (sS.eval E) || BitVec.ult (E.regs .rsi) (eS.eval E))
    rw [Bool.or_comm]
  refine walk_thenW hp rA hwf (by walk_ret) ⟨written_none hmem, trivial⟩ rfl hm
    ⟨fun st' ⟨hm', _, hpc'⟩ => .done _ ?_, trivial⟩
  have hd : st'.data.dmem = m.dmem := Match.dmem_eq hm' hwf hmem
  obtain ⟨hpcR, hspR⟩ := hm'.ret_frame (r := 0) (sz := 8) rfl hmap (by decide) rfl hsp hpc'
  refine ⟨hpcR, hspR, ?_, ?_, hd, hm'.calleeSaved hcs, hd ▸ Kept.refl _, hm'.df⟩
  · rw [hm'.regs .rax _ hax]
    show (if okS.eval E then BinOp.apply .add .W64 (E.regs .rdi) (BinOp.apply .mul .W64 (sS.eval E) (BitVec.ofNat 64 8))
      else BitVec.ofNat 64 8) = _
    rw [hbad]
    cases bad m
    · simp only [Bool.not_false, ↓reduceIte, BinOp.apply, low_W64, ext_W64]
      rfl
    · rfl
  · rw [hm'.regs .rdx _ hdx]
    show (if (SBool.not okS).eval E then BitVec.ofNat 64 0 else E.regs .rdx) = _
    rw [show (SBool.not okS).eval E = !okS.eval E from rfl, hbad]
    cases bad m <;> rfl

end

end

end X86.Pilot.WhirRow8

namespace X86.Pilot.MbuFrame

open X86.Sym X86.Pilot.MulBaseUnreduced

@[expose] public section

/-- The block's writes: the output only. -/
theorem run_w : (exec X86.Code.F.Mul_base_unreduced_c2f8be89.code S0).map (fun p => writesWithin p.1 [(1, 0, 256)]) =
    some true := by decide +kernel

section
variable [XHostV]

/-- What every step may write: the output. -/
abbrev Wt (m : MachineData) : BitVec 64 → Prop := InRange (reg m .rdi) 256

/-- **The contract**, every step writing only the output. -/
theorem specW {k : Nat} (hp : Placed X86.Code.F.Mul_base_unreduced_c2f8be89.code k) : SpecW (Host.addrOf k) Pre Wt PostS := by
  intro m hpre
  obtain ⟨hmi, hni, hai, hmo, hno, hao, hms, hns, hio, his, hos⟩ := hpre
  let R : List (BitVec 64 × Nat) := [(reg m .rsi, 128), (reg m .rdi, 256), (rspOf m, 8)]
  have hwf : (Env.ofMachine m R).WF :=
    Env.wf_of ⟨⟨hmi, hni⟩, ⟨hmo, hno⟩, ⟨hms, hns⟩, trivial⟩ (by simp [R, List.pairwise_cons, hio, his, hos])
  have hm0 : Match (Env.ofMachine m R) (init [128, 256, 8] [(.rsi, .ptr 0 0), (.rdi, .ptr 1 0), (.rsp, .ptr 2 0)])
      m :=
    match_ofMachine ⟨rfl, rfl, rfl, trivial⟩
      ⟨(BitVec.add_zero _).symm.trans rfl, (BitVec.add_zero _).symm.trans rfl,
        (BitVec.add_zero _).symm.trans rfl, trivial⟩ trivial trivial trivial
  have hm : Match (Env.ofMachine m R) S0 m := (hm0.withAlign (r := 0) hai).withAlign (r := 1) hao
  have hw := run_w
  rw [MulBaseUnreduced.run, Option.map_some, Option.some.injEq] at hw
  refine exec_thenW hp.1 MulBaseUnreduced.run hwf (fun l h => by cases h)
    (written_box (r := 1) (lo := 0) (hi := 256) hw rfl (by decide) (box_in hno)) hm
    fun st hm' hpc => .done _ ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hpc]
    show Int64.ofBitVec ((Env.ofMachine m R).load 2 0 8) = _
    rw [load_eq (r := 2) rfl hms (by decide), BitVec.add_zero]
    rfl
  · exact (hm'.regs .rsp _ rfl).trans rfl
  · intro j hj
    have hj' : j ∈ List.range 32 := List.mem_range.mpr hj
    rw [show List.range 32 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23,
      24, 25, 26, 27, 28, 29, 30, 31] from rfl] at hj'
    have hr := Match.read hm' hwf (r := 1) (o := 8 * j) (n := 8) rfl (by omega) (by decide)
    have ho := outs j hj
    rw [MulBaseUnreduced.run, Option.map_some, Option.some.injEq] at ho
    show Mem.loadInt _ ((Env.ofMachine m R).base 1 + _) 8 = _
    rw [hr, ho]
    refine congrArg (fun x : BitVec 64 => some (x.toNat : Int)) ?_
    have hl : ∀ off, off + 8 ≤ 128 →
        (Env.ofMachine m R).load 0 off 8 = word m.dmem (reg m .rsi + BitVec.ofNat 64 off) :=
      fun off h => load_eq rfl hmi h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj'
    rcases hj' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals word_simp; all_goals simp (disch := decide) only [hl]; all_goals rfl
  · exact Match.sameOutside_one hm' hwf (r := 1) (by decide +kernel) rfl
  · exact ⟨hm'.calleeSaved (by decide +kernel), hm'.kept hwf, hm'.df⟩

end

end

end X86.Pilot.MbuFrame
