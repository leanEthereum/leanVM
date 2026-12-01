module

public import X86.Pilot.MulBaseUnreduced
public import X86.Sym.Facts
public meta import X86.Code.F.Mul_base_unreduced_c2f8be89
public meta import X86.Sym

/-!
# `F128x8::mul_base_unreduced` with its frame

`MulBaseUnreduced.Post` gives only the products; a caller that keeps state in memory and callee-saved registers across
the call needs the rest: only the output's 256 bytes written, the callee-saved registers and DF kept.
-/

namespace X86.Pilot.MbuFrame

open X86.Sym X86.Pilot.MulBaseUnreduced

@[expose] public section

section
variable [XHostV]

/-- The products, only the output written, the callee-saved registers kept. -/
def PostS (m m' : MachineData) : Prop :=
  Post m m' ∧ SameOutside m.dmem m'.dmem (InRange (reg m .rdi) 256) ∧ Saved m m'

theorem spec {k : Nat} (hp : Placed X86.Code.F.Mul_base_unreduced_c2f8be89.code k) : Spec (Host.addrOf k) Pre PostS := by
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
  refine exec_then hp.1 (fun _ hj => ExtOkAt.of_code hp.1 (by decide +kernel) hj) MulBaseUnreduced.run hwf
    (fun l h => by cases h) hm fun st hm' hpc => .done _ ⟨?_, ?_, ?_, ?_, ?_⟩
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
    have hl : ∀ off, off + 8 ≤ 128 → (Env.ofMachine m R).load 0 off 8 = word m.dmem (reg m .rsi + BitVec.ofNat 64 off) :=
      fun off h => load_eq rfl hmi h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj'
    rcases hj' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals word_simp; all_goals simp (disch := decide) only [hl]; all_goals rfl
  · exact Match.sameOutside_one hm' hwf (r := 1) (by decide +kernel) rfl
  · exact ⟨hm'.calleeSaved (by decide +kernel), hm'.kept hwf, hm'.df⟩

end

end

end X86.Pilot.MbuFrame
