module

public import X86.Pilot.MulUnreduced
public import X86.Pilot.AccReduce
public import X86.Cfg.SpecWKit

/-!
# `F128x8::mul_unreduced` and `Acc8::reduce`, every step's writes confined

Each pilot's one walk over `wstep (Wt m)`, `Wt m` the output its `Post` frames; the walk's `writesWithin` covers
it (`box_in`).
-/

namespace X86

@[expose] public section

/-- Bytes `[0, n)` of a range that does not wrap are in it. -/
theorem box_in {b : BitVec 64} {n : Nat} (h : NoWrap b n) :
    ∀ a : BitVec 64, b.toNat + 0 ≤ a.toNat → a.toNat < b.toNat + n → InRange b n a :=
  fun _ h1 h2 => inRange_of_nat h (by omega) h2

end

namespace Pilot.MulUnreduced

open X86.Sym X86.Code.F.Mul_unreduced_f67eb49f
open X86.Pilot.VecLanes

@[expose] public section

section
variable [XHostV]

/-- What every step may write: the accumulator. -/
abbrev Wt (m : MachineData) : BitVec 64 → Prop := InRange (outOf m) 256

/-- **The contract**, every step writing only the accumulator. -/
theorem specW {k : Nat} (hp : Placed code k) : SpecW (Host.addrOf k) Pre Wt Post := by
  intro m hpre
  let E := Env.ofMachine m [(selfOf m, 128), (rhsOf m, 128), (outOf m, 256), (rspOf m, 8)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨hpre.sMap, hpre.sNw⟩, ⟨hpre.rMap, hpre.rNw⟩, ⟨hpre.oMap, hpre.oNw⟩,
    ⟨hpre.kMap, hpre.kNw⟩, trivial⟩ (by simp [E, hpre.sR, hpre.sO, hpre.sK, hpre.rO, hpre.rK, hpre.oK])
  have hm : Match E S0 m := by
    have h0 : Match E (init [128, 128, 256, 8] [(.rsi, .ptr 0 0), (.rdx, .ptr 1 0), (.rdi, .ptr 2 0), (.rsp, .ptr 3 0)])
        m :=
      match_ofMachine ⟨rfl, rfl, rfl, rfl, trivial⟩ ⟨((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm,
        ((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm, ((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm,
        ((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm, trivial⟩ trivial trivial trivial
    refine ((h0.withAlign ?_).withAlign ?_).withAlign ?_
    · rw [Env.base_eq (b := selfOf m) (n := 128) rfl]; exact hpre.sAl
    · rw [Env.base_eq (b := rhsOf m) (n := 128) rfl]; exact hpre.rAl
    · rw [Env.base_eq (b := outOf m) (n := 256) rfl]; exact hpre.oAl
  have hok := wA_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨hsp, hcs⟩, hww⟩, hr⟩ := hok
  have hst := List.all_eq_true.mp wA_st
  refine walk_thenW hp wA hwf (by walk_ret) ⟨written_box (r := 2) hww rfl (by decide) (box_in hpre.oNw),
    trivial⟩ rfl hm ⟨fun st' ⟨hm', _, hpc'⟩ => .done _ ?_, trivial⟩
  obtain ⟨hpcR, hspR⟩ := hm'.ret_frame (r := 3) (sz := 8) rfl hpre.kMap (by decide) rfl hsp hpc'
  have hf : SameOutside m.dmem st'.data.dmem (InRange (outOf m) 256) := by
    have h := hm'.sameOutside_range hwf hww (r := 2) (sz := 256) (lo := 0) (hi := 256) rfl hpre.oNw (by decide)
    simp only [BitVec.add_zero, Nat.sub_zero] at h
    exact h
  refine ⟨hpcR, hspR, fun e he c hc q hq => ?_, hf, hm'.calleeSaved hcs, hm'.kept hwf, hm'.df⟩
  have hL : e % 2 < 2 := Nat.mod_lt _ (by decide)
  have hj := beq_iff_eq.mp (hst (8 * (e / 2) + 4 * c + 2 * (e % 2) + q) (List.mem_range.mpr (by omega)))
  rw [show 8 * (8 * (e / 2) + 4 * c + 2 * (e % 2) + q) = 64 * (e / 2) + 32 * c + 16 * (e % 2) + 8 * q by omega,
    show (8 * (e / 2) + 4 * c + 2 * (e % 2) + q) % 4 = 2 * (e % 2) + q by omega] at hj
  have hT : stT (8 * (e / 2) + 4 * c + 2 * (e % 2) + q) =
      .un .low .W256 (if c = 0 then d0R (e / 2) else d1R (e / 2 == 0) (e / 2)) := by
    unfold stT
    rw [show (8 * (e / 2) + 4 * c + 2 * (e % 2) + q) / 8 = e / 2 by omega]
    obtain rfl | rfl : c = 0 ∨ c = 1 := by omega
    · simp only [show (8 * (e / 2) + 4 * 0 + 2 * (e % 2) + q) % 8 < 4 by omega, ↓reduceIte]
    · simp only [show ¬(8 * (e / 2) + 4 * 1 + 2 * (e % 2) + q) % 8 < 4 by omega, ↓reduceIte,
        show (1 : Nat) ≠ 0 by decide]
  rw [hm'.word hwf (r := 2) (sz := 256) (o := 64 * (e / 2) + 32 * c + 16 * (e % 2) + 8 * q) (by rw [hr]; rfl) rfl
    (by omega), hj, hT, show ∀ (v : VSym) (i : Nat), (Sym.vlane v i).eval E = (v.eval E).extractLsb' (64 * i) 64 from
    fun _ _ => rfl, lane_ok E _ _ _ _ _ hc hL hq, wd_eq E _ _ _ _ hL (by decide), wd_eq E _ _ _ _ hL (by decide),
    wd_eq0 E _ _ _ hL, wd_eq0 E _ _ _ hL]
  unfold aW bW
  rw [load_eq (r := 0) rfl hpre.sMap (by omega), load_eq (r := 0) rfl hpre.sMap (by omega),
    load_eq (r := 1) rfl hpre.rMap (by omega), load_eq (r := 1) rfl hpre.rMap (by omega),
    show 32 * (e / 2) + 16 * (e % 2) + 8 * 0 = 16 * e + 8 * 0 by omega,
    show 32 * (e / 2) + 16 * (e % 2) + 8 * 1 = 16 * e + 8 * 1 by omega]

end

end

end Pilot.MulUnreduced

namespace Pilot.AccReduce

open X86.Sym X86.Code.F.Reduce_52eedc55
open X86.Pilot.ReduceMap (red64)
open X86.Pilot.VecLanes

@[expose] public section

section
variable [XHostV]

/-- What every step may write: the result. -/
abbrev Wt (m : MachineData) : BitVec 64 → Prop := InRange (outOf m) 128

/-- **The contract**, every step writing only the result. -/
theorem specW {k : Nat} (hp : Placed code k) : SpecW (Host.addrOf k) Pre Wt Post := by
  intro m hpre
  let E := Env.ofMachine m [(accOf m, 256), (outOf m, 128), (rspOf m, 8), (T, 16)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨hpre.aMap, hpre.aNw⟩, ⟨hpre.oMap, hpre.oNw⟩, ⟨hpre.kMap, hpre.kNw⟩,
    ⟨hpre.tMap, hpre.tNw⟩, trivial⟩ (by simp [E, hpre.ao, hpre.ak, hpre.aT, hpre.oK, hpre.oT, hpre.kT])
  have hm : Match E S0 m := by
    have h0 : Match E (init [256, 128, 8, 16] [(.rsi, .ptr 0 0), (.rdi, .ptr 1 0), (.rsp, .ptr 2 0)] [(tL, 3)]) m :=
      match_ofMachine ⟨rfl, rfl, rfl, rfl, trivial⟩ ⟨((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm,
        ((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm, ((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm, trivial⟩
        ⟨rfl, trivial⟩ trivial trivial
    refine ((h0.withAlign ?_).withAlign ?_).withKnownWords ?_
    · rw [Env.base_eq (b := accOf m) (n := 256) rfl]; exact hpre.aAl
    · rw [Env.base_eq (b := outOf m) (n := 128) rfl]; exact hpre.oAl
    · intro w hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · exact ⟨rfl, T, 16, rfl, hpre.tMap.shift (by decide), by rw [BitVec.add_zero]; exact hpre.t0⟩
      · exact ⟨rfl, T, 16, rfl, hpre.tMap.shift (by decide), hpre.t1⟩
  have hok := wA_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨hsp, hcs⟩, hww⟩, hr⟩ := hok
  have hst := List.all_eq_true.mp wA_st
  refine walk_thenW hp wA hwf (by walk_ret) ⟨written_box (r := 1) hww rfl (by decide) (box_in hpre.oNw),
    trivial⟩ rfl hm ⟨fun st' ⟨hm', _, hpc'⟩ => .done _ ?_, trivial⟩
  obtain ⟨hpcR, hspR⟩ := hm'.ret_frame (r := 2) (sz := 8) rfl hpre.kMap (by decide) rfl hsp hpc'
  have hf : SameOutside m.dmem st'.data.dmem (InRange (outOf m) 128) := by
    have h := hm'.sameOutside_range hwf hww (r := 1) (sz := 128) (lo := 0) (hi := 128) rfl hpre.oNw (by decide)
    simp only [BitVec.add_zero, Nat.sub_zero] at h
    exact h
  refine ⟨hpcR, hspR, fun e he c hc => ?_, hf, hm'.calleeSaved hcs, hm'.kept hwf, hm'.df⟩
  have hj := beq_iff_eq.mp (hst (2 * e + c) (List.mem_range.mpr (by omega)))
  rw [hm'.word hwf (r := 1) (sz := 128) (o := 16 * e + 8 * c) (by rw [hr]; rfl) rfl (by omega),
    show 8 * (2 * e + c) = 16 * e + 8 * c by omega] at *
  rw [hj, show (Sym.vlane (.un .low .W256 (redR ((2 * e + c) / 4))) ((2 * e + c) % 4)).eval E =
    ((VSym.un .low .W256 (redR ((2 * e + c) / 4))).eval E).extractLsb' (64 * ((2 * e + c) % 4)) 64 from rfl,
    word_red _ _ (Nat.mod_lt _ (by decide)), show E.load 0 _ 8 = _ from load_eq (r := 0) rfl hpre.aMap (by
      have : srcOff ((2 * e + c) % 4) + 8 ≤ 64 := by
        unfold srcOff
        rcases (by omega : (2 * e + c) % 4 = 0 ∨ (2 * e + c) % 4 = 1 ∨ (2 * e + c) % 4 = 2 ∨ (2 * e + c) % 4 = 3)
          with h | h | h | h <;> rw [h] <;> decide
      omega),
    show E.load 0 _ 8 = _ from load_eq (r := 0) rfl hpre.aMap (by
      have : srcOff ((2 * e + c) % 4) + 16 ≤ 64 := by
        unfold srcOff
        rcases (by omega : (2 * e + c) % 4 = 0 ∨ (2 * e + c) % 4 = 1 ∨ (2 * e + c) % 4 = 2 ∨ (2 * e + c) % 4 = 3)
          with h | h | h | h <;> rw [h] <;> decide
      omega)]
  unfold accW
  have hs : srcOff ((2 * e + c) % 4) = 32 * c + 16 * (e % 2) := by
    unfold srcOff
    have hk : (2 * e + c) % 4 = 2 * (e % 2) + c := by omega
    rw [hk]
    rcases (by omega : e % 2 = 0 ∨ e % 2 = 1) with h | h <;> rcases (by omega : c = 0 ∨ c = 1) with rfl | rfl <;>
      rw [h] <;> rfl
  rw [hs, show (2 * e + c) / 4 = e / 2 by omega,
    show 64 * (e / 2) + 32 * c + 16 * (e % 2) + 8 * 0 = 64 * (e / 2) + (32 * c + 16 * (e % 2)) by omega,
    show 64 * (e / 2) + 32 * c + 16 * (e % 2) + 8 * 1 = 64 * (e / 2) + (32 * c + 16 * (e % 2)) + 8 by omega]

end

end

end Pilot.AccReduce

end X86
