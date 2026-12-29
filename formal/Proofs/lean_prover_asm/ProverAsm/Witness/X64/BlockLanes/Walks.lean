module

public import ProverAsm.Witness.X64.BlockLanes.Cuts
public import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.Call2
public meta import ProverAsm.Witness.X64.BlockLanes.Cuts
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.WitnessBlockLanesInto

/-!
# `block_lanes_into`'s body: the walks between its cuts

Each walk from a cut (`ProverAsm.Witness.X64.BlockLanes.Cuts`) to the next cuts, calls and stops,
checked by the kernel. The two divisions (`24 / depth` at directive `19`, a round by `depth` at
`605`) are not the executor's: the walks stop before them, and go on from the state `step_div`
leaves (`afterDiv`), the quotient and remainder ghosts. The 64-bit division at `597` is not reached
(the round and `depth` fit in 32 bits).
-/

namespace ProverAsm.Witness.X64.BlockLanes.Into

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.KeccakGkr.WitnessBlockLanesInto

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

@[expose] public section

/-- The state after a division: RAX and RDX the ghosts `i` and `j`, the flags unknown. -/
def afterDiv (i j : Nat) (S : SState) : SState :=
  ((S.setReg .rax (some (.var i))).setReg .rdx (some (.var j))).setFlags unknownFlags

/-- The frame's region, whole: what the walks from `c10` on write. -/
def L6 : List (Nat × Nat × Nat) := [(6, 0, 1256)]

sym_walk vEntryN := run code jt cuts (entry false).i (entry false).S
sym_walk v10N := run code jt cuts (c10 false).i (c10 false).S
sym_walk vD19N := run code jt cuts 20 (afterDiv 25 26 (c19 false).S)
sym_walk v36N := run code jt cuts (c36 false).i (c36 false).S
sym_walk v39N := run code jt cuts (c39 false).i (c39 false).S
sym_walk v49N := run code jt cuts (c49 false).i (c49 false).S
sym_walk v56N := run code jt cuts (c56 false).i (c56 false).S
sym_walk v590N := run code jt cuts (c590 false).i (c590 false).S
sym_walk v617N := run code jt cuts (c617 false).i (c617 false).S
sym_walk v452N := run code jt cuts (c452 false).i (c452 false).S
sym_walk v618N := run code jt cuts (c618 false).i (c618 false).S
sym_walk v624N := run code jt cuts (c624 false).i (c624 false).S
sym_walk v626N := run code jt cuts (c626 false).i (c626 false).S
sym_walk vD605N := run code jt cuts 606 (afterDiv 40 41 v590N.S0)
sym_walk vEntryS := run code jt cuts (entry true).i (entry true).S
sym_walk v10S := run code jt cuts (c10 true).i (c10 true).S
sym_walk vD19S := run code jt cuts 20 (afterDiv 25 26 (c19 true).S)
sym_walk v36S := run code jt cuts (c36 true).i (c36 true).S
sym_walk v39S := run code jt cuts (c39 true).i (c39 true).S
sym_walk v49S := run code jt cuts (c49 true).i (c49 true).S
sym_walk v56S := run code jt cuts (c56 true).i (c56 true).S
sym_walk v590S := run code jt cuts (c590 true).i (c590 true).S
sym_walk v617S := run code jt cuts (c617 true).i (c617 true).S
sym_walk v452S := run code jt cuts (c452 true).i (c452 true).S
sym_walk v618S := run code jt cuts (c618 true).i (c618 true).S
sym_walk v624S := run code jt cuts (c624 true).i (c624 true).S
sym_walk v626S := run code jt cuts (c626 true).i (c626 true).S
sym_walk vD605S := run code jt cuts 606 (afterDiv 40 41 v590S.S0)
sym_walk v372N := run code jt cuts (c372 false).i (c372 false).S
sym_walk v372S := run code jt cuts (c372 true).i (c372 true).S
sym_walk v420 := run code jt cuts (c420 true).i (c420 true).S
sym_walk v429N := run code jt cuts (c429 false).i (c429 false).S
sym_walk v429S := run code jt cuts (c429 true).i (c429 true).S

/-! ## The walks and the checks on their leaves

The walks' states are definitions of this module, which a kernel check elsewhere cannot unfold; the
checks of the leaves' edges, calls and writes are here. `walk_n t` is the walk from directive `n`, without
a slot (`t = false`) or with one, and what its leaves satisfy. -/

/-- The `lanes` closure's label. -/
abbrev lanesSym : Label :=
  "_RNCINvNtCsgcXrHLfkoV6_21keccak_gkr_x86v3clmul7witness5blockNCNCNvB4_16block_lanes_into00Es_0B6_"

theorem walk_entry (t : Bool) : ∃ S0, run code jt cuts (entry t).i (entry t).S =
      some [⟨[], S0, .at 10⟩] ∧
    writesWithin S0 [(0, 0, 48)] = true ∧ edgeOk2 σ10 (entry t) (c10 t) 6 S0 [(0, 0, 48)] = true := by
  cases t
  · exact ⟨_, vEntryN, by decide +kernel⟩
  · exact ⟨_, vEntryS, by decide +kernel⟩

theorem walk_10 (t : Bool) : ∃ S0 S1 S2, run code jt cuts (c10 t).i (c10 t).S =
      some [⟨[(.cmp .eq .W64 (.bin .and .W64 (.var 4) (.var 4)) (.lit 0), true)], S0, .at 677⟩,
        ⟨[(.and (.not (.cmp .ult .W64 (.var 4) (.lit 24))) (.not (.cmp .eq .W64 (.var 4) (.lit 24))), true),
            (.cmp .eq .W64 (.bin .and .W64 (.var 4) (.var 4)) (.lit 0), false)], S1, .at 26⟩,
        ⟨[(.and (.not (.cmp .ult .W64 (.var 4) (.lit 24))) (.not (.cmp .eq .W64 (.var 4) (.lit 24))), false),
            (.cmp .eq .W64 (.bin .and .W64 (.var 4) (.var 4)) (.lit 0), false)], S2, .at 19⟩] ∧
    writesWithin S2 L6 = true ∧ edgeOk2 [] (c10 t) (c19 t) 7 S2 L6 = true := by
  cases t
  · exact ⟨_, _, _, v10N, by decide +kernel⟩
  · exact ⟨_, _, _, v10S, by decide +kernel⟩

theorem walk_D19 (t : Bool) : ∃ S0 S1, run code jt cuts 20 (afterDiv 25 26 (c19 t).S) =
      some [⟨[(.or (.cmp .ult .W64 (.var 4) (.lit 24)) (.cmp .eq .W64 (.var 4) (.lit 24)), true)], S0,
          .call "malloc" 36⟩,
        ⟨[(.or (.cmp .ult .W64 (.var 4) (.lit 24)) (.cmp .eq .W64 (.var 4) (.lit 24)), false)], S1, .at 39⟩] ∧
    writesWithin S0 L6 = true ∧ S0.reg .rsp = some (.ptr 6 0) ∧
      S0.reg .rdi = some (.bin .mul .W64 (.un .trunc .W32 (.var 25)) (.lit 102400)) ∧
      callOk2 σ36 [(.rax, 22)] [] (c19 t) (c36 t) 7 S0 L6 [] [] = true := by
  cases t
  · exact ⟨_, _, vD19N, by decide +kernel⟩
  · exact ⟨_, _, vD19S, by decide +kernel⟩

theorem walk_36 (t : Bool) : ∃ S0 S1, run code jt cuts (c36 t).i (c36 t).S =
      some [⟨[(.cmp .eq .W64 (.bin .and .W64 (.var 22) (.var 22)) (.lit 0), true)], S0, .at 692⟩,
        ⟨[(.cmp .eq .W64 (.bin .and .W64 (.var 22) (.var 22)) (.lit 0), false)], S1, .at 39⟩] ∧
    (S0.reg .rsp = some (.ptr 6 8) ∧ S0.reg .rdi = some (.lit 8)) ∧ writesWithin S1 L6 = true ∧
      edgeOk2 [] (c36 t) (c39 t) 7 S1 L6 = true := by
  cases t
  · exact ⟨_, _, v36N, by decide +kernel⟩
  · exact ⟨_, _, v36S, by decide +kernel⟩

theorem walk_39 (t : Bool) : ∃ S0, run code jt cuts (c39 t).i (c39 t).S =
      some [⟨[], S0, .call "calloc" 49⟩] ∧
    writesWithin S0 L6 = true ∧ S0.reg .rsp = some (.ptr 6 0) ∧
      S0.reg .rdi = some (.lit 102400) ∧ S0.reg .rsi = some (.lit 1) ∧
      callOk2 [] [(.rax, 23)] [] (c39 t) (c49 t) 7 S0 L6 [] [] = true := by
  cases t
  · exact ⟨_, v39N, by decide +kernel⟩
  · exact ⟨_, v39S, by decide +kernel⟩

theorem walk_49 (t : Bool) : ∃ S0 S1, run code jt cuts (c49 t).i (c49 t).S =
      some [⟨[(.cmp .eq .W64 (.bin .and .W64 (.var 23) (.var 23)) (.lit 0), true)], S0, .at 681⟩,
        ⟨[(.cmp .eq .W64 (.bin .and .W64 (.var 23) (.var 23)) (.lit 0), false)], S1, .call "calloc" 56⟩] ∧
    (S0.reg .rsp = some (.ptr 6 8) ∧ S0.reg .rdi = some (.lit 8)) ∧ writesWithin S1 L6 = true ∧
      S1.reg .rsp = some (.ptr 6 0) ∧ S1.reg .rdi = some (.lit 102400) ∧ S1.reg .rsi = some (.lit 1) ∧
      callOk2 [] [(.rax, 24)] [] (c49 t) (c56 t) 7 S1 L6 [] [] = true := by
  cases t
  · exact ⟨_, _, v49N, by decide +kernel⟩
  · exact ⟨_, _, v49S, by decide +kernel⟩

theorem walk_56 (t : Bool) : ∃ S0 S1, run code jt cuts (c56 t).i (c56 t).S =
      some [⟨[(.cmp .eq .W64 (.bin .and .W64 (.var 24) (.var 24)) (.lit 0), true)], S0, .at 686⟩,
        ⟨[(.cmp .eq .W64 (.bin .and .W64 (.var 24) (.var 24)) (.lit 0), false)], S1, .at 62⟩] ∧
    (S0.reg .rsp = some (.ptr 6 8) ∧ S0.reg .rdi = some (.lit 8)) ∧ writesWithin S1 L6 = true ∧
      edgeOk2 σ62 (c56 t) (c62 t) 7 S1 L6 = true := by
  cases t
  · exact ⟨_, _, v56N, by decide +kernel⟩
  · exact ⟨_, _, v56S, by decide +kernel⟩

theorem walk_617 (t : Bool) : ∃ S0, run code jt cuts (c617 t).i (c617 t).S =
      some [⟨[], S0, .at 452⟩] ∧
    writesWithin S0 L6 = true ∧ edgeOk2 [] (c617 t) (c452 t) 7 S0 L6 = true := by
  cases t
  · exact ⟨_, v617N, by decide +kernel⟩
  · exact ⟨_, v617S, by decide +kernel⟩

theorem walk_452 (t : Bool) : ∃ S0 S1, run code jt cuts (c452 t).i (c452 t).S =
      some [⟨[(.cmp .eq .W64 (.var 39) (lastS t), true)], S0, .at 618⟩,
        ⟨[(.cmp .eq .W64 (.var 39) (lastS t), false)], S1, .at 460⟩] ∧
    writesWithin S0 L6 = true ∧ edgeOk2 [] (c452 t) (c618 t) 7 S0 L6 = true ∧
      writesWithin S1 L6 = true ∧ edgeOk2 σNext (c452 t) (c460 t) 7 S1 L6 = true := by
  cases t
  · exact ⟨_, _, v452N, by decide +kernel⟩
  · exact ⟨_, _, v452S, by decide +kernel⟩

theorem walk_618 (t : Bool) : ∃ S0, run code jt cuts (c618 t).i (c618 t).S =
      some [⟨[], S0, .call "free" 624⟩] ∧
    writesWithin S0 L6 = true ∧ S0.reg .rsp = some (.ptr 6 0) ∧ S0.reg .rdi = some (.var 24) ∧
      callOk2 [] [] [] (c618 t) (c624 t) 7 S0 L6 [] [] = true := by
  cases t
  · exact ⟨_, v618N, by decide +kernel⟩
  · exact ⟨_, v618S, by decide +kernel⟩

theorem walk_624 (t : Bool) : ∃ S0, run code jt cuts (c624 t).i (c624 t).S =
      some [⟨[], S0, .call "free" 626⟩] ∧
    writesWithin S0 L6 = true ∧ S0.reg .rsp = some (.ptr 6 0) ∧ S0.reg .rdi = some (.var 23) ∧
      callOk2 [] [] [] (c624 t) (c626 t) 7 S0 L6 [] [] = true := by
  cases t
  · exact ⟨_, v624N, by decide +kernel⟩
  · exact ⟨_, v624S, by decide +kernel⟩

theorem walk_626 (t : Bool) : ∃ S0, run code jt cuts (c626 t).i (c626 t).S =
      some [⟨[], S0, .ret (.var 16)⟩] ∧
    exitOk 48 (c626 t).toCut S0 (.var 16) [(1, 0, 24)] = true ∧
      writesWithin S0 [(1, 0, 24)] = true ∧ (∀ i < 8, findWrite 1 (0 + i) S0.mem = some (.var 27, i)) ∧
      (∀ i < 8, findWrite 1 (8 + i) S0.mem = some (.var 22, i)) ∧
      ∀ i < 8, findWrite 1 (16 + i) S0.mem = some (.var 27, i) := by
  cases t
  · exact ⟨_, v626N, by decide +kernel⟩
  · exact ⟨_, v626S, by decide +kernel⟩

theorem walk_590 (t : Bool) : ∃ S0 S1 D0 D1 D2, run code jt cuts (c590 t).i (c590 t).S =
      some [⟨[(.cmp .eq .W64 (.bin .shr .W64 (.bin .or .W64 (.var 39) (.var 4)) (.lit 32)) (.lit 0), true)], S0,
          .at 605⟩,
        ⟨[(.cmp .eq .W64 (.bin .shr .W64 (.bin .or .W64 (.var 39) (.var 4)) (.lit 32)) (.lit 0), false)], S1,
            .stuck 597⟩] ∧
    run code jt cuts 606 (afterDiv 40 41 S0) =
      some [⟨[(.cmp .eq .W64 (.var 39) (.lit 24), true)], D0, .at 452⟩,
        ⟨[(.not (.cmp .eq .W64 (.bin .and .W64 (.var 41) (.var 41)) (.lit 0)), true),
            (.cmp .eq .W64 (.var 39) (.lit 24), false)], D1, .at 452⟩,
        ⟨[(.not (.cmp .eq .W64 (.bin .and .W64 (.var 41) (.var 41)) (.lit 0)), false),
            (.cmp .eq .W64 (.var 39) (.lit 24), false)], D2, .call lanesSym 617⟩] ∧
    (S0.reg .rax = some (.un .trunc .W32 (.var 39)) ∧ S0.reg .rbx = some (.var 4) ∧
      S0.reg .rdx = some (.lit 0) ∧ writesWithin S0 [] = true) ∧
    writesWithin D0 L6 = true ∧ edgeOk2 [] (c590 t) (c452 t) 7 D0 L6 = true ∧
    writesWithin D1 L6 = true ∧ edgeOk2 [] (c590 t) (c452 t) 7 D1 L6 = true ∧
    writesWithin D2 L6 = true ∧ D2.reg .rsp = some (.ptr 6 0) ∧
    D2.reg .rdi = some (.var 22) ∧ D2.reg .rsi = some (.var 27) ∧
    D2.reg .rdx = some (.var 40) ∧ D2.reg .rcx = some (.var 23) ∧
    callOk2 [] [] [] (c590 t) (c617 t) 7 D2 L6 [] [] = true := by
  cases t
  · exact ⟨_, _, _, _, _, v590N, vD605N, by decide +kernel⟩
  · exact ⟨_, _, _, _, _, v590S, vD605S, by decide +kernel⟩

/-- Without a slot, from the slice to the first `lanes` call. -/
theorem walk_372N : ∃ S0, run code jt cuts (c372 false).i (c372 false).S =
      some [⟨[], S0, .call lanesSym 429⟩] ∧
    writesWithin S0 L6 = true ∧ S0.reg .rsp = some (.ptr 6 0) ∧
    S0.reg .rdi = some (.var 22) ∧ S0.reg .rsi = some (.var 27) ∧
    S0.reg .rdx = some (.lit 0) ∧ S0.reg .rcx = some (.var 23) ∧
    callOk2 [] [] [] (c372 false) (c429 false) 7 S0 L6 [] [] = true :=
  ⟨_, v372N, by decide +kernel⟩

/-- With a slot, from the slice to the copy into its round `0`. -/
theorem walk_372S : ∃ S0, run code jt cuts (c372 true).i (c372 true).S = some [⟨[], S0, .at 382⟩] ∧
    writesWithin S0 L6 = true ∧ edgeOk2 [] (c372 true) (c382 true) 7 S0 L6 = true :=
  ⟨_, v372S, by decide +kernel⟩

/-- From the copy to the first `lanes` call. -/
theorem walk_420 : ∃ S0, run code jt cuts (c420 true).i (c420 true).S =
      some [⟨[], S0, .call lanesSym 429⟩] ∧
    writesWithin S0 L6 = true ∧ S0.reg .rsp = some (.ptr 6 0) ∧
    S0.reg .rdi = some (.var 22) ∧ S0.reg .rsi = some (.var 27) ∧
    S0.reg .rdx = some (.lit 0) ∧ S0.reg .rcx = some (.var 23) ∧
    callOk2 [] [] [] (c420 true) (c429 true) 7 S0 L6 [] [] = true :=
  ⟨_, v420, by decide +kernel⟩

/-- Without a slot, the rounds, or none (`depth = 24`). -/
theorem walk_429N : ∃ S0 S1, run code jt cuts (c429 false).i (c429 false).S =
      some [⟨[(.cmp .eq .W64 (lastS false) (.lit 0), true)], S0, .at 618⟩,
        ⟨[(.cmp .eq .W64 (lastS false) (.lit 0), false)], S1, .at 460⟩] ∧
    writesWithin S0 L6 = true ∧ edgeOk2 [] (c429 false) (c618 false) 7 S0 L6 = true ∧
    writesWithin S1 L6 = true ∧ edgeOk2 σ460 (c429 false) (c460 false) 7 S1 L6 = true :=
  ⟨_, _, v429N, by decide +kernel⟩

/-- With a slot, the rounds. -/
theorem walk_429S : ∃ S1, run code jt cuts (c429 true).i (c429 true).S =
      some [⟨[], S1, .at 460⟩] ∧
    writesWithin S1 L6 = true ∧ edgeOk2 σ460 (c429 true) (c460 true) 7 S1 L6 = true :=
  ⟨_, v429S, by decide +kernel⟩

end

end ProverAsm.Witness.X64.BlockLanes.Into
