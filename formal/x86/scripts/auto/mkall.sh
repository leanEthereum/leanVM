#!/bin/bash
# Writes formal/x86/X86/Auto/All.lean: every X86/Auto module imported, and checks of the core over them.
cd "$(dirname "$0")/../.."
{ echo "module"; echo
  echo "-- Every X86/Auto module, so that a name clash between two of them fails the build."
  ls X86/Auto/*.lean | grep -v '/All.lean' | sed 's|/|.|g; s|\.lean$||; s|^|public import |'
  cat <<'EOT'

/-! Words that tactic syntax must not reserve as tokens (`walk_open … stops […]`, `auto_to … pre (…)`): user files
name walks' stop lists and definitions so. -/

example (stops pre : Nat) : stops + pre = pre + stops := Nat.add_comm _ _

namespace X86.Auto

/-- `jumpTo` gives `isa::bytes::op`'s hand-written cases. -/
example : ∀ t, t < 7 → BytesOp.jt t = jumpTo X86.Code.F.Bytes_op_53f63224.code X86.Code.F.Bytes_op_53f63224.jumps
    (indJmpAt X86.Code.F.Bytes_op_53f63224.code) ((List.range 6).map BytesOp.tgtL) t := by
  decide +kernel

example (t : Nat) (h1 : t ≠ 1) (hl : t < 3) : t = 0 ∨ t = 2 := by
  cases_lt h : t < 3
  · exact .inl h
  · exact absurd h h1
  · exact .inr h
  · omega

end X86.Auto

namespace X86.Auto.AllCheck

auto_cuts_from [cA] := [X86.Auto.MCGPow.cA]

/-- `auto_cuts_from` adds the templates it is given. -/
example : X86.Auto.Skel.cutEq cA X86.Auto.MCGPow.cA = true := by decide +kernel

end X86.Auto.AllCheck
EOT
} > X86/Auto/All.lean
