/-
  Rv64mcFaithful.Image

  The faithful image's checks (`guest/`, `GenF.image`, read by `ImageOfElf` from `out/genF.elf` when
  `Rv64mc/GenF/Image.lean` is built), the kernel evaluating each on the image as `Final/End.lean` does for today's.
  No Lean fact ties `out/genF.elf` to `imageF.sha256`: its hash is a comment of `GenF/Image.lean`, and
  `scripts/regen.sh --check` is what checks the ELF against it. The checks: every code word is
  an instruction the machine runs (`allDecode`), `Loaded` is satisfiable for every input that fits
  (`loaded_nonempty`), machine-checked's functions are the image's (`wordsIn`), and `_start` sits at the entry.
  No end theorem is about this image yet; its end theorems will take these in place of `Final/End.lean`'s.

  The switch, once they are proved, is one commit: `regen.sh` writes this image under the legacy names (namespace
  `Rv64mc.Gen`, image `Rv64mc.image`, `out/gen.elf`, `image.sha256`), the faithful proofs' `GenF` becomes `Gen`,
  `guest-legacy/`, its scripts and the proofs about its image go, and this module joins `Rv64mc`. `EndStatement.lean`
  names no ELF: its statements take an image, and the end theorems' `Rv64mc.image` is `Gen/Image.lean`'s, so the
  statement changes only in its text (the image bullet) and in what the faithful theorems need of it
  (`maxInputWords`).

  A library of its own (`lake build Rv64mcFaithful`), outside the default target until the switch, so that a checkout
  without `Rv64mc/GenF/` still builds `Rv64mc`.
-/

import Rv64mc.Final.Image
import Rv64mc.GenF.Image
import Rv64mc.GenF.Link.Misc

namespace Rv64mc.GenF

open RiscvZkvm.Rv64 RiscvZkvm.Interpreter MachineChecked.RiscV.Lift Tools.ToLean

kernel_eq all_decode_check : (image.code.all fun w => Runnable (decode w)) = true

kernel_eq wf_check : image.wfCheck = true

kernel_eq words_in_check : wordsInCheck image words = true

kernel_eq entry_check : (Start.link.base == image.entry) = true

/-- Every code word of the faithful image is an instruction the machine runs. -/
theorem allDecode : AllDecode image := allDecode_of_all all_decode_check

/-- Every input that fits can be loaded beside the faithful image. -/
theorem loaded_nonempty (ws : List Word) (h : ws.length ≤ inputCapacity) : ∃ s, Loaded image ws s :=
  loaded_exists (Image.wf_of_check wf_check) ws h

/-- machine-checked's functions are the faithful image's. -/
theorem wordsIn : WordsIn image words := wordsIn_of_check words_in_check

end Rv64mc.GenF

/-- info: 'Rv64mc.GenF.allDecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.GenF.allDecode

/-- info: 'Rv64mc.GenF.loaded_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.GenF.loaded_nonempty

/-- info: 'Rv64mc.GenF.wordsIn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.GenF.wordsIn
