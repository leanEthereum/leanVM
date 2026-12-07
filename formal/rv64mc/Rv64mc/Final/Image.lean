/-
  Rv64mc.Final.Image

  The kernel's checks on `image`, the image `ImageOfElf` reads from `out/gen.elf` when `Rv64mc/Gen/Image.lean` is
  built. No Lean fact ties `out/gen.elf` to `image.sha256`: its hash is a comment of `Gen/Image.lean`, and
  `scripts/regen.sh --check` compares the ELF with it. The checks: every code word is an instruction the machine runs
  (`allDecode`), `Loaded` is satisfiable for every input that fits (`loaded_nonempty`), machine-checked's functions
  are the image's (`wordsIn`), and `_start` sits at the entry. The end theorems take these as facts about the image.
-/

import Rv64mc.Final.ImageChecks
import Rv64mc.Gen.Image
import Rv64mc.Gen.Link.Misc

namespace Rv64mc.Gen

open RiscvZkvm.Rv64 RiscvZkvm.Interpreter MachineChecked.RiscV.Lift Tools.ToLean

kernel_eq all_decode_check : (image.code.all fun w => Runnable (decode w)) = true

kernel_eq wf_check : image.wfCheck = true

kernel_eq words_in_check : wordsInCheck image words = true

kernel_eq entry_check : (Start.link.base == image.entry) = true

/-- Every code word of the image is an instruction the machine runs. -/
theorem allDecode : AllDecode image := allDecode_of_all all_decode_check

/-- Every input that fits can be loaded beside the image. -/
theorem loaded_nonempty (ws : List Word) (h : ws.length ≤ inputCapacity) : ∃ s, Loaded image ws s :=
  loaded_exists (Image.wf_of_check wf_check) ws h

/-- machine-checked's functions are the image's. -/
theorem wordsIn : WordsIn image words := wordsIn_of_check words_in_check

end Rv64mc.Gen

/-- info: 'Rv64mc.Gen.allDecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Gen.allDecode

/-- info: 'Rv64mc.Gen.loaded_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Gen.loaded_nonempty

/-- info: 'Rv64mc.Gen.wordsIn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Gen.wordsIn
