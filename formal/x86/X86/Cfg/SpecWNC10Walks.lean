module

public import X86.Cfg.SpecWKit
public import X86.Pilot.NC10Program

/-!
# `FillCtx::fill`'s pool task: each walk's writes

Every walk the task's steps run writes the frame below the return address (region 0, bytes `[0, 384)`) and at most
one other range: a slot of `staged`'s buffer or of a column.
-/

@[expose] public section

namespace X86.Pilot.NC10Walks

open X86.Sym X86.Code.F.New_call_10

theorem w0_w : allWithin (run code jumps [39, 86, 116, 170, 208, 335, 414, 427, 440, 464] 0 S0) [(0, 0, 384)] = true :=
    by
  decide +kernel

end X86.Pilot.NC10Walks

namespace X86.Pilot.NC10TaskWalks

open X86.Sym X86.Code.F.New_call_10
open X86.Pilot.NC10Walks (keeps)

theorem w56a_w : allWithin (run code jumps [39, 61, 86, 116, 170, 208, 335, 414, 427, 440, 464] 56 S56a) [(0, 0, 384)]
    = true := by
  decide +kernel
theorem w61_w : allWithin (run code jumps [39, 61, 86, 116, 170, 208, 335, 414, 427, 440, 464] 61 S61) [(0, 0, 384)] =
    true := by
  decide +kernel
theorem w39b_w : allWithin (run code jumps [39, 86, 116, 170, 208, 335, 414, 427, 440, 464] 39 S39b) [(0, 0, 384)] =
    true := by
  decide +kernel
theorem w464b_w : allWithin (run code jumps [39, 86, 116, 170, 208, 335, 414, 427, 440, 464] 464 S464b) [(0, 0, 384)] =
    true := by
  decide +kernel
theorem w469b_w : allWithin (run code jumps [39, 86, 116, 170, 208, 335, 414, 427, 440, 464] 469 S464b) [(0, 0, 384)] =
    true := by
  decide +kernel

end X86.Pilot.NC10TaskWalks

namespace X86.Pilot.NC10StageWalks

open X86.Sym X86.Code.F.New_call_10

theorem w86_w : allWithin (run code jumps [39, 86, 116, 170, 208, 335, 393, 404, 414, 427, 440, 464] 86 S86) [(0, 0,
    384)] = true := by
  decide +kernel
theorem w404_w : allWithin (run code jumps [39, 86, 116, 170, 208, 335, 393, 404, 414, 427, 440, 464] 404 S404) [(0, 0,
    384)] = true := by
  decide +kernel
theorem w414_w : allWithin (run code jumps [39, 86, 116, 170, 208, 335, 393, 404, 414, 427, 440, 464] 414 S414) [(0, 0,
    384)] = true := by
  decide +kernel
theorem w428_w : allWithin (run code jumps [39, 86, 116, 170, 208, 335, 393, 404, 414, 427, 440, 464] 428 S428) [(0, 0,
    384)] = true := by
  decide +kernel
theorem w440_w : allWithin (run code jumps [39, 86, 116, 170, 208, 335, 393, 404, 414, 427, 440, 464] 440 S440) [(0, 0,
    384), (2, 0, 8)] = true := by
  decide +kernel

end X86.Pilot.NC10StageWalks

namespace X86.Pilot.NC10RowWalks

open X86.Sym X86.Code.F.New_call_10 X86.Pilot.NC10StageWalks

theorem w116_w : allWithin (run code jumps rcuts 116 S116) [(0, 0, 384)] = true := by decide +kernel
theorem w282_w : allWithin (run code jumps rcuts 282 S282) [(0, 0, 384)] = true := by decide +kernel
theorem w283_w : allWithin (run code jumps rcuts 283 S283) [(0, 0, 384)] = true := by decide +kernel
theorem w295_w : allWithin (run code jumps rcuts 295 S295) [(0, 0, 384)] = true := by decide +kernel
theorem w310_w : allWithin (run code jumps rcuts 310 S310) [(0, 0, 384)] = true := by decide +kernel
theorem w393_w : allWithin (run code jumps rcuts 393 S393) [(0, 0, 384)] = true := by decide +kernel

end X86.Pilot.NC10RowWalks

namespace X86.Pilot.NC10RowLoopWalks

open X86.Sym X86.Code.F.New_call_10 X86.Pilot.NC10StageWalks X86.Pilot.NC10RowWalks

theorem w170_w : allWithin (run code jumps rcuts 170 S170) [(0, 0, 384), (3, 0, 8)] = true := by decide +kernel
theorem w208_w : allWithin (run code jumps rcuts 208 S208) [(0, 0, 384), (3, 0, 8)] = true := by decide +kernel

end X86.Pilot.NC10RowLoopWalks

namespace X86.Pilot.NC10RowHeadWalks

open X86.Sym X86.Code.F.New_call_10 X86.Pilot.NC10StageWalks X86.Pilot.NC10RowWalks X86.Pilot.NC10RowLoopWalks

theorem w129_w : allWithin (run code jumps rcuts 129 S129) [(0, 0, 384)] = true := by decide +kernel
theorem w157_w : allWithin (run code jumps rcuts 157 S157) [(0, 0, 384), (2, 0, 16)] = true := by decide +kernel

end X86.Pilot.NC10RowHeadWalks

namespace X86.Pilot.NC10RowDWalks

open X86.Sym X86.Code.F.New_call_10 X86.Pilot.NC10StageWalks X86.Pilot.NC10RowWalks X86.Pilot.NC10RowPre

theorem w217_w : allWithin (run code jumps dcuts 217 S217) [(0, 0, 384)] = true := by decide +kernel
theorem w232_w : allWithin (run code jumps dcuts 232 S232) [(0, 0, 384)] = true := by decide +kernel
theorem w248_w : allWithin (run code jumps dcuts 248 S248) [(0, 0, 384)] = true := by decide +kernel
theorem w255_w : allWithin (run code jumps dcuts 255 S255) [(0, 0, 384)] = true := by decide +kernel
theorem w264_w : allWithin (run code jumps (dcuts ++ [272]) 264 S264) [(0, 0, 384), (2, 0, 8)] = true := by
  decide +kernel
theorem w272_w : allWithin (run code jumps dcuts 272 S272) [(0, 0, 384)] = true := by decide +kernel
theorem w335_w : allWithin (run code jumps dcuts 335 S335) [(0, 0, 384)] = true := by decide +kernel
theorem w348_w : allWithin (run code jumps dcuts 348 S348) [(0, 0, 384)] = true := by decide +kernel
theorem w357_w : allWithin (run code jumps dcuts 357 S357) [(0, 0, 384), (2, 0, 16)] = true := by decide +kernel
theorem w357j_w : allWithin (run code jumps dcuts 357 S357j) [(0, 0, 384), (2, 0, 16)] = true := by decide +kernel
theorem w380_w : allWithin (run code jumps dcuts 380 S380) [(0, 0, 384), (1, 0, 16)] = true := by decide +kernel

end X86.Pilot.NC10RowDWalks

end
