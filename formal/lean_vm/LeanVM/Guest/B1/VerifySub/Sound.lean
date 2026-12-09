/-
  LeanVM.Guest.B1.VerifySub.Sound

  **`verify_sub` is sound**: a run of its body gives a child proof, read off its valuation,
  the memory and the frame map, that the deferring verifier accepts.
-/

module

import LeanVM.Guest.B1.Gkr.Vbg
import LeanVM.Guest.B1.KeccakGkr.VkHolds
import LeanVM.Guest.B1.Placement.Certify
import LeanVM.Guest.B1.Tables.Vt.VerifyTables
import LeanVM.Guest.B1.Ring.Target
import LeanVM.Guest.B1.Shift.Complete
import LeanVM.Guest.B1.Terminal.Holds
import LeanVM.Guest.B1.Selectors.ColumnSelector
import LeanVM.Guest.B1.Selectors.SelectorTables
import LeanVM.Guest.B1.Whir.Sound
import LeanVM.Guest.B1.VerifySub.Body
import LeanVM.Guest.B1.Common.Find
public import LeanVM.Guest.CoreData
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.verify_sub
public import LeanVM.Guest.B1.VerifySub.SoundOf
public import LeanVM.Guest.B1.Main.Interface
public import LeanVM.Guest.B1.Shift.Interface

/-!
# `verify_sub` is sound

`verify_sub_sound_w`: `verify_sub_sound_of` with the soundness of `certify_placement`
(`certify_placement_holds`), `verify_bus_gkr` (`verify_bus_gkr_holds`), `verify_keccak`
(`verify_keccak_holds`), `ring_switch_target` (`ring_switch_target_holds`), `verify_shift`
(`verify_shift_sound` over `shift_round_holds`), `check_opening_terminal`
(`check_opening_terminal_holds`), `verify_tables` (`verify_tables_holds`) and `open_stacked`
(`open_stacked_sound_w`): for a bytecode of `2^23` words, on a table's reader of a memory
image of at most `2^32` words, under any call relation below `coreProgram.Rel` that unfolds at the
frame map `V`, a run of `verify_sub`'s body under `VerifySubPre` returns nothing, and the deferring
verifier accepts the child proof `vsBytesOf bytecode rd σ V` for the statement at its arguments:
`Main.SubSoundW bytecode (vsBytesOf bytecode)`.
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

instance finds_verify_shift : Finds coreProgram fn_idx% «verify_shift» Fn.«verify_shift».core :=
  ⟨coreProgram_find?_at (j := idx% «verify_shift») rfl⟩

instance finds_verify_shift_loop0 :
    Finds coreProgram fn_idx% «verify_shift_loop0» Fn.«verify_shift_loop0».core :=
  ⟨coreProgram_find?_at (j := idx% «verify_shift_loop0») rfl⟩

/-- **`verify_sub`'s callees are sound** on a table's reader of a memory image of at most `2^32`
words holding the window table. -/
theorem vsCallees_of {bytecode : List K} (hbl : bytecode.length = 2 ^ bytecodeVars) {κ : ℕ} (hκ : κ ≤ 32)
    (hκw : winTabBits ≤ κ) (L : MemoryImage κ) (rd : Reader) (hrd : rd.read = L.read) :
    VsCallees bytecode rd :=
  ⟨Tables.certify_placement_holds hκ L rd hrd, Tables.verify_bus_gkr_holds hκ L rd hrd,
    Tables.verify_tables_holds hκ hκw L hrd bytecode hbl,
    verify_shift_sound coreProgram shift_round_holds rd, verify_keccak_holds hκ hκw L hrd,
    ring_switch_target_holds,
    check_opening_terminal_holds Tables.column_selector_holds Tables.selector_tables_holds hκ L rd hrd⟩

theorem winTab_of_pre {κ : ℕ} (hκ : κ ≤ 32) (L : MemoryImage κ) {rd : Reader}
    (hrd : rd.read = L.read) {σ : Val}
    (hpre : VerifySubPre rd ((fn% «verify_sub»).params.map σ)) : winTabBits ≤ κ := by
  have hwin : ExpWinTab rd (σ (.n 4)) := by
    have h : ExpTables rd (σ (.n 4)) ∧ ExpWinTab rd (σ (.n 4)) ∧ ExpSplitTab rd (σ (.n 4)) := by
      simpa [VerifySubPre, vs_params] using hpre
    exact h.2.1
  exact winTab_kappa hκ L (by rw [← hrd]; exact hwin)

/-- **`verify_sub` is sound**, its child proof read off its valuation, the memory and the frame
map. -/
theorem verify_sub_sound_w (bytecode : List K) :
    Main.SubSoundW bytecode (vsBytesOf bytecode) :=
  fun hbl _ L hκ rd hrd hf hrows C V hU hLe σ rets hb hpre ↦
    verify_sub_sound_of Whir.open_stacked_sound_w bytecode hbl L hκ rd hrd hf hrows
      (vsCallees_of hbl hκ (winTab_of_pre hκ L hrd hpre) L rd hrd) C V hU hLe σ rets hb hpre

/-- **The deferring verifier's typed run accepts what `verify_sub` read**, no scalar left. -/
theorem verify_sub_typed (bytecode : List K)
    (hbl : bytecode.length = 2 ^ bytecodeVars) {κ : ℕ} (L : MemoryImage κ) (hκ : κ ≤ 32)
    (rd : Reader) (hrd : rd.read = L.read) (hf : rd.free = false) (hrows : rd.rows ≤ 2 ^ 30)
    (C : CallRel) (V : FrameMap) (hU : UnfoldsV rd C V) (hLe : CallRel.Le C (coreProgram.Rel rd))
    (σ : Val) (rets : List E)
    (hb : Stmt.HoldsList C rd σ (Fn.body fn% «verify_sub») False (fun rs ↦ rs = rets))
    (hpre : VerifySubPre rd ((fn% «verify_sub»).params.map σ)) :
    ∃ (claim : BytecodeClaim) (pi iv : Digest256) (st' : TypedState),
      runTyped (m := Id) keccak256 keccakF1600
        (deferringVerifierProgram claim bytecode pi)
        ⟨⟨keccakF1600 (seedInput iv pi), [], none⟩,
          (vsPiOf rd σ V).scalars, (vsPiOf rd σ V).openings, []⟩ = some (true, st') ∧
      st'.stream = [] := by
  obtain ⟨-, -, -, -, -, -, -, -, iv, pi, fresh, st', -, -, -, -, hrun, hst, -⟩ :=
    verify_sub_run_of Whir.open_stacked_sound_w bytecode hbl L hκ rd hrd hf hrows
      (vsCallees_of hbl hκ (winTab_of_pre hκ L hrd hpre) L rd hrd) C V hU hLe σ rets hb hpre
  exact ⟨fresh, pi, iv, st', hrun, hst⟩

end
end LeanVM.Guest.B1.VerifySub
