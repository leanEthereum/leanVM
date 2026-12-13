/-
  Guest.Functions.VerifySub.Sound

  **`verify_sub` is sound**: a run of its body gives a child proof, read off its valuation,
  the memory and the frame map, that the deferring verifier accepts.
-/

module

import Guest.Functions.Gkr.Vbg
import Guest.Functions.KeccakGkr.VkHolds
import Guest.Functions.KeccakClaims.Sound
import Guest.Functions.Placement.Certify
import Guest.Functions.Tables.VerifyTables.VerifyTables
import Guest.Functions.Ring.Target
import Guest.Functions.Terminal.Holds
import Guest.Functions.Selectors.ColumnSelector
import Guest.Functions.Selectors.SelectorTables
import Guest.Functions.Whir.Sound
import Guest.Functions.VerifySub.Body
public import Guest.CoreData
public import Guest.Functions.VerifySub.SoundOf
public import Guest.Functions.Main.Interface

/-!
# `verify_sub` is sound

`verify_sub_sound_w`: `verify_sub_sound_of` with the soundness of `certify_placement`
(`certify_placement_holds`), `verify_bus_gkr` (`verify_bus_gkr_holds`), `verify_tables`
(`verify_tables_holds`), `keccak_claims` (`keccak_claims_holds`), `verify_keccak`
(`verify_keccak_holds`), `ring_switch_target` (`ring_switch_target_holds`),
`check_opening_terminal` (`check_opening_terminal_holds`) and `open_stacked`
(`open_stacked_sound_w`): for a bytecode of `2^23` words, on a table's reader of a memory
image of at most `2^32` words, under any call relation below `coreProgram.Rel` that unfolds at the
frame map `V`, a run of `verify_sub`'s body under `VerifySubPre` returns nothing, and the deferring
verifier accepts the child proof `vsBytesOf bytecode rd σ V` for the statement at its arguments:
`Main.SubSoundW bytecode (vsBytesOf bytecode)`.
-/

namespace LeanVM.Guest.Functions.VerifySub

open LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier LeanVM.Parameters Common.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Functions
  Common.Parameters
open Common
open Common.KeccakHash Common.Transcript

@[expose] public section

/-- **`verify_sub`'s callees are sound** on a table's reader of a memory image of at most `2^32`
words holding the window table. -/
theorem vsCallees_of {bytecode : List K} (hbl : bytecode.length = 2 ^ bytecodeVars) {κ : ℕ} (hκ : κ ≤ 32)
    (hκw : winTabBits ≤ κ) (L : MemoryImage κ) (rd : Reader) (hrd : rd = L.read) :
    VsCallees bytecode rd :=
  ⟨Tables.certify_placement_holds hκ L rd hrd, Tables.verify_bus_gkr_holds hκ L rd hrd,
    Tables.verify_tables_holds hκ L hrd bytecode hbl, keccak_claims_holds rd,
    verify_keccak_holds hκ hκw L hrd, ring_switch_target_holds,
    check_opening_terminal_holds Tables.column_selector_holds Tables.selector_tables_holds hκ L rd hrd⟩

theorem winTab_of_pre {κ : ℕ} (hκ : κ ≤ 32) (L : MemoryImage κ) {rd : Reader}
    (hrd : rd = L.read) {σ : Val}
    (hpre : VerifySubPre rd ((fn% «verify_sub»).params.map σ)) : winTabBits ≤ κ := by
  have hwin : ExpWinTab rd (σ (.n 4)) := by
    have h : ExpTables rd (σ (.n 4)) ∧ ExpWinTab rd (σ (.n 4)) ∧ ExpSplitTab rd (σ (.n 4)) := by
      simpa [VerifySubPre, vs_params] using hpre
    exact h.2.1
  exact winTab_kappa hκ L (by rw [← hrd]; exact hwin)

/-- **`verify_sub` is sound**, its child proof read off its valuation, the memory and the frame
map. -/
theorem verify_sub_sound_w (bytecode : List K) :
    Main.SubSoundW bytecode (vsBytesOf bytecode) := by
  intro hbl κ L hκ rd hrd C V hU hLe σ rets hb hpre
  exact verify_sub_sound_of Whir.open_stacked_sound_w bytecode hbl L hκ rd hrd
    (vsCallees_of hbl hκ (winTab_of_pre hκ L hrd hpre) L rd hrd) C V hU hLe σ rets hb hpre

/-- **The deferring verifier's typed run accepts what `verify_sub` read**, no scalar left. -/
theorem verify_sub_typed (bytecode : List K)
    (hbl : bytecode.length = 2 ^ bytecodeVars) {κ : ℕ} (L : MemoryImage κ) (hκ : κ ≤ 32)
    (rd : Reader) (hrd : rd = L.read)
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
    verify_sub_run_of Whir.open_stacked_sound_w bytecode hbl L hκ rd hrd
    (vsCallees_of hbl hκ (winTab_of_pre hκ L hrd hpre) L rd hrd) C V hU hLe σ rets hb hpre
  exact ⟨fresh, pi, iv, st', hrun, hst⟩

end
end LeanVM.Guest.Functions.VerifySub
