/-
  Rv64mcFaithful.ProofF.BytecodeNew.Total

  **`Bytecode::new`'s contract closed end to end.** `newContract_total`: any function with `Bytecode::new`'s template
  meets `NewContract` from its callees' contracts and `TAG`'s two words in `env.data` (one block's statement by
  `Blk.blockStmt`, the rest by `Front.newContract_of_block`). `newContract_image`: function
  `Idx.Verifier.Bytecode.Bytecode.New` of the faithful image meets `NewContract` at the stack `needNew`, from the
  image's allocator, `TAG` in `env.data`, and the contracts of three callees outside the allocator only (`memcpy`
  twice, `memset`, `keccak_hash`); the allocator's contracts come from `Alloc.alloc_image_m`, `halt`'s from
  `Alloc.Halt.halt_image`, the link's facts from `GenF`, and `TAG`'s place (above the heap, below the stack) from
  the image's allocator's `AllocEnv.Ok`.

  `envT` is an environment with the image's allocator whose static data are `TAG`'s two words, as the image holds
  them (`out/genF.elf` at `0xa0000fc0`: `"leanvm-v1"`): the hypotheses of `newContract_image` that are not callee
  contracts hold of it, and its `Static` holds of a memory (`envT_ok`, `envT_static`).

  ## Main definitions

  * `needNew`, `envT`

  ## Main results

  * `newContract_total`, `newContract_image`, `envT_ok`, `envT_static`
-/

import Rv64mcFaithful.ProofF.BytecodeNew.Block
import Rv64mcFaithful.ProofF.Alloc.ImageM
import Rv64mc.GenF.Link.Verifier.Bytecode

namespace Rv64mc.ProofF.BytecodeNew

open RiscvZkvm.Rv64 Lprog Lprog.RiscV MachineChecked.RiscV.Lift Rv64mc.Heap Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Alloc.Hyps (GrowOneSpecT RustAllocSpecT DoReserveSpecT)
open Rv64mc.ProofF.Alloc.AllocateFirstFit (AffSpecT)
open Rv64mc.ProofF.Alloc.Deallocate (DeallocSpecTC)
open Rv64mc.GenF.Verifier.Bytecode.Bytecode.New (Link tmpl)

/-- **`Bytecode::new`'s contract for any function with its template**, from its callees' contracts (the allocator's
included), `TAG`'s two words in `env.data` between the heap's end and the stack, and the allocator at `ALLOCATOR`. -/
theorem newContract_total {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) (hae : env.alloc = AllocEnv.image) (hD : L.d_ALLOCATOR.addr = 0xa0002008#64)
    (htag0 : (L.d_c9_3a1b317b.addr, 0x762d6d766e61656c#64) ∈ env.data)
    (htag1 : (L.d_c9_3a1b317b.addr + 8#64, 0x31#64) ∈ env.data)
    (htagR : env.alloc.top ≤ L.d_c9_3a1b317b.addr.toNat ∧ L.d_c9_3a1b317b.addr.toNat + 16 ≤ env.stackLimit.toNat)
    (haff : AffSpecT env p L.allocateFirstFit.idx)
    {needS needC needG needK needD needA needR needM needP need : Nat} (hset : MemsetH env p L.memset.idx needS)
    (hcpy : MemcpyH env p L.memcpy.idx needC) (hcpyG : MemcpyGH env p L.memcpy.idx needG)
    (hkec : KeccakH env p L.keccakHash.idx needK) (hdea : DeallocSpecTC env p L.deallocate.idx needD)
    (hhalt : HaltH env p L.halt.idx) (hra : RustAllocSpecT env p L.rustAlloc.idx needA)
    (hres : DoReserveSpecT env p L.doReserveAndHandleGlobal.idx needR)
    (hgM : GrowOneSpecT env 8 32 p L.rawVecFoldRound_GrowOne.idx needM)
    (hgP : GrowOneSpecT env 2 2 p L.rawVecU16_GrowOne.idx needP)
    (hneed : 0x130 + max (Blk.needBlk needS needC needD needA needR needM needP) (max needG needK) ≤ need) :
    NewContract env p i need := by
  have hA : needA ≤ Blk.needBlk needS needC needD needA needR needM needP := by simp [Blk.needBlk]
  have hD' : needD ≤ Blk.needBlk needS needC needD needA needR needM needP := by simp [Blk.needBlk]
  refine Front.newContract_of_block hp hL hae hD htag0 htag1 htagR hra hcpyG hkec hdea
    (Blk.blockStmt hp hL hae haff hset hcpy hdea hhalt hra hres hgM hgP) (le_trans (Nat.add_le_add_left ?_ _) hneed)
  exact max_le (le_max_left _ _) (max_le (max_le (le_max_of_le_left hA) (max_le
    (le_max_of_le_right (le_max_left _ _)) (max_le (le_max_of_le_right (le_max_right _ _)) (le_max_of_le_left hD'))))
    (le_max_of_le_right (le_max_left _ _)))

/-- **`Bytecode::new`'s stack**: its frame `0x130` above the most its callees need, from `memcpy`'s need in the heap
(`needM`) and in general (`needG`), `memset`'s (`needS`) and `keccak_hash`'s (`needK`); the allocator's callees need
`224` and `144 + needM` (`Alloc.alloc_image_m`). -/
def needNew (needM needS needG needK : Nat) : Nat :=
  0x130 + max (max 224 (144 + needM)) (max needS (max needG needK))

/-- **`Bytecode::new` of the faithful image meets its contract** (`NewContract`: no abort under `Room`, the result
`newRust`'s, the heap the trace `newFullT`'s), on the image's allocator with `TAG`'s two words (`"leanvm-v1"`) in
the static data, from the contracts of `memcpy` (`MemcpyH`, `MemcpyGH`), `memset` and `keccak_hash`. -/
theorem newContract_image {env : EnvH} (hae : env.alloc = AllocEnv.image)
    (htag0 : (0xa0000fc0#64, 0x762d6d766e61656c#64) ∈ env.data) (htag1 : (0xa0000fc8#64, 0x31#64) ∈ env.data)
    {needM needS needG needK : Nat}
    (hcpy : MemcpyH env (liftProg GenF.fns) GenF.Idx.Memcpy needM)
    (hcpyG : MemcpyGH env (liftProg GenF.fns) GenF.Idx.Memcpy needG)
    (hset : MemsetH env (liftProg GenF.fns) GenF.Idx.Memset needS)
    (hkec : KeccakH env (liftProg GenF.fns) GenF.Idx.Verifier.Hash.KeccakHash needK) :
    NewContract env (liftProg GenF.fns) GenF.Idx.Verifier.Bytecode.Bytecode.New (needNew needM needS needG needK) := by
  obtain ⟨haff, hdea, hra, -, hgro⟩ := Alloc.alloc_image_m env hcpy
  set nA := max 224 (144 + needM) with hnA
  obtain ⟨hgP, -, -, -, hgM, -, -, -, hres⟩ := hgro nA (by omega) (by omega)
  have hok : 0xa0002008 + 48 ≤ env.stackLimit.toNat := by
    have := env.alloc_ok.2.2.2.1; rw [hae] at this; exact this
  refine newContract_total (L := GenF.Verifier.Bytecode.Bytecode.New.link) GenF.Verifier.Bytecode.Bytecode.New.tmpl_eq
    GenF.Verifier.Bytecode.Bytecode.New.wf hae rfl htag0 htag1 ⟨by rw [hae]; decide, by
      show 0xa0000fc0 + 16 ≤ env.stackLimit.toNat; omega⟩ haff hset hcpy hcpyG hkec (hdea nA (by omega))
    (Alloc.Halt.halt_image env) (hra nA (by omega)) hres hgM hgP ?_
  unfold Blk.needBlk needNew
  omega

/-- An environment with the image's allocator whose static data are `TAG`'s two words, the stack from
`0xb0000000`. -/
def envT : EnvH where
  Static := fun m => m.getMem 0xa0000fc0#64 = 0x762d6d766e61656c#64 ∧ m.getMem 0xa0000fc8#64 = 0x31#64
  staticLo := 0xa0000fc0#64
  staticHi := 0xa0000fd0#64
  static_frame := fun m m' hk ⟨h0, h1⟩ => ⟨by rw [hk _ (by decide) (by decide)]; exact h0,
    by rw [hk _ (by decide) (by decide)]; exact h1⟩
  data := [(0xa0000fc0#64, 0x762d6d766e61656c#64), (0xa0000fc8#64, 0x31#64)]
  static_data := fun _ ⟨h0, h1⟩ q hq => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact h0
    · exact h1
  stackLimit := 0xb0000000#64
  alloc := AllocEnv.image
  alloc_ok := by unfold AllocEnv.Ok AllocEnv.image; decide
  alloc_fields := AllocEnv.image_fields
  layout := by unfold AllocEnv.image; decide

/-- **The hypotheses of `newContract_image` that are not callee contracts hold of `envT`.** -/
theorem envT_ok : envT.alloc = AllocEnv.image ∧ (0xa0000fc0#64, 0x762d6d766e61656c#64) ∈ envT.data ∧
    (0xa0000fc8#64, 0x31#64) ∈ envT.data :=
  ⟨rfl, List.mem_cons_self .., List.mem_cons_of_mem _ (List.mem_cons_self ..)⟩

/-- A memory with `TAG`'s two words and every other word `0`. -/
def memT : MachineState where
  regs := fun _ => 0
  mem := fun a => if a = 0xa0000fc0#64 then 0x762d6d766e61656c#64 else if a = 0xa0000fc8#64 then 0x31#64 else 0
  code := fun _ => none
  pc := 0

/-- **`envT`'s static data hold of a memory** (`memT`). -/
theorem envT_static : envT.Static memT := by
  constructor <;> simp [memT, MachineState.getMem]

end Rv64mc.ProofF.BytecodeNew

/-- info: 'Rv64mc.ProofF.BytecodeNew.newContract_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.BytecodeNew.newContract_total

/-- info: 'Rv64mc.ProofF.BytecodeNew.newContract_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.BytecodeNew.newContract_image

/-- info: 'Rv64mc.ProofF.BytecodeNew.envT_ok' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.BytecodeNew.envT_ok

/-- info: 'Rv64mc.ProofF.BytecodeNew.envT_static' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.BytecodeNew.envT_static
