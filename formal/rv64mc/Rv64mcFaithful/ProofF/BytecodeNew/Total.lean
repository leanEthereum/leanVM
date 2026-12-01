/-
  Rv64mcFaithful.ProofF.BytecodeNew.Total

  **`Bytecode::new`'s contract closed end to end.** `newContractT_total`: any function with `Bytecode::new`'s
  template meets the exact-stop `NewContractT` from its callees' contracts and `TAG`'s two words in `env.data` (one
  block's statement by `Blk.blockStmt`, the rest by `Front.newContractT_of_block`); `newContract_total` is its
  no-abort form. `newContractT_image`: function `Idx.Verifier.Bytecode.Bytecode.New` of the faithful image meets it at
  the stack `needNew`, from the image's allocator, `TAG` in `env.data`, and the contracts of three callees outside the
  allocator only (`memcpy` as `MemcpyGH`, `memset`, `keccak_hash`); the pilot's `MemcpyH`, which the allocator's and
  the blocks' proofs take, follows from `MemcpyGH` (`memcpyH_of_G`), the allocator's contracts come from
  `Alloc.alloc_image_m`, `halt`'s from `Alloc.Halt.halt_image`, the link's facts from `GenF`, and `TAG`'s place
  (above the heap, below the stack) from the image's allocator's `AllocEnv.Ok`. `newContract_image` is the no-abort
  form (`NewContract`), `newContractTH_image` the total form (`ContractTH`, stopping only without `Room` for `newP`).

  `envT` is an environment with the image's allocator whose static data are the image's words that the remaining
  callees' code and `Bytecode::new` read: `TAG`'s two (`out/genF.elf` at `0xa0000fc0`: `"leanvm-v1"`) and
  `keccak_f`'s three tables (the round constants at `0xa00013d8`, the lane permutation at `0xa0000818`, the rotation
  offsets at `0xa00008e0`), each as the image holds it. It shows that the hypotheses of `newContract_image` that are
  not callee contracts hold together with those static data, and that its `Static` holds of a memory (`envT_ok`,
  `envT_static`). It does not show that the callee contracts (`MemcpyGH`, `MemsetH`, `KeccakH`) hold in it: they stay
  hypotheses.

  ## Main definitions

  * `needNew`, `tblW`, `dataT`, `envT`, `memT`

  ## Main results

  * `newContractT_total`, `newContract_total`, `memcpyH_of_G`
  * `newContractT_image`, `newContract_image`, `newContractTH_image`, `envT_ok`, `envT_static`
-/

import Rv64mcFaithful.ProofF.BytecodeNew.Block
import Rv64mcFaithful.ProofF.Alloc.ImageM
import Rv64mc.GenF.Link.Verifier.Bytecode
import Rv64mc.GenF.Link.Verifier.Hash

namespace Rv64mc.ProofF.BytecodeNew

open RiscvZkvm.Rv64 Lprog Lprog.RiscV MachineChecked.RiscV.Lift Rv64mc.Heap Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Alloc.Hyps (GrowOneSpecT RustAllocSpecT DoReserveSpecT)
open Rv64mc.ProofF.Alloc.AllocateFirstFit (AffSpecT)
open Rv64mc.ProofF.Alloc.Deallocate (DeallocSpecTC)
open Rv64mc.GenF.Verifier.Bytecode.Bytecode.New (Link tmpl)
open Rv64mc.GenF.Verifier.Hash.KeccakF (d_c192_f8e6964a_words d_c200_f4afdee4_words d_c100_179d68cc_words)

/-- **`Bytecode::new`'s exact-stop contract for any function with its template**, from its callees' contracts (the
allocator's included; `needF` is `grow_one (8, 32)`'s need, `needC` `memcpy`'s in the heap), `TAG`'s two words in
`env.data` between the heap's end and the stack, and the allocator at `ALLOCATOR`. -/
theorem newContractT_total {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) (hae : env.alloc = AllocEnv.image) (hD : L.d_ALLOCATOR.addr = 0xa0002008#64)
    (htag0 : (L.d_c9_3a1b317b.addr, 0x762d6d766e61656c#64) ∈ env.data)
    (htag1 : (L.d_c9_3a1b317b.addr + 8#64, 0x31#64) ∈ env.data)
    (htagR : env.alloc.top ≤ L.d_c9_3a1b317b.addr.toNat ∧ L.d_c9_3a1b317b.addr.toNat + 16 ≤ env.stackLimit.toNat)
    (haff : AffSpecT env p L.allocateFirstFit.idx)
    {needS needC needG needK needD needA needR needF needP need : Nat} (hset : MemsetH env p L.memset.idx needS)
    (hcpy : MemcpyH env p L.memcpy.idx needC) (hcpyG : MemcpyGH env p L.memcpy.idx needG)
    (hkec : KeccakH env p L.keccakHash.idx needK) (hdea : DeallocSpecTC env p L.deallocate.idx needD)
    (hhalt : HaltH env p L.halt.idx) (hra : RustAllocSpecT env p L.rustAlloc.idx needA)
    (hres : DoReserveSpecT env p L.doReserveAndHandleGlobal.idx needR)
    (hgF : GrowOneSpecT env 8 32 p L.rawVecFoldRound_GrowOne.idx needF)
    (hgP : GrowOneSpecT env 2 2 p L.rawVecU16_GrowOne.idx needP)
    (hneed : 0x130 + max (Blk.needBlk needS needC needD needA needR needF needP) (max needG needK) ≤ need) :
    NewContractT env p i need := by
  have hA : needA ≤ Blk.needBlk needS needC needD needA needR needF needP := by simp [Blk.needBlk]
  have hD' : needD ≤ Blk.needBlk needS needC needD needA needR needF needP := by simp [Blk.needBlk]
  refine Front.newContractT_of_block hp hL hae hD htag0 htag1 htagR hra hcpyG hkec hdea
    (Blk.blockStmt hp hL hae haff hset hcpy hdea hhalt hra hres hgF hgP) (le_trans (Nat.add_le_add_left ?_ _) hneed)
  exact max_le (le_max_left _ _) (max_le (max_le (le_max_of_le_left hA) (max_le
    (le_max_of_le_right (le_max_left _ _)) (max_le (le_max_of_le_right (le_max_right _ _)) (le_max_of_le_left hD'))))
    (le_max_of_le_right (le_max_left _ _)))

/-- **`Bytecode::new`'s contract for any function with its template**, from its callees' contracts (the allocator's
included), `TAG`'s two words in `env.data` between the heap's end and the stack, and the allocator at `ALLOCATOR`. -/
theorem newContract_total {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) (hae : env.alloc = AllocEnv.image) (hD : L.d_ALLOCATOR.addr = 0xa0002008#64)
    (htag0 : (L.d_c9_3a1b317b.addr, 0x762d6d766e61656c#64) ∈ env.data)
    (htag1 : (L.d_c9_3a1b317b.addr + 8#64, 0x31#64) ∈ env.data)
    (htagR : env.alloc.top ≤ L.d_c9_3a1b317b.addr.toNat ∧ L.d_c9_3a1b317b.addr.toNat + 16 ≤ env.stackLimit.toNat)
    (haff : AffSpecT env p L.allocateFirstFit.idx)
    {needS needC needG needK needD needA needR needF needP need : Nat} (hset : MemsetH env p L.memset.idx needS)
    (hcpy : MemcpyH env p L.memcpy.idx needC) (hcpyG : MemcpyGH env p L.memcpy.idx needG)
    (hkec : KeccakH env p L.keccakHash.idx needK) (hdea : DeallocSpecTC env p L.deallocate.idx needD)
    (hhalt : HaltH env p L.halt.idx) (hra : RustAllocSpecT env p L.rustAlloc.idx needA)
    (hres : DoReserveSpecT env p L.doReserveAndHandleGlobal.idx needR)
    (hgF : GrowOneSpecT env 8 32 p L.rawVecFoldRound_GrowOne.idx needF)
    (hgP : GrowOneSpecT env 2 2 p L.rawVecU16_GrowOne.idx needP)
    (hneed : 0x130 + max (Blk.needBlk needS needC needD needA needR needF needP) (max needG needK) ≤ need) :
    NewContract env p i need :=
  newContract_of_exact
    (newContractT_total hp hL hae hD htag0 htag1 htagR haff hset hcpy hcpyG hkec hdea hhalt hra hres hgF hgP hneed)

/-- **`MemcpyH` follows from `MemcpyGH`** at the same stack, for a heap whose end is 8-aligned: both ranges in the
heap, 8-aligned, make the source readable (in the input and heap window, below the stack window) and the
destination writable (its doublewords in the heap); with `dst` 8-aligned the two write sets are the same, and the
bytes copied are `MemcpyGH`'s first conjunct. -/
theorem memcpyH_of_G {env : EnvH} {p : Lprog (Op Reg) Reg} {i need : Nat} (htop : env.alloc.top % 8 = 0)
    (h : MemcpyGH env p i need) : MemcpyH env p i need := by
  refine Isa.TContract.mono h ?_ ?_ fun _ _ _ _ _ _ _ hs => hs
  · rintro _ top regs m ⟨⟨he, hs, hst, ⟨⟨hd0, hd1, hd8⟩, ⟨hs0, hs1, hs8⟩, hap⟩, hal⟩, hw⟩
    refine ⟨⟨he, hs, hst, ⟨?_, ?_, hap⟩, hal⟩, hw⟩
    · rcases Nat.eq_zero_or_pos (regs .x12).toNat with hn | hn
      · exact .inl hn
      have hge := hw.heap_ge; have hle := hw.heapEnd_le; have hsl := hw.stackLimit_ge
      have hlt := (regs .x11).isLt
      refine .inr ⟨inWindow_iff.2 (.inl ?_), .inl (by omega)⟩
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      omega
    · exact .inr (.inr ⟨by omega, by omega⟩)
  · rintro _ _ regs m r' m' ⟨⟨-, -, -, ⟨⟨-, -, hd8⟩, -⟩, -⟩, -⟩ ⟨⟨ha, hf, hs, hq⟩, hc⟩
    refine ⟨⟨ha, hf.mono fun a hW => ?_, hs, hq.1⟩, hc⟩
    rcases hW with hW | hW
    · exact .inl hW
    · exact .inr ⟨by omega, hW.2⟩

/-- **`Bytecode::new`'s stack**: its frame `0x130` above the most its callees need, from `memcpy`'s (`needG`),
`memset`'s (`needS`) and `keccak_hash`'s (`needK`); the allocator's callees need `224` and `144 + needG`
(`Alloc.alloc_image_m`, `memcpy` there at the same stack as `MemcpyH`). -/
def needNew (needS needG needK : Nat) : Nat :=
  0x130 + max (max 224 (144 + needG)) (max needS (max needG needK))

/-- **`Bytecode::new` of the faithful image meets its exact-stop contract** (`NewContractT`: the result `newRust`'s,
the heap the trace `newFullT`'s, a stop only where `newFullT` fails), on the image's allocator with `TAG`'s two words
(`"leanvm-v1"`) in the static data, from the contracts of `memcpy` (`MemcpyGH`), `memset` and `keccak_hash`. -/
theorem newContractT_image {env : EnvH} (hae : env.alloc = AllocEnv.image)
    (htag0 : (0xa0000fc0#64, 0x762d6d766e61656c#64) ∈ env.data) (htag1 : (0xa0000fc8#64, 0x31#64) ∈ env.data)
    {needS needG needK : Nat}
    (hcpyG : MemcpyGH env (liftProg GenF.fns) GenF.Idx.Memcpy needG)
    (hset : MemsetH env (liftProg GenF.fns) GenF.Idx.Memset needS)
    (hkec : KeccakH env (liftProg GenF.fns) GenF.Idx.Verifier.Hash.KeccakHash needK) :
    NewContractT env (liftProg GenF.fns) GenF.Idx.Verifier.Bytecode.Bytecode.New (needNew needS needG needK) := by
  have hcpy := memcpyH_of_G (by rw [hae]; decide) hcpyG
  obtain ⟨haff, hdea, hra, -, hgro⟩ := Alloc.alloc_image_m env hcpy
  set nA := max 224 (144 + needG) with hnA
  obtain ⟨hgP, -, -, -, hgF, -, -, -, hres⟩ := hgro nA (by omega) (by omega)
  have hok : 0xa0002008 + 48 ≤ env.stackLimit.toNat := by
    have := env.alloc_ok.2.2.2.1; rw [hae] at this; exact this
  refine newContractT_total (L := GenF.Verifier.Bytecode.Bytecode.New.link) GenF.Verifier.Bytecode.Bytecode.New.tmpl_eq
    GenF.Verifier.Bytecode.Bytecode.New.wf hae rfl htag0 htag1 ⟨by rw [hae]; decide, by
      show 0xa0000fc0 + 16 ≤ env.stackLimit.toNat; omega⟩ haff hset hcpy hcpyG hkec (hdea nA (by omega))
    (Alloc.Halt.halt_image env) (hra nA (by omega)) hres hgF hgP ?_
  unfold Blk.needBlk needNew
  omega

/-- **`Bytecode::new` of the faithful image meets its contract** (`NewContract`: no abort under `Room`, the result
`newRust`'s, the heap the trace `newFullT`'s), on the image's allocator with `TAG`'s two words (`"leanvm-v1"`) in
the static data, from the contracts of `memcpy` (`MemcpyGH`), `memset` and `keccak_hash`. -/
theorem newContract_image {env : EnvH} (hae : env.alloc = AllocEnv.image)
    (htag0 : (0xa0000fc0#64, 0x762d6d766e61656c#64) ∈ env.data) (htag1 : (0xa0000fc8#64, 0x31#64) ∈ env.data)
    {needS needG needK : Nat}
    (hcpyG : MemcpyGH env (liftProg GenF.fns) GenF.Idx.Memcpy needG)
    (hset : MemsetH env (liftProg GenF.fns) GenF.Idx.Memset needS)
    (hkec : KeccakH env (liftProg GenF.fns) GenF.Idx.Verifier.Hash.KeccakHash needK) :
    NewContract env (liftProg GenF.fns) GenF.Idx.Verifier.Bytecode.Bytecode.New (needNew needS needG needK) :=
  newContract_of_exact (newContractT_image hae htag0 htag1 hcpyG hset hkec)

/-- **`Bytecode::new` of the faithful image meets its total contract** (`ContractTH`: a stop, `a0 = 2`, only without
`Room` for `newP`; on return the result `newRust`'s and the heap the trace `newFullT`'s, new blocks bounded by the
heap's end), from the same hypotheses as `newContract_image`. -/
theorem newContractTH_image {env : EnvH} (hae : env.alloc = AllocEnv.image)
    (htag0 : (0xa0000fc0#64, 0x762d6d766e61656c#64) ∈ env.data) (htag1 : (0xa0000fc8#64, 0x31#64) ∈ env.data)
    {needS needG needK : Nat}
    (hcpyG : MemcpyGH env (liftProg GenF.fns) GenF.Idx.Memcpy needG)
    (hset : MemsetH env (liftProg GenF.fns) GenF.Idx.Memset needS)
    (hkec : KeccakH env (liftProg GenF.fns) GenF.Idx.Verifier.Hash.KeccakHash needK) (ws : List Word) :
    ContractTH env (liftProg GenF.fns) GenF.Idx.Verifier.Bytecode.Bytecode.New (needNew needS needG needK)
      (NewPre env ws) (NewPost env ws) (fun regs _ a => NewOut regs a) (fun _ _ => newP ws)
      (fun _ _ => env.alloc.top) :=
  newContractTH_of_exact (newContractT_image hae htag0 htag1 hcpyG hset hkec) ws

/-- The words `ws` from `a` on, as static data. -/
def tblW (a : Word) (ws : List Word) : List (Word × Word) :=
  ws.mapIdx fun j w => (a + BitVec.ofNat 64 (8 * j), w)

/-- **The image's static words that `Bytecode::new` and the remaining callees read**: `TAG`'s two, and `keccak_f`'s
round constants (192 bytes), lane permutation (200 bytes) and rotation offsets (100 bytes, the last word's padding
the image's zeros), at their link addresses with the image's words (`GenF`'s `KeccakF` template). `memcpy`, `memset`
and `keccak_hash` read no static data of their own. -/
def dataT : List (Word × Word) :=
  [(0xa0000fc0#64, 0x762d6d766e61656c#64), (0xa0000fc8#64, 0x31#64)] ++
    tblW GenF.Verifier.Hash.KeccakF.link.d_c192_f8e6964a.addr d_c192_f8e6964a_words ++
    tblW GenF.Verifier.Hash.KeccakF.link.d_c200_f4afdee4.addr d_c200_f4afdee4_words ++
    tblW GenF.Verifier.Hash.KeccakF.link.d_c100_179d68cc.addr d_c100_179d68cc_words

/-- `dataT`'s words lie in `[0xa0000818, 0xa0001498)`. -/
theorem dataT_in : ∀ q ∈ dataT, 0xa0000818 ≤ q.1.toNat ∧ q.1.toNat < 0xa0001498 := by
  unfold dataT tblW; decide

/-- An environment with the image's allocator whose static data are `dataT`, the stack from `0xb0000000`. -/
def envT : EnvH where
  Static := fun m => ∀ q ∈ dataT, m.getMem q.1 = q.2
  staticLo := 0xa0000818#64
  staticHi := 0xa0001498#64
  static_frame := fun m m' hk hs q hq => by
    rw [hk _ (dataT_in q hq).1 (dataT_in q hq).2]; exact hs q hq
  data := dataT
  static_data := fun _ hs => hs
  stackLimit := 0xb0000000#64
  alloc := AllocEnv.image
  alloc_ok := by unfold AllocEnv.Ok AllocEnv.image; decide
  alloc_fields := AllocEnv.image_fields
  layout := by unfold AllocEnv.image; decide

/-- **The hypotheses of `newContract_image` that are not callee contracts hold of `envT`**, whose static data hold
`keccak_f`'s tables as well, each word 8-aligned in a window (as `WindowsH.data_ok` asks). -/
theorem envT_ok : envT.alloc = AllocEnv.image ∧ (0xa0000fc0#64, 0x762d6d766e61656c#64) ∈ envT.data ∧
    (0xa0000fc8#64, 0x31#64) ∈ envT.data ∧
    (∀ q ∈ envT.data, inWindow q.1 8 = true ∧ q.1.toNat % 8 = 0) :=
  ⟨rfl, List.mem_cons_self .., List.mem_cons_of_mem _ (List.mem_cons_self ..), by
    show ∀ q ∈ dataT, _; unfold dataT tblW; decide⟩

/-- A memory holding `dataT` and every other word `0`. -/
def memT : MachineState where
  regs := fun _ => 0
  mem := fun a => (dataT.lookup a).getD 0
  code := fun _ => none
  pc := 0

/-- **`envT`'s static data hold of a memory** (`memT`). -/
theorem envT_static : envT.Static memT := by
  show ∀ q ∈ dataT, _
  simp only [memT, MachineState.getMem]; unfold dataT tblW; decide

end Rv64mc.ProofF.BytecodeNew

/-- info: 'Rv64mc.ProofF.BytecodeNew.newContractT_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.BytecodeNew.newContractT_total

/-- info: 'Rv64mc.ProofF.BytecodeNew.newContract_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.BytecodeNew.newContract_total

/-- info: 'Rv64mc.ProofF.BytecodeNew.memcpyH_of_G' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.BytecodeNew.memcpyH_of_G

/-- info: 'Rv64mc.ProofF.BytecodeNew.newContractT_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.BytecodeNew.newContractT_image

/-- info: 'Rv64mc.ProofF.BytecodeNew.newContract_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.BytecodeNew.newContract_image

/-- info: 'Rv64mc.ProofF.BytecodeNew.newContractTH_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.BytecodeNew.newContractTH_image

/-- info: 'Rv64mc.ProofF.BytecodeNew.envT_ok' does not depend on any axioms -/
#guard_msgs in
#print axioms Rv64mc.ProofF.BytecodeNew.envT_ok

/-- info: 'Rv64mc.ProofF.BytecodeNew.envT_static' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.BytecodeNew.envT_static
