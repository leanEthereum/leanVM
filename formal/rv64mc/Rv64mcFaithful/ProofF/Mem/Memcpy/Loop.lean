/-
  Rv64mcFaithful.ProofF.Mem.Memcpy.Loop

  The destination's doublewords from a misaligned source: from the stack slot holding the bytes from `o` on of the
  first source doubleword (labels 34 and 68, program counters 68 and 136, `prev_ok`), the loop (label 75, program
  counter 150) reassembling each destination doubleword but the last from two source doublewords
  (`extractByte_shr_or_shl`), with the bytes left as its measure, then the last one (`partial_ok`).

  ## Main definitions

  * `BInv`, `FirstC`

  ## Main results

  * `loopB_ok`, `prev_ok`
-/

import Rv64mcFaithful.ProofF.Mem.Memcpy.Last

namespace Rv64mc.ProofF.Mem.Memcpy

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Tactic Rv64mc.ProofF.Shared
open Rv64mc.Proof.Runtime.CopyT (bat extractByte_getMem extractByte_shr_or_shl shamt toNat_shl3)
open Rv64mc.GenF.CompilerBuiltins.Mem.Memcpy (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame} {regs : Reg → Word} {m : MachineState}

/-- The misaligned doublewords' loop at its head, `k` bytes of the destination's doublewords left, at least two of
them: `x6` the source doubleword `x5` was loaded from, `o` bytes below the next source byte. -/
def BInv (env : EnvH) (ret top : Word) (regs : Reg → Word) (m : MachineState) (o k : Nat) (r : Reg → Word)
    (M : MachineState) : Prop :=
  ∃ j, Regs ret top regs r ∧ CopyInv env top (regs .x10) (regs .x11) (regs .x12).toNat m M j ∧
    (r .x14).toNat = (regs .x10).toNat + j ∧ (r .x14).toNat % 8 = 0 ∧
    (r .x13).toNat = (regs .x10).toNat + j + k ∧ k % 8 = 0 ∧ 16 ≤ k ∧ j + k ≤ (regs .x12).toNat ∧
    (r .x6).toNat + o = (regs .x11).toNat + j ∧ (r .x6).toNat % 8 = 0 ∧
    (∀ t, o ≤ t → t < 8 → extractByte (r .x5) t = bat m ((r .x6).toNat + t)) ∧
    (r .x17).toNat = 8 * o ∧ (r .x7 &&& 63#64).toNat = 64 - 8 * o ∧ (r .x16).toNat = o ∧
    (r .x11).toNat % 8 = o ∧ (r .x11).toNat + (r .x15).toNat = (regs .x11).toNat + j + k ∧
    (r .x12).toNat % 8 = (regs .x12).toNat - (j + k)

/-- The doublewords of a misaligned source, each reassembled from two source doublewords. -/
theorem loopB_ok (hp : p[i]? = some (tmpl L)) (F : Fx env top (regs .x10) (regs .x11) (regs .x12).toNat m)
    (hk : CopyCont env p Q ret top rest regs m) (hsp : regs .x2 = top) {o : Nat} (ho1 : 0 < o) (ho8 : o < 8) :
    ∀ k r M, BInv env ret top regs m o k r M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 150, ret, top⟩ :: rest, r, M⟩ := by
  refine Total.loop (I := rvIsa) (BInv env ret top regs m o) fun k r M
    ⟨j, hR, hI, h14, ha14, h13, hk8, hk16, hjk, h6, ha6, h5, h17, h7, h16, h11o, h11, h12⟩ ih => ?_
  copy_facts F hI.1
  have hN := F.nums
  have h6' : (r .x6 + 8#64).toNat = (r .x6).toNat + 8 := toNat_add_ofNat (by omega)
  have h14' : (r .x14 + 8#64).toNat = (r .x14).toNat + 8 := toNat_add_ofNat (by omega)
  have h14'' : (r .x14 + 16#64).toNat = (r .x14).toNat + 16 := toNat_add_ofNat (by omega)
  have s1 := (shamt h17 ho1 ho8).1
  have hcur : ∀ t, t < 8 → extractByte (M.getMem (r .x6 + 8#64)) t = bat m ((r .x6).toNat + 8 + t) := by
    intro t ht
    rw [extractByte_getMem (by rw [h6']; omega) ht, h6']; exact F.read hI (by omega) (by omega) (by omega)
  have hv : ∀ t, t < 8 → extractByte (M.getMem (r .x6 + 8#64) <<< (r .x7 &&& 63#64).toNat |||
      r .x5 >>> (r .x17 &&& 63#64).toNat) t = bat m ((regs .x11).toNat + j + t) := by
    intro t ht
    rw [s1, h7, BitVec.or_comm, extractByte_shr_or_shl _ _ o t ho1 ho8 ht]
    split
    · rw [h5 _ (by omega) (by omega)]; congr 1; omega
    · rw [hcur _ (by omega)]; congr 1; omega
  have hI' := hI.word F.toCopyFx h14 ha14 (by omega) hv
  clear hv s1
  hide hG := [hR, hI, h13, hk8, h5, h17, h7, h16, h11o, h11, h12, hN, hk, F, ih, hcur, hI']
  rv_symTH hp stop [170]
  all_goals obtain ⟨hR, hI, h13, hk8, h5, h17, h7, h16, h11o, h11, h12, hN, hk, F, ih, hcur, hI'⟩ := hG trivial
  all_goals first
    | (have hc' := BitVec.lt_def.1 hc
       rw [h14'', h13] at hc'
       refine ih (k - 8) _ _ (by omega) ⟨j + 8, by regs_ok hR, hI', ?_, ?_, ?_, by omega, by omega, by omega, ?_, ?_,
         ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
       any_goals (tnorm; assumption)
       any_goals (tnorm; omega)
       · intro t ht1 ht2; tnorm; rw [h6']; exact hcur t ht2)
    | (have hc' := BitVec.le_def.1 hc
       rw [h14'', h13] at hc'
       refine partial_ok hp F hk hsp (j := j + 8) (o := o) (by regs_ok hR) hI'
         ⟨ho1, ho8, ?_, ?_, ?_, by omega, by omega, ?_, ?_, ?_, ?_, ?_⟩ ?_ ?_ ?_
       any_goals (tnorm; assumption)
       any_goals (tnorm; omega)
       · intro t ht1 ht2; tnorm; rw [hcur t ht2]; congr 1; omega)

/-- **What the parts of the first source doubleword's copy share**, `j` bytes copied, `o` the source's misalignment
and `N` the bytes of the destination's doublewords: `x14` and `x13` their start and end, `x11` the next source byte,
`x16 = o`, `x15 = N`, and what the last bytes need (`x12`). -/
structure FirstC (regs : Reg → Word) (j o N : Nat) (r : Reg → Word) : Prop where
  ho1 : 0 < o
  ho8 : o < 8
  h14 : (r .x14).toNat = (regs .x10).toNat + j
  ha14 : (r .x14).toNat % 8 = 0
  h13 : (r .x13).toNat = (regs .x10).toNat + j + N
  hN8 : N % 8 = 0
  hNk : 8 ≤ N
  hjN : j + N ≤ (regs .x12).toNat
  h11 : (r .x11).toNat = (regs .x11).toNat + j
  h16 : (r .x16).toNat = o
  h11o : ((regs .x11).toNat + j) % 8 = o
  h15 : (r .x15).toNat = N
  h12 : (r .x12).toNat % 8 = (regs .x12).toNat - (j + N)

theorem FirstC.upd {j o N : Nat} {r : Reg → Word} (h : FirstC regs j o N r) {d : Reg}
    (hd : d ∈ [.x5, .x6, .x7, .x17, .x28, .x29]) (v : Word) : FirstC regs j o N (updReg r d v) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> cases h <;> constructor <;>
    (try simp only [Lprog.updReg_apply, reduceCtorEq, ↓reduceIte]) <;> assumption

/-- `FirstC` through the parts' writes of scratch registers. -/
scoped macro "firstc_ok " h:term : tactic => `(tactic| ((repeat (apply FirstC.upd _ (by decide))) <;> exact $h))

/-- After the first source doubleword's copy into the stack slot (at either of the two copies of this block): the
slot holds its bytes from `o` on. -/
theorem prev_ok (hp : p[i]? = some (tmpl L)) (F : Fx env top (regs .x10) (regs .x11) (regs .x12).toNat m)
    (hk : CopyCont env p Q ret top rest regs m) (hsp : regs .x2 = top) {pc j o N : Nat} (hpc : pc = 68 ∨ pc = 136)
    {r : Reg → Word} {M : MachineState}
    (hR : Regs ret top regs r) (hI : CopyInv env top (regs .x10) (regs .x11) (regs .x12).toNat m M j)
    (C : FirstC regs j o N r)
    (hS : ∀ t, o ≤ t → t < 8 → bat M (top.toNat - 8 + t) = bat m ((regs .x11).toNat + j - o + t)) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, pc, ret, top⟩ :: rest, r, M⟩ := by
  obtain ⟨ho1, ho8, h14, ha14, h13, hN8, hNk, hjN, h11, h16, h11o, h15, h12⟩ := C
  copy_facts F hI.1
  have hN := F.nums
  have hs8 := slot_addr hR.2.1 (by omega)
  have h17 := toNat_shl3 (x := r .x16) (by omega)
  rw [h16] at h17
  have h6 : (r .x11 - r .x16).toNat = (regs .x11).toNat + j - o := by rw [BitVec.toNat_sub]; omega
  have h14' : (r .x14 + 8#64).toNat = (r .x14).toNat + 8 := toNat_add_ofNat (by omega)
  have h5 : ∀ t, o ≤ t → t < 8 → extractByte (M.getMem (r .x2 + 8#64)) t =
      bat m ((r .x11 - r .x16).toNat + t) := by
    intro t ht1 ht2
    rw [extractByte_getMem (by rw [hs8]; omega) ht2, hs8, hS t ht1 ht2, h6]
  have s2 := (shamt h17 ho1 ho8).2
  clear hS
  hide hG := [hR, hI, h14, ha14, h13, hN8, hNk, hjN, h11, h16, h11o, h15, h12, h17, h6, h14', h5, s2, hk, F, hdw,
    hsw, hN]
  rcases hpc with rfl | rfl <;> rv_symTH hp stop [150, 170]
  all_goals obtain ⟨hR, hI, h14, ha14, h13, hN8, hNk, hjN, h11, h16, h11o, h15, h12, h17, h6, h14', h5, s2, hk, F,
    hdw, hsw, hN⟩ := hG trivial
  all_goals first
    | (have hc' := BitVec.le_def.1 hc
       rw [h14', h13] at hc'
       refine partial_ok hp F hk hsp (j := j) (o := o) (by regs_ok hR) hI
         ⟨ho1, ho8, ?_, ?_, ?_, by omega, by omega, ?_, ?_, ?_, ?_, ?_⟩ ?_ ?_ ?_
       any_goals (tnorm; assumption)
       any_goals (tnorm; omega)
       · intro t ht1 ht2; tnorm; rw [h5 t ht1 ht2, h6])
    | (have hc' := BitVec.lt_def.1 hc
       rw [h14', h13] at hc'
       refine loopB_ok hp F hk hsp ho1 ho8 N _ _ ⟨j, by regs_ok hR, hI, ?_, ?_, ?_, hN8, by omega, hjN, ?_, ?_, ?_, ?_,
         ?_, ?_, ?_, ?_, ?_⟩
       any_goals (tnorm; assumption)
       all_goals (tnorm; omega))

end Rv64mc.ProofF.Mem.Memcpy
