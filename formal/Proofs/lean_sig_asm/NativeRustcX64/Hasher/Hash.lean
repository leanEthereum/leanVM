module

public import Bridge.NativeRustcX64.Code.Common.Hash.Names
public import Bridge.NativeRustcX64.Code.Common.KeccakF.Names
public import Bridge.NativeRustcX64.Code.Common.Memcpy.Names
public import Bridge.NativeRustcX64.Code.Common.Memset.Names

public import NativeRustcX64.Hasher.HashTail

/-!
# `keccak256::hash` on x86-64

**`hash_spec`**: rustc's `keccak256::hash`, placed anywhere in the program, meets its contract
(`HashPre`, `HashPost`) given the contracts of `memcpy`, `memset` and `keccak_f`: the block
(`block_spec`), its absorption (`final_spec`), then `b3` copies the state's first 32 bytes to the
output (`Keccak.hashBytes`, `hashBytes_short`), pops the callee-saved registers and returns.
-/

namespace NativeRustcX64.Hasher.Hash

open NativeRustc NativeRustc.Keccak NativeRustcX64.Sym NativeRustcX64.Common.Hash
open NativeRustcX64.Hasher.Finalize (after after_eq stackBelow_toNat)

public section

theorem frame_top {s : BitVec 64} {i : Nat} :
    s - 368#64 + BitVec.ofNat 64 (368 + i) = s + BitVec.ofNat 64 i := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
  have := s.isLt
  omega

variable [Host] {k : Nat}

/-- **`keccak256::hash` meets its contract.** -/
theorem hash_spec (hp : Placed code k)
    (hmemcpy : Spec (Kraken.Labels.label! NativeRustcX64.Common.Memcpy.entryLabel) MemcpyPre MemcpyPost)
    (hmemset : Spec (Kraken.Labels.label! NativeRustcX64.Common.Memset.entryLabel) MemsetPre MemsetPost)
    (hkf : Spec (Kraken.Labels.label! NativeRustcX64.Common.KeccakF.entryLabel) KeccakFPre KeccakFPost) :
    Spec (Kraken.Labels.label! NativeRustcX64.Common.Hash.entryLabel) HashPre HashPost := by
  intro m0 hpre
  have g := geo_of hpre
  have hf := frAt_toNat g
  have hs := g.s
  have hs8 := g.s8
  have hFo : ∀ o, o < 376 → (frAt m0 + BitVec.ofNat 64 o).toNat = (frAt m0).toNat + o :=
    fun o ho => frAt_add g ho
  rw [lbl_entry hp]
  refine NativeRustcX64.Eventually.bind (block_spec hp hmemcpy hmemset hpre)
    fun st ⟨hpc, m1, hpro, hfr0, hst⟩ => ?_
  obtain ⟨d, pc⟩ := st
  simp only at hpc
  subst hpc
  refine NativeRustcX64.Eventually.bind (final_spec hp hkf hpre hpro hfr0 hst)
    fun st ⟨hpc, hfr, hstate⟩ => ?_
  obtain ⟨d, pc⟩ := st
  simp only at hpc
  subst hpc
  -- The epilogue.
  have hmapO : Mapped d.dmem (oAt m0) 32 := fun i hi => hfr.kept _ (hpre.2.2.2.2.2.1 i hi)
  have hwf : (Env.ofMachine d [(frAt m0, 376), (oAt m0, 32)]).WF :=
    Env.wf_of ⟨⟨fun i hi => hfr.kept _ (mapped_frame hpre i hi),
      by change (frAt m0).toNat + 376 ≤ 2 ^ 64; omega⟩, ⟨hmapO, g.o⟩, trivial⟩
      (List.pairwise_pair.mpr (by
        show (frAt m0).toNat + 376 ≤ (oAt m0).toNat ∨ (oAt m0).toNat + 32 ≤ (frAt m0).toNat
        have := g.os; omega))
  have hbF : (Env.ofMachine d [(frAt m0, 376), (oAt m0, 32)]).base 0 = frAt m0 := rfl
  have hbO : (Env.ofMachine d [(frAt m0, 376), (oAt m0, 32)]).base 1 = oAt m0 := rfl
  -- The pushed registers are as after the prologue, the return address as at the entry.
  have hhi : ∀ i < 376, 344 ≤ i →
      d.dmem.get? (frAt m0 + BitVec.ofNat 64 i) = m1.dmem.get? (frAt m0 + BitVec.ofNat 64 i) :=
    fun i hi h1 => hfr.same _ (by rw [chgF_iff g, hFo _ hi, hf]; omega)
  have hm := match_ofMachine (m := d) (regions := [(frAt m0, 376), (oAt m0, 32)])
    (vars := fun _ => 0) (ret := 0) (sregions := [376, 32])
    (known := [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0)]) (labels := []) (bounds := []) (aliases := [])
    ⟨rfl, rfl, trivial⟩
    ⟨by simp only [Sym.eval]; exact hfr.rsp,
      by
        simp only [Sym.eval, hbO]
        rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
        exact hfr.rbx, trivial⟩ trivial trivial trivial
  have hslot : ∀ p ∈ slots, (Env.ofMachine d [(frAt m0, 376), (oAt m0, 32)]).load 0 p.1 8 =
      reg m0 p.2 := by
    intro p hpm
    have hle : 344 ≤ p.1 ∧ p.1 + 8 ≤ 368 := by
      simp only [slots, List.mem_cons, List.not_mem_nil, or_false] at hpm
      rcases hpm with h | h | h <;> rw [h] <;> decide
    rw [Env.load_of_bytesAt (bs := (List.range 8).map (byteOf (reg m0 p.2))) (by simp) ?_,
      ofInt_ofBytes_byteOf]
    intro i hi
    simp only [List.length_map, List.length_range] at hi
    rw [hbF, add_ofNat_add, Env.ofMachine_mem0, hhi _ (by omega) (by omega), ← add_ofNat_add,
      hpro.slots p hpm i (by simp [hi])]
  refine exec_then (hb3 hp) run_b3 hwf (fun _ h => nomatch h) hm fun st hm' hpc' => ?_
  rw [← after_eq run_b3] at hm'
  have hreg : ∀ p ∈ slots, reg st.data p.2 = reg m0 p.2 := by
    intro p hpm
    unfold reg
    rw [hm'.regs p.2 (.load 0 p.1 8) ?_]
    · exact hslot p hpm
    rw [after_eq run_b3]
    simp only [slots, List.mem_cons, List.not_mem_nil, or_false] at hpm
    rcases hpm with rfl | rfl | rfl <;> rfl
  have hmem' : ∀ p, ¬((oAt m0).toNat ≤ p.toNat ∧ p.toNat < (oAt m0).toNat + 32) →
      st.data.dmem.get? p = d.dmem.get? p := fun p hp =>
    hm'.get?_mem0 hwf fun hw => hp (written_in (r := 1) rfl b3_mem hw)
  -- The return address.
  have hmapR : Mapped m0.dmem (spAt m0) 8 := fun i hi => by
    have := mapped_frame hpre (368 + i) (by omega)
    rwa [frAt, frame_top] at this
  have hret : ∀ i < 8, d.dmem.get? (frAt m0 + BitVec.ofNat 64 (368 + i)) =
      m0.dmem.get? (spAt m0 + BitVec.ofNat 64 i) := fun i hi => by
    rw [hhi _ (by omega) (by omega), hpro.same _ (by
      rw [frame_iff g, hFo _ (by omega), hf]; omega), frAt, frame_top]
  have hpcR : st.pc = retOf m0 := by
    simp only [PcOk, Sym.eval] at hpc'
    rw [hpc', retOf, loadInt_of_get? _ _ 8 (fun i => (m0.dmem.get? (spAt m0 + BitVec.ofNat 64 i)).getD 0)
      (fun i hi => by
        have := hmapR i hi
        revert this
        cases h : m0.dmem.get? (spAt m0 + BitVec.ofNat 64 i) with
        | none => simp
        | some v => intro _; exact h)]
    unfold Env.load
    rw [hbF]
    simp only [Env.ofMachine_mem0, Option.getD_some]
    congr 3
    apply List.map_congr_left
    intro i hi
    rw [hret i (List.mem_range.mp hi)]
  have hs656 : (stackBelow m0 hashStack).toNat = (spAt m0).toNat - 656 :=
    stackBelow_toNat (by show 656 ≤ (spAt m0).toNat; omega)
  have hhash : hashBytes (bytesOf m0.dmem (reg m0 .rsi) (reg m0 .rdx).toNat) =
      (keccakF (xorBlock (List.replicate 200 0) (finalBlock (input m0)))).take 32 :=
    hashBytes_short (by rw [show bytesOf m0.dmem (reg m0 .rsi) (reg m0 .rdx).toNat = input m0
      from rfl, length_input]; exact g.n)
  refine Eventually.done _ ⟨hpcR, ?_, ?_, ?_, ?_⟩
  · -- RSP 8 above.
    show st.data.regs.get64 .rsp = _
    rw [hm'.regs .rsp _ (by rw [after_eq run_b3]; rfl)]
    simp only [Sym.eval, hbF]
    show frAt m0 + BitVec.ofInt 64 376 = spAt m0 + 8#64
    apply BitVec.eq_of_toNat_eq
    simp only [frAt, BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
    rw [show BitVec.ofInt 64 376 = 376#64 from rfl]
    simp only [BitVec.toNat_ofNat]
    omega
  · -- The digest.
    intro j hj
    have hlen : (hashBytes (bytesOf m0.dmem (reg m0 .rsi) (reg m0 .rdx).toNat)).length = 32 := by
      rw [hhash, List.length_take, keccakF, length_stateBytes]
      rfl
    rw [hlen] at hj
    show st.data.dmem.get? (oAt m0 + BitVec.ofNat 64 j) = _
    rw [hm'.mem 1 (oAt m0) 32 rfl j hj]
    unfold memByte
    rw [b3_out j hj]
    simp only [Sym.eval]
    rw [byteOf_load (by omega) (by omega), hbF, Env.ofMachine_mem0,
      show 144 + 8 * (j / 8) + j % 8 = 144 + j by omega]
    have hget : (stateIn m0 d).getD j 0 = _ := congrArg (·.getD j 0) hstate
    rw [getD_stateIn _ _ (by omega)] at hget
    unfold frByte at hget
    rw [hget, getElem_eq_getD, hhash, Native.Keccak.Proof.getD_take, ite_pos' hj]
  · -- Memory outside the output and the stack.
    intro p hp
    change ¬(InRange (oAt m0) 32 p ∨ InRange (stackBelow m0 hashStack) 656 p) at hp
    rw [inRange_iff g.o, inRange_iff (by rw [hs656]; omega), hs656] at hp
    rw [hmem' p (by omega), hfr.same p (by rw [chgF_iff g]; omega),
      hpro.same p (by rw [frame_iff g]; omega)]
  · -- The registers kept.
    refine ⟨fun r hr => ?_, fun p hp => ?_⟩
    · cases r <;> simp only [calleeSaved, Bool.false_eq_true] at hr
      · exact hreg (344, .rbx) (by simp [slots])
      · exact (Match.reg_atom hm' (by rw [after_eq run_b3]; rfl)).trans (hfr.saved .rbp (by simp))
      · exact (Match.reg_atom hm' (by rw [after_eq run_b3]; rfl)).trans (hfr.saved .r12 (by simp))
      · exact (Match.reg_atom hm' (by rw [after_eq run_b3]; rfl)).trans (hfr.saved .r13 (by simp))
      · exact hreg (352, .r14) (by simp [slots])
      · exact hreg (360, .r15) (by simp [slots])
    · by_cases hpo : (oAt m0).toNat ≤ p.toNat ∧ p.toNat < (oAt m0).toNat + 32
      · exact hm'.kept hwf p (hfr.kept p hp)
      · rw [hmem' p hpo]
        exact hfr.kept p hp

end

end NativeRustcX64.Hasher.Hash
