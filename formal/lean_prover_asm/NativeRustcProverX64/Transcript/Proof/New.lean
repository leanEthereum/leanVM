module

public import NativeRustcProverX64.Transcript.Proof.NewState
public import NativeRustcProverX64.Transcript.Proof.Rodata
public import NativeProver.Transcript.Bytes
public import NativeRustcX64.Mem
public import NativeRustcX64.KeccakF.Spec

/-!
# `transcript_new` on x86-64

**`new_spec`**: rustc's `transcript_new`, placed anywhere in the program, meets its contract
(`NewPre`, `NewPost`) given the contracts of `memcpy`, `memset` and `keccak_f`: the seed and its
permutation (`lanes_spec`), the state copied out (`copy_spec`), then `b3` pops the callee-saved
registers and returns. The bytes it leaves are a state of the seeded sponge by
`NativeProver.Transcript.holds_seeded`.

**`new_confined`** and **`new_correct`**: the end lemmas of
`ProverAsm.Statement.Transcript.X64`, the contract on the confined entry state
(`returns_of_post`) and its frame (`returns_of_frame`).
-/

namespace NativeRustcProverX64.Transcript

open NativeRustc NativeRustc.Keccak NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Hasher
open NativeRustcX64.Hasher.Finalize (after after_eq stackBelow_toNat)
open ProverAsm.Statement.Transcript ProverAsm.Statement.Transcript.X64
open LeanVM.Protocol LeanVM.Protocol.KeccakHash NativeProver.Transcript
open New

public section

private theorem frame_top {s : BitVec 64} {i : Nat} :
    s - 336#64 + BitVec.ofNat 64 (336 + i) = s + BitVec.ofNat 64 i := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
  have := s.isLt
  omega

/-- **`transcript_new` meets its contract.** -/
theorem new_spec [Host] {k : Nat} (hp : Placed New.code k)
    (hmemcpy : Spec (Labels.label NativeRustcX64.Common.Memcpy.entryLabel) MemcpyPre MemcpyPost)
    (hmemset : Spec (Labels.label NativeRustcX64.Common.Memset.entryLabel) MemsetPre MemsetPost)
    (hkf : Spec (Labels.label NativeRustcX64.Common.KeccakF.entryLabel) KeccakFPre KeccakFPost) :
    Spec (Labels.label New.entryLabel) NewPre NewPost := by
  intro m0 hpre
  have g := geo_of hpre
  have hf := frAt_toNat g
  have hs := g.s
  have hs8 := g.s8
  have hFo : ∀ o, o < 344 → (frAt m0 + BitVec.ofNat 64 o).toNat = (frAt m0).toNat + o :=
    fun o ho ↦ frAt_add g ho
  rw [lbl_entry hp]
  refine NativeRustcX64.Eventually.bind (lanes_spec hp hmemset hkf hpre)
    fun st ⟨hpc, m1, hpro, hfr0, hlanes⟩ ↦ ?_
  obtain ⟨d0, pc⟩ := st
  simp only at hpc
  subst hpc
  refine NativeRustcX64.Eventually.bind (copy_spec hp hmemcpy hpre hpro hfr0)
    fun st ⟨hpc, hfr, spare, hspare, hstate⟩ ↦ ?_
  obtain ⟨d, pc⟩ := st
  simp only at hpc
  subst hpc
  -- The epilogue.
  have hwf : (Env.ofMachine d [(frAt m0, 344)]).WF := wf_frame hpre hfr.kept
  have hbF : (Env.ofMachine d [(frAt m0, 344)]).base 0 = frAt m0 := rfl
  have hm := match_ofMachine (m := d) (regions := [(frAt m0, 344)]) (vars := fun _ ↦ 0) (ret := 0)
    (sregions := [344]) (known := [(.rsp, .ptr 0 8)]) (labels := []) (bounds := [])
    (aliases := []) ⟨rfl, trivial⟩ ⟨by simp only [Sym.eval]; exact hfr.rsp, trivial⟩ trivial
    trivial trivial
  have hslot : ∀ p ∈ slots, (Env.ofMachine d [(frAt m0, 344)]).load 0 p.1 8 = reg m0 p.2 := by
    intro p hpm
    have hle : 320 ≤ p.1 ∧ p.1 + 8 ≤ 336 := by
      simp only [slots, List.mem_cons, List.not_mem_nil, or_false] at hpm
      rcases hpm with h | h <;> rw [h] <;> decide
    rw [Env.load_of_bytesAt (bs := (List.range 8).map (byteOf (reg m0 p.2))) (by simp) ?_,
      ofInt_ofBytes_byteOf]
    intro i hi
    simp only [List.length_map, List.length_range] at hi
    rw [hbF, add_ofNat_add, Env.ofMachine_mem0, hfr.frame g (by omega) (by omega),
      ← add_ofNat_add, hpro.slots p hpm i (by simp [hi])]
  refine exec_then (hb3 hp) run_b3 hwf (fun _ h ↦ nomatch h) hm fun st hm' hpc' ↦ ?_
  rw [← after_eq run_b3] at hm'
  have hreg : ∀ p ∈ slots, reg st.data p.2 = reg m0 p.2 := by
    intro p hpm
    unfold NativeRustcX64.reg
    rw [hm'.regs p.2 (.load 0 p.1 8) ?_]
    · exact hslot p hpm
    rw [after_eq run_b3]
    simp only [slots, List.mem_cons, List.not_mem_nil, or_false] at hpm
    rcases hpm with rfl | rfl <;> rfl
  have hmem' : ∀ p, st.data.dmem.get? p = d.dmem.get? p := fun p ↦
    hm'.get?_mem0 hwf fun ⟨w, hw, _⟩ ↦ by rw [b3_mem] at hw; cases hw
  -- The return address.
  have hmapR : Mapped m0.dmem (spAt m0) 8 := fun i hi ↦ by
    have := mapped_frame hpre (336 + i) (by omega)
    rwa [frAt, frame_top] at this
  have hret : ∀ i < 8, d.dmem.get? (frAt m0 + BitVec.ofNat 64 (336 + i)) =
      m0.dmem.get? (spAt m0 + BitVec.ofNat 64 i) := fun i hi ↦ by
    rw [hfr.frame g (by omega) (by omega), hpro.same _ (by
      rw [frame_iff g, hFo _ (by omega), hf]; omega), frAt, frame_top]
  have hpcR : st.pc = retOf m0 := by
    simp only [PcOk, Sym.eval] at hpc'
    rw [hpc', retOf, loadInt_of_get? _ _ 8
      (fun i ↦ (m0.dmem.get? (spAt m0 + BitVec.ofNat 64 i)).getD 0) (fun i hi ↦ by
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
  have hs624 : (stackBelow m0 newStackSize).toNat = (spAt m0).toNat - 624 :=
    stackBelow_toNat (by show 624 ≤ (spAt m0).toNat; omega)
  refine Eventually.done _ ⟨hpcR, ?_, ?_, ?_, ?_⟩
  · -- RSP 8 above.
    show st.data.regs.get64 .rsp = _
    rw [hm'.regs .rsp _ (by rw [after_eq run_b3]; rfl)]
    simp only [Sym.eval, hbF]
    show frAt m0 + BitVec.ofInt 64 344 = spAt m0 + 8#64
    apply BitVec.eq_of_toNat_eq
    simp only [frAt, BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
    rw [show BitVec.ofInt 64 344 = 344#64 from rfl]
    simp only [BitVec.toNat_ofNat]
    omega
  · -- The state.
    intro ivWords inputWords hiv hinput
    show StateBytes (bytesOf st.data.dmem (fsAt m0) 240) _
    rw [bytesOf_congr (fun i _ ↦ hmem' _), hstate, hlanes, seedBytes,
      show bytesOf m0.dmem (ivAt m0) 32 = _ from hiv,
      show bytesOf m0.dmem (piAt m0) 32 = _ from hinput, ← lanesBytes_seedInput,
      keccakF_lanesBytes, ← lanesBytes_zeroRate]
    exact stateBytes_of_holds (holds_seeded ivWords inputWords) hspare
  · -- Memory outside the state and the stack.
    intro p hp
    change ¬(InRange (fsAt m0) 240 p ∨ InRange (stackBelow m0 newStackSize) 624 p) at hp
    rw [inRange_iff g.f, inRange_iff (by rw [hs624]; omega), hs624] at hp
    rw [hmem' p, same_entry g hpro hfr.same (by omega) (by omega)]
  · -- The registers kept.
    refine ⟨fun r hr ↦ ?_, fun p hp ↦ ?_⟩
    · cases r <;> simp only [calleeSaved, Bool.false_eq_true] at hr
      · exact hreg (320, .rbx) (by simp [slots])
      · exact (Match.reg_atom hm' (by rw [after_eq run_b3]; rfl)).trans (hfr.saved .rbp (by simp))
      · exact (Match.reg_atom hm' (by rw [after_eq run_b3]; rfl)).trans (hfr.saved .r12 (by simp))
      · exact (Match.reg_atom hm' (by rw [after_eq run_b3]; rfl)).trans (hfr.saved .r13 (by simp))
      · exact hreg (328, .r14) (by simp [slots])
      · exact (Match.reg_atom hm' (by rw [after_eq run_b3]; rfl)).trans (hfr.saved .r15 (by simp))
    · rw [hmem' p]
      exact hfr.kept p hp

private theorem length_digestBytes (d : Digest256) : (digestBytes d).length = 32 := by
  rw [show digestBytes d = Native.Keccak.wordsBytes d.toList from rfl,
    Native.Keccak.Proof.length_wordsBytes, Vector.length_toList]

private theorem length_roundConsts : roundConstsSize = 192 := by
  show rcTable.length = 192
  rw [rcTable_eq, show rcBytes = Native.Keccak.wordsBytes LeanVM.Parameters.keccakRC from rfl,
    Native.Keccak.Proof.length_wordsBytes]
  rfl

/-- `transcript_new` seeds the state, from an entry state with every byte outside its regions
unmapped. -/
theorem new_confined : NewConfined := by
  intro h kNew kKeccakF kMemcpy kMemset hNew hKeccakF hMemcpy hMemset iv publicInput m retAddr hyps
  refine ⟨unmapped_confine _ _, ?_⟩
  have hL : @instLabelsOfHost (stripZmmsDfHost h) = @instLabelsOfHost h := stripZmmsDfHost_labels h
  have hspec := @new_spec (stripZmmsDfHost h) _ (hNew.toStripZmmsDf New.code_noZmmsDf)
    (@Mem.Memcpy.memcpy_spec (stripZmmsDfHost h) _
      (hMemcpy.toStripZmmsDf Common.Memcpy.code_noZmmsDf))
    (@Mem.Memset.memset_spec (stripZmmsDfHost h) _
      (hMemset.toStripZmmsDf Common.Memset.code_noZmmsDf))
    (@keccakF_spec (stripZmmsDfHost h) _ (hKeccakF.toStripZmmsDf Common.KeccakF.code_noZmmsDf))
  rw [hL] at hspec
  have hcall := callHyps_confine (regions := newRegions m) hyps.call (by simp) (by simp)
  have hstate := writableBuf_confine (regions := newRegions m) hyps.state (by simp)
  obtain ⟨hiv, hivWrap, hivApart⟩ := readOnlyBuf_confine (regions := newRegions m) hyps.iv
    (by rw [length_digestBytes]; simp)
  obtain ⟨hinput, hinputWrap, hinputApart⟩ := readOnlyBuf_confine (regions := newRegions m)
    hyps.publicInput (by rw [length_digestBytes]; simp)
  rw [length_digestBytes] at hivWrap hivApart hinputWrap hinputApart
  have hivBytes := bytesOf_of_bytesAt hiv
  have hinputBytes := bytesOf_of_bytesAt hinput
  rw [length_digestBytes] at hivBytes hinputBytes
  refine returns_of_post hspec hcall ⟨hcall.stackOk, rcAt_of_callHyps hcall, hstate.1, hstate.2.1,
    fun i hi ↦ ?_, hivWrap, fun i hi ↦ ?_, hinputWrap, hstate.2.2.1, hivApart, hinputApart,
    length_roundConsts ▸ hstate.2.2.2,
    gotAt_confine hyps.gotSlots (by simp)⟩ fun m' ⟨hbytes, hsame, hsaved⟩ ↦
    ⟨⟨_, hbytes iv publicInput hivBytes hinputBytes,
      bytesAt_bytesOf fun i hi ↦ hsaved.2 _ (hstate.1 i hi)⟩, hsame, hsaved⟩
  · rw [hiv i (by rw [length_digestBytes]; exact hi)]; rfl
  · rw [hinput i (by rw [length_digestBytes]; exact hi)]; rfl

/-- `transcript_new` seeds the state: `new_confined` on the whole memory, by the frame of a
restricted run. -/
theorem new_correct : NewCorrect := by
  intro h kNew kKeccakF kMemcpy kMemset hNew hKeccakF hMemcpy hMemset iv publicInput m retAddr hyps
  exact returns_of_frame (fun _ _ hsub h ↦ stateAt_of_memSub hsub h)
    (new_confined hNew hKeccakF hMemcpy hMemset iv publicInput m retAddr hyps).2

end

end NativeRustcProverX64.Transcript
