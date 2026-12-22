module

public import NativeRustcVmX64.Transcript.Absorb.Exec
public meta import NativeRustcVmX64.Transcript.Absorb.Exec

/-!
# `SpongeW::absorb`'s push and epilogue (x86-64)

**`tail`**: from `NativeRustcVmX64.Vm.SpongeWAbsorb.label_2` with a queue of `n < 4` scalars at the sponge (RBX, RAX =
`n`), the scalar at R15 and its tag in R14, `b3` stores them in slot `n` and increments the count;
`b4` pops the registers and returns.
-/

namespace NativeRustcVmX64.Transcript.Absorb

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.SpongeWAbsorb
open NativeRustcVm.Transcript NativeVm.Model

public section

theorem slots_le : ∀ p ∈ slots, p.1 + 8 ≤ 32 := by native_decide

/-- The absorb's outputs: the sponge and the stack. -/
abbrev Out (m0 : MachineData) (q : BitVec 64) : Prop :=
  NativeRustcVm.InRange (reg m0 .rdi) spongeBytes q ∨
    NativeRustcVm.InRange (stackBelow m0 absorbStack) absorbStack q

variable [Host] {k : Nat}

/-- **The push and the epilogue.** -/
theorem tail (hp : Placed code k) {m0 : MachineData} (hst : StackOk m0 absorbStack)
    (hmap : NativeRustcVm.Mapped m0.dmem (reg m0 .rdi) spongeBytes)
    (hnw : NativeRustcVm.NoWrap (reg m0 .rdi) spongeBytes)
    (hapF : NativeRustcVm.Apart (reg m0 .rdi) spongeBytes (stackBelow m0 32) (32 + 8)) {sp0 : SpongeW}
    {x : EW} (hx : NativeRustcVm.EWAt m0.dmem (reg m0 .rsi) x)
    (hxn : NativeRustcVm.NoWrap (reg m0 .rsi) 24)
    (hxP : NativeRustcVm.Apart (reg m0 .rsi) 24 (reg m0 .rdi) spongeBytes)
    (hxS : NativeRustcVm.Apart (reg m0 .rsi) 24 (stackBelow m0 absorbStack) (absorbStack + 8))
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + NativeRustcVmX64.Vm.SpongeWAbsorb.b3Offset))
    (hf : Frame m0 32 slots 8 st.data)
    (hlt : sp0.pending.size < 4) (hrax : reg st.data .rax = BitVec.ofNat 64 sp0.pending.size)
    (hr14 : reg st.data .r14 = reg m0 .rdx) (hrbx : reg st.data .rbx = reg m0 .rdi)
    (hr15 : reg st.data .r15 = reg m0 .rsi)
    (hsp : SpongeAt st.data.dmem (reg m0 .rdi) sp0)
    (hso : NativeRustcVm.SameOutside m0.dmem st.data.dmem (Out m0)) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = retOf m0 ∧
      rspOf st'.data = rspOf m0 + 8#64 ∧
      SpongeAt st'.data.dmem (reg m0 .rdi)
        { sp0 with pending := sp0.pending.push (x, .ofBitVec (reg m0 .rdx)) } ∧
      NativeRustcVm.SameOutside m0.dmem st'.data.dmem (Out m0) ∧ Saved m0 st'.data) st := by
  set p := reg m0 .rdi with hpdef
  set n := sp0.pending.size with hndef
  let a := reg m0 .rsi
  have hfnw := frame_noWrap (F := 32) hst (by native_decide)
  have hxF := apart_frame hxS hst.1 (show 32 ≤ absorbStack by native_decide)
  have hxs : NativeRustcVm.EWAt st.data.dmem a x := by
    apply NativeRustcVm.BytesAt.of_sameOutside hx hso
    intro i hi h
    rw [NativeRustcVm.length_ewBytes] at hi
    have hq : NativeRustcVm.InRange a 24 (a + BitVec.ofNat 64 i) :=
      inRange_off_self hi (by unfold NativeRustcVm.NoWrap at hxn; omega)
    rcases h with h | h
    · exact not_inRange_of_apart hxP hxn hnw hq h
    · exact not_inRange_of_apart hxS hxn (frame_noWrap hst le_rfl) hq (inRange_mono h (by omega))
  have hwf := frame_wf (m0 := m0) (d := st.data) (F := 32) (rest := [(p, 368), (a, 24)])
    (vars := fun _ ↦ 0) (ret := 0)
    ⟨Mapped.keeps (frame_mapped hst (by native_decide)) hf.kept, hfnw⟩
    (by
      intro b hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl
      · exact ⟨Mapped.keeps hmap hf.kept, hnw⟩
      · exact ⟨hxs.mapped, hxn⟩)
    (List.Pairwise.cons (by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro b (rfl | rfl)
      · exact Apart.symm' hapF
      · exact Apart.symm' hxF) (List.pairwise_pair.mpr (Apart.symm' hxP)))
  let e := frameEnv m0 st.data 32 [(p, 368), (a, 24)]
  have hm : Match e (pushS n) st.data :=
    match_ofMachine ⟨rfl, rfl, rfl, trivial⟩
      ⟨hf.rsp_eval, known_ptr rfl hrbx, hrax, known_ptr rfl hr15, trivial⟩ trivial trivial trivial
  obtain ⟨hrun, hok, hwc, hw0, hw1, hw2, hwt, hws⟩ := run_b3 n hlt
  refine exec_at (infix_of b3_in_code (by simp [b3]) hp) hrun hwf nofun hpc hm
    fun st4 hm4 hpc4 => ?_
  have hf4 : Frame m0 32 slots 8 st4.data := Frame.of_block hf hwf hm4 hok slots_le
  have hs4 := sameOutside_W hwf hm4 (r := 1) (W := fun j ↦ (200 + 32 * n ≤ j ∧ j < 232 + 32 * n) ∨
    (328 ≤ j ∧ j < 336)) rfl (fun w hw ↦ by
      obtain ⟨hr, h⟩ := hws w hw
      exact ⟨hr, by omega, fun j h1 h2 ↦ by omega⟩)
  have hA : Agree st.data.dmem st4.data.dmem p spongeBytes
      (fun j ↦ (200 + 32 * n ≤ j ∧ j < 232 + 32 * n) ∨ (328 ≤ j ∧ j < 336)) :=
    agree_of_sameOutside (R := fun _ ↦ False) hnw (fun _ h ↦ h.elim)
      (SameOutside.mono hs4 fun _ h ↦ Or.inl h)
  have hsp4 : SpongeAt st4.data.dmem p
      { sp0 with pending := sp0.pending.push (x, .ofBitVec (reg m0 .rdx)) } := by
    refine hsp.push (by unfold LeanVM.Protocol.Compile.rateScalars; omega) hA ?_
      ⟨ewAt_iff.mpr ⟨?_, ?_, ?_⟩, ?_⟩
    · have h := wordAt_write hm4 (r := 1) (o := 328) (b := p) (sz := 368) rfl (by native_decide) hwc
      exact h
    · have h := wordAt_write hm4 (r := 1) (o := 200 + 32 * n ) (b := p) (sz := 368) rfl (by omega) hw0
      have he : e.load 2 0 8 = x.c0.toBitVec :=
        load_ofMachine (o := 0) rfl (by simpa only [off_zero] using (ewAt_iff.mp hxs).1)
      rwa [Sym.eval, he] at h
    · have h := wordAt_write hm4 (r := 1) (o := 208 + 32 * n ) (b := p) (sz := 368) rfl (by omega) hw1
      have he : e.load 2 8 8 = x.c1.toBitVec := load_of_wordAt (r := 2) (o := 8) (ewAt_iff.mp hxs).2.1
      rw [Sym.eval, he] at h
      change NativeRustcVm.WordAt _ (off (off p (200 + 32 * n)) 8) x.c1
      rwa [off_off, show 200 + 32 * n + 8 = 208 + 32 * n by omega]
    · have h := wordAt_write hm4 (r := 1) (o := 216 + 32 * n ) (b := p) (sz := 368) rfl (by omega) hw2
      have he : e.load 2 16 8 = x.c2.toBitVec := load_of_wordAt (r := 2) (o := 16) (ewAt_iff.mp hxs).2.2
      rw [Sym.eval, he] at h
      change NativeRustcVm.WordAt _ (off (off p (200 + 32 * n)) 16) x.c2
      rwa [off_off, show 200 + 32 * n + 16 = 216 + 32 * n by omega]
    · have h := wordAt_write hm4 (r := 1) (o := 224 + 32 * n ) (b := p) (sz := 368) rfl (by omega) hwt
      change NativeRustcVm.WordAt _ _ (UInt64.ofBitVec (reg st.data .r14)) at h
      rw [hr14] at h
      change NativeRustcVm.WordAt _ (off (off p (200 + 32 * n)) 24) _
      rwa [off_off, show 200 + 32 * n + 24 = 224 + 32 * n by omega]
  -- `b4`: the epilogue.
  have hwf4 := frame_wf (m0 := m0) (d := st4.data) (F := 32) (rest := []) (vars := fun _ ↦ 0)
    (ret := 0) ⟨Mapped.keeps (frame_mapped hst (by native_decide)) hf4.kept, hfnw⟩ (by simp)
    (List.pairwise_singleton _ _)
  refine exec_at (infix_of b4_in_code (by simp [b4]) hp) run_b4 hwf4 nofun
    (hpc4.trans (by rw [Nat.add_assoc]; exact congrArg (fun j ↦ Host.addrOf (k + j)) NativeRustcVmX64.Vm.SpongeWAbsorb.b3_next))
    (match_ofMachine ⟨rfl, trivial⟩ ⟨hf4.rsp_eval, trivial⟩ trivial trivial trivial)
    fun st5 hm5 hpc5 => ?_
  obtain ⟨hepi, hmem5⟩ := after_eq run_b4 ▸ ok_b4
  obtain ⟨hsv5, hrsp5⟩ := Frame.epilogue hf4 hwf4 hm5 hepi
  have hd5 : st5.data.dmem = st4.data.dmem := hm5.dmem_eq hwf4 hmem5
  simp only [PcOk] at hpc5
  refine .done _ ⟨by rw [hpc5]; exact hf4.load_ret hst (by native_decide), hrsp5, hd5 ▸ hsp4,
    fun q hq ↦ ?_, hsv5⟩
  rw [hd5, hs4 q fun h ↦ hq (Or.inl (inRange_of_touch hnw h))]
  exact hso q hq

end

end NativeRustcVmX64.Transcript.Absorb
