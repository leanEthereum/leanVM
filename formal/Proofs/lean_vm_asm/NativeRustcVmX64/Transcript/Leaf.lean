module

public import NativeRustcVmX64.Transcript.Frame

/-!
# Leaves of the transcript, block by block (x86-64)

A function without calls or frame runs each block from a fresh environment of the state it
starts in (`Env.ofMachine st [regions]`). A block without writes keeps the memory and, but for
the registers it sets, the state (`Same`); a block's `ret`, run from the return address's
environment (`retS`), returns to the entry's caller with what the memory says (`ret_done`).
-/

namespace NativeRustcVmX64.Transcript

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVm.Transcript

@[expose] public section

/-- At a `ret`: the return address (region 0, RSP). -/
def retS : SState := init [8] [(.rsp, .ptr 0 0)]

/-- What a block keeps of the machine state it starts in: the memory, the callee-saved registers,
RSP and the argument registers RDI, RSI. -/
structure Same (m m' : MachineData) : Prop where
  dmem : m'.dmem = m.dmem
  saved : Saved m m'
  rsp : reg m' .rsp = reg m .rsp
  rdi : reg m' .rdi = reg m .rdi
  rsi : reg m' .rsi = reg m .rsi

end

public section

theorem Same.refl (m : MachineData) : Same m m :=
  ⟨rfl, ⟨fun _ _ ↦ rfl, fun _ h ↦ h⟩, rfl, rfl, rfl⟩

theorem Same.trans {m m' m'' : MachineData} (h : Same m m') (h' : Same m' m'') : Same m m'' :=
  ⟨h'.dmem.trans h.dmem, h.saved.trans h'.saved, h'.rsp.trans h.rsp, h'.rdi.trans h.rdi,
    h'.rsi.trans h.rsi⟩

section
variable [Kraken.Labels]

/-- A block without writes that keeps RSP, RDI, RSI and the callee-saved registers. -/
theorem Same.of_block {regions : List (BitVec 64 × Nat)} {S S' : SState} {m m' : MachineData}
    (hwf : (Env.ofMachine m regions).WF) (hm : Match (Env.ofMachine m regions) S m)
    (hm' : Match (Env.ofMachine m regions) S' m') (hk : keeps S S' = true) (hmem : S'.mem = [])
    (hr : ∀ r ∈ [Reg64.rsp, .rdi, .rsi], S'.reg r = S.reg r ∧ (S.reg r).isSome) : Same m m' := by
  have h : ∀ r ∈ [Reg64.rsp, .rdi, .rsi], reg m' r = reg m r := fun r hr' ↦ by
    obtain ⟨he, hs⟩ := hr r hr'
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hs
    exact (hm'.regs r v (he.trans hv)).trans (hm.regs r v hv).symm
  exact ⟨hm'.dmem_eq hwf hmem, Match.saved hm hm' hwf rfl hk, h _ (by simp), h _ (by simp),
    h _ (by simp)⟩

end

variable [Host] {k j : Nat} {code b : List Directive}

/-- **The `ret`**, from a state with the entry's RSP, callee-saved registers and return address:
back at the entry's caller, RSP 8 above, what holds of the memory and `Saved`. -/
theorem ret_done (hp : Placed code k) {m0 : MachineData} {st : MachineState}
    {Q : MachineData → Prop} (hb : b.IsInfixAt code j) (hne : b ≠ [])
    (hpc : st.pc = Host.addrOf (k + j)) {S : SState}
    (hx : exec b retS = some (S, .ret (.load 0 0 8))) (hok : EpiOk 0 [] S = true)
    (hmem : S.mem = []) (hst : StackOk m0 0) (hsv : Saved m0 st.data)
    (hrsp : rspOf st.data = rspOf m0)
    (hret : ∀ j < 8, st.data.dmem.get? (rspOf m0 + BitVec.ofNat 64 j) =
      m0.dmem.get? (rspOf m0 + BitVec.ofNat 64 j))
    (hQ : ∀ d : MachineData, d.dmem = st.data.dmem → Saved m0 d → Q d) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = retOf m0 ∧
      rspOf st'.data = rspOf m0 + 8#64 ∧ Q st'.data) st := by
  have hfnw := frame_noWrap hst le_rfl
  have hf : Frame m0 0 [] 0 st.data := Frame.of_saved hsv hrsp hret
  have hwf := frame_wf (m0 := m0) (d := st.data) (F := 0) (rest := []) (vars := fun _ ↦ 0)
    (ret := 0) ⟨Mapped.keeps (frame_mapped hst le_rfl) hf.kept, hfnw⟩ (by simp)
    (List.pairwise_singleton _ _)
  have hm : Match (frameEnv m0 st.data 0 []) retS st.data :=
    match_ofMachine (sregions := [8]) (known := [(.rsp, .ptr 0 0)]) ⟨rfl, trivial⟩
      ⟨hf.rsp_eval, trivial⟩ trivial trivial trivial
  refine exec_at (infix_of hb hne hp) hx hwf nofun hpc hm fun st' hm' hpc' => ?_
  obtain ⟨hsv', hrsp'⟩ := Frame.epilogue hf hwf hm' hok
  have hd : st'.data.dmem = st.data.dmem := hm'.dmem_eq hwf hmem
  simp only [PcOk] at hpc'
  exact .done _ ⟨by rw [hpc']; exact hf.load_ret hst le_rfl, hrsp', hQ _ hd hsv'⟩

omit [Host] in
/-- The return address's bytes are kept where only bytes apart from it changed. -/
theorem ret_kept {m0 : MachineData} {d : DataMem} {R : BitVec 64 → Prop} (hst : StackOk m0 0)
    (hs : NativeRustcVm.SameOutside m0.dmem d R)
    (hR : ∀ q, R q → ¬ NativeRustcVm.InRange (stackBelow m0 0) (0 + 8) q) :
    ∀ j < 8, d.get? (rspOf m0 + BitVec.ofNat 64 j) = m0.dmem.get? (rspOf m0 + BitVec.ofNat 64 j) :=
  fun j hj ↦ hs _ fun h ↦ hR _ h (by
    have hfnw := frame_noWrap hst le_rfl
    rw [← frame_add (m0 := m0) 0 j]
    exact inRange_off_self (by omega) (by unfold NativeRustcVm.NoWrap at hfnw; omega))

end

end NativeRustcVmX64.Transcript
