module

public import Elf.X64.Sym.Cfg.Rt

/-!
# A call of a stop entry

`stop_of_run`: at a direct call of a panic or abort entry (`ProverAsm.Runtime.stopEntries`), with the 8
bytes below RSP data memory, the machine reaches the entry. The executor runs the call from the state that
knows only RSP, whose walk is the one call leaf (`hw`, a closed computation for each call site).
-/

namespace ProverAsm.Commit.X64.Merkle

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime

public section

variable [Host]

/-- The state at a call site that knows only RSP, 8 bytes above the one region. -/
@[expose] def stopS : SState := init [8] [(.rsp, .ptr 0 8)]

/-- **A call of a stop entry** reaches it. -/
theorem stop_of_run {code : List Directive} {k i : Nat} (hp : Placed code k) {jt : List (Nat × Nat)}
    {cs : List (SBool × Bool)} {S' : SState} {l : Label}
    (hw : run code jt [] i stopS = some [⟨cs, S', .call l (i + 1)⟩]) (hl : l ∈ stopEntries)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + i))
    (hmap : Mapped st.data.dmem (rspOf st.data - 8#64) 8) (hlo : 8 ≤ (rspOf st.data).toNat) :
    Eventually (step1 Host.exe) AtStop st := by
  let env : Env := Env.ofMachine st.data [(rspOf st.data - 8#64, 8)] (fun _ => 0)
    (Host.addrOf (k + (i + 1))).toBitVec
  have hnw : NoWrap (rspOf st.data - 8#64) 8 := by
    unfold NoWrap
    have := (rspOf st.data).isLt
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp; omega)]
    simp
    omega
  have hall : AllOf (fun e : BitVec 64 × Nat => Mapped env.mem0 e.1 e.2 ∧ NoWrap e.1 e.2)
      env.regions := ⟨⟨hmap, hnw⟩, trivial⟩
  have hwf : env.WFRo := (Env.wf_of hall (List.pairwise_singleton _ _)).toWFRo
  have hm : Match env stopS st.data := match_init (fun r h => rfl) (fun r v h => by
      cases r <;> cases h
      show rspOf st.data = env.base 0 + BitVec.ofInt 64 8
      rw [Env.base_eq (env := env) (b := rspOf st.data - 8#64) (n := 8) rfl]
      rw [show BitVec.ofInt 64 8 = 8#64 from rfl, BitVec.sub_add_cancel]) rfl (fun r n h => by
        rcases r with _ | r
        · cases h; exact ⟨_, rfl⟩
        · simp at h)
    (fun l r h => by cases h) (fun x n h => by cases h) (fun x r o h => by cases h) rfl
  obtain ⟨d, pc⟩ := st
  simp only at hpc
  subst hpc
  refine Eventually.mono (run_reaches hp hw hwf (fun lf h => by
    simp only [List.mem_singleton] at h
    subst h
    rfl) hm) fun st ⟨lf, hlf, h⟩ => ?_
  simp only [List.mem_singleton] at hlf
  subst hlf
  exact ⟨l, hl, h.2.2.1⟩

end

end ProverAsm.Commit.X64.Merkle
