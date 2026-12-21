module

public import NativeRustcVmX64.Whir.WhirLevels.Fold

/-!
# `whir_levels`: `μ` and the last level's test (x86-64)

`mu_step`: from `Mid k` at `b4`, RAX becomes `μ = logN - |α|` (the state's count of `α`s) and the
code goes to `label_4` (`b8`, the last level) or falls to `b5` (`next_level`'s call), `Mid k`
kept (`b4` writes no memory and no callee-saved register).
-/

namespace NativeRustcVmX64.Whir.Levels.WL

open NativeRustcX64 NativeRustcX64.Sym NativeVm.Model NativeRustcVm.Transcript
open NativeRustcVmX64.Transcript NativeRustcVm.Whir LeanVM.Parameters NativeRustcVmX64.Whir.Levels
open NativeRustcVmX64.Sumcheck NativeRustcVmX64.Vm.WhirLevels

public section

/-- `Mid k` and `μ` in RAX. -/
structure MidMu [Kraken.Labels] (a : NativeRustcVm.Region) (s0 : TState) (levels : List Whir.Level) (b : BasisW)
    (claim : EW) (m0 : MachineData) (rate k : Nat) (s : TState) (w : WhirStateW)
    (rs : Array EW) (d : MachineData) : Prop where
  mid : Mid a s0 levels b claim m0 rate k s w rs d
  rax : (reg d .rax).toNat = logN m0 - w.alphas.size

variable [Host] {a : NativeRustcVm.Region} {s0 : TState} {levels : List Whir.Level} {ba : BasisAddrs}
  {b : BasisW} {claim : EW} {m0 : MachineData} {rate : Nat} {k0 : Nat}

/-- **`μ` and the last level's test.** -/
theorem mu_step (hp : Placed code k0) (c : Ctx a s0 levels ba b claim m0 rate) {k : Nat}
    {s : TState} {w : WhirStateW} {rs : Array EW} {st : MachineState}
    (hpc : st.pc = Host.addrOf (k0 + NativeRustcVmX64.Vm.WhirLevels.b4Offset)) (hm : Mid a s0 levels b claim m0 rate k s w rs st.data) :
    Eventually (step1 Host.exe) (fun st' ↦
      MidMu a s0 levels b claim m0 rate k s w rs st'.data ∧
        ((k + 1 = levels.length ∧ st'.pc = Host.addrOf (k0 + NativeRustcVmX64.Vm.WhirLevels.b8Offset)) ∨
          (k + 1 < levels.length ∧ st'.pc = Host.addrOf (k0 + NativeRustcVmX64.Vm.WhirLevels.b5Offset)))) st := by
  have hl := hm.loop
  have hk := hm.lt
  have hl6 := c.len_le
  obtain ⟨hsm, hsnw, hsap⟩ := c.state_region hl.fr.frame.kept
  let env := frameEnv m0 st.data 144 [(pA m0, 32)] (fun _ ↦ 0) 0
  have hwf : env.WF := c.wf hl.fr.frame.kept (fun x hx ↦ by
      rw [List.mem_singleton] at hx; subst hx; exact ⟨hsm, hsnw⟩)
    (List.pairwise_pair.mpr hsap)
  have hmS : Match env wS st.data :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hl.fr.frame.rsp_eval, known_ptr rfl hl.r13, trivial⟩
      trivial trivial trivial
  refine exec_at (infix_of b4_in_code (by simp [b4]) hp) exit_b4 hwf nofun hpc hmS
    fun st1 hm1 hpc1 ↦ .done _ ?_
  obtain ⟨hmid, hmem, krax, krbp, krbx, kr14, kr13, kr12⟩ := ok_b4
  have hd : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf hmem
  have hf1 : Fr m0 40 st1.data :=
    ⟨Frame.of_block hl.fr.frame hwf hm1 hmid slots_le, by rw [Sm, hd]; exact hl.fr.same⟩
  have e : ∀ {r : Reg64} {v : Sym}, (after b4 wS).reg r = some v →
      reg st1.data r = v.eval env := fun h ↦ hm1.regs _ _ h
  have hloop : Loop levels m0 k 40 st1.data :=
    ⟨hf1, (e kr14).trans hl.r14, (e krbp).trans hl.rbp, (e krbx).trans hl.rbx,
      (e kr13).trans (eval_ptr rfl), hl.words.keep fun _ _ _ ↦ by rw [hd]⟩
  have h88 : env.load 0 88 8 = reg m0 .rsi := load_ofMachine (o := 88) rfl hl.words.wm
  have hcnt : NativeRustcVm.WordAt st.data.dmem (off (pA m0) 24) w.alphas.size.toUInt64 := by
    simpa [alphasOff] using hm.wa.alphas.2.1
  have h24 : env.load 1 24 8 = (w.alphas.size.toUInt64).toBitVec :=
    load_ofMachine (o := 24) (r := 1) rfl hcnt
  have hb := c.logN_le
  have he := c.len_eq
  have hal : w.alphas.size ≤ logN m0 := by
    rw [hm.alphas]
    exact alphas_le hb.1 hb.2 (by omega)
  have hnat : (w.alphas.size.toUInt64).toBitVec.toNat = w.alphas.size := by
    change (BitVec.ofNat 64 w.alphas.size).toNat = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hmu : (reg st1.data .rax).toNat = logN m0 - w.alphas.size := by
    rw [e krax, vMu_eval env h88 h24 (by rw [hnat]; exact hal), hnat]
  refine ⟨⟨⟨hloop, (e kr12).trans hm.r12, hd ▸ hm.ts, hd ▸ hm.wa, hk, hm.alphas, hm.suffix,
    hm.glued, hm.starts, hm.roots, hm.openOk, hm.fin, hm.nxt⟩, hmu⟩, ?_⟩
  -- the test
  have hbx : env.regs .rbx = BitVec.ofNat 64 k - 1#64 := hl.rbx
  have hn : env.load 0 80 8 = 1#64 - BitVec.ofNat 64 levels.length := by
    rw [load_ofMachine (o := 80) rfl hl.words.wn]
    show 1#64 - reg m0 .r9 = _
    rw [c.len]
    simp
  simp only [PcOk, c4_eval env hk (by omega) hbx hn] at hpc1
  by_cases hlast : k + 1 = levels.length
  · simp only [hlast, decide_true, ↓reduceIte] at hpc1
    exact .inl ⟨hlast, hpc1.trans (hp.label label_4_at)⟩
  · simp only [hlast, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc1
    exact .inr ⟨by omega, hpc1⟩

end

end NativeRustcVmX64.Whir.Levels.WL
