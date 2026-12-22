module

public import NativeRustcVmArm.Tables.TableTerms.Blocks

/-!
# `table_terms`: the entry

`b0` saves the registers, stores the arguments in the frame (`out`, the form powers, the point,
the `TState`), keeps the weights' (X20), the forms' (X21) and the heights' (X22) addresses, sets X26
to the first width's offset in `TABLES`, zeroes the three sum limbs, and falls into the loop head
with no table done (`Head 0`). Region 0 the frame and the stack argument above it (`envA`).
-/

namespace NativeRustcVmArm.Tables.TableTerms

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Ring NativeRustcVm.Transcript
open NativeVm.Model NativeRustcVm.Tables NativeRustcVm.Layout NativeRustcVmArm.Vm.TableTerms
open NativeRustcVm (wordOf ewsOf)
open NativeRustcVmArm.Bus (after)

@[expose] public section

/-- The entry's environment: the frame and the stack argument. -/
abbrev envA (m0 : MachineData) : Env := Env.ofMachine m0 [(base m0 272, 280)]

end

public section

variable [Kraken.Labels] {a : NativeRustcVm.Region} {s : TState} {heights : Array Nat} {forms : Array (Array FormW)}
  {m0 : MachineData}

theorem envA_wf (h : TableTermsPre a s heights forms m0) : (envA m0).WF := by
  have hS := Pre.stack h
  have hN := hS.2.1
  have hspb : base m0 272 + BitVec.ofNat 64 272 = m0.regs.SP.toBitVec := base_add_eq
  have hbase : (base m0 272).toNat = m0.regs.SP.toNat - 272 :=
    base_toNat (by rw [N_eq] at hN; omega)
  have hargs := Pre.args h
  refine Env.wf_of ⟨⟨fun i hi ↦ ?_, ?_⟩, trivial⟩ (List.pairwise_singleton _ _)
  · by_cases hi' : i < 272
    · exact (Bus.frame_mapped hS (by rw [N_eq]; omega)).1 i hi'
    · have := hargs.1 (i - 272) (by omega)
      rwa [← hspb, NativeRustcVm.addr_add_add, show 272 + (i - 272) = i by omega] at this
  · have := hargs.2
    unfold NoWrap at this ⊢
    rw [hbase]
    have : m0.regs.SP.toBitVec.toNat = m0.regs.SP.toNat := rfl
    rw [N_eq] at hN
    omega

theorem envA_match (h : TableTermsPre a s heights forms m0) : Match (envA m0) entryS m0 :=
  match_ofMachine (sregions := [(280, true)]) (regions := [(base m0 272, 280)])
    ⟨rfl, fun _ ↦ Bus.base_aligned (Pre.stack h) (by rw [N_eq]; omega) rfl, trivial⟩
    (by simp only [Sym.eval, Env.base_ofMachine_eq, List.getElem?_cons_zero, Option.map_some,
          Option.getD_some]
        rw [show BitVec.ofInt 64 272 = BitVec.ofNat 64 272 from rfl]; exact base_add_eq.symm)
    trivial trivial trivial trivial

/-- A stack argument as the entry's environment loads it. -/
theorem ldA (o : Nat) :
    (Sym.load 0 (272 + o) 8).eval (envA m0) = stackWord m0 o := by
  show Env.load _ 0 (272 + o) 8 = _
  rw [load_eq_wordOf]
  simp only [Env.ofMachine_mem0, Env.base_ofMachine_eq, List.getElem?_cons_zero, Option.map_some,
    Option.getD_some, stackWord]
  rw [← NativeRustcVm.addr_add_add, base_add_eq]

end

public section

variable [Host] {k : Nat} {a : NativeRustcVm.Region} {s : TState} {heights : Array Nat}
  {forms : Array (Array FormW)} {m0 : MachineData}

/-- **The entry**: the loop head before table `0`. -/
theorem entry (hp : Placed code k) (h : TableTermsPre a s heights forms m0)
    {R : MachineState → Prop}
    (cont : ∀ m, Head a s heights forms m0 0 (0, #[]) s m →
      Eventually (step1 Host.exe) R ⟨m, Host.addrOf (k + b1Offset)⟩) :
    Eventually (step1 Host.exe) R ⟨m0, Host.addrOf (k + b0Offset)⟩ := by
  have hN := spN h
  have hwf := envA_wf h
  refine exec_then (hb0 hp) run_b0 hwf (envA_match h) fun st hm hpc ↦ ?_
  have hm' : Match (envA m0) (after b0 entryS) st.data := by rw [Bus.after_eq run_b0]; exact hm
  obtain ⟨hsp, hok, hmem, l16, l24, l32, l40, l48, r19, r20, r21, r22, r24, r26, r27, r29⟩ := ok_b0
  have hfrF : Fr m0 272 N slots [] (fun _ ↦ False) st.data :=
    Bus.Fr.ofPrologue' (A := 8) hN (by rw [N_eq]; omega) hm' hwf hsp hok slots_le hmem
      (fun _ h ↦ nomatch h)
  have hfr : Fr m0 272 N slots [] (outs m0) st.data := Bus.Fr.mono hfrF fun _ h ↦ h.elim
  have W : ∀ {o : Nat} {v : Sym}, o + 8 ≤ 272 → loadSym (after b0 entryS).mem 0 o 8 = v →
      fw m0 st.data o = v.eval (envA m0) := fun {o v} hle hv ↦ by
    unfold fw
    rw [match_wordOf hm' hwf (r := 0) (b := base m0 272) (sz := 280) rfl (by omega), hv]
  have ev1 : ∀ {r : XReg} {v : Sym}, (after b0 entryS).reg r = some v →
      rg st.data r = v.eval (envA m0) := fun hr ↦ rv hm' hr
  simp only [PcOk] at hpc
  refine Bus.Gkr.at_pc (hpc.trans (addr_eq (by rw [Nat.add_assoc, b0_next]))) (cont st.data ?_)
  refine ⟨hfr, ?_, (ev1 r26).trans rfl, ?_, ?_, ?_, ?_,
    UInt64.toBitVec_inj.mp ((ev1 r19).trans rfl), UInt64.toBitVec_inj.mp ((ev1 r24).trans rfl),
    UInt64.toBitVec_inj.mp ((ev1 r29).trans rfl), rfl, rfl,
    ts_keep h (i := 0) (by decide) hfrF.kept hfrF.same
      (fun q hq ↦ hq.elim (fun hs ↦ .inl hs) False.elim) (Pre.ts h), fun j hj ↦ by cases hj⟩
  · intro p hp
    simp only [cws, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact W (by omega) l16
    · exact W (by omega) l24
    · exact W (by omega) l32
    · exact W (by omega) l40
    · exact W (by omega) l48
  · rw [ev1 r20]; exact (BitVec.add_zero _).symm
  · rw [ev1 r21]; exact (BitVec.add_zero _).symm
  · rw [ev1 r22]; exact (BitVec.add_zero _).symm
  · rw [ev1 r27, show (272 : Nat) = 272 + 0 from rfl, ldA]
    exact (BitVec.add_zero _).symm

end

end NativeRustcVmArm.Tables.TableTerms
