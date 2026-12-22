module

public import NativeRustcVmX64.KeccakGkr.KeccakOpen.Windows.Outer

/-! # The Keccak opening's input-window accumulation (x86-64) -/

namespace NativeRustcVmX64.KeccakGkr.KeccakOpen

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Transcript NativeRustcVmX64.Vm.KeccakOpen
open NativeVm.Model NativeVm.Math.Keccak LeanVM.Protocol.Verifier
open NativeRustcVm (EWsAt)
open Windows

public section

variable [Host] {k : Nat} {a : NativeRustcVm.Region} {s : TState} {inst rho : Array EW}
  {first claim : KeccakClaimW} {m0 : MachineData} {x : OpenData}

/-- The window loops leave the two rows, the completed transcript, and the final check's operands. -/
theorem windows_run (hp : Placed code k) (hmul : MulSpec) (hkmul : KmulSpec) (h : PreOk a s inst first claim rho m0)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + b18Offset))
    (h0 : WindowInput a inst first claim x m0 st.data) :
    Eventually (step1 Host.exe) (fun u ↦ u.pc = Host.addrOf (k + b37Offset) ∧
      CheckInput a inst first claim rho x m0 u.data) st := by
  let xs := x.slotWeights inst
  let initRow := x.committedRow inst first
  let rows := rowPrefix x.gamma rho xs initRow
  have hinit : initRow.size = 64 := NativeVm.Math.Keccak.slotRow_size ..
  have hsize (v : Nat) : (rows v).size = 64 := (prefix_size ..).trans hinit
  have hfinal : rows 27 = x.windowed inst first rho := rfl
  have hslots := slots_size h0.ready
  let rec loop (v : Nat) (hv : v < 27) (u : MachineState)
      (hpU : u.pc = Host.addrOf (k + b18Offset)) (hb : Body m0 u.data) (hr : EntryRegs m0 u.data v)
      (hso : NativeRustcVm.SameOutside st.data.dmem u.data.dmem (Changed m0 temporaries))
      (hk : Kept st.data.dmem u.data.dmem) (hrow : EWsAt u.data.dmem (committedA m0) (rows v).toList) :
      Eventually (step1 Host.exe) (fun t ↦ t.pc = Host.addrOf (k + b37Offset) ∧ CheckInput a inst first claim rho x m0 t.data) u := by
    let w := firstWindow v
    let row1 := advance x.gamma rho xs (rows v) v w
    refine (run_first hp hmul hkmul h hv hpU hb hr h0 hso (hsize v) hrow).bind fun u1 ⟨hp1, hb1, ht1, hr1, hs1, hk1⟩ ↦ ?_
    have hs01 := hso.trans' hs1
    have hsPtr := keep_fixed h hs01 (by native_decide) (by native_decide) h0.slotsPtr
    have hcPtr := keep_fixed h hs01 (by native_decide) (by native_decide) h0.ready.committedPtr
    have hxs := keep_slots h hs01 hslots h0.slotsAt
    have hpack := keep_fixed h hs01 (by native_decide) (by native_decide) h0.packPtr
    have hrow1 : row1.size = 64 := (advance_size ..).trans (hsize v)
    refine (second_run hp hmul hkmul h hv hp1 hb1 hxs hslots hsPtr hcPtr hpack ht1 hrow1 hr1).bind
      fun u2 ⟨hp2, hb2, hn2, h15, hr2, hs2, hk2⟩ ↦ ?_
    have hs02 := hs01.trans' hs2
    have hk02 := kept_trans hk (kept_trans hk1 hk2)
    have hr2' : EWsAt u2.data.dmem (committedA m0) (rows (v + 1)).toList := by
      rw [show rows (v + 1) = _ from prefix_succ x.gamma rho xs initRow hv]
      exact hr2
    refine (next_turn hp h (by omega) hp2 hb2 hn2 h15 h0 hs02).bind fun u3 ⟨hb3, he, ht3⟩ ↦ ?_
    have hs03 : NativeRustcVm.SameOutside st.data.dmem u3.data.dmem (Changed m0 temporaries) := by
      rw [he]; exact hs02
    have hk03 : Kept st.data.dmem u3.data.dmem := by rw [he]; exact hk02
    have hrow3 : EWsAt u3.data.dmem (committedA m0) (rows (v + 1)).toList := by rw [he]; exact hr2'
    by_cases hdone : v + 1 = 27
    · rw [ite_eq_left hdone] at ht3
      obtain ⟨hp3, h15, hbp, h13⟩ := ht3
      rw [hdone, hfinal] at hrow3
      exact .done _ ⟨hp3, keep_ready h h0.ready hb3 hk03 hs03, hrow3, h15, hbp, h13⟩
    · rw [ite_eq_right hdone] at ht3
      exact loop (v + 1) (by omega) u3 ht3.1 hb3 ht3.2 hs03 hk03 hrow3
  termination_by 27 - v
  exact loop 0 (by native_decide) st hpc h0.ready.body ⟨h0.rax, h0.r14, h0.r12⟩ (fun _ _ ↦ rfl)
    (fun _ hq ↦ hq) h0.committed

end

end NativeRustcVmX64.KeccakGkr.KeccakOpen
