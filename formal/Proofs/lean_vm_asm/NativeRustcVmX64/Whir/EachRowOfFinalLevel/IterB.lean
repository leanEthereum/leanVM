module

public import NativeRustcVmX64.Whir.EachRowOfFinalLevel.Basic
public import Bridge.NativeRustcVmX64.Code.Vm.FoldRow.Names
public import Bridge.NativeRustcVmX64.Code.Vm.LanesOf.Names

/-! Lift the authenticated row to cubic lanes, then fold those lanes at the challenges. -/

namespace NativeRustcVmX64.Whir.EachRowOfFinalLevel

open NativeRustcX64 NativeRustcX64.Sym NativeVm.Model NativeRustcVm.Transcript
open NativeRustcVmX64.Vm.EachRowOfFinalLevel
open NativeRustcVmX64.Transcript (infix_of)
open NativeRustcVm (Region WordsAt EWsAt EWAt)
open NativeRustcVm.Layout (Same)
open NativeRustcVmX64.Arrays (toNat_ofNat_lt)

set_option linter.concreteInstances false

public section

variable [Host] {a : Region} {q : BitVec 64} {rows : RowsW} {mu k j : Nat} {m0 m : MachineData}

omit [Host] in
theorem prefix_same (hl : EachRow.Lay m0 F A N) {d d' : DataMem} {o c : Nat} (ho : 8 ≤ o) (hc : o + c ≤ F)
    (hs : SameOutside d d' (EachRow.Hit m0 F N 88 88)) : Same d d' (loc m0 o) c := by
  intro i hi
  apply hs _
  change ¬EachRow.Hit m0 F N 88 88 (fb m0 + BitVec.ofNat 64 o + BitVec.ofNat 64 i)
  rw [NativeRustcVm.addr_add_add]
  exact hl.not_hit (by decide : 88 ≤ 88) (by decide : 88 ≤ F) (by omega) (by omega)

omit [Host] in
theorem slice_same {x n : BitVec 64} {d : MachineData} (h : Same m0.dmem d.dmem x (24 * n.toNat)) :
    slice d x n = slice m0 x n := by
  unfold slice
  rw [NativeRustcVm.ewsOf_congr h]

abbrev lanesFor (m0 : MachineData) (ws : Array UInt64) := NativeVm.Model.lanesOf (reg m0 .rdi).toNat ws
abbrev foldFor (m0 : MachineData) (ws : Array UInt64) := foldRow (lanesFor m0 ws) (alphasOf m0)

set_option maxHeartbeats 600000 in
theorem fold_authenticated (h : EachRowFinalPre a q rows mu m0) (hp : Placed code k)
    (hlanes : Spec (label NativeRustcVmX64.Vm.LanesOf.entryLabel) LanesOfPre LanesOfPost)
    (hfold : Spec (label NativeRustcVmX64.Vm.FoldRow.entryLabel) FoldRowPre FoldRowPost)
    (hf : FR m0 8 m) (low : Low m0 m.dmem) {ws : Array UInt64} (hws : WordsAt m.dmem (loc m0 1936) ws.toList)
    (hlen : ws.size ≤ 64) (hdx : reg m .rdx = BitVec.ofNat 64 ws.size) (h15 : reg m .r15 = loc m0 1936)
    (h14 : reg m .r14 = qBytes j)
    (cont : ∀ m', FR m0 8 m' → Low m0 m'.dmem → EWAt m'.dmem (loc m0 88) (foldFor m0 ws) →
      reg m' .r13 = loc m0 1936 → reg m' .rbx = reg m .rbx → reg m' .r14 = qBytes j →
      Eventually (step1 Host.exe) (Done rows mu m0) ⟨m', Host.addrOf (k + b7Offset)⟩) :
    Eventually (step1 Host.exe) (Done rows mu m0) ⟨m, Host.addrOf (k + b5Offset)⟩ := by
  have hl := lay h
  let rt := (Host.addrOf (k + b5Offset + b5.length)).toBitVec
  let env := EnvF m0 m [] rt
  obtain ⟨hwf, hm⟩ := frame_env (ret := rt) hl hf
  have eqs {mc : MachineData} (hs : Match env (after b5 frameS) mc) :
      reg mc .rdi = reg m0 .rdi ∧ reg mc .rsi = loc m0 1936 ∧ (reg mc .rdx).toNat = ws.size ∧ reg mc .rcx = loc m0 144 := by
    refine ⟨reg_word hs (by rw [after_eq run_b5]; rfl) (low (48, reg m0 .rdi) (by simp)), ?_, ?_, ?_⟩
    · exact (rv hs (r := .rsi) (v := .reg .r15) (by rw [after_eq run_b5]; rfl)).trans h15
    · rw [rv hs (r := .rdx) (v := .reg .rdx) (by rw [after_eq run_b5]; rfl)]
      change (reg m .rdx).toNat = _
      rw [hdx, toNat_ofNat_lt (by omega)]
    · exact reg_ptr hs (by rw [after_eq run_b5]; rfl)
  refine direct_call (Sc := lanesOfStack) hl hf low (by native_decide) (infix_of b5_in_code (by simp [b5]) hp) rfl
    (after_eq run_b5 ▸ run_b5) (by rw [after_eq run_b5]; rfl) (by rw [after_eq run_b5]; native_decide) hwf hm hlanes ?_ ?_ ?_
  · intro mc hs hfr _
    obtain ⟨_, hsi, hdx, hcx⟩ := eqs hs
    unfold LanesOfPre
    rw [hsi, hdx, hcx]
    have hb : 8 * ws.size ≤ 512 := by omega
    exact ⟨hfr.stackOk hl (by native_decide), hlen,
      hfr.whirIn_frame hl (o := 1936) (by native_decide) (by change 1936 + 8 * ws.size ≤ 2496; omega) (by native_decide),
      hfr.whirIn_frame hl (o := 144) (by native_decide) (by native_decide) (by native_decide),
      local_apart hl (by native_decide) (by change 1936 + 8 * ws.size ≤ 2496; omega) (.inl (by native_decide))⟩
  · intro mc d hs hfr hp'
    obtain ⟨_, _, _, e⟩ := eqs hs
    obtain ⟨_, _, hh, hsv⟩ := hp'
    rw [e] at hh
    exact ⟨hsv, call_scratch hl hfr (N' := lanesOfStack) (by native_decide) (by
      intro r hr; obtain rfl := List.mem_singleton.mp hr
      exact ⟨144, rfl, by native_decide, by change 144 + 1536 ≤ 2448; decide⟩) hh⟩
  · intro mc d hpc hfr hlo hs _ hsv hp' hmem
    obtain ⟨hdi, hsi, hdx, hcx⟩ := eqs hs
    have hb : 8 * ws.size ≤ 512 := by omega
    have hread : wordSlice mc (loc m0 1936) ws.size = ws := by
      unfold wordSlice
      rw [NativeRustcVm.wordsOf_congr (d := m.dmem) (prefix_same hl (o := 1936) (c := 8 * ws.size)
        (by native_decide) (by change 1936 + 8 * ws.size ≤ 2496; omega) hmem)]
      rw [← Array.length_toList, NativeRustcVm.wordsOf_of_wordsAt hws, Array.toArray_toList]
    obtain ⟨hn, hw, _, _⟩ := hp'
    rw [hdi, hsi, hdx, hread] at hn hw
    rw [hcx] at hw
    have h14' : reg d.data .r14 = qBytes j :=
      (hsv.1 .r14 rfl).trans ((rv hs (v := .reg .r14) (by rw [after_eq run_b5]; rfl)).trans h14)
    have hbx' : reg d.data .rbx = reg m .rbx :=
      (hsv.1 .rbx rfl).trans (rv hs (v := .reg .rbx) (by rw [after_eq run_b5]; rfl))
    have h13' : reg d.data .r13 = loc m0 1936 :=
      (hsv.1 .r13 rfl).trans ((rv hs (v := .reg .r15) (by rw [after_eq run_b5]; rfl)).trans h15)
    have h15' : reg d.data .r15 = loc m0 144 :=
      (hsv.1 .r15 rfl).trans (reg_ptr hs (by rw [after_eq run_b5]; rfl))
    obtain ⟨dm, pc⟩ := d
    simp only [Nat.add_assoc, b5_next] at hpc
    change pc = _ at hpc
    subst pc
    let rt' := (Host.addrOf (k + b6Offset + b6.length)).toBitVec
    let env' := EnvF m0 dm [] rt'
    obtain ⟨hwf', hm'⟩ := frame_env (ret := rt') hl hfr
    have eqs' {mc : MachineData} (hs : Match env' (after b6 frameS) mc) :
        reg mc .rdi = loc m0 88 ∧ reg mc .rsi = loc m0 144 ∧ (reg mc .rdx).toNat = (lanesFor m0 ws).size ∧
          reg mc .rcx = reg m0 .r8 ∧ reg mc .r8 = reg m0 .r9 := by
      refine ⟨reg_ptr hs (by rw [after_eq run_b6]; rfl), ?_, ?_, ?_, ?_⟩
      · exact (rv hs (v := .reg .r15) (by rw [after_eq run_b6]; rfl)).trans h15'
      · rw [rv hs (r := .rdx) (v := .reg .rax) (by rw [after_eq run_b6]; rfl)]; exact hn
      · exact reg_word hs (by rw [after_eq run_b6]; rfl) (hlo (56, reg m0 .r8) (by simp))
      · exact reg_word hs (by rw [after_eq run_b6]; rfl) (hlo (64, reg m0 .r9) (by simp))
    have hlanecap : (lanesFor m0 ws).size ≤ 64 := (EachRow.lanesOf_size_le _ _).trans hlen
    refine direct_call (Sc := foldRowStack) hl hfr hlo (by native_decide) (infix_of b6_in_code (by simp [b6]) hp) rfl
      (after_eq run_b6 ▸ run_b6) (by rw [after_eq run_b6]; rfl) (by rw [after_eq run_b6]; native_decide) hwf' hm' hfold ?_ ?_ ?_
    · intro mc ht hfr _
      obtain ⟨ed, es, en, ec, ea⟩ := eqs' ht
      have ha := pre_alphas h
      unfold FoldRowPre
      simp only
      rw [ed, es, en, ec, ea]
      exact ⟨hfr.stackOk hl (by native_decide), hfr.whirIn_frame hl (by native_decide) (by native_decide) (by native_decide),
        hfr.whirIn_frame hl (by native_decide) (by native_decide) (by native_decide), hfr.whirIn_input hl ha (by native_decide),
        frame_apart hl ha (by native_decide), local_apart hl (by native_decide) (by native_decide) (.inl (by native_decide)),
        frame_apart hl ha (by native_decide), pre_alpha_cap h, hlanecap⟩
    · intro mc d ht hfr hp'
      obtain ⟨ed, es, _, _, _⟩ := eqs' ht
      obtain ⟨_, hh, hsv⟩ := hp'
      rw [ed, es] at hh
      refine ⟨hsv, call_scratch hl hfr (N' := foldRowStack) (by native_decide) ?_ hh⟩
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact ⟨88, rfl, by native_decide, by change 88 + 24 ≤ 2448; decide⟩
      · exact ⟨144, rfl, by native_decide, by change 144 + 1536 ≤ 2448; decide⟩
    · intro mc d hpc hfr hlo ht hfrCall hsv hp' hmem
      obtain ⟨ed, es, en, ec, ea⟩ := eqs' ht
      obtain ⟨hw', _, _⟩ := hp'
      have hc : 24 * (lanesFor m0 ws).size ≤ 1536 := by omega
      have hread' : ewSlice mc (loc m0 144) (lanesFor m0 ws).size = lanesFor m0 ws := by
        unfold ewSlice
        rw [NativeRustcVm.ewsOf_congr (d := dm.dmem) (prefix_same hl (o := 144) (c := 24 * (lanesFor m0 ws).size)
          (by native_decide) (by change 144 + 24 * (lanesFor m0 ws).size ≤ 2496; omega) hmem)]
        rw [← Array.length_toList, NativeRustcVm.ewsOf_of_ewsAt hw, Array.toArray_toList]
      have hsA : slice mc (reg m0 .r8) (reg m0 .r9) = alphasOf m0 :=
        slice_same (same_input hl hfrCall (pre_alphas h))
      rw [ed, es, en, ec, ea, hread', hsA] at hw'
      have keep (r : Reg64) (hr : calleeSaved r = true) (hs : (after b6 frameS).reg r = some (.reg r)) :
          reg d.data r = reg dm r := (hsv.1 r hr).trans (rv ht hs)
      obtain ⟨d', pc'⟩ := d
      simp only [Nat.add_assoc, b6_next] at hpc
      change pc' = _ at hpc
      subst pc'
      exact cont d' hfr hlo hw'
        ((keep .r13 rfl (by rw [after_eq run_b6]; rfl)).trans h13')
        ((keep .rbx rfl (by rw [after_eq run_b6]; rfl)).trans hbx')
        ((keep .r14 rfl (by rw [after_eq run_b6]; rfl)).trans h14')

end
end NativeRustcVmX64.Whir.EachRowOfFinalLevel
