module

public import Bridge.NativeRustcVmArm.Code.Vm.RingTarget.Names
public import NativeRustcVmArm.Ring.Switch.Body

/-! `ring_switch` computes the target in its frame and copies it to the caller's `RingW`. -/

namespace NativeRustcVmArm.Ring.Switch

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model NativeRustcVm.Ring
open NativeRustcVm.Transcript NativeRustcVmArm.Vm.RingSwitch

@[expose] public section

/-- The input slices read at the entry. -/
def sOf (m0 : MachineData) : Array EW := arr m0 m0.regs.X1 coeffCount

/-- The target in its local return slot, and the coefficients in the caller's `RingW`. -/
structure G4 (a : NativeRustcVm.Region) (s : TState) (f g : Array EW) (m0 m : MachineData) : Prop where
  fr : SFr m0 m
  x19 : m.regs.getXReg .X19 = m0.regs.X2
  ts : TStateAt m.dmem (tA m0) a s
  coef : NativeRustcVm.EWsAt m.dmem (off (oA m0) 24) (ringCoefficients f g).toList
  tgt : NativeRustcVm.EWAt m.dmem (off (fb m0) targetOff) (ringTarget (sOf m0) f g)

end

public section

variable [Host] {k : Nat} {m0 : MachineData} {a : NativeRustcVm.Region} {s : TState}

omit [Host] in
private theorem coef_size {f g : Array EW} (hf : f.size = 8) (hg : g.size = 8) :
    (ringCoefficients f g).size = coeffCount := by
  have h := ringCoefficients_size f.toList g
  rwa [Array.toArray_toList, Array.length_toList, hf, hg] at h

private theorem slices_same (h : RingSwitchPre a s m0) {m : MachineData} (hf : SFr m0 m) {i : Nat}
    (hi : i < 24 * coeffCount) :
    m.dmem.get? (sA m0 + BitVec.ofNat 64 i) = m0.dmem.get? (sA m0 + BitVec.ofNat 64 i) := by
  have hw := h.2.2.2.2.2.1.1.2
  refine hf.same _ fun hq ↦ ?_
  rcases hq with hq | hq | hq
  · exact NativeRustcVm.Apart.not_inRange_add h.2.2.2.2.2.1.2 hw (nw_stack h) hi hq
  · exact NativeRustcVm.Apart.not_inRange_add h.2.2.2.2.2.2.2 hw (o_noWrap h) hi hq
  · exact NativeRustcVm.Apart.not_inRange_add h.2.2.2.2.2.2.1 hw (t_noWrap h) hi hq

/-- Call `ring_target` with the original slices and the two sampled arrays. -/
theorem stepTarget (hp : Placed code k) (h : RingSwitchPre a s m0)
    (hrt : Spec (Labels.label NativeRustcVmArm.Vm.RingTarget.entryLabel) RingTargetPre RingTargetPost)
    {s2 : TState} {f g : Array EW} {m : MachineData} (hG : G3 a s2 f g m0 m) {R : MachineState → Prop}
    (cont : ∀ m', G4 a s2 f g m0 m' → Eventually (step1 Host.exe) R ⟨m', Host.addrOf (k + b6Offset)⟩) :
    Eventually (step1 Host.exe) R ⟨m, Host.addrOf (k + b5Offset)⟩ := by
  have hwf := envM_wf h hG.fr
  have hm := matchM h hG.fr
  refine exec_then (hb b5_in_code (by simp [b5]) hp) run_b5 hwf hm fun st hm' hpc ↦ ?_
  have hf := framed_block hG.fr hm hm' hwf rfl rfl (by native_decide)
  have hd := hm'.dmem_eq hwf rfl
  have hn : 464 + ringTargetStack ≤ ringSwitchStack := by native_decide
  have e0 : st.data.regs.X0.toBitVec = off (fb m0) targetOff := hm'.regs .X0 (.ptr 0 392) rfl
  have e1 : st.data.regs.X1 = m0.regs.X1 := reg_of hm' (r := .X1) (v := .reg .X20) rfl
    (by simp [Sym.eval, hG.x20])
  have e2 : st.data.regs.X2.toBitVec = off (fb m0) fOff := hm'.regs .X2 (.ptr 0 8) rfl
  have e3 : st.data.regs.X3.toBitVec = off (fb m0) gOff := hm'.regs .X3 (.ptr 0 200) rfl
  have hsl := h.2.2.2.2.2.1
  have hpre : RingTargetPre st.data := by
    simp only [RingTargetPre, ArrOk, e0, e1, e2, e3]
    exact ⟨hf.stackOk h.1 (by native_decide) hn,
      ⟨local_readable h hf (by native_decide), local_offStack h hf (by native_decide) hn⟩,
      ⟨⟨fun i hi ↦ hf.kept _ (hsl.1.1 i hi), hsl.1.2⟩, hf.apart (hN h) hsl.2 hn⟩,
      ⟨local_readable h hf (by native_decide), local_offStack h hf (by native_decide) hn⟩,
      ⟨local_readable h hf (by native_decide), local_offStack h hf (by native_decide) hn⟩⟩
  have hnext : k + b5Offset + b5.length = k + b6Offset := by rw [Nat.add_assoc, b5_next]
  refine hf.leafIn (hN h) hn (lo := targetOff) (n := 24) (by native_decide) keep_cs (by native_decide)
    (outs_frame h) hrt (by simpa only [PcOk, hnext] using hpc) hpre
    (fun _ q ↦ ⟨NativeRustcVm.SameOutside.mono q.2.1 fun _ hq ↦ hq.elim
      (fun hq ↦ .inr (.inl (by rwa [e0] at hq))) .inl, q.2.2⟩) fun m' hf' q hcs ↦ ?_
  have hfat : NativeRustcVm.EWsAt st.data.dmem (off (fb m0) fOff) f.toList := by rw [hd]; exact hG.fAt
  have hgat : NativeRustcVm.EWsAt st.data.dmem (off (fb m0) gOff) g.toList := by rw [hd]; exact hG.gAt
  have ht := q.1
  simp only [arr] at ht
  have hsl' := NativeRustcVm.ewsOf_congr (d := m0.dmem) (a := m0.regs.X1.toBitVec)
    (n := coeffCount) fun _ hi ↦ slices_same h hf hi
  rw [e0, e1, e2, e3, ringWidth, arr_of_sample hfat hG.fs, arr_of_sample hgat hG.gs, hsl'] at ht
  refine cont m' ⟨hf', (hcs .X19 rfl).trans ((Match.reg_eq hm hm' (r := .X19) rfl rfl).trans hG.x19),
    ?_, ?_, ht⟩
  · apply ts_keep h (by rw [hd]; exact hG.ts) q.2.2.2.2 q.2.1
    intro p hp
    exact hp.elim (fun hq ↦ local_within h (o := targetOff) (n := 24) (by native_decide) (by native_decide)
      (by rwa [e0] at hq))
      (stack_within h hf hn)
  · have hs : NativeRustcVm.EWsAt st.data.dmem (off (oA m0) 24) (ringCoefficients f g).toList := by
      rw [hd]; exact hG.coef
    apply NativeRustcVm.BytesAt.of_sameOutside hs q.2.1
    intro i hi hq
    have hl := coef_size hG.fs hG.gs
    rw [NativeRustcVm.length_ewsBytes, Array.length_toList, hl] at hi
    have hp := coef_within h
      (NativeRustcVm.inRange_add (a := off (oA m0) 24) hi (by decide : 1536 ≤ 2 ^ 64))
    rcases hq with hq | hq
    · rw [e0] at hq
      exact outs_frame h _ (.inl hp) (by
        have hw := fbw h
        unfold NoWrap at hw
        rw [Sym.inRange_iff (NativeRustcVm.NoWrap.sub (fbw h) (by decide : targetOff + 24 ≤ 464)),
          show (off (fb m0) targetOff).toNat = (fb m0).toNat + targetOff from
            NativeRustcVm.toNat_add_ofNat (by unfold targetOff; omega)] at hq
        exact (Sym.inRange_iff (fbw h)).mpr (by unfold targetOff at hq; omega))
    · exact NativeRustcVm.Apart.not_inRange (hf.apart (hN h) h.2.2.2.2.1.2.2.2.2.1 hn)
        (o_noWrap h) (base_noWrap (hf.stackOk h.1 (by native_decide) hn).2.1) hp hq

private theorem store_word {env : Env} {S : SState} {m : MachineData} (hm : Match env S m)
    {b : BitVec 64} {o j : Nat} {v : UInt64} (h1 : env.regions[1]? = some (b, 24))
    (ho : o + 8 ≤ 24) (hw : ∀ i < 8, findWrite 1 (o + i) S.mem = some (.load 0 j 8, i))
    (hv : env.load 0 j 8 = v.toBitVec) : NativeRustcVm.WordAt m.dmem (off b o) v := by
  have h := hm.bytesAt_write h1 ho hw
  rw [show (Sym.load 0 j 8).eval env = v.toBitVec from hv, wordBytes_reg] at h
  exact h

/-- Store the target and restore the entry's frame, leaving the full `RingW` and the transcript. -/
theorem stepExit (hp : Placed code k) (h : RingSwitchPre a s m0) {s2 : TState} {f g : Array EW}
    {m : MachineData} (hG : G4 a s2 f g m0 m) (hfs : f.size = 8) (hgs : g.size = 8)
    {R : MachineState → Prop}
    (cont : ∀ st, st.pc = retOf m0 → Saved m0 st.data →
      RingWAt st.data.dmem (oA m0) (ringTarget (sOf m0) f g) (ringCoefficients f g) →
      TStateAt st.data.dmem (tA m0) a s2 →
      SameOutside m0.dmem st.data.dmem (fun q ↦ InRange (base m0 ringSwitchStack) ringSwitchStack q ∨ outs m0 q) →
      R st) : Eventually (step1 Host.exe) R ⟨m, Host.addrOf (k + b6Offset)⟩ := by
  let env := Env.ofMachine m [(fb m0, 464), (oA m0, 24)]
  have hon : 24 ≤ ringWBytes := by native_decide
  have how := NativeRustcVm.NoWrap.mono (o_noWrap h) hon
  have hwf : env.WF :=
    Env.wf_of ⟨⟨fun i hi ↦ hG.fr.kept _ (frame_mapped h.1 frame_le i hi), fbw h⟩,
      ⟨fun i hi ↦ hG.fr.kept _ (h.2.2.2.2.1.1 i (Nat.lt_of_lt_of_le hi hon)), how⟩, trivial⟩
      (List.pairwise_pair.mpr (NativeRustcVm.Apart.mono (o_frame h).symm le_rfl le_rfl le_rfl
        (Nat.add_le_add_left hon _)))
  have hm : Match env storeS m :=
    match_ofMachine ⟨rfl, fun _ ↦ frame_aligned h.1 frame_le (by native_decide), rfl,
        fun h ↦ absurd h (by native_decide), trivial⟩
      (by rw [hG.fr.sp]; simp [Sym.eval])
      ⟨by show (m.regs.getXReg .X19).toBitVec = _; rw [hG.x19]; simp [Sym.eval]; rfl, trivial⟩
      trivial trivial trivial
  let tgt := ringTarget (sOf m0) f g
  have ht : NativeRustcVm.EWAt m.dmem (off (fb m0) targetOff) tgt := hG.tgt
  rw [NativeRustcVm.ewAt_iff, NativeRustcVm.addr_add_add, NativeRustcVm.addr_add_add] at ht
  have hw0 : env.load 0 392 8 = tgt.c0.toBitVec := load_word ht.1
  have hw1 : env.load 0 400 8 = tgt.c1.toBitVec := load_word ht.2.1
  have hw2 : env.load 0 408 8 = tgt.c2.toBitVec := load_word ht.2.2
  refine exec_then (hb b6_in_code (by simp [b6]) hp) run_b6 hwf hm fun st hm' hpc ↦ .done _ ?_
  obtain ⟨hret, hsaved⟩ := hG.fr.exit hm' hwf (by native_decide)
  have hs : SameOutside m.dmem st.data.dmem (InRange (oA m0) 24) := by
    refine NativeRustcVm.SameOutside.mono (hm'.sameOutside hwf) fun q ⟨w, hw, b, n, hb, h1, h2⟩ ↦ ?_
    have writes {S : SState} (_ : Match env S st.data)
        (h : ∀ w ∈ S.mem, w.r = 1 ∧ w.off + w.n ≤ 24) := h
    obtain ⟨hr, hn⟩ := writes hm' (by native_decide) w hw
    rw [hr] at hb
    change some (oA m0, 24) = some (b, n) at hb
    cases hb
    exact (Sym.inRange_iff how).mpr (by omega)
  refine cont st (by simpa only [PcOk, hret] using hpc) hsaved ⟨?_, coef_size hfs hgs, ?_⟩ ?_ ?_
  · rw [NativeRustcVm.ewAt_iff]
    have h0 := store_word hm' (o := 0) rfl (by native_decide) (by native_decide) hw0
    change NativeRustcVm.WordAt st.data.dmem (oA m0 + 0#64) tgt.c0 at h0
    rw [NativeRustcVm.addr_add_zero] at h0
    exact ⟨h0, store_word hm' (o := 8) rfl (by native_decide) (by native_decide) hw1,
      store_word hm' (o := 16) rfl (by native_decide) (by native_decide) hw2⟩
  · refine NativeRustcVm.BytesAt.of_sameOutside hG.coef hs fun i hi hq ↦ ?_
    have hw := o_noWrap h
    unfold NoWrap ringWBytes coeffCount at hw
    rw [Sym.inRange_iff how, NativeRustcVm.addr_add_add, NativeRustcVm.toNat_add_ofNat] at hq
    · omega
    · have hsize := coef_size hfs hgs
      rw [NativeRustcVm.length_ewsBytes, Array.length_toList, hsize] at hi
      unfold coeffCount at hi
      omega
  · exact ts_keep h hG.ts (hm'.kept hwf) hs fun _ hq ↦ .inr (Nat.lt_of_lt_of_le hq hon)
  · intro p hp
    rw [hs p (fun hq ↦ hp (.inr (.inl (Nat.lt_of_lt_of_le hq hon)))), hG.fr.same p hp]

end

end NativeRustcVmArm.Ring.Switch
