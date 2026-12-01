module

public import X86.Pilot.AHxLimbCall

/-!
# `apply_hint`, arm 13: a limb's `put`

`A502 j`: back from the `j`th `put` (`j` limbs written), the model's run of `j` `put`s done (`PBits.putsF`).
`callPut`: from the call of `put` on limb `j` at RSP `R 208 m`, the machine reaches `A502 (j + 1)`.
`exit_regsW`: the exit's callee-saved registers from the caller's words alone.
-/

namespace X86.Pilot.AHxLimb

open X86 X86.Sym X86.Code.F.Execute_apply_hint_73260f48 X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.ApplyHint
  X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsMemCall X86.Pilot.ExecScalarsMemSpec X86.Pilot.ExecScalarsDec
  X86.Pilot.ExecScalarsCuts X86.Pilot.PutModel X86.Cfg X86.Pilot.ExecPages X86.Pilot.AHxInv X86.Pilot.PushKit
open X86.Pilot.PBits (MemAt WinN putsF putsF_le putsF_succ winN_call memEff_trans cstk8 effOf putOk)

@[expose] public section

theorem add32_nat (x y : BitVec 64) : (BinOp.apply .add .W32 x y).toNat = (x.toNat + y.toNat) % 2 ^ 32 := by
  simp only [BinOp.apply, low, ext, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_add]
  omega

/-- The exit's callee-saved registers: all six popped from the caller's words. -/
theorem exit_regsW {m d : MachineData} {B : BitVec 64} (hw : WordsAt d.dmem B (ApplyHint.ws m)) :
    (∀ p ∈ pushes, p.2 + 8 ≤ 216 ∧ word d.dmem (B + BitVec.ofNat 64 p.2) = reg m p.1) ∧
      ∀ q, calleeSaved q = true → q ∉ pushes.map Prod.fst → reg d q = reg m q := by
  have hw' : ∀ {o : Nat} {v : BitVec 64}, (o, v) ∈ ApplyHint.ws m → word d.dmem (B + BitVec.ofNat 64 o) = v :=
    fun h => hw (_, _) h
  refine ⟨fun p hp => ?_, fun q hq hn => ?_⟩
  · simp only [pushes, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, hw' (by simp [ApplyHint.ws])⟩
  · have := calleeSaved_mem hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> exact absurd (by simp [pushes]) hn

variable [AllocModel] [XHostV]

/-- Back from the `j`th `put`. -/
structure A502 (k : Nat) (m : MachineData) (st : MachineState) (j : Nat) : Prop where
  pc : st.pc = Host.addrOf (k + 502)
  rsp : rspOf st.data = R 208 m + BitVec.ofNat 64 8
  rax : reg st.data .rax = 0
  r14 : reg st.data .r14 = BitVec.ofNat 64 j
  rbx : reg st.data .rbx = lenW m
  r15 : reg st.data .r15 = BitVec.ofNat 64 (cB m)
  rbp : reg st.data .rbp = MOf m
  words : WordsAt st.data.dmem (R 208 m) (ApplyHint.ws m)
  w152 : word st.data.dmem (R 208 m + BitVec.ofNat 64 152) = (vE m).2
  df : st.data.df = m.df
  le : j ≤ lenOf m
  ok1 : c1 m < 2 ^ 28
  ok2 : runE m ≤ 2 ^ 28
  eff : ∃ mw, putsF (fL m) (memOf m.dmem (MOf m)) j = some mw ∧ MemEff m.dmem st.data.dmem (MOf m) (WinN N m) mw

theorem callPut {k : Nat} (hput : PutSpec) {m : MachineData} (hb : BP m) {st1 : MachineState} {j : Nat}
    (hpc : st1.pc = Labels.label putL ∧ retOf st1.data = Host.addrOf (k + 502))
    (hsp : rspOf st1.data = R 208 m) (hdi : reg st1.data .rdi = MOf m)
    (hsi : reg st1.data .rsi = BitVec.ofNat 64 (cB m + j)) (hdx : reg st1.data .rdx = limb m j)
    (hcx : reg st1.data .rcx = 0#64) (h14 : reg st1.data .r14 = BitVec.ofNat 64 (j + 1))
    (hbx : reg st1.data .rbx = lenW m) (h15 : reg st1.data .r15 = BitVec.ofNat 64 (cB m))
    (hbp : reg st1.data .rbp = MOf m) (hw : WordsAt st1.data.dmem (R 208 m) (ApplyHint.ws m))
    (h152 : word st1.data.dmem (R 208 m + BitVec.ofNat 64 152) = (vE m).2) (hdf : st1.data.df = m.df)
    (hlt : j < lenOf m) (ok1 : c1 m < 2 ^ 28) (ok2 : runE m ≤ 2 ^ 28)
    (heff : ∃ mw, putsF (fL m) (memOf m.dmem (MOf m)) j = some mw ∧
      MemEff m.dmem st1.data.dmem (MOf m) (WinN N m) mw) :
    Eventually (stepX) (fun s => A502 k m s (j + 1)) st1 := by
  have hM := hb.mem
  obtain ⟨mw, hmw, he1⟩ := heff
  have hsp' : rspOf st1.data = rspOf m - BitVec.ofNat 64 208 := hsp
  have hkn : 208 + (cStk - 8) ≤ N := by unfold N cStk; omega
  obtain ⟨m', hput1, hputs⟩ := putsF_succ hmw (putsF_le (hb.fit ok1 ok2) (by omega : j + 1 ≤ lenOf m))
  have hcl : cB m + j < 2 ^ 28 := by unfold runE at ok2; unfold cB; omega
  have hmod : (BitVec.ofNat 64 (cB m + j)).toNat = cB m + j := by rw [BitVec.toNat_ofNat]; omega
  have hfj : (memOf st1.data.dmem (reg st1.data .rdi), (reg st1.data .rsi).toNat, (reg st1.data .rdx,
      reg st1.data .rcx)) = (mw, (fL m j).1, (fL m j).2) := by
    rw [hdi, hsi, hdx, hcx, he1.dec, hmod]
    rfl
  have e := hfj
  simp only [Prod.mk.injEq] at e
  obtain ⟨e1, e2, e3⟩ := e
  have hP : PutPre st1.data := by
    refine ⟨?_, ?_, ?_⟩
    · rw [hdi]
      exact (hM.sub he1 (hdf) hsp' hkn (by decide)).toCall
    · rw [hsi, hmod]; omega
    · rw [e1, e2, e3, hput1]
      simp
  refine call_leaf (env := Env.ofMachine st1.data [] (fun _ => 0) 0) hpc hput hP fun st2 hpc2 hsp2 hq => ?_
  have hok : (memOf st1.data.dmem (reg st1.data .rdi)).put (reg st1.data .rsi).toNat
      (reg st1.data .rdx, reg st1.data .rcx) = .ok m' := by
    rw [e1, e2, e3]
    exact putE_sound hput1
  obtain ⟨hax2, he12⟩ := hq.1 m' hok
  rw [hdi] at he12
  have he2 := memEff_trans (Y := Win st1.data) he1 he12 fun q h => hM.winSub hsp' (n' := cStk - 8) hkn
    (by rw [winN_call]; exact h)
  have hcs := hq.2.1
  have hkp : ∀ t, 8 ≤ t → t < 216 → st2.data.dmem.get? (R 208 m + BitVec.ofNat 64 t) =
      st1.data.dmem.get? (R 208 m + BitVec.ofNat 64 t) := fun t h1 h2 =>
    hM.keep he1 he12 (fr_win hM h2) (notWin hM hsp h1 h2)
  have hw2 : WordsAt st2.data.dmem (R 208 m) (ApplyHint.ws m) := fun p hp => by
    have hp1 : 160 ≤ p.1 ∧ p.1 ≤ 208 := by
      simp only [ApplyHint.ws, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    refine (word_congr fun i hi => ?_).trans (hw p hp)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hkp _ (by omega) (by omega)
  have h152' : word st2.data.dmem (R 208 m + BitVec.ofNat 64 152) = (vE m).2 := by
    refine (word_congr fun i hi => ?_).trans h152
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hkp _ (by omega) (by omega)
  refine .done _ ⟨hpc2, by rw [hsp2, hsp], hax2, ?_, ?_, ?_, ?_, hw2, h152',
    hq.2.2.trans hdf, hlt, ok1, ok2, ⟨m', hputs, he2⟩⟩
  · show st2.data.regs.get64 _ = _; rw [hcs .r14 rfl]; exact h14
  · show st2.data.regs.get64 _ = _; rw [hcs .rbx rfl]; exact hbx
  · show st2.data.regs.get64 _ = _; rw [hcs .r15 rfl]; exact h15
  · show st2.data.regs.get64 _ = _; rw [hcs .rbp rfl]; exact hbp

end

end X86.Pilot.AHxLimb
