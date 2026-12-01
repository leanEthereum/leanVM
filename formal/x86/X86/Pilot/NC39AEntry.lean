module

public import X86.Pilot.NC39AKit3
public import X86.Pilot.NC39Iface

/-!
# `eq_sums`' fold block task: the entry

The prologue (the pushes, the closure's words) to the first block's head, or the return of an empty range.
-/

namespace X86.Pilot.NC39A

open X86.Sym X86.Cfg X86.Code.F.New_call_08289a04 X86.Pilot.NC39Walks X86.Pilot.NC39Model X86.Alloc X86.AllocModel

@[expose] public section

variable [AllocModel] [XHostV]

/-- **The entry**: the first block's head, or the return of an empty range. -/
theorem entryOk {k : Nat} (hp : Placed code k) : NC39Iface.EntryOk k := by
  intro m hpre
  obtain ⟨g1, g2, g3, g4⟩ := gp hpre
  obtain ⟨hmG, hnG⟩ := mapG hpre (Kept.refl m.dmem)
  have hmC := hpre.cl.map
  have aGC := ro_apartG hpre hpre.cl
  let E := Env.ofMachine m [(G m, 336), (clOf m, 40)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨hmG, hnG⟩, ⟨hmC, hpre.cl.nw⟩, trivial⟩ (List.pairwise_pair.mpr aGC)
  have hm : Match E S0 m := by
    have h0 : Match E (init [336, 40] [(.rsp, .ptr 0 328)]) m :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨((eval_ptr rfl 328).trans (g_add m)).symm, trivial⟩ trivial trivial
        trivial
    refine (h0.withAlign (r := 0) (k := 4) (by rw [Env.base_eq (b := G m) (n := 336) rfl]; omega)).withAlias ?_
    rw [Env.base_eq (b := clOf m) (n := 40) rfl]
    simp
    rfl
  have hl1 : ∀ o, o + 8 ≤ 40 → (Sym.load 1 o 8).eval E = cw m o := fun o ho => load_eq (r := 1) rfl hmC ho
  have hcond : ∀ b : Bool, (SBool.not (SBool.cmp .ult .W64 (.reg .rsi) (.reg .rdx))).eval E = b →
      (b = true ↔ eOf m ≤ sOf m) := by
    intro b hb
    simp only [SBool.eval, CmpOp.apply, low_W64, BitVec.ult] at hb
    rw [← hb]
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_lt]
    rfl
  refine walk_then hp w0 hwf (by walk_ret) rfl hm ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ ?_,
    fun st' ⟨hm', hc, hpc'⟩ => .done _ ?_, trivial⟩
  · ok_split w0_0 with hsp0 hcs0 hww0 hrg0
    refine ⟨.inl ?_, NC39Iface.Lv.all (live_frL hpre (frL_walk (m := m) hm' hwf hww0 rfl rfl) (by decide))⟩
    have hes := (hcond _ hc.1).mp rfl
    have hf := (frL_walk (m := m) hm' hwf hww0 rfl rfl).mono fun q hq => frL_T hpre (by decide) hq
    refine ⟨exit_ret (r := 0) rfl hmG (o := 328) (by decide) (by rw [g_add]) hpc',
      exit_rsp hm' rfl hsp0 (k := 336) ?_, done_le hes, hf.mono fun q hq => .inr (.inr (.inl hq)),
      fun r hr => (hm'.calleeSaved hcs0 r hr), hm'.kept hwf, hm'.df⟩
    rw [← g_add m, BitVec.add_assoc]
    rfl
  · ok_split w0_1 with hrg1 hpt1 hkp1 hmi1 hpu1 hww1 hrr1
    have hlt : sOf m < eOf m := by
      have := (hcond _ hc.1)
      simp only [Bool.false_eq_true, false_iff, Nat.not_le] at this
      exact this
    have hf := frL_walk (m := m) hm' hwf hww1 rfl rfl
    refine ⟨.inr ?_, NC39Iface.Lv.all (live_frL hpre hf (by decide))⟩
    have hk : Kept m.dmem st'.data.dmem := hm'.kept hwf
    have hw : ∀ o, o + 8 ≤ 336 →
        word st'.data.dmem (G m + BitVec.ofNat 64 o) = (loadSym w0.S1.mem 0 o 8).eval E :=
      fun o ho => hm'.word hwf (r := 0) (sz := 336) (by rw [hrr1]; rfl) rfl ho
    have hpu : ∀ p ∈ pushL, word st'.data.dmem (G m + BitVec.ofNat 64 p.2) = m.regs.get64 p.1 := fun p hp => by
      have hb : ∀ p ∈ pushL, p.2 + 8 ≤ 336 := by decide
      rw [hw p.2 (hb p hp), beq_iff_eq.mp (List.all_eq_true.mp hpu1 p hp)]
      rfl
    have hcf : CallFrame m (G m) (ws m) st'.data := by
      refine ⟨fun p hp => ?_, hm'.df, hk⟩
      simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [hw 40 (by decide), mem_of hmi1 (s := .load 1 24 8) (by simp)]; exact hl1 24 (by decide)
      · rw [hw 136 (by decide), mem_of hmi1 (s := .load 1 16 8) (by simp)]; exact hl1 16 (by decide)
      · rw [hw 144 (by decide), mem_of hmi1 (s := .load 1 8 8) (by simp)]; exact hl1 8 (by decide)
      · exact hpu (.rbx, 280) (by simp [pushL])
      · exact hpu (.r12, 288) (by simp [pushL])
      · exact hpu (.r13, 296) (by simp [pushL])
      · exact hpu (.r14, 304) (by simp [pushL])
      · exact hpu (.r15, 312) (by simp [pushL])
      · exact hpu (.rbp, 320) (by simp [pushL])
      · show word st'.data.dmem (G m + BitVec.ofNat 64 328) = word m.dmem (rspOf m)
        rw [← g_add m]
        exact word_keepL g4 hf (by decide) (by decide)
    refine ⟨hpc', Nat.le_refl _, hlt, ⟨hcf, done_le (Nat.le_refl _),
      hf.mono fun q hq => .inr (.inr (.inl (frL_T hpre (by decide) hq)))⟩, rg_of hm' rfl hpt1, ?_, ?_, ?_, ?_,
      ?_⟩
    · rw [hm'.regs .r14 _ (regs_of hrg1 (s := .reg .rsi) (by simp))]
      exact toN _
    · rw [hm'.regs .rsi _ (regs_of hrg1 (s := .load 1 0 8) (by simp))]
      exact hl1 0 (by decide)
    · exact hm'.regs .rdx _ (kp_of hkp1 (by simp))
    · rw [hm'.regs .r15 _ (regs_of hrg1 (s := .load 1 32 8) (by simp))]
      exact hl1 32 (by decide)
    · exact hm'.regs .rcx _ (regs_of hrg1 (s := .lit 9223372036854775801) (by simp))

end

end X86.Pilot.NC39A
