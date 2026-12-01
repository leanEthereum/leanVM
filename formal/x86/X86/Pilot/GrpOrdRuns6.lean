module

public import X86.Pilot.GrpOrdRuns5

/-!
# `child::group_order`: a turn of the runs' loop

`fromG`: `w156`'s leaves. `runsTurn`: `w146`'s leaves: a run starts (`g_pow`, then `fromG`) or the group repeats (the
head at `i + 1`, or 180).
-/

namespace X86.Pilot.GrpOrd

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.RustAllocKit X86.Code.F.Child_group_order_2b94b1a9

@[expose] public section

section
variable [AllocModel] [XHostV]

omit [XHostV] in
theorem MemR.congr {m : MachineData} {ob rb : BitVec 64} {d d' : MachineData} (h : MemR m ob rb d)
    (hd : d'.dmem = d.dmem) (hdf : d'.df = d.df) : MemR m ob rb d' := by
  obtain ⟨⟨z, nz, lv, o8, onz⟩, f, ⟨cw, cd, ck⟩, v⟩ := h
  refine ⟨⟨z, ?_, ?_, o8, ?_⟩, ?_, ⟨?_, hdf.trans cd, ?_⟩, ?_⟩ <;> rw [hd] <;> assumption

omit [AllocModel] [XHostV] in
theorem cE_eval [Labels] (E : Env) {m : MachineData} {i : Nat} (h14 : E.regs .r14 = BitVec.ofNat 64 (24 * nOf m))
    (h15 : E.regs .r15 = BitVec.ofNat 64 (24 * i)) (hi : i < nOf m) (hn : 24 * nOf m < 2 ^ 63) {b : Bool}
    (hb : (SBool.cmp .eq .W64 (.reg .r14) (.bin .add .W64 (.lit 24) (.reg .r15))).eval E = b) :
    b = true ↔ i + 1 = nOf m := by
  simp only [SBool.eval, CmpOp.apply, low_W64, Sym.eval] at hb
  rw [h14, h15, ofNat_add64] at hb
  rw [← hb, beq_iff_eq]
  constructor
  · intro e
    have := ofNat_inj64 (by omega_only [hn]) (by omega_only [hn, hi]) e
    omega
  · intro e
    rw [show 24 + 24 * i = 24 * nOf m by omega]

/-- **From 156**: the runs' head at `i + 1`, or 180. -/
theorem fromG {k : Nat} (hp : Placed code k) {m : MachineData} (h : Pre m) {ob rb : BitVec 64} {i : Nat}
    {st : MachineState} (hA : AtG k m ob rb i st) :
    Eventually (stepX) (fun st' => At146 k m ob rb (i + 1) st' ∨ At180 k m ob rb st') st := by
  have hwf := wf156 h hA
  have hm := match156 h hA
  obtain ⟨-, hl⟩ := lenG h hA
  have hn24 := h.n24
  have hgl := gN_le h
  let E := E156 k m rb (runs (ord m) i).length st.data
  refine walk_then hp w156 hwf (by walk_ret) hA.pc hm ⟨fun st1 ⟨hm1, hc, hpc⟩ => .done _ (.inr ?_),
    fun st1 ⟨hm1, hc, hpc⟩ => .done _ (.inl ?_), fun _ ⟨_, hc, _⟩ => ?_, trivial⟩
  · have P := post156 h hA hm1
    have e := (cE_eval E hA.r14 hA.r15 hA.lt hn24 hc.1).mp rfl
    have hL : (runs (ord m) (i + 1)).length = gN m := by rw [e, ← h.runsOk]; rfl
    exact ⟨hpc, P.rsp, P.rbx, P.r8, P.r12.trans (by rw [hL]), P.len.trans (by rw [hL]), P.mem,
      by rw [← hL]; exact P.done⟩
  · have P := post156 h hA hm1
    have e : i + 1 ≠ nOf m := fun e => absurd ((cE_eval E hA.r14 hA.r15 hA.lt hn24 hc.1).mpr e) (by decide)
    have hi := hA.lt
    exact ⟨hpc, by omega, P.rsp, P.rbx, P.rsi, P.r8, P.r12, P.r14, P.r15, P.cl.trans (by simp),
      fun _ => P.rax, P.len, P.mem, P.srtd, P.done⟩
  · exfalso
    have e := hc.1
    simp only [SBool.eval, CmpOp.apply, low_W64, Sym.eval, Bool.not_eq_false', beq_iff_eq] at e
    rw [show E.regs .r12 = _ from hA.r12, show E.load 0 32 8 = word st.data.dmem (B m + BitVec.ofNat 64 32) from
      load_eq (r := 0) rfl (hwf.mapped 0 _ _ rfl) (by decide), hA.mem.vec (32, BitVec.ofNat 64 (gN m)) (by simp)] at e
    have := ofNat_inj64 (by omega_only [hl, hgl, hn24]) (by omega_only [hgl, hn24]) e
    omega

end

end

end X86.Pilot.GrpOrd
