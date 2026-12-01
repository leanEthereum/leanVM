module

public import X86.Pilot.GrpOrdAlloc3

/-!
# `child::group_order`: from 103

`alloc`: no member (180), no group (the runs' head with `runs` dangling), or `runs`' allocation (`aCall2`); the
capacity check's panic refuted (`ovf_eval`).
-/

namespace X86.Pilot.GrpOrd

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.RustAllocKit X86.Code.F.Child_group_order_2b94b1a9

@[expose] public section

section
variable [AllocModel] [XHostV]

/-- **From 103**: the runs' head at `i = 0`, or 180. -/
theorem alloc {k : Nat} (hp : Placed code k)
    (hra : Spec (Labels.label raL) RustAlloc.Pre (NonNull RustAlloc.Post)) {m : MachineData} (h : Pre m)
    {ob : BitVec 64} {st : MachineState} (hA : At103 k m ob st) :
    Eventually (stepX) (fun st' => (∃ rb, At146 k m ob rb 0 st') ∨ ∃ rb, At180 k m ob rb st') st := by
  have hgl := gN_le h
  have hn24 := h.n24
  have hk := hA.mem.cf.kept
  let E := EF m st.data (Host.addrOf (k + 123)).toBitVec
  have hwf : E.WF := wf_F h hk _
  have h0 : Match E (init [160] [(.rsp, .ptr 0 16)]) st.data := match_ofMachine ⟨rfl, trivial⟩
    ⟨hA.rsp.trans (eval_ptr rfl 16).symm, trivial⟩ trivial trivial trivial
  have hm : Match E SB st.data := h0.withAlign (by show (B m).toNat % 2 ^ 4 = 0; exact al_F h)
  ok_split w103_ok with n0 n1 c1 r141 r151 x5 x6 x7 x8 x9 x10 x11
  have h16 : 16 * gN m ≤ 9223372036854775800 := by omega_only [hgl, hn24]
  have hsh : (Sym.bin .shl .W64 (.reg .r8) (.lit 4)).eval E = BitVec.ofNat 64 (16 * gN m) := by
    show BinOp.apply .shl .W64 (reg st.data .r8) (BitVec.ofNat 64 4) = _
    rw [hA.r8, shl4 (by omega_only [h16])]
  have hnl : nOf m < 2 ^ 64 := by omega_only [hn24]
  refine walk_then hp w103 hwf (by walk_ret) hA.pc hm ⟨fun st1 ⟨hm1, hc, hpc⟩ => .done _ (.inr ⟨8#64, ?_⟩),
    fun st1 ⟨hm1, hc, hpc⟩ => .done _ (.inl ⟨8#64, ?_⟩),
    fun st1 ⟨hm1, hc, hpc⟩ => Eventually.mono (aCall2 hp hra h hA hm1 hpc ?_) fun _ h' => .inl h',
    fun _ ⟨_, hc, _⟩ => ?_, trivial⟩
  · have hn := (test0 E (y := .reg .r9) hA.r9 hnl hc.1).mp rfl
    have hg : gN m = 0 := by omega
    obtain ⟨hR, -, hsp, hbx, -, h12, h8, h48⟩ := noAlloc h hA n0 hm1 hg
    exact ⟨hpc, hsp, hbx, h8, h12.trans (by rw [hg]; rfl), h48.trans (by rw [hg]; rfl), hR,
      fun r hr => absurd hr (by omega)⟩
  · have hn : nOf m ≠ 0 := fun e => absurd ((test0 E (y := .reg .r9) hA.r9 hnl hc.1).mpr e) (by decide)
    have hg : gN m = 0 := by
      have := (test0 E hsh (by omega_only [h16]) hc.2.1).mp rfl
      omega
    obtain ⟨hR, hO, hsp, hbx, hsi, h12, h8, h48⟩ := noAlloc h hA n1 hm1 hg
    exact ⟨hpc, Nat.pos_of_ne_zero hn, hsp, hbx, hsi, h8, h12, (hm1.regs _ _ r141).trans (n24R_eval E .r9 hA.r9 hn24),
      hm1.regs _ _ r151, (congrArg (low .W8) (hm1.regs _ _ c1)).trans (by show low .W8 (BitVec.ofNat 64 0) = _; decide),
      fun e => absurd rfl e, h48, hR, hO, fun r hr => absurd hr (Nat.not_lt_zero _)⟩
  · intro hg
    exact absurd ((test0 E hsh (by omega_only [h16]) hc.1).mpr (by omega)) (by decide)
  · exfalso
    exact absurd ((ovf_eval E hA.r8 h16).symm.trans hc.1) (by decide)

end

end

end X86.Pilot.GrpOrd
