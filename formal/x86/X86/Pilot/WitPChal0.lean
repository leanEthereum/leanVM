module

public import X86.Pilot.WitPChalKit
public import X86.Pilot.WitPWalks01
public import X86.Cfg.Tac2
public meta import X86.Code.F.Prove
public meta import X86.Sym

/-!
# `Witness::prove`'s challenges: the prologue (walk `w0`, to cut 10)

The six pushes, RBP the frame pointer, RSP aligned down to 32 less 32 (`At10`: the caller's words at `PB`, the
argument registers as at the entry).
-/

namespace X86.Pilot.WitPChal

open X86 X86.Sym X86.Cfg X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
  X86.Pilot.WitPModel X86.Pilot.WitPDefs X86.Pilot.WitPCuts X86.Pilot.WitPWalks X86.Pilot.WitPWalksKit
  X86.Code.F.Prove
open X86.Pilot.StackOpenDefs (at')

@[expose] public section

section
variable [XHost] [AllocModel]

/-- **Cut 10**, after the prologue: RSP 32 below the aligned frame top (`G m + 87904`), RBP the frame pointer, the
caller's words at `PB`, only the pushes written, the argument registers as at the entry. -/
structure At10 (k : Nat) (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 10)
  rsp : rspOf st.data = G m + BitVec.ofNat 64 87904
  cf : CallFrame m (PB m) (svWs m) st.data
  fr : SameOutside m.dmem st.data.dmem (InRange (PB m) 48)
  kr : ∀ q ∈ [Reg64.rdi, .rsi, .rdx, .rcx, .r8, .r9], reg st.data q = reg m q
  rbp : reg st.data .rbp = at' (PB m) 40

/-- **The prologue.** -/
theorem toA10 {C : Callees} {R : Rep C} {K k : Nat} (hp : Placed code k) (hK : 32 ≤ K) {m : MachineData}
    (hpre : Pre C R K m) : Eventually stepX (At10 k m) ⟨m, Host.addrOf k⟩ := by
  have gm := geo hpre hK
  have pb := gm.pb
  have h0 := gm.h0
  have h8 := gm.h8
  obtain ⟨sm, sn, -⟩ := stackPart hpre (b := PB m) (n := 56) (by omega) (by omega)
  have snw := sn
  unfold NoWrap at snw
  let E0 := Env.ofMachine m [(PB m, 56)] (fun _ => 0) 0
  have hwf0 : E0.WF := Env.wf_of ⟨⟨sm, sn⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm0 : Match E0 S0 m :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨((eval_ptr rfl 48).trans (pb_add m)).symm, trivial⟩ trivial trivial trivial
  ok_split w0_ok with e_k e_bp e_sp l0 l8 l16 l24 l32 l40 e_ww e_rg
  refine walk_then hp w0 hwf0 (by walk_ret) (by rw [Nat.add_zero]) hm0 ⟨fun st1 ⟨hm1, _, hpc1⟩ ↦ ?_, trivial⟩
  have hf1 : SameOutside m.dmem st1.data.dmem (InRange (PB m) 48) := by
    have h' := hm1.sameOutside_range hwf0 e_ww (r := 0) (sz := 56) (lo := 0) (hi := 48) rfl (sn.mono (by decide))
      (by decide)
    simp only [BitVec.add_zero, Nat.sub_zero] at h'
    exact h'
  have hk1 : Kept m.dmem st1.data.dmem := hm1.kept hwf0
  have hrsp1 : rspOf st1.data = G m + BitVec.ofNat 64 87904 := by
    rw [show rspOf st1.data = _ from hm1.regs .rsp _ e_sp]
    show BinOp.apply .sub .W64 (BinOp.apply .and .W64 ((Sym.ptr 0 0).eval E0) (BitVec.ofNat 64 18446744073709551584))
      (BitVec.ofNat 64 32) = _
    rw [show (Sym.ptr 0 0).eval E0 = PB m from ptr0 rfl]
    simp only [BinOp.apply, low_W64, ext_W64]
    apply BitVec.eq_of_toNat_eq
    have ha := X86.and_m32 (PB m)
    rw [pb] at ha
    have hg := gm.g
    have a1 := gm.al1
    rw [toNat_add_ofNat _ _ (by omega), toNat_below (by rw [ha]; omega), ha, hg]
    omega
  have hcf1 : CallFrame m (PB m) (svWs m) st1.data := by
    refine ⟨fun w hw ↦ ?_, hm1.df, hk1⟩
    simp only [svWs, List.mem_cons, List.not_mem_nil, or_false] at hw
    have hs : ∀ i < 6, ∀ q : Reg64, loadSym w0.S0.mem 0 (8 * i) 8 = .reg q →
        word st1.data.dmem (PB m + BitVec.ofNat 64 (8 * i)) = reg m q := fun i hi q hq ↦ by
      rw [hm1.word hwf0 (r := 0) (o := 8 * i) (sz := 56) (by rw [e_rg]; rfl) rfl (by omega), hq]
      rfl
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hs 0 (by decide) _ (l0)
    · exact hs 1 (by decide) _ (l8)
    · exact hs 2 (by decide) _ (l16)
    · exact hs 3 (by decide) _ (l24)
    · exact hs 4 (by decide) _ (l32)
    · exact hs 5 (by decide) _ (l40)
    · show word st1.data.dmem (PB m + BitVec.ofNat 64 48) = _
      rw [hf1.word fun j hj hx ↦ by
        rw [inRange_iff (by omega), toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega),
          toNat_add_ofNat _ _ (by omega)] at hx
        omega, pb_add]
  refine .done _ ⟨hpc1, hrsp1, hcf1, hf1, fun q hq ↦ ?_, ?_⟩
  · have hq' : q ∈ [Reg64.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq ⊢
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    exact reg_all hm1 e_k hq'
  · exact (reg_of hm1 e_bp).trans (eval_ptr rfl 40)

end

end

end X86.Pilot.WitPChal
