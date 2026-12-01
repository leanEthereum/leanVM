module

public import X86.Pilot.MallocKit
public import X86.Sym.Copy
public import X86.Code.F.Execute_fault_890cbd70
public meta import X86.Code.F.Execute_fault_890cbd70
public meta import X86.Sym

/-!
# Pilot: `cpu::execute::fault`, a fault boxed

`fault(f) = Box::new(f)` (`crates/stable_prover/lean_vm_core/src/cpu/execute.rs`), the 56-byte `Fault` passed by
reference: `malloc(56)`, a trap on null, the bytes copied into the block, the block returned. Two walks joined by
`malloc`'s contract with a nonnull result (`MallocKit.NonNull`).
-/

namespace X86.Pilot.ExecFault

open X86.Sym X86.Code.F.Execute_fault_890cbd70 X86.Alloc X86.AllocModel X86.Pilot.MallocKit

@[expose] public section

/-- The frame from `malloc`'s return address up (region 0): that slot, the push, the return address. -/
def SA : SState := init [24] [(.rsp, .ptr 0 16)]
/-- Back from `malloc`: the frame, the fault (region 1), the block (region 2). -/
def SB : SState := init [24, 56, 56] [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0), (.rax, .ptr 2 0)]

sym_walk wA := run code jumps [] 0 SA
sym_walk wB := run code jumps [] 5 SB

def kept5 : List Reg64 := [.rbp, .r12, .r13, .r14, .r15]

theorem wA_ok : (wA.S0.reg .rdi == some (.lit 56) && wA.S0.reg .rsp == some (.ptr 0 0) &&
    wA.S0.reg .rbx == some (.reg .rdi) && kept5.all (fun q => wA.S0.reg q == some (.reg q)) &&
    loadSym wA.S0.mem 0 8 8 == .reg .rbx && loadSym wA.S0.mem 0 16 8 == .load 0 16 8 &&
    writesWithin wA.S0 [(0, 0, 16)] && wA.S0.regions == [24]) = true := by decide +kernel

theorem wB_ok : (wB.S1.reg .rsp == some (.ptr 0 24) && popsOk wB.S1 0 [(.rbx, 8)] &&
    wB.S1.reg .rax == some (.ptr 2 0) && copyOk wB.S1.mem 2 0 1 0 56 && writesWithin wB.S1 [(2, 0, 56)] &&
    wB.S1.regions == [24, 56, 56]) = true := by decide +kernel

section
variable [AllocModel]

/-- The fault, by reference. -/
def fOf (m : MachineData) : BitVec 64 := reg m .rdi

/-- The caller's words: the push and the return address. -/
def ws (m : MachineData) : List (Nat × BitVec 64) := [(8, reg m .rbx), (16, word m.dmem (rspOf m))]

/-- The precondition: the stack `malloc` and the push use (`Stk 16`); the fault's 56 bytes data memory, not wrapping,
apart from the stack and the registry. -/
structure Pre (m : MachineData) : Prop where
  stk : Stk 16 m
  fMap : Mapped m.dmem (fOf m) 56
  fNw : NoWrap (fOf m) 56
  fW : Apart (fOf m) 56 (W 16 m) (stack + 24)
  fG : Apart (fOf m) 56 base size

/-- The postcondition: the box, a fresh 16-byte aligned block of 56 bytes in the registry holding the fault's bytes;
every byte outside the block, the registry and the stack below the return address as it was; the callee-saved
registers kept. -/
def Post (m m' : MachineData) : Prop :=
  reg m' .rax ≠ 0 ∧ (reg m' .rax).toNat % 16 = 0 ∧ Fresh m.dmem m'.dmem (reg m' .rax) 56 ∧
    Adds m.dmem m'.dmem (reg m' .rax) 56 ∧
    (∀ i < 56, m'.dmem.get? (reg m' .rax + BitVec.ofNat 64 i) = m.dmem.get? (fOf m + BitVec.ofNat 64 i)) ∧
    SameOutside m.dmem m'.dmem (fun q => InRange (reg m' .rax) 56 q ∨ InRange base size q ∨
      InRange (W 16 m) (stack + 16) q) ∧ Saved m m'

variable [XHostV]

theorem spec {k : Nat} (hp : Placed code k) (hmal : Spec (Labels.label "malloc") MallocPre (NonNull MallocPost)) :
    Spec (Host.addrOf k) Pre Post := by
  intro m hpre
  have hs := hpre.stk
  obtain ⟨hW, hR⟩ := hs.nat
  obtain ⟨hRm, hRn⟩ := hs.frame
  have hRG := hs.frameG
  have hs0 := hs.sp
  have w0 := hs.wNw
  unfold NoWrap at w0
  let EA := Env.ofMachine m [(R 16 m, 24)] (fun _ => 0) (Host.addrOf (k + 5)).toBitVec
  have hwf : EA.WF := Env.wf_of ⟨⟨hRm, hRn⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match EA SA m :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨((eval_ptr rfl 16).trans (r_add 16 m)).symm, trivial⟩ trivial trivial trivial
  ok_split wA_ok with hdi0 hsp0 hbx0 hk0 hw8 hw16 hww0 hr0
  refine walk_then hp wA hwf (by walk_ret) rfl hm ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  have hf1 : SameOutside m.dmem st1.data.dmem (InRange (R 16 m) 16) := by
    have h := hm1.sameOutside_range hwf hww0 (r := 0) (sz := 24) (lo := 0) (hi := 16) rfl (hRn.mono (by omega))
      (by decide)
    simp only [BitVec.add_zero, Nat.sub_zero] at h
    exact h
  have hk1 : Kept m.dmem st1.data.dmem := hm1.kept hwf
  have hsp1 : rspOf st1.data = R 16 m := (hm1.regs .rsp _ hsp0).trans (ptr0 rfl)
  have hW1 : ∀ o, o + 8 ≤ 24 → word st1.data.dmem (R 16 m + BitVec.ofNat 64 o) =
      (loadSym wA.S0.mem 0 o 8).eval EA := fun o ho => hm1.word hwf (r := 0) (sz := 24) (by rw [hr0]; rfl) rfl ho
  have hcf1 : CallFrame m (R 16 m) (ws m) st1.data := by
    refine ⟨fun p hp => ?_, hm1.df, hk1⟩
    simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact (hW1 8 (by decide)).trans (by rw [hw8]; rfl)
    · refine (hW1 16 (by decide)).trans ?_
      rw [hw16]
      show EA.load 0 16 8 = word m.dmem (rspOf m)
      rw [load_eq (r := 0) rfl hRm (by decide), r_add]
  refine call_leaf hpc1 hmal (mallocPre hs hsp1 hk1 hm1.df) fun st2 hpc2 hsp2 hq => ?_
  have hdi1 : (reg st1.data .rdi).toNat = 56 := by rw [show reg st1.data .rdi = _ from hm1.regs .rdi _ hdi0]; rfl
  obtain ⟨hp0, hF, h16, hadd, hfr, hfr1, hsv⟩ := afterMalloc hs hsp1 hk1 hf1 hq
  rw [hdi1] at hF hadd hfr hfr1
  have hk2 : Kept m.dmem st2.data.dmem := hk1.trans hsv.2.1
  have hcf2 : CallFrame m (R 16 m) (ws m) st2.data := hcf1.call hsv hfr1 fun p hp j hj hx => by
    have ho : 8 ≤ p.1 ∧ p.1 ≤ 16 := by
      simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> simp
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
    rcases hx with hx | hx | hx
    · exact RustAlloc.not_fresh hF (hRm _ (by omega)) hx
    · exact not_inRange_of_apart hRG hRn base_nw (by omega) hx
    · revert hx
      rw [r_eq, BitVec.add_assoc, ← BitVec.ofNat_add]
      range_omega
  have hsp2' : rspOf st2.data = R 16 m + BitVec.ofNat 64 8 := hsp2.trans (by rw [hsp1])
  have hbx2 : reg st2.data .rbx = fOf m := (hsv.1 .rbx rfl).trans (hm1.regs .rbx _ hbx0)
  have fW := hpre.fW
  have f0 := hpre.fNw
  unfold Apart at fW
  unfold NoWrap at f0
  have aRf : Apart (R 16 m) 24 (fOf m) 56 := by unfold Apart; omega
  have aRp : Apart (R 16 m) 24 (reg st2.data .rax) 56 :=
    (AllocZeroed.fresh_apart hF (by decide) hRm (by decide) hRn).symm
  have afp : Apart (fOf m) 56 (reg st2.data .rax) 56 :=
    (AllocZeroed.fresh_apart hF (by decide) hpre.fMap (by decide) hpre.fNw).symm
  have hRm2 : Mapped st2.data.dmem (R 16 m) 24 := hRm.of_kept hk2
  have hfm2 := hpre.fMap.of_kept hk2
  let EB := Env.ofMachine st2.data [(R 16 m, 24), (fOf m, 56), (reg st2.data .rax, 56)] (fun _ => 0) 0
  have hwfB : EB.WF := Env.wf_of ⟨⟨hRm2, hRn⟩, ⟨hfm2, hpre.fNw⟩, ⟨hF.2.2.1, hF.1⟩, trivial⟩
    (by
      show List.Pairwise _ [(R 16 m, 24), (fOf m, 56), (reg st2.data .rax, 56)]
      pairwise_apart)
  have hmB : Match EB SB st2.data := match_ofMachine ⟨rfl, rfl, rfl, trivial⟩
    ⟨hsp2'.trans (eval_ptr rfl 8).symm, hbx2.trans (ptr0 rfl).symm, (ptr0 rfl).symm, trivial⟩ trivial trivial trivial
  have hp2 : (Sym.ptr 2 0).eval EB = reg st2.data .rax := ptr0 rfl
  ok_split wB_ok with hspB hpopB haxB hcpy hwwB hrB
  refine walk_then hp wB hwfB (by walk_ret) hpc2 hmB ⟨fun st3 ⟨_, hc, _⟩ => ?_,
    fun st3 ⟨hm3, _, hpc3⟩ => .done _ ?_, trivial⟩
  · -- `malloc` returned null: excluded.
    exfalso
    have h : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 ((Sym.ptr 2 0).eval EB) ((Sym.ptr 2 0).eval EB))
      (BitVec.ofNat 64 0) = true := hc.1
    rw [hp2] at h
    simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self, beq_iff_eq] at h
    exact hp0 h
  have hfB : SameOutside st2.data.dmem st3.data.dmem (InRange (reg st2.data .rax) 56) := by
    have h := hm3.sameOutside_range hwfB hwwB (r := 2) (sz := 56) (lo := 0) (hi := 56) rfl hF.1 (by decide)
    simp only [BitVec.add_zero, Nat.sub_zero] at h
    exact h
  have hax3 : reg st3.data .rax = reg st2.data .rax := (hm3.regs .rax _ haxB).trans hp2
  have hcp : ∀ i < 56, st3.data.dmem.get? (reg st2.data .rax + BitVec.ofNat 64 i) =
      m.dmem.get? (fOf m + BitVec.ofNat 64 i) := by
    intro i hi
    have h := hm3.copy hcpy rfl (by decide) rfl hi
    simp only [Nat.zero_add] at h
    have e2 : st2.data.dmem.get? (fOf m + BitVec.ofNat 64 i) = m.dmem.get? (fOf m + BitVec.ofNat 64 i) :=
      hfr _ fun hx => by
        rcases hx with hx | hx | hx
        · exact RustAlloc.not_fresh hF (hpre.fMap i hi) hx
        · exact not_inRange_of_apart hpre.fG hpre.fNw base_nw hi hx
        · exact not_inRange_of_apart (hpre.fW.mono (Nat.le_refl _) (by omega)) hpre.fNw (hs.wNw.mono (by omega)) hi
            hx
    rw [h]
    show some ((st2.data.dmem.get? (fOf m + BitVec.ofNat 64 i)).getD 0) = _
    rw [e2]
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (hpre.fMap i hi)
    rw [hx]
    rfl
  have hlv : ∀ q, live st3.data.dmem q = live st2.data.dmem q := live_eq hfB fun i hi h =>
    not_inRange_of_apart hF.2.2.2.symm base_nw hF.1 hi h
  refine ⟨exit_ret (r := 0) rfl hRm2 (o := 16) (by decide) (hcf2.word_at (by simp [ws])) hpc3,
    exit_rsp hm3 rfl hspB (k := 24) (by rw [← r_add 16 m, BitVec.add_assoc, ← BitVec.ofNat_add]), ?_⟩
  unfold Post
  rw [hax3]
  refine ⟨hp0, h16, ⟨hF.1, hF.2.1, hF.2.2.1.of_kept (hm3.kept hwfB), hF.2.2.2⟩,
    ⟨by rw [hlv]; exact hadd.1, fun q hq => (hlv q).trans (hadd.2 q hq),
        hadd.3⟩, hcp, (hfr.trans hfB).mono fun q hq => ?_,
    exit_saved hm3 rfl hRm2 hpopB (fun p hp => ?_) (fun q hq hn => ?_), hk2.trans (hm3.kept hwfB),
    hm3.df.trans hcf2.df⟩
  · rcases hq with hq | hq
    · exact hq
    · exact .inl hq
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    subst hp
    exact ⟨by decide, hcf2.word_at (by simp [ws])⟩
  · have hk : ∀ r ∈ kept5, reg st2.data r = reg m r := fun r hr => (hsv.1 r (by
      simp only [kept5, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl <;> rfl)).trans
        (hm1.regs r _ (beq_iff_eq.mp (List.all_eq_true.mp hk0 r hr)))
    have := calleeSaved_mem hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd (by simp) hn
    all_goals exact hk _ (by simp [kept5])

end

end

end X86.Pilot.ExecFault
