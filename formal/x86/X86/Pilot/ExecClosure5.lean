module

public import X86.Pilot.ExecClosureFin
public import X86.Cfg.Tac
public import X86.Code.F.Execute_scalars_closure_5_24b15ee8
public meta import X86.Code.F.Execute_scalars_closure_5_24b15ee8
public meta import X86.Sym

/-!
# `execute_scalars::{closure#5}`: `|fault| fail(pc, *fault)`

The boxed fault (RCX) copied onto the stack, `ExecError::new(program, pc, fault)` into `out` (`pc` in EDX), then a
tail jump to `free` with the box. Two walks: the entry to the call (`w0`), and from the return to the jump (`w12`).
-/

namespace X86.Pilot.ExecClosure5

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.RustAllocKit X86.Pilot.ExecClosure
open X86.Code.F.Execute_scalars_closure_5_24b15ee8 X86.Cfg

@[expose] public section

/-- The registers a state leaves as they were. -/
def keeps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

/-- From the entry: region 0 the frame from the call's return slot up to the return address's end, 1 the box. -/
def S0 : SState := (init [88, 56] [(.rsp, .ptr 0 80)]).withAlias (.reg .rcx) 1 0
/-- From the return of `ExecError::new`. -/
def S12 : SState := init [88] [(.rsp, .ptr 0 8)]

sym_walk w0 := run code jumps [] 0 S0
sym_walk w12 := run code jumps [] 12 S12

theorem w0_ok : (keeps w0.S0 [.rax, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w0.S0.reg .rbx == some (.reg .rcx) && w0.S0.reg .rcx == some (.ptr 0 16) &&
    w0.S0.reg .rsp == some (.ptr 0 0) && loadSym w0.S0.mem 0 72 8 == .reg .rbx &&
    writesWithin w0.S0 [(0, 0, 12), (0, 16, 80)] && w0.S0.regions == [88, 56]) = true := by
  decide +kernel

theorem w0_fault : (List.range 7).all (fun j => loadSym w0.S0.mem 0 (16 + 8 * j) 8 == .load 1 (8 * j) 8) = true := by
  decide +kernel

theorem w12_ok : (keeps w12.S0 [.rbp, .r12, .r13, .r14, .r15] && w12.S0.reg .rbx == some (.load 0 72 8) &&
    w12.S0.reg .rdi == some (.reg .rbx) && w12.S0.reg .rsp == some (.ptr 0 80) && w12.S0.mem == [] &&
    w12.S0.regions == [88]) = true := by
  decide +kernel

variable [XHostV] [AllocModel]

/-- **The contract**: placed anywhere, `closure#2` returns `ExecError::new(program, pc, *box)` in `out`, `pc` the low
half of RDX, the box (RCX) freed. -/
theorem spec {k : Nat} (hp : Placed code k)
    (hen : Spec (Labels.label X86.Code.F.New_d537d7ad.sym) ExecErrorNew.Pre ExecErrorNew.Post)
    (hfree : Spec (Labels.label "free") FreePre FreePost) :
    Spec (Host.addrOf k) (fun m => Pre (reg m .rdx) (reg m .rcx) m)
      (fun m m' => Post (reg m .rdx) (reg m .rcx) m m') := by
  intro m hpre
  obtain ⟨hW, hs, hs8, hZ⟩ := nums hpre
  have hk := hpre.stk
  have bW := hpre.bx.w
  unfold Apart at bW
  have h80 : (rspOf m - BitVec.ofNat 64 80).toNat = (rspOf m).toNat - 80 := toNat_below (by omega)
  have hFm : Mapped m.dmem (rspOf m - BitVec.ofNat 64 80) 88 := mapped_sub hk.wMap hk.wNw (by omega) (by omega)
  have hFn : NoWrap (rspOf m - BitVec.ofNat 64 80) 88 := by unfold NoWrap; omega
  let E := Env.ofMachine m [(rspOf m - BitVec.ofNat 64 80, 88), (reg m .rcx, 56)] (fun _ => 0)
    (Host.addrOf (k + 12)).toBitVec
  have aFB : Apart (rspOf m - BitVec.ofNat 64 80) 88 (reg m .rcx) 56 := by unfold Apart; omega
  have hwf : E.WF := Env.wf_of ⟨⟨hFm, hFn⟩, ⟨hpre.bx.map, hpre.bx.nw⟩, trivial⟩ (List.pairwise_pair.mpr aFB)
  have hm : Match E S0 m := by match_auto using [S0] [below_add]
  ok_split w0_ok with hkp hbx hcx hsp hl72 hww hrg
  have hfl := List.all_eq_true.mp w0_fault
  refine walk_then hp w0 hwf (by walk_ret) rfl hm ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  have hW1 : ∀ o, o + 8 ≤ 88 → word st1.data.dmem (rspOf m - BitVec.ofNat 64 80 + BitVec.ofNat 64 o) =
      (loadSym w0.S0.mem 0 o 8).eval E :=
    fun o ho => hm1.word hwf (r := 0) (sz := 88) (by rw [hrg]; rfl) rfl ho
  have hfr : SameOutside m.dmem st1.data.dmem (InRange (rspOf m - BitVec.ofNat 64 80) 80) := by
    have h := hm1.sameOutside_range hwf hww (r := 0) (sz := 88) (lo := 0) (hi := 80) rfl (hFn.mono (by omega))
      (by decide)
    simp only [BitVec.add_zero, Nat.sub_zero] at h
    exact h
  have hoff : ∀ c o, c ≤ 80 → o = 80 - c → rspOf m - BitVec.ofNat 64 c = rspOf m - BitVec.ofNat 64 80 +
      BitVec.ofNat 64 o := fun c o hc ho => by
    apply BitVec.eq_of_toNat_eq
    rw [toNat_add_ofNat _ _ (by omega), h80, toNat_below (by omega)]
    omega
  have h1 : At1 (reg m .rdx) m st1.data := by
    refine ⟨(reg_of hm1 hsp).trans (ptr0 rfl), reg_all hm1 hkp (by simp), reg_all hm1 hkp (by simp), ?_,
      (reg_of hm1 hcx).trans ((eval_ptr rfl 16).trans (hoff 64 16 (by decide) rfl).symm), hfr, hm1.kept hwf, hm1.df⟩
    show (st1.data.regs.get64 .rdx).toNat % 2 ^ 32 = _
    rw [reg_all hm1 hkp (q := .rdx) (by simp)]
    rfl
  have hF1 : Frame1 (reg m .rcx) m st1.data := by
    refine ⟨?_, fun r hr hne => ?_, fun j hj => ?_⟩
    · rw [hoff 8 72 (by decide) rfl, hW1 72 (by decide), hl72]
      rfl
    · have hcs : r ∈ [Reg64.rax, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] := by
        revert hr hne; cases r <;> simp [calleeSaved]
      exact reg_all hm1 hkp hcs
    · rw [hoff 64 16 (by decide) rfl, BitVec.add_assoc, ← BitVec.ofNat_add, hW1 _ (by omega),
        beq_iff_eq.mp (hfl j (List.mem_range.mpr hj))]
      exact load_eq (r := 1) rfl hpre.bx.map (by omega)
  refine call_leaf (env := E) hpc1 hen (callPre hpre h1) fun st2 hpc2 hsp2 hq => ?_
  have hk2 : Kept m.dmem st2.data.dmem := h1.kept.trans hq.2.2.2.2.2.1
  let EB := Env.ofMachine st2.data [(rspOf m - BitVec.ofNat 64 80, 88)] (fun _ => 0) 0
  have hwfB : EB.WF := Env.wf_of ⟨⟨hFm.of_kept hk2, hFn⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hsp2' : rspOf st2.data = rspOf m - BitVec.ofNat 64 80 + BitVec.ofNat 64 8 := by rw [hsp2, h1.sp]
  have hmB : Match EB S12 st2.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hsp2'.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
  ok_split w12_ok with kp12 bx12 di12 sp12 mem12 rg12
  refine walk_then hp w12 hwfB (by walk_ret) hpc2 hmB ⟨fun ⟨d, pc⟩ ⟨hmd, _, hpcd⟩ => ?_, trivial⟩
  simp only [Stop.Ok] at hpcd
  subst hpcd
  have hsv := hq.2.2.2.2
  refine fin hfree hpre h1 hF1 hq ⟨?_, ?_, hmd.dmem_eq hwfB mem12, hmd.df, fun r hr hne => ?_, ?_⟩
  · exact (reg_of hmd di12).trans ((hsv.1 .rbx rfl).trans (reg_of hm1 hbx))
  · exact (reg_of hmd sp12).trans ((eval_ptr rfl 80).trans (below_add _ _))
  · have hcs : r ∈ [Reg64.rbp, .r12, .r13, .r14, .r15] := by
      revert hr hne; cases r <;> simp [calleeSaved]
    exact reg_all hmd kp12 hcs
  · rw [hoff 8 72 (by decide) rfl]
    exact (reg_of hmd bx12).trans (load_eq (r := 0) rfl (hFm.of_kept hk2) (by decide))

end

end X86.Pilot.ExecClosure5
