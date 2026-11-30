module

public import X86.Pilot.FvPGKit
public import X86.Pilot.FvPGOpWalks

/-!
# `leanvm_fv_prove`'s guest: an instruction's error tail (1094 to 1102)

`s1094`: the instructions' buffer's `free` if allocated (`w1094`), then `FvPHd.s1100`: `errOp`, the index of
`Error::Guest` at 1102.
-/

namespace X86.Pilot.FvPG

open X86 X86.Sym X86.Code X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.ADCallees
open X86.Pilot.DropKit X86.Pilot.DropCall X86.Pilot.FvPModel X86.Pilot.FvPDefs X86.Pilot.FvPCuts X86.Pilot.FvPOwn
open X86.Pilot.FvPOut X86.Pilot.FvPGOpWalks
open X86.Code.F.Leanvm_fv_prove (code jumps)

@[expose] public section

section
variable [XHost] [AllocModel] {k K Kn : Nat} {M : Ms} {m : MachineData}

/-- The instructions' vector's capacity and buffer. -/
def wsO (oc op : BitVec 64) : List (Nat × BitVec 64) := [(480, oc), (488, op)]

omit [XHost] [AllocModel] in
theorem wsO_ok (oc op : BitVec 64) : WsOk (wsO oc op) := by
  intro w hw
  simp only [wsO, List.mem_cons, List.not_mem_nil, or_false] at hw
  unfold frame
  rcases hw with rfl | rfl <;> omega

/-- **The instructions' buffer's `free`** if allocated, at 1094. -/
theorem s1094 (hp : Placed code k) (hpre : Pre K Kn M m) (hs : Specs) {oc op : BitVec 64}
    {st : MachineState} (hT : TP k K m 1094 (optF oc op) (wsO oc op) st) {R : MachineState → Prop}
    (cont : ∀ st', TP k K m 1100 [] (wsO oc op) st' → Eventually stepX R st') : Eventually stepX R st := by
  have hk := hT.bd.kept
  have hwf := E_wf hpre hk (Host.addrOf (k + 1100)).toBitVec
  have hm := E_match hT.bd.rsp (Host.addrOf (k + 1100)).toBitVec
  have hlc := ld hpre hk hT.ws (o := 480) (v := oc) (by simp [wsO]) (by decide) (Host.addrOf (k + 1100)).toBitVec
  have hlp := ld hpre hk hT.ws (o := 488) (v := op) (by simp [wsO]) (by decide) (Host.addrOf (k + 1100)).toBitVec
  ok_split f1094 with s0 m0 g0 s1 g1 v1 d1
  refine walk_then hp w1094 hwf (by walk_ret) hT.pc hm ⟨fun st1 hh => ?_, fun st1 hh => ?_, trivial⟩
  · have h0 := hh.2.1.1
    dsimp only at h0
    rw [loadZ, beq_iff_eq, hlc] at h0
    rw [show optF oc op = [] by rw [h0]; rfl] at hT
    exact cont st1 (leafAt hpre hT hh rfl s0 m0).1
  · have h0 := hh.2.1.1
    dsimp only at h0
    rw [loadZ, beq_eq_false_iff_ne, hlc] at h0
    rw [show optF oc op = [frP op] from (List.append_nil _).symm.trans (optF_ne op [] h0)] at hT
    exact leafDrop hpre hT hh rfl s1 v1 ((hh.1.regs .rdi _ d1).trans hlp) (fun h => (rsi_not rfl h).elim)
      (wsO_ok _ _) hs.fr fun st' hT' _ _ => cont st' hT'

/-- **An instruction's error** from 1094: the buffer freed, `Error::Guest` at 1102. -/
theorem errOp (hp : Placed code k) (hpre : Pre K Kn M m) (hs : Specs) {oc op : BitVec 64}
    {st : MachineState} (hT : TP k K m 1094 (optF oc op) (wsO oc op) st) (hans : ans M m = .error .guest) :
    Eventually stepX (At k K m 1102 (IErr M m .guest)) st :=
  s1094 hp hpre hs hT fun _ hT' => FvPHd.s1100 hp hpre hT' hans

end

end

end X86.Pilot.FvPG
