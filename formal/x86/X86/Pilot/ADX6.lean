module

public import X86.Pilot.ADX5
import all X86.Pilot.ADXw
public meta import X86.Code.F.Deferred_aggregate_deferred_claims
public meta import X86.Sym

/-!
# `aggregate_deferred_claims`'s exit: the frees (569 to 594) and the return

`stepI` from directive `I`: the low `eq` table's (574), the rows' (579), the low weights' (584) and `sums`' (589)
frees, the returns from `free` (573 to 593); `step594` the return; `xf_done` the frees composed.
-/

namespace X86.Pilot.ADX

open X86 X86.Model X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ADModel X86.Pilot.ADCallees X86.Pilot.ADDefs X86.Pilot.ADCuts X86.Pilot.SampleVecModel
open X86.Pilot.ADKit X86.Pilot.ADCallPre X86.Pilot.ADGrind X86.Pilot.ADLow X86.Pilot.ADHigh
open X86.Pilot.ADEntry X86.Pilot.ADXw X86.Code.F.Deferred_aggregate_deferred_claims

@[expose] public section

section
variable [XHost] [AllocModel] {K Kc D : Nat} {m : MachineData}

/-- The return from `free` at 573. -/
theorem step573 {k : Nat} (hp : Placed code k) (hpre : Pre K Kc m) {n : Nat} {hs : List (BitVec 64)}
    {EX : List (BitVec 64 × Nat)} {st : MachineState} (hA : XF k K m n 573 hs EX st) :
    Eventually stepX (XF k K m n 574 hs EX) st := by
  have hR := r0_map hpre hA.bd.ko
  let E := Env.ofMachine st.data [(R0 m, 1032)] (fun _ => 0) (Host.addrOf (k + 573)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨hR, trivial⟩ (List.pairwise_singleton _ _)
  have hrsp : rspOf st.data = R0 m + BitVec.ofNat 64 8 := hA.bd.rsp.trans (r0_8 m).symm
  have hm : Match E X573 st.data := by match_with using [X573] [hrsp] []
  ok_split x573_ok with k0 sp0 m0 rg0
  refine walk_then hp x573 hwf (by walk_ret) hA.pc hm ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  exact .done _ (xf_walk hpre hA (hm1.dmem_eq hwf m0) hm1.df ((reg_of hm1 sp0).trans (eval_ptr rfl 8))
    (reg_all hm1 k0 (by simp)) (reg_all hm1 k0 (by simp)) hpc1)

/-- **The low `eq` table's free** (574 to 578, or 579 when empty). -/
theorem step574 {k : Nat} (hp : Placed code k) (hc : Calls Kc D) (hpre : Pre K Kc m) {n : Nat}
    {hs : List (BitVec 64)} {EX : List (BitVec 64 × Nat)} {st : MachineState}
    (hA : XF k K m n 574 (fa m 208 :: hs) EX st) :
    Eventually stepX (fun st' => XF k K m n 579 hs EX st' ∨ XF k K m n 578 hs EX st') st := by
  have hR := r0_map hpre hA.bd.ko
  let E := Env.ofMachine st.data [(R0 m, 1032)] (fun _ => 0) (Host.addrOf (k + 578)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨hR, trivial⟩ (List.pairwise_singleton _ _)
  have hrsp : rspOf st.data = R0 m + BitVec.ofNat 64 8 := hA.bd.rsp.trans (r0_8 m).symm
  have hm : Match E X574 st.data := by match_with using [X574] [hrsp] []
  ok_split x574_ok with k0 sp0 m0 rg0 k1 di1 sp1 ra1 ww1 rg1
  have hcap : E.load 0 216 8 = word st.data.dmem (fa m 208) := by
    rw [load_eq (r := 0) rfl hR.1 (by decide), r0_fa m (o := 208) rfl]
  have hptr : E.load 0 40 8 = ptrAt st.data.dmem (fa m 208) := by
    rw [load_eq (r := 0) rfl hR.1 (by decide), r0_fa m (o := 32) rfl]
    exact hA.ws (32, ptrAt st.data.dmem (fa m 208)) (by simp)
  refine walk_then hp x574 hwf (by walk_ret) hA.pc hm ⟨fun st1 ⟨hm1, hc1, hpc1⟩ => ?_,
    fun st1 ⟨hm1, hc1, hpc1⟩ => ?_, trivial⟩
  · exact .done _ (.inl (xf_drop (xf_walk hpre hA (hm1.dmem_eq hwf m0) hm1.df
      ((reg_of hm1 sp0).trans (eval_ptr rfl 8)) (reg_all hm1 k0 (by simp)) (reg_all hm1 k0 (by simp)) hpc1)))
  · have hc0 : capAt st.data.dmem (fa m 208) ≠ 0 := by
      have := cnd0 E hcap hc1.1
      unfold capAt; intro h; rw [h] at this; simp at this
    have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
    have hf1 : SameOutside st.data.dmem st1.data.dmem (InLim m [(0, 0, 8)]) :=
      frR hm1 hwf ww1 (r := 0) rfl (by decide)
    have hsp1 : rspOf st1.data = R0 m := (reg_of hm1 sp1).trans (ptr0 rfl)
    have hdi1 : reg st1.data .rdi = ptrAt st.data.dmem (fa m 208) := (reg_of hm1 di1).trans hptr
    exact call_leaf hpc1 hc.fr (xf_pre hpre hA hc0 hf1 hk1 hm1.df hsp1 hdi1) fun st2 hpc2 hsp2 hq =>
      .done _ (.inr (xf_free hpre hA hc0 hf1 hk1 hm1.df hsp1 hdi1 (cs_keep hm1 k1) hpc2 hsp2 hq))

/-- The return from `free` at 578. -/
theorem step578 {k : Nat} (hp : Placed code k) (hpre : Pre K Kc m) {n : Nat} {hs : List (BitVec 64)}
    {EX : List (BitVec 64 × Nat)} {st : MachineState} (hA : XF k K m n 578 hs EX st) :
    Eventually stepX (XF k K m n 579 hs EX) st := by
  have hR := r0_map hpre hA.bd.ko
  let E := Env.ofMachine st.data [(R0 m, 1032)] (fun _ => 0) (Host.addrOf (k + 578)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨hR, trivial⟩ (List.pairwise_singleton _ _)
  have hrsp : rspOf st.data = R0 m + BitVec.ofNat 64 8 := hA.bd.rsp.trans (r0_8 m).symm
  have hm : Match E X578 st.data := by match_with using [X578] [hrsp] []
  ok_split x578_ok with k0 sp0 m0 rg0
  refine walk_then hp x578 hwf (by walk_ret) hA.pc hm ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  exact .done _ (xf_walk hpre hA (hm1.dmem_eq hwf m0) hm1.df ((reg_of hm1 sp0).trans (eval_ptr rfl 8))
    (reg_all hm1 k0 (by simp)) (reg_all hm1 k0 (by simp)) hpc1)

/-- **The rows' free** (579 to 583, or 584 when empty). -/
theorem step579 {k : Nat} (hp : Placed code k) (hc : Calls Kc D) (hpre : Pre K Kc m) {n : Nat}
    {hs : List (BitVec 64)} {EX : List (BitVec 64 × Nat)} {st : MachineState}
    (hA : XF k K m n 579 (fa m 128 :: hs) EX st) :
    Eventually stepX (fun st' => XF k K m n 584 hs EX st' ∨ XF k K m n 583 hs EX st') st := by
  have hR := r0_map hpre hA.bd.ko
  let E := Env.ofMachine st.data [(R0 m, 1032)] (fun _ => 0) (Host.addrOf (k + 583)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨hR, trivial⟩ (List.pairwise_singleton _ _)
  have hrsp : rspOf st.data = R0 m + BitVec.ofNat 64 8 := hA.bd.rsp.trans (r0_8 m).symm
  have hm : Match E X579 st.data := by match_with using [X579] [hrsp] []
  ok_split x579_ok with k0 sp0 m0 rg0 k1 di1 sp1 ra1 ww1 rg1
  have hcap : E.load 0 136 8 = word st.data.dmem (fa m 128) := by
    rw [load_eq (r := 0) rfl hR.1 (by decide), r0_fa m (o := 128) rfl]
  have hptr : E.regs .r14 = ptrAt st.data.dmem (fa m 128) := by
    exact hA.r14
  refine walk_then hp x579 hwf (by walk_ret) hA.pc hm ⟨fun st1 ⟨hm1, hc1, hpc1⟩ => ?_,
    fun st1 ⟨hm1, hc1, hpc1⟩ => ?_, trivial⟩
  · exact .done _ (.inl (xf_drop (xf_walk hpre hA (hm1.dmem_eq hwf m0) hm1.df
      ((reg_of hm1 sp0).trans (eval_ptr rfl 8)) (reg_all hm1 k0 (by simp)) (reg_all hm1 k0 (by simp)) hpc1)))
  · have hc0 : capAt st.data.dmem (fa m 128) ≠ 0 := by
      have := cnd0 E hcap hc1.1
      unfold capAt; intro h; rw [h] at this; simp at this
    have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
    have hf1 : SameOutside st.data.dmem st1.data.dmem (InLim m [(0, 0, 8)]) :=
      frR hm1 hwf ww1 (r := 0) rfl (by decide)
    have hsp1 : rspOf st1.data = R0 m := (reg_of hm1 sp1).trans (ptr0 rfl)
    have hdi1 : reg st1.data .rdi = ptrAt st.data.dmem (fa m 128) := (reg_of hm1 di1).trans hptr
    exact call_leaf hpc1 hc.fr (xf_pre hpre hA hc0 hf1 hk1 hm1.df hsp1 hdi1) fun st2 hpc2 hsp2 hq =>
      .done _ (.inr (xf_free hpre hA hc0 hf1 hk1 hm1.df hsp1 hdi1 (cs_keep hm1 k1) hpc2 hsp2 hq))

/-- The return from `free` at 583. -/
theorem step583 {k : Nat} (hp : Placed code k) (hpre : Pre K Kc m) {n : Nat} {hs : List (BitVec 64)}
    {EX : List (BitVec 64 × Nat)} {st : MachineState} (hA : XF k K m n 583 hs EX st) :
    Eventually stepX (XF k K m n 584 hs EX) st := by
  have hR := r0_map hpre hA.bd.ko
  let E := Env.ofMachine st.data [(R0 m, 1032)] (fun _ => 0) (Host.addrOf (k + 583)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨hR, trivial⟩ (List.pairwise_singleton _ _)
  have hrsp : rspOf st.data = R0 m + BitVec.ofNat 64 8 := hA.bd.rsp.trans (r0_8 m).symm
  have hm : Match E X583 st.data := by match_with using [X583] [hrsp] []
  ok_split x583_ok with k0 sp0 m0 rg0
  refine walk_then hp x583 hwf (by walk_ret) hA.pc hm ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  exact .done _ (xf_walk hpre hA (hm1.dmem_eq hwf m0) hm1.df ((reg_of hm1 sp0).trans (eval_ptr rfl 8))
    (reg_all hm1 k0 (by simp)) (reg_all hm1 k0 (by simp)) hpc1)

/-- **The low weights' free** (584 to 588, or 589 when empty). -/
theorem step584 {k : Nat} (hp : Placed code k) (hc : Calls Kc D) (hpre : Pre K Kc m) {n : Nat}
    {hs : List (BitVec 64)} {EX : List (BitVec 64 × Nat)} {st : MachineState}
    (hA : XF k K m n 584 (fa m 104 :: hs) EX st) :
    Eventually stepX (fun st' => XF k K m n 589 hs EX st' ∨ XF k K m n 588 hs EX st') st := by
  have hR := r0_map hpre hA.bd.ko
  let E := Env.ofMachine st.data [(R0 m, 1032)] (fun _ => 0) (Host.addrOf (k + 588)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨hR, trivial⟩ (List.pairwise_singleton _ _)
  have hrsp : rspOf st.data = R0 m + BitVec.ofNat 64 8 := hA.bd.rsp.trans (r0_8 m).symm
  have hm : Match E X584 st.data := by match_with using [X584] [hrsp] []
  ok_split x584_ok with k0 sp0 m0 rg0 k1 di1 sp1 ra1 ww1 rg1
  have hcap : E.load 0 112 8 = word st.data.dmem (fa m 104) := by
    rw [load_eq (r := 0) rfl hR.1 (by decide), r0_fa m (o := 104) rfl]
  have hptr : E.load 0 24 8 = ptrAt st.data.dmem (fa m 104) := by
    rw [load_eq (r := 0) rfl hR.1 (by decide), r0_fa m (o := 16) rfl]
    exact hA.ws (16, ptrAt st.data.dmem (fa m 104)) (by simp)
  refine walk_then hp x584 hwf (by walk_ret) hA.pc hm ⟨fun st1 ⟨hm1, hc1, hpc1⟩ => ?_,
    fun st1 ⟨hm1, hc1, hpc1⟩ => ?_, trivial⟩
  · exact .done _ (.inl (xf_drop (xf_walk hpre hA (hm1.dmem_eq hwf m0) hm1.df
      ((reg_of hm1 sp0).trans (eval_ptr rfl 8)) (reg_all hm1 k0 (by simp)) (reg_all hm1 k0 (by simp)) hpc1)))
  · have hc0 : capAt st.data.dmem (fa m 104) ≠ 0 := by
      have := cnd0 E hcap hc1.1
      unfold capAt; intro h; rw [h] at this; simp at this
    have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
    have hf1 : SameOutside st.data.dmem st1.data.dmem (InLim m [(0, 0, 8)]) :=
      frR hm1 hwf ww1 (r := 0) rfl (by decide)
    have hsp1 : rspOf st1.data = R0 m := (reg_of hm1 sp1).trans (ptr0 rfl)
    have hdi1 : reg st1.data .rdi = ptrAt st.data.dmem (fa m 104) := (reg_of hm1 di1).trans hptr
    exact call_leaf hpc1 hc.fr (xf_pre hpre hA hc0 hf1 hk1 hm1.df hsp1 hdi1) fun st2 hpc2 hsp2 hq =>
      .done _ (.inr (xf_free hpre hA hc0 hf1 hk1 hm1.df hsp1 hdi1 (cs_keep hm1 k1) hpc2 hsp2 hq))

/-- The return from `free` at 588. -/
theorem step588 {k : Nat} (hp : Placed code k) (hpre : Pre K Kc m) {n : Nat} {hs : List (BitVec 64)}
    {EX : List (BitVec 64 × Nat)} {st : MachineState} (hA : XF k K m n 588 hs EX st) :
    Eventually stepX (XF k K m n 589 hs EX) st := by
  have hR := r0_map hpre hA.bd.ko
  let E := Env.ofMachine st.data [(R0 m, 1032)] (fun _ => 0) (Host.addrOf (k + 588)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨hR, trivial⟩ (List.pairwise_singleton _ _)
  have hrsp : rspOf st.data = R0 m + BitVec.ofNat 64 8 := hA.bd.rsp.trans (r0_8 m).symm
  have hm : Match E X588 st.data := by match_with using [X588] [hrsp] []
  ok_split x588_ok with k0 sp0 m0 rg0
  refine walk_then hp x588 hwf (by walk_ret) hA.pc hm ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  exact .done _ (xf_walk hpre hA (hm1.dmem_eq hwf m0) hm1.df ((reg_of hm1 sp0).trans (eval_ptr rfl 8))
    (reg_all hm1 k0 (by simp)) (reg_all hm1 k0 (by simp)) hpc1)

/-- The return from `free` at 593. -/
theorem step593 {k : Nat} (hp : Placed code k) (hpre : Pre K Kc m) {n : Nat} {hs : List (BitVec 64)}
    {EX : List (BitVec 64 × Nat)} {st : MachineState} (hA : XF k K m n 593 hs EX st) :
    Eventually stepX (XF k K m n 594 hs EX) st := by
  have hR := r0_map hpre hA.bd.ko
  let E := Env.ofMachine st.data [(R0 m, 1032)] (fun _ => 0) (Host.addrOf (k + 593)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨hR, trivial⟩ (List.pairwise_singleton _ _)
  have hrsp : rspOf st.data = R0 m + BitVec.ofNat 64 8 := hA.bd.rsp.trans (r0_8 m).symm
  have hm : Match E X593 st.data := by match_with using [X593] [hrsp] []
  ok_split x593_ok with k0 sp0 m0 rg0
  refine walk_then hp x593 hwf (by walk_ret) hA.pc hm ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  exact .done _ (xf_walk hpre hA (hm1.dmem_eq hwf m0) hm1.df ((reg_of hm1 sp0).trans (eval_ptr rfl 8))
    (reg_all hm1 k0 (by simp)) (reg_all hm1 k0 (by simp)) hpc1)


end

end

end X86.Pilot.ADX
