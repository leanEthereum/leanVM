module

public import X86.Pilot.ExecScalarsRestChain
public meta import X86.Code.F.Execute_execute_scalars
public meta import X86.Sym

/-!
# `cpu::execute::execute_scalars`: the vectors' frees

From a point, a walk to `free` of the vector at a frame offset when its capacity is nonzero, else to the next cut:
`next` (`v0`, 1118), the links' slots (`v1`, 1123), `chains` (`v2`, 1128), `edges` (`v3`, 1133, through `jmp _209`).
-/

namespace X86.Pilot.ExecScalarsRest

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.ExecPages
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsCongr X86.Pilot.ExecScalarsLoop
open X86.Pilot.ExecScalarsKeep X86.Pilot.ExecScalarsCuts X86.Pilot.ExecScalarsMemAt X86.Pilot.DropKit
open X86.Code.F.Execute_execute_scalars

@[expose] public section

theorem cutOk_parts {S : SState} (h : cutOk S = true) :
    S.reg .rsp = some (.ptr 0 8) ∧ writesWithin S [] = true ∧ S.regions = [1752] := by
  simp only [cutOk, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

theorem callOk_parts {S : SState} {p : Nat} (h : callOk S p = true) :
    S.reg .rsp = some (.ptr 0 0) ∧ S.reg .rdi = some (.load 0 p 8) ∧ writesWithin S [(0, 0, 8)] = true := by
  simp only [callOk, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2⟩

theorem band {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  cases a <;> cases b <;> simp_all

theorem vblk_nz {d : DataMem} {v : BitVec 64} {e : Nat} (he : 0 < e) :
    (vblk d v e).2 = 0 ↔ word d v = 0 := by
  show blkAt d v e = 0 ↔ _
  unfold blkAt capAt
  constructor
  · intro h
    apply BitVec.eq_of_toNat_eq
    show _ = 0
    by_cases h0 : (word d v).toNat = 0
    · exact h0
    · simp only [h0, ↓reduceIte] at h
      exact absurd h (Nat.mul_ne_zero h0 (by omega))
  · intro h
    rw [h]
    rfl

variable [AllocModel] [XHost]

section
variable {S : Sem} {GR : GRep S} {k : Nat} {m : MachineData} {sF : StW S.G} {d0 : MachineData}

/-- **`next`'s free** (1118 to 1123). -/
theorem v0 (hp : Placed code k) (hfree : Spec (Labels.label "free") FreePre FreePost) (hB : RB GR m sF d0)
    {L : List (BitVec 64 × Nat)} (hL : ∀ b ∈ L, OwnR m d0.dmem b) (hd : ∀ b' ∈ L, RR b' (nB d0.dmem (Fr m)))
    {st : MachineState} (hP : RPt k 1118 m d0 L st) :
    Eventually stepX (RPt k 1123 m d0 (L ++ nzL (nB d0.dmem (Fr m)))) st := by
  have hs := hB.hs
  have hF8 := pt_f8 hs hP
  have hwf : (Env.ofMachine st.data [(F8 m, 1752)] (fun _ => 0) (Host.addrOf (k + 1123)).toBitVec).WF := by
    refine Env.wf_of ?_ ?_
    · simp only [Env.ofMachine_regions, Env.ofMachine_mem0, AllOf]
      exact ⟨hF8, trivial⟩
    · simp only [Env.ofMachine_regions, List.pairwise_cons, List.not_mem_nil, false_implies, implies_true,
        List.Pairwise.nil, and_true]
  let E := Env.ofMachine st.data [(F8 m, 1752)] (fun _ => 0) (Host.addrOf (k + 1123)).toBitVec
  have hrsp8 : st.data.regs.get64 .rsp = F8 m + BitVec.ofNat 64 8 := hP.rsp.trans (f8_add hs).symm
  have hm : Match E SF st.data := by match_with using [SF] [hrsp8] []
  have hc : E.load 0 920 8 = word d0.dmem (at' (Fr m) 912) := by
    rw [load_eq (r := 0) rfl hF8.1 (by decide), show F8 m + BitVec.ofNat 64 920 = at' (Fr m) 912 from f8_at hs 912]
    exact pt_fw hs hL hP.eff (by decide)
  have hpt : E.load 0 928 8 = word d0.dmem (at' (Fr m) 920) := by
    rw [load_eq (r := 0) rfl hF8.1 (by decide), show F8 m + BitVec.ofNat 64 928 = at' (Fr m) 920 from f8_at hs 920]
    exact pt_fw hs hL hP.eff (by decide)
  have hz : (nB d0.dmem (Fr m)).2 = 0 ↔ word d0.dmem (at' (Fr m) 912) = 0 := vblk_nz (by decide)
  walk_open hp wV0 hwf hP.pc hm [] [] as st1 hm1 hc1 hpc1
  · obtain ⟨g1, g2, -⟩ := cutOk_parts (band wV0_f).1
    have h0 := hz.mpr (zc_true hc hc1.1)
    rw [show nzL (nB d0.dmem (Fr m)) = [] by simp [nzL, h0], List.append_nil]
    refine .done _ (vcut hs hL hP ((frR hm1 hwf g2 (r := 0) rfl (by decide)).mono fun q ⟨_, hp', _⟩ =>
      absurd hp' List.not_mem_nil) (hm1.kept hwf) hm1.df ?_ hpc1)
    exact (reg_of hm1 g1).trans ((eval_ptr rfl 8).trans ((f8_add hs).trans hP.rsp.symm))
  · obtain ⟨g1, g2, g3⟩ := callOk_parts (band wV0_f).2
    have h0 : (nB d0.dmem (Fr m)).2 ≠ 0 := fun h => zc_false hc hc1.1 (hz.mp h)
    rw [show nzL (nB d0.dmem (Fr m)) = [nB d0.dmem (Fr m)] by simp [nzL, h0]]
    refine vcall hs hfree hL hB.df (hB.own _ (by simp [fgL]) h0) hd hP
      ((frR hm1 hwf g3 (r := 0) rfl (by decide)).mono fun q h => slot_win hs h) (hm1.kept hwf) hm1.df
      ((reg_of hm1 g1).trans (ptr0 rfl)) ?_ hpc1
    refine (reg_of hm1 g2).trans (hpt.trans ?_)
    show word d0.dmem (at' (Fr m) 920) = word d0.dmem (at' (Fr m) 912 + BitVec.ofNat 64 8)
    rw [show at' (Fr m) 912 + BitVec.ofNat 64 8 = at' (Fr m) 920 from at_add (Fr m) 912 8]

/-- **The links' slots's free** (1123 to 1128). -/
theorem v1 (hp : Placed code k) (hfree : Spec (Labels.label "free") FreePre FreePost) (hB : RB GR m sF d0)
    {L : List (BitVec 64 × Nat)} (hL : ∀ b ∈ L, OwnR m d0.dmem b) (hd : ∀ b' ∈ L, RR b' (lB d0.dmem (Fr m)))
    {st : MachineState} (hP : RPt k 1123 m d0 L st) :
    Eventually stepX (RPt k 1128 m d0 (L ++ nzL (lB d0.dmem (Fr m)))) st := by
  have hs := hB.hs
  have hF8 := pt_f8 hs hP
  have hwf : (Env.ofMachine st.data [(F8 m, 1752)] (fun _ => 0) (Host.addrOf (k + 1128)).toBitVec).WF := by
    refine Env.wf_of ?_ ?_
    · simp only [Env.ofMachine_regions, Env.ofMachine_mem0, AllOf]
      exact ⟨hF8, trivial⟩
    · simp only [Env.ofMachine_regions, List.pairwise_cons, List.not_mem_nil, false_implies, implies_true,
        List.Pairwise.nil, and_true]
  let E := Env.ofMachine st.data [(F8 m, 1752)] (fun _ => 0) (Host.addrOf (k + 1128)).toBitVec
  have hrsp8 : st.data.regs.get64 .rsp = F8 m + BitVec.ofNat 64 8 := hP.rsp.trans (f8_add hs).symm
  have hm : Match E SF st.data := by match_with using [SF] [hrsp8] []
  have hc : E.load 0 304 8 = word d0.dmem (at' (Fr m) 296) := by
    rw [load_eq (r := 0) rfl hF8.1 (by decide), show F8 m + BitVec.ofNat 64 304 = at' (Fr m) 296 from f8_at hs 296]
    exact pt_fw hs hL hP.eff (by decide)
  have hpt : E.load 0 312 8 = word d0.dmem (at' (Fr m) 304) := by
    rw [load_eq (r := 0) rfl hF8.1 (by decide), show F8 m + BitVec.ofNat 64 312 = at' (Fr m) 304 from f8_at hs 304]
    exact pt_fw hs hL hP.eff (by decide)
  have hz : (lB d0.dmem (Fr m)).2 = 0 ↔ word d0.dmem (at' (Fr m) 296) = 0 := hB.lcap.symm
  walk_open hp wV1 hwf hP.pc hm [] [] as st1 hm1 hc1 hpc1
  · obtain ⟨g1, g2, -⟩ := cutOk_parts (band wV1_f).1
    have h0 := hz.mpr (zc_true hc hc1.1)
    rw [show nzL (lB d0.dmem (Fr m)) = [] by simp [nzL, h0], List.append_nil]
    refine .done _ (vcut hs hL hP ((frR hm1 hwf g2 (r := 0) rfl (by decide)).mono fun q ⟨_, hp', _⟩ =>
      absurd hp' List.not_mem_nil) (hm1.kept hwf) hm1.df ?_ hpc1)
    exact (reg_of hm1 g1).trans ((eval_ptr rfl 8).trans ((f8_add hs).trans hP.rsp.symm))
  · obtain ⟨g1, g2, g3⟩ := callOk_parts (band wV1_f).2
    have h0 : (lB d0.dmem (Fr m)).2 ≠ 0 := fun h => zc_false hc hc1.1 (hz.mp h)
    rw [show nzL (lB d0.dmem (Fr m)) = [lB d0.dmem (Fr m)] by simp [nzL, h0]]
    refine vcall hs hfree hL hB.df (hB.own _ (by simp [fgL]) h0) hd hP
      ((frR hm1 hwf g3 (r := 0) rfl (by decide)).mono fun q h => slot_win hs h) (hm1.kept hwf) hm1.df
      ((reg_of hm1 g1).trans (ptr0 rfl)) ?_ hpc1
    refine (reg_of hm1 g2).trans (hpt.trans ?_)
    show word d0.dmem (at' (Fr m) 304) = word d0.dmem (at' (at' (Fr m) 272) 24 + BitVec.ofNat 64 8)
    rw [e296, show at' (Fr m) 296 + BitVec.ofNat 64 8 = at' (Fr m) 304 from at_add (Fr m) 296 8]

/-- **`chains`'s free** (1128 to 1133). -/
theorem v2 (hp : Placed code k) (hfree : Spec (Labels.label "free") FreePre FreePost) (hB : RB GR m sF d0)
    {L : List (BitVec 64 × Nat)} (hL : ∀ b ∈ L, OwnR m d0.dmem b) (hd : ∀ b' ∈ L, RR b' (cB d0.dmem (Fr m)))
    {st : MachineState} (hP : RPt k 1128 m d0 L st) :
    Eventually stepX (RPt k 1133 m d0 (L ++ nzL (cB d0.dmem (Fr m)))) st := by
  have hs := hB.hs
  have hF8 := pt_f8 hs hP
  have hwf : (Env.ofMachine st.data [(F8 m, 1752)] (fun _ => 0) (Host.addrOf (k + 1133)).toBitVec).WF := by
    refine Env.wf_of ?_ ?_
    · simp only [Env.ofMachine_regions, Env.ofMachine_mem0, AllOf]
      exact ⟨hF8, trivial⟩
    · simp only [Env.ofMachine_regions, List.pairwise_cons, List.not_mem_nil, false_implies, implies_true,
        List.Pairwise.nil, and_true]
  let E := Env.ofMachine st.data [(F8 m, 1752)] (fun _ => 0) (Host.addrOf (k + 1133)).toBitVec
  have hrsp8 : st.data.regs.get64 .rsp = F8 m + BitVec.ofNat 64 8 := hP.rsp.trans (f8_add hs).symm
  have hm : Match E SF st.data := by match_with using [SF] [hrsp8] []
  have hc : E.load 0 336 8 = word d0.dmem (at' (Fr m) 328) := by
    rw [load_eq (r := 0) rfl hF8.1 (by decide), show F8 m + BitVec.ofNat 64 336 = at' (Fr m) 328 from f8_at hs 328]
    exact pt_fw hs hL hP.eff (by decide)
  have hpt : E.load 0 344 8 = word d0.dmem (at' (Fr m) 336) := by
    rw [load_eq (r := 0) rfl hF8.1 (by decide), show F8 m + BitVec.ofNat 64 344 = at' (Fr m) 336 from f8_at hs 336]
    exact pt_fw hs hL hP.eff (by decide)
  have hz : (cB d0.dmem (Fr m)).2 = 0 ↔ word d0.dmem (at' (Fr m) 328) = 0 := by
    show (vblk _ _ _).2 = 0 ↔ _
    rw [at_add]
    exact vblk_nz (by decide)
  walk_open hp wV2 hwf hP.pc hm [] [] as st1 hm1 hc1 hpc1
  · obtain ⟨g1, g2, -⟩ := cutOk_parts (band wV2_f).1
    have h0 := hz.mpr (zc_true hc hc1.1)
    rw [show nzL (cB d0.dmem (Fr m)) = [] by simp [nzL, h0], List.append_nil]
    refine .done _ (vcut hs hL hP ((frR hm1 hwf g2 (r := 0) rfl (by decide)).mono fun q ⟨_, hp', _⟩ =>
      absurd hp' List.not_mem_nil) (hm1.kept hwf) hm1.df ?_ hpc1)
    exact (reg_of hm1 g1).trans ((eval_ptr rfl 8).trans ((f8_add hs).trans hP.rsp.symm))
  · obtain ⟨g1, g2, g3⟩ := callOk_parts (band wV2_f).2
    have h0 : (cB d0.dmem (Fr m)).2 ≠ 0 := fun h => zc_false hc hc1.1 (hz.mp h)
    rw [show nzL (cB d0.dmem (Fr m)) = [cB d0.dmem (Fr m)] by simp [nzL, h0]]
    refine vcall hs hfree hL hB.df (hB.own _ (by simp [fgL]) h0) hd hP
      ((frR hm1 hwf g3 (r := 0) rfl (by decide)).mono fun q h => slot_win hs h) (hm1.kept hwf) hm1.df
      ((reg_of hm1 g1).trans (ptr0 rfl)) ?_ hpc1
    refine (reg_of hm1 g2).trans (hpt.trans ?_)
    show word d0.dmem (at' (Fr m) 336) = word d0.dmem (at' (at' (Fr m) 272) 56 + BitVec.ofNat 64 8)
    rw [at_add, show at' (Fr m) 328 + BitVec.ofNat 64 8 = at' (Fr m) 336 from at_add (Fr m) 328 8]

/-- **`edges`'s free** (1133 to 1259). -/
theorem v3 (hp : Placed code k) (hfree : Spec (Labels.label "free") FreePre FreePost) (hB : RB GR m sF d0)
    {L : List (BitVec 64 × Nat)} (hL : ∀ b ∈ L, OwnR m d0.dmem b) (hd : ∀ b' ∈ L, RR b' (eB d0.dmem (Fr m)))
    {st : MachineState} (hP : RPt k 1133 m d0 L st) :
    Eventually stepX (RPt k 1259 m d0 (L ++ nzL (eB d0.dmem (Fr m)))) st := by
  have hs := hB.hs
  have hF8 := pt_f8 hs hP
  have hwf : (Env.ofMachine st.data [(F8 m, 1752)] (fun _ => 0) (Host.addrOf (k + 1259)).toBitVec).WF := by
    refine Env.wf_of ?_ ?_
    · simp only [Env.ofMachine_regions, Env.ofMachine_mem0, AllOf]
      exact ⟨hF8, trivial⟩
    · simp only [Env.ofMachine_regions, List.pairwise_cons, List.not_mem_nil, false_implies, implies_true,
        List.Pairwise.nil, and_true]
  let E := Env.ofMachine st.data [(F8 m, 1752)] (fun _ => 0) (Host.addrOf (k + 1259)).toBitVec
  have hrsp8 : st.data.regs.get64 .rsp = F8 m + BitVec.ofNat 64 8 := hP.rsp.trans (f8_add hs).symm
  have hm : Match E SF st.data := by match_with using [SF] [hrsp8] []
  have hc : E.load 0 360 8 = word d0.dmem (at' (Fr m) 352) := by
    rw [load_eq (r := 0) rfl hF8.1 (by decide), show F8 m + BitVec.ofNat 64 360 = at' (Fr m) 352 from f8_at hs 352]
    exact pt_fw hs hL hP.eff (by decide)
  have hpt : E.load 0 368 8 = word d0.dmem (at' (Fr m) 360) := by
    rw [load_eq (r := 0) rfl hF8.1 (by decide), show F8 m + BitVec.ofNat 64 368 = at' (Fr m) 360 from f8_at hs 360]
    exact pt_fw hs hL hP.eff (by decide)
  have hz : (eB d0.dmem (Fr m)).2 = 0 ↔ word d0.dmem (at' (Fr m) 352) = 0 := by
    show (vblk _ _ _).2 = 0 ↔ _
    rw [at_add]
    exact vblk_nz (by decide)
  walk_open hp wV3 hwf hP.pc hm [] [] as st1 hm1 hc1 hpc1
  · obtain ⟨g1, g2, -⟩ := cutOk_parts (band wV3_f).1
    have h0 := hz.mpr (zc_true hc hc1.1)
    rw [show nzL (eB d0.dmem (Fr m)) = [] by simp [nzL, h0], List.append_nil]
    refine .done _ (vcut hs hL hP ((frR hm1 hwf g2 (r := 0) rfl (by decide)).mono fun q ⟨_, hp', _⟩ =>
      absurd hp' List.not_mem_nil) (hm1.kept hwf) hm1.df ?_ hpc1)
    exact (reg_of hm1 g1).trans ((eval_ptr rfl 8).trans ((f8_add hs).trans hP.rsp.symm))
  · obtain ⟨g1, g2, g3⟩ := callOk_parts (band wV3_f).2
    have h0 : (eB d0.dmem (Fr m)).2 ≠ 0 := fun h => zc_false hc hc1.1 (hz.mp h)
    rw [show nzL (eB d0.dmem (Fr m)) = [eB d0.dmem (Fr m)] by simp [nzL, h0]]
    refine vcall hs hfree hL hB.df (hB.own _ (by simp [fgL]) h0) hd hP
      ((frR hm1 hwf g3 (r := 0) rfl (by decide)).mono fun q h => slot_win hs h) (hm1.kept hwf) hm1.df
      ((reg_of hm1 g1).trans (ptr0 rfl)) ?_ hpc1
    refine (reg_of hm1 g2).trans (hpt.trans ?_)
    show word d0.dmem (at' (Fr m) 360) = word d0.dmem (at' (at' (Fr m) 272) 80 + BitVec.ofNat 64 8)
    rw [at_add, show at' (Fr m) 352 + BitVec.ofNat 64 8 = at' (Fr m) 360 from at_add (Fr m) 352 8]

end

end

end X86.Pilot.ExecScalarsRest
