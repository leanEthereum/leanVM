module

public import X86.Pilot.RoundGrowPost
public meta import X86.Code.F.Round_2cec2052
public meta import X86.Sym

/-!
# `Sumcheck::round`: `value` written and the capacity test

Back from `poly_eval` (`Pe`): `value` written, then the store's point when `point` has room, else through `grow_one`
(`fStep`), both with `St` and room for the challenge.
-/

namespace X86.Pilot.Round

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.ProverTr
  X86.Pilot.RoundWalks X86.Code.F.Round_2cec2052
open X86.Pilot.AddScalar (keep_of cap_test)

@[expose] public section

variable [AllocModel] [XHostV]

/-- The capacity test's environment: the frame and the `Sumcheck`. -/
abbrev EF (k : Nat) (m : MachineData) (st : MachineState) : Env :=
  Env.ofMachine st.data [(B m, 144), (selfOf m, 40)] (fun _ => 0) (Host.addrOf (k + 68)).toBitVec

/-- The writes of the walk's call leaf: the return slot and `value`. -/
theorem fFrame {k : Nat} {m : MachineData} (hpre : Pre m) {st : MachineState} {S : SState} {d : MachineData}
    (hm : Match (EF k m st) S d) (hwf : (EF k m st).WF) (hw : writesWithin S [(0, 0, 8), (1, 24, 40)] = true) :
    SameOutside st.data.dmem d.dmem (fun q => InRange (B m) 8 q ∨ InRange (selfOf m + BitVec.ofNat 64 24) 16 q) := by
  obtain ⟨hB, -, h0, w0, -, -, -, -, -, q0, -, -, -, -⟩ := geo hpre
  refine (hm.sameOutside_within hwf hw).mono fun q ⟨p, hp, b, sz, hb, h1, h2⟩ => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · simp only [EF, Env.ofMachine_regions, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    dsimp only at h1 h2
    left
    rw [inRange_iff (by omega_only [hB, h0, w0])]
    omega_only [h1, h2]
  · simp only [EF, Env.ofMachine_regions, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
      Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    dsimp only at h1 h2
    right
    rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega_only [q0])]; omega_only [q0]),
      toNat_add_ofNat _ _ (by omega_only [q0])]
    omega_only [h1, h2]

/-- **`value` written and the capacity test**: `St` at the store with room, through `grow_one` when full. -/
theorem fStep {k : Nat} (hp : Placed code k)
    (hg : Spec (Labels.label AddScalar.growL) (GrowOne.PreNN 8 16) (GrowOne.Post 8 16)) {m : MachineData}
    (hpre : Pre m) {st : MachineState} (hpc : st.pc = Host.addrOf (k + 61)) (hP : Pe m st) :
    Eventually (stepX) (fun st' => st'.pc = Host.addrOf (k + 68) ∧ St m st' ∧
      lenP m < capAt st'.data.dmem (selfOf m) ∧ rspOf st'.data = B m + BitVec.ofNat 64 8) st := by
  obtain ⟨hB, hW, h0, w0, -, -, -, -, -, q0, qW, -, -, -⟩ := geo hpre
  have hM := hP.mid
  obtain ⟨hBm0, hBn, hBs⟩ := frameS hpre
  have hBm := keptM hM.ko hBm0 (sOut hpre hBn hBs)
  have hqM := keptM hM.ko hpre.qM (sOut hpre hpre.qN fun hc => (hpre.qS hc).symm)
  have hqN := hpre.qN
  have vB : (B m).toNat + 144 ≤ (selfOf m).toNat ∨ (selfOf m).toNat + 40 ≤ (B m).toNat := by
    omega_only [hB, hW, h0, w0, qW]
  have hBn' := hBn
  have hqN' := hqN
  unfold NoWrap at hBn' hqN'
  have hwf : (EF k m st).WF := by env_with [⟨hBm, hBn⟩, ⟨hqM, hqN⟩] [vB, hBn', hqN']
  have hrsp := hM.rsp
  have hrbx := hM.rbx
  have hm : Match (EF k m st) SF st.data := by match_with using [SF] [hrsp, hrbx] []
  ok_split wF_ok with hk0 hbx0 h120 hsp0 hw24 hw32 hww0 hr0 hk1 hbx1 hdi1 h121 hsp1 hw0 hw24' hw32' hww1 hr1
  have hq : ∀ o, o + 8 ≤ 24 → word st.data.dmem (selfOf m + BitVec.ofNat 64 o) =
      word m.dmem (selfOf m + BitVec.ofNat 64 o) := fun o ho => hM.fr.word fun i hi => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact q_notFrA hpre (by omega_only [ho, hi])
  have hle : lenP m ≤ capP m := hpre.vecP.le
  have hcp : capP m * 16 < 2 ^ 63 := hpre.vecP.capOk
  have hlen : (EF k m st).load 1 16 8 = BitVec.ofNat 64 (lenP m) := by
    rw [load_eq (r := 1) rfl hqM (by decide), hq 16 (by decide)]
    unfold lenP lenAt
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hcap : (EF k m st).load 1 0 8 = BitVec.ofNat 64 (capP m) := by
    rw [load_eq (r := 1) rfl hqM (by decide), hq 0 (by decide), BitVec.add_zero]
    unfold capP capAt
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have ht := cap_test (E := EF k m st) (a := lenP m) (b := capP m) (by omega_only [hle, hcp]) (by omega_only [hcp])
    hlen hcap
  refine walk_then hp wF hwf (by walk_ret) hpc hm ⟨fun st' ⟨hm', hc, hpc'⟩ => ?_, fun st' ⟨hm', hc, hpc'⟩ => ?_,
    trivial⟩
  · have hne : lenP m ≠ capP m := by
      have h := hc.1
      dsimp only at h
      rw [ht] at h
      simpa using h
    have hf1 : SameOutside st.data.dmem st'.data.dmem (InRange (selfOf m + BitVec.ofNat 64 24) 16) := by
      have h := hm'.sameOutside_range hwf hww0 (r := 1) (sz := 40) (lo := 24) (hi := 40) rfl hqN (by decide)
      exact h
    obtain ⟨hS, hc1, -⟩ := afterF hpre hP (hf1.mono fun q h => .inr h) (hm'.kept hwf) hm'.df
      ((reg_of hm' hbx0).trans (ptr0 rfl)) ((reg_of hm' h120).trans hlen) (keep_of hm' hk0 (by simp))
      (keep_of hm' hk0 (by simp))
      (by rw [hm'.word hwf (r := 1) (sz := 40) (by rw [hr0]; rfl) rfl (by decide), hw24]; rfl)
      (by rw [hm'.word hwf (r := 1) (sz := 40) (by rw [hr0]; rfl) rfl (by decide), hw32]; rfl)
    exact .done _ ⟨hpc', hS, by rw [hc1]; omega_only [hle, hne], (reg_of hm' hsp0).trans (eval_ptr rfl 8)⟩
  · have hfull : lenP m = capP m := by
      have h := hc.1
      dsimp only at h
      rw [ht] at h
      simpa using h
    obtain ⟨hS, hc1, hp1⟩ := afterF hpre hP (fFrame hpre hm' hwf hww1) (hm'.kept hwf) hm'.df
      ((reg_of hm' hbx1).trans (ptr0 rfl)) ((reg_of hm' h121).trans hlen) (keep_of hm' hk1 (by simp))
      (keep_of hm' hk1 (by simp))
      (by rw [hm'.word hwf (r := 1) (sz := 40) (by rw [hr1]; rfl) rfl (by decide), hw24']; rfl)
      (by rw [hm'.word hwf (r := 1) (sz := 40) (by rw [hr1]; rfl) rfl (by decide), hw32']; rfl)
    have hdi : reg st'.data .rdi = selfOf m := (reg_of hm' hdi1).trans (ptr0 rfl)
    have hsp' : rspOf st'.data = B m := (reg_of hm' hsp1).trans (ptr0 rfl)
    exact call_leaf hpc' hg (callPre hpre hS hc1 hp1 hfull hdi hsp')
      fun st2 hpc2 hsp2 hq => .done _ ⟨hpc2, (afterGrow hpre hS hc1 hp1 hfull hdi hsp' hq).1,
        (afterGrow hpre hS hc1 hp1 hfull hdi hsp' hq).2, by rw [hsp2, hsp']⟩

end

end X86.Pilot.Round
