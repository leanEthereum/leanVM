module

public import X86.Pilot.FvPOwn
public import X86.Spec.EnvKit

/-!
# `leanvm_fv_prove`: a drop made, a cut's `Body` carried

`dropCall`: at a call to the first pending drop's callee, from a machine whose RSP is the call's and whose arguments
are the drop's, the callee returns with the rest of the drops pending; it wrote only `Cal` (the stack below the
frame, the registry, bytes not data memory at the entry). `Body.step`: a cut's `Body` carried through any change
within `Chg`.
-/

namespace X86.Pilot.FvPOwn

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.ADCallees X86.Pilot.DropKit
open X86.Pilot.DropCall X86.Pilot.FvPModel X86.Pilot.FvPDefs X86.Pilot.FvPCuts

@[expose] public section

section
variable [XHostV] [AllocModel]

omit [XHostV] [AllocModel] in
theorem sa_add (m : MachineData) (o : Nat) : G m + BitVec.ofNat 64 (19608 + o) = SA m + BitVec.ofNat 64 o := by
  unfold G SA
  apply BitVec.eq_of_toNat_eq
  have := (rspOf m).isLt
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

/-- What a drop writes: the stack below the frame, the registry, bytes not data memory at the entry. -/
def Cal (K : Nat) (m : MachineData) (q : BitVec 64) : Prop :=
  InRange (W K m) (stack + K - frame) q ∨ InRange base size q ∨ m.dmem.get? q = none

omit [XHostV] in
theorem cal_chg {K : Nat} {m : MachineData} {q : BitVec 64} (h : Cal K m q) : Chg K m q := by
  rcases h with h | h | h
  · exact .inl (.inl h)
  · exact .inr (.inl h)
  · exact .inr (.inr h)

/-- A callee's stack, `c` bytes below the call's RSP, is mapped. -/
theorem win_map {K Kn : Nat} {M : Ms} {m : MachineData} (hpre : Pre K Kn M m) {c : Nat}
    (hc : c + frame + 16 ≤ stack + K) {d : DataMem} (hk : Kept m.dmem d) :
    Mapped d (G m - 8#64 - BitVec.ofNat 64 c) (c + 8) := by
  obtain ⟨n1, n2, n3, n4, n5, -⟩ := nums hpre
  unfold frame at hc
  have h8 : (G m - 8#64).toNat = (rspOf m).toNat - 19664 := by
    rw [BitVec.toNat_sub, n5]; simp only [BitVec.toNat_ofNat]; omega
  have hK : (G m - 8#64 - BitVec.ofNat 64 c).toNat = (rspOf m).toNat - 19664 - c := by
    rw [toNat_below (by rw [h8]; omega), h8]
  exact (part_ok hpre.stk.wMap hpre.stk.wNw hk (by rw [hK, n4]; omega) (by rw [hK, n4]; omega)).1

/-- A callee's stack is below the frame. -/
theorem win_in {K Kn : Nat} {M : Ms} {m : MachineData} (hpre : Pre K Kn M m) {c : Nat}
    (hc : c + frame + 16 ≤ stack + K) {q : BitVec 64} (h : InRange (G m - 8#64 - BitVec.ofNat 64 c) c q) :
    InRange (W K m) (stack + K - frame) q := by
  obtain ⟨n1, n2, n3, n4, n5, -⟩ := nums hpre
  unfold frame at hc ⊢
  have h8 : (G m - 8#64).toNat = (rspOf m).toNat - 19664 := by
    rw [BitVec.toNat_sub, n5]; simp only [BitVec.toNat_ofNat]; omega
  have hK : (G m - 8#64 - BitVec.ofNat 64 c).toNat = (rspOf m).toNat - 19664 - c := by
    rw [toNat_below (by rw [h8]; omega), h8]
  rw [inRange_iff (by rw [hK]; omega), hK] at h
  rw [inRange_iff (by rw [n4]; omega), n4]
  omega

/-- **The first pending drop made**: its callee called with RSP 8 below the frame and the drop's arguments returns
with the rest pending, having written only `Cal`. -/
theorem dropCall {k i : Nat} {l : Label} {env : Sym.Env} {K Kn : Nat} {M : Ms} {m : MachineData}
    (hpre : Pre K Kn M m) {p : Pd} {ps : List Pd} {st1 : MachineState} (hO : Own K m st1.data (p :: ps))
    (hsp : rspOf st1.data = G m - 8#64) (hargs : ∀ r ∈ p.C.args, reg st1.data r = reg (vm m st1.data p) r)
    (hk : Kept m.dmem st1.data.dmem) (hpc : Stop.Ok env k st1 (.call l i))
    (hspec : Spec (Labels.label l) p.C.Q (CPost p.C.K p.C.blk)) {R : MachineState → Prop}
    (cont : ∀ st', st'.pc = Host.addrOf (k + i) → rspOf st'.data = G m → Own K m st'.data ps →
      Kept m.dmem st'.data.dmem → st'.data.df = st1.data.df → SameOutside st1.data.dmem st'.data.dmem (Cal K m) →
      (∀ r, calleeSaved r = true → reg st'.data r = reg st1.data r) → Eventually stepX R st') :
    Eventually stepX R st1 := by
  have ho := hO.ok p (List.mem_cons_self ..)
  have hps := (List.pairwise_cons.mp hO.sep).1
  obtain ⟨hQ, hbl, -⟩ := p.C.stable (d := vm m st1.data p) (d' := st1.data) ho.q (by rw [hsp, vm_rsp])
    (fun r hr => hargs r hr) (vm_df _ _ _).symm (fun x _ i _ => by rw [vm_dmem]) (fun b _ => by rw [vm_dmem])
    (by rw [vm_rsp]; exact win_map hpre ho.kd hk)
  refine call_leaf hpc hspec hQ fun st' hpc' hsp' hpost => ?_
  obtain ⟨⟨-, hlive, hsame, hdata, hdf⟩, hcs⟩ := hpost
  rw [hbl] at hlive hsame hdata
  have hwin : ∀ q, InRange (rspOf st1.data - BitVec.ofNat 64 p.C.K) p.C.K q → InRange (W K m) (stack + K - frame) q :=
    fun q hq => win_in hpre ho.kd (by rw [hsp] at hq; exact hq)
  have hblk : ∀ q, (∃ b ∈ p.C.blk (vm m st1.data p), InRange b.1 b.2 q) → m.dmem.get? q = none := by
    rintro q ⟨b, hb, hq⟩
    obtain ⟨j, hj, rfl⟩ := PushLoopKit.in_split hq
    exact ho.blk b hb j hj
  have hkd : Kept m.dmem st'.data.dmem := fun q hq => by
    refine hdata q (fun hb => ?_) (hk q hq)
    rw [hblk q hb] at hq
    cases hq
  refine cont st' hpc' (by rw [hsp', hsp]; exact BitVec.sub_add_cancel _ _) ?_ hkd hdf ?_ hcs
  · refine hO.tail.stable hpre (fun p' hp' x hx j hj => hsame _ ?_) (fun p' hp' b' hb' => hlive _ ?_) hkd hdf
    · have ho' := hO.ok p' (List.mem_cons_of_mem _ hp')
      have hs := safe_notScr hpre (ho'.foot x hx j hj) ho'.lo ho'.hi
      rintro (⟨b, hb, hq⟩ | hq | hq)
      · exact (hps p' hp').1 b hb x hx j hj hq
      · exact hs.2 hq
      · exact hs.1 (.inl (hwin _ hq))
    · exact fun b hb => ((hps p' hp').2 b hb b' hb').symm
  · refine hsame.mono fun q hq => ?_
    rcases hq with hq | hq | hq
    · exact .inr (.inr (hblk q hq))
    · exact .inr (.inl hq)
    · exact .inl (hwin q hq)

/-- `Chg` is within the writable ranges or bytes not data memory at the entry. -/
theorem chg_wr {K Kn : Nat} {M : Ms} {m : MachineData} (hpre : Pre K Kn M m) {q : BitVec 64} (h : Chg K m q) :
    InAny (wrL K m) q ∨ m.dmem.get? q = none := by
  obtain ⟨n1, n2, n3, n4, n5, -⟩ := nums hpre
  rcases h with h | h | h
  · refine .inl ?_
    rw [scr_iff hpre] at h
    rcases h with h | h | h
    · refine ⟨(W K m, stack + K), by simp [wrL], ?_⟩
      rw [inRange_iff (by rw [n4]; omega), n4]
      omega
    · refine ⟨(W K m, stack + K), by simp [wrL], ?_⟩
      rw [inRange_iff (by rw [n4]; omega), n4]
      omega
    · exact ⟨(oP m, oN m), by simp [wrL], (inRange_iff hpre.oNw).mpr h⟩
  · exact .inl ⟨(base, size), by simp [wrL], h⟩
  · exact .inr h

/-- **A cut's `Body` carried** through any change within `Chg`. -/
theorem Body.step {K Kn : Nat} {M : Ms} {m : MachineData} (hpre : Pre K Kn M m) {st : MachineState}
    (hB : Body K m st) {d' : MachineData} (pc : Int64) (hsp : rspOf d' = G m) (hdf : d'.df = m.df)
    (hs : SameOutside st.data.dmem d'.dmem (Chg K m)) (hk : Kept m.dmem d'.dmem) : Body K m ⟨d', pc⟩ := by
  refine ⟨hsp, hB.saves.keep hs fun w hw j hj => ?_, hdf, fun q hq => (hs q fun hc => hq (chg_wr hpre hc)).trans
    (hB.fr q hq), hk⟩
  have hw' : w.1 ≤ 48 := by
    simp only [svWs, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact Nat.le_of_ble_eq_true rfl
  rw [← sa_add, ← add_ofNat_add]
  exact frame_notChg hpre (by omega) (by unfold frame; omega)

end

end

end X86.Pilot.FvPOwn
