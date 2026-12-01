module

public import X86.Auto.FRecEntry
public import X86.Auto.Align
public import X86.Auto.MlFMacros
public import X86.Auto.PfFK
public meta import X86.Auto.FRecCuts
public meta import X86.Sym

/-!
# `fors_recover`: the head's invariant, the entry step

`InvH hs m g d`: tree `c` (ghost 18) below 24, the hints' views over the precondition's cells holding the first `c`
trees' pushes, the move since the entry (`HintsMov`, the stack below the return address written), the roots of the
first `c` trees in the frame's roots array, `R14 = 1024 c`, every other owned cell and the read-only cells as at the
entry. `entry`: the head at `c = 0`, over the erased entry.
-/

namespace X86.Auto.FRec

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Auto.V X86.Pilot
open X86.Pilot.ADCallees (Strm)
open X86.Pilot.MallocKit (W)
open X86.Auto.Pfx (Dg dgAt)
open X86.Auto.FRecC (cE cH vE)
open X86.Code.F.Fors_fors_recover_532f93ae

@[expose] public section

section
variable [XHostV] [AllocModel] {k : Nat} {hs : List Strm} {m : MachineData}

/-- The function's writes: the stack below the return address. -/
def Fw (m : MachineData) : List Rng := [(W FRF m, stack + FRF)]

/-- The roots array: 24 digests in the frame. -/
def rootA (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 432

/-- The cells the function keeps: the output, the seed, the leaves, the opening, the read-only cells. -/
def Kp (m : MachineData) (d : DataMem) : Prop :=
  (∀ i c, (own m)[i]? = some c → 2 ≤ i → SameOn m.dmem d c) ∧ ∀ c ∈ ro m, SameOn m.dmem d c

/-- **The head**: tree `c` below 24. -/
def InvH (hs : List Strm) (m : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  (g 18).toNat < 24 ∧ HintsV d.dmem (own m) (ro m) (hF m) (hintsC hs m (g 18).toNat) ∧
    HintsMov m.dmem d.dmem (hF m) hs (base, 0) (Fw m) (hintsC hs m (g 18).toNat) ∧
    (∀ j < (g 18).toNat, dgAt d.dmem (rootA m + BitVec.ofNat 64 (16 * j)) = rootF m j) ∧
    d.regs.get64 .r14 = BitVec.ofNat 64 (1024 * (g 18).toNat) ∧ Kp m d.dmem

theorem InvH.congr {g g' : Nat → BitVec 64} {d : MachineData} (h : g 18 = g' 18) (hI : InvH hs m g d) :
    InvH hs m g' d := by
  unfold InvH at hI ⊢
  rw [← h]
  exact hI

omit [XHostV] [AllocModel] in
/-- The words of a 16-byte cell kept. -/
theorem dgAt_keep {d d' : DataMem} {a : BitVec 64} (h : SameOn d d' (a, 16)) (hn : NoWrap a 16) :
    dgAt d' a = dgAt d a := PfF.dgAt_keep h hn

/-- **The views after a leaf writing the frame below the return slot**, from the entry's. -/
theorem viewsE (hp : PreV hs m) {d : DataMem}
    (hso : SameOutside m.dmem d fun a => ∃ c ∈ [(rspOf m - BitVec.ofNat 64 560, 560)], In c a)
    (hk : Kept m.dmem d) :
    HintsV d (own m) (ro m) (hF m) hs ∧ HintsMov m.dmem d (hF m) hs (base, 0) (Fw m) hs ∧ Kp m d := by
  have h' : stack + 1872 ≤ (rspOf m).toNat := hp.sp
  have hn := hp.hv.sep.nw (W FRF m, stack + FRF + 8) (by simp [own])
  have hw : Wi (rspOf m - BitVec.ofNat 64 560, 560) (W FRF m, stack + FRF + 8) := by
    have h := frame_wi hp
    exact ⟨h.1, by have := h.2; dsimp only at this ⊢; omega⟩
  have hFw : All2 (WIn (own m)) [0] [(rspOf m - BitVec.ofNat 64 560, 560)] := .cons ⟨_, rfl, hw⟩ .nil
  obtain ⟨hV, hc, ho, hr⟩ := hp.hv.leafC hFw hso hk (iH := 1) rfl (by decide)
  have hfoot := hp.hv.sep.foot (All2.wInApp hFw)
  have hl := MallocKit.live_eq hso fun i hi ⟨c, hc, h⟩ =>
    not_in_apart (hfoot c hc).1 base_nw (hfoot c hc).2 h (DispatchKit.inRange_self base_nw hi)
  have hM := (HintsMov.refl m.dmem (hF m) hs (base, 0) []).eff ⟨hso.mono fun _ h => .inl h, hk⟩ hc
    fun a _ => hl a
  refine ⟨hV, hM.mono fun a ⟨c, hc', h⟩ => ?_, fun i c hc' hi => ho i c hc' fun h => ?_, hr⟩
  · simp only [List.nil_append, List.mem_singleton] at hc'
    subst hc'
    refine ⟨_, List.mem_cons_self .., in_wi ?_ ?_ h⟩
    · have e1 : (W FRF m).toNat = (rspOf m).toNat - (stack + 1872) := toNat_below h'
      have e2 : (rspOf m - BitVec.ofNat 64 560).toNat = (rspOf m).toNat - 560 := toNat_below (by omega_only [h'])
      show (W FRF m).toNat ≤ (rspOf m - BitVec.ofNat 64 560).toNat ∧
        (rspOf m - BitVec.ofNat 64 560).toNat + 560 ≤ (W FRF m).toNat + (stack + 1872)
      omega_only [h', e1, e2]
    · unfold NoWrap at hn ⊢
      dsimp only at hn ⊢
      omega_only [hn]
  · rw [List.mem_singleton] at h
    omega

/-- **The entry**: the loop's head at `c = 0`, over the erased entry. -/
theorem entry (hpl : Placed code k) (hp : PreV hs m) :
    Eventually (stepX) (fun st => ∃ J, J1 (E0 hs m) J ∧ ∃ g,
      At2H k (E0 hs m) 560 (allocO m 560 cW ++ J) cH (InvH hs m) g st) ⟨m, Host.addrOf k⟩ := by
  have hE := entryX (k := k) hp
  refine At2H.walk hpl hE vE (by walk_ret) ?_
  auto_leaves cut (auto_toHD hE cH (InvH hs m) [InvH, hintsC, rootA]
    pre (obtain ⟨hV, hM, hK⟩ := viewsE hp (At2H.leafFr hE rfl hm (by decide +kernel)) (hm.kept hE.wf)
         have h14 : st'.data.regs.get64 .r14 = 0#64 := (hm.regs .r14 (.lit 0) (by decide +kernel)).trans (ev_lit _ _)))
  case' cont => exact ⟨_, J1.xJ, _, hB⟩
  case' el =>
    intro q hq
    rw [show (cH : Cut2H).hregs = [] from rfl] at hq
    cases hq

end

end

end X86.Auto.FRec
