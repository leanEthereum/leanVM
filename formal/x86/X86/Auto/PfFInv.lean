module

public import X86.Auto.PfFEntry
public import X86.Auto.Align
public import X86.Auto.MlFMacros
public meta import X86.Auto.PfFCuts
public meta import X86.Sym

/-!
# `Keccak256_path_fold_ec9af614`: the head's invariant, the entry step

`InvH hs m`: turn `z` (ghost 18) below 10, the closure's targets named (21, 22, 23), the hints' views over the
precondition's cells holding the first `z` turns' pushes, the move since the entry (`HintsMov`, the stack below the
return address and the leaf's block written), the leaf's block the fold so far, every other owned cell and the
read-only cells as at the entry. `entry`: the head at `z = 0`, over the erased entry.
-/

namespace X86.Auto.PfF

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Auto.V X86.Pilot
open X86.Pilot.ADCallees (Strm)
open X86.Pilot.MallocKit (W)
open X86.Auto.Pfx (Dg dgAt)
open X86.Auto.PfFC (cE cH named vE)
open X86.Code.F.Keccak256_path_fold_ec9af614

@[expose] public section

section
variable [XHostV] [AllocModel] {k : Nat} {hs : List Strm} {m : MachineData}

/-- The streams after `z` turns. -/
def hsZ (hs : List Strm) (m : MachineData) (z : Nat) : List Strm :=
  hintsF hs (pkB m) (idxOf m) (cOf m) (sOf m) (sibOf m) (leafOf m) z

/-- The fold after `z` turns. -/
def foldZ (m : MachineData) (z : Nat) : Dg := foldF (pkB m) (idxOf m) (cOf m) (sOf m) (sibOf m) (leafOf m) z

/-- The function's writes: the stack below the return address, the leaf's block. -/
def Fw (m : MachineData) : List Rng := [(W FR m, stack + FR), (curOf m, 16)]

/-- The cells the function keeps: the output, the closure, the path, the closure's targets, the read-only cells. -/
def Kp (m : MachineData) (d : DataMem) : Prop :=
  SameOn m.dmem d (outOf m, 16) ∧ (∀ i c, (own m)[i]? = some c → 4 ≤ i → SameOn m.dmem d c) ∧
    ∀ c ∈ ro m, SameOn m.dmem d c

/-- **The head**: turn `z` below 10. -/
def InvH (hs : List Strm) (m : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  (g 18).toNat < 10 ∧ g 21 = pkP m ∧ g 22 = idxP m ∧ g 23 = cP m ∧
    HintsV d.dmem (own m) (ro m) (hOf m) (hsZ hs m (g 18).toNat) ∧
    HintsMov m.dmem d.dmem (hOf m) hs (base, 0) (Fw m) (hsZ hs m (g 18).toNat) ∧
    dgAt d.dmem (curOf m) = foldZ m (g 18).toNat ∧ Kp m d.dmem

omit [XHostV] [AllocModel] in
/-- The words of a 16-byte cell kept. -/
theorem dgAt_keep {d d' : DataMem} {a : BitVec 64} (h : SameOn d d' (a, 16)) (hn : NoWrap a 16) :
    dgAt d' a = dgAt d a := by
  have e := h.word hn (o := 0) (by dsimp only; omega)
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at e
  exact Prod.ext e (h.word hn (o := 8) (by dsimp only; omega))

theorem halF (hp : PreV hs m) : (rspOf m - BitVec.ofNat 64 232).toNat % 2 ^ 4 = 0 := by
  have h1 : stack + 1312 ≤ (rspOf m).toNat := hp.sp
  have h2 := hp.al
  rw [toNat_below (by omega)]
  omega

/-- The frame below the return slot inside the stack cell. -/
theorem fr_wi (hp : PreV hs m) : Wi (rspOf m - BitVec.ofNat 64 232, 232) (W FR m, stack + FR + 8) :=
  ⟨(frame_wi hp).1, by have := (frame_wi hp).2; dsimp only at this ⊢; omega⟩

/-- **The views after a leaf writing the frame below the return slot**, from the entry's. -/
theorem viewsE (hp : PreV hs m) {d : DataMem}
    (hso : SameOutside m.dmem d fun a => ∃ c ∈ [(rspOf m - BitVec.ofNat 64 232, 232)], In c a)
    (hk : Kept m.dmem d) :
    HintsV d (own m) (ro m) (hOf m) hs ∧ HintsMov m.dmem d (hOf m) hs (base, 0) (Fw m) hs ∧
      dgAt d (curOf m) = leafOf m ∧ Kp m d := by
  have hF : All2 (WIn (own m)) [0] [(rspOf m - BitVec.ofNat 64 232, 232)] := .cons ⟨_, rfl, fr_wi hp⟩ .nil
  obtain ⟨hV, hc, ho, hr⟩ := hp.hv.leafC hF hso hk (iH := 3) rfl (by decide)
  have hfoot := hp.hv.sep.foot (All2.wInApp hF)
  have hl := MallocKit.live_eq hso fun i hi ⟨c, hc, h⟩ =>
    not_in_apart (hfoot c hc).1 base_nw (hfoot c hc).2 h (DispatchKit.inRange_self base_nw hi)
  have hM := (HintsMov.refl m.dmem (hOf m) hs (base, 0) []).eff ⟨hso.mono fun _ h => .inl h, hk⟩ hc
    fun a _ => hl a
  refine ⟨hV, hM.mono fun a ⟨c, hc', h⟩ => ?_, ?_, ho 2 _ rfl (by decide), fun i c hc' hi => ho i c hc'
    fun h => absurd (List.mem_singleton.mp h) (by omega),
    hr⟩
  · simp only [List.nil_append, List.mem_singleton] at hc'
    subst hc'
    have h' : stack + 1312 ≤ (rspOf m).toNat := hp.sp
    have e1 : (W FR m).toNat = (rspOf m).toNat - (stack + 1312) := toNat_below h'
    have e2 : (rspOf m - BitVec.ofNat 64 232).toNat = (rspOf m).toNat - 232 := toNat_below (by omega_only [h'])
    have hw : Wi (rspOf m - BitVec.ofNat 64 232, 232) (W FR m, stack + FR) := by
      show (W FR m).toNat ≤ (rspOf m - BitVec.ofNat 64 232).toNat ∧
        (rspOf m - BitVec.ofNat 64 232).toNat + 232 ≤ (W FR m).toNat + (stack + 1312)
      rw [e1, e2]
      omega_only [h']
    refine ⟨_, List.mem_cons_self .., in_wi hw ?_ h⟩
    have := hp.hv.sep.nw (W FR m, stack + FR + 8) (by simp [own])
    unfold NoWrap at this ⊢
    dsimp only at this ⊢
    omega_only [this]
  · exact dgAt_keep (ho 1 _ rfl (by decide)) (hp.hv.sep.nw (curOf m, 16) (by simp [own]))

/-- **The entry**: the loop's head at `z = 0`, over the erased entry. -/
theorem entry (hpl : Placed code k) (hp : PreV hs m) :
    Eventually (stepX) (fun st => ∃ J, J1 (E0 hs m) J ∧ ∃ g,
      At2H k (E0 hs m) 232 (allocO m 232 cW ++ J) cH (InvH hs m) g st) ⟨m, Host.addrOf k⟩ := by
  have hE := entryX (k := k) hp
  have e0 := ev_env (k := k) hp (o := 0) (by decide)
  have e8 := ev_env (k := k) hp (o := 8) (by decide)
  have e16 := ev_env (k := k) hp (o := 16) (by decide)
  rw [BitVec.add_zero] at e0
  have hal : (rspOf (E0 hs m) - BitVec.ofNat 64 232).toNat % 2 ^ 4 = 0 := halF (m := m) hp
  refine At2H.walkA hpl hE rfl hal vE (by walk_ret) ?_
  auto_leaves cut (auto_toHD hE cH (InvH hs m) [InvH, pkP, idxP, cP, e0, e8, e16, hsZ, foldZ, hintsF, foldF]
    with named
    pre (obtain ⟨hV, hM, hc, hK⟩ := viewsE hp (At2H.leafFr hE rfl hm (by decide +kernel)) (hm.kept hE.wf)))
  case' cont => exact ⟨_, J1.xJ, _, hB⟩
  case' el =>
    intro q hq b n hb
    have hH : (cE : Cut2H).H k (entryG m 232 []) m = heapE m := heapE_eq hp
    have hr : (cH : Cut2H).hregs = [(4, 0), (5, 2), (6, 3)] := rfl
    rw [hr] at hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> rw [Cut.regions_get] at hb <;>
      simp only [show (cH : Cut2H).rs = [(17, 240), (4, 16), (5, 16), (9, 24), (19, 16), (22, 8), (23, 8)] from rfl,
        List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb <;>
      obtain ⟨rfl, rfl⟩ := hb <;> refine ⟨_, by rw [hH]; rfl, ?_⟩
    all_goals (unfold Within; auto_vc [pathOf, idxP, cP, e8, e16])
    · exact Nat.le_refl _
    · show (m.regs.get64 .rcx).toNat + 16 ≤ (m.regs.get64 .rcx).toNat + 160
      omega

end

end

end X86.Auto.PfF
