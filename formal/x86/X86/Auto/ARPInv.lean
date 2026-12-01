module

public import X86.Auto.ARPDefs
public import X86.Auto.ARPWalks
public import X86.Auto.ViewFn
public import X86.Auto.Outer
public import X86.Auto.Leaf
public meta import X86.Auto.ARPWalks
public meta import X86.Sym

/-!
# `add_round_poly`: the erased entry, the invariants, the state's kit

The cuts run over the entry with the bytes `add_scalar` may change erased (`E0`: `self`'s last 232 bytes and the
stream's block, `At2H.erase`), the outer ranges the allocator's window below the frame and the registry (`OA`) with
the one-byte ranges `J` of the bytes `add_scalar` allocates and frees. The invariant holds the state after the
scalars `ds` as views (`Ps`: `PSV` over the entry's cells, the stream's move since the entry).
-/

namespace X86.Auto.ARP

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.MallocKit X86.Pilot.PushKit
  X86.Pilot.ProverTr X86.Auto.V X86.Code.F.Add_round_poly_7884dce4
open X86.Pilot.RoundPoly (selfOf xsP nOf vOf eqOf t0 doneL fixOf)

@[expose] public section

section
variable [XHostV] [AllocModel] {k : Nat} {m : MachineData}

/-- The bytes the calls may change: `self`'s last 232 and the stream's block. -/
def XB (m : MachineData) (a : BitVec 64) : Prop :=
  In (selfOf m + BitVec.ofNat 64 24, 232) a ∨ InBlk m.dmem (vOf m) 16 a

/-- The entry with them erased. -/
noncomputable abbrev E0 (m : MachineData) : MachineData := eraseM m (XB m)

/-- The outer ranges: `add_scalar`'s and `grind`'s window below the frame, the registry. -/
noncomputable abbrev OA (m : MachineData) : List (BitVec 64 × Nat) := allocO (E0 m) 48 600

/-- **The state after the scalars `ds`** as views, and the stream's move since the entry. -/
def Ps (m : MachineData) (ds : List (List (BitVec 64))) (d : DataMem) : Prop :=
  PSV d (own m) (ro m) (selfOf m) (observeAll (t0 m) ds) (ys0 m ++ ds) ∧ VecMov m.dmem d (vOf m) 16 (Fw m)

/-- **The invariant**: the named values, turn `j`, the state after the first `l` coefficients' scalars. -/
def I (m : MachineData) (j l : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  g 18 = BitVec.ofNat 64 (16 * nOf m) ∧ g 19 = BitVec.ofNat 64 (16 * fixOf m) ∧ g 20 = BitVec.ofNat 64 (16 * j) ∧
    j < nOf m ∧ Ps m (doneL m l) d.dmem

omit [XHostV] in
theorem winBase_eq (m : MachineData) : winBase (E0 m) 48 600 = W 648 m := by
  unfold winBase W
  rw [show stack + 600 + 48 = stack + 648 by omega]
  rfl

theorem ps_zero (hv : PreV m) : Ps m (doneL m 0) m.dmem :=
  ⟨by rw [show doneL m 0 = [] from rfl, List.append_nil]; exact hv.ps, VecMov.refl _ _ _ _⟩

/-- The written cells inside the owned ones (`self`, the stack). -/
theorem fwIn (hv : PreV m) : All2 (WIn (own m)) [1, 0] (Fw m) :=
  .cons ⟨_, rfl, wi_off (geoV hv).s0 (by decide) (by decide)⟩ (.cons ⟨_, rfl, ⟨Nat.le_refl _, by dsimp only; omega⟩⟩
    .nil)

/-- **A write inside the stack below the return slot**: the state kept, the move extended. -/
theorem psLeaf (hv : PreV m) {ds : List (List (BitVec 64))} {d d' : DataMem} (h : Ps m ds d) {c : Rng}
    (hc : Wi c (W 648 m, stack + 648)) (hs : SameOutside d d' fun a => ∃ x ∈ [c], In x a) (hk : Kept d d') :
    Ps m ds d' := by
  have hw : NoWrap (W 648 m) (stack + 648) := by have := (geoV hv).w0; unfold NoWrap; omega_only [this]
  have hc2 := hc.2
  dsimp only at hc2
  obtain ⟨hV', hm, -, -⟩ := h.1.leaf hs hk (I := [0]) (.cons ⟨_, rfl, ⟨hc.1, by dsimp only; omega_only [hc2]⟩⟩ .nil)
    (iS := 1) rfl (by decide)
  refine ⟨hV', (h.2.trans hm).mono fun a ⟨x, hx, h'⟩ => ?_⟩
  rcases List.mem_append.mp hx with hx | hx
  · exact ⟨x, hx, h'⟩
  · rw [List.mem_singleton.mp hx] at h'
    exact ⟨(W 648 m, stack + 648), by simp [Fw], in_wi hc hw h'⟩

/-- **The read-only cells** unchanged since the entry. -/
theorem roKeep (hv : PreV m) {ds : List (List (BitVec 64))} {d : DataMem} (h : Ps m ds d) {c : Rng}
    (hc : c ∈ ro m) : SameOn m.dmem d c :=
  (hv.ps.sep.vecMov h.2 h.1.ps.vec (fwIn hv)).2.2 c hc

/-- **The return address** unchanged since the entry. -/
theorem retKeep (hv : PreV m) {ds : List (List (BitVec 64))} {d : DataMem} (h : Ps m ds d) :
    word d (rspOf m) = word m.dmem (rspOf m) := by
  have g := geoV hv
  have hS := hv.ps.sepO
  have hWm : (W 648 m, stack + 656) ∈ own m ++ ro m := by simp [own]
  have w0 := g.w0
  have hW := g.hW
  have h0 := g.h0
  refine word_congr fun i hi => ?_
  have e : (rspOf m + BitVec.ofNat 64 i).toNat = (rspOf m).toNat + i := toNat_add_ofNat _ _
    (by omega_only [w0, hW, h0, hi])
  have ha : In (W 648 m, stack + 656) (rspOf m + BitVec.ofNat 64 i) := by
    show InRange _ _ _
    rw [inRange_iff (by omega_only [w0]), e]
    omega_only [hW, h0, hi]
  have hout := hv.ps.outX (iS := 1) rfl (c := (W 648 m, stack + 656)) (.inl ⟨0, rfl, by decide⟩) ha
  refine h.2.keep hout.2 (fun ⟨c, hc, h'⟩ => ?_) (fun h' => not_in_apart (hS.nw _ hWm) base_nw (hS.reg _ hWm) ha h')
    (mapped_at (hS.map _ hWm) (hS.nw _ hWm) ha)
  simp only [Fw, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact hout.1 (in_wi (wi_off g.s0 (by decide) (by decide)) g.s0 h')
  · have h' : InRange (W 648 m) (stack + 648) _ := h'
    rw [inRange_iff (by omega_only [w0]), e] at h'
    omega_only [h', hW, h0]

end

end

end X86.Auto.ARP
