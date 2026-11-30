module

public import X86.Pilot.FvPHG5

/-!
# `leanvm_fv_prove`'s guest: the new group's `RHint` stored (274)

`E274`: the frame and the new block. `m274`, `E274_wf`. `XR`: a walk's writes from 274 (the block, frame words);
`xr_of`. `hs_keepR`: `HS` with a pending block whose bytes changed. `rec274`: the stored `RHint`'s tag and owned
vector, from `recW`.
-/

namespace X86.Pilot.FvPH

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.PushKit
open X86.Pilot.DropCoord (bufB szOf capOf ptrOf lenOf mem_buf SameB)
open X86.Pilot.NodeAggModel X86.Pilot.FvPModel X86.Pilot.FvPDefs X86.Pilot.FvPCuts X86.Pilot.FvPOwn
open X86.Pilot.FvPG (FW)
open X86.Pilot.FvPGOpWalks (tr)
open X86.Pilot.FvPHCWalks

@[expose] public section

section
variable [XHost] [AllocModel]

/-- The environment from 274: the frame, the new block at RAX. -/
def E274 (m d : MachineData) (ret : BitVec 64) : Sym.Env :=
  Sym.Env.ofMachine d [(G m - 16#64, 19680), (reg d .rax, 40)] (fun _ => 0) ret

/-- A walk's writes from 274: the new block's bytes, frame bytes. -/
def XR (m : MachineData) (R : BitVec 64) (lim : List (Nat × Nat × Nat)) (q : BitVec 64) : Prop :=
  InRange R 40 q ∨ FW m lim q

variable {K Kn : Nat} {M : Ms} {m : MachineData}

theorem E274_wf (hpre : Pre K Kn M m) {d : MachineData} (hk : Kept m.dmem d.dmem)
    (hR : OwnF m d.dmem (reg d .rax, 40)) (ret : BitVec 64) : (E274 m d ret).WF := by
  have r0 := reg0 hpre (Kept.refl m.dmem)
  refine Env.wf_of ⟨reg0 hpre hk, ⟨hR.2.2.1, hR.2.2.2.1⟩, trivial⟩
    (List.Pairwise.cons (fun e he => ?_) (List.pairwise_singleton _ _))
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  subst he
  exact (ByteVecKit.fresh_apart hR.2.2.2.2.2.2 hR.2.2.2.1 r0.1 (by show 0 < 40; decide) (by decide)).symm

omit [AllocModel] in
theorem m274 {d : MachineData} (hsp : rspOf d = G m) (ret : BitVec 64) : Match (E274 m d ret) S274 d := by
  have h0 : Match (E274 m d ret) (init [19680, 40] [(.rsp, .ptr 0 16)]) d :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hsp.trans ((BitVec.sub_add_cancel _ _).symm.trans
      (eval_ptr (env := E274 m d ret) rfl 16).symm), trivial⟩ trivial trivial trivial
  refine h0.withAlias ?_
  show reg d .rax = reg d .rax + BitVec.ofInt 64 0
  rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]

omit [XHost] in
/-- **`HS` with a pending block `R` whose bytes changed**: the rest off the change, the registry entries kept. -/
theorem hs_keepR {d d' : DataMem} {F : List (BitVec 64 × Nat)} {hs : List (Nat × List HintV)} {R : BitVec 64}
    {n : Nat} (hS : HS m d (F ++ [(R, n)])) (hh : HintsAt d (fa m 6384) hs) {X : BitVec 64 → Prop}
    (hso : SameOutside d d' X) (hX : ∀ b ∈ hbl m d ++ F, ∀ i < b.2, ¬X (b.1 + BitVec.ofNat 64 i))
    (hlv : ∀ q, live d' q = live d q) (hk : Kept d d')
    (w480 : word d' (fa m 480) = word d (fa m 480)) (w488 : word d' (fa m 488) = word d (fa m 488))
    (w6384 : word d' (fa m 6384) = word d (fa m 6384)) (w6392 : word d' (fa m 6392) = word d (fa m 6392))
    (w6400 : word d' (fa m 6400) = word d (fa m 6400)) :
    HS m d' (F ++ [(R, n)]) ∧ HintsAt d' (fa m 6384) hs := by
  have hd := hS.dist
  rw [← List.append_assoc] at hd
  obtain ⟨hd1, -, hx⟩ := List.pairwise_append.mp hd
  have hS0 : HS m d F :=
    ⟨fun b hb => hS.own b (by rw [← List.append_assoc]; exact List.mem_append_left _ hb), hd1⟩
  obtain ⟨hS1, hh1, hbl1⟩ := HS.keepX hS0 hh hso hX (fun b _ => hlv _) w480 w488 w6384 w6392 w6400
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ :=
    hS.own (R, n) (by rw [← List.append_assoc]; exact List.mem_append_right _ (List.mem_singleton_self _))
  have hR' : OwnF m d' (R, n) := ⟨h1, by rw [hlv]; exact h2, fun i hi => hk _ (h3 i hi), h4, h5, h6, h7⟩
  refine ⟨hs_add hS1 hR' (fun b hb i hi => ?_) (fun b hb => ?_), hh1⟩
  · rw [hbl1] at hb
    exact not_inRange_of_apart (hx b hb (R, n) (List.mem_singleton_self _)).2.symm h4 (hS0.own b hb).2.2.2.1 hi
  · rw [hbl1] at hb
    exact (hx b hb (R, n) (List.mem_singleton_self _)).1

omit [AllocModel] in
/-- **A walk's writes from 274**: the block and frame bytes. -/
theorem xr_of {d d' : MachineData} {ret : BitVec 64} (hwf : (E274 m d ret).WF) (hR : NoWrap (reg d .rax) 40)
    {S : SState}
    (hm : Match (E274 m d ret) S d') {lim : List (Nat × Nat × Nat)}
    (hww : writesWithin S (lim ++ [(1, 0, 40)]) = true) (hl : ∀ p ∈ lim, p.1 = 0) :
    SameOutside d.dmem d'.dmem (XR m (reg d .rax) lim) := by
  refine (hm.sameOutside_within hwf hww).mono fun q ⟨p, hp, b, sz, hb, h1, h2⟩ => ?_
  rcases List.mem_append.mp hp with hp | hp
  · rw [hl p hp, show (E274 m d ret).regions[0]? = some (G m - 16#64, 19680) from rfl, Option.some.injEq,
      Prod.mk.injEq] at hb
    obtain ⟨rfl, -⟩ := hb
    exact .inr ⟨p, hp, h1, h2⟩
  · rw [List.mem_singleton.mp hp] at hb h1 h2
    rw [show (E274 m d ret).regions[1]? = some (reg d .rax, 40) from rfl, Option.some.injEq,
      Prod.mk.injEq] at hb
    obtain ⟨rfl, -⟩ := hb
    dsimp only at h1 h2
    exact .inl (by rw [inRange_iff hR]; omega)

end

end

end X86.Pilot.FvPH
