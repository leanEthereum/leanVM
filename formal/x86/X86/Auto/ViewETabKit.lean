module

public import X86.Auto.ETabFree
public import X86.Auto.ViewETab
public import X86.Auto.ViewFree
public import X86.Auto.ETSV
public import X86.Auto.ETWV

/-!
# `multilinear::eq_table` with view-native invariants: the kit

The function's cells (`ownE`: the window with the callees' return slot, `low`'s and `high`'s headers, the rest of the
frame, the output's header) and read-only cells (`roS`: `r`, the tables, the pool's statics), separated at the entry
(`sepE`, from `PreV`'s cells). A cut carries `Views` over them with the blocks made so far, and each block's contents
as a vector view (`LowC`, `HighC`, `OutC`). The callees' contracts are view-native (`PreV`/`PostV` of `ETab`, `ETS`,
`ETW`): the recursion's `IHV`, `map_collect`'s `MCSpecV`.
-/

namespace X86.Auto.ETab

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.MallocKit X86.Auto.V
open X86.Pilot.EqTableSerial (El mulEl eqT TblAt rP nOf rV lenOf szOf)
open X86.Pilot.EqTab (eqTab Z K Tbl)
open X86.End (numThreadsAddr inTaskAddr stackWin)

@[expose] public section

section
variable [XHostV] [AllocModel] {k D : Nat} {m : MachineData}

/-- The function's cells: the window with the callees' return slot, `low`'s and `high`'s headers, the rest of the
frame, the output's header. -/
def ownE (D : Nat) (m : MachineData) : List Rng :=
  [(K D m, stack + cw D m + 8), (Fb m + BitVec.ofNat 64 8, 24), (Fb m + BitVec.ofNat 64 32, 24),
    (Fb m + BitVec.ofNat 64 56, 48), (EqTableSerial.outOf m, 24)]

/-- The views at a cut. -/
abbrev VE (D : Nat) (m : MachineData) (d : DataMem) (B : List Rng) : Prop := Views m.dmem d (ownE D m) (roS m) B

theorem hFb (hpre : Pre D m) : (Fb m).toNat = (rspOf m).toNat - 96 := by
  have := hpre.old.sp
  have := z_eq D m
  exact toNat_below (by omega)

theorem hKm (hpre : Pre D m) : (K D m).toNat = (rspOf m).toNat - Z D (nOf m) := toNat_below hpre.old.sp

/-- **The cells at the entry.** -/
theorem sepE (hv : PreV D m) : Sep m.dmem (ownE D m) (roS m) := by
  have h0 := hv.sep
  have hz := z_eq D m
  have hsp := hv.sp
  have hnw := hv.kNw
  unfold NoWrap at hnw
  have hK : (K D m).toNat = (rspOf m).toNat - Z D (nOf m) := toNat_below hsp
  have hF : (Fb m).toNat = (rspOf m).toNat - 96 := toNat_below (by omega)
  have e1 : K D m + BitVec.ofNat 64 (stack + cw D m + 8) = Fb m + BitVec.ofNat 64 8 := BitVec.eq_of_toNat_eq (by
    rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]; omega)
  have h1 := Sep.cut (pre := []) (o := stack + cw D m + 8) h0 (by omega)
  rw [e1, show Z D (nOf m) + 8 - (stack + cw D m + 8) = 96 by omega] at h1
  have h2 := Sep.cut (pre := [(K D m, stack + cw D m + 8)]) (o := 24) h1 (by omega)
  rw [BitVec.add_assoc, ← BitVec.ofNat_add] at h2
  have h3 := Sep.cut (pre := [(K D m, stack + cw D m + 8), (Fb m + BitVec.ofNat 64 8, 24)]) (o := 24) h2 (by omega)
  rw [BitVec.add_assoc, ← BitVec.ofNat_add] at h3
  exact h3

/-! ## The contents -/

/-- `low = eq_table_serial(r[..10])`: its header at frame offset 8. -/
abbrev LowC (m : MachineData) (d : DataMem) (q : BitVec 64) : Prop :=
  VecV decPair d (Fb m + BitVec.ofNat 64 8) q 1024 1024 (eqT (rV m) 10)

/-- `high = eq_table(r[10..])`: its header at frame offset 32. -/
abbrev HighC (m : MachineData) (d : DataMem) (x : BitVec 64) : Prop :=
  VecV decPair d (Fb m + BitVec.ofNat 64 32) x (hn m) (hn m) (eqTab (rH m) (nOf m - 10))

/-- The result in the caller's header. -/
def OutC (m : MachineData) (d : DataMem) (o : BitVec 64) : Prop :=
  o.toNat % 16 = 0 ∧ VecV decPair d (EqTableSerial.outOf m) o (lenOf m) (lenOf m) (eqTab (rV m) (nOf m))

theorem hnB (hpre : Pre D m) : hn m < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by have := hpre.old.n58; omega)

/-- The regions of a cut with the frame and the output's header: data memory at the entry. -/
theorem regMap (hpre : Pre D m) {A : Cut2H} (hrs : A.rs = [(17, 104), (5, 24)]) {O : List (BitVec 64 × Nat)}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2H k m 96 O A P g st) :
    ∀ (r : Nat) (b : BitVec 64) (n : Nat), (A.regions g)[r]? = some (b, n) → Mapped m.dmem b n := fun r b n hb => by
  rcases r with _ | _ | r
  · obtain ⟨rfl, rfl⟩ := region (by rw [hrs]; rfl) hb; rw [Fixed.frame hA.fixed]; exact frMap hpre
  · obtain ⟨rfl, rfl⟩ := region (by rw [hrs]; rfl) hb; rw [Fixed.rdi hA.fixed]; exact hpre.old.oMap
  · rw [Cut.regions_get, hrs] at hb; simp at hb

/-- The tables' words at a cut. -/
theorem twV (hpre : Pre D m) {d : MachineData} {B : List Rng} (hV : VE D m d.dmem B) : ∀ t ∈ tbls, TW d.dmem t :=
  twAt hpre hV.ro

/-! ## The invariants -/

/-- A step's target: the cut `B` with invariant `P`, the outer ranges grown by one-byte ranges. -/
def Nx (k D : Nat) (m : MachineData) (B : Cut2H) (P : (Nat → BitVec 64) → MachineData → Prop) (st : MachineState) :
    Prop := ∃ J' g', J1 m J' ∧ At2H k m 96 (Ow D m ++ J') B P g' st

/-- Back from `eq_table_serial`. -/
def IA (D : Nat) (m : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Nm m g ∧ ∃ q, VE D m d.dmem [(q, 16384)] ∧ LowC m d.dmem q

/-- Back from the recursive call. -/
def IB (D : Nat) (m : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Nm m g ∧ ∃ q h, VE D m d.dmem [(q, 16384), (h, 16 * hn m)] ∧ LowC m d.dmem q ∧ HighC m d.dmem h

/-- Back from `map_collect`. -/
def IC (D : Nat) (m : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Nm m g ∧ ∃ q h o, VE D m d.dmem [(q, 16384), (h, 16 * hn m), (o, szOf m)] ∧ LowC m d.dmem q ∧
    HighC m d.dmem h ∧ OutC m d.dmem o

/-- `high` dropped. -/
def IS (D : Nat) (m : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Nm m g ∧ ∃ q o, VE D m d.dmem [(q, 16384), (o, szOf m)] ∧ LowC m d.dmem q ∧ OutC m d.dmem o

/-- `low` dropped. -/
def IF (D : Nat) (m : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Nm m g ∧ ∃ o, VE D m d.dmem [(o, szOf m)] ∧ OutC m d.dmem o

/-! ## Leaves and the call window -/

/-- The callees' return slot in the window cell. -/
theorem wiRet (hpre : Pre D m) : Wi (fb m 96 + BitVec.ofNat 64 0, 8 - 0) (K D m, stack + cw D m + 8) := by
  have := hFb hpre
  have := hKm hpre
  have := z_eq D m
  have := hpre.old.sp
  rw [BitVec.add_zero, show fb m 96 = Fb m from rfl]
  exact ⟨by dsimp only; omega, by dsimp only; omega⟩

/-- **A call's leaf** (it writes the return slot alone). -/
theorem leafR (hpre : Pre D m) {O : List (BitVec 64 × Nat)} {A : Cut2H} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} {S : SState} {d : MachineData} {B : List Rng}
    (hA : At2H k m 96 O A P g st) (hr : A.rs[0]? = some (17, 104)) (hm : Match (A.envAt k g st.data) S d)
    (h0 : limOf S = [(0, 0, 8)]) (hV : VE D m st.data.dmem B) :
    VE D m d.dmem B ∧ ∀ i c, (ownE D m ++ B)[i]? = some c → i ∉ [0] → SameOn st.data.dmem d.dmem c :=
  At2H.leafV hA hr hm h0 (by decide) hV (.cons ⟨_, rfl, wiRet hpre⟩ .nil)

omit [AllocModel] in
/-- A call's RSP: the frame's base. -/
theorem rspF {O : List (BitVec 64 × Nat)} {A : Cut2H} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} {S : SState} {d : MachineData} (hA : At2H k m 96 O A P g st)
    (hr : A.rs[0]? = some (17, 104)) (hm : Match (A.envAt k g st.data) S d)
    (h : S.reg .rsp = some (.ptr 0 ((0 : Nat) : Int))) : rspOf d = Fb m :=
  (At2H.reg0 hA hr hm 0 h).trans (BitVec.add_zero _)

/-- **A callee's window** (`K'` bytes below the call's RSP, with its return slot) in the window cell. -/
theorem winW (hpre : Pre D m) {d : MachineData} (hr : rspOf d = Fb m) {K' : Nat} (hK : K' ≤ stack + cw D m) :
    Wi (rspOf d - BitVec.ofNat 64 K', K' + 8) (K D m, stack + cw D m + 8) := by
  refine wi_win ?_ hK
  rw [hr, hFb hpre, hKm hpre]
  have := z_eq D m
  have := hpre.old.sp
  omega

/-- The same without the return slot. -/
theorem winW0 (hpre : Pre D m) {d : MachineData} (hr : rspOf d = Fb m) {K' : Nat} (hK : K' ≤ stack + cw D m) :
    Wi (rspOf d - BitVec.ofNat 64 K', K') (K D m, stack + cw D m + 8) := by
  have hw := winW hpre hr hK
  exact ⟨hw.1, by have := hw.2; dsimp only at this ⊢; omega⟩

/-! ## The callees' contracts -/

/-- The recursive call's contract. -/
abbrev IHV (D : Nat) (m : MachineData) : Prop :=
  Spec (Labels.label selfL) (fun d => (PreV D d ∧ Amb (Z D (nOf d)) d) ∧ nOf d < nOf m) (PostV D)

/-- `map_collect`'s contract. -/
abbrev MCSpecV (D : Nat) : Prop :=
  Spec (Labels.label mcL) (fun d => ETW.PreV D d ∧ Amb (stack + ETW.Kw D) d) (ETW.PostV D)

end

end

end X86.Auto.ETab
