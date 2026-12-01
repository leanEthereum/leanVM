module

public import X86.Auto.ETabFree
public import X86.Auto.ViewETab
public import X86.Auto.ViewFree

/-!
# `multilinear::eq_table` with view-native invariants: the kit

The function's cells (`ownE`: the window with the callees' return slot, `low`'s and `high`'s headers, the rest of the
frame, the output's header) and read-only cells (`roS`: `r`, the tables, the pool's statics), separated at the entry
(`sepE`). A cut carries `Views` over them with the blocks made so far, and each block's contents as a vector view
(`LowC`, `HighC`, `OutC`). The callees' contracts as views, once per contract: `preE`/`postE` (`eq_table`),
`preS`/`postS` (`eq_table_serial`), `preW`/`postW` (`map_collect`).
-/

namespace X86.Auto.ETab

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.MallocKit X86.Auto.V
open X86.Pilot.EqTableSerial (El mulEl eqT TblAt rP nOf rV lenOf szOf)
open X86.Pilot.EqTab (eqTab Z K Tbl)
open X86.End (numThreadsAddr inTaskAddr stackWin)

@[expose] public section

section
variable [XHost] [AllocModel] {k D : Nat} {m : MachineData}

/-- The function's cells: the window with the callees' return slot, `low`'s and `high`'s headers, the rest of the
frame, the output's header. -/
def ownE (D : Nat) (m : MachineData) : List Rng :=
  [(K D m, stack + cw D m + 8), (Fb m + BitVec.ofNat 64 8, 24), (Fb m + BitVec.ofNat 64 32, 24),
    (Fb m + BitVec.ofNat 64 56, 48), (EqTableSerial.outOf m, 24)]

/-- The read-only cells: `r`, the tables, the pool's statics. -/
abbrev roS (m : MachineData) : List Rng := roT m ++ statics m

/-- The views at a cut. -/
abbrev VE (D : Nat) (m : MachineData) (d : DataMem) (B : List Rng) : Prop := Views m.dmem d (ownE D m) (roS m) B

theorem hFb (hpre : Pre D m) : (Fb m).toNat = (rspOf m).toNat - 96 := by
  have := hpre.old.sp
  have := z_eq D m
  exact toNat_below (by omega)

theorem hKm (hpre : Pre D m) : (K D m).toNat = (rspOf m).toNat - Z D (nOf m) := toNat_below hpre.old.sp

/-- **The cells at the entry.** -/
theorem sepE (hpre : Pre D m) (ha : Amb (Z D (nOf m)) m) : Sep m.dmem (ownE D m) (roS m) := by
  have h0 := hpre.sepT.withStatics ha (fun c hc => by
      simp only [ownT, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact .inr (.inr ha.numWin.symm)
      · exact .inr (.inr hpre.no.symm)) fun c hc => by
    simp only [ownT, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact ha.inTaskWin
    · exact hpre.io
  have hz := z_eq D m
  have hsp := hpre.old.sp
  have hnw := hpre.old.wNw
  unfold NoWrap at hnw
  have hK := hKm hpre
  have hF := hFb hpre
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

omit [XHost] [AllocModel] in
/-- A table's entries as a vector view's items. -/
theorem tblV {d : DataMem} {x : BitVec 64} {f : Nat → El} {l : Nat} (ht : TblAt d x f l) :
    ∀ i < l, decPair.get d (x + BitVec.ofNat 64 (decPair.e * i)) = f i := fun i hi => Prod.ext (ht i hi).1 (ht i hi).2

omit [XHost] [AllocModel] in
/-- A `Vec<F128>` view from its header (`Hd`) and its table. -/
theorem ofHd {d : DataMem} {v x : BitVec 64} {f : Nat → El} {l : Nat} (hx : x ≠ 0) (hd : Hd d v x l)
    (hl : l < 2 ^ 64) (ht : TblAt d x f l) : VecV decPair d v x l l f :=
  VecV.ofWords hx hd.1 hd.2.1 hd.2.2 hl (Nat.le_refl _) (tblV ht)

omit [XHost] [AllocModel] in
theorem tblOf {d : DataMem} {v x : BitVec 64} {f : Nat → El} {c l : Nat} (hv : VecV decPair d v x c l f) :
    TblAt d x f l := fun j hj => ⟨congrArg Prod.fst (hv.get j hj), congrArg Prod.snd (hv.get j hj)⟩

omit [XHost] [AllocModel] in
theorem hdOf {d : DataMem} {v x : BitVec 64} {f : Nat → El} {l : Nat} (hv : VecV decPair d v x l l f)
    (hl : l < 2 ^ 64) : Hd d v x l := ⟨hv.capWord hl, hv.ptrEq, hv.lenWord hl⟩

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

theorem lenB (hpre : Pre D m) : lenOf m < 2 ^ 64 :=
  Nat.pow_lt_pow_right (by decide) (by have := hpre.old.n58; omega)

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
  twAt hpre fun c hc => hV.ro c (List.mem_append_left _ hc)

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

/-! ## The callees' contracts as views -/

/-- **`eq_table`'s precondition from views** (the statics among the read-only cells). -/
theorem preE {d : MachineData} (hS : Sep d.dmem (ownT D d) (roS d)) (hsp : Z D (nOf d) ≤ (rspOf d).toNat)
    (hal : (rspOf d).toNat % 16 = 8) (hn0 : 0 < nOf d) (hn : nOf d ≤ 58) (hw : ∀ t ∈ tbls, TW d.dmem t)
    (hdf : d.df = false) (hz : (Labels.label EqTabWalks.taskL).toBitVec.toNat < 2 ^ 32)
    (hti : ¬ InRange FieldMul.tableAddr 16 (inTaskAddr d)) : Pre D d :=
  preV (hS.subRo fun _ hc => List.mem_append_left _ hc) hsp hal hn0 hn hw hdf hz
    (hS.apart_ro (List.mem_of_getElem? (i := 1) rfl) (List.mem_append_right _ (statics_nt d)) (Nat.succ_pos _)
      (Nat.succ_pos _))
    (hS.notIn (List.mem_append_right _ (statics_it d)) (List.mem_of_getElem? (i := 1) rfl)) hti

omit [XHost] in
/-- **`eq_table`'s postcondition as an effect.** -/
theorem postE {d d' : MachineData} (hq : PostS D d d') :
    Eff d.dmem d'.dmem [(K D d, Z D (nOf d)), (EqTableSerial.outOf d, 24)] ∧ Saved d d' := by
  obtain ⟨⟨-, -, -, -, -, -, -, -, p9, p10⟩, -⟩ := hq
  refine ⟨⟨p9.mono fun a h => ?_, p10.2.1⟩, p10⟩
  rcases h with h | h | h | h
  · exact .inl ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), h⟩
  · exact .inl ⟨_, List.mem_cons_self .., h⟩
  · exact .inr (.inl h)
  · exact .inr (.inr h)

/-- **`eq_table_serial`'s precondition from views.** -/
theorem preS {d : MachineData}
    (hS : Sep d.dmem [(W 96 d, stack + 104), (EqTableSerial.outOf d, 24)]
      [(rP d, 16 * nOf d), (FieldMul.tableAddr, 16)])
    (hsp : stack + 96 ≤ (rspOf d).toNat) (hdf : d.df = false) (hn : nOf d ≤ 58) (hn0 : 0 < nOf d)
    (hal : FieldMul.tableAddr.toNat % 16 = 0) (h0 : word d.dmem FieldMul.tableAddr = BitVec.ofNat 64 VecLanes.G0)
    (h1 : word d.dmem (FieldMul.tableAddr + BitVec.ofNat 64 8) = BitVec.ofNat 64 VecLanes.G1) : ETS.Pre d := by
  have mw : (W 96 d, stack + 104) ∈ [(W 96 d, stack + 104), (EqTableSerial.outOf d, 24)] := by simp
  have mo : (EqTableSerial.outOf d, 24) ∈ [(W 96 d, stack + 104), (EqTableSerial.outOf d, 24)] := by simp
  have mr : (rP d, 16 * nOf d) ∈ [(rP d, 16 * nOf d), (FieldMul.tableAddr, 16)] := by simp
  have mt : (FieldMul.tableAddr, 16) ∈ [(rP d, 16 * nOf d), (FieldMul.tableAddr, 16)] := by simp
  have cw := hS.cell (List.mem_append_left _ mw)
  have co := hS.cell (List.mem_append_left _ mo)
  have cr := hS.cell (List.mem_append_right _ mr)
  have ct := hS.cell (List.mem_append_right _ mt)
  have hp : 0 < 16 * nOf d := by omega
  have s1 : 0 < stack + 104 := Nat.succ_pos _
  exact ⟨⟨hsp, cw.1, cw.2.1, cw.2.2, hdf⟩, hn, co.1, co.2.1,
    ((hS.ap_own (i := 1) (j := 0) rfl rfl (by decide)).apart (Nat.succ_pos _) s1), co.2.2, cr.1, cr.2.1,
    hS.apart_ro mw mr s1 hp, cr.2.2, hS.apart_ro mo mr (Nat.succ_pos _) hp, ct.1, ct.2.1, hal, h0, h1,
    hS.apart_ro mw mt s1 (Nat.succ_pos _), ct.2.2, hS.apart_ro mo mt (Nat.succ_pos _) (Nat.succ_pos _)⟩

omit [XHost] in
/-- **`eq_table_serial`'s postcondition as an effect.** -/
theorem postS {d d' : MachineData} (hq : ETS.Post d d') :
    Eff d.dmem d'.dmem [(W 96 d, stack + 96), (EqTableSerial.outOf d, 24)] ∧ Saved d d' := by
  obtain ⟨-, -, -, -, p5, -, -, p8, p9⟩ := hq
  refine ⟨⟨p8.mono fun a h => ?_, p9.2.1⟩, p9⟩
  rcases h with h | h | h | h
  · exact .inl ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), h⟩
  · exact .inr (.inr (fresh_none p5.1 p5.2.1 h))
  · exact .inr (.inl h)
  · exact .inl ⟨_, List.mem_cons_self .., h⟩

omit [XHost] in
/-- A read-only cell of `map_collect`'s views: what its precondition says of the ranges it reads. -/
theorem inW {d : MachineData} {ro : List Rng}
    (hS : Sep d.dmem [(W (ETW.Kw D) d, stack + ETW.Kw D + 8), (ETW.outOf d, 24)] ro) {x : Rng} (hx : x ∈ ro)
    (hp : 0 < x.2) : ETW.In D d x.1 x.2 :=
  ⟨(hS.cell (List.mem_append_right _ hx)).1, (hS.cell (List.mem_append_right _ hx)).2.1,
    (hS.apart_ro (List.mem_cons_self ..) hx (Nat.succ_pos _) hp), (hS.cell (List.mem_append_right _ hx)).2.2,
    (hS.apart_ro (List.mem_cons_of_mem _ (List.mem_singleton_self _)) hx (Nat.succ_pos _) hp)⟩

/-- **`map_collect`'s precondition from views.** -/
theorem preW {d : MachineData}
    (hS : Sep d.dmem [(W (ETW.Kw D) d, stack + ETW.Kw D + 8), (ETW.outOf d, 24)] (ETW.ro d ++ statics d))
    (hsp : stack + ETW.Kw D ≤ (rspOf d).toNat) (hdf : d.df = false) (hal : (rspOf d).toNat % 16 = 8)
    (hn0 : 0 < ETW.nOf d) (hnB : 16 * ETW.nOf d ≤ 2 ^ 62) (hB : (ETW.nOf d - 1) / 1024 < ETW.lenV d.dmem (ETW.hOf d))
    (hlB : 0 < ETW.lenV d.dmem (ETW.lOf d)) (htA : FieldMul.tableAddr.toNat % 16 = 0)
    (h0 : word d.dmem FieldMul.tableAddr = BitVec.ofNat 64 VecLanes.G0)
    (h1 : word d.dmem (FieldMul.tableAddr + BitVec.ofNat 64 8) = BitVec.ofNat 64 VecLanes.G1)
    (hz : (Labels.label X86.Code.F.New_call_4da59e2b.sym).toBitVec.toNat < 2 ^ 32)
    (hit : ∀ x ∈ ETW.ro d, ¬ InRange x.1 x.2 (inTaskAddr d)) : ETW.Pre D d := by
  have mw : (W (ETW.Kw D) d, stack + ETW.Kw D + 8) ∈ [(W (ETW.Kw D) d, stack + ETW.Kw D + 8), (ETW.outOf d, 24)] := by
    simp
  have mo : (ETW.outOf d, 24) ∈ [(W (ETW.Kw D) d, stack + ETW.Kw D + 8), (ETW.outOf d, 24)] := by simp
  have cw := hS.cell (List.mem_append_left _ mw)
  have co := hS.cell (List.mem_append_left _ mo)
  have hhb : 0 < ETW.lenV d.dmem (ETW.hOf d) := by omega
  have hlb : 0 < ETW.lenV d.dmem (ETW.lOf d) := hlB
  exact ⟨⟨hsp, cw.1, cw.2.1, cw.2.2, hdf⟩, hal, hn0, hnB, co.1, co.2.1,
    ((hS.ap_own (i := 1) (j := 0) rfl rfl (by decide)).apart (Nat.succ_pos _) (Nat.succ_pos _)), co.2.2,
    inW hS (List.mem_of_getElem? (i := 0) rfl) (Nat.succ_pos _), inW hS (List.mem_of_getElem? (i := 1) rfl)
      (Nat.succ_pos _), inW hS (List.mem_of_getElem? (i := 2) rfl) (Nat.mul_pos (by decide) hhb),
    inW hS (List.mem_of_getElem? (i := 3) rfl) (Nat.mul_pos (by decide) hlb), hB, hlB,
    inW hS (List.mem_of_getElem? (i := 4) rfl) (Nat.succ_pos _), htA, h0, h1, hz,
    hS.apart_ro mo (List.mem_append_right _ (statics_nt d)) (Nat.succ_pos _) (Nat.succ_pos _),
    hS.notIn (List.mem_append_right _ (statics_it d)) mo, hit⟩

omit [XHost] in
/-- **`map_collect`'s postcondition as an effect.** -/
theorem postW {d d' : MachineData} (hq : ETW.Post D d d') :
    Eff d.dmem d'.dmem [(W (ETW.Kw D) d, stack + ETW.Kw D), (ETW.outOf d, 24)] ∧ Saved d d' := by
  obtain ⟨-, -, -, -, p5, -, -, p8, p9⟩ := hq
  refine ⟨⟨p8.mono fun a h => ?_, p9.2.1⟩, p9⟩
  rcases h with h | h | h | h
  · exact .inl ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), h⟩
  · exact .inr (.inr (fresh_none p5.1 p5.2.1 h))
  · exact .inr (.inl h)
  · exact .inl ⟨_, List.mem_cons_self .., h⟩

end

end

end X86.Auto.ETab
