module

public import X86.Auto.ETabEntry
public import X86.Auto.ViewAt

/-!
# `multilinear::eq_table` as views

The contract's bridges, once per contract: `preV` (`Pre` from the views `ownT`/`roT` and the pure facts),
`Pre.sepT` (the views from `Pre`), `postV` (`PostS`'s frame as an `Eff`). The function's own views: its stack cell
cut into the callees' window and the frame's pieces (`sepF`), the blocks the callees made (`Sep.fresh`), the cells
read-only since the entry (`roSame`), the tables' words there (`twAt`).
-/

namespace X86.Auto.ETab

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.MallocKit X86.Auto.V
open X86.Pilot.EqTableSerial (El mulEl eqT TblAt rP nOf rV lenOf szOf)
open X86.Pilot.EqTab (eqTab Z K Tbl T1 T2 T3)
open X86.Pilot.VecLanes (G0 G1)
open X86.End (numThreadsAddr inTaskAddr)

@[expose] public section

section
variable [XHost] [AllocModel] {D : Nat}

/-! ## The contract's views -/

/-- The owned cells: the stack (with the return address), the output's header. -/
def ownT (D : Nat) (d : MachineData) : List Rng := [(K D d, Z D (nOf d) + 8), (EqTableSerial.outOf d, 24)]

/-- The read-only cells: `r`, the reduction tables, `mul`'s table. -/
def roT (d : MachineData) : List Rng :=
  [(rP d, 16 * nOf d), (T1, 16), (T2, 16), (T3, 16), (FieldMul.tableAddr, 16)]

/-- The tables. -/
def tbls : List (BitVec 64) := [T1, T2, T3, FieldMul.tableAddr]

/-- A table's alignment and words. -/
def TW (d : DataMem) (t : BitVec 64) : Prop :=
  t.toNat % 16 = 0 ∧ word d t = BitVec.ofNat 64 G0 ∧ word d (t + BitVec.ofNat 64 8) = BitVec.ofNat 64 G1

omit [AllocModel] in
theorem tbl_mem {t : BitVec 64} (ht : t ∈ tbls) (d : MachineData) : (t, 16) ∈ roT d := by
  simp only [tbls, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl <;> simp [roT]

/-- **The precondition from views.** -/
theorem preV {d : MachineData} (hS : Sep d.dmem (ownT D d) (roT d)) (hsp : Z D (nOf d) ≤ (rspOf d).toNat)
    (hal : (rspOf d).toNat % 16 = 8) (hn0 : 0 < nOf d) (hn : nOf d ≤ 58) (hw : ∀ t ∈ tbls, TW d.dmem t)
    (hdf : d.df = false) (hz : (Labels.label EqTabWalks.taskL).toBitVec.toNat < 2 ^ 32)
    (hno : Apart numThreadsAddr 8 (EqTableSerial.outOf d) 24)
    (hio : ¬ InRange (EqTableSerial.outOf d) 24 (inTaskAddr d))
    (hti : ¬ InRange FieldMul.tableAddr 16 (inTaskAddr d)) : Pre D d := by
  have mw : (K D d, Z D (nOf d) + 8) ∈ ownT D d := by simp [ownT]
  have mo : (EqTableSerial.outOf d, 24) ∈ ownT D d := by simp [ownT]
  have mr : (rP d, 16 * nOf d) ∈ roT d := by simp [roT]
  have cw := hS.cell (List.mem_append_left _ mw)
  have co := hS.cell (List.mem_append_left _ mo)
  have cr := hS.cell (List.mem_append_right _ mr)
  have hwo := ((List.pairwise_cons.mp hS.pw).1 _ (List.mem_singleton_self _)).apart (by dsimp only; omega)
    (by dsimp only; omega)
  have tb : ∀ t ∈ tbls, Tbl D d t := fun t ht => by
    have c := hS.cell (List.mem_append_right _ (tbl_mem ht d))
    obtain ⟨a0, w0, w1⟩ := hw t ht
    exact ⟨c.1, c.2.1, a0, w0, w1, hS.apart_ro mw (tbl_mem ht d) (by dsimp only; omega) (by dsimp only; omega),
      c.2.2, hS.apart_ro mo (tbl_mem ht d) (by dsimp only; omega) (by dsimp only; omega)⟩
  exact ⟨⟨hsp, hal, cw.1, cw.2.1, cw.2.2, hn, co.1, co.2.1, hwo.symm, co.2.2, cr.1, cr.2.1,
    hS.apart_ro mw mr (by dsimp only; omega) (by dsimp only; omega), cr.2.2,
    hS.apart_ro mo mr (by dsimp only; omega) (by dsimp only; omega),
    tb _ (by simp [tbls]), tb _ (by simp [tbls]), tb _ (by simp [tbls]), hdf, hz⟩, tb _ (by simp [tbls]), hno, hio,
    hti⟩

/-- **The views from the precondition.** -/
theorem Pre.sepT {m : MachineData} (hpre : Pre D m) : Sep m.dmem (ownT D m) (roT m) := by
  have h := hpre.old
  have t := hpre.tm
  have mem : ∀ c ∈ ownT D m ++ roT m, Mapped m.dmem c.1 c.2 ∧ NoWrap c.1 c.2 ∧ Apart c.1 c.2 base size := by
    intro c hc
    simp only [ownT, roT, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with (rfl | rfl) | rfl | rfl | rfl | rfl | rfl
    · exact ⟨h.wMap, h.wNw, h.wG⟩
    · exact ⟨h.oMap, h.oNw, h.oG⟩
    · exact ⟨h.rMap, h.rNw, h.rG⟩
    · exact ⟨h.t1.map, h.t1.nw, h.t1.g⟩
    · exact ⟨h.t2.map, h.t2.nw, h.t2.g⟩
    · exact ⟨h.t3.map, h.t3.nw, h.t3.g⟩
    · exact ⟨t.map, t.nw, t.g⟩
  refine ⟨fun c hc => (mem c hc).1, fun c hc => (mem c hc).2.1, fun c hc => (mem c hc).2.2,
    List.Pairwise.cons (fun y hy => by rw [List.mem_singleton.mp hy]; exact .inr (.inr h.oW.symm))
      (List.pairwise_singleton _ _), fun x hx y hy => ?_⟩
  simp only [ownT, roT, List.mem_cons, List.not_mem_nil, or_false] at hx hy
  refine .inr (.inr ?_)
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl | rfl
  · exact h.rW.symm
  · exact h.t1.win.symm
  · exact h.t2.win.symm
  · exact h.t3.win.symm
  · exact t.win.symm
  · exact h.rO.symm
  · exact h.t1.o.symm
  · exact h.t2.o.symm
  · exact h.t3.o.symm
  · exact t.o.symm

omit [XHost] in
/-- **The postcondition's frame as an `Eff`.** -/
theorem postV {d d' : MachineData} (hq : PostS D d d') :
    Eff d.dmem d'.dmem [(EqTableSerial.outOf d, 24), (K D d, Z D (nOf d))] := by
  obtain ⟨⟨-, -, -, -, -, -, -, -, p9, p10⟩, -⟩ := hq
  refine ⟨p9.mono fun a h => ?_, p10.2.1⟩
  rcases h with h | h | h | h
  · exact .inl ⟨_, List.mem_cons_self .., h⟩
  · exact .inl ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), h⟩
  · exact .inr (.inl h)
  · exact .inr (.inr h)

/-! ## The function's views -/

/-- The frame's pieces: the callees' window, the return slot, `low`'s and `high`'s headers, the rest; the output. -/
def ownF (D : Nat) (m : MachineData) : List Rng :=
  [(K D m, stack + cw D m), (Fb m, 8), (Fb m + BitVec.ofNat 64 8, 24), (Fb m + BitVec.ofNat 64 32, 24),
    (Fb m + BitVec.ofNat 64 56, 48), (EqTableSerial.outOf m, 24)]

/-- **The stack cut into the callees' window and the frame's pieces.** -/
theorem sepF {m : MachineData} (hpre : Pre D m) : Sep m.dmem (ownF D m) (roT m) := by
  have hsp := hpre.old.sp
  have hz := z_eq D m
  have hK : (K D m).toNat = (rspOf m).toNat - Z D (nOf m) := toNat_below hsp
  have hnw := hpre.old.wNw
  unfold NoWrap at hnw
  have e1 : K D m + BitVec.ofNat 64 (stack + cw D m) = Fb m := BitVec.eq_of_toNat_eq (by
    rw [toNat_add_ofNat _ _ (by omega), toNat_below (by omega)]; omega)
  have h1 := Sep.cut (pre := []) (o := stack + cw D m) hpre.sepT (by omega)
  rw [e1, show Z D (nOf m) + 8 - (stack + cw D m) = 104 by omega] at h1
  have h2 := Sep.cut (pre := [(K D m, stack + cw D m)]) (o := 8) h1 (by omega)
  have h3 := Sep.cut (pre := [(K D m, stack + cw D m), (Fb m, 8)]) (o := 24) h2 (by omega)
  rw [BitVec.add_assoc, ← BitVec.ofNat_add] at h3
  have h4 := Sep.cut (pre := [(K D m, stack + cw D m), (Fb m, 8), (Fb m + BitVec.ofNat 64 8, 24)]) (o := 24) h3
    (by omega)
  rw [BitVec.add_assoc, ← BitVec.ofNat_add] at h4
  exact h4

/-- The cells at `cA`: the function's, `low`'s block. -/
def ownA (D : Nat) (m : MachineData) (q : BitVec 64) : List Rng := ownF D m ++ [(q, 16384)]

/-- **The read-only cells as at the entry**, at a state whose writes since are in the output's header, the window,
the registry and bytes that were not data memory. -/
theorem roSame {m d : MachineData} (hpre : Pre D m) (hs : SameOutside m.dmem d.dmem (WinE D m))
    (hk : Kept m.dmem d.dmem) : ∀ c ∈ roT m, SameOn m.dmem d.dmem c := by
  refine (hpre.sepT.frame (F := ownT D m) (I := [0, 1]) ⟨hs.mono fun a h => ?_, hk⟩
    (.cons ⟨_, rfl, wi_refl _⟩ (.cons ⟨_, rfl, wi_refl _⟩ .nil))).2.2
  unfold WinE at h
  rw [winB, z_eq] at h
  rcases h with h | h | h | h
  · exact .inl ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), h⟩
  · exact .inl ⟨_, List.mem_cons_self .., h⟩
  · exact .inr (.inl h)
  · exact .inr (.inr h)

/-- The tables' words at such a state. -/
theorem twAt {m d : MachineData} (hpre : Pre D m) (hro : ∀ c ∈ roT m, SameOn m.dmem d.dmem c) :
    ∀ t ∈ tbls, TW d.dmem t := fun t ht => by
  have hT : Tbl D m t := by
    simp only [tbls, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact hpre.old.t1
    · exact hpre.old.t2
    · exact hpre.old.t3
    · exact hpre.tm
  have h := hro _ (tbl_mem ht m)
  have e := h.word hT.nw (o := 0) (by dsimp only; omega)
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at e
  exact ⟨hT.al, e.trans hT.w0, (h.word hT.nw (o := 8) (by dsimp only; omega)).trans hT.w1⟩

/-- A word of `r` as at the entry. -/
theorem rAt {m d : MachineData} (hpre : Pre D m) (hro : ∀ c ∈ roT m, SameOn m.dmem d.dmem c) {o : Nat}
    (ho : o + 8 ≤ 16 * nOf m) : word d.dmem (rP m + BitVec.ofNat 64 o) = word m.dmem (rP m + BitVec.ofNat 64 o) :=
  (hro (rP m, 16 * nOf m) (by simp [roT])).word hpre.old.rNw ho

omit [XHost] [AllocModel] in
/-- `Hd` of an unchanged header. -/
theorem Hd.same {d d' : DataMem} {v p : BitVec 64} {l : Nat} (h : SameOn d d' (v, 24)) (hnw : NoWrap v 24)
    (hd : Hd d v p l) : Hd d' v p l := by
  have e := h.word hnw (o := 0) (by dsimp only; omega)
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at e
  exact ⟨e.trans hd.1, (h.word hnw (o := 8) (by dsimp only; omega)).trans hd.2.1,
    (h.word hnw (o := 16) (by dsimp only; omega)).trans hd.2.2⟩

omit [XHost] [AllocModel] in
/-- `TblAt` of an unchanged block. -/
theorem TblAt.same {d d' : DataMem} {q : BitVec 64} {f : Nat → El} {N : Nat} (h : SameOn d d' (q, 16 * N))
    (hnw : NoWrap q (16 * N)) (ht : TblAt d q f N) : TblAt d' q f N := fun j hj => by
  have e : q + BitVec.ofNat 64 (16 * j) + BitVec.ofNat 64 8 = q + BitVec.ofNat 64 (16 * j + 8) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [e, h.word hnw (by omega), h.word hnw (by omega), ← e]
  exact ht j hj

omit [XHost] in
/-- **`low` kept**: its header's and block's bytes unchanged, the block live. -/
theorem Low.keep {m : MachineData} {d d' : DataMem} {q : BitVec 64} (hL : Low m d q)
    (hh : SameOn d d' (Fb m + BitVec.ofNat 64 8, 24)) (hnw : NoWrap (Fb m + BitVec.ofNat 64 8) 24)
    (ht : SameOn d d' (q, 16384)) (hmap : Mapped d' q 16384) (hlv : live d' q = some 16384) : Low m d' q :=
  ⟨⟨hL.b.ne, hL.b.al, ⟨hL.b.fr.1, hL.b.fr.2.1, hmap, hL.b.fr.2.2.2⟩, hlv, hL.b.was⟩, Hd.same hh hnw hL.hd,
    TblAt.same ht hL.b.fr.1 hL.t⟩

/-- **`high` from the recursive call's postcondition**: its header at frame offset 32, `r[10..]` as at the entry. -/
theorem High.ofPost {m d d' : MachineData} (hpre : Pre D m) (hq : PostS D d d')
    (ho : EqTableSerial.outOf d = Fb m + BitVec.ofNat 64 32) (hn1 : nOf d = nOf m - 10)
    (hr : rP d = rP m + BitVec.ofNat 64 160) (h16 : 15 < nOf m) (hk : Kept m.dmem d.dmem)
    (hro : ∀ c ∈ roT m, SameOn m.dmem d.dmem c) (hlv : live d.dmem (EqTableSerial.blk d d') = live m.dmem
      (EqTableSerial.blk d d')) : High m d'.dmem (EqTableSerial.blk d d') := by
  obtain ⟨⟨p1, p2, p3, p4, p5, p6, -, p8, -, -⟩, p11⟩ := hq
  have hln : lenOf d = hn m := by unfold lenOf hn; rw [hn1]
  have hsz : szOf d = 16 * hn m := by unfold szOf; rw [hln]
  rw [ho, hln] at p1 p2
  rw [hsz] at p5 p6 p11
  rw [hn1, hln] at p8
  refine ⟨⟨p3, p4, ⟨p5.1, fun i hi => none_of_kept hk (p5.2.1 i hi), p5.2.2.1, p5.2.2.2⟩, p6,
    by rw [← hlv]; exact p11.was⟩, ⟨p1, by unfold EqTableSerial.blk; rw [ho], p2⟩, fun j hj => ?_⟩
  rw [← EqTab.eqTab_congr (nOf m - 10) (r := rV d) (fun i hi => ?_) j]
  · exact p8 j hj
  · unfold rH EqTableSerial.rV
    have e : rP d + BitVec.ofNat 64 (16 * i) = rP m + BitVec.ofNat 64 (16 * (i + 10)) := by
      rw [hr, BitVec.add_assoc, ← BitVec.ofNat_add]
      congr 2
      omega
    rw [e, rAt hpre hro (o := 16 * (i + 10)) (by omega), BitVec.add_assoc, ← BitVec.ofNat_add,
      rAt hpre hro (by omega)]

end

end

end X86.Auto.ETab
