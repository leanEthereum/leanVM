module

public import X86.Pilot.DropCoord
public import X86.Pilot.DropFields
public import X86.Pilot.DropCoordSteps

/-!
# A slice drop's points, over any list of owned blocks

The frame of a slice drop (pointer in RDI, count in RSI) that pushes seven registers and calls `free` from a frame
64 bytes below its return address (`F`): the saves, the pointer in R14, the count in RBX. Generic over the elements'
byte length `N` and the blocks `B` the slice owns (`Core`: the precondition's part every point needs, `OwnB`: a
block's ownership facts). What every point keeps (`Com`), a point with the blocks freed so far a prefix `L` (`Pt`), a
walk between points (`pt_mid`, `pt_cl`), `free` on the next block (`free_step`, `eff_snoc`).
-/

namespace X86.Pilot.DropSeq

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.DropKit X86.Pilot.DropCall
open X86.Pilot.DropCoord (capOf ptrOf lenOf szOf bufB SameB same_off mem_buf notIn_apart)

@[expose] public section

/-! ## Walk states -/

/-- The saves: offsets in region 0. -/
def saves : List (Reg64 × Nat) := [(.rbx, 16), (.r12, 24), (.r13, 32), (.r14, 40), (.r15, 48), (.rbp, 56)]

/-- What every point knows: the pointer in R14, the count in RBX. -/
def com (S : SState) : Bool := S.reg .r14 == some (.reg .r14) && S.reg .rbx == some (.reg .rbx)

def savesOk (S : SState) : Bool := saves.all fun p => loadSym S.mem 0 p.2 8 == .reg p.1

/-- A walk between points: RSP above the call slot, at most a call's return address written. -/
def mid (S : SState) : Bool := com S && S.reg .rsp == some (.ptr 0 8) && writesWithin S [(0, 0, 8)]

/-- A call leaf: RSP at the call slot. -/
def cl (S : SState) : Bool := com S && S.reg .rsp == some (.ptr 0 0) && writesWithin S [(0, 0, 8)]

theorem saves_off : ∀ p ∈ saves, 16 ≤ p.2 ∧ p.2 + 8 ≤ 64 := by decide

theorem savesOk_spec {S : SState} (h : savesOk S = true) : ∀ p ∈ saves, loadSym S.mem 0 p.2 8 = .reg p.1 := by
  intro p hp
  have := List.all_eq_true.mp h p hp
  simpa only [beq_iff_eq] using this

theorem com_spec {S : SState} (h : com S = true) : S.reg .r14 = some (.reg .r14) ∧ S.reg .rbx = some (.reg .rbx) := by
  simp only [com, Bool.and_eq_true, beq_iff_eq] at h
  exact h

theorem mid_spec {S : SState} (h : mid S = true) :
    com S = true ∧ S.reg .rsp = some (.ptr 0 8) ∧ writesWithin S [(0, 0, 8)] = true := by
  simp only [mid, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

theorem cl_spec {S : SState} (h : cl S = true) :
    com S = true ∧ S.reg .rsp = some (.ptr 0 0) ∧ writesWithin S [(0, 0, 8)] = true := by
  simp only [cl, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

theorem exit_cs6 {q : Reg64} (hq : calleeSaved q = true) : q ∈ saves.map Prod.fst := by
  have h := calleeSaved_mem hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [saves]

/-! ## The frame -/

/-- Region 0's base: the pushes, a call's return address. -/
def F (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 64

theorem F_ret (m : MachineData) : F m + BitVec.ofNat 64 64 = rspOf m := BitVec.sub_add_cancel _ _

theorem F_ret8 (m : MachineData) : F m + BitVec.ofNat 64 72 = rspOf m + 8#64 := by
  rw [show BitVec.ofNat 64 72 = BitVec.ofNat 64 64 + BitVec.ofNat 64 8 from rfl, ← BitVec.add_assoc, F_ret]

theorem off_notIn {a : BitVec 64} {o i : Nat} (hw : a.toNat + 72 ≤ 2 ^ 64) (ho : 8 ≤ o) (hi : o + i < 72) :
    ¬InRange a 8 (a + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := by
  rw [inRange_iff (by omega), BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega)]; omega

theorem nw {a : BitVec 64} {n : Nat} (h : a.toNat + n ≤ 2 ^ 64) : NoWrap a n := h

/-! ## Values -/

theorem cz_eval [Labels] (E : Env) (r o : Nat) :
    (SBool.cmp .eq .W64 (.load r o 8) (.lit 0)).eval E = decide (E.load r o 8 = 0) := by
  show CmpOp.apply .eq .W64 (E.load r o 8) (BitVec.ofNat 64 0) = _
  simp only [CmpOp.apply, low_W64]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
  exact Iff.rfl

theorem az_eval [Labels] (E : Env) (x : Sym) :
    (SBool.cmp .eq .W64 (.bin .and .W64 x x) (.lit 0)).eval E = decide ((x.eval E).toNat = 0) := by
  show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (x.eval E) (x.eval E)) (BitVec.ofNat 64 0) = _
  generalize x.eval E = v
  simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
  exact ⟨fun h => by rw [h]; rfl, fun h => BitVec.eq_of_toNat_eq (by rw [h]; rfl)⟩

theorem cnt_eval [Labels] {E : Env} {n j : Nat} (hr : E.regs .r13 = BitVec.ofNat 64 (n - j)) (hj : j < n)
    (hn : n < 2 ^ 64) :
    (SBool.not (.cmp .eq .W64 (.bin .sub .W64 (.reg .r13) (.lit 1)) (.lit 0))).eval E = !decide (j + 1 = n) := by
  show (!CmpOp.apply .eq .W64 (BinOp.apply .sub .W64 (E.regs .r13) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 0)) = _
  rw [hr]
  simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64]
  have h1 : BitVec.ofNat 64 (n - j) - BitVec.ofNat 64 1 = BitVec.ofNat 64 (n - (j + 1)) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  rw [h1]
  by_cases h : j + 1 = n
  · simp [h]
  · have : BitVec.ofNat 64 (n - (j + 1)) ≠ 0 := by
      intro h'
      have h2 : (BitVec.ofNat 64 (n - (j + 1))).toNat = 0 := by rw [h']; rfl
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h2
      omega
    simpa [h] using this

theorem dec_eval {n j : Nat} (hj : j < n) :
    BinOp.apply .sub .W64 (BitVec.ofNat 64 (n - j)) (BitVec.ofNat 64 1) = BitVec.ofNat 64 (n - (j + 1)) := by
  have h1 : BitVec.ofNat 64 (n - j) - BitVec.ofNat 64 1 = BitVec.ofNat 64 (n - (j + 1)) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  simp only [BinOp.apply, low_W64, ext_W64]
  exact h1

theorem next_eval [Labels] {E : Env} {x : BitVec 64} {i : Nat} (hb : E.regs .rbx = x)
    (hr : E.regs .r15 = BitVec.ofNat 64 i) (hi : i < x.toNat) :
    (SBool.not (.cmp .eq .W64 (.reg .rbx) (.bin .add .W64 (.reg .r15) (.lit 1)))).eval E =
      !decide (i + 1 = x.toNat) := by
  show (!CmpOp.apply .eq .W64 (E.regs .rbx) (BinOp.apply .add .W64 (E.regs .r15) (BitVec.ofNat 64 1))) = _
  rw [hb, hr]
  simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, ← BitVec.ofNat_add]
  congr 1
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
    omega
  · intro h
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega

theorem inc_eval (i : Nat) :
    BinOp.apply .add .W64 (BitVec.ofNat 64 i) (BitVec.ofNat 64 1) = BitVec.ofNat 64 (i + 1) := by
  simp only [BinOp.apply, low_W64, ext_W64, ← BitVec.ofNat_add]

/-- A word of a region whose bytes are the entry's. -/
theorem ld [Labels] {m d : MachineData} {R : List (BitVec 64 × Nat)} {vars : Nat → BitVec 64} {ret : BitVec 64}
    {r : Nat} {a : BitVec 64} {n o : Nat} (hR : R[r]? = some (a, n)) (hmap : Mapped d.dmem a n)
    (hs : SameB m.dmem d.dmem a n) (ho : o + 8 ≤ n) :
    (Env.ofMachine d R vars ret).load r o 8 = word m.dmem (a + BitVec.ofNat 64 o) := by
  rw [load_eq hR hmap ho]; exact word_congr (same_off hs (w := 8) ho)

theorem ptr_eval [Labels] {d : MachineData} {R : List (BitVec 64 × Nat)} {vars : Nat → BitVec 64} {ret : BitVec 64}
    {r : Nat} {a : BitVec 64} {n : Nat} (hR : R[r]? = some (a, n)) :
    (Sym.ptr r 0).eval (Env.ofMachine d R vars ret) = a :=
  (eval_ptr (env := Env.ofMachine d R vars ret) hR 0).trans (BitVec.add_zero _)

section
variable [AllocModel]

/-- The stack: seven pushes and `free`'s return address, `free`'s below. -/
def K : Nat := stack + 64

def pM (m : MachineData) : BitVec 64 := reg m .rdi
def nM (m : MachineData) : Nat := (reg m .rsi).toNat
def W (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 K

variable (N : MachineData → Nat) (B : MachineData → List (BitVec 64 × Nat))

/-- A block the slice owns: nonnull, live, data memory, apart from the registry, the stack and the elements. -/
def OwnB (m : MachineData) (b : BitVec 64 × Nat) : Prop :=
  b.1 ≠ 0 ∧ live m.dmem b.1 = some b.2 ∧ Mapped m.dmem b.1 b.2 ∧ NoWrap b.1 b.2 ∧ Apart b.1 b.2 base size ∧
    Apart b.1 b.2 (W m) (K + 8) ∧ Apart b.1 b.2 (pM m) (N m)

/-- **What every point needs of the precondition**: the elements (`N m` bytes at RDI) and the stack data memory, not
wrapping, apart from each other and the registry; DF clear; the blocks owned, distinct and apart. -/
structure Core (m : MachineData) : Prop where
  sp : K ≤ (rspOf m).toNat
  wMap : Mapped m.dmem (W m) (K + 8)
  wNw : NoWrap (W m) (K + 8)
  wG : Apart (W m) (K + 8) base size
  tMap : Mapped m.dmem (pM m) (N m)
  tNw : NoWrap (pM m) (N m)
  tW : Apart (pM m) (N m) (W m) (K + 8)
  tG : Apart (pM m) (N m) base size
  df : m.df = false
  own : ∀ b ∈ B m, OwnB N m b
  dist : (B m).Pairwise fun b b' => b.1 ≠ b'.1 ∧ Apart b.1 b.2 b'.1 b'.2

/-- **What every point between walks keeps**: the pointer in R14, the count in RBX, the saves, the return address,
the elements. -/
structure Com (m d : MachineData) : Prop where
  r14 : reg d .r14 = pM m
  rbx : reg d .rbx = reg m .rsi
  sv : ∀ q ∈ saves, word d.dmem (F m + BitVec.ofNat 64 q.2) = reg m q.1
  ret : SameB m.dmem d.dmem (rspOf m) 8
  elems : SameB m.dmem d.dmem (pM m) (N m)

/-- A point: RSP above the call slot, `Com`, the prefix `L` of the blocks freed. -/
structure Pt (m d : MachineData) (L : List (BitVec 64 × Nat)) : Prop where
  rsp : rspOf d = F m + BitVec.ofNat 64 8
  com : Com N m d
  pfx : ∃ r, B m = L ++ r
  eff : Eff m d L (W m) K

variable {N B} {m : MachineData}

theorem K_eq : K = stack + 64 := rfl

theorem nums (hpre : Core N B m) : (F m).toNat = (rspOf m).toNat - 64 ∧ (W m).toNat = (rspOf m).toNat - K ∧
    (rspOf m).toNat + 8 ≤ 2 ^ 64 ∧ K = stack + 64 := by
  have h := hpre.sp; have w := hpre.wNw; unfold NoWrap at w
  have hK : K = stack + 64 := rfl
  have hW : (W m).toNat = (rspOf m).toNat - K := by unfold W; rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  exact ⟨by unfold F; rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega, hW, by rw [hW] at w; omega, hK⟩

theorem F_eq (hpre : Core N B m) : F m = W m + BitVec.ofNat 64 stack := by
  obtain ⟨hF, hW, hr, hK⟩ := nums hpre
  have := hpre.sp
  apply BitVec.eq_of_toNat_eq
  rw [toNat_add_ofNat _ _ (by omega), hF, hW]
  omega

/-- A block after the freed prefix: live, data memory, its bytes the entry's. -/
theorem own_later (hpre : Core N B m) {d : MachineData} {L r : List (BitVec 64 × Nat)} (hL : B m = L ++ r)
    (he : Eff m d L (W m) K) {b : BitVec 64 × Nat} (hb : b ∈ r) :
    live d.dmem b.1 = some b.2 ∧ Mapped d.dmem b.1 b.2 ∧ SameB m.dmem d.dmem b.1 b.2 := by
  have hbm : b ∈ B m := by rw [hL]; exact List.mem_append_right _ hb
  have hd : ∀ b' ∈ L, b'.1 ≠ b.1 ∧ Apart b'.1 b'.2 b.1 b.2 := by
    have h := hpre.dist
    rw [hL, List.pairwise_append] at h
    exact fun b' hb' => h.2.2 b' hb' b hb
  have hLm : ∀ b' ∈ L, b' ∈ B m := fun b' hb' => by rw [hL]; exact List.mem_append_left _ hb'
  obtain ⟨-, hl, hm, hn, hg, hw, -⟩ := hpre.own b hbm
  have hS : SameB m.dmem d.dmem b.1 b.2 := fun i hi => he.2.2.1 _ (by
    rintro (⟨b', hb', h⟩ | h | h)
    · exact notIn_of_apart (hd b' hb').2.symm hn (hpre.own b' (hLm b' hb')).2.2.2.1 hi h
    · exact notIn_of_apart hg hn base_nw hi h
    · exact notIn_of_apart (hw.mono (Nat.le_refl _) (by omega)) hn (hpre.wNw.mono (by omega)) hi h)
  exact ⟨(he.2.1 _ fun b' hb' => (hd b' hb').1.symm).trans hl, fun i hi => by rw [hS i hi]; exact hm i hi, hS⟩

/-- Bytes apart from every block, the registry and the stack keep the entry's through any prefix freed. -/
theorem same_apart (hpre : Core N B m) {d : MachineData} {L r : List (BitVec 64 × Nat)} (hL : B m = L ++ r)
    (he : Eff m d L (W m) K) {a : BitVec 64} {n : Nat} (hn : NoWrap a n)
    (hb : ∀ b ∈ B m, Apart a n b.1 b.2) (hg : Apart a n base size) (hw : Apart a n (W m) (K + 8)) :
    SameB m.dmem d.dmem a n := by
  have hLm : ∀ b ∈ L, b ∈ B m := fun b hb' => by rw [hL]; exact List.mem_append_left _ hb'
  intro j hj
  exact he.2.2.1 _ (notIn_apart hn (fun b hb' => ⟨(hpre.own b (hLm b hb')).2.2.2.1, hb b (hLm b hb')⟩) hg
    (hpre.wNw.mono (by omega)) (hw.mono (Nat.le_refl _) (by omega)) hj)

theorem wmap (hpre : Core N B m) {d : MachineData} {L r : List (BitVec 64 × Nat)} (hL : B m = L ++ r)
    (he : Eff m d L (W m) K) : Mapped d.dmem (W m) (K + 8) :=
  he.mapped hpre.wMap hpre.wNw fun b hb => by
    obtain ⟨-, -, -, hn, -, hw, -⟩ := hpre.own b (by rw [hL]; exact List.mem_append_left _ hb)
    exact ⟨hn, hw.symm⟩

theorem fmap (hpre : Core N B m) {d : MachineData} {L r : List (BitVec 64 × Nat)} (hL : B m = L ++ r)
    (he : Eff m d L (W m) K) : Mapped d.dmem (F m) 72 := by
  rw [F_eq hpre]; exact (wmap hpre hL he).shift (by rw [K_eq]; omega)

/-- The effect carried through a walk writing within the pushes and the call slot. -/
theorem eff_walk (hpre : Core N B m) {d d' : MachineData} {L r : List (BitVec 64 × Nat)} (hL : B m = L ++ r)
    (he : Eff m d L (W m) K) (hs : SameOutside d.dmem d'.dmem (InRange (F m) 64)) (hk : Kept d.dmem d'.dmem)
    (hdf : d'.df = d.df) : Eff m d' L (W m) K := by
  obtain ⟨hFn, hW, hr, hK⟩ := nums hpre
  have w0 := hpre.wNw; unfold NoWrap at w0
  refine DropFields.Eff.keep he (hs.mono fun q h => ?_) hk hdf (hpre.wNw.mono (by omega))
    (hpre.wG.mono (by omega) (Nat.le_refl _)) fun b hb => ?_
  · revert h; range_omega
  · obtain ⟨-, -, -, hn, hg, hw, -⟩ := hpre.own b (by rw [hL]; exact List.mem_append_left _ hb)
    exact ⟨hn, hg, hw.mono (Nat.le_refl _) (by omega)⟩

/-- **The blocks freed so far plus the next**, distinct and apart. -/
theorem eff_snoc (hpre : Core N B m) {d d2 : MachineData} {L r : List (BitVec 64 × Nat)} {b : BitVec 64 × Nat}
    (hL : B m = L ++ b :: r) (he : Eff m d L (W m) K) (hf : Eff d d2 [b] (W m) stack) :
    Eff m d2 (L ++ [b]) (W m) K := by
  obtain ⟨hFn, hW, hr, hK⟩ := nums hpre
  have hLm : ∀ b' ∈ L, b' ∈ B m := fun b' hb' => by rw [hL]; exact List.mem_append_left _ hb'
  have hbm : b ∈ B m := by rw [hL]; exact List.mem_append_right _ (List.mem_cons_self ..)
  have hd := hpre.dist
  rw [hL, List.pairwise_append] at hd
  refine he.trans (hf.widen fun q h => h.mono (by omega)) (hpre.wNw.mono (by omega)) (fun b' hb' => ?_)
    fun b1 hb1 b2 hb2 => ?_
  · obtain ⟨-, -, -, hn, hg, hw, -⟩ := hpre.own b' (hLm b' hb')
    exact ⟨hn, hg, hw.mono (Nat.le_refl _) (by omega)⟩
  · rw [List.mem_singleton] at hb2
    subst hb2
    obtain ⟨h1, h2⟩ := hd.2.2 b1 hb1 b2 (List.mem_cons_self ..)
    exact ⟨h1, (hpre.own b2 hbm).2.2.2.1, h2⟩

/-- A walk from a point: `Com` at a leaf whose state knows `com`, writing at most a call's return address. -/
theorem com_walk [Labels] (hpre : Core N B m) {d d' : MachineData} (hc : Com N m d) {R' : List (BitVec 64 × Nat)}
    {vars : Nat → BitVec 64} {ret : BitVec 64} {S : SState}
    (hwf : (Env.ofMachine d ((F m, 72) :: R') vars ret).WF)
    (hm : Match (Env.ofMachine d ((F m, 72) :: R') vars ret) S d')
    (hww : writesWithin S [(0, 0, 8)] = true) (hcom : com S = true) :
    Com N m d' ∧ SameOutside d.dmem d'.dmem (InRange (F m) 64) := by
  obtain ⟨hFn, hW, hr, hK⟩ := nums hpre
  obtain ⟨c1, c2⟩ := com_spec hcom
  have t0 := hpre.tNw; have tW := hpre.tW; have hsp := hpre.sp
  unfold NoWrap at t0; unfold Apart at tW
  have hs : SameOutside d.dmem d'.dmem (InRange (F m) 8) := (hm.sameOutside_range hwf hww (r := 0) (sz := 72)
    (lo := 0) (hi := 8) rfl (by unfold NoWrap; omega) (by decide)).mono fun q h => by revert h; range_omega
  refine ⟨⟨(hm.regs .r14 _ c1).trans hc.r14, (hm.regs .rbx _ c2).trans hc.rbx, fun q hq => ?_, fun i hi => ?_,
    fun i hi => ?_⟩, hs.mono fun q h => ?_⟩
  · obtain ⟨h1, h2⟩ := saves_off q hq
    rw [hs.word fun i hi => off_notIn (by omega) (by omega) (by omega)]; exact hc.sv q hq
  · rw [hs _ (by range_omega)]; exact hc.ret i hi
  · rw [hs _ (by range_omega)]; exact hc.elems i hi
  · revert h; range_omega

theorem pt_mid [Labels] (hpre : Core N B m) {d d' : MachineData} {L : List (BitVec 64 × Nat)} (hp : Pt N B m d L)
    {R' : List (BitVec 64 × Nat)} {vars : Nat → BitVec 64} {ret : BitVec 64} {S : SState}
    (hwf : (Env.ofMachine d ((F m, 72) :: R') vars ret).WF)
    (hm : Match (Env.ofMachine d ((F m, 72) :: R') vars ret) S d') (hmid : mid S = true) : Pt N B m d' L := by
  obtain ⟨hc, hrsp, hww⟩ := mid_spec hmid
  obtain ⟨hc', hs⟩ := com_walk hpre hp.com hwf hm hww hc
  obtain ⟨r, hL⟩ := hp.pfx
  exact ⟨(hm.regs .rsp _ hrsp).trans (eval_ptr rfl 8), hc', ⟨r, hL⟩, eff_walk hpre hL hp.eff hs (hm.kept hwf) hm.df⟩

/-- A call leaf from a point: RSP at the call slot. -/
theorem pt_cl [Labels] (hpre : Core N B m) {d d' : MachineData} {L : List (BitVec 64 × Nat)} (hp : Pt N B m d L)
    {R' : List (BitVec 64 × Nat)} {vars : Nat → BitVec 64} {ret : BitVec 64} {S : SState}
    (hwf : (Env.ofMachine d ((F m, 72) :: R') vars ret).WF)
    (hm : Match (Env.ofMachine d ((F m, 72) :: R') vars ret) S d') (hcl : cl S = true) :
    rspOf d' = F m ∧ Com N m d' ∧ Eff m d' L (W m) K ∧ d'.df = false := by
  obtain ⟨hc, hrsp, hww⟩ := cl_spec hcl
  obtain ⟨hc', hs⟩ := com_walk hpre hp.com hwf hm hww hc
  obtain ⟨r, hL⟩ := hp.pfx
  exact ⟨(hm.regs .rsp _ hrsp).trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)), hc',
    eff_walk hpre hL hp.eff hs (hm.kept hwf) hm.df, hm.df.trans (hp.eff.2.2.2.2.trans hpre.df)⟩

/-- Bytes of the frame above the call slot: not a block, not the registry, not `free`'s stack. -/
theorem notIn_top (hpre : Core N B m) {bs : List (BitVec 64 × Nat)} (hbs : ∀ b ∈ bs, b ∈ B m)
    {a : BitVec 64} {n : Nat} (h1 : (W m).toNat + stack ≤ a.toNat) (h2 : a.toNat + n ≤ (W m).toNat + (K + 8))
    {j : Nat} (hj : j < n) :
    ¬((∃ b ∈ bs, InRange b.1 b.2 (a + BitVec.ofNat 64 j)) ∨ InRange base size (a + BitVec.ofNat 64 j) ∨
      InRange (W m) stack (a + BitVec.ofNat 64 j)) := by
  have w0 := hpre.wNw; have wg := hpre.wG; have b0 := base_nw (self := ‹AllocModel›)
  unfold NoWrap at w0 b0; unfold Apart at wg
  rintro (⟨b, hbm, h⟩ | h | h)
  · obtain ⟨-, -, -, hn, -, hw, -⟩ := hpre.own b (hbs b hbm)
    unfold NoWrap at hn; unfold Apart at hw
    revert h; range_omega
  · revert h; range_omega
  · revert h; range_omega

/-- `Com` through a callee freeing blocks of the slice, its stack below the call slot. -/
theorem com_eff (hpre : Core N B m) {d d2 : MachineData} {bs : List (BitVec 64 × Nat)} (hbs : ∀ b ∈ bs, b ∈ B m)
    (hc : Com N m d)
    (hs : SameOutside d.dmem d2.dmem
      (fun q => (∃ b ∈ bs, InRange b.1 b.2 q) ∨ InRange base size q ∨ InRange (W m) stack q))
    (hcs : ∀ q, calleeSaved q = true → reg d2 q = reg d q) : Com N m d2 := by
  obtain ⟨hFn, hW, hr, hK⟩ := nums hpre
  have hsp := hpre.sp; have t0 := hpre.tNw
  unfold NoWrap at t0
  refine ⟨(hcs _ rfl).trans hc.r14, (hcs _ rfl).trans hc.rbx, fun q hq' => ?_, fun j hj => ?_, fun j hj => ?_⟩
  · obtain ⟨h1, h2⟩ := saves_off q hq'
    have ha : (F m + BitVec.ofNat 64 q.2).toNat = (F m).toNat + q.2 := toNat_add_ofNat _ _ (by omega)
    rw [hs.word fun j hj => notIn_top hpre hbs (by rw [ha]; omega) (by rw [ha]; omega) hj]
    exact hc.sv q hq'
  · rw [hs _ (notIn_top hpre hbs (by omega) (by omega) hj)]; exact hc.ret j hj
  · rw [hs _ (notIn_apart hpre.tNw (fun b hb => ⟨(hpre.own b (hbs b hb)).2.2.2.1,
      (hpre.own b (hbs b hb)).2.2.2.2.2.2.symm⟩) hpre.tG (hpre.wNw.mono (by omega))
      (hpre.tW.mono (Nat.le_refl _) (by omega)) hj)]
    exact hc.elems j hj

/-- **`free` on the next block**: the point after the call, the block freed. -/
theorem free_step [Host] (hfree : Spec (Labels.label "free") FreePre FreePost) (hpre : Core N B m) {d : MachineData}
    {L r : List (BitVec 64 × Nat)} {b : BitVec 64 × Nat} (hL : B m = L ++ b :: r) (hc : Com N m d)
    (he : Eff m d L (W m) K) (hrsp : rspOf d = F m) (hrdi : reg d .rdi = b.1) (hdf : d.df = false)
    {env : Env} {k j : Nat} {st : MachineState} (hst : st.data = d) (hpc : Stop.Ok env k st (.call "free" j))
    {Q : MachineState → Prop}
    (cont : ∀ st', st'.pc = Host.addrOf (k + j) → (∀ q, calleeSaved q = true → reg st'.data q = reg d q) →
      Pt N B m st'.data (L ++ [b]) → Eventually (step1 Host.exe) Q st') :
    Eventually (step1 Host.exe) Q st := by
  subst hst
  obtain ⟨hFn, hW, hr, hK⟩ := nums hpre
  have hsp := hpre.sp
  have hbm : b ∈ B m := by rw [hL]; exact List.mem_append_right _ (List.mem_cons_self ..)
  obtain ⟨h0, -, -, hn, hg, hwb, -⟩ := hpre.own b hbm
  obtain ⟨hl, hmp, -⟩ := own_later hpre hL he (List.mem_cons_self ..)
  have hwin : win st.data = W m := by unfold win; rw [hrsp, F_eq hpre, BitVec.add_sub_cancel]
  have hwm := wmap hpre hL he
  have hpreF : FreePre st.data := by
    refine ⟨⟨by rw [hrsp, hFn]; omega, ?_, ?_, ?_, hdf⟩, .inr ⟨b.2, ?_⟩⟩
    · rw [hwin]; exact hwm.mono (by omega)
    · rw [hwin]; exact hpre.wNw.mono (by omega)
    · rw [hwin]; exact hpre.wG.mono (by omega) (Nat.le_refl _)
    · unfold Owned; rw [hrdi, hwin]; exact ⟨hl, hmp, hn, hg, hwb.mono (Nat.le_refl _) (by omega)⟩
  refine call_leaf hpc hfree hpreF fun st2 hpc2 hsp2 hq => ?_
  have hl' : live st.data.dmem (reg st.data .rdi) = some b.2 := by rw [hrdi]; exact hl
  have h0' : reg st.data .rdi ≠ 0 := by rw [hrdi]; exact h0
  have hcs := (hq.2 _ hl' h0').2.2.2.2.1
  have hef := Eff.ofFree hq hl' h0'
  rw [hwin, hrdi] at hef
  have hef' : Eff st.data st2.data [b] (W m) stack := hef
  refine cont st2 hpc2 hcs ⟨by rw [hsp2, hrsp], com_eff hpre (bs := [b]) (fun b' hb' => by
    rw [List.mem_singleton] at hb'; subst hb'; exact hbm) hc hef'.2.2.1 hcs, ⟨r, by simp [hL]⟩,
    eff_snoc hpre hL he hef'⟩

end

end

end X86.Pilot.DropSeq
