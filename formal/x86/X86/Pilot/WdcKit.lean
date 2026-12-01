module

public import X86.Pilot.WdcModel
public import X86.Pilot.PushKit
public meta import Lean.Elab.Tactic

/-!
# `derive_config`: the stack's geometry, the allocator calls' preconditions, a block through `grow_one`
-/

namespace X86.Pilot.WdcKit

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.GrowKit X86.Cfg X86.Pilot.WdcModel
open X86.Pilot.PushKit (VecAt apart_of_out moved_apart word_shift)

@[expose] public section

/-- `omega_only` that fails on a goal it cannot prove (`omega_only`'s `all_goals omega` admits it with an error when
error recovery is on; `first` turns recovery off). -/
macro "omega_x" " [" ts:term,* "]" : tactic => `(tactic| first | (omega_only [$ts,*]) | fail "omega_x")

/-- `leaf_only` over `omega_x`. -/
macro "leaf_x " h:term:max " [" ts:Lean.Parser.Tactic.simpLemma,* "]" " [" fs:term,* "]" : tactic => `(tactic| (
  have hc' := $h
  simp -failIfUnchanged only [CondsOk, AllOf, SBool.eval, Sym.eval, eqN, ultN, andZ, rsp_fold, and_true, $ts,*] at hc'
  all_goals simp +zetaDelta -failIfUnchanged only [Env.ofMachine_regs, rsp_fold, $ts,*] at hc'
  all_goals simp -failIfUnchanged (disch := omega_x [$fs,*]) only [addN, mulN, subN] at hc'
  all_goals simp -failIfUnchanged only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.ult, Bool.and_eq_true,
    Bool.or_eq_true, Bool.not_eq_true', Bool.not_eq_false', beq_iff_eq, beq_eq_false_iff_ne, decide_eq_true_eq,
    decide_eq_false_iff_not, ne_eq, BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_mul,
    Width.bits, Nat.reducePow, ← BitVec.toNat_inj] at hc'
  all_goals simp -failIfUnchanged (disch := omega_x [$fs,*]) only [Nat.mod_eq_of_lt] at hc'
  all_goals omega_x [hc', $fs,*]))

/-- `walk_keep hp w hwf hpc hm (stops [s₁, …])? as st hm hc hpc`: `walk_open` without refuting leaves (its `leaf_only`
under `all_goals` admits a leaf it cannot refute, with an error). -/
syntax "walk_keep " term:max term:max term:max term:max term:max (&" stops " "[" Lean.Parser.Tactic.simpLemma,* "]")?
  " as " ident ident ident ident : tactic

macro_rules
  | `(tactic| walk_keep $hp $w $hwf $hpc $hm $[stops [$ss,*]]? as $st $hm' $hc $hpc') => do
    let ss : Array (Lean.TSyntax `Lean.Parser.Tactic.simpLemma) := match ss with
      | some ss => ss.getElems
      | none => #[]
    `(tactic| (
      refine walk_then $hp $w $hwf ?_ $hpc $hm ?_
      · simp +zetaDelta -failIfUnchanged only [AllOf, Stop.RetOk, Env.ofMachine_ret, and_true, true_and, $ss,*]
        all_goals first | exact trivial | with_reducible rfl | rfl
      simp only [AllOf, and_true]
      repeat' apply And.intro
      all_goals
        intro $st:ident hl
        have $hm':ident := hl.1
        have $hc:ident := hl.2.1
        have $hpc':ident := hl.2.2
        clear hl
        dsimp -failIfUnchanged only at $hm':ident $hc:ident $hpc':ident
        simp -failIfUnchanged only [$ss,*] at $hpc':ident))

/-- A byte data memory at `d` is not one of bytes that were not. -/
theorem notIn_mapped {d : DataMem} {a y : BitVec 64} {n : Nat} (hm : Mapped d a n) (hy : d.get? y = none) :
    ¬InRange a n y := by
  intro h
  have e : a + BitVec.ofNat 64 (y - a).toNat = y := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
  have := hm _ h
  rw [e, hy] at this
  exact absurd this (by decide)

/-- A byte data memory at `d` is not in a range that is not. -/
theorem notIn_fresh {d : DataMem} {a y : BitVec 64} {n : Nat} (hf : ∀ i < n, d.get? (a + BitVec.ofNat 64 i) = none)
    (hy : (d.get? y).isSome) : ¬InRange a n y := by
  intro h
  have e : a + BitVec.ofNat 64 (y - a).toNat = y := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
  have := hf _ h
  rw [e] at this
  rw [this] at hy
  exact absurd hy (by decide)

theorem none_of_kept {d d' : DataMem} (hk : Kept d d') {q : BitVec 64} (h : d'.get? q = none) : d.get? q = none := by
  rcases hq : d.get? q with _ | x
  · rfl
  · have := hk q (by rw [hq]; rfl)
    rw [h] at this
    exact absurd this (by decide)

/-- A range data memory at `d` is apart from bytes that were not. -/
theorem apart_fresh {d : DataMem} {a p : BitVec 64} {n n' : Nat} (hm : Mapped d a n) (ha : NoWrap a n) (hn : 0 < n)
    (hn' : 0 < n') (hf : ∀ i < n', d.get? (p + BitVec.ofNat 64 i) = none) : Apart a n p n' :=
  apart_of_out ha hn hn' fun i hi => notIn_mapped hm (hf i hi)

theorem apart_symm {a b : BitVec 64} {n n' : Nat} (h : Apart a n b n') : Apart b n' a n := by
  unfold Apart at h ⊢; omega

section
variable [AllocModel] [XHostV]

theorem geo {m : MachineData} (hpre : Pre m) : (B m).toNat = (rspOf m).toNat - 200 ∧
    (W 408 m).toNat = (rspOf m).toNat - (stack + 408) ∧ stack + 408 ≤ (rspOf m).toNat ∧
    (rspOf m).toNat + 8 ≤ 2 ^ 64 ∧ (B m).toNat % 16 = 0 := by
  have hs := hpre.stk
  obtain ⟨hW, -⟩ := hs.nat
  have h0 := hs.sp
  have w0 := hs.wNw
  have hal := hpre.al
  unfold NoWrap at w0
  have hB : (B m).toNat = (rspOf m).toNat - 200 := by unfold B R; exact toNat_below (by omega)
  exact ⟨hB, hW, h0, by omega, by omega⟩

/-- A part of the stack window, data memory at the entry. -/
theorem win_part {m : MachineData} (hpre : Pre m) {b : BitVec 64} {n : Nat}
    (h1 : (rspOf m).toNat - (stack + 408) ≤ b.toNat) (h2 : b.toNat + n ≤ (rspOf m).toNat + 8) :
    Mapped m.dmem b n ∧ NoWrap b n ∧ Apart b n base size := by
  obtain ⟨-, hW, -, -, -⟩ := geo hpre
  have hs := hpre.stk
  have g := hs.wG
  have w0 := hs.wNw
  unfold NoWrap at w0
  unfold Apart at g
  obtain ⟨hm, hn⟩ := part_ok hs.wMap hs.wNw (Kept.refl _) (b := b) (n := n) (by omega) (by omega)
  exact ⟨hm, hn, by unfold Apart; omega⟩

/-- The frame (region 0). -/
theorem frame_ok {m : MachineData} (hpre : Pre m) :
    Mapped m.dmem (B m) 208 ∧ NoWrap (B m) 208 ∧ Apart (B m) 208 base size := by
  obtain ⟨hB, -, h0, -, -⟩ := geo hpre
  exact win_part hpre (by omega) (by omega)

/-- **The allocator's stack at a call** from the frame's base. -/
theorem baseAt {m d : MachineData} (hpre : Pre m) (hk : Kept m.dmem d.dmem) (hdf : d.df = m.df)
    (hsp : rspOf d = B m + BitVec.ofNat 64 8) : Base d := by
  obtain ⟨hB, hW, h0, h8, -⟩ := geo hpre
  have hd : (rspOf d).toNat = (rspOf m).toNat - 192 := by rw [hsp, toNat_add_ofNat _ _ (by omega)]; omega
  have hwin : (win d).toNat = (rspOf m).toNat - 192 - stack := by unfold win; rw [toNat_below (by omega), hd]
  obtain ⟨hm, hn, hg⟩ := win_part hpre (b := win d) (n := stack + 8) (by omega) (by omega)
  exact ⟨by omega, hm.of_kept hk, hn, hg, hdf.trans hpre.stk.df⟩

omit [XHostV] in
/-- A block's bytes miss every range data memory at the entry. -/
theorem blk_out {m : MachineData} {d : DataMem} {p : BitVec 64} {c : Nat} (hb : Blk m d p c) {a : BitVec 64}
    {n : Nat} (hm : Mapped m.dmem a n) (ha : NoWrap a n) (hn : 0 < n) (hc : 0 < c) : Apart p (c * 8) a n :=
  apart_symm (apart_fresh hm ha hn (by omega) hb.fr)

omit [XHostV] in
/-- A block through a change that keeps it and its registry entry. -/
theorem blk_keep {m : MachineData} {d d' : DataMem} {p : BitVec 64} {c : Nat} (hb : Blk m d p c) (hk : Kept d d')
    (hl : live d' p = live d p) : Blk m d' p c :=
  ⟨hb.nz, hl.trans hb.live, hb.map.of_kept hk, hb.nw, hb.ag, hb.fr⟩

/-- `free`'s precondition: a block, from the frame's base. -/
theorem freePre {m d : MachineData} (hpre : Pre m) (hk : Kept m.dmem d.dmem) (hdf : d.df = m.df)
    (hsp : rspOf d = B m + BitVec.ofNat 64 8) {p : BitVec 64} {c : Nat} (hb : Blk m d.dmem p c) (hc : 0 < c)
    (hdi : reg d .rdi = p) : FreePre d := by
  have hB := baseAt hpre hk hdf hsp
  obtain ⟨hB', hW, h0, h8, -⟩ := geo hpre
  have hd : (rspOf d).toNat = (rspOf m).toNat - 192 := by rw [hsp, toNat_add_ofNat _ _ (by omega)]; omega
  have hwin : (win d).toNat = (rspOf m).toNat - 192 - stack := by unfold win; rw [toNat_below (by omega), hd]
  obtain ⟨hm, hn, -⟩ := win_part hpre (b := win d) (n := stack + 8) (by omega) (by omega)
  refine ⟨hB, .inr ⟨c * 8, ?_⟩⟩
  rw [hdi]
  exact ⟨hb.live, hb.map, hb.nw, hb.ag, blk_out hb hm hn (by omega) hc⟩

/-- The vector header at `B + o` (`o` 16 or 48) as `PushKit`'s `VecAt`. -/
theorem vecOf {m d : MachineData} (hpre : Pre m) {o : Nat} (ho : o = 16 ∨ o = 48) {c L : Nat} {p : BitVec 64}
    (hc : word d.dmem (B m + BitVec.ofNat 64 o) = BitVec.ofNat 64 c)
    (hp : word d.dmem (B m + BitVec.ofNat 64 o + BitVec.ofNat 64 8) = p)
    (hl : word d.dmem (B m + BitVec.ofNat 64 o + BitVec.ofNat 64 16) = BitVec.ofNat 64 L) (hL : L ≤ c)
    (hb : Blk m d.dmem p c) (c1 : 1 ≤ c) (c16 : c ≤ 16) : VecAt d.dmem (B m + BitVec.ofNat 64 o) 8 := by
  obtain ⟨hB, -, h0, h8, -⟩ := geo hpre
  obtain ⟨hm, hn, -⟩ := win_part hpre (b := B m + BitVec.ofNat 64 o) (n := 24)
    (by rw [toNat_add_ofNat _ _ (by omega)]; omega) (by rw [toNat_add_ofNat _ _ (by omega)]; omega)
  have ec : PushKit.capAt d.dmem (B m + BitVec.ofNat 64 o) = c := by
    unfold PushKit.capAt; rw [hc, BitVec.toNat_ofNat]; omega
  have ep : PushKit.ptrAt d.dmem (B m + BitVec.ofNat 64 o) = p := hp
  have el : PushKit.lenAt d.dmem (B m + BitVec.ofNat 64 o) = L := by
    unfold PushKit.lenAt; rw [hl, BitVec.toNat_ofNat]; omega
  refine ⟨by rw [el, ec]; exact hL, by rw [ec]; omega, fun _ => ?_⟩
  rw [ec, ep]
  exact ⟨hb.nz, hb.live, hb.map, hb.nw, hb.ag, blk_out hb hm hn (by decide) (by omega)⟩

/-- **`grow_one`'s precondition** on the full header at `B + o`. -/
theorem growPreW {m d : MachineData} (hpre : Pre m) (hk : Kept m.dmem d.dmem) (hdf : d.df = m.df)
    (hsp : rspOf d = B m + BitVec.ofNat 64 8) {o : Nat} (ho : o = 16 ∨ o = 48) {c : Nat} {p : BitVec 64}
    (hv : reg d .rdi = B m + BitVec.ofNat 64 o) (hc : word d.dmem (B m + BitVec.ofNat 64 o) = BitVec.ofNat 64 c)
    (hp : word d.dmem (B m + BitVec.ofNat 64 o + BitVec.ofNat 64 8) = p)
    (hl : word d.dmem (B m + BitVec.ofNat 64 o + BitVec.ofNat 64 16) = BitVec.ofNat 64 c)
    (hb : Blk m d.dmem p c) (c1 : 1 ≤ c) (c16 : c ≤ 16) : GrowOne.PreNN 8 8 d := by
  obtain ⟨hB, hW, h0, h8, hal⟩ := geo hpre
  have hd : (rspOf d).toNat = (rspOf m).toNat - 192 := by rw [hsp, toNat_add_ofNat _ _ (by omega)]; omega
  have hgw : (GrowOne.W d).toNat = (rspOf m).toNat - (stack + 408) := by
    unfold GrowOne.W; rw [toNat_below (by omega), hd]; omega
  have hV := vecOf hpre ho hc hp hl (Nat.le_refl _) hb c1 c16
  obtain ⟨wm, wn, wg⟩ := win_part hpre (b := GrowOne.W d) (n := stack + 224) (by omega) (by omega)
  obtain ⟨vm, vn, vg⟩ := win_part hpre (b := B m + BitVec.ofNat 64 o) (n := 24)
    (by rw [toNat_add_ofNat _ _ (by omega)]; omega) (by rw [toNat_add_ofNat _ _ (by omega)]; omega)
  have ec : PushKit.capAt d.dmem (B m + BitVec.ofNat 64 o) = c := by
    unfold PushKit.capAt; rw [hc, BitVec.toNat_ofNat]; omega
  refine PushKit.growPre hv hV ?_ (by omega) (by omega) (wm.of_kept hk) wn wg (vm.of_kept hk) vn vg ?_ ?_
    (hdf.trans hpre.stk.df)
  · rw [ec]; unfold PushKit.ncap; simp only [show GrowAmortized.minNZ 8 = 4 from rfl]; omega
  · unfold Apart; rw [toNat_add_ofNat _ _ (by omega)]; omega
  · intro _
    rw [ec, show PushKit.ptrAt d.dmem (B m + BitVec.ofNat 64 o) = p from hp]
    exact blk_out hb wm wn (by omega) (by omega)

omit [XHostV] in
/-- **A block through `grow_one`**: the moved block `p2` and the other `q` blocks, apart; `q`'s bytes and the moved
contents kept; the frame since the entry kept. -/
theorem growBlk {m : MachineData} {d d' : DataMem} (hk : Kept m.dmem d) {p p2 q v Wg : BitVec 64} {c c2 c' : Nat}
    (hb : Blk m d p c) (hb' : Blk m d q c') (hap : Apart p (c * 8) q (c' * 8)) (hc : 0 < c) (hc' : 0 < c')
    (hc2 : 0 < c2) (hM : Moved d d' p (c * 8) p2 (c2 * 8) 8)
    (hS : ∀ x, ¬InRange p (c * 8) x → (d.get? x).isSome → (d'.get? x).isSome)
    (hX : SameOutside d d' fun x => InRange v 16 x ∨ InRange p (c * 8) x ∨ InRange p2 (c2 * 8) x ∨
      InRange base size x ∨ InRange Wg (stack + 216) x)
    (hvm : Mapped m.dmem v 16) (hwm : Mapped m.dmem Wg (stack + 216)) (hvW : ∀ x, InRange v 16 x → Wr m x)
    (hwW : ∀ x, InRange Wg (stack + 216) x → Wr m x) (hfr : SameOutside m.dmem d (Wr m)) :
    Blk m d' p2 c2 ∧ Blk m d' q c' ∧ Apart p2 (c2 * 8) q (c' * 8) ∧
      (∀ i < c' * 8, d'.get? (q + BitVec.ofNat 64 i) = d.get? (q + BitVec.ofNat 64 i)) ∧
      (∀ i < min (c * 8) (c2 * 8), d'.get? (p2 + BitVec.ofNat 64 i) = d.get? (p + BitVec.ofNat 64 i)) ∧
      SameOutside m.dmem d' (Wr m) ∧ Kept m.dmem d' := by
  have m0 := hM.1
  have mnw := hM.2.1
  have mmap := hM.2.2.1
  have mag := hM.2.2.2.1
  have mcp := hM.2.2.2.2.2.1
  have mfr := hM.2.2.2.2.2.2.1
  have mlive := hM.2.2.2.2.2.2.2.2.1
  have mlv := hM.2.2.2.2.2.2.2.2.2.2
  have hp0 : 0 < c * 8 := by omega
  have hq0 : 0 < c' * 8 := by omega
  have hp20 : 0 < c2 * 8 := by omega
  have hqout : ∀ i < c' * 8, ¬InRange p (c * 8) (q + BitVec.ofNat 64 i) := fun i hi =>
    not_inRange_of_apart (apart_symm hap) hb'.nw hb.nw hi
  have hqmap : ∀ i < c' * 8, (d.get? (q + BitVec.ofNat 64 i)).isSome := hb'.map
  have hqn2 : ∀ i < c' * 8, ¬InRange p2 (c2 * 8) (q + BitVec.ofNat 64 i) := fun i hi =>
    hM.not_new (hqmap i hi) (hqout i hi)
  have hfr2 : ∀ i < c2 * 8, m.dmem.get? (p2 + BitVec.ofNat 64 i) = none := by
    intro i hi
    by_cases hin : InRange p (c * 8) (p2 + BitVec.ofNat 64 i)
    · have e : p + BitVec.ofNat 64 (p2 + BitVec.ofNat 64 i - p).toNat = p2 + BitVec.ofNat 64 i := by
        rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
      rw [← e]
      exact hb.fr _ hin
    · exact none_of_kept hk (mfr i hi hin)
  have hap2 : Apart p2 (c2 * 8) q (c' * 8) := apart_of_out mnw hp20 hq0 hqn2
  have hq_ne : q ≠ p2 := by
    intro h
    have := hqn2 0 hq0
    rw [h, BitVec.add_zero] at this
    exact this ((inRange_iff mnw).mpr (by unfold NoWrap at mnw; omega))
  have hq_ne0 : q ≠ p := by
    intro h
    have := hqout 0 hq0
    rw [h, BitVec.add_zero] at this
    exact this ((inRange_iff hb.nw).mpr (by have := hb.nw; unfold NoWrap at this; omega))
  have hqk : ∀ i < c' * 8, d'.get? (q + BitVec.ofNat 64 i) = d.get? (q + BitVec.ofNat 64 i) := by
    intro i hi
    refine hX _ ?_
    rintro (h | h | h | h | h)
    · exact notIn_mapped hvm (hb'.fr i hi) h
    · exact hqout i hi h
    · exact hqn2 i hi h
    · exact not_inRange_of_apart hb'.ag hb'.nw base_nw hi h
    · exact notIn_mapped hwm (hb'.fr i hi) h
  have hKm : Kept m.dmem d' := fun x hx => by
    refine hS x ?_ (hk x hx)
    intro h
    have e : p + BitVec.ofNat 64 (x - p).toNat = x := by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
    have := hb.fr _ h
    rw [e] at this
    rw [this] at hx
    exact absurd hx (by decide)
  refine ⟨⟨m0, mlive, mmap, mnw, mag, hfr2⟩, ⟨hb'.nz, ?_, fun i hi => ?_, hb'.nw, hb'.ag, hb'.fr⟩, hap2, hqk,
    mcp, (hfr.trans hX).mono fun x hx => ?_, hKm⟩
  · rw [mlv q (fun _ => hq_ne0) hq_ne]; exact hb'.live
  · rw [hqk i hi]; exact hqmap i hi
  · rcases hx with hx | hx | hx | hx | hx | hx
    · exact hx
    · exact hvW x hx
    · refine .inr (.inr (.inr ?_))
      have e : p + BitVec.ofNat 64 (x - p).toNat = x := by
        rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
      rw [← e]; exact hb.fr _ hx
    · refine .inr (.inr (.inr ?_))
      have e : p2 + BitVec.ofNat 64 (x - p2).toNat = x := by
        rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
      rw [← e]; exact hfr2 _ hx
    · exact .inr (.inl hx)
    · exact hwW x hx

end

end

end X86.Pilot.WdcKit
