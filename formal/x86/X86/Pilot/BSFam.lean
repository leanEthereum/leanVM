module

public import X86.Pilot.BSNz38
public import X86.Pilot.BSNzFree
public import X86.Pilot.BSNzAlloc
public import X86.Pilot.DispatchView

/-!
# `deferred::bytecode_sums`' dispatch: the task family

`bytecode_sums` calls `dispatch(blocks, New_call_15, &closure)` (`combine_rows`' `fold_reduce`, the closure at
`B + 16`); block `b`'s task stores its accumulator of 1024 slots in a fresh block (`NC15Model`). The family (`famB`,
over the entry `m`, the weights' block `w` and the slots' block `bb`): stack `stack + 304`, inputs the frame's bytes 16
to 184, the weights and the live rows (`roB`), range `s..e`'s outputs its slots of 24 bytes in `bb`, its result
`NC15Model.Post`. `AtC`: what `bytecode_sums` knows at the call. `Same15`: the values the task reads, from its entry.
-/

namespace X86.Pilot.BS

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.DispatchKit X86.Pilot.DispatchAlloc
open X86.End (stackWin)

@[expose] public section

theorem bo (B : BitVec 64) (x y : Nat) : B + BitVec.ofNat 64 x + BitVec.ofNat 64 y = B + BitVec.ofNat 64 (x + y) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

theorem add0 (x : BitVec 64) : x + BitVec.ofNat 64 0 = x := by simp

/-- Ranges apart share no byte. -/
theorem not_both {a b p : BitVec 64} {n k : Nat} (h : Apart a n b k) (ha : NoWrap a n) (hb : NoWrap b k)
    (h1 : InRange a n p) (h2 : InRange b k p) : False := by
  rw [inRange_iff ha] at h1
  rw [inRange_iff hb] at h2
  unfold Apart at h
  omega

/-- The live rows' bytes. -/
def rN (m : MachineData) : Nat := 8 * (13312 * ps m)

/-- The closure the walk writes at 16: `&width` (at 96), `&n` (88), `&blocks` (104), the fold closure (112), `bb`. -/
def cl88 (m : MachineData) (bb : BitVec 64) : List (Nat × BitVec 64) :=
  [(16, B m + BitVec.ofNat 64 96), (24, B m + BitVec.ofNat 64 88), (32, B m + BitVec.ofNat 64 104),
    (40, B m + BitVec.ofNat 64 112), (48, bb)]

variable [AllocModel]

/-- **What the tasks read**: the frame's bytes 16 to 184, the weights, the live rows. -/
def roB (m : MachineData) (w : BitVec 64) (p : BitVec 64) : Prop :=
  InRange (B m + BitVec.ofNat 64 16) 168 p ∨ InRange w (16 * nW m) p ∨ InRange (rowsP m) (rN m) p

/-- **The task family.** -/
def famB (m : MachineData) (w bb : BitVec 64) : Family where
  S := stack + 304
  ro := fun _ => roB m w
  out := fun _ s e p => e ≤ nB m ∧ InRange (bb + BitVec.ofNat 64 (24 * s)) (24 * (e - s)) p
  post := fun _ _ _ m1 m1' => NC15Model.Post m1 m1'

variable [XHostV]

/-- **What `bytecode_sums` knows at the call**, RSP at `B + 8`. -/
structure AtC (D : Nat) (m : MachineData) (w bb : BitVec 64) (d : MachineData) : Prop where
  cf : CallFrame m (B m) (ws m) d
  fr : SameOutside m.dmem d.dmem
    (fun q => InRange (W D m) (Kw D + 224) q ∨ InRange base size q ∨ m.dmem.get? q = none)
  lv : ∀ q, (m.dmem.get? q).isSome → live d.dmem q = live m.dmem q
  out : word d.dmem (B m + BitVec.ofNat 64 80) = outOf m
  nz : ¬AllZero m
  wts : Wts m w d.dmem
  clo : WordsAt d.dmem (B m) (cloW m w)
  cl : WordsAt d.dmem (B m) (cl88 m bb)
  bk : NBlk m bb (24 * nB m) d.dmem
  ap : Apart bb (24 * nB m) w (16 * nW m)
  rsp : rspOf d = B m + BitVec.ofNat 64 8
  rdi : reg d .rdi = BitVec.ofNat 64 (nB m)
  rdx : reg d .rdx = B m + BitVec.ofNat 64 16

section
variable {D : Nat} {m d : MachineData} {w bb : BitVec 64}

omit [XHostV] [AllocModel] in
theorem nB_le (m : MachineData) : nB m ≤ 128 := by unfold nB; omega

theorem rows_nat (hpre : Pre D m) :
    (rowsP m).toNat = (tP m).toNat + 8 * (3072 * ps m) ∧ (tP m).toNat + 8 * (3072 * ps m) + rN m ≤
      (tP m).toNat + 8 * tN m := by
  have hn := hpre.tNw
  unfold NoWrap at hn
  have h1 : 16384 * ps m ≤ tN m := by unfold ps; omega
  refine ⟨toNat_add_ofNat _ _ (by omega), by unfold rN; omega⟩

/-- The live rows: mapped at the entry, not wrapping, apart from the registry. -/
theorem rows_ok (hpre : Pre D m) :
    Mapped m.dmem (rowsP m) (rN m) ∧ NoWrap (rowsP m) (rN m) ∧ Apart (rowsP m) (rN m) base size := by
  obtain ⟨e1, e2⟩ := rows_nat hpre
  obtain ⟨hm, hn⟩ := part_ok hpre.tMap hpre.tNw (Kept.refl _) (b := rowsP m) (n := rN m) (by omega) (by omega)
  have hg := hpre.tG
  unfold Apart at hg ⊢
  refine ⟨hm, hn, ?_⟩
  rw [e1]
  omega_only [hg, e2]

/-- The frame's bytes `o..o + n`: mapped, not wrapping, apart from the registry. -/
theorem frame_ok (hpre : Pre D m) (hk : Kept m.dmem d.dmem) {o n : Nat} (h : o + n ≤ 240) (hn0 : 0 < n) :
    Mapped d.dmem (B m + BitVec.ofNat 64 o) n ∧ NoWrap (B m + BitVec.ofNat 64 o) n ∧
      Apart (B m + BitVec.ofNat 64 o) n base size := by
  obtain ⟨hBm, hBn, hBg⟩ := B_ok hpre
  have bn := hBn
  unfold NoWrap at bn
  have e : (B m + BitVec.ofNat 64 o).toNat = (B m).toNat + o := toNat_add_ofNat _ _ (by omega)
  obtain ⟨hm, hn⟩ := part_ok hBm hBn hk (b := B m + BitVec.ofNat 64 o) (n := n) (by omega) (by omega)
  unfold Apart at hBg ⊢
  rw [e]
  exact ⟨hm, hn, by omega_only [hBg, h]⟩

/-- **The inputs are outside the slots' block.** -/
theorem ro_out (hpre : Pre D m) (hA : AtC D m w bb d) {p : BitVec 64} (hp : roB m w p) :
    ¬InRange bb (24 * nB m) p := fun hq => by
  have pin : m.dmem.get? p = none := fresh_in hA.bk.fresh hq
  have mapped : ∀ {x : BitVec 64} {n : Nat}, Mapped m.dmem x n → InRange x n p → False := fun {x n} hm hx => by
    obtain ⟨i, hi, rfl⟩ := inRange_rep hx
    have := hm i hi
    rw [pin] at this
    exact absurd this (by decide)
  rcases hp with h | h | h
  · exact mapped (frame_ok hpre (Kept.refl _) (o := 16) (n := 168) (by decide) (by decide)).1 h
  · exact not_both hA.ap hA.bk.fresh.1 hA.wts.bk.fresh.1 hq h
  · exact mapped (rows_ok hpre).1 h

/-- The values the task reads, from its entry. -/
structure Same15 (m : MachineData) (w bb : BitVec 64) (s e : Nat) (m1 : MachineData) : Prop where
  qs : NC15Model.sOf m1 = s
  qe : NC15Model.eOf m1 = e
  qcl : NC15Model.clOf m1 = B m + BitVec.ofNat 64 16
  qc0 : NC15Model.cw m1 0 = B m + BitVec.ofNat 64 96
  qc8 : NC15Model.cw m1 8 = B m + BitVec.ofNat 64 88
  qc16 : NC15Model.cw m1 16 = B m + BitVec.ofNat 64 104
  qfc : NC15Model.fc m1 = B m + BitVec.ofNat 64 112
  qout : NC15Model.outP m1 = bb
  qwAP : NC15Model.wAP m1 = B m + BitVec.ofNat 64 176
  qwA : NC15Model.wA m1 = 1024
  qwAW : NC15Model.wAW m1 = BitVec.ofNat 64 1024
  qnW : NC15Model.nW m1 = BitVec.ofNat 64 (nW m)
  qbkW : NC15Model.bkW m1 = BitVec.ofNat 64 (nB m)
  qwP : NC15Model.wP m1 = w
  qwlen : NC15Model.wlen m1 = nW m
  qrP : NC15Model.rP m1 = rowsP m
  qrlen : NC15Model.rlen m1 = 13312 * ps m
  qwFP : NC15Model.wFP m1 = B m + BitVec.ofNat 64 176
  qwF : NC15Model.wF m1 = 1024

/-- The frame's words from 16 to 184 at the task's entry, as at the call. -/
theorem fw15 (hpre : Pre D m) (hA : AtC D m w bb d) {s e : Nat} {m1 : MachineData}
    (hti : TaskInA (famB m w bb) d s e m1) {o : Nat} (h1 : 16 ≤ o) (h2 : o + 8 ≤ 184) :
    word m1.dmem (B m + BitVec.ofNat 64 o) = word d.dmem (B m + BitVec.ofNat 64 o) := by
  obtain ⟨-, hnw, -⟩ := frame_ok hpre hA.cf.kept (o := 16) (n := 168) (by decide) (by decide)
  have := word_of_agree (o := o - 16) hnw (by omega) fun p hp => hti.toIn.shared p (.inl (.inl hp))
  rwa [bo, show 16 + (o - 16) = o by omega] at this

theorem same15 (hpre : Pre D m) (hA : AtC D m w bb d) {s e : Nat} {m1 : MachineData}
    (hti : TaskInA (famB m w bb) d s e m1) (hs : s < e) (he : e ≤ nB m) : Same15 m w bb s e m1 := by
  have hnb := nB_le m
  have hp := ps_lt hpre
  have wv : ∀ o v, (o, v) ∈ cloW m w ++ cl88 m bb → 16 ≤ o → o + 8 ≤ 184 →
      word m1.dmem (B m + BitVec.ofNat 64 o) = v := fun o v h h1 h2 => by
    rw [fw15 hpre hA hti h1 h2]
    rcases List.mem_append.mp h with h | h
    · exact hA.clo (o, v) h
    · exact hA.cl (o, v) h
  have hcl : NC15Model.clOf m1 = B m + BitVec.ofNat 64 16 := hti.toIn.data.trans hA.rdx
  have cw : ∀ o v, (16 + o, v) ∈ cloW m w ++ cl88 m bb → o + 8 ≤ 40 → NC15Model.cw m1 o = v :=
      fun o v h ho => by
    unfold NC15Model.cw
    rw [hcl, bo]
    exact wv _ v h (by omega) (by omega)
  have hc0 : NC15Model.cw m1 0 = B m + BitVec.ofNat 64 96 := cw 0 _ (by simp [cl88]) (by decide)
  have hc8 : NC15Model.cw m1 8 = B m + BitVec.ofNat 64 88 := cw 8 _ (by simp [cl88]) (by decide)
  have hc16 : NC15Model.cw m1 16 = B m + BitVec.ofNat 64 104 := cw 16 _ (by simp [cl88]) (by decide)
  have hfc : NC15Model.fc m1 = B m + BitVec.ofNat 64 112 := cw 24 _ (by simp [cl88]) (by decide)
  have fwv : ∀ o v, (112 + o, v) ∈ cloW m w ++ cl88 m bb → o + 8 ≤ 40 → NC15Model.fw m1 o = v :=
    fun o v h ho => by
      unfold NC15Model.fw
      rw [hfc, bo]
      exact wv _ v h (by omega) (by omega)
  have hwAP : NC15Model.wAP m1 = B m + BitVec.ofNat 64 176 := by
    unfold NC15Model.wAP; rw [hc0]; exact wv 96 _ (by simp [cloW]) (by decide) (by decide)
  have hwAW : NC15Model.wAW m1 = BitVec.ofNat 64 1024 := by
    unfold NC15Model.wAW; rw [hwAP]; exact wv 176 _ (by simp [cloW]) (by decide) (by decide)
  have hwFP : NC15Model.wFP m1 = B m + BitVec.ofNat 64 176 :=
    fwv 32 (B m + BitVec.ofNat 64 176) (by simp [cloW]) (by decide)
  have hwFW : NC15Model.wFW m1 = BitVec.ofNat 64 1024 := by
    unfold NC15Model.wFW; rw [hwFP]; exact wv 176 _ (by simp [cloW]) (by decide) (by decide)
  refine ⟨?_, ?_, hcl, hc0, hc8, hc16, hfc, cw 32 bb (by simp [cl88]) (by decide), hwAP,
    by unfold NC15Model.wA; rw [hwAW]; rfl, hwAW, ?_, ?_, fwv 0 w (by simp [cloW]) (by decide), ?_,
    fwv 16 (rowsP m) (by simp [cloW]) (by decide), ?_, hwFP, by unfold NC15Model.wF; rw [hwFW]; rfl⟩
  · unfold NC15Model.sOf
    rw [show m1.regs.get64 .rsi = BitVec.ofNat 64 s from hti.toIn.start, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by show _ < 2 ^ 64; omega)
  · unfold NC15Model.eOf
    rw [show m1.regs.get64 .rdx = BitVec.ofNat 64 e from hti.toIn.stop, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by show _ < 2 ^ 64; omega)
  · unfold NC15Model.nW; rw [hc8]; exact wv 88 _ (by simp [cloW]) (by decide) (by decide)
  · unfold NC15Model.bkW; rw [hc16]; exact wv 104 _ (by simp [cloW]) (by decide) (by decide)
  · unfold NC15Model.wlen
    rw [fwv 8 (BitVec.ofNat 64 (nW m)) (by simp [cloW]) (by decide), BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by show _ < 2 ^ 64; unfold nW; omega)
  · unfold NC15Model.rlen
    rw [fwv 24 (BitVec.ofNat 64 (13312 * ps m)) (by simp [cloW]) (by decide), BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by show _ < 2 ^ 64; omega)

end

end

end X86.Pilot.BS
