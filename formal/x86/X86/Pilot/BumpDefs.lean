module

public import X86.Pilot.BumpWrite
public import X86.Pilot.BumpWalks
public import X86.Pilot.ExecScalarsMemSpec
public import X86.Pilot.ExecAt

/-!
# `Mem::bump_access_counts`: the loop's invariant

`bump_access_counts(&mut self = RDI, cells = (RSI, RDX), out = RCX)`: for each cell `at(cell)`, its count to the
output slot, the count and `counts` bumped. `P`: `BumpPre` with named fields. `Inv k m i st`: at the loop head
(directive 13) before turn `i`: the registers, the frame's words (pushes and return address at `F m`, 64 bytes below
the return address), an effect on the `Mem` from the entry, its invariant, the model after `i` cells, the output's
first `i` slots. The window, the cells and the output miss the `Mem` (`notNearW`, `notNearC`, `notNearO`).
-/

namespace X86.Pilot.Bump

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.ExecPages X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsCongr X86.Pilot.ExecScalarsKeep
  X86.Pilot.ExecScalarsMemCall X86.Pilot.PutStore X86.Pilot.Put X86.Pilot.ExecScalarsMemSpec
  X86.Pilot.ExecScalarsCuts

@[expose] public section

def MOf (m : MachineData) : BitVec 64 := reg m .rdi
def pOf (m : MachineData) : BitVec 64 := reg m .rsi
def nOf (m : MachineData) : Nat := (reg m .rdx).toNat
def oOf (m : MachineData) : BitVec 64 := reg m .rcx

/-- The frame: the call slot, the pushes, 64 bytes below the return address. -/
def F (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 64
/-- The pushes and the return address. -/
def ws (m : MachineData) : List (Nat × BitVec 64) :=
  [(16, reg m .rbx), (24, reg m .r12), (32, reg m .r13), (40, reg m .r14), (48, reg m .r15), (56, reg m .rbp),
    (64, word m.dmem (rspOf m))]

variable [AllocModel]

/-- What the callee writes beyond the `Mem`: the window and the output. -/
def Xs (m : MachineData) (q : BitVec 64) : Prop := Win m q ∨ InRange (oOf m) (4 * nOf m) q

/-- The model after the first `i` cells. -/
def mdl (m : MachineData) (i : Nat) : List Nat × MemW := MemW.bump ((cellsOf m).take i) (memOf m.dmem (MOf m))

theorem eff_refl {d : DataMem} {M : BitVec 64} {X : BitVec 64 → Prop} (hi : MemInv d M) : Eff d d M X :=
  ⟨fun _ _ => rfl, fun _ hb _ hi' => .inl (inMem_of hi hb hi'), fun _ _ _ hq _ _ => hq, fun _ _ hs => hs⟩

omit [AllocModel] in
theorem wordN4_lt {d : DataMem} {a : BitVec 64} (hm : Mapped d a 4) : (wordN d a 4).toNat < 2 ^ 32 := by
  have h := loadInt_of_get? d a 4 (fun i => (d.get? (a + BitVec.ofNat 64 i)).getD 0) fun i hi => by
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (hm i hi)
    rw [hb]
    rfl
  unfold wordN
  rw [h, show List.range 4 = [0, 1, 2, 3] from rfl]
  have l0 := ((d.get? (a + BitVec.ofNat 64 0)).getD 0).toNat_lt
  have l1 := ((d.get? (a + BitVec.ofNat 64 1)).getD 0).toNat_lt
  have l2 := ((d.get? (a + BitVec.ofNat 64 2)).getD 0).toNat_lt
  have l3 := ((d.get? (a + BitVec.ofNat 64 3)).getD 0).toNat_lt
  simp only [List.map_cons, List.map_nil, ofBytes_natCast, Option.getD_some, BitVec.ofInt_natCast, Nat.ofBytes,
    List.foldr_cons, List.foldr_nil, BitVec.toNat_ofNat]
  omega

omit [AllocModel] in
theorem words_ext {d d' : DataMem} {B : BitVec 64} {ws : List (Nat × BitVec 64)} {X : BitVec 64 → Prop}
    (h : WordsAt d B ws) (he : Ext d d' X)
    (hX : ∀ p ∈ ws, ∀ j < 8, ¬X (B + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 j) ∧
      (d.get? (B + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 j)).isSome) : WordsAt d' B ws :=
  h.keep (X := fun q => X q ∨ d.get? q = none) (fun q hq => he q (fun h => hq (.inl h)) (by
    rcases e : d.get? q with _ | x
    · exact absurd (.inr e) hq
    · rfl)) fun p hp j hj h => h.elim (hX p hp j hj).1 fun e => by
      have := (hX p hp j hj).2; rw [e] at this; exact absurd this (by decide)

/-- Cell `i` of the input. -/
def cAt (m : MachineData) (i : Nat) : Nat := ExecScalarsDec.u32 m.dmem (at' (pOf m) (4 * i))

omit [AllocModel] in
theorem take_succ_cells {m : MachineData} {i : Nat} (hi : i < nOf m) :
    (cellsOf m).take (i + 1) = (cellsOf m).take i ++ [cAt m i] := by
  have e : (cellsOf m)[i]? = some (cAt m i) := by
    simp only [cellsOf, u32s, List.getElem?_map, List.getElem?_range (show i < (reg m .rdx).toNat from hi),
      Option.map_some]
    rfl
  rw [List.take_add_one, e]
  rfl

/-- `BumpPre`, its fields named. -/
structure P (m : MachineData) : Prop where
  mc : MemCallAt m (MOf m)
  n0 : 0 < nOf m
  n32 : nOf m < 2 ^ 32
  cM : Mapped m.dmem (pOf m) (4 * nOf m)
  cN : NoWrap (pOf m) (4 * nOf m)
  oM : Mapped m.dmem (oOf m) (4 * nOf m)
  oN : NoWrap (oOf m) (4 * nOf m)
  oH : Apart (oOf m) (4 * nOf m) (MOf m) 144
  oX : ∀ q, InRange (oOf m) (4 * nOf m) q → ¬InMem m.dmem (MOf m) q ∧ ¬Win m q ∧ ¬InRange base size q
  cH : Apart (pOf m) (4 * nOf m) (MOf m) 144
  cX : ∀ q, InRange (pOf m) (4 * nOf m) q → ¬InMem m.dmem (MOf m) q ∧ ¬Win m q ∧ ¬InRange base size q
  co : Apart (pOf m) (4 * nOf m) (oOf m) (4 * nOf m)

theorem P.of {m : MachineData} (h : BumpPre m) : P m :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2⟩

variable [XHostV]

/-- **At the loop head before turn `i`.** -/
structure Inv (k : Nat) (m : MachineData) (i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 13)
  lt : i < nOf m
  rsp : rspOf st.data = F m + BitVec.ofNat 64 8
  r12 : st.data.regs.get64 .r12 = MOf m
  r13 : st.data.regs.get64 .r13 = BitVec.ofNat 64 i
  r14 : st.data.regs.get64 .r14 = reg m .rdx
  r15 : st.data.regs.get64 .r15 = pOf m
  rbx : st.data.regs.get64 .rbx = oOf m
  words : WordsAt st.data.dmem (F m) (ws m)
  df : st.data.df = m.df
  eff : Eff m.dmem st.data.dmem (MOf m) (Xs m)
  inv : MemInv st.data.dmem (MOf m)
  hdr : HdrApart st.data.dmem (MOf m)
  dec : memOf st.data.dmem (MOf m) = (mdl m i).2
  out : u32s st.data.dmem (oOf m) i = (mdl m i).1

omit [XHostV]

/-! ## Numbers -/

omit [AllocModel] in
theorem cStk_eq : cStk = 4096 := rfl

variable {m : MachineData}

/-- The stack as numbers. -/
theorem geo (hp : P m) : (W (cStk - 8) m).toNat = (rspOf m).toNat - (stack + 4088) ∧
    (F m).toNat = (rspOf m).toNat - 64 ∧ stack + 4088 ≤ (rspOf m).toNat ∧ (rspOf m).toNat + 8 ≤ 2 ^ 64 := by
  have h := hp.mc.stk.sp
  have w := hp.mc.stk.wNw
  rw [cStk_eq] at h w ⊢
  unfold NoWrap at w
  obtain ⟨h1, -⟩ := hp.mc.stk.nat
  rw [cStk_eq] at h1
  exact ⟨h1, toNat_below (by omega), h, by omega⟩

theorem win_iff (hp : P m) {q : BitVec 64} :
    Win m q ↔ (rspOf m).toNat - (stack + 4088) ≤ q.toNat ∧ q.toNat < (rspOf m).toNat + 8 := by
  obtain ⟨g1, -, g3, g4⟩ := geo hp
  unfold Win
  rw [X86.Sym.inRange_iff (by rw [g1, cStk_eq]; omega_only [g3, g4]), g1, cStk_eq]
  omega_only [g3, g4]

/-- A range inside the window. -/
theorem win_of (hp : P m) {a : BitVec 64} {k i : Nat} (h1 : (rspOf m).toNat - (stack + 4088) ≤ a.toNat)
    (h2 : a.toNat + k ≤ (rspOf m).toNat + 8) (hi : i < k) : Win m (a + BitVec.ofNat 64 i) := by
  have g4 := (geo hp).2.2.2
  rw [win_iff hp, X86.Sym.toNat_add_ofNat _ _ (by omega_only [h2, g4, hi])]
  omega_only [h1, h2, hi]

theorem win_map (hp : P m) {q : BitVec 64} (h : Win m q) : (m.dmem.get? q).isSome := by
  obtain ⟨hk, he⟩ := inRange_eq h
  rw [← he]
  exact hp.mc.stk.wMap _ (by rw [cStk_eq] at hk ⊢; omega)

theorem win_nw (hp : P m) : NoWrap (W (cStk - 8) m) (stack + cStk) :=
  hp.mc.stk.wNw.mono (by rw [cStk_eq]; omega)

theorem win_g (hp : P m) : Apart (W (cStk - 8) m) (stack + cStk) base size :=
  hp.mc.stk.wG.mono (by rw [cStk_eq]; omega) (Nat.le_refl _)

/-! ## Missing the `Mem` -/

theorem win_notMem (hp : P m) {q : BitVec 64} (h : Win m q) : ¬InMem m.dmem (MOf m) q := by
  rintro ⟨b, hb, hin⟩
  have hb0 : b.2 ≠ 0 := fun h0 => by unfold InRange at hin; omega
  exact inRange_both (hp.mc.win b hb hb0) (hp.mc.inv.own b hb hb0).2 (win_nw hp) hin h

variable {d : DataMem}

/-- A byte data memory at the entry and missing the entry's `Mem` misses the current one. -/
theorem notNear_of (he : Eff m.dmem d (MOf m) (Xs m)) {q : BitVec 64}
    (h1 : ¬InRange (MOf m) 144 q) (h2 : ¬InMem m.dmem (MOf m) q) (h3 : ¬InRange base size q)
    (h4 : (m.dmem.get? q).isSome) : ¬Near d (MOf m) q := by
  rintro (h | h | h)
  · exact h1 h
  · rcases he.inMem h with h | h
    · exact h2 h
    · rw [h] at h4; exact absurd h4 (by decide)
  · exact h3 h

theorem notNearW (hp : P m) (he : Eff m.dmem d (MOf m) (Xs m)) {q : BitVec 64} (h : Win m q) :
    ¬Near d (MOf m) q :=
  notNear_of he (fun h' => inRange_both hp.mc.hW hp.mc.hNw (win_nw hp) h' h) (win_notMem hp h)
    (fun h' => inRange_both (apart_symm (win_g hp)) base_nw (win_nw hp) h' h) (win_map hp h)

theorem notNearO (hp : P m) (he : Eff m.dmem d (MOf m) (Xs m)) {q : BitVec 64}
    (h : InRange (oOf m) (4 * nOf m) q) : ¬Near d (MOf m) q :=
  notNear_of he (fun h' => inRange_both hp.oH hp.oN hp.mc.hNw h h') (hp.oX q h).1 (hp.oX q h).2.2
    (by obtain ⟨hk, he⟩ := inRange_eq h; rw [← he]; exact hp.oM _ hk)

theorem notNearC (hp : P m) (he : Eff m.dmem d (MOf m) (Xs m)) {q : BitVec 64}
    (h : InRange (pOf m) (4 * nOf m) q) : ¬Near d (MOf m) q :=
  notNear_of he (fun h' => inRange_both hp.cH hp.cN hp.mc.hNw h h') (hp.cX q h).1 (hp.cX q h).2.2
    (by obtain ⟨hk, he⟩ := inRange_eq h; rw [← he]; exact hp.cM _ hk)

/-- A block of the current `Mem` is apart from a range data memory at the entry and missing the entry's `Mem`. -/
theorem blk_apart (he : Eff m.dmem d (MOf m) (Xs m)) (hi : MemInv d (MOf m)) {b : BitVec 64 × Nat}
    (hb : b ∈ memBlocks d (MOf m)) (h0 : b.2 ≠ 0) {a : BitVec 64} {k : Nat} (hk : 0 < k) (ham : Mapped m.dmem a k)
    (han : NoWrap a k) (hout : ∀ i < k, ¬InMem m.dmem (MOf m) (a + BitVec.ofNat 64 i)) : Apart b.1 b.2 a k :=
  newB_apart he.new hi hb h0 hk ham han fun q hq hr => by
    obtain ⟨hj, e⟩ := inRange_eq hr
    exact hout _ hj (by rw [e]; exact hq)

/-- A range inside the window: data memory now, not wrapping. -/
theorem win_mapped (hp : P m) (he : Eff m.dmem d (MOf m) (Xs m)) {a : BitVec 64} {k : Nat}
    (h1 : (rspOf m).toNat - (stack + 4088) ≤ a.toNat) (h2 : a.toNat + k ≤ (rspOf m).toNat + 8) :
    Mapped d a k ∧ NoWrap a k := by
  have g4 := (geo hp).2.2.2
  exact ⟨fun j hj => he.kept _ (win_notMem hp (win_of hp h1 h2 hj)) (win_map hp (win_of hp h1 h2 hj)),
    by unfold NoWrap; omega_only [h2, g4]⟩

omit [AllocModel] in
theorem slot_in {p : BitVec 64} {n i j : Nat} (hn : NoWrap p (4 * n)) (hi : i < n) (hj : j < 4) :
    InRange p (4 * n) (p + BitVec.ofNat 64 (4 * i) + BitVec.ofNat 64 j) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact inRange_self hn (by omega)

omit [AllocModel] in
theorem slot_nw {p : BitVec 64} {n i : Nat} (hn : NoWrap p (4 * n)) (hi : i < n) :
    NoWrap (p + BitVec.ofNat 64 (4 * i)) 4 := hn.shift (by omega) (by decide)

/-- The cells are as at the entry. -/
theorem agreeC (hp : P m) (he : Eff m.dmem d (MOf m) (Xs m)) {i : Nat} (hi : i < nOf m) :
    Agree m.dmem d (pOf m + BitVec.ofNat 64 (4 * i)) 4 := fun j hj => he.same _ fun h => by
  have hin := slot_in hp.cN hi hj
  rcases h with h | h | h | h | h
  · exact inRange_both hp.cH hp.cN hp.mc.hNw hin h
  · exact (hp.cX _ hin).1 h
  · rcases h with h | h
    · exact (hp.cX _ hin).2.1 h
    · exact inRange_both hp.co hp.cN hp.oN hin h
  · have := hp.cM (4 * i + j) (by omega)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, h] at *
    exact absurd this (by decide)
  · exact (hp.cX _ hin).2.2 h

/-- Data memory at the entry missing its `Mem` is data memory now. -/
theorem kept_of (he : Eff m.dmem d (MOf m) (Xs m)) {a : BitVec 64} {k : Nat} (ham : Mapped m.dmem a k)
    (hout : ∀ i < k, ¬InMem m.dmem (MOf m) (a + BitVec.ofNat 64 i)) : Mapped d a k :=
  fun i hi => he.kept _ (hout i hi) (ham i hi)

end

end X86.Pilot.Bump
