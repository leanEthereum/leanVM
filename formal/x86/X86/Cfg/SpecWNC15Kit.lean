module

public import X86.Cfg.SpecWFromElemZ
public import X86.Cfg.SpecWBlock
public import X86.Pilot.NC15Spec
public import X86.Cfg.Tac2

/-!
# `combine_rows`' fold block task, every step's writes confined: the window and the covers

`Wt m` is the Post's frame without the registry: the outputs of the range, the stack, the bytes not data memory at
the entry. Each walk writes the frame's words (`covG`), slot `t` of the block's vector (`covS`, `w74`) or output slot
`b` (`covO`, `w107`); each walk's writes by a fresh decision (`w*_w`), two-range ones read back by `cov2`.
-/

namespace X86.Pilot.NC15Model

open X86.Sym X86.Code.F.New_call_28e09140 X86.Pilot.NC15Walks X86.Alloc X86.AllocModel X86.Pilot.NC15Steps1

@[expose] public section

theorem w0_w : allWithin (run code jumps [25, 48, 74, 103, 107] 0 S0) [(0, 8, 232)] = true := by decide +kernel
theorem w25_w : allWithin (run code jumps [25, 48, 74, 103, 107] 25 S25) [(0, 8, 232)] = true := by decide +kernel
theorem w31_w : allWithin (run code jumps [25, 48, 74, 103, 107] 31 S31) [(0, 8, 232)] = true := by decide +kernel
theorem w38_w : allWithin (run code jumps [25, 48, 74, 103, 107] 38 S38) [(0, 8, 232)] = true := by decide +kernel
theorem w48_w : allWithin (run code jumps [25, 48, 74, 103, 107] 48 S48) [(0, 8, 232)] = true := by decide +kernel
theorem w74_w : allWithin (run code jumps [25, 48, 74, 103, 107] 74 S74) [(0, 8, 232), (2, 0, 32)] = true := by
  decide +kernel
theorem w103_w : allWithin (run code jumps [25, 48, 74, 103, 107] 103 S103) [(0, 8, 232)] = true := by
  decide +kernel
theorem w107_w : allWithin (run code jumps [25, 48, 74, 103, 107] 107 S107) [(0, 8, 232), (1, 0, 24)] = true := by
  decide +kernel

/-- Two ranges' writes, each region's cover. -/
theorem cov2 [XHostV] {env : Env} {o : Option (List Leaf)} {lv : List Leaf} (hw : o = some lv) {r lo hi lo' hi' : Nat}
    (h : allWithin o [(0, lo, hi), (r, lo', hi')] = true) {b0 b1 : BitVec 64} {sz0 sz1 : Nat}
    (hb0 : env.regions[0]? = some (b0, sz0)) (hb1 : env.regions[r]? = some (b1, sz1)) {W : BitVec 64 → Prop}
    (hW0 : ∀ a : BitVec 64, b0.toNat + lo ≤ a.toNat → a.toNat < b0.toNat + hi → W a)
    (hW1 : ∀ a : BitVec 64, b1.toNat + lo' ≤ a.toNat → a.toNat < b1.toNat + hi' → W a) :
    AllOf (fun lf => ∀ a, Written env lf.S a → W a) lv :=
  allWithin_cov hw h fun p hp b sz hb a h1 h2 => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · rw [hb0] at hb
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
      exact hW0 a h1 h2
    · rw [hb1] at hb
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
      exact hW1 a h1 h2

section
variable [AllocModel]

/-- What every step may write: the outputs of the range, the stack, the bytes not data memory at the entry. -/
def Wt (m : MachineData) (q : BitVec 64) : Prop :=
  InRange (outE m (sOf m)) (24 * (eOf m - sOf m)) q ∨ InRange (T m) (stack + 304) q ∨ m.dmem.get? q = none

omit [AllocModel] in
theorem none_back {d d' : DataMem} (hk : Kept d d') {q : BitVec 64} (h : d'.get? q = none) : d.get? q = none := by
  cases hd : d.get? q with
  | none => rfl
  | some v => have := hk q (by rw [hd]; rfl); rw [h] at this; exact absurd this (by decide)

/-- The frame's words below the return address: in the stack. -/
theorem covG {m : MachineData} (hpre : Pre m) (a : BitVec 64) (h1 : (G m).toNat + 8 ≤ a.toNat)
    (h2 : a.toNat < (G m).toNat + 232) : Wt m a := by
  obtain ⟨g1, g2, g3, g4⟩ := gp hpre
  have k0 := hpre.kNw
  unfold NoWrap at k0
  exact .inr (.inl (inRange_of_nat (n := stack + 304) (by omega_only [k0]) (by omega_only [g2, h1])
    (by omega_only [g1, g2, h2])))

/-- The stack from `T m`. -/
theorem covT {m : MachineData} {n : Nat} (hn : n ≤ stack + 304) {a : BitVec 64} (h : InRange (T m) n a) : Wt m a :=
  .inr (.inl (h.mono hn))

/-- Bytes `[32 t, 32 t + 32)` of a block allocated since the entry. -/
theorem covS {m : MachineData} {d : DataMem} {p : BitVec 64} (hB : Blk m d p (32 * wA m)) {t : Nat} (ht : t < wA m)
    (a : BitVec 64) (h1 : (p + BitVec.ofNat 64 (32 * t)).toNat + 0 ≤ a.toNat)
    (h2 : a.toNat < (p + BitVec.ofNat 64 (32 * t)).toNat + 32) : Wt m a := by
  have hnw := hB.nw
  unfold NoWrap at hnw
  have e : (p + BitVec.ofNat 64 (32 * t)).toNat = p.toNat + 32 * t := toNat_add_ofNat _ _ (by omega_only [hnw, ht])
  have hq := hB.fresh ((a - p).toNat) (inRange_of_nat hnw (by omega_only [e, h1]) (by omega_only [e, h2, ht]))
  rw [off_eq] at hq
  exact .inr (.inr hq)

/-- Output slot `b` of the range. -/
theorem covO {m : MachineData} (hpre : Pre m) {b : Nat} (hs : sOf m ≤ b) (hb : b < eOf m) (a : BitVec 64)
    (h1 : (outE m b).toNat + 0 ≤ a.toNat) (h2 : a.toNat < (outE m b).toNat + 24) : Wt m a := by
  have o0 := hpre.oNw
  unfold NoWrap at o0
  have e := out_nat hpre hs hb (o := 0) (by decide)
  rw [BitVec.add_zero] at e
  have hie : 24 * (b - sOf m) + 24 ≤ 24 * (eOf m - sOf m) := by omega
  exact .inl (inRange_of_nat o0 (by omega_only [e, h1]) (by omega_only [e, h2, hie]))

/-- `from_elem`'s window at the block's head: its `out` (the frame's vector at 88), its stack (from `T m`), bytes not
data memory at the call (nor at the entry). -/
theorem feWin {m : MachineData} (hpre : Pre m) {d : MachineData} (hkm : Kept m.dmem d.dmem)
    (hout : FromElemZ.outOf d = G m + BitVec.ofNat 64 88) (hwr : RustAllocKit.WR 48 d = T m) {q : BitVec 64}
    (hq : FromElemZ.Wt d q) : Wt m q := by
  obtain ⟨g1, g2, g3, g4⟩ := gp hpre
  rcases hq with hq | hq | hq
  · rw [hout, inRange_iff (by rw [toNat_add_ofNat _ _ (by omega_only [g4])]; omega_only [g4]),
      toNat_add_ofNat _ _ (by omega_only [g4])] at hq
    exact covG hpre q (by omega_only [hq]) (by omega_only [hq])
  · rw [hwr] at hq
    exact covT (by omega) hq
  · exact .inr (.inr (none_back hkm hq))

end

end

end X86.Pilot.NC15Model
