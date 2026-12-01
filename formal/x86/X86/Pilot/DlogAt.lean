module

public import X86.Pilot.DlogDefs

/-!
# `GPow::dlog`: the cut points

`At22` the baby steps' head at turn `j`, `At27` back from `get_or_insert`, `At46` the box in hand, `At54` the giant
steps' head at step `a` with `y`, `At60` back from `get`. `Mem22` is what the baby steps keep (the map at `H` the
model's `babyIt j`, its table new), `BoxMem` what the giant steps keep (the box `BabyOk`).
-/

namespace X86.Pilot.Dlog

/-- `reg_auto` on a goal stated with `reg`. -/
macro "rauto" " [" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (simp -failIfUnchanged only [reg]; reg_auto [$ts,*]))

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.GetOrInsert X86.Pilot.GPowX X86.Cfg

@[expose] public section

theorem nwOf {a : BitVec 64} {n : Nat} (h : a.toNat + n ≤ 2 ^ 64) : NoWrap a n := h

section
variable [AllocModel]

/-- What the baby steps keep at turn `j`. -/
structure Mem22 (m : MachineData) (j : Nat) (d : DataMem) : Prop where
  gl : Gl m d
  ok : MapOk d (H m)
  is : MapIs d (H m) (babyIt j)
  tN : mN d (H m) ≠ 0 → NewIn m.dmem (mP d (H m)) (24 * mN d (H m))
  box0 : boxOf m.dmem (selfOf m) = 0

/-- What the giant steps keep: the box `B`, `BabyOk`, apart from the window and `sret`, the old one or new. -/
structure BoxMem (m : MachineData) (B : BitVec 64) (d : DataMem) : Prop where
  gl : Gl m d
  bx : boxOf d (selfOf m) = B
  nz : B ≠ 0
  ok : BabyOk d B
  aw : Away d B (WD m) (stack + 296)
  ar : Away d B (retP m) 32
  old : boxOf m.dmem (selfOf m) ≠ 0 → B = boxOf m.dmem (selfOf m)
  new : boxOf m.dmem (selfOf m) = 0 → NewIn m.dmem B 40 ∧ NewIn m.dmem (mP d B) (24 * mN d B)

section
variable [XHostV]

/-- The baby steps' head, turn `j`. -/
structure At22 (k : Nat) (m : MachineData) (j : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 22)
  lt : j < nBaby
  rsp : rspOf st.data = F m + BitVec.ofNat 64 8
  r12 : reg st.data .r12 = H m
  rdx : reg st.data .rdx = BitVec.ofNat 64 j
  rbp : reg st.data .rbp = babyPow j
  r13 : reg st.data .r13 = selfOf m
  r14 : reg st.data .r14 = trunc32 (reg m .rcx)
  r15 : reg st.data .r15 = xOf m
  cf : CallFrame m (F m) (ws m) st.data
  mem : Mem22 m j st.data.dmem

/-- Back from `get_or_insert(g^j, j)`. -/
structure At27 (k : Nat) (m : MachineData) (j : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 27)
  lt : j < nBaby
  rsp : rspOf st.data = F m + BitVec.ofNat 64 8
  r12 : reg st.data .r12 = H m
  rbx : reg st.data .rbx = BitVec.ofNat 64 (j + 1)
  rbp : reg st.data .rbp = babyPow j
  r13 : reg st.data .r13 = selfOf m
  r14 : reg st.data .r14 = trunc32 (reg m .rcx)
  r15 : reg st.data .r15 = xOf m
  cf : CallFrame m (F m) (ws m) st.data
  mem : Mem22 m (j + 1) st.data.dmem

/-- The box in hand. -/
structure At46 (k : Nat) (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 46)
  rsp : rspOf st.data = F m + BitVec.ofNat 64 8
  r12 : reg st.data .r12 = boxOf st.data.dmem (selfOf m)
  r14 : reg st.data .r14 = trunc32 (reg m .rcx)
  r15 : reg st.data .r15 = xOf m
  cf : CallFrame m (F m) (ws m) st.data
  mem : BoxMem m (boxOf st.data.dmem (selfOf m)) st.data.dmem

/-- The giant steps' head, step `a` at `y`: the model's remaining steps give the result. -/
structure At54 (k : Nat) (m : MachineData) (B : BitVec 64) (a : Nat) (y : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 54)
  rsp : rspOf st.data = F m + BitVec.ofNat 64 8
  r12 : reg st.data .r12 = B
  r13 : reg st.data .r13 = mP st.data.dmem B
  rbp : reg st.data .rbp = BitVec.ofNat 64 (mN st.data.dmem B)
  rbx : reg st.data .rbx = BitVec.ofNat 64 a
  r14 : reg st.data .r14 = BitVec.ofNat 64 (shOf (nbOf m))
  r15 : reg st.data .r15 = y
  lt : a < 2 ^ shOf (nbOf m)
  md : gsM (2 ^ shOf (nbOf m) - a) a y = dlogM (xOf m) (nbOf m)
  cf : CallFrame m (F m) (ws m) st.data
  mem : BoxMem m B st.data.dmem

/-- Back from `get(y)`: the tag (1 if the baby map holds `y`) in RAX, the value in RDX. -/
structure At60 (k : Nat) (m : MachineData) (B : BitVec 64) (a : Nat) (y : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 60)
  rsp : rspOf st.data = F m + BitVec.ofNat 64 8
  r12 : reg st.data .r12 = B
  r13 : reg st.data .r13 = mP st.data.dmem B
  rbp : reg st.data .rbp = BitVec.ofNat 64 (mN st.data.dmem B)
  rbx : reg st.data .rbx = BitVec.ofNat 64 a
  r14 : reg st.data .r14 = BitVec.ofNat 64 (shOf (nbOf m))
  r15 : reg st.data .r15 = y
  lt : a < 2 ^ shOf (nbOf m)
  md : gsM (2 ^ shOf (nbOf m) - a) a y = dlogM (xOf m) (nbOf m)
  rax : reg st.data .rax = if (getM babyM y).isSome then 1 else 0
  rdx : ∀ v, getM babyM y = some v → reg st.data .rdx = v ∧ v.toNat < 2 ^ 32
  cf : CallFrame m (F m) (ws m) st.data
  mem : BoxMem m B st.data.dmem

theorem Pre.geo {m : MachineData} (hpre : Pre m) : Geo m := geo_of hpre.sp hpre.wNw

/-- A range of the window: data memory (through `Kept`), not wrapping. -/
theorem Pre.win {m : MachineData} (hpre : Pre m) {d : DataMem} (hk : Kept m.dmem d) {b : BitVec 64} {n : Nat}
    (h1 : (WD m).toNat ≤ b.toNat) (h2 : b.toNat + n ≤ (WD m).toNat + (stack + 296)) : Mapped d b n ∧ NoWrap b n :=
  part_ok hpre.wMap hpre.wNw hk h1 h2

theorem Pre.frame {m : MachineData} (hpre : Pre m) {d : DataMem} (hk : Kept m.dmem d) :
    Mapped d (F m) 104 ∧ NoWrap (F m) 104 := by
  have g := hpre.geo
  have := g.f
  have := g.w
  exact hpre.win hk (by omega) (by omega)

/-- The registry kept by a change inside the window. -/
theorem Pre.live {m : MachineData} (hpre : Pre m) {d d' : DataMem}
    (hf : SameOutside d d' (InRange (WD m) (stack + 288))) : live d' = live d :=
  AllocModel.live_congr fun i hi => hf _ fun hx => by
    have h' := (inRange_iff (hpre.wNw.mono (by omega))).mp hx
    exact not_inRange_of_apart hpre.wG.symm base_nw hpre.wNw hi ((inRange_iff hpre.wNw).mpr ⟨h'.1, by omega⟩)

/-- `Gl` through a change inside the window that keeps data memory. -/
theorem Gl.inWin {m : MachineData} (hpre : Pre m) {d d' : DataMem} (hg : Gl m d)
    (hf : SameOutside d d' (InRange (WD m) (stack + 288))) (hk : Kept d d') : Gl m d' :=
  hg.win hf hk fun q => by rw [hpre.live hf]

end

omit [AllocModel] in
/-- A byte in a range is one of its bytes. -/
theorem inRange_at {a q : BitVec 64} {n : Nat} (h : InRange a n q) :
    q = a + BitVec.ofNat 64 (q - a).toNat ∧ (q - a).toNat < n := by
  refine ⟨?_, h⟩
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]

/-- **A box kept** by a change missing it and its table, the table's registry entry kept. -/
theorem BabyOk.keep {d d' : DataMem} {B : BitVec 64} (hb : BabyOk d B) {X : BitVec 64 → Prop}
    (hf : SameOutside d d' X) (hX : ∀ i < 40, ¬X (B + BitVec.ofNat 64 i))
    (hT : ∀ i < 24 * mN d B, ¬X (mP d B + BitVec.ofNat 64 i))
    (hlv : mN d B ≠ 0 → live d' (mP d B) = live d (mP d B)) :
    BabyOk d' B ∧ mP d' B = mP d B ∧ mN d' B = mN d B := by
  have hX' : ∀ q, X q → ¬InRange B 32 q ∧ (mN d B ≠ 0 → ¬InRange (mP d B) (24 * mN d B) q) := fun q hq =>
    ⟨fun hx => by
      obtain ⟨e, hlt⟩ := inRange_at hx
      rw [e] at hq
      exact hX _ (by omega) hq,
    fun _ hx => by
      obtain ⟨e, hlt⟩ := inRange_at hx
      rw [e] at hq
      exact hT _ hlt hq⟩
  obtain ⟨hok, his, hP⟩ := hb.ok.keep hf hX' hlv
  have hN : mN d' B = mN d B := his.1
  refine ⟨⟨fun i hi => ?_, hb.nw, hb.bG, hok, his.of_st hb.is, by rw [hP, hN]; exact hb.tB, ?_⟩, hP, hN⟩
  · rw [hf _ (hX i hi)]
    exact hb.map i hi
  · rw [hf.word fun i hi => by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hX _ (by omega)]
    exact hb.giant

theorem BabyOk.nz {d : DataMem} {B : BitVec 64} (hb : BabyOk d B) : mN d B ≠ 0 := by
  have h1 := hb.is.1
  have h2 := babyM_ok.1
  omega

theorem BabyOk.tnw {d : DataMem} {B : BitVec 64} (hb : BabyOk d B) : NoWrap (mP d B) (24 * mN d B) :=
  (hb.ok.tbl hb.nz).2.1

end

end

end X86.Pilot.Dlog
