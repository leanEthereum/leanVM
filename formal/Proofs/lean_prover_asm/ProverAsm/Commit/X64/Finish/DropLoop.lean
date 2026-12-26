module

public import ProverAsm.Commit.X64.Finish.DropExit
public import Elf.X64.Sym.WalkCmd
import Elf.X64.Sym.Cfg.RtPost
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Commit.X64.Finish.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Commit.MerkleProgressProgress

/-!
# `drop_in_place::<Progress>`: the levels' counters

From `dA` (`da_step`): the return when there is no level, else the first level's entry (region 3)
at `dH`. At `dH` (`dh_step`): an empty level skipped, else `free` of its counters through R12 (the
slot's word `free`), to `dC`; at the last level, the tail call of `free` on the outer box. At `dC`
(`dc_step`): the next level, or the tail call.
-/

namespace ProverAsm.Commit.X64.Finish

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverX64V3Clmul.Commit.MerkleProgressProgress
open ProverAsm.Bus.X64.Coarsen (eq64 add64 sub64 df_leaf)

set_option Elab.async false

@[expose] public section

sym_walk wdA := run code (jumpTable code) dCuts dA.i dA.S

sym_walk wdH := run code (jumpTable code) dCuts dH.i dH.S

sym_walk wdC := run code (jumpTable code) dCuts dC.i dC.S

/-- At `dH`: `j` levels done, the entry of level `j` at ghost 19, the entries left at 21, the
outer box at 20. -/
def PdH [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (up : BitVec 64) (ups : List (BitVec 64))
    (cnt : Nat → Nat) (fp : BitVec 64) (n : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  d.df = false ∧ g 20 = up ∧ ∃ j < ups.length, g 19 = up + BitVec.ofNat 64 (16 * j) ∧
    (g 21).toNat = ups.length - j ∧
    ∃ σ, RtIn rt σ0 m0 (Xd ups cnt fp n) σ d ∧ LiveIn σ0 σ (freedL ups cnt fp n j)

/-- At `dC`: as `dH`, level `j`'s counters freed. -/
def PdC [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (up : BitVec 64) (ups : List (BitVec 64))
    (cnt : Nat → Nat) (fp : BitVec 64) (n : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  d.df = false ∧ g 20 = up ∧ ∃ j < ups.length, g 19 = up + BitVec.ofNat 64 (16 * j) ∧
    (g 21).toNat = ups.length - j ∧
    ∃ σ, RtIn rt σ0 m0 (Xd ups cnt fp n) σ d ∧ LiveIn σ0 σ (freedL ups cnt fp n (j + 1))

/-! ## Words and tests -/

theorem ofNat_eq0 {v : Nat} (hv : v < 2 ^ 64)
    (h : CmpOp.apply .eq .W64 (BitVec.ofNat 64 v) (BitVec.ofNat 64 0) = true) : v = 0 := by
  rw [eq64, beq_iff_eq] at h
  have := congrArg BitVec.toNat h
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv] at this
  simpa using this

theorem ofNat_ne0 {v : Nat}
    (h : CmpOp.apply .eq .W64 (BitVec.ofNat 64 v) (BitVec.ofNat 64 0) = false) : v ≠ 0 := by
  rintro rfl
  rw [eq64] at h
  exact absurd h (by decide)

theorem sub1_eq0 {x : BitVec 64}
    (h : CmpOp.apply .eq .W64 (BinOp.apply .sub .W64 x (BitVec.ofNat 64 1)) (BitVec.ofNat 64 0) = true) :
    x.toNat = 1 := by
  rw [eq64, sub64, beq_iff_eq] at h
  have := congrArg BitVec.toNat h
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this
  have := x.isLt
  omega

theorem sub1_ne0 {x : BitVec 64}
    (h : CmpOp.apply .eq .W64 (BinOp.apply .sub .W64 x (BitVec.ofNat 64 1)) (BitVec.ofNat 64 0) = false) :
    x.toNat ≠ 1 := by
  intro h1
  rw [eq64, sub64, beq_eq_false_iff_ne] at h
  exact h (BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega))

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {up fp : BitVec 64}
  {ups : List (BitVec 64)} {cnt : Nat → Nat} {n : Nat} {m0 : MachineData}

/-! ## The levels -/

/-- Level `j`'s counters are apart from the blocks freed before them. -/
theorem lvl_apart (hpre : DropPre rt S σ0 up ups cnt fp n m0) {j : Nat} (hj : j < ups.length)
    {f : BitVec 64 × Nat} (hf : f ∈ freedL ups cnt fp n j) : Apart (lvl ups cnt j).1 (lvl ups cnt j).2 f.1 f.2 := by
  have hpw := (dpre_regions hpre).2
  simp only [List.pairwise_cons, dropBlocks, innerBlocks, List.pairwise_append, levelBlocks,
    List.pairwise_map] at hpw
  obtain ⟨-, -, hl, -, hfp⟩ := hpw
  simp only [freedL, List.mem_cons, List.mem_map, List.mem_range] at hf
  rcases hf with rfl | ⟨i, hi, rfl⟩
  · exact hfp _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩) _ List.mem_cons_self
  · have := (List.pairwise_iff_getElem.mp hl) i j (by simp; omega) (by simp; omega) hi
    simp only [List.getElem_range] at this
    unfold Apart at this ⊢
    dsimp only [lvl] at this ⊢
    omega

omit [Host] in
/-- Level `j`'s counters, a block of `dropBlocks`. -/
theorem lvl_mem {j : Nat} (hj : j < ups.length) : lvl ups cnt j ∈ dropBlocks up ups cnt fp n := by
  simp only [dropBlocks, innerBlocks, levelBlocks, List.mem_cons, List.mem_append, List.mem_map,
    List.mem_range]
  exact .inr (.inl ⟨j, hj, rfl⟩)

omit [Host] in
/-- Level `j`'s counters, in what the function gives back before its tail call. -/
theorem lvl_x {j : Nat} (hj : j < ups.length) {a : BitVec 64}
    (h : InRange (lvl ups cnt j).1 (lvl ups cnt j).2 a) : Xd ups cnt fp n a := by
  refine ⟨lvl ups cnt j, ?_, h⟩
  simp only [innerBlocks, levelBlocks, List.mem_append, List.mem_map, List.mem_range]
  exact .inl ⟨j, hj, rfl⟩

/-- The bytes of level `j`'s entry in the outer box. -/
theorem entry_mine (hpre : DropPre rt S σ0 up ups cnt fp n m0) {j : Nat} (hj : j < ups.length)
    {i : Nat} (hi : i < 16) :
    MineF σ0 S m0 (Xd ups cnt fp n) (up + BitVec.ofNat 64 (16 * j) + BitVec.ofNat 64 i) := by
  rw [addr_add]; exact dmine_up hpre (by omega)

/-- The regions of `dH` and `dC`. -/
theorem dhc_regOk (hpre : DropPre rt S σ0 up ups cnt fp n m0) {c : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hrs : c.rs = [(17, 56), (5, 36), (18, 8), (19, 16)])
    (hl : c.S.labels.lookup (gotLabel "free") = some 2)
    (hA : AtR k m0 48 σ0 S (Xd ups cnt fp n) c P g st) {j : Nat} (hj : j < ups.length)
    (h19 : g 19 = up + BitVec.ofNat 64 (16 * j)) {d : MachineData} {r : Nat} {b : BitVec 64} {sz : Nat}
    (h : (c.envAt k g d).regions[r]? = some (b, sz)) : RegOk σ0 S m0 (Xd ups cnt fp n) 48 b sz := by
  have hr : (c.envAt k g d).regions = [(g 17, 56), (g 5, 36), (g 18, 8), (g 19, 16)] := by
    show c.rs.map (fun p => (g p.1, p.2)) = _
    rw [hrs]; rfl
  rw [hr] at h
  match r, h with
  | 0, h =>
    simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact .inl ⟨base17 hA, rfl⟩
  | 1, h =>
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
      Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have h5 : g 5 = reg m0 .rdi := hA.fixed.regs .rdi
    exact .inr fun i hi => h5 ▸ dmine_q hpre hi
  | 2, h =>
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
      Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [got_ghost hA (r := 2) (by rw [hrs]; rfl) hl]
    exact .inr fun i hi => dmine_got hpre hi
  | 3, h =>
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
      Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [h19]
    exact .inr fun i hi => entry_mine hpre hj hi
  | r + 4, h => simp at h

/-- The regions of `dA`. -/
theorem da_regOk (hpre : DropPre rt S σ0 up ups cnt fp n m0)
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtR k m0 48 σ0 S (Xd ups cnt fp n) dA P g st) {d : MachineData} {r : Nat} {b : BitVec 64}
    {sz : Nat} (h : (dA.envAt k g d).regions[r]? = some (b, sz)) :
    RegOk σ0 S m0 (Xd ups cnt fp n) 48 b sz := by
  have hr : (dA.envAt k g d).regions = [(g 17, 56), (g 5, 36), (g 18, 8)] := rfl
  rw [hr] at h
  match r, h with
  | 0, h =>
    simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact .inl ⟨base17 hA, rfl⟩
  | 1, h =>
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
      Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have h5 : g 5 = reg m0 .rdi := hA.fixed.regs .rdi
    exact .inr fun i hi => h5 ▸ dmine_q hpre hi
  | 2, h =>
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
      Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [got_ghost hA (r := 2) (l := "free") rfl rfl]
    exact .inr fun i hi => dmine_got hpre hi
  | r + 3, h => simp at h

/-- **Level `j`'s entry, new at `dH`** (region 3). -/
theorem dfresh (hpre : DropPre rt S σ0 up ups cnt fp n m0) (hS : 48 ≤ S) {g' : Nat → BitVec 64}
    (h17 : g' 17 = rspOf m0 - BitVec.ofNat 64 48) (h5 : g' 5 = reg m0 .rdi) {j : Nat}
    (hj : j < ups.length) (h19 : g' 19 = up + BitVec.ofNat 64 (16 * j)) {d : MachineData}
    (hk : KeptRel (RelF σ0 (Xd ups cnt fp n)) m0.dmem d.dmem) :
    Fresh2 m0 d (OutF σ0 S 48 m0 (Xd ups cnt fp n)) dH g' 3 := by
  have hrt := dpre_rt hpre
  obtain ⟨hS0, hS1⟩ := stack_facts hrt
  have hmemU : (up, 16 * ups.length) ∈ dRs m0 up ups cnt fp n := List.mem_cons_of_mem _ List.mem_cons_self
  obtain ⟨⟨hnwU, hapU⟩, -⟩ := dRs_off hpre hmemU
  have hpw := (dpre_regions hpre).2
  simp only [List.pairwise_cons] at hpw
  have hqU := hpw.1 _ (List.mem_cons_self)
  unfold NoWrap at hnwU
  unfold Apart at hapU hqU
  rw [toNat_sub_ofNat hS0] at hapU
  simp only at hnwU hapU hqU
  have hb : (up + BitVec.ofNat 64 (16 * j)).toNat = up.toNat + 16 * j := by
    rw [toNat_add_ofNat _ _ (by omega)]
  intro r hr b sz hbr
  have hr3 : r = 3 := by
    have := regions_lt (B := dH.toCut) hbr
    have : dH.rs.length = 4 := rfl
    omega
  subst hr3
  have hbr' : (some (g' 19, 16) : Option (BitVec 64 × Nat)) = some (b, sz) := hbr
  simp only [Option.some.injEq, Prod.mk.injEq] at hbr'
  obtain ⟨rfl, rfl⟩ := hbr'
  rw [h19]
  refine ⟨fun i hi => hk.getRt (fun h => h.elim (entry_mine hpre hj hi).2.1 (entry_mine hpre hj hi).2.2.2)
      (entry_mine hpre hj hi).1, by unfold NoWrap; omega,
    fun r2 b2 n2 hne hb2 hro => ?_, fun _ i hi => (entry_mine hpre hj hi).not_out hrt,
    fun h => by simp [dH] at h⟩
  match r2, hb2 with
  | 0, hb2 =>
    have : (some (g' 17, 56) : Option (BitVec 64 × Nat)) = some (b2, n2) := hb2
    simp only [Option.some.injEq, Prod.mk.injEq] at this
    obtain ⟨rfl, rfl⟩ := this
    rw [h17]
    unfold Apart
    rw [hb, toNat_sub_ofNat (by omega)]
    omega
  | 1, hb2 =>
    have : (some (g' 5, 36) : Option (BitVec 64 × Nat)) = some (b2, n2) := hb2
    simp only [Option.some.injEq, Prod.mk.injEq] at this
    obtain ⟨rfl, rfl⟩ := this
    rw [h5]
    unfold Apart
    rw [hb]
    omega
  | 2, _ => exact absurd hro (by simp [dH])
  | 3, _ => exact absurd rfl hne
  | r2 + 4, hb2 => simp [Cut.regions_get, dH] at hb2

/-- The `Progress`'s bytes, by offset. -/
theorem q_mine (hpre : DropPre rt S σ0 up ups cnt fp n m0) {o i : Nat} (h : o + i < 36) :
    MineF σ0 S m0 (Xd ups cnt fp n) (reg m0 .rdi + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := by
  rw [addr_add]; exact dmine_q hpre h

/-- The levels done at a cut, from the entry's address (ghost 19) and the outer box's (20). -/
def dj (g : Nat → BitVec 64) : Nat := (g 19 - g 20).toNat / 16

theorem dj_eq (hpre : DropPre rt S σ0 up ups cnt fp n m0) {g : Nat → BitVec 64} {j : Nat}
    (hj : j < ups.length) (h20 : g 20 = up) (h19 : g 19 = up + BitVec.ofNat 64 (16 * j)) : dj g = j := by
  obtain ⟨⟨hnwU, -⟩, -⟩ := dRs_off hpre (List.mem_cons_of_mem _ List.mem_cons_self)
  unfold NoWrap at hnwU
  simp only at hnwU
  have := up.isLt
  have : 16 * j ≤ 16 * ups.length := by omega
  unfold dj
  rw [h19, h20, add_sub_cancel_left, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

/-- The frame's ranges, the outer memory, where the entry had no data memory. -/
theorem dso (hpre : DropPre rt S σ0 up ups cnt fp n m0) (hS : 48 ≤ S) {c : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    {d : MachineData} (hA : AtR k m0 48 σ0 S (Xd ups cnt fp n) c P g st)
    (hrs : c.rs[0]? = some (17, 56)) {l : List (Nat × Nat × Nat)}
    (hl : l.all (fun q => q.1 == 0 && decide (q.2.2 ≤ 48)) = true)
    (h : SameOutside m0.dmem d.dmem (fun q => InLim (c.envAt k g st.data) l q ∨ False ∨
      OutF σ0 S 48 m0 (Xd ups cnt fp n) q ∨ Unm m0 q)) :
    SameOutside m0.dmem d.dmem (fun a => scratch m0 S a ∨ OutF σ0 S 48 m0 (Xd ups cnt fp n) a ∨ Unm m0 a) :=
  h.mono fun a h => by
    rcases h with h | h | h | h
    · exact .inl (inLim_scratch (dpre_rt hpre) hS hA hrs hl h)
    · exact h.elim
    · exact .inr (.inl h)
    · exact .inr (.inr h)

/-- The edge from `dA` to `dH`: the outer box, its entries. -/
def σdA : List (Nat × Sym) :=
  [(19, .bin .sub .W64 (.bin .add .W64 (.load 1 0 8) (.lit 8)) (.lit 8)), (20, .load 1 0 8),
    (21, .load 1 8 8)]

/-- **At `dA`**: the return when there is no level, else level 0 at `dH`. -/
theorem da_step (hp : Placed code k) (hpre : DropPre rt S σ0 up ups cnt fp n m0) (hS : 48 ≤ S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtR k m0 48 σ0 S (Xd ups cnt fp n) dA (PdA rt σ0 m0 ups cnt fp n) g st) :
    Eventually (step1 Host.exe) (fun st' => DDone rt S σ0 up ups cnt fp n m0 st' ∨
      ∃ g', AtR k m0 48 σ0 S (Xd ups cnt fp n) dH (PdH rt σ0 m0 up ups cnt fp n) g' st') st := by
  have hrt := dpre_rt hpre
  have hX := fun a h => xd_off (a := a) hpre h
  obtain ⟨hdf, σ, hσ, hl⟩ := hA.p
  have hreg : ∀ (r : Nat) (b : BitVec 64) (sz : Nat),
      (dA.envAt k g st.data).regions[r]? = some (b, sz) → RegOk σ0 S m0 (Xd ups cnt fp n) 48 b sz :=
    fun r b sz h => da_regOk hpre hA h
  obtain ⟨-, -, h0, h8, -⟩ := id hpre
  have h5 : g 5 = reg m0 .rdi := hA.fixed.regs .rdi
  have hb1 : (dA.envAt k g st.data).regions[1]? = some (reg m0 .rdi, 36) := by
    show some (g 5, 36) = _; rw [h5]
  have hl0 : (dA.envAt k g st.data).load 1 0 8 = BitVec.ofNat 64 up.toNat :=
    load_mine hrt hS hA (by decide) hb1 (by rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact h0)
      fun i hi => q_mine hpre (by omega)
  have hl8 : (dA.envAt k g st.data).load 1 8 8 = BitVec.ofNat 64 ups.length :=
    load_mine hrt hS hA (by decide) hb1 h8 fun i hi => q_mine hpre (by omega)
  have hFd : ∀ f ∈ [(fp, n)], f ∈ dropBlocks up ups cnt fp n := fun f hf =>
    freedL_sub (j := 0) (Nat.zero_le _) (by rw [freedL_zero]; exact hf)
  have hlen64 : ups.length < 2 ^ 64 := h8.1
  refine At2.walk hp hA (cuts := dCuts) (jt := jumpTable code) wdA ⟨trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- no level: the return
    obtain ⟨e1, e2, e3, e4⟩ := hA.exit hm hpc (lim := []) (by decide +kernel)
    exact .done _ (.inl ⟨e1, e2, dpost_of hpre e3 (hm.df.trans hdf)
      (dso hpre hS hA rfl (by decide) e4)
      (rtIn_leaf hrt hS hX hA hreg hm (lim := []) (by decide +kernel) (by decide) (fun _ _ _ _ h => by obtain ⟨_, hq, _⟩ := h; cases hq) hσ) hl hFd⟩)
  · -- level 0
    have hlen : ups.length ≠ 0 := by
      have := hc.1
      simp only [SBool.eval, Sym.eval, hl8, ProverAsm.Bus.X64.Coarsen.and64] at this
      exact ofNat_ne0 this
    have e19 : gOf σdA (dA.envAt k g st.data) 19 = up + BitVec.ofNat 64 (16 * 0) := by
      show BinOp.apply .sub .W64 (BinOp.apply .add .W64 ((dA.envAt k g st.data).load 1 0 8)
        (BitVec.ofNat 64 8)) (BitVec.ofNat 64 8) = _
      rw [sub64, add64, BitVec.add_sub_cancel, hl0, BitVec.ofNat_toNat, BitVec.setWidth_eq,
        Nat.mul_zero, BitVec.add_zero]
    have e20 : gOf σdA (dA.envAt k g st.data) 20 = up := by
      show (dA.envAt k g st.data).load 1 0 8 = _
      rw [hl0, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    have e21 : (gOf σdA (dA.envAt k g st.data) 21).toNat = ups.length - 0 := by
      show ((dA.envAt k g st.data).load 1 8 8).toNat = _
      rw [hl8, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlen64, Nat.sub_zero]
    have hk : KeptRel (RelF σ0 (Xd ups cnt fp n)) m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
    have e17 : gOf σdA (dA.envAt k g st.data) 17 = rspOf m0 - BitVec.ofNat 64 48 := by
      have := base17 hA; exact this
    exact .done _ (.inr ⟨_, hA.next (B := dH) hm hpc (σ := σdA) (p := 3) (lim := [])
      (by decide +kernel)
      (dfresh hpre hS (g' := gOf σdA (dA.envAt k g st.data)) e17 h5 (Nat.pos_of_ne_zero hlen) e19 hk)
      (fun q hq => by cases hq) (fun q hq => by cases hq)
      (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel) h))
        .inr)
      ⟨hm.df.trans hdf, e20, 0, Nat.pos_of_ne_zero hlen, e19, e21, σ,
        rtIn_leaf hrt hS hX hA hreg hm (lim := []) (by decide +kernel) (by decide) (fun _ _ _ _ h => by obtain ⟨_, hq, _⟩ := h; cases hq) hσ, hl⟩⟩)

/-- The edge from `dH` or `dC` to `dH`: the next level's entry, one entry fewer left. -/
def σdN : List (Nat × Sym) :=
  [(19, .bin .sub .W64 (.ptr 3 24) (.lit 8)), (21, .bin .sub .W64 (.var 21) (.lit 1))]

/-- A leaf's ghosts below 18 are the cut's. -/
theorem gOf_low {σ : List (Nat × Sym)} {env : Env} {j : Nat} (h : σ.lookup j = none) :
    gOf σ env j = env.vars j := by
  simp only [gOf, sv, h]; rfl

/-- **The next level, at `dH`**, from a leaf of `dH` or `dC` at level `j` whose next level exists. -/
theorem next_at (hpre : DropPre rt S σ0 up ups cnt fp n m0) (hS : 48 ≤ S) {c : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    {Sy : SState} (hA : AtR k m0 48 σ0 S (Xd ups cnt fp n) c P g st)
    (hrs : c.rs = [(17, 56), (5, 36), (18, 8), (19, 16)])
    (hm : Match (c.envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + dH.i))
    (hok : edgeOk2 σdN c dH 3 Sy [] = true) (hdirty : c.dirty = [(0, 0, 48)])
    {j : Nat} (hj : j + 1 < ups.length) (h20 : g 20 = up) (h19 : g 19 = up + BitVec.ofNat 64 (16 * j))
    (h21 : (g 21).toNat = ups.length - j) {σ : RtState}
    (hσ : RtIn rt σ0 m0 (Xd ups cnt fp n) σ st'.data) (hl : LiveIn σ0 σ (freedL ups cnt fp n (j + 1)))
    (hdf : st'.data.df = false) :
    AtR k m0 48 σ0 S (Xd ups cnt fp n) dH (PdH rt σ0 m0 up ups cnt fp n)
      (gOf σdN (c.envAt k g st.data)) st' ∧ dj (gOf σdN (c.envAt k g st.data)) = j + 1 := by
  have hb3 : (c.envAt k g st.data).regions[3]? = some (g 19, 16) := by
    show (c.regions g)[3]? = _; rw [Cut.regions_get, hrs]; rfl
  have e19 : gOf σdN (c.envAt k g st.data) 19 = up + BitVec.ofNat 64 (16 * (j + 1)) := by
    show BinOp.apply .sub .W64 ((c.envAt k g st.data).base 3 + BitVec.ofInt 64 24) (BitVec.ofNat 64 8) = _
    rw [sub64, Env.base_eq hb3, h19,
      show BitVec.ofInt 64 24 = BitVec.ofNat 64 16 + BitVec.ofNat 64 8 from rfl, ← BitVec.add_assoc,
      BitVec.add_sub_cancel, BitVec.add_assoc, ← BitVec.ofNat_add, show 16 * j + 16 = 16 * (j + 1) by omega]
  have e20 : gOf σdN (c.envAt k g st.data) 20 = up := (gOf_low rfl).trans h20
  have e21 : (gOf σdN (c.envAt k g st.data) 21).toNat = ups.length - (j + 1) := by
    show (BinOp.apply .sub .W64 (g 21) (BitVec.ofNat 64 1)).toNat = _
    rw [sub64, BitVec.toNat_sub, BitVec.toNat_ofNat, h21]
    have := (g 21).isLt
    omega
  have e17 : gOf σdN (c.envAt k g st.data) 17 = rspOf m0 - BitVec.ofNat 64 48 :=
    (gOf_low rfl).trans (base17 hA)
  have e5 : gOf σdN (c.envAt k g st.data) 5 = reg m0 .rdi := (gOf_low rfl).trans (hA.fixed.regs .rdi)
  have hk : KeptRel (RelF σ0 (Xd ups cnt fp n)) m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  refine ⟨?_, dj_eq hpre hj e20 e19⟩
  refine hA.next (B := dH) hm hpc (σ := σdN) (p := 3) (lim := []) hok
    (dfresh hpre hS e17 e5 hj e19 hk) (fun q hq => by cases hq) (fun q hq => by cases hq)
    (fun a h => h.elim (fun h => .inl ?_) .inr) ⟨hdf, e20, j + 1, hj, e19, e21, σ, hσ, hl⟩
  rw [hdirty] at h
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  simp only [List.append_nil, List.mem_singleton] at hq
  subst hq
  have hb' : (c.regions g)[0]? = some (b, sz) := hb
  rw [Cut.regions_get, hrs] at hb'
  simp only [List.getElem?_cons_zero, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb'
  obtain ⟨rfl, rfl⟩ := hb'
  exact ⟨(0, 0, 48), List.mem_singleton_self _, g 17, 56, rfl, h1, h2⟩

/-- **The tail call of `free` on the outer box**, from a leaf of `dH` or `dC` at the last level. -/
theorem tail_done (hpre : DropPre rt S σ0 up ups cnt fp n m0) (hS : 48 ≤ S) {Sr : Nat}
    (hfree : FreeSpec rt Sr) (hSr : Sr ≤ S) {c : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    {Sy : SState} (hA : AtR k m0 48 σ0 S (Xd ups cnt fp n) c P g st)
    (hrs : c.rs[0]? = some (17, 56)) (hdirty : c.dirty = [(0, 0, 48)])
    (hm : Match (c.envAt k g st.data) Sy st'.data) (hpc : st'.pc = Kraken.Labels.label! "free")
    (hok : tailOk 48 c.toCut Sy [] = true) (hrdi : Sy.reg .rdi = some (.var 20)) (h20 : g 20 = up)
    {σ : RtState} (hσ : RtIn rt σ0 m0 (Xd ups cnt fp n) σ st'.data)
    (hl : LiveIn σ0 σ (freedL ups cnt fp n ups.length)) (hdf : st'.data.df = false)
    (hlen : 0 < ups.length) :
    Eventually (step1 Host.exe) (DDone rt S σ0 up ups cnt fp n m0) st' := by
  obtain ⟨e1, e2, e3, e4⟩ := At2.tail_rt hA hm hok
  refine dtail_done hpre hfree hSr hpc e1 e2 e3 hdf (dso hpre hS hA hrs ?_ e4) hσ hl
    ((hm.regs .rdi _ hrdi).trans h20) hlen
  rw [hdirty]; decide

/-- Level `j`'s words: its counters' box and their count. -/
theorem lvl_loads (hpre : DropPre rt S σ0 up ups cnt fp n m0) (hS : 48 ≤ S) {c : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtR k m0 48 σ0 S (Xd ups cnt fp n) c P g st) (hc : DirtyF 48 c = true)
    (hrs : c.rs = [(17, 56), (5, 36), (18, 8), (19, 16)]) {j : Nat} (hj : j < ups.length)
    (h19 : g 19 = up + BitVec.ofNat 64 (16 * j)) :
    (c.envAt k g st.data).load 3 0 8 = BitVec.ofNat 64 (ups.getD j 0).toNat ∧
      (c.envAt k g st.data).load 3 8 8 = BitVec.ofNat 64 (cnt j) := by
  have hrt := dpre_rt hpre
  have hb3 : (c.envAt k g st.data).regions[3]? = some (g 19, 16) := by
    show (c.regions g)[3]? = _; rw [Cut.regions_get, hrs]; rfl
  obtain ⟨w0, w8⟩ := hpre.2.2.2.2.2.2.2.1 j hj
  refine ⟨load_mine hrt hS hA hc hb3 ?_ fun i hi => ?_, load_mine hrt hS hA hc hb3 ?_ fun i hi => ?_⟩
  · rw [h19, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact w0
  · rw [h19, addr_add, addr_add]; exact dmine_up hpre (by omega)
  · rw [h19, addr_add]; exact w8
  · rw [h19, addr_add, addr_add]; exact dmine_up hpre (by omega)

/-- **At `dH`**: an empty level skipped, else `free` of its counters; at the last level, the tail
call. -/
theorem dh_step (hp : Placed code k) (hpre : DropPre rt S σ0 up ups cnt fp n m0) {Sr : Nat}
    (hfree : FreeSpec rt Sr) (hSr : Sr + 48 ≤ S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtR k m0 48 σ0 S (Xd ups cnt fp n) dH (PdH rt σ0 m0 up ups cnt fp n) g st) :
    Eventually (step1 Host.exe) (fun st' => DDone rt S σ0 up ups cnt fp n m0 st' ∨
      (∃ g', AtR k m0 48 σ0 S (Xd ups cnt fp n) dH (PdH rt σ0 m0 up ups cnt fp n) g' st' ∧
        dj g' = dj g + 1) ∨
      (∃ g', AtR k m0 48 σ0 S (Xd ups cnt fp n) dC (PdC rt σ0 m0 up ups cnt fp n) g' st' ∧
        dj g' = dj g)) st := by
  have hS : 48 ≤ S := by omega
  have hrt := dpre_rt hpre
  have hX := fun a h => xd_off (a := a) hpre h
  obtain ⟨hdf, h20, j, hj, h19, h21, σ, hσ, hl⟩ := hA.p
  have hJ := dj_eq hpre hj h20 h19
  have hreg : ∀ (r : Nat) (b : BitVec 64) (sz : Nat),
      (dH.envAt k g st.data).regions[r]? = some (b, sz) → RegOk σ0 S m0 (Xd ups cnt fp n) 48 b sz :=
    fun r b sz h => dhc_regOk hpre rfl rfl hA hj h19 h
  obtain ⟨hl0, hl8⟩ := lvl_loads hpre hS hA (by decide) rfl hj h19
  have hcnt : cnt j < 2 ^ 64 := (hpre.2.2.2.2.2.2.2.1 j hj).2.1
  refine At2.walk hp hA (cuts := dCuts) (jt := jumpTable code) wdH ⟨trivial, trivial, rfl, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st1 ⟨hm, hc, hpc⟩ => ?_,
    trivial⟩
  · -- an empty last level: the tail call
    have hlast := sub1_eq0 (by have := hc.1; simpa only [SBool.eval, Sym.eval] using this)
    have h0 : cnt j = 0 := ofNat_eq0 hcnt (by have := hc.2.1; simpa only [SBool.eval, Sym.eval, hl8] using this)
    have hσ' := rtIn_leaf hrt hS hX hA hreg hm (lim := []) (by decide +kernel) (by decide) (fun _ _ _ _ h => by obtain ⟨_, hq, _⟩ := h; cases hq) hσ
    have hl1 : (g 21).toNat = 1 := hlast
    have hlen : ups.length = j + 1 := by omega
    refine Eventually.mono (tail_done hpre hS hfree (by omega) hA rfl rfl hm hpc (by decide +kernel) rfl
      h20 hσ' ?_ ((df_leaf hm).trans hdf) (by omega)) fun _ h => .inl h
    rw [hlen, freedL_succ]
    exact hl.same rfl ⟨rfl, rfl⟩ _
  · -- an empty level: the next
    have hlast := sub1_ne0 (by have := hc.1; simpa only [SBool.eval, Sym.eval] using this)
    have hσ' := rtIn_leaf hrt hS hX hA hreg hm (lim := []) (by decide +kernel) (by decide) (fun _ _ _ _ h => by obtain ⟨_, hq, _⟩ := h; cases hq) hσ
    have hl1 : (g 21).toNat ≠ 1 := hlast
    have hj1 : j + 1 < ups.length := by omega
    have hA' := next_at hpre hS hA rfl hm hpc (by decide +kernel) rfl hj1 h20 h19 h21 hσ'
      (by rw [freedL_succ]; exact hl.same rfl ⟨rfl, rfl⟩ _) ((df_leaf hm).trans hdf)
 
    exact .done _ (.inr (.inl ⟨_, hA'.1, by rw [hA'.2, hJ]⟩))
  · -- `free` of level `j`'s counters
    have hn0 : cnt j ≠ 0 := ofNat_ne0 (by have := hc.1; simpa only [SBool.eval, Sym.eval, hl8] using this)
    have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
    have hk0 : KeptRel (RelF σ0 (Xd ups cnt fp n)) m0.dmem st1.data.dmem := hA.kept.trans hk1
    have hrsp : rspOf st1.data = rspOf m0 - BitVec.ofNat 64 48 := by
      rw [show rspOf st1.data = _ from hm.regs .rsp (.ptr 0 0) rfl]
      show (dH.envAt k g st.data).base 0 + BitVec.ofInt 64 0 = _
      rw [Env.base_eq (env := dH.envAt k g st.data) (b := g 17) (n := 56) rfl, base17 hA]
      exact BitVec.add_zero _
    have hrdi : reg st1.data .rdi = ups.getD j 0 := by
      rw [show reg st1.data .rdi = _ from hm.regs .rdi (.load 3 0 8) rfl]
      show (dH.envAt k g st.data).load 3 0 8 = _
      rw [hl0, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    have hσ1 := rtIn_leaf hrt hS hX hA hreg hm (lim := [(0, 0, 48)]) (by decide +kernel) (by decide)
      (got_not_frame hrt hS hA rfl (by decide)) hσ
    have hPc := callee_rtPre_rt hrt hX hSr hrsp hk0 hσ1
    have hpos : 0 < (lvl ups cnt j).2 := by show 0 < 8 * cnt j; omega
    obtain ⟨hlive0, hmap⟩ := dpre_blocks hpre _ (lvl_mem hj) hpos
    have hlive : lvl ups cnt j ∈ σ.live := hl.mem hlive0 hpos fun f hf _ => lvl_apart hpre hj hf
    have hnw : NoWrap (ups.getD j 0) (8 * cnt j) :=
      (dRs_off hpre (List.mem_cons_of_mem _ (lvl_mem (up := up) (fp := fp) (n := n) hj))).1.1
    have hXf : ∀ a, InRange (ups.getD j 0) (8 * cnt j) a → Xd ups cnt fp n a := fun a h => lvl_x hj h
    refine Eventually.mono (At2.call hA hm hpc (hfree σ (8 * cnt j))
      ⟨⟨hPc, .inr ⟨hrdi ▸ hlive, hrdi ▸ (show Mapped st1.data.dmem (lvl ups cnt j).1 (lvl ups cnt j).2 from (hσ1.2.1.2.2 _ hlive).1),
        by rw [hrdi]; exact ⟨hnw, fun i hi h => hX _ (hXf _ (inRange_lt hi)) (callee_stack hrt hSr hrsp h).1⟩⟩⟩, (df_leaf hm).trans hdf⟩ rfl
      (σ := []) (res := []) (resM := []) (p := 4) (lim := [(0, 0, 48)]) (clim := []) (cp := [])
      (Rc := fun a => σ.own a ∨ scratch st1.data Sr a ∨ InRange (ups.getD j 0) (8 * cnt j) a ∨
        (st1.data.dmem.get? a).isNone)
      (B := dC) (by decide +kernel) ?_) fun st2 h => .inr (.inr ⟨_, h, rfl⟩)
    intro st2 ⟨⟨σ1, hal⟩, hdf2⟩
    rw [hrdi] at hal
    have hpost : RtPostFree rt Sr σ σ1 (InRange (ups.getD j 0) (8 * cnt j)) st1.data st2.data ∧
        LiveIn σ0 σ1 (freedL ups cnt fp n (j + 1)) := by
      rw [freedL_succ]
      rcases hal with ⟨-, hp1, hl1⟩ | ⟨-, hp1, hl1⟩
      · exact ⟨(hp1.mono_rt fun _ h => h.elim).toFree, hl.same hl1 hp1.2.2.2.2.2.2 _⟩
      · exact ⟨hp1, hl.erase hpos hl1 hp1.2.2.2.2.2.2⟩
    refine ⟨CallEff.of_rt_free hpost.1 hk0
        (fun a h => (hσ1.2.2.2 a h).elim (fun h => .inl (.inl h)) fun h => h.elim .inr fun h => .inl (.inr h))
        (fun a h => relF_out h)
        (fun a h => .inl (callee_out (X := Xd ups cnt fp n) hrt hSr hrsp h).1)
        (fun a h => .inl (.inr (hXf a h)))
        (fun r b sz hr i hi => hk1 _ (hA.wf.mapped r b sz hr i hi))
        (fun r b sz hr i hi => (hreg r b sz hr).call_apart hrt hSr hX hσ1 hrsp hXf hi),
      (fun c hc => by cases hc), fresh2_none (by decide), (fun q hq => by cases hq),
      (fun q hq => by cases hq),
      fun a h => h.elim (fun h => .inl (covered_all (ex := exOf [] []) (gC_gok _ _ _ _ _)
        (by decide +kernel) h)) (fun h => .inr (.inl h)), ?_⟩
    refine ⟨hdf2, h20, j, hj, h19, h21, σ1, ⟨hpost.1.inv, hpost.1.apart, hpost.1.got, fun a h => ?_⟩,
      hpost.2⟩
    rcases hpost.1.owns a h with h | h | h
    · exact hσ1.2.2.2 a h
    · exact (hk0.isNoneRt h).elim (fun h => h.elim .inl fun h => .inr (.inr h)) fun h => .inr (.inl h)
    · exact .inr (.inr (hXf a h))

/-- **At `dC`**: the next level, or the tail call. -/
theorem dc_step (hp : Placed code k) (hpre : DropPre rt S σ0 up ups cnt fp n m0) {Sr : Nat}
    (hfree : FreeSpec rt Sr) (hSr : Sr + 48 ≤ S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtR k m0 48 σ0 S (Xd ups cnt fp n) dC (PdC rt σ0 m0 up ups cnt fp n) g st) :
    Eventually (step1 Host.exe) (fun st' => DDone rt S σ0 up ups cnt fp n m0 st' ∨
      ∃ g', AtR k m0 48 σ0 S (Xd ups cnt fp n) dH (PdH rt σ0 m0 up ups cnt fp n) g' st' ∧
        dj g' = dj g + 1) st := by
  have hS : 48 ≤ S := by omega
  have hrt := dpre_rt hpre
  have hX := fun a h => xd_off (a := a) hpre h
  obtain ⟨hdf, h20, j, hj, h19, h21, σ, hσ, hl⟩ := hA.p
  have hJ := dj_eq hpre hj h20 h19
  have hreg : ∀ (r : Nat) (b : BitVec 64) (sz : Nat),
      (dC.envAt k g st.data).regions[r]? = some (b, sz) → RegOk σ0 S m0 (Xd ups cnt fp n) 48 b sz :=
    fun r b sz h => dhc_regOk hpre rfl rfl hA hj h19 h
  refine At2.walk hp hA (cuts := dCuts) (jt := jumpTable code) wdC ⟨trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- the last level: the tail call
    have hlast := sub1_eq0 (by have := hc.1; simpa only [SBool.eval, Sym.eval] using this)
    have hl1 : (g 21).toNat = 1 := hlast
    have hlen : ups.length = j + 1 := by omega
    have hσ' := rtIn_leaf hrt hS hX hA hreg hm (lim := []) (by decide +kernel) (by decide) (fun _ _ _ _ h => by obtain ⟨_, hq, _⟩ := h; cases hq) hσ
    refine Eventually.mono (tail_done hpre hS hfree (by omega) hA rfl rfl hm hpc (by decide +kernel) rfl
      h20 hσ' (hlen ▸ hl) ((df_leaf hm).trans hdf) (by omega)) fun _ h => .inl h
  · -- the next level
    have hlast := sub1_ne0 (by have := hc.1; simpa only [SBool.eval, Sym.eval] using this)
    have hl1 : (g 21).toNat ≠ 1 := hlast
    have hj1 : j + 1 < ups.length := by omega
    have hσ' := rtIn_leaf hrt hS hX hA hreg hm (lim := []) (by decide +kernel) (by decide) (fun _ _ _ _ h => by obtain ⟨_, hq, _⟩ := h; cases hq) hσ
    have hA' := next_at hpre hS hA rfl hm hpc (by decide +kernel) rfl hj1 h20 h19 h21 hσ' hl
      ((df_leaf hm).trans hdf)
    exact .done _ (.inr ⟨_, hA'.1, by rw [hA'.2, hJ]⟩)

end

end

end ProverAsm.Commit.X64.Finish
