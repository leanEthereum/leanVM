module

public import ProverAsm.Bus.X64.Fams.F
public import ProverAsm.Bus.X64.FoldWindow.Step
public import ProverAsm.Bus.X64.Products.Closure.KitKinds

/-!
# `fold_and_message_scalar`'s task: a leaf at the next cut

Every cut from `f` on starts with the regions `baseRs` (`Cuts.mk`). `fstep`: a walk's leaf at the
next such cut, `Bs` carried: the leaf's writes in the stack or the regions the task writes
(`limOk`), the ghosts 18 to 31 kept, the base regions of their kinds (`base_inK`, `ksB`). What is
left is the target's new regions' kinds, its own aliases and bounds, and its own facts.
-/

namespace ProverAsm.Bus.X64.Fams

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64.Products
open ProverAsm.Bus.X64.Products.Closure
open ProverAsm.Bus.X64.FoldWindow (gOf_keep gOf_low edgeOk2_low ptr_word)
open ProverAsm.Model.Gkr

set_option Elab.async false

@[expose] public section

/-- The environment's objects' sizes. -/
def objN : List Nat := [8, 8, 24, 24, 24, 24, 48]

/-- The kinds of the regions `baseRs`: the frame, the result, the environment, the label regions,
the local area and the return slot (two bands of the stack), the environment's objects. -/
def ksB : List Kd :=
  [.frm, .out 0, .rd, .rd, .rd, .rd, .rd, .stk 48 3832, .stk 3832 3840, .rd, .rd, .rd, .rd, .rd, .rd, .rd, .rd]

/-- A leaf's write ranges: in the frame, the local area, the return slot or the result. -/
def limOk (lim : List (Nat × Nat × Nat)) : Bool :=
  lim.all fun q => (q.1 == 0 && decide (q.2.2 ≤ 48)) || (q.1 == 7 && decide (q.2.2 ≤ 3784)) ||
    (q.1 == 8 && decide (q.2.2 ≤ 8)) || (q.1 == 1 && decide (q.2.2 ≤ 96))

end

public section
variable [Host] {S pairs rows : Nat} {identity identityPairs : List (Nat × Nat)} {values : Array E} {r : E}
  {eq : SplitEq} {dst : BitVec 64} {index : Nat} {inp : BitVec 64 → Prop} {m0 : MachineData} {k : Nat}

/-! ## The entry's facts -/

/-- The environment's objects and `loBits`, at the words the entry's environment holds. -/
theorem objs_pre (hpre : FamsPre S pairs rows identity values r identityPairs eq dst index inp m0) :
    (∀ j < 7, EnvObj inp m0.dmem (reg m0 .rsi) j (objA m0 j) (objN.getD j 0)) ∧
      Mapped m0.dmem (off (objA m0 6) 72) 8 ∧ NoWrap (off (objA m0 6) 72) 8 ∧
      Within inp (off (objA m0 6) 72) 8 := by
  obtain ⟨oa, ob, oc, ov, ox, oi, oe, ha, hb, hc, hv, hx, hi, he, hlm, hln, hlw, -⟩ := env_objs hpre
  have hw : ∀ {j a n}, EnvObj inp m0.dmem (reg m0 .rsi) j a n → objA m0 j = a := fun h => ptr_word h.1
  refine ⟨fun j hj => ?_, by rw [hw he]; exact hlm, by rw [hw he]; exact hln, by rw [hw he]; exact hlw⟩
  match j, hj with
  | 0, _ => rw [hw ha]; exact ha
  | 1, _ => rw [hw hb]; exact hb
  | 2, _ => rw [hw hc]; exact hc
  | 3, _ => rw [hw hv]; exact hv
  | 4, _ => rw [hw hx]; exact hx
  | 5, _ => rw [hw hi]; exact hi
  | 6, _ => rw [hw he]; exact he

/-- The label regions: data memory, not wrapping, apart from the stack and from what the task
writes. -/
theorem labs_ok (hpre : FamsPre S pairs rows identity values r identityPairs eq dst index inp m0) :
    LabsOk S (outs pairs rows identity values r identityPairs eq dst index m0) m0 labRs := by
  intro x hx
  simp only [labRs, List.mem_cons, List.not_mem_nil, or_false] at hx
  have hc : ∀ t ∈ consts, NoWrap (Kraken.label! t.1).toBitVec t.2.length ∧
      Mapped m0.dmem (Kraken.label! t.1).toBitVec t.2.length ∧
      Apart (Kraken.label! t.1).toBitVec t.2.length (rspOf m0 - BitVec.ofNat 64 S) (S + 8) ∧
      ∀ q ∈ (outs pairs rows identity values r identityPairs eq dst index m0), 0 < q.2 →
        Apart (Kraken.label! t.1).toBitVec t.2.length q.1 q.2 := fun t ht => by
    obtain ⟨-, hm, hnw, hap, har, -⟩ := const_facts hpre ht
    refine ⟨hnw, hm, hap, fun q hq hq0 => ?_⟩
    have hpos : 0 < t.2.length := by
      simp only [consts, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl <;> decide
    exact har q hq (hpre.1.2.2.2.2.2.2.1 q hq).2.1 hq0
  rcases hx with rfl | rfl | rfl | rfl
  · obtain ⟨hm, hnw, hap, har⟩ := got_facts hpre
    exact ⟨hnw, hm, hap, fun q hq _ => har q hq⟩
  · exact hc (".LCPI402_0", reduceNibbles ++ reduceNibbles) (by simp [consts])
  · exact hc (onesL, wordsLE [1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0]) (by simp [consts])
  · exact hc (oneL, wordsLE [1, 0, 0]) (by simp [consts])

theorem scratch_iff (hpre : FamsPre S pairs rows identity values r identityPairs eq dst index inp m0)
    {a : BitVec 64} : scratch m0 S a ↔ (rspOf m0).toNat - S ≤ a.toNat ∧ a.toNat < (rspOf m0).toNat := by
  have := TaskPre.stack hpre.1
  unfold scratch
  rw [inRange_iff (by rw [TaskPre.rsp_sub_toNat hpre.1 le_rfl]; omega), TaskPre.rsp_sub_toNat hpre.1 le_rfl]
  omega

/-- An input byte is in no range the task may change. -/
theorem inp_not_wr (hpre : FamsPre S pairs rows identity values r identityPairs eq dst index inp m0) (hS : 48 ≤ S)
    {a : BitVec 64} (h : inp a) : ¬Wr S (outs pairs rows identity values r identityPairs eq dst index m0) m0 a := by
  obtain ⟨h1, -, h3⟩ := TaskPre.inp_off hpre.1 hS h
  rintro (h' | h')
  · rw [scratch_iff hpre] at h'
    rw [TaskPre.scratchRet_iff hpre.1] at h1
    omega
  · exact h3 h'

/-! ## The ghosts -/

/-- The local area's and the return slot's bases. -/
theorem g22_toNat (hpre : FamsPre S pairs rows identity values r identityPairs eq dst index inp m0) (hS : 3840 ≤ S)
    {g : Nat → BitVec 64} (hf : Fixed m0 48 g) (h22 : g 22 = g 17 - BitVec.ofNat 64 3784) :
    (g 22).toNat = (rspOf m0).toNat - 3832 := by
  have hst := TaskPre.stack hpre.1
  have h17 : g 17 = rspOf m0 - BitVec.ofNat 64 48 := by
    rw [← hf.base, BitVec.add_sub_cancel]
  have h48 := TaskPre.rsp_sub_toNat hpre.1 (n := 48) (by omega)
  rw [h22, h17, ProverAsm.Commit.X64.toNat_sub_ofNat (by rw [h48]; omega), h48]
  omega

theorem g17_toNat (hpre : FamsPre S pairs rows identity values r identityPairs eq dst index inp m0) (hS : 48 ≤ S)
    {g : Nat → BitVec 64} (hf : Fixed m0 48 g) : (g 17).toNat = (rspOf m0).toNat - 48 := by
  rw [show g 17 = rspOf m0 - BitVec.ofNat 64 48 by rw [← hf.base, BitVec.add_sub_cancel]]
  exact TaskPre.rsp_sub_toNat hpre.1 hS

theorem g23_toNat (hpre : FamsPre S pairs rows identity values r identityPairs eq dst index inp m0) (hS : 3840 ≤ S)
    {g : Nat → BitVec 64} (hf : Fixed m0 48 g) (h22 : g 22 = g 17 - BitVec.ofNat 64 3784)
    (h23 : g 23 = g 22 - BitVec.ofNat 64 8) : (g 23).toNat = (rspOf m0).toNat - 3840 := by
  have hst := TaskPre.stack hpre.1
  have t22 := g22_toNat hpre hS hf h22
  rw [h23, ProverAsm.Commit.X64.toNat_sub_ofNat (by rw [t22]; omega), t22]
  omega

omit [Host] in
/-- A base region of a cut: its ghost and size from `baseRs`. -/
theorem base_get {c : Cut2} {loc : Nat} (hc : c.rs.take 17 = baseRs loc) {g : Nat → BitVec 64} {j : Nat}
    (hj : j < 17) {b : BitVec 64} {len : Nat} (h : (c.regions g)[j]? = some (b, len)) :
    b = g ((baseRs loc).getD j (0, 0)).1 ∧ len = ((baseRs loc).getD j (0, 0)).2 := by
  have e : c.rs[j]? = (baseRs loc)[j]? := by
    rw [← hc, List.getElem?_take, ite_eq_left_iff.mpr (fun h => absurd hj h)]
  rw [Cut.regions_get, e, List.getElem?_eq_getElem (by simp [baseRs]; omega), Option.map_some,
    Option.some.injEq, Prod.mk.injEq] at h
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [baseRs]; omega), Option.getD_some]
  exact ⟨h.1.symm, h.2.symm⟩

omit [Host] in
/-- A base region's base in a cut's environment. -/
theorem base_of {c : Cut2} {loc : Nat} (hc : c.rs.take 17 = baseRs loc) {g : Nat → BitVec 64} {j : Nat}
    (hj : j < 17) {d : MachineData} [Host] {k : Nat} :
    (c.envAt k g d).base j = g ((baseRs loc).getD j (0, 0)).1 := by
  have h : (c.regions g)[j]? = some (g ((baseRs loc).getD j (0, 0)).1, ((baseRs loc).getD j (0, 0)).2) := by
    have e : c.rs[j]? = (baseRs loc)[j]? := by
      rw [← hc, List.getElem?_take, ite_eq_left_iff.mpr (fun h => absurd hj h)]
    rw [Cut.regions_get, e, List.getElem?_eq_getElem (by simp [baseRs]; omega), Option.map_some,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [baseRs]; omega), Option.getD_some]
  exact Env.base_eq (env := c.envAt k g d) h

/-- **The base regions are of their kinds** (`ksB`). -/
theorem base_inK (hpre : FamsPre S pairs rows identity values r identityPairs eq dst index inp m0) (hS : 3840 ≤ S)
    {g : Nat → BitVec 64} {d : MachineData} (hB : Bs S (outs pairs rows identity values r identityPairs eq dst index m0) m0 g d)
    (hf : Fixed m0 48 g) {c : Cut2} {loc : Nat} (hc : c.rs.take 17 = baseRs loc) (hloc : 0 < loc ∧ loc ≤ 3784) :
    ∀ j < 17, ∀ b len, (c.regions g)[j]? = some (b, len) →
      InK S inp (outs pairs rows identity values r identityPairs eq dst index m0) labRs m0 (ksB.getD j .frm) b len ∧
        0 < len := by
  intro j hj b len h
  have hst := TaskPre.stack hpre.1
  have hL := labs_ok hpre
  obtain ⟨hob, hlm, hln, hlw⟩ := objs_pre hpre
  have obj : ∀ j < 7, InK S inp (outs pairs rows identity values r identityPairs eq dst index m0) labRs m0 .rd
      (g (24 + j)) (objN.getD j 0) := fun j hj => by
    rw [hB.obj j hj]
    obtain ⟨-, hm, hnw, hw⟩ := hob j hj
    exact inK_inp hnw hm hw
  have lab : ∀ j < 4, InK S inp (outs pairs rows identity values r identityPairs eq dst index m0) labRs m0 .rd
      (g (18 + j)) (labRs.getD j (0, 0)).2 := fun j hj => by
    rw [hB.lab j hj]
    have hx : labRs.getD j (0, 0) ∈ labRs := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [labRs]; omega)]
      exact List.getElem_mem _
    exact inK_lab hL hx le_rfl le_rfl
  have t17 := g17_toNat hpre (by omega) hf
  have t22 := g22_toNat hpre hS hf hB.g22
  have t23 := g23_toNat hpre hS hf hB.g22 hB.g23
  have e := base_get hc hj h
  match j, hj, e with
  | j + 17, h, _ => exact absurd h (by omega)
  | 0, _, e =>
    obtain ⟨rfl, rfl⟩ : b = g 17 ∧ len = 56 := e
    exact ⟨inK_frm hpre.1 (by omega) (by rw [t17]) (by rw [t17]; omega), by decide⟩
  | 1, _, e =>
    obtain ⟨rfl, rfl⟩ : b = g Reg64.rdi.idx ∧ len = 96 := e
    rw [hf.regs]
    exact ⟨inK_out hpre.1 (j := 0) (q := (reg m0 .rdi, 96)) rfl le_rfl le_rfl, by decide⟩
  | 2, _, e =>
    obtain ⟨rfl, rfl⟩ : b = g Reg64.rsi.idx ∧ len = 64 := e
    obtain ⟨hnw, hm, hw⟩ := envblk_facts hpre
    rw [hf.regs]
    exact ⟨inK_inp hnw hm hw, by decide⟩
  | 3, _, e => obtain ⟨rfl, rfl⟩ : b = g (18 + 0) ∧ len = 8 := e; exact ⟨lab 0 (by decide), by decide⟩
  | 4, _, e => obtain ⟨rfl, rfl⟩ : b = g (18 + 1) ∧ len = 32 := e; exact ⟨lab 1 (by decide), by decide⟩
  | 5, _, e => obtain ⟨rfl, rfl⟩ : b = g (18 + 2) ∧ len = 96 := e; exact ⟨lab 2 (by decide), by decide⟩
  | 6, _, e => obtain ⟨rfl, rfl⟩ : b = g (18 + 3) ∧ len = 24 := e; exact ⟨lab 3 (by decide), by decide⟩
  | 7, _, e =>
    obtain ⟨rfl, rfl⟩ : b = g 22 ∧ len = loc := e
    exact ⟨inK_stk hpre.1 (by omega) le_rfl (by rw [t22]; omega) (by rw [t22]) (by rw [t22]; omega), hloc.1⟩
  | 8, _, e =>
    obtain ⟨rfl, rfl⟩ : b = g 23 ∧ len = 8 := e
    exact ⟨inK_stk hpre.1 (by omega) (by omega) (by rw [t23]; omega) (by rw [t23]) (by rw [t23]; omega), by decide⟩
  | 9, _, e => obtain ⟨rfl, rfl⟩ : b = g (24 + 0) ∧ len = 8 := e; exact ⟨obj 0 (by decide), by decide⟩
  | 10, _, e => obtain ⟨rfl, rfl⟩ : b = g (24 + 1) ∧ len = 8 := e; exact ⟨obj 1 (by decide), by decide⟩
  | 11, _, e => obtain ⟨rfl, rfl⟩ : b = g (24 + 2) ∧ len = 24 := e; exact ⟨obj 2 (by decide), by decide⟩
  | 12, _, e => obtain ⟨rfl, rfl⟩ : b = g (24 + 3) ∧ len = 24 := e; exact ⟨obj 3 (by decide), by decide⟩
  | 13, _, e => obtain ⟨rfl, rfl⟩ : b = g (24 + 4) ∧ len = 24 := e; exact ⟨obj 4 (by decide), by decide⟩
  | 14, _, e => obtain ⟨rfl, rfl⟩ : b = g (24 + 5) ∧ len = 24 := e; exact ⟨obj 5 (by decide), by decide⟩
  | 15, _, e => obtain ⟨rfl, rfl⟩ : b = g (24 + 6) ∧ len = 48 := e; exact ⟨obj 6 (by decide), by decide⟩
  | 16, _, e =>
    obtain ⟨rfl, rfl⟩ : b = g 31 ∧ len = 8 := e
    exact ⟨by rw [hB.lb]; exact inK_inp hln hlm hlw, by decide⟩

omit [Host] in
/-- A cut with no region past the base ones. -/
theorem no_new {B : Cut2} (hB : B.rs.length = 17) {g : Nat → BitVec 64} {j : Nat} {b : BitVec 64} {len : Nat}
    (hj : 17 ≤ j) (h : (B.regions g)[j]? = some (b, len)) : False := by
  rw [Cut.regions_get, List.getElem?_eq_none (by omega)] at h; cases h

omit [Host] in
/-- A cut with one region past the base ones. -/
theorem one_new {B : Cut2} {x n : Nat} (hB : B.rs.drop 17 = [(x, n)]) {g : Nat → BitVec 64} {j : Nat}
    {b : BitVec 64} {len : Nat} (hj : 17 ≤ j) (h : (B.regions g)[j]? = some (b, len)) :
    j = 17 ∧ b = g x ∧ len = n := by
  rw [Cut.regions_get] at h
  have e : B.rs[j]? = (B.rs.drop 17)[j - 17]? := by rw [List.getElem?_drop]; congr 1; omega
  rw [e, hB] at h
  match hj' : j - 17, h with
  | 0, h =>
    simp only [List.getElem?_cons_zero, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨by omega, h.1.symm, h.2.symm⟩
  | _ + 1, h => simp at h

/-! ## Memory -/

omit [Host] in
/-- Bytes kept carry `BytesAt`. -/
theorem bytesAt_keep {d d' : DataMem} {a : BitVec 64} {bs : List UInt8} (h : BytesAt d a bs)
    (hk : ∀ i < bs.length, d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) :
    BytesAt d' a bs := fun i hi => by rw [hk i hi]; exact h i hi

/-- **A word of an input, loaded at a cut**: the entry's, while `Bs` holds. -/
theorem load_inp (hpre : FamsPre S pairs rows identity values r identityPairs eq dst index inp m0) (hS : 48 ≤ S)
    {g : Nat → BitVec 64} {d : MachineData} (hB : Bs S (outs pairs rows identity values r identityPairs eq dst index m0) m0 g d) {env : Env} (h0 : env.mem0 = d.dmem)
    {rr o : Nat} {a : BitVec 64} (ha : env.base rr + BitVec.ofNat 64 o = a) (hw : Within inp a 8) {n : Nat}
    (hu : UsizeAt m0.dmem a n) : env.load rr o 8 = BitVec.ofNat 64 n := by
  have hk : UsizeAt env.mem0 (env.base rr + BitVec.ofNat 64 o) n := by
    rw [ha, h0]
    refine ⟨hu.1, bytesAt_keep hu.2 fun i hi => hB.mem _ (inp_not_wr hpre hS (hw i ?_))⟩
    have hl : (LeanVM.Protocol.KeccakHash.wordBytes n.toUInt64).length = 8 := by
      simp [LeanVM.Protocol.KeccakHash.wordBytes]
    omega
  have := NativeRustcProverX64.Transcript.load_word hk.2
  rw [this]
  rfl

/-- A leaf's writes, in the ranges `lim` (`limOk`), are in `Wr`. -/
theorem lim_wr (hpre : FamsPre S pairs rows identity values r identityPairs eq dst index inp m0) (hS : 3840 ≤ S)
    {A : Cut2} {loc : Nat} (hA : A.rs.take 17 = baseRs loc) {g : Nat → BitVec 64} {d : MachineData}
    (hB : Bs S (outs pairs rows identity values r identityPairs eq dst index m0) m0 g d) (hf : Fixed m0 48 g)
    {lim : List (Nat × Nat × Nat)} (hlim : limOk lim = true)
    {a : BitVec 64} (h : InLim (A.envAt k g d) lim a) :
    Wr S (outs pairs rows identity values r identityPairs eq dst index m0) m0 a := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  have hq' := List.all_eq_true.mp hlim q hq
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hq'
  have hst := TaskPre.stack hpre.1
  have scr : (rspOf m0).toNat - S ≤ a.toNat → a.toNat < (rspOf m0).toNat →
      Wr S (outs pairs rows identity values r identityPairs eq dst index m0) m0 a :=
    fun h1 h2 => .inl ((scratch_iff hpre).mpr ⟨h1, h2⟩)
  have get : ∀ j < 17, q.1 = j → b = g ((baseRs loc).getD j (0, 0)).1 := fun j hj e => by
    rw [e] at hb; exact (base_get hA hj hb).1
  rcases hq' with ((⟨e, hh⟩ | ⟨e, hh⟩) | ⟨e, hh⟩) | ⟨e, hh⟩
  · have eb : b = g 17 := get 0 (by decide) e
    have := g17_toNat hpre (by omega) hf
    rw [eb] at h1 h2
    exact scr (by omega) (by omega)
  · have eb : b = g 22 := get 7 (by decide) e
    have := g22_toNat hpre hS hf hB.g22
    rw [eb] at h1 h2
    exact scr (by omega) (by omega)
  · have eb : b = g 23 := get 8 (by decide) e
    have := g23_toNat hpre hS hf hB.g22 hB.g23
    rw [eb] at h1 h2
    exact scr (by omega) (by omega)
  · have eb : b = g Reg64.rdi.idx := get 1 (by decide) e
    rw [eb, hf.regs] at h1 h2
    have hnw : (m0.regs.get64 Reg64.rdi).toNat + 96 ≤ 2 ^ 64 := (res_facts hpre).1
    exact .inr ⟨_, List.mem_cons_self .., (inRange_iff hnw).mpr ⟨by omega, by omega⟩⟩

/-- **The environment's word `j`**, loaded at a cut from `f` on: its object's address. -/
theorem env_word (hpre : FamsPre S pairs rows identity values r identityPairs eq dst index inp m0) (hS : 48 ≤ S)
    {A : Cut2} {loc : Nat} (hA : A.rs.take 17 = baseRs loc) {g : Nat → BitVec 64} {d : MachineData}
    (hB : Bs S (outs pairs rows identity values r identityPairs eq dst index m0) m0 g d) (hf : Fixed m0 48 g)
    {j : Nat} (hj : j < 7) : (Sym.load 2 (8 * j) 8).eval (A.envAt k g d) = objA m0 j := by
  obtain ⟨hob, -, -, -⟩ := objs_pre hpre
  have e4 : (A.envAt k g d).base 2 = reg m0 .rsi := by
    rw [base_of hA (by decide)]; exact hf.regs .rsi
  obtain ⟨hp, -, -, -⟩ := hob j hj
  show Env.load _ 2 (8 * j) 8 = _
  rw [load_inp hpre hS hB rfl (a := off (reg m0 .rsi) (8 * j)) (by rw [e4])
    (fun i hi => by
      have := (envblk_facts hpre).2.2 (8 * j + i) (by omega)
      rwa [off, off, BitVec.add_assoc, ← BitVec.ofNat_add]) hp,
    BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-! ## The step -/

/-- **A leaf at the next cut**, `Bs` carried: the ghosts 18 to 31 kept, the leaf's writes in `Wr`,
the new regions (from 17 on) of the kinds `ks`. The writes' ranges `lim` are the base regions'
(`limB`, checked) and the others' (`limX`, in `Wr` and `B`'s dirty ranges by the caller). -/
theorem fstep (hpre : FamsPre S pairs rows identity values r identityPairs eq dst index inp m0) (hS : 3840 ≤ S)
    {A B : Cut2} {P Q' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    {locA locB : Nat}
    (hA : At2 k m0 48 (Out S m0) (Hw pairs rows identity values r identityPairs eq dst index m0) A P g st)
    (hP : P g st.data → Bs S (outs pairs rows identity values r identityPairs eq dst index m0) m0 g st.data)
    (hAr : A.rs.take 17 = baseRs locA) (hBr : B.rs.take 17 = baseRs locB) (hlocB : 0 < locB ∧ locB ≤ 3784)
    {al : List (Sym × Nat × Int)} (hBal : B.aliases = (.ptr 7 (-8), 8, 0) :: envAl ++ al)
    {bs : List (Sym × Nat)} (hBbd : B.bounds = alignB ++ bs)
    {Sy : SState} {st' : MachineState} (hm : Match (A.envAt k g st.data) Sy st'.data)
    (hpc : st'.pc = Host.addrOf (k + B.i)) {σ : List (Nat × Sym)} {lim : List (Nat × Nat × Nat)}
    (hok : edgeOk2 σ A B 17 Sy lim = true) {limB limX : List (Nat × Nat × Nat)} (hsp : lim = limB ++ limX)
    (hX : ∀ a, InLim (A.envAt k g st.data) limX a →
      Wr S (outs pairs rows identity values r identityPairs eq dst index m0) m0 a ∧
        InLim (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data) B.dirty a)
    (hkeep : (List.range 14).all (fun j => σ.lookup (18 + j) == none) = true)
    (hlim : limOk limB = true) (hcov : (A.dirty ++ limB).all (covered σ [] A B) = true)
    (ks : List Kd) (hks : kindsOk B ks 17 = true) (hks0 : ks.take 17 = ksB)
    (hnew : ∀ j b len, 17 ≤ j → (B.regions (gOf σ (A.envAt k g st.data)))[j]? = some (b, len) →
      InK S inp (outs pairs rows identity values r identityPairs eq dst index m0) labRs m0 (ks.getD j .frm) b len ∧ 0 < len)
    (hal : Bs S (outs pairs rows identity values r identityPairs eq dst index m0) m0 (gOf σ (A.envAt k g st.data))
        st'.data → ∀ q ∈ al, q.1.eval (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data) =
      (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hbd : ∀ q ∈ bs, (q.1.eval (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data)).toNat < q.2)
    (hQ : Q' (gOf σ (A.envAt k g st.data)) st'.data) :
    At2 k m0 48 (Out S m0) (Hw pairs rows identity values r identityPairs eq dst index m0) B
      (fun g d => Bs S (outs pairs rows identity values r identityPairs eq dst index m0) m0 g d ∧ Q' g d) (gOf σ (A.envAt k g st.data)) st' := by
  have hB := hP hA.p
  have hf := hA.fixed
  have h18 := edgeOk2_low hok
  have hv : (A.envAt k g st.data).vars = g := rfl
  have keep : ∀ j, 18 ≤ j → j < 32 → gOf σ (A.envAt k g st.data) j = g j := fun j h1 h2 => by
    have := List.all_eq_true.mp hkeep (j - 18) (List.mem_range.mpr (by omega))
    rw [beq_iff_eq, show 18 + (j - 18) = j by omega] at this
    rw [gOf_keep this]; rfl
  have low : ∀ j < 18, gOf σ (A.envAt k g st.data) j = g j := fun j hj => by rw [gOf_low h18 hj]; rfl
  have hf' : Fixed m0 48 (gOf σ (A.envAt k g st.data)) := hf.of_low low
  have hw : writesWithin Sy lim = true := by
    simp only [edgeOk2, Bool.and_eq_true] at hok; exact hok.1.1.2
  have hB' : Bs S (outs pairs rows identity values r identityPairs eq dst index m0) m0 (gOf σ (A.envAt k g st.data)) st'.data := by
    refine ⟨hm.df.trans hB.df, hB.mem.trans (hm.sameOutside_within hA.wf hw) |>.mono fun a h => ?_,
      by rw [keep 22 (by omega) (by omega), low 17 (by omega)]; exact hB.g22,
      by rw [keep 23 (by omega) (by omega), keep 22 (by omega) (by omega)]; exact hB.g23,
      fun j hj => by rw [keep (18 + j) (by omega) (by omega)]; exact hB.lab j hj,
      fun j hj => by rw [keep (24 + j) (by omega) (by omega)]; exact hB.obj j hj,
      by rw [keep 31 (by omega) (by omega)]; exact hB.lb⟩
    rcases h with h | h
    · exact h
    · rw [hsp] at h
      rcases inLim_append.mp h with h | h
      · exact lim_wr hpre hS hAr hB hf hlim h
      · exact (hX a h).1
  have hk : Kept m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have hksB : ∀ j < 17, ks.getD j .frm = ksB.getD j .frm := fun j hj => by
    rw [← hks0, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take, ite_eq_left_iff.mpr (fun h => absurd hj h)]
  refine hA.next (B := B) hm hpc (σ := σ) (p := 17) (lim := lim) hok
    (fresh_by hpre.1 (labs_ok hpre) (by omega) hk ks hks hnew fun j b len hj h => by
      rw [hksB j hj]; exact base_inK hpre hS hB' hf' hBr hlocB j hj b len h) ?_ ?_
    (fun a h => h.imp_left fun h => by
      rw [hsp, ← List.append_assoc] at h
      rcases inLim_append.mp h with h | h
      · exact covered_all (ex := []) (fun _ _ => rfl) hcov h
      · exact (hX a h).2) ⟨hB', hQ⟩
  · -- the aliases: the return slot's, the environment's objects', `B`'s own
    rw [hBal]
    have hbase : ∀ j < 17, (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data).base j =
        gOf σ (A.envAt k g st.data) ((baseRs locB).getD j (0, 0)).1 := fun j hj => base_of hBr hj
    have hword : ∀ j < 7, (Sym.load 2 (8 * j) 8).eval (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data) =
        objA m0 j := fun j hj => env_word hpre (by omega) hBr hB' hf' hj
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · show (B.envAt k _ st'.data).base 7 + BitVec.ofInt 64 (-8) = (B.envAt k _ st'.data).base 8 + BitVec.ofInt 64 0
      rw [hbase 7 (by decide), hbase 8 (by decide)]
      show gOf σ (A.envAt k g st.data) 22 + _ = gOf σ (A.envAt k g st.data) 23 + _
      rw [hB'.g23, show BitVec.ofInt 64 (-8) = -BitVec.ofNat 64 8 by decide, BitVec.sub_eq_add_neg,
        show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    rcases List.mem_append.mp hq with hq | hq
    swap
    · exact hal hB' q hq
    rw [envAl, List.mem_append, List.mem_singleton] at hq
    rcases hq with hq | rfl
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq
      rw [List.mem_range] at hj
      show (Sym.load 2 (8 * j) 8).eval _ = (B.envAt k _ st'.data).base (9 + j) + BitVec.ofInt 64 0
      rw [hword j hj, hbase (9 + j) (by omega), show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
      have e : ((baseRs locB).getD (9 + j) (0, 0)).1 = 24 + j := by
        interval_cases j <;> rfl
      rw [e, hB'.obj j hj]
    · show (Sym.load 2 (8 * 6) 8).eval _ + BitVec.ofNat 64 72 = (B.envAt k _ st'.data).base 16 + BitVec.ofInt 64 0
      rw [hword 6 (by decide), hbase 16 (by decide), show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
      show _ = gOf σ (A.envAt k g st.data) 31
      rw [hB'.lb]
  · -- the bounds: the local area's and the table's alignment, `B`'s own
    rw [hBbd]
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    swap
    · exact hbd q hq
    have hst := TaskPre.stack hpre.1
    have t22 := g22_toNat hpre hS hf' hB'.g22
    have htal := (const_facts hpre (t := (".LCPI402_0", reduceNibbles ++ reduceNibbles))
      (by simp [consts])).2.2.2.2.2
    have htal' : (Kraken.label! ".LCPI402_0").toBitVec.toNat % 32 = 0 := by
      simpa [tableAlign] using htal
    have hal' : ∀ (r : Nat) (b : BitVec 64) (n : Nat),
        (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data).base r = b → b.toNat % 2 ^ n = 0 → n ≤ 6 →
        ((Sym.bin .and .W64 (.ptr r 0) (.lit (2 ^ n - 1))).eval
          (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data)).toNat < 1 :=
      fun r b n hb hbn hn => by
        show (BinOp.apply .and .W64 ((B.envAt k _ st'.data).base r + BitVec.ofInt 64 0)
          (BitVec.ofNat 64 (2 ^ n - 1))).toNat < 1
        rw [hb]
        simp only [BinOp.apply, NativeRustcX64.Sym.low, ext, BitVec.ofInt_ofNat, BitVec.add_zero, BitVec.setWidth_eq]
        rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by
          have : 2 ^ n ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (by omega); omega),
          Nat.and_two_pow_sub_one_eq_mod]
        omega
    have hb7 : (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data).base 7 = gOf σ (A.envAt k g st.data) 22 :=
      base_of hBr (by decide)
    have hb4 : (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data).base 4 = (Kraken.label! ".LCPI402_0").toBitVec := by
      rw [base_of hBr (by decide)]
      exact hB'.lab 1 (by decide)
    have h16 : (rspOf m0).toNat % 16 = 8 := hpre.1.2.2.1
    simp only [alignB, alignFact, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact hal' 7 _ 4 hb7 (by rw [t22]; omega) (by omega)
    · exact hal' 4 _ 5 hb4 htal' (by omega)
    · exact hal' 4 _ 4 hb4 (by omega) (by omega)

end

end ProverAsm.Bus.X64.Fams
