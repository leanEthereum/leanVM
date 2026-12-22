module

public import ProverAsm.Bus.X64.Fams.Cuts
public import ProverAsm.Bus.X64.Products.Closure.KitTask
public import ProverAsm.Bus.X64.Products.Facts

/-!
# `fold_and_message_scalar`'s task: the entry

The entry cut (`Cut2.entry`: the frame, the result, the environment's block, `memcpy`'s GOT slot,
the constants `.LCPI402_0`, the identity row and `F192::ONE`, the table's words) from `FamsPre`
(`entry_at`).
-/

namespace ProverAsm.Bus.X64.Fams

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64.Products
open ProverAsm.Bus.X64.Products.Closure
open ProverAsm.Model.Gkr

set_option Elab.async false

@[expose] public section

/-- The regions the task writes: the result's 96 bytes at RDI and the rows it publishes. -/
abbrev outs (pairs rows : Nat) (identity : List (Nat × Nat)) (values : Array E) (r : E)
    (identityPairs : List (Nat × Nat)) (eq : SplitEq) (dst : BitVec 64) (index : Nat) (m0 : MachineData) :
    List (BitVec 64 × Nat) :=
  [(reg m0 .rdi, 96), famsOut dst r eq values rows pairs identity identityPairs index]

/-- The constants' labels and bytes, as `productsRodata` holds them. -/
def consts : List (Label × List UInt8) :=
  [(".LCPI402_0", reduceNibbles ++ reduceNibbles), (onesL, wordsLE [1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0]),
    (oneL, wordsLE [1, 0, 0])]

theorem consts_sub : ∀ t ∈ consts, t ∈ productsRodata := by
  simp [consts, productsRodata, gkrRodata, oneL, onesL, oneLabel]

/-- The table's bytes: its words `tab0`, `tab1`, twice. -/
theorem tbl_bytes : ∀ w ∈ tblW, ∀ i < 8,
    (reduceNibbles ++ reduceNibbles)[w.off + i]? =
      some (Sym.byteOf (BitVec.ofNat 64 (match w.v with | .lit n => n | _ => 0)) i) := by
  decide +kernel

section
variable [Host] {S pairs rows : Nat} {identity identityPairs : List (Nat × Nat)} {values : Array E} {r : E}
  {eq : SplitEq} {dst : BitVec 64} {index : Nat} {inp : BitVec 64 → Prop} {m0 : MachineData} {k : Nat}

/-- The entry's ghosts. -/
abbrev g0 (m0 : MachineData) : Nat → BitVec 64 := entryG m0 48 elabs

theorem g0_17 : g0 m0 17 = rspOf m0 - BitVec.ofNat 64 48 := by
  rw [g0, entryG_low (by decide)]; rfl

theorem g0_reg (r : Reg64) : g0 m0 r.idx = m0.regs.get64 r := by
  rw [g0, entryG_low (by cases r <;> decide)]; exact fixedG_reg m0 48 r

theorem g0_lab {j : Nat} (hj : j < elabs.length) :
    g0 m0 (18 + j) = (Kraken.Labels.label! elabs[j].1).toBitVec := by
  unfold g0 entryG
  rw [dite_eq_left ⟨by omega, by omega⟩]
  simp

/-- The entry's regions. -/
theorem entry_regions {d : MachineData} :
    (entry.envAt k (g0 m0) d).regions =
      [(rspOf m0 - BitVec.ofNat 64 48, 56), (reg m0 .rdi, 96), (reg m0 .rsi, 64), (gotAddr "memcpy", 8),
        ((Kraken.label! ".LCPI402_0").toBitVec, 32), ((Kraken.label! onesL).toBitVec, 96),
        ((Kraken.label! oneL).toBitVec, 24)] := by
  show [(g0 m0 17, 56), (g0 m0 5, 96), (g0 m0 4, 64), (g0 m0 (18 + 0), 8), (g0 m0 (18 + 1), 32),
    (g0 m0 (18 + 2), 96), (g0 m0 (18 + 3), 24)] = _
  rw [g0_17, show (5 : Nat) = Reg64.rdi.idx from rfl, g0_reg, show (4 : Nat) = Reg64.rsi.idx from rfl,
    g0_reg, g0_lab (by decide), g0_lab (by decide), g0_lab (by decide), g0_lab (by decide)]
  rfl

/-- A region apart from the stack is apart from the frame and not outer memory. -/
theorem apart_frame (hpre : FamsPre S pairs rows identity values r identityPairs eq dst index inp m0)
    (hS : 48 ≤ S) {b : BitVec 64} {n : Nat} (hap : Apart b n (rspOf m0 - BitVec.ofNat 64 S) (S + 8))
    (hnw : NoWrap b n) :
    Apart b n (rspOf m0 - BitVec.ofNat 64 48) 56 ∧ ∀ j < n, ¬Out S m0 (b + BitVec.ofNat 64 j) := by
  have := (TaskPre.stack hpre.1)
  unfold Apart at hap ⊢
  unfold NoWrap at hnw
  rw [(TaskPre.rsp_sub_toNat hpre.1) le_rfl] at hap
  rw [(TaskPre.rsp_sub_toNat hpre.1) hS]
  refine ⟨by omega, fun j hj => ?_⟩
  rw [(TaskPre.Out_iff hpre.1) hS, toNat_add_ofNat _ _ (by omega)]
  omega

omit [Host] in
/-- The bytes `[a, a + n)` and `[b, b + n')` apart, from `RegionsApart`. -/
theorem apart_of_regionsApart {rs rs' : List (BitVec 64 × Nat)} (h : RegionsApart rs rs') {a b : BitVec 64}
    {n n' : Nat} (ha : (a, n) ∈ rs) (hb : (b, n') ∈ rs') (hna : NoWrap a n) (hnb : NoWrap b n')
    (hn : 0 < n) (hn' : 0 < n') : Apart a n b n' := by
  by_contra hc
  obtain ⟨x, hx1, hx2⟩ := common_of_not_apart hn hn' hc
  exact h x ⟨_, ha, (inRange_iff hna).mpr hx1⟩ ⟨_, hb, (inRange_iff hnb).mpr hx2⟩

/-- Each constant: its bytes, data memory, not wrapping, apart from the stack and from each region
the task writes, aligned. -/
theorem const_facts (hpre : FamsPre S pairs rows identity values r identityPairs eq dst index inp m0)
    {t : Label × List UInt8} (ht : t ∈ consts) :
    BytesAt m0.dmem (Kraken.label! t.1).toBitVec t.2 ∧ Mapped m0.dmem (Kraken.label! t.1).toBitVec t.2.length ∧
      NoWrap (Kraken.label! t.1).toBitVec t.2.length ∧
      Apart (Kraken.label! t.1).toBitVec t.2.length (rspOf m0 - BitVec.ofNat 64 S) (S + 8) ∧
      (∀ q ∈ outs pairs rows identity values r identityPairs eq dst index m0, NoWrap q.1 q.2 → 0 < q.2 →
        Apart (Kraken.label! t.1).toBitVec t.2.length q.1 q.2) ∧
      (Kraken.label! t.1).toBitVec.toNat % tableAlign t.1 = 0 := by
  obtain ⟨htab, hra⟩ := hpre.1.2.2.2.1
  obtain ⟨hb, ⟨hm, hnw, hap⟩, hal⟩ := htab t (consts_sub t ht)
  have hpos : 0 < t.2.length := by
    simp only [consts, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl <;> decide
  exact ⟨hb, hm, hnw, hap, fun q hq hqn hq0 => apart_of_regionsApart hra
    (List.mem_map.mpr ⟨t, consts_sub t ht, rfl⟩) hq hnw hqn hpos hq0, hal⟩

/-- `memcpy`'s GOT slot: data memory, not wrapping, apart from the stack and from each region the
task writes. -/
theorem got_facts (hpre : FamsPre S pairs rows identity values r identityPairs eq dst index inp m0) :
    Mapped m0.dmem (gotAddr "memcpy") 8 ∧ NoWrap (gotAddr "memcpy") 8 ∧
      Apart (gotAddr "memcpy") 8 (rspOf m0 - BitVec.ofNat 64 S) (S + 8) ∧
      ∀ q ∈ outs pairs rows identity values r identityPairs eq dst index m0, Apart (gotAddr "memcpy") 8 q.1 q.2 := by
  have hg := hpre.1.2.2.2.2.1
  obtain ⟨-, hnw, hap, har⟩ := hg.1 "memcpy" (by simp)
  exact ⟨GotAt.mapped hg (by simp), hnw, hap, har⟩

/-- The environment at the entry. -/
theorem env_m0 (hpre : FamsPre S pairs rows identity values r identityPairs eq dst index inp m0) :
    FamsEnvAt inp m0.dmem (reg m0 .rsi) pairs rows identity values r identityPairs eq dst :=
  (TaskPre.env hpre.1)

/-- The environment's block: not wrapping, data memory, within the bytes the task reads. -/
theorem envblk_facts (hpre : FamsPre S pairs rows identity values r identityPairs eq dst index inp m0) :
    NoWrap (reg m0 .rsi) 64 ∧ Mapped m0.dmem (reg m0 .rsi) 64 ∧ Within inp (reg m0 .rsi) 64 := by
  obtain ⟨a, b, c, v, x, ip, e, o, h0, h1, h2, h3, h4, h5, h6, h7, -, -, -, -, -, -, -, -, hnw, -, -, -,
    -, -, -, -, -, hw, -⟩ := env_m0 hpre
  refine ⟨hnw, mapped_words (k := 8) fun w hw => ?_, hw⟩
  match w, hw with
  | 0, _ => exact ⟨_, by rw [show off (reg m0 .rsi) (8 * 0) = reg m0 .rsi by simp [off]]; exact h0⟩
  | 1, _ => exact ⟨_, h1⟩
  | 2, _ => exact ⟨_, h2⟩
  | 3, _ => exact ⟨_, h3⟩
  | 4, _ => exact ⟨_, h4⟩
  | 5, _ => exact ⟨_, h5⟩
  | 6, _ => exact ⟨_, h6⟩
  | 7, _ => exact ⟨_, h7⟩

/-- The result: not wrapping, data memory, apart from the stack. -/
theorem res_facts (hpre : FamsPre S pairs rows identity values r identityPairs eq dst index inp m0) :
    NoWrap (reg m0 .rdi) 96 ∧ Mapped m0.dmem (reg m0 .rdi) 96 ∧
      Apart (reg m0 .rdi) 96 (rspOf m0 - BitVec.ofNat 64 S) (S + 8) := by
  obtain ⟨hm, hnw, hap⟩ := hpre.1.2.2.2.2.2.2.1 _ (List.mem_cons_self ..)
  exact ⟨hnw, hm, hap⟩

/-- The entry's read-only regions. -/
abbrev roRegs (m0 : MachineData) : List (BitVec 64 × Nat) :=
  [(reg m0 .rsi, 64), (gotAddr "memcpy", 8), ((Kraken.label! ".LCPI402_0").toBitVec, 32),
    ((Kraken.label! onesL).toBitVec, 96), ((Kraken.label! oneL).toBitVec, 24)]

/-- Each read-only region of the entry: not wrapping, data memory, apart from the frame and the
result, not outer memory. -/
theorem ro_facts (hpre : FamsPre S pairs rows identity values r identityPairs eq dst index inp m0) (hS : 48 ≤ S)
    {b : BitVec 64} {n : Nat} (hx : (b, n) ∈ roRegs m0) :
    NoWrap b n ∧ Mapped m0.dmem b n ∧ Apart b n (rspOf m0 - BitVec.ofNat 64 48) 56 ∧
      Apart b n (reg m0 .rdi) 96 ∧ ∀ j < n, ¬Out S m0 (b + BitVec.ofNat 64 j) := by
  have hres := res_facts hpre
  have hr0 : (reg m0 .rdi, 96) ∈ outs pairs rows identity values r identityPairs eq dst index m0 :=
    List.mem_cons_self ..
  have fin : ∀ (hnw : NoWrap b n) (hm : Mapped m0.dmem b n)
      (hap : Apart b n (rspOf m0 - BitVec.ofNat 64 S) (S + 8)) (har : Apart b n (reg m0 .rdi) 96),
      NoWrap b n ∧ Mapped m0.dmem b n ∧ Apart b n (rspOf m0 - BitVec.ofNat 64 48) 56 ∧
        Apart b n (reg m0 .rdi) 96 ∧ ∀ j < n, ¬Out S m0 (b + BitVec.ofNat 64 j) :=
    fun hnw hm hap har => ⟨hnw, hm, (apart_frame hpre hS hap hnw).1, har, (apart_frame hpre hS hap hnw).2⟩
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hx
  rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · obtain ⟨hnw, hm, hw⟩ := envblk_facts hpre
    obtain ⟨h1, h2, -⟩ := (TaskPre.within_off hpre.1) hS hw hnw (by decide)
    exact fin hnw hm h1 (h2 _ hr0 hres.1 (show 0 < 96 by decide))
  · obtain ⟨hm, hnw, hap, har⟩ := got_facts hpre
    exact fin hnw hm hap (har _ hr0)
  · obtain ⟨-, hm, hnw, hap, har, -⟩ := const_facts hpre (t := (".LCPI402_0", reduceNibbles ++ reduceNibbles))
      (by simp [consts])
    exact fin hnw hm hap (har _ hr0 hres.1 (show 0 < 96 by decide))
  · obtain ⟨-, hm, hnw, hap, har, -⟩ :=
      const_facts hpre (t := (onesL, wordsLE [1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0])) (by simp [consts])
    exact fin hnw hm hap (har _ hr0 hres.1 (show 0 < 96 by decide))
  · obtain ⟨-, hm, hnw, hap, har, -⟩ := const_facts hpre (t := (oneL, wordsLE [1, 0, 0])) (by simp [consts])
    exact fin hnw hm hap (har _ hr0 hres.1 (show 0 < 96 by decide))

/-- The frame: not wrapping, data memory, not outer memory, apart from the result. -/
theorem frame_facts (hpre : FamsPre S pairs rows identity values r identityPairs eq dst index inp m0)
    (hS : 48 ≤ S) :
    NoWrap (rspOf m0 - BitVec.ofNat 64 48) 56 ∧ Mapped m0.dmem (rspOf m0 - BitVec.ofNat 64 48) 56 ∧
      (∀ j < 56, ¬Out S m0 (rspOf m0 - BitVec.ofNat 64 48 + BitVec.ofNat 64 j)) ∧
      Apart (rspOf m0 - BitVec.ofNat 64 48) 56 (reg m0 .rdi) 96 := by
  have hsf := (TaskPre.stack hpre.1)
  have h48 := (TaskPre.rsp_sub_toNat hpre.1) hS
  have hst := hpre.1.2.1
  obtain ⟨-, -, hap⟩ := res_facts hpre
  unfold Apart at hap ⊢
  rw [(TaskPre.rsp_sub_toNat hpre.1) le_rfl] at hap
  refine ⟨by unfold NoWrap; rw [h48]; omega, fun j hj => ?_, fun j hj => ?_, by rw [h48]; omega⟩
  · have e : rspOf m0 - BitVec.ofNat 64 48 + BitVec.ofNat 64 j =
        rspOf m0 - BitVec.ofNat 64 S + BitVec.ofNat 64 (S - 48 + j) := by
      apply BitVec.eq_of_toNat_eq
      rw [toNat_add_ofNat _ _ (by rw [h48]; omega),
        toNat_add_ofNat _ _ (by rw [(TaskPre.rsp_sub_toNat hpre.1) le_rfl]; omega), h48,
        (TaskPre.rsp_sub_toNat hpre.1) le_rfl]
      omega
    rw [e]
    exact hst.2.2 _ (by omega)
  · rw [(TaskPre.Out_iff hpre.1) hS, toNat_add_ofNat _ _ (by rw [h48]; omega), h48]
    omega

/-- **The entry's environment is well formed.** -/
theorem entry_wf (hpre : FamsPre S pairs rows identity values r identityPairs eq dst index inp m0)
    (hS : 48 ≤ S) : (entry.envAt k (g0 m0) m0).WFRo := by
  have hr := entry_regions (k := k) (m0 := m0) (d := m0)
  have hfr := frame_facts hpre hS
  have hres := res_facts hpre
  have hro := fun b n hx => ro_facts (m0 := m0) hpre hS (b := b) (n := n) hx
  have mem : ∀ (r : Nat) b n, (entry.envAt k (g0 m0) m0).regions[r]? = some (b, n) →
      (r = 0 ∧ (b, n) = (rspOf m0 - BitVec.ofNat 64 48, 56)) ∨ (r = 1 ∧ (b, n) = (reg m0 .rdi, 96)) ∨
        (2 ≤ r ∧ (b, n) ∈ roRegs m0) := fun r b n h => by
    rw [hr] at h
    match r, h with
    | 0, h => exact .inl ⟨rfl, (Option.some.inj h).symm⟩
    | 1, h => exact .inr (.inl ⟨rfl, (Option.some.inj h).symm⟩)
    | r + 2, h => exact .inr (.inr ⟨by omega, List.mem_of_getElem? h⟩)
  have ro : (entry.envAt k (g0 m0) m0).roRegions = [2, 3, 4, 5, 6] := rfl
  refine ⟨fun r b n h => ?_, fun r b n h => ?_, fun r r' b b' n n' hw hne h h' => ?_⟩
  · rcases mem r b n h with ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, hx⟩ <;> (try simp only [Prod.mk.injEq] at e) <;>
      (try obtain ⟨rfl, rfl⟩ := e)
    · exact hfr.1
    · exact hres.1
    · exact (hro b n hx).1
  · rcases mem r b n h with ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, hx⟩ <;> (try simp only [Prod.mk.injEq] at e) <;>
      (try obtain ⟨rfl, rfl⟩ := e)
    · exact hfr.2.1
    · exact hres.2.1
    · exact (hro b n hx).2.1
  · rw [ro] at hw
    have sym : ∀ {a b : BitVec 64} {n n' : Nat}, Apart a n b n' →
        b.toNat + n' ≤ a.toNat ∨ a.toNat + n ≤ b.toNat := fun h => by unfold Apart at h; omega
    rcases mem r b n h with ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨h2, -⟩
    · simp only [Prod.mk.injEq] at e; obtain ⟨rfl, rfl⟩ := e
      rcases mem r' b' n' h' with ⟨rfl, -⟩ | ⟨-, e'⟩ | ⟨-, hx'⟩
      · exact absurd rfl hne
      · simp only [Prod.mk.injEq] at e'; obtain ⟨rfl, rfl⟩ := e'
        exact hfr.2.2.2
      · exact sym (hro b' n' hx').2.2.1
    · simp only [Prod.mk.injEq] at e; obtain ⟨rfl, rfl⟩ := e
      rcases mem r' b' n' h' with ⟨-, e'⟩ | ⟨rfl, -⟩ | ⟨-, hx'⟩
      · simp only [Prod.mk.injEq] at e'; obtain ⟨rfl, rfl⟩ := e'
        exact sym hfr.2.2.2
      · exact absurd rfl hne
      · exact sym (hro b' n' hx').2.2.2.1
    · exfalso; apply hw; simp only [List.mem_cons, List.not_mem_nil, or_false]
      have : r < 7 := by
        have := (List.getElem?_eq_some_iff.mp h).1
        rw [hr] at this; simpa using this
      omega

/-- **At the entry.** -/
theorem entry_at (hpre : FamsPre S pairs rows identity values r identityPairs eq dst index inp m0)
    (hS : 48 ≤ S) {H : (Nat → BitVec 64) → BitVec 64 → Prop} :
    At2 k m0 48 (Out S m0) H entry (fun _ d => d.df = false) (g0 m0) ⟨m0, Host.addrOf k⟩ := by
  have hg := hpre.1.2.2.2.2.1
  refine At2.entry2 (entry_wf hpre hS) (fun w hw j hj => ?_) (fun r b n h j hj => ?_) hpre.1.1
  · have hb0 : (entry.envAt k (g0 m0) m0).base 3 = gotAddr "memcpy" :=
      entry_label_base (lw := gotW) (j := 0) (by decide)
    have hb1 : (entry.envAt k (g0 m0) m0).base 4 = (Kraken.label! ".LCPI402_0").toBitVec :=
      entry_label_base (lw := gotW) (j := 1) (by decide)
    simp only [gotW, gotWords, List.mapIdx_cons, List.mapIdx_nil, List.cons_append, List.nil_append,
      List.mem_cons] at hw
    rcases hw with rfl | hw
    · show m0.dmem.get? ((entry.envAt k (g0 m0) m0).base 3 + BitVec.ofNat 64 (0 + j)) = _
      rw [hb0, Nat.zero_add]
      exact hg.byte (by simp) hj
    · have hw' : w ∈ tblW := hw
      have hw4 : w.r = 4 ∧ w.n = 8 := by
        simp only [tblW, List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩
      show m0.dmem.get? ((entry.envAt k (g0 m0) m0).base w.r + BitVec.ofNat 64 (w.off + j)) =
        some (Sym.byteOf (w.v.eval (entry.envAt k (g0 m0) m0)) j)
      rw [hw4.1]
      rw [hw4.2] at hj
      have hbyte := tbl_bytes w hw' j hj
      have hv : w.v.eval (entry.envAt k (g0 m0) m0) =
          BitVec.ofNat 64 (match w.v with | .lit n => n | _ => 0) := by
        simp only [tblW, List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl | rfl | rfl <;> rfl
      rw [hv, hb1]
      obtain ⟨hlt, heq⟩ := List.getElem?_eq_some_iff.mp hbyte
      obtain ⟨htb, -⟩ := const_facts hpre (t := (".LCPI402_0", reduceNibbles ++ reduceNibbles)) (by simp [consts])
      rw [htb _ hlt, heq]
      rfl
  have h' : (entry.envAt k (g0 m0) m0).regions[r]? = some (b, n) := h
  rw [entry_regions] at h'
  match r, h' with
  | 0, h' => cases h'; exact (frame_facts hpre hS).2.2.1 j hj
  | 1, h' =>
    cases h'
    obtain ⟨hnw, -, hap⟩ := res_facts hpre
    exact (apart_frame hpre hS hap hnw).2 j hj
  | r + 2, h' => exact (ro_facts hpre hS (List.mem_of_getElem? h')).2.2.2.2 j hj

end

end

end ProverAsm.Bus.X64.Fams
