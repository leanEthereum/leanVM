module

public import ProverAsm.Bus.X64.VFold.Facts

/-!
# `vertical::fold`'s task: the entry

The entry cut (`Cut2.entry`: the frame, the result, the environment's block, `memcpy`'s and
`memset`'s GOT slots, the constants `.LCPI400_0`, `.LCPI400_1`, `F192::ONE`) from `VFoldPre`
(`entry_at`).
-/

namespace ProverAsm.Bus.X64.VFold

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64.Products
open ProverAsm.Model.Gkr ProverAsm.Contract.Bus.Callees

set_option Elab.async false

@[expose] public section

/-- The constants' labels and bytes, as `productsRodata` holds them. -/
def consts : List (Label × List UInt8) :=
  [(".LCPI400_0", wordsLE [1]), (".LCPI400_1", reduceNibbles ++ reduceNibbles), (oneL, wordsLE [1, 0, 0])]

theorem consts_sub : ∀ t ∈ consts, t ∈ productsRodata := by
  simp [consts, productsRodata, gkrRodata, oneL, oneLabel]

section
variable [Host] {R : LaneReps} {S : Nat} {inputs : Fin 3 → Vertical.Input} {r : E} {eq : SplitEq}
  {dst : Fin 3 → BitVec 64} {i : Nat} {inp : BitVec 64 → Prop} {m0 : MachineData} {k : Nat}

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
      [(rspOf m0 - BitVec.ofNat 64 48, 56), (reg m0 .rdi, 288), (reg m0 .rsi, 56),
        (gotAddr "memcpy", 8), (gotAddr "memset", 8),
        ((Kraken.label! ".LCPI400_0").toBitVec, 8), ((Kraken.label! ".LCPI400_1").toBitVec, 32),
        ((Kraken.label! oneL).toBitVec, 24)] := by
  show [(g0 m0 17, 56), (g0 m0 5, 288), (g0 m0 4, 56), (g0 m0 (18 + 0), 8), (g0 m0 (18 + 1), 8),
    (g0 m0 (18 + 2), 8), (g0 m0 (18 + 3), 32), (g0 m0 (18 + 4), 24)] = _
  rw [g0_17, show (5 : Nat) = Reg64.rdi.idx from rfl, g0_reg, show (4 : Nat) = Reg64.rsi.idx from rfl,
    g0_reg, g0_lab (by decide), g0_lab (by decide), g0_lab (by decide), g0_lab (by decide),
    g0_lab (by decide)]
  rfl

/-- A region apart from the stack is apart from the frame and not outer memory. -/
theorem apart_frame (hpre : VFoldPre R S inputs r eq dst i inp m0) (hS : 48 ≤ S) {b : BitVec 64}
    {n : Nat} (hap : Apart b n (rspOf m0 - BitVec.ofNat 64 S) (S + 8)) (hnw : NoWrap b n) :
    Apart b n (rspOf m0 - BitVec.ofNat 64 48) 56 ∧ ∀ j < n, ¬Out S m0 (b + BitVec.ofNat 64 j) := by
  have := stack_facts hpre
  unfold Apart at hap ⊢
  unfold NoWrap at hnw
  rw [rsp_sub_toNat hpre le_rfl] at hap
  rw [rsp_sub_toNat hpre hS]
  refine ⟨by omega, fun j hj => ?_⟩
  rw [Out_iff hpre hS, toNat_add_ofNat _ _ (by omega)]
  omega

omit [Host] in
/-- The bytes `[a, a + n)` and `[b, b + n')` apart, from `RegionsApart`. -/
theorem apart_of_regionsApart {rs rs' : List (BitVec 64 × Nat)} (h : RegionsApart rs rs') {a b : BitVec 64}
    {n n' : Nat} (ha : (a, n) ∈ rs) (hb : (b, n') ∈ rs') (hna : NoWrap a n) (hnb : NoWrap b n')
    (hn : 0 < n) (hn' : 0 < n') : Apart a n b n' := by
  by_contra hc
  obtain ⟨x, hx1, hx2⟩ := common_of_not_apart hn hn' hc
  exact h x ⟨_, ha, (inRange_iff hna).mpr hx1⟩ ⟨_, hb, (inRange_iff hnb).mpr hx2⟩

/-- Each constant: its bytes, not wrapping, data memory, apart from the stack and from each region
the task writes, aligned. -/
theorem const_facts (hpre : VFoldPre R S inputs r eq dst i inp m0) {t : Label × List UInt8}
    (ht : t ∈ consts) :
    BytesAt m0.dmem (Kraken.label! t.1).toBitVec t.2 ∧ Mapped m0.dmem (Kraken.label! t.1).toBitVec t.2.length ∧
      NoWrap (Kraken.label! t.1).toBitVec t.2.length ∧
      Apart (Kraken.label! t.1).toBitVec t.2.length (rspOf m0 - BitVec.ofNat 64 S) (S + 8) ∧
      (∀ q ∈ outs inputs dst i m0, NoWrap q.1 q.2 → 0 < q.2 →
        Apart (Kraken.label! t.1).toBitVec t.2.length q.1 q.2) ∧
      (Kraken.label! t.1).toBitVec.toNat % tableAlign t.1 = 0 := by
  obtain ⟨-, -, -, ⟨htab, hra⟩, -⟩ := pre_parts hpre
  obtain ⟨hb, ⟨hm, hnw, hap⟩, hal⟩ := htab t (consts_sub t ht)
  have hpos : 0 < t.2.length := by
    simp only [consts, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl <;> decide
  exact ⟨hb, hm, hnw, hap, fun q hq hqn hq0 => apart_of_regionsApart hra
    (List.mem_map.mpr ⟨t, consts_sub t ht, rfl⟩) hq hnw hqn hpos hq0, hal⟩

/-- `memcpy`'s and `memset`'s GOT slots: not wrapping, data memory, apart from the stack and from
each region the task writes. -/
theorem got_facts (hpre : VFoldPre R S inputs r eq dst i inp m0) {l : Label}
    (hl : l ∈ ["memcpy", "memset"]) :
    Mapped m0.dmem (gotAddr l) 8 ∧ NoWrap (gotAddr l) 8 ∧
      Apart (gotAddr l) 8 (rspOf m0 - BitVec.ofNat 64 S) (S + 8) ∧
      ∀ q ∈ outs inputs dst i m0, Apart (gotAddr l) 8 q.1 q.2 := by
  have hg := (pre_parts hpre).2.2.2.2.1
  obtain ⟨-, hnw, hap, har⟩ := hg.1 l hl
  exact ⟨GotAt.mapped hg hl, hnw, hap, har⟩

/-- The environment's block: not wrapping, data memory, within the bytes the task reads. -/
theorem envblk_facts (hpre : VFoldPre R S inputs r eq dst i inp m0) :
    NoWrap (reg m0 .rsi) 56 ∧ Mapped m0.dmem (reg m0 .rsi) 56 ∧ Within inp (reg m0 .rsi) 56 := by
  obtain ⟨tv, e, n, o, i', x, q, tp, h0, h1, h2, h3, h4, h5, h6, -, hnw, -, -, -, -, -, -, -, -, hw,
    -⟩ := env_m0 hpre
  refine ⟨hnw, mapped_words (k := 7) fun w hw => ?_, hw⟩
  match w, hw with
  | 0, _ => exact ⟨_, by rw [show off (reg m0 .rsi) (8 * 0) = reg m0 .rsi by simp [off]]; exact h0⟩
  | 1, _ => exact ⟨_, h1⟩
  | 2, _ => exact ⟨_, h2⟩
  | 3, _ => exact ⟨_, h3⟩
  | 4, _ => exact ⟨_, h4⟩
  | 5, _ => exact ⟨_, h5⟩
  | 6, _ => exact ⟨_, h6⟩

/-- The result: not wrapping, data memory, apart from the stack. -/
theorem res_facts (hpre : VFoldPre R S inputs r eq dst i inp m0) :
    NoWrap (reg m0 .rdi) 288 ∧ Mapped m0.dmem (reg m0 .rdi) 288 ∧
      Apart (reg m0 .rdi) 288 (rspOf m0 - BitVec.ofNat 64 S) (S + 8) := by
  obtain ⟨hm, hnw, hap⟩ := (pre_parts hpre).2.2.2.2.2.2.1 _ (List.mem_cons_self ..)
  exact ⟨hnw, hm, hap⟩

/-- Each read-only region of the entry: not wrapping, data memory, apart from the frame and the
result, not outer memory. -/
theorem ro_facts (hpre : VFoldPre R S inputs r eq dst i inp m0) (hS : 48 ≤ S) {b : BitVec 64} {n : Nat}
    (hx : (b, n) ∈ [(reg m0 .rsi, 56), (gotAddr "memcpy", 8), (gotAddr "memset", 8),
        ((Kraken.label! ".LCPI400_0").toBitVec, 8), ((Kraken.label! ".LCPI400_1").toBitVec, 32),
        ((Kraken.label! oneL).toBitVec, 24)]) :
    NoWrap b n ∧ Mapped m0.dmem b n ∧ Apart b n (rspOf m0 - BitVec.ofNat 64 48) 56 ∧
      Apart b n (reg m0 .rdi) 288 ∧ ∀ j < n, ¬Out S m0 (b + BitVec.ofNat 64 j) := by
  have hres := res_facts hpre
  have hr0 : (reg m0 .rdi, 288) ∈ outs inputs dst i m0 := List.mem_cons_self ..
  have fin : ∀ (hnw : NoWrap b n) (hm : Mapped m0.dmem b n)
      (hap : Apart b n (rspOf m0 - BitVec.ofNat 64 S) (S + 8)) (har : Apart b n (reg m0 .rdi) 288),
      NoWrap b n ∧ Mapped m0.dmem b n ∧ Apart b n (rspOf m0 - BitVec.ofNat 64 48) 56 ∧
        Apart b n (reg m0 .rdi) 288 ∧ ∀ j < n, ¬Out S m0 (b + BitVec.ofNat 64 j) :=
    fun hnw hm hap har => ⟨hnw, hm, (apart_frame hpre hS hap hnw).1, har, (apart_frame hpre hS hap hnw).2⟩
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hx
  rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · obtain ⟨hnw, hm, hw⟩ := envblk_facts hpre
    obtain ⟨h1, h2, -⟩ := within_off hpre hS hw hnw (by decide)
    exact fin hnw hm h1 (h2 _ hr0 hres.1 (show 0 < 288 by decide))
  · obtain ⟨hm, hnw, hap, har⟩ := got_facts hpre (l := "memcpy") (by simp)
    exact fin hnw hm hap (har _ hr0)
  · obtain ⟨hm, hnw, hap, har⟩ := got_facts hpre (l := "memset") (by simp)
    exact fin hnw hm hap (har _ hr0)
  · obtain ⟨-, hm, hnw, hap, har, -⟩ := const_facts hpre (t := (".LCPI400_0", wordsLE [1])) (by simp [consts])
    exact fin hnw hm hap (har _ hr0 hres.1 (show 0 < 288 by decide))
  · obtain ⟨-, hm, hnw, hap, har, -⟩ :=
      const_facts hpre (t := (".LCPI400_1", reduceNibbles ++ reduceNibbles)) (by simp [consts])
    exact fin hnw hm hap (har _ hr0 hres.1 (show 0 < 288 by decide))
  · obtain ⟨-, hm, hnw, hap, har, -⟩ := const_facts hpre (t := (oneL, wordsLE [1, 0, 0])) (by simp [consts])
    exact fin hnw hm hap (har _ hr0 hres.1 (show 0 < 288 by decide))

/-- The frame: not wrapping, data memory, not outer memory, apart from the result. -/
theorem frame_facts (hpre : VFoldPre R S inputs r eq dst i inp m0) (hS : 48 ≤ S) :
    NoWrap (rspOf m0 - BitVec.ofNat 64 48) 56 ∧ Mapped m0.dmem (rspOf m0 - BitVec.ofNat 64 48) 56 ∧
      (∀ j < 56, ¬Out S m0 (rspOf m0 - BitVec.ofNat 64 48 + BitVec.ofNat 64 j)) ∧
      Apart (rspOf m0 - BitVec.ofNat 64 48) 56 (reg m0 .rdi) 288 := by
  have hsf := stack_facts hpre
  have h48 := rsp_sub_toNat hpre hS
  have hst := (pre_parts hpre).2.1
  obtain ⟨-, -, hap⟩ := res_facts hpre
  unfold Apart at hap ⊢
  rw [rsp_sub_toNat hpre le_rfl] at hap
  refine ⟨by unfold NoWrap; rw [h48]; omega, fun j hj => ?_, fun j hj => ?_, by rw [h48]; omega⟩
  · have e : rspOf m0 - BitVec.ofNat 64 48 + BitVec.ofNat 64 j =
        rspOf m0 - BitVec.ofNat 64 S + BitVec.ofNat 64 (S - 48 + j) := by
      apply BitVec.eq_of_toNat_eq
      rw [toNat_add_ofNat _ _ (by rw [h48]; omega), toNat_add_ofNat _ _ (by rw [rsp_sub_toNat hpre le_rfl]; omega),
        h48, rsp_sub_toNat hpre le_rfl]
      omega
    rw [e]
    exact hst.2.2 _ (by omega)
  · rw [Out_iff hpre hS, toNat_add_ofNat _ _ (by rw [h48]; omega), h48]
    omega

/-- **The entry's environment is well formed.** -/
theorem entry_wf (hpre : VFoldPre R S inputs r eq dst i inp m0) (hS : 48 ≤ S) :
    (entry.envAt k (g0 m0) m0).WFRo := by
  have hr := entry_regions (k := k) (m0 := m0) (d := m0)
  have hfr := frame_facts hpre hS
  have hres := res_facts hpre
  have hro := fun b n hx => ro_facts (m0 := m0) hpre hS (b := b) (n := n) hx
  have mem : ∀ (r : Nat) b n, (entry.envAt k (g0 m0) m0).regions[r]? = some (b, n) →
      (r = 0 ∧ (b, n) = (rspOf m0 - BitVec.ofNat 64 48, 56)) ∨ (r = 1 ∧ (b, n) = (reg m0 .rdi, 288)) ∨
        (2 ≤ r ∧ (b, n) ∈ [(reg m0 .rsi, 56), (gotAddr "memcpy", 8), (gotAddr "memset", 8),
          ((Kraken.label! ".LCPI400_0").toBitVec, 8), ((Kraken.label! ".LCPI400_1").toBitVec, 32),
          ((Kraken.label! oneL).toBitVec, 24)]) := fun r b n h => by
    rw [hr] at h
    match r, h with
    | 0, h => exact .inl ⟨rfl, (Option.some.inj h).symm⟩
    | 1, h => exact .inr (.inl ⟨rfl, (Option.some.inj h).symm⟩)
    | r + 2, h => exact .inr (.inr ⟨by omega, List.mem_of_getElem? h⟩)
  have ro : (entry.envAt k (g0 m0) m0).roRegions = [2, 3, 4, 5, 6, 7] := rfl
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
      have : r < 8 := by
        have := (List.getElem?_eq_some_iff.mp h).1
        rw [hr] at this; simpa using this
      omega

/-- **At the entry.** -/
theorem entry_at (hpre : VFoldPre R S inputs r eq dst i inp m0) (hS : 48 ≤ S)
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} :
    At2 k m0 48 (Out S m0) H entry (fun _ d => d.df = false) (g0 m0) ⟨m0, Host.addrOf k⟩ := by
  have hg := (pre_parts hpre).2.2.2.2.1
  refine At2.entry2 (entry_wf hpre hS) (fun w hw j hj => ?_) (fun r b n h j hj => ?_) (pre_parts hpre).1
  · have hb0 : (entry.envAt k (g0 m0) m0).base 3 = gotAddr "memcpy" :=
      entry_label_base (lw := gotWords 2 ["memcpy", "memset"]) (j := 0) (by decide)
    have hb1 : (entry.envAt k (g0 m0) m0).base 4 = gotAddr "memset" :=
      entry_label_base (lw := gotWords 2 ["memcpy", "memset"]) (j := 1) (by decide)
    simp only [gotWords, List.mapIdx_cons, List.mapIdx_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hw
    rcases hw with rfl | rfl
    · show m0.dmem.get? ((entry.envAt k (g0 m0) m0).base 3 + BitVec.ofNat 64 (0 + j)) = _
      rw [hb0, Nat.zero_add]
      exact hg.byte (by simp) hj
    · show m0.dmem.get? ((entry.envAt k (g0 m0) m0).base 4 + BitVec.ofNat 64 (0 + j)) = _
      rw [hb1, Nat.zero_add]
      exact hg.byte (by simp) hj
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

end ProverAsm.Bus.X64.VFold
