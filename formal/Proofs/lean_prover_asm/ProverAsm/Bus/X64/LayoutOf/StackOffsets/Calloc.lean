module

public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.LoopKit

/-!
# `stack_offsets`: what its calls of the runtime share

`call_apart`: a callee of the runtime, entered 80 bytes below the entry's RSP, writes none of a
cut's regions (the entry's, and a part of a buffer the function allocated). `calloc_pc`: after
`calloc(8 n, 1)`, `pc`'s facts, from the order's buffer before the call. `UsizesAt.set`: a word
stored among `usize`s, the others kept.
-/

namespace ProverAsm.Bus.X64.LayoutOf.StackOffsets

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Whir ProverAsm.Model.Layout
open ProverAsm.Bus.X64 (RtAt NewBlk)

set_option Elab.async false

@[expose] public section

/-- A `usize` of zero bytes is `0`. -/
theorem usizeAt_zero {d : DataMem} {a : BitVec 64} (h : ∀ i < 8, d.get? (a + BitVec.ofNat 64 i) = some 0) :
    UsizeAt d a 0 := by
  have := ProverAsm.Bus.X64.usizeAt_of_bytes (d := d) (a := a) (x := 0#64) fun i hi => by
    rw [h i hi]; congr 1; simp [byteOf]
  simpa using this

/-- `usize`s of zero bytes are zeros. -/
theorem usizesAt_zeros {d : DataMem} {p : BitVec 64} {n : Nat} (hnw : NoWrap p (8 * n))
    (h : BytesAt d p (List.replicate (8 * n) 0)) : UsizesAt d p (List.replicate n 0) := by
  refine ⟨by simpa using hnw, fun i hi => ?_⟩
  simp only [List.length_replicate] at hi
  rw [List.getElem_replicate]
  refine usizeAt_zero fun t ht => ?_
  rw [off, addr_add]
  have := h (8 * i + t) (by simp; omega)
  rwa [List.getElem_replicate] at this

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {sizes : List Nat}
  {m0 : MachineData} {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
  {st : MachineState}

/-- **A callee of the runtime misses a cut's regions**: the entry's, and region 10, a part of a
buffer the function allocated. -/
theorem call_apart (hpre : StackOffsetsPre rt S σ0 sizes m0) (hS : 80 ≤ S) (hSr : Sr + 80 ≤ S)
    (hA : At2 k m0 80 (Out σ0 S m0) (Hp σ0 m0) c P g st) (hrs : ∀ r < 10, c.rs[r]? = rs0[r]?)
    (hcl : c.labels = labels0) (hlen : c.rs.length ≤ 11) {σ : RtState} {d1 : MachineData}
    (hrt : RtAt rt σ0 m0 σ d1) (hrsp : rspOf d1 = rspOf m0 - BitVec.ofNat 64 80)
    (h10 : ∀ (b : BitVec 64) (n : Nat), (c.regions g)[10]? = some (b, n) → ∀ i < n,
      (σ0.own (b + BitVec.ofNat 64 i) ∨ Unm m0 (b + BitVec.ofNat 64 i)) ∧ ¬σ.own (b + BitVec.ofNat 64 i))
    {G : BitVec 64 → Prop}
    (hG : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (c.regions g)[r]? = some (b, n) → ∀ i < n,
      ¬G (b + BitVec.ofNat 64 i))
    (r : Nat) (b : BitVec 64) (n : Nat) (hr : (c.envAt k g st.data).regions[r]? = some (b, n))
    (i : Nat) (hi : i < n) :
    ¬(σ.own (b + BitVec.ofNat 64 i) ∨ scratch d1 Sr (b + BitVec.ofNat 64 i) ∨ G (b + BitVec.ofNat 64 i)) := by
  have hr' : (c.regions g)[r]? = some (b, n) := hr
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  have h80 := ProverAsm.Commit.X64.toNat_sub_ofNat (x := rspOf m0) (n := 80) (by omega)
  rintro (h | h | h)
  · by_cases hr10 : r < 10
    · rcases List.mem_cons.mp (std_mem hA hrs hcl hr10 hr') with he | hmem
      · simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        have hfr : (rspOf m0 - BitVec.ofNat 64 80 + BitVec.ofNat 64 i).toNat =
            (rspOf m0).toNat - 80 + i := by rw [toNat_add_ofNat _ _ (by omega), h80]
        exact frame_not_own hpre hS hrt (by rw [hfr]; omega) (by rw [hfr]; omega) h
      · exact mine_not_own hrt (((rest_facts hpre).1 _ hmem).2.2 i hi) h
    · have : r = 10 := by
        have := regions_lt (B := c.toCut) hr'
        omega
      subst this
      exact (h10 b n hr' i hi).2 h
  · obtain ⟨-, hlt, hsr⟩ := callee_scratch hpre hSr hrsp h
    by_cases hr10 : r < 10
    · rcases List.mem_cons.mp (std_mem hA hrs hcl hr10 hr') with he | hmem
      · simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        have hfr : (rspOf m0 - BitVec.ofNat 64 80 + BitVec.ofNat 64 i).toNat =
            (rspOf m0).toNat - 80 + i := by rw [toNat_add_ofNat _ _ (by omega), h80]
        rw [hfr] at hlt; omega
      · exact (((rest_facts hpre).1 _ hmem).2.2 i hi).2.2 hsr
    · have : r = 10 := by
        have := regions_lt (B := c.toCut) hr'
        omega
      subst this
      obtain ⟨hm, ho⟩ := stack_ok hpre hsr
      rcases (h10 b n hr' i hi).1 with h | h
      · exact ho h
      · unfold Unm at h; rw [Option.isNone_iff_eq_none.mp h] at hm; cases hm
  · exact hG r b n hr' i hi h

omit [Host] in
/-- `usize`s in memory that agrees on their bytes. -/
theorem UsizesAt.of_eq {d d' : DataMem} {p : BitVec 64} {ns : List Nat} (h : UsizesAt d p ns)
    (he : ∀ i < 8 * ns.length, d'.get? (p + BitVec.ofNat 64 i) = d.get? (p + BitVec.ofNat 64 i)) :
    UsizesAt d' p ns :=
  ⟨h.1, fun i hi => ProverAsm.Bus.X64.UsizeAt.of_eq (h.2 i hi) fun t ht => by
    rw [off, addr_add]; exact he _ (by omega)⟩

omit [Host] in
/-- **A word stored** among `usize`s, the others kept. -/
theorem UsizesAt.set {d d' : DataMem} {b : BitVec 64} {l : List Nat} {i v : Nat}
    (h : UsizesAt d b l) (hw : UsizeAt d' (b + BitVec.ofNat 64 (8 * i)) v)
    (he : ∀ t < 8 * l.length, (t < 8 * i ∨ 8 * i + 8 ≤ t) →
      d'.get? (b + BitVec.ofNat 64 t) = d.get? (b + BitVec.ofNat 64 t)) :
    UsizesAt d' b (l.set i v) := by
  refine ⟨by simpa using h.1, fun i' hi' => ?_⟩
  rw [List.length_set] at hi'
  by_cases hii : i' = i
  · subst hii
    rw [List.getElem_set_self]
    exact hw
  · rw [List.getElem_set_ne (fun h => hii h.symm)]
    refine ProverAsm.Bus.X64.UsizeAt.of_eq (h.2 i' hi') fun t ht => ?_
    rw [off, addr_add]
    exact he _ (by omega) (by omega)

omit [Host] in
/-- **After `calloc(8 n, 1)`**: `pc`'s facts, the order's buffer kept. -/
theorem calloc_pc [Kraken.Labels] {σ1 : RtState} {d1 d2 : MachineData} {g' : Nat → BitVec 64}
    (hrt1 : RtAt rt σ0 m0 σ1 d1) (hlive : σ1.live = (g' 26, 8 * sizes.length) :: σ0.live)
    (hnb : NewBlk σ0 m0 σ1 d1 (g' 26) (8 * sizes.length)) (h0 : g' 26 ≠ 0)
    (h8 : (g' 26).toNat % 8 = 0) (hord : UsizesAt d1.dmem (g' 26) (offsetsOrder sizes))
    (h27 : (g' 27).toNat = 8 * sizes.length) (hn : 0 < sizes.length)
    (hrdi : (reg d1 .rdi).toNat = 8 * sizes.length) (hrsi : (reg d1 .rsi).toNat = 1)
    (hk0 : Kept m0.dmem d1.dmem)
    (hscr : ∀ i < 8 * sizes.length, ¬scratch d1 Sr (g' 26 + BitVec.ofNat 64 i))
    (hpost : CallocPost rt Sr σ1 d1 d2) (hdf2 : d2.df = false) (h32 : g' 32 = reg d2 .rax) :
    PPc rt σ0 m0 sizes g' d2 := by
  obtain ⟨σ2, hal, hz⟩ := hpost
  have hp := hal.1
  have hk12 : Kept d1.dmem d2.dmem := hp.1.2
  have hlen : (offsetsOrder sizes).length = sizes.length := by simp [offsetsOrder]
  have hrdsi : (reg d1 .rdi).toNat * (reg d1 .rsi).toNat = 8 * sizes.length := by
    rw [hrdi, hrsi, Nat.mul_one]
  have hnot2 : ∀ i < 8 * sizes.length, ¬σ2.own (g' 26 + BitVec.ofNat 64 i) := fun i hi ho => by
    rcases hp.2.2.2.2.1 _ ho with h | h | h
    · exact (hnb.2.2 i hi).2 h
    · have := hnb.1 i hi; rw [Option.isNone_iff_eq_none.mp h] at this; cases this
    · exact h
  have hrt2 : RtAt rt σ0 m0 σ2 d2 := ⟨hp.2.1, ⟨hp.2.2.1, hp.2.2.2.2.2⟩, fun a h => by
    rcases hp.2.2.2.2.1 a h with h | h | h
    · exact hrt1.2.2 a h
    · exact .inr (ProverAsm.Commit.X64.unm_of_kept hk0 h)
    · exact h.elim⟩
  have hord2 : UsizesAt d2.dmem (g' 26) (offsetsOrder sizes) := UsizesAt.of_eq hord fun i hi => by
    rw [hlen] at hi
    refine hp.2.2.2.1 _ fun h => ?_
    rcases h with h | h | h | h
    · exact (hnb.2.2 i hi).2 h
    · exact hscr i hi h
    · exact h
    · have := hnb.1 i hi; rw [Option.isNone_iff_eq_none.mp h] at this; cases this
  refine ⟨hdf2, h27, hn, hord2, σ2, hrt2,
    ⟨fun i hi => hk12 _ (hnb.1 i hi), hnb.2.1, fun i hi => ⟨(hnb.2.2 i hi).1, hnot2 i hi⟩⟩, h0, h8, ?_⟩
  rw [h32]
  rcases hal.2 with ⟨hq, hl⟩ | ⟨hq, hH, hal8, hl⟩
  · exact .inl ⟨hq, by rw [hl, hlive]⟩
  · rw [hrdsi] at hH hal8 hl hz
    obtain ⟨-, hzb⟩ := hz hq
    refine .inr ⟨hq, by rw [hl, hlive], ⟨hH.1, hH.2.1, fun i hi => ⟨?_, (hH.2.2 i hi).2.1⟩⟩,
      hal8 3 (by decide) (by omega), usizesAt_zeros hH.2.1 hzb⟩
    rcases (hH.2.2 i hi).1 with h | h | h
    · exact hrt1.2.2 _ h
    · exact .inr (ProverAsm.Commit.X64.unm_of_kept hk0 h)
    · exact h.elim

end

end

end ProverAsm.Bus.X64.LayoutOf.StackOffsets
