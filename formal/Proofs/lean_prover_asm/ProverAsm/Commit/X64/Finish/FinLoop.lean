module

public import ProverAsm.Commit.X64.Finish.FinEntry

/-!
# `MerkleBuilder::finish`: what the flags' loop and its exits share

`fso_tail`: the memory a leaf of `finish` leaves, when it writes the frame and the result
(`FSame`). `byte_cond`: the machine's test of a flag byte. `fres`: the result's words a leaf wrote.
`fregion_h`: the regions of `h`, `l` and `rv`.
-/

namespace ProverAsm.Commit.X64.Finish

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Model.Merkle ProverAsm.Contract.Commit.Merkle
open ProverAsm.Bus.X64.Coarsen (load_usize df_leaf usize_leaf)

set_option Elab.async false

@[expose] public section

/-- The machine's test of a byte: `test %sil, %sil` after `movzbl`. -/
theorem byte_cond (v : BitVec 64) :
    CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (UnOp.apply (.zext .W8) .W32 v) (UnOp.apply (.zext .W8) .W32 v))
      (BitVec.ofNat 64 0) = (v.setWidth 8 == 0) := by
  simp only [CmpOp.apply, BinOp.apply, UnOp.apply, low, ext, BitVec.and_self]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.truncate_eq_setWidth,
    Width.bits]
  omega

/-- A byte's test, by its value. -/
theorem byte_ne {b : UInt8} :
    ((BitVec.ofNat 64 b.toNat).setWidth 8 == 0) = false ↔ b ≠ 0 := by
  have hb := b.toNat_lt
  constructor
  · intro h hb0
    subst hb0
    simp at h
  · intro h
    rw [beq_eq_false_iff_ne]
    intro he
    apply h
    have := congrArg BitVec.toNat he
    simp at this
    exact UInt8.toNat_inj.mp (by simpa using this)

/-- A ranges' list of the frame below its return address and the result. -/
def FrRes (lim : List (Nat × Nat × Nat)) : Bool :=
  lim.all fun q => (q.1 == 0 && decide (q.2.2 ≤ 64)) || (q.1 == 1 && decide (q.2.2 ≤ 40))

section
variable [Host] {k : Nat} {rt : Runtime} {S lanes : Nat} {σ0 : RtState} {st : Builder}
  {np up : BitVec 64} {ups : List (BitVec 64)} {fp : Option (BitVec 64 × Nat)} {m0 : MachineData}
  {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {s s' : MachineState}
  {rel : Option (BitVec 64 → Prop)}

/-- A byte of ranges of the frame and the result. -/
theorem inLim_fr (h : FinishPre rt S lanes σ0 st np up ups fp m0) (hS : 64 ≤ S)
    (hA : AtF k m0 64 σ0 S (Xf st np) c P g s rel) (hrs0 : c.rs[0]? = some (17, 72))
    (hrs1 : c.rs[1]? = some (5, 40)) {lim : List (Nat × Nat × Nat)} (hl : FrRes lim = true)
    {a : BitVec 64} (ha : InLim (c.envAt k g s.data) lim a) :
    scratch m0 S a ∨ InRange (reg m0 .rdi) 40 a := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := ha
  have hq' := List.all_eq_true.mp hl q hq
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hq'
  rcases hq' with ⟨h0, hhi⟩ | ⟨h1', hhi⟩
  · exact .inl (inLim_scratch (fpre_rt h) hS hA hrs0 (l := [(0, q.2.1, q.2.2)]) (by simp; omega)
      ⟨(0, q.2.1, q.2.2), List.mem_singleton_self _, b, sz, h0 ▸ hb, h1, h2⟩)
  · have hb' : (c.regions g)[q.1]? = some (b, sz) := hb
    rw [h1', Cut.regions_get, hrs1] at hb'
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb'
    obtain ⟨rfl, rfl⟩ := hb'
    have h5 : g 5 = reg m0 .rdi := hA.fixed.regs .rdi
    obtain ⟨⟨hnwq, -⟩, -⟩ := fRs_off h (r := (reg m0 .rdi, cutTreeBytes)) List.mem_cons_self
    rw [h5] at h1 h2
    unfold NoWrap at hnwq
    simp only [cutTreeBytes] at hnwq hhi
    refine .inr ((inRange_iff hnwq).mpr ⟨by omega, by omega⟩)

/-- **The memory a leaf leaves**, writing the frame and the result. -/
theorem fso_tail (h : FinishPre rt S lanes σ0 st np up ups fp m0) (hS : 64 ≤ S)
    (hA : AtF k m0 64 σ0 S (Xf st np) c P g s rel) (hrs0 : c.rs[0]? = some (17, 72))
    (hrs1 : c.rs[1]? = some (5, 40)) {lim : List (Nat × Nat × Nat)} (hl : FrRes (c.dirty ++ lim) = true)
    {d : MachineData}
    (hso : SameOutside m0.dmem d.dmem (fun q => InLim (c.envAt k g s.data) (c.dirty ++ lim) q ∨
      (fun _ _ => False) g q ∨ OutF σ0 S 64 m0 (Xf st np) q ∨ Unm m0 q)) :
    FSame S σ0 st np m0 d :=
  hso.mono fun a ha => by
    rcases ha with ha | ha | ha | ha
    · exact (inLim_fr h hS hA hrs0 hrs1 hl ha).elim .inl fun h => .inr (.inl h)
    · exact ha.elim
    · exact .inr (.inr (.inl ha))
    · exact .inr (.inr (.inr ha))

/-- A leaf keeps a byte of the nodes' buffer, writing the frame and the result. -/
theorem np_leaf (h : FinishPre rt S lanes σ0 st np up ups fp m0) (hS : 64 ≤ S)
    (hA : AtF k m0 64 σ0 S (Xf st np) c P g s rel) (hrs0 : c.rs[0]? = some (17, 72))
    (hrs1 : c.rs[1]? = some (5, 40)) {Sy : SState} (hm : Match (c.envAt k g s.data) Sy s'.data)
    {lim : List (Nat × Nat × Nat)} (hw : writesWithin Sy lim = true) (hl : FrRes lim = true)
    {i : Nat} (hi : i < 32 * lenOf st) :
    s'.data.dmem.get? (np + BitVec.ofNat 64 i) = s.data.dmem.get? (np + BitVec.ofNat 64 i) := by
  refine hm.sameOutside_within hA.wf hw _ fun hin => ?_
  rcases inLim_fr h hS hA hrs0 hrs1 hl hin with hs | hq
  · exact xf_off h (xf_mem hi (nb_lt h)) (scratch_ret hs)
  · obtain ⟨⟨hnwX, -⟩, -⟩ := fRs_off h (r := (np, 32 * lenOf st)) (by simp [builderRegions])
    obtain ⟨⟨hnwq, -⟩, -⟩ := fRs_off h (r := (reg m0 .rdi, cutTreeBytes)) List.mem_cons_self
    exact not_inRange_of_apart hnwX hnwq
      (apart_symm ((fRs_pw h).1 (np, 32 * lenOf st) (by simp [builderRegions]))) hi hq

/-- The regions of a cut whose regions are the entry's first four. -/
theorem fregion_h (h : FinishPre rt S lanes σ0 st np up ups fp m0)
    (hA : AtF k m0 64 σ0 S (Xf st np) c P g s rel)
    (hrs : c.rs.take 4 = [(17, 72), (5, 40), (4, 328), (18, 8)])
    (hl : c.S.labels.lookup (gotLabel "realloc") = some 3) {d : MachineData} {r : Nat}
    (hr : r < 4) {b : BitVec 64} {n : Nat} (hb : (c.envAt k g d).regions[r]? = some (b, n)) :
    RegOk σ0 S m0 (Xf st np) 64 b n := by
  have hb' : (c.rs.take 4)[r]?.map (fun p => (g p.1, p.2)) = some (b, n) := by
    rw [List.getElem?_take_of_lt hr]; exact (Cut.regions_get c.toCut g r).symm.trans hb
  rw [hrs] at hb'
  have h17 := base17 hA
  have h5 : g 5 = reg m0 .rdi := hA.fixed.regs .rdi
  have h4 : g 4 = reg m0 .rsi := hA.fixed.regs .rsi
  have h18 : g 18 = gotAddr "realloc" := got_ghost hA (r := 3)
    (by rw [← List.getElem?_take_of_lt (show 3 < 4 by decide), hrs]; rfl) hl
  apply fregs_ok h
  match r, hb' with
  | 0, hb' => simp only [List.getElem?_cons_zero, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb'
              obtain ⟨rfl, rfl⟩ := hb'; rw [h17]; simp
  | 1, hb' => simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
                Option.some.injEq, Prod.mk.injEq] at hb'
              obtain ⟨rfl, rfl⟩ := hb'; rw [h5]; simp
  | 2, hb' => simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
                Option.some.injEq, Prod.mk.injEq] at hb'
              obtain ⟨rfl, rfl⟩ := hb'; rw [h4]; simp
  | 3, hb' => simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
                Option.some.injEq, Prod.mk.injEq] at hb'
              obtain ⟨rfl, rfl⟩ := hb'; rw [h18]; simp

/-- A builder's word, loaded at a cut whose region 2 is the builder. -/
theorem fload_p (h : FinishPre rt S lanes σ0 st np up ups fp m0) (hS : 64 ≤ S)
    (hA : AtF k m0 64 σ0 S (Xf st np) c P g s rel) (hc : DirtyF 64 c = true)
    (hrs2 : c.rs[2]? = some (4, 328)) {o v : Nat} (ho : o + 8 ≤ 328)
    (hu : UsizeAt m0.dmem (off (reg m0 .rsi) o) v) :
    (c.envAt k g s.data).load 2 o 8 = BitVec.ofNat 64 v := by
  have hb2 : (c.envAt k g s.data).regions[2]? = some (reg m0 .rsi, 328) := by
    show (c.regions g)[2]? = _
    rw [Cut.regions_get, hrs2]
    simp only [Option.map_some]
    rw [show g 4 = reg m0 .rsi from hA.fixed.regs .rsi]
  exact load_mine (fpre_rt h) hS hA hc hb2 hu (p_mine8 h ho)

end

end

end ProverAsm.Commit.X64.Finish
