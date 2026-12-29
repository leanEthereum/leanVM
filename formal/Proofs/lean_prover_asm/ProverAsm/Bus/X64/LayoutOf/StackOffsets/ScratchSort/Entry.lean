module

public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.ScratchSort.Next
public import Elf.X64.Sym.Cfg.Got

/-!
# A sort of `v` with a scratch: its entry

The entry cut (`entryGot F [] ["memcpy"]`: the frame, `memcpy`'s GOT slot) holds at the entry
(`entry_at`); a region of the function's own bytes, read only, is `RegionOk` (`mine_ok`, `got_ok`);
`v` and the scratch are kept by a leaf from a cut with no born region (`vs_leaf`, `v_leaf`).
-/

namespace ProverAsm.Bus.X64.LayoutOf.StackOffsets.ScratchSort

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Whir

set_option Elab.async false

@[expose] public section

/-- The entry's ghosts, the frame `F` bytes and `memcpy`'s GOT slot. -/
abbrev g0 [Kraken.Labels] (F : Nat) (m0 : MachineData) : Nat → BitVec 64 := entryG m0 F (gotLabs ["memcpy"])

theorem entry_ro (F : Nat) : (Cut2.entryGot F [] ["memcpy"]).ro = [1] := rfl
theorem entry_born (F : Nat) : (Cut2.entryGot F [] ["memcpy"]).born = [] := rfl

section
variable [Host] {rt : Runtime} {S F : Nat} {σ : RtState} {xs : List Nat}
  {rm : List (BitVec 64 × Nat)} {m0 : MachineData} {k : Nat}

theorem base_of {B : Cut2} {g : Nat → BitVec 64} {d : MachineData} {r j n : Nat}
    (h : B.rs[r]? = some (j, n)) : (B.envAt k g d).base r = g j := by
  refine Env.base_eq (n := n) ?_
  show (B.regions g)[r]? = _
  rw [Cut.regions_get, h]; rfl

theorem g0_reg (r : Reg64) : g0 F m0 r.idx = m0.regs.get64 r := by
  rw [g0, entryG_low (by cases r <;> decide)]; exact fixedG_reg m0 F r

theorem g0_17 : g0 F m0 17 = rspOf m0 - BitVec.ofNat 64 F := by
  rw [g0, entryG_low (by decide)]; rfl

theorem g0_18 : g0 F m0 18 = gotAddr "memcpy" := by
  unfold g0 entryG
  rw [dite_eq_left ⟨by decide, by simp [gotLabs]⟩]
  rfl

/-- The GOT slot's region: read only, the function's own bytes. -/
theorem got_ok (hb : Base rt S σ xs rm m0) {B : Cut2} (h1 : 1 ∈ B.ro) (h1' : 1 ∉ B.born) :
    RegionOk F σ S m0 B 1 (gotAddr "memcpy") 8 := by
  obtain ⟨hgot, -⟩ := hb.got (syms := ["memcpy"]) (by decide)
  exact .inr (.inl ⟨h1, h1', by decide, (hgot.1 "memcpy" (List.mem_singleton_self _)).2.1,
    fun _ hi => hb.got_mine (by simp [runtimeSyms]) hi⟩)

/-- A region of the function's own bytes, read only. -/
theorem mine_ok (hb : Base rt S σ xs rm m0) {B : Cut2} {r : Nat} {x : BitVec 64 × Nat}
    (hx : x ∈ rm) (hn : 0 < x.2) (hr : r ∈ B.ro) (hr' : r ∉ B.born) : RegionOk F σ S m0 B r x.1 x.2 :=
  .inr (.inl ⟨hr, hr', hn, (hb.regions.1 x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))).1.1,
    fun _ hi => hb.mine hx hi⟩)

/-- **At the entry.** -/
theorem entry_at (hb : Base rt S σ xs rm m0) (hS : F ≤ S) :
    At2 k m0 F (Out F σ S m0) (Hv m0) (Cut2.entryGot F [] ["memcpy"])
      (Pq F rt σ S m0 (Cut2.entryGot F [] ["memcpy"]) (fun g _ => g 18 = gotAddr "memcpy")) (g0 F m0)
      ⟨m0, Host.addrOf k⟩ := by
  obtain ⟨hgot, -⟩ := hb.got (syms := ["memcpy"]) (by decide)
  have hreg : RegsOk F σ S m0 (Cut2.entryGot F [] ["memcpy"]) (g0 F m0) := fun r b n hbr => by
    match r, hbr with
    | 0, hbr =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbr).symm
      rw [g0_17]; exact frame_regionOk (by rw [entry_ro]; decide) (by rw [entry_born]; decide)
    | 1, hbr =>
      have hbr' : (g0 F m0 18, 8) = (b, n) := Option.some.inj hbr
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hbr'
      rw [g0_18]; exact got_ok hb (by rw [entry_ro]; decide) (by rw [entry_born]; decide)
    | r + 2, hbr => cases hbr
  have hba : BornApart (Cut2.entryGot F [] ["memcpy"]) (g0 F m0) := fun r _ _ _ _ _ _ hr => by cases hr
  have hfr := fresh_of hb hS (p := 0) (d := m0) (Kept.toRel fun _ h => h) hreg hba
  have hwf : ((Cut2.entryGot F [] ["memcpy"]).envAt k (g0 F m0) m0).WFRo :=
    ⟨fun r b n hb => (hfr r (Nat.zero_le _) b n hb).2.1,
      fun r b n hb => (hfr r (Nat.zero_le _) b n hb).1,
      fun r r' b b' n n' hro hne hb hb' => (hfr r (Nat.zero_le _) b n hb).2.2.1 r' b' n' (Ne.symm hne)
        hb' (.inl hro)⟩
  exact At2.entry2 hwf
    (entryGot_words (rest := []) (syms := ["memcpy"]) (ret := 0)
      (fun _ hl _ hi => hgot.byte hl hi))
    (fun r b n hr i hi => (hfr r (Nat.zero_le _) b n hr).2.2.2.1 (by rw [entry_born]; simp) i hi)
    ⟨hb.2.2.2.2.2.2.1, hb.1.2.1, hreg, hba, g0_18⟩

/-- **`v`'s and the scratch's bytes across a leaf** from a cut with no born region. -/
theorem vs_leaf (hb : Base rt S σ xs rm m0) (hS : F ≤ S) {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    {Sy : SState} (hA : At2 k m0 F (Out F σ S m0) (Hv m0) A P g st (rtRel σ.own)) (hc : FrameCut F A)
    (hbn : A.born = []) (hm : Match (A.envAt k g st.data) Sy st'.data)
    (hw : writesWithin Sy (writable F A) = true) {a : BitVec 64} (ha : VS m0 a) :
    st'.data.dmem.get? a = st.data.dmem.get? a :=
  hm.sameOutside_within hA.wf hw a fun h => by
    rw [writable, hbn, List.map_nil] at h
    exact (VS.ok (F := F) hb ha).2.1 (dirty_frame hA hc h |>.ok hb hS).1

/-- `v` holds `ys` after a leaf from a cut with no born region where it did. -/
theorem v_leaf (hb : Base rt S σ xs rm m0) (hS : F ≤ S) {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    {Sy : SState} (hA : At2 k m0 F (Out F σ S m0) (Hv m0) A P g st (rtRel σ.own)) (hc : FrameCut F A)
    (hbn : A.born = []) (hm : Match (A.envAt k g st.data) Sy st'.data)
    (hw : writesWithin Sy (writable F A) = true) {ys : List Nat} (hl : ys.length = xs.length)
    (hv : UsizesAt st.data.dmem (reg m0 .rdi) ys) :
    UsizesAt st'.data.dmem (reg m0 .rdi) ys := by
  have hn := hb.2.2.1
  have hnw := hb.v_region.1.1
  unfold NoWrap at hnw
  refine StackOffsets.UsizesAt.of_eq hv fun i hi => vs_leaf hb hS hA hc hbn hm hw (.inl ?_)
  rw [inRange_iff hnw, toNat_add_ofNat _ _ (by omega), hn]
  omega

end

end

end ProverAsm.Bus.X64.LayoutOf.StackOffsets.ScratchSort
