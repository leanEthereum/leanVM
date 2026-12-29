module

public import ProverAsm.Bus.X64.LayoutTables.AddScaled.Facts
public import ProverAsm.Bus.X64.LayoutOf.DyingNext.Kit
public import ProverAsm.Bus.X64.LayoutOf.DropForms.Keys

/-!
# `Form::add_scaled`: the edges' kit

Shared by every step of the function. `next_as`: `At2.next` between two of its cuts, the frame grown by
`covered`. `fresh_other`: ranges of `other`'s tree's blocks, read-only and not born, are new at an edge.
`world_leaf`: `World` across a leaf whose writes are on the frame. `other_load`, `other_word`: a load
from a range of `other`'s tree's blocks is the entry's word there.
-/

namespace ProverAsm.Bus.X64.LayoutTables.AddScaled

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutTables ProverAsm.Bus.X64.LayoutTables.Frame ProverAsm.Model.Layout.Verifier
open ProverAsm.Bus.X64.LayoutOf.DyingNext (load_usize load_word base_of nodeBlocks)

set_option Elab.async false

@[expose] public section

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {f g : FormRs} {tf tg : Option Node}
  {m0 : MachineData} {A B : Cut2} {P P' : (Nat → BitVec 64) → MachineData → Prop} {g' : Nat → BitVec 64}
  {st st' : MachineState}

/-- **A leaf at a cut** of the function: the frame grows by `covered`. -/
theorem next_as (hA : At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) A P g' st (rtRel σ0.own)) {Sy : SState}
    (hm : Match (A.envAt k g' st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + B.i))
    {σ : List (Nat × Sym)} {p : Nat} {lim : List (Nat × Nat × Nat)}
    (hok : edgeOk2 σ A B p Sy lim = true) (hcov : (A.dirty ++ lim).all (covered σ [] A B) = true)
    (hfr : Fresh2 m0 st'.data (Out 368 (xs0 m0 tf) σ0 S m0) B (gOf σ (A.envAt k g' st.data)) p)
    (hal : ∀ q ∈ B.aliases, q.1.eval (B.envAt k (gOf σ (A.envAt k g' st.data)) st'.data) =
      (B.envAt k (gOf σ (A.envAt k g' st.data)) st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hbd : ∀ q ∈ B.bounds,
      (q.1.eval (B.envAt k (gOf σ (A.envAt k g' st.data)) st'.data)).toNat < q.2)
    (hP : P' (gOf σ (A.envAt k g' st.data)) st'.data) :
    At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) B P' (gOf σ (A.envAt k g' st.data)) st' (rtRel σ0.own) :=
  hA.next hm hpc hok hfr hal hbd
    (fun _ h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) hcov h)) .inr) hP

/-- **A leaf at a cut** (`At2.next`) where a dirty byte of `A` that is neither `B`'s nor in the heap part is
outer memory or was not data memory at the entry: a born region the leaf leaves behind. -/
theorem next_out {Out : BitVec 64 → Prop} {H H' : (Nat → BitVec 64) → BitVec 64 → Prop}
    (hA : At2 k m0 368 Out H A P g' st (rtRel σ0.own)) {Sy : SState}
    (hm : Match (A.envAt k g' st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + B.i))
    {σ : List (Nat × Sym)} {p : Nat} {lim : List (Nat × Nat × Nat)}
    (hok : edgeOk2 σ A B p Sy lim = true)
    (hfr : Fresh2 m0 st'.data Out B (gOf σ (A.envAt k g' st.data)) p)
    (hal : ∀ q ∈ B.aliases, q.1.eval (B.envAt k (gOf σ (A.envAt k g' st.data)) st'.data) =
      (B.envAt k (gOf σ (A.envAt k g' st.data)) st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hbd : ∀ q ∈ B.bounds,
      (q.1.eval (B.envAt k (gOf σ (A.envAt k g' st.data)) st'.data)).toNat < q.2)
    (hcov : ∀ a, InLim (A.envAt k g' st.data) (A.dirty ++ lim) a ∨ H g' a →
      InLim (B.envAt k (gOf σ (A.envAt k g' st.data)) st'.data) B.dirty a ∨
        H' (gOf σ (A.envAt k g' st.data)) a ∨ Out a ∨ Unm m0 a)
    (hP : P' (gOf σ (A.envAt k g' st.data)) st'.data) :
    At2 k m0 368 Out H' B P' (gOf σ (A.envAt k g' st.data)) st' (rtRel σ0.own) := by
  simp only [edgeOk2, Bool.and_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hfx, hr⟩, hvr⟩, hw⟩, hinh⟩, hro⟩, hlim⟩, hbo⟩, hlo⟩ := hok
  have hv : GOk σ [] (A.envAt k g' st.data) (gOf σ (A.envAt k g' st.data)) := fun _ _ => rfl
  have hk := hm.kept_ro hA.wf
  have hwf := hA.wf
  refine ⟨hpc, hA.fixed.of_low fun j hj => by simp only [gOf, fixed_sv hfx hj]; rfl,
    wf_inherit2 hv hA.wf hinh hro
      (fun r' b nA hA' => .inr fun i hi => hk _ (hwf.mapped r' b nA hA' i hi)) hfr,
    Cut2.match_of (fun q hq => regOk_eval hv hm (List.all_eq_true.mp hr q hq))
      (fun w hw' i hi => by
        obtain ⟨r', b, nA, -, -, -, hb, hby⟩ := wordOk_bytes hv hm (List.all_eq_true.mp hw w hw')
        rw [hb]
        exact hby i hi)
      (labels_inherit hv (fun l r h => hA.m.labels l r h) hlo) hal
      (fun p hp => vregOk_eval hv hm (List.all_eq_true.mp hvr p hp)) hbd,
    hA.kept.trans hk, ?_, outer_inherit hv hA.outer hinh hbo hfr,
    born_inherit hv hA.born hinh hbo hfr, hP⟩
  refine (hA.frame.trans (hm.sameOutside_within hA.wf hlim)).mono fun a h => ?_
  rcases h with (h | h | h | h) | h
  · exact hcov a (.inl (inLim_append.mpr (.inl h)))
  · exact hcov a (.inr h)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr h))
  · exact hcov a (.inl (inLim_append.mpr (.inr h)))

/-- **Ranges of `other`'s tree's blocks, new at a cut** `B` whose regions from `p` on they are
(read-only, not born), and whose regions not read-only are the frame and `self`. -/
theorem fresh_other (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : 368 ≤ S) {gB : Nat → BitVec 64}
    {d : MachineData} (hk : KeptRel (rtRel σ0.own) m0.dmem d.dmem) (hc : Std0 B = true)
    (h17 : gB 17 = rspOf m0 - BitVec.ofNat 64 368) (h5 : gB 5 = reg m0 .rdi) {p : Nat}
    (hnro : ∀ r, r < B.rs.length → r ∉ B.ro → r = 0 ∨ r = 5)
    (hreg : ∀ r, p ≤ r → ∀ b n, (B.regions gB)[r]? = some (b, n) → r ∈ B.ro ∧ r ∉ B.born ∧ 0 < n ∧
      ∃ t ∈ formBlocks tg, ∃ o, o + n ≤ t.2 ∧ b = t.1 + BitVec.ofNat 64 o) :
    Fresh2 m0 d (Out 368 (xs0 m0 tf) σ0 S m0) B gB p := by
  have hC := ctx hpre hS
  obtain ⟨-, hd, -, hst, -⟩ := pre_apart hpre
  intro r hr b n hb
  obtain ⟨hro, hborn, hn, t, ht, o, hon, rfl⟩ := hreg r hr b n hb
  have htg : t ∈ formBlocks tf ++ formBlocks tg := List.mem_append_right _ ht
  obtain ⟨-, hmap, hnw, hno, -, -⟩ := blk_ok hpre htg
  unfold NoWrap at hnw
  have hbo : (t.1 + BitVec.ofNat 64 o).toNat = t.1.toNat + o := toNat_add_ofNat _ _ (by omega)
  refine ⟨fun i hi => hk.getRt (by rw [addr_add]; exact hno _ (by omega)) (by rw [addr_add]; exact hmap _ (by omega)),
      by unfold NoWrap; omega,
    fun r2 b2 n2 hne hb2 hro2 => ?_, fun _ i hi => ?_, fun h => absurd h hborn⟩
  · have hr2 := hnro r2 (regions_lt (B := B.toCut) hb2) (hro2.resolve_left (not_not.mpr hro))
    rw [Cut.regions_get] at hb2
    rcases hr2 with rfl | rfl
    · rw [rs_get hc (by decide)] at hb2
      simp only [rs0, List.getElem?_cons_zero, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb2
      obtain ⟨rfl, rfl⟩ := hb2
      have hapF := apart_frame hC (apart_symm (hst t htg))
      rw [← h17] at hapF
      unfold Apart at hapF ⊢
      rw [hbo]
      omega
    · rw [rs_get hc (by decide)] at hb2
      simp only [rs0, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
        Option.some.injEq, Prod.mk.injEq] at hb2
      obtain ⟨rfl, rfl⟩ := hb2
      have hap := hd t (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ htg))
      rw [← h5] at hap
      unfold Apart at hap ⊢
      rw [hbo]
      omega
  · have := other_mine hpre hS (.inr ht) (i := o + i) (by omega)
    rw [← addr_add] at this
    exact this.not_out hC

omit [Host] in
/-- A `Std0` cut's region 0 is the frame's. -/
theorem rs0_of_std {c : Cut2} (hc : Std0 c = true) : c.rs[0]? = some (17, 376) := by
  rw [rs_get hc (by decide)]; rfl

/-- A byte of a leaf's ranges on the frame is a frame byte. -/
theorem frame_of_lim (hA : At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) A P g' st (rtRel σ0.own))
    (hc : A.rs[0]? = some (17, 376)) (hS : 368 ≤ S) (hC : Ctx rt 368 S (xs0 m0 tf) σ0 m0)
    {lim : List (Nat × Nat × Nat)} (hl : lim.all (fun q => q.1 == 0 && decide (q.2.2 ≤ 376)) = true)
    {a : BitVec 64} (ha : InLim (A.envAt k g' st.data) lim a) :
    (rspOf m0).toNat - 368 ≤ a.toNat ∧ a.toNat < (rspOf m0).toNat + 8 := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := ha
  have hq' := List.all_eq_true.mp hl q hq
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hq'
  have hb' : (A.regions g')[q.1]? = some (b, sz) := hb
  rw [hq'.1, Cut.regions_get, hc] at hb'
  simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb'
  obtain ⟨rfl, rfl⟩ := hb'
  obtain ⟨hS0, -⟩ := hC.stack
  rw [base17 hA, rsp_sub (by omega)] at h1 h2
  omega

/-- **The world across a leaf** whose writes are on the frame, from a cut whose region 0 is the frame. -/
theorem world_leaf0 (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : 368 ≤ S)
    (hA : At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) A P g' st (rtRel σ0.own))
        (hc : A.rs[0]? = some (17, 376))
    {Sy : SState} (hm : Match (A.envAt k g' st.data) Sy st'.data) {lim : List (Nat × Nat × Nat)}
    (hw : writesWithin Sy lim = true) (hl : lim.all (fun q => q.1 == 0 && decide (q.2.2 ≤ 376)) = true)
    {σ : RtState} {fc : FormRs} {n : Option Node} {xs : List (BitVec 64 × Nat)}
    (hW : World rt σ0 m0 tf σ fc n xs st.data) : World rt σ0 m0 tf σ fc n xs st'.data := by
  have hC := ctx hpre hS
  obtain ⟨hrt, hdf, hfa, hso, hsw, hnew, hpw, hht⟩ := hW
  have hs := hm.sameOutside_within hA.wf hw
  have hk := hm.kept_ro hA.wf
  have hfr := fun a (ha : InLim (A.envAt k g' st.data) lim a) => frame_of_lim hA hc hS hC hl ha
  -- a frame byte is data memory at the entry, not the runtime's, not outer memory
  have hok := fun a ha => frame_ok hC (hfr a ha).1 (hfr a ha).2
  have hxs : ∀ a, InLim (A.envAt k g' st.data) lim a → ¬InRegions (xs0 m0 tf) a := fun a ha hx =>
    (hok a ha).2.2 (.inr (.inr hx))
  have hblk : ∀ a, InLim (A.envAt k g' st.data) lim a → ¬InRegions (formBlocks n) a := fun a ha hx => by
    obtain ⟨b, hb, i, hi, rfl⟩ := InRegions.cases hx
    rcases hnew b (List.mem_append_left _ hb) with hb | hb
    · exact hxs _ ha ⟨b, List.mem_cons_of_mem _ hb, Clone.inRange_add hi⟩
    · rcases (hb.2.2 i hi).1 with ho | hu
      · exact (hok _ ha).2.1 ho
      · have hm0 := (hok _ ha).1
        unfold Unm at hu
        rw [Option.isNone_iff_eq_none.mp hu] at hm0
        cases hm0
  have hself : ∀ a, InLim (A.envAt k g' st.data) lim a → ¬InRange (reg m0 .rdi) 24 a := fun a ha hx =>
    hxs a ha ⟨_, List.mem_cons_self, hx⟩
  have hHk : HeightsAt st.data.dmem (reg m0 .rdi) 1 0 → HeightsAt st'.data.dmem (reg m0 .rdi) 1 0 := ?_
  refine ⟨hrt.frame hs hk (holeKept_of_match hm hA.wf rfl) (fun a ha => frame_not_own hC hrt (hfr a ha).1 (hfr a ha).2)
      (fun l hl' t ht ha => hC.pre.2.2.2.2.2 l hl' t ht (frame_stack hC (hfr _ ha).1 (hfr _ ha).2)),
    by rw [df_leaf hm]; exact hdf,
    formAt_congr hfa fun p hp => hs p fun hr => hp fun h => h.elim (hself p hr) (hblk p hr),
    hso, hsw, fun b hb => (hnew b hb).imp id fun h => h.kept hk, hpw,
    fun h0 => (hht.1 h0).imp_left hHk, fun h0 => (hht.2.1 h0).imp_left hHk, hht.2.2⟩
  intro h i hi
  obtain ⟨v, hv, hle⟩ := h i hi
  obtain rfl : i = 0 := by omega
  exact ⟨v, Clone.usizeAt_congr hs hv fun j hj hr => hself _ hr (word_in (by omega) hj), hle⟩

/-- **The world across a leaf** whose writes are on the frame. -/
theorem world_leaf (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : 368 ≤ S)
    (hA : At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) A P g' st (rtRel σ0.own)) (hc : Std0 A = true)
    {Sy : SState} (hm : Match (A.envAt k g' st.data) Sy st'.data) {lim : List (Nat × Nat × Nat)}
    (hw : writesWithin Sy lim = true) (hl : lim.all (fun q => q.1 == 0 && decide (q.2.2 ≤ 376)) = true)
    {σ : RtState} {fc : FormRs} {n : Option Node} {xs : List (BitVec 64 × Nat)}
    (hW : World rt σ0 m0 tf σ fc n xs st.data) : World rt σ0 m0 tf σ fc n xs st'.data :=
  world_leaf0 hpre hS hA (rs0_of_std hc) hm hw hl hW

/-- A byte of a range of `other`'s tree's blocks is the entry's at every cut. -/
theorem other_bytes (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : 368 ≤ S)
    (hA : At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) A P g' st (rtRel σ0.own)) (hc : Std0 A = true)
    {t : BitVec 64 × Nat} (ht : t ∈ formBlocks tg) {a : BitVec 64} {o w : Nat}
    (ha : a = t.1 + BitVec.ofNat 64 o) (how : o + w ≤ t.2) :
    ∀ i < w, st.data.dmem.get? (a + BitVec.ofNat 64 i) = m0.dmem.get? (a + BitVec.ofNat 64 i) := by
  intro i hi
  subst ha
  rw [addr_add]
  exact other_kept hpre hS hA hc (.inr ht) (by omega)

/-- **A `usize` of `other`'s tree**, loaded at a cut whose region `r` starts at `b`. -/
theorem other_load (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : 368 ≤ S)
    (hA : At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) A P g' st (rtRel σ0.own)) (hc : Std0 A = true)
    {r n : Nat} {b : BitVec 64} (hr : (A.regions g')[r]? = some (b, n)) {t : BitVec 64 × Nat}
    (ht : t ∈ formBlocks tg) {o o' v : Nat} (ha : off b o = t.1 + BitVec.ofNat 64 o') (ho : o' + 8 ≤ t.2)
    (h : UsizeAt m0.dmem (off b o) v) : (A.envAt k g' st.data).load r o 8 = BitVec.ofNat 64 v := by
  refine load_usize ?_
  rw [base_of (env := A.envAt k g' st.data) hr]
  exact UsizeAt.of_eq h (other_bytes hpre hS hA hc ht ha ho)

/-- **A word of `n` bytes of `other`'s tree**, loaded at a cut whose region `r` starts at `b`. -/
theorem other_word (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : 368 ≤ S)
    (hA : At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) A P g' st (rtRel σ0.own)) (hc : Std0 A = true)
    {r n : Nat} {b : BitVec 64} (hr : (A.regions g')[r]? = some (b, n)) {t : BitVec 64 × Nat}
    (ht : t ∈ formBlocks tg) {o o' w v : Nat} (hw : w ≤ 8) (ha : off b o = t.1 + BitVec.ofNat 64 o')
    (ho : o' + w ≤ t.2) (h : WordAt m0.dmem (off b o) w v) (hv : v < 2 ^ (8 * w)) :
    (A.envAt k g' st.data).load r o w = BitVec.ofNat 64 v := by
  refine load_word hw ?_ hv
  rw [base_of (env := A.envAt k g' st.data) hr]
  exact WordAt.of_agree h (other_bytes hpre hS hA hc ht ha ho)

end

/-- A node of `other`'s tree is a block of it. -/
theorem node_blk {t : Node} {tg : Option Node} (htg : tg = some t) {b : BitVec 64 × Nat}
    (hb : b ∈ nodeBlocks t) : b ∈ formBlocks tg := by
  subst htg
  exact (ProverAsm.Bus.X64.LayoutOf.DropForms.blocks_perm t).mem_iff.mpr (List.mem_append_left _ hb)

/-- **A two-byte word a leaf wrote**: `v`, its value `x` below `2^16`, at `o` of region `r`. -/
theorem word16_wrote_sym [Kraken.Labels] {env : Env} {Sy : SState} {m : MachineData} (hm : Match env Sy m)
    {r : Nat} {b : BitVec 64} {n o : Nat} {v : Sym} {x : Nat} (hb : env.regions[r]? = some (b, n))
    (hoff : o + 2 ≤ n) (hx : x < 2 ^ 16) (hv : v.eval env = BitVec.ofNat 64 x)
    (hw : ∀ t < 2, findWrite r (o + t) Sy.mem = some (v, t)) : WordAt m.dmem (off b o) 2 x :=
  word16_of_bytes hx fun t ht => by
    rw [off, BitVec.add_assoc, ← BitVec.ofNat_add, hm.mem r b n hb (o + t) (by omega)]
    unfold memByte
    simp only [hw t ht, hv]

end

end ProverAsm.Bus.X64.LayoutTables.AddScaled
