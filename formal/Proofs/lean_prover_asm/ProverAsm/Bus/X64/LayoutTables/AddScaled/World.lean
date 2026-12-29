module

public import ProverAsm.Bus.X64.LayoutTables.AddScaled.Kit
import Elf.X64.Sym.Cfg.RtPost

/-!
# `Form::add_scaled`: the world across writes and calls

`world_byte`: a byte of `self` or of the world's blocks is data memory, none of the runtime's, off the
entry's stack. So the world holds across memory that changes off them (`world_frame`: a leaf's writes,
`memcpy`'s), and across a runtime call that gives it nothing of them (`world_post`: `malloc`'s new
block, `free` of a spare one), the spare blocks `xs` becoming `xs'` (`swapLive_trans`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.AddScaled

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutTables ProverAsm.Bus.X64.LayoutTables.Frame ProverAsm.Model.Layout.Verifier

set_option Elab.async false

@[expose] public section

/-- **The spare blocks change**: `X` replaced by `Y` among the live blocks. -/
theorem swapLive_trans {σ0 σ σ' : RtState} {old A X Y : List (BitVec 64 × Nat)}
    (h1 : SwapLive σ0 σ old (A ++ X)) (h2 : SwapLive σ σ' X Y) : SwapLive σ0 σ' old (A ++ Y) := by
  obtain ⟨r1, h0, h1⟩ := h1
  obtain ⟨r2, h2, h3⟩ := h2
  have hr : r2.Perm (A ++ r1) := (List.perm_append_left_iff X).mp (h2.symm.trans (h1.trans
    ((List.perm_append_comm.append_right r1).trans (List.Perm.of_eq (List.append_assoc X A r1)))))
  exact ⟨r1, h0, h3.trans (((hr.append_left Y).trans (List.Perm.of_eq (List.append_assoc Y A r1).symm)).trans
    (List.perm_append_comm.append_right r1))⟩

/-- The spare blocks among the live ones: the rest, the world's others. -/
theorem swapLive_spare {σ0 σ : RtState} {old A X : List (BitVec 64 × Nat)}
    (h : SwapLive σ0 σ old (A ++ X)) : ∃ r, σ.live.Perm (X ++ r) := by
  obtain ⟨r1, -, h1⟩ := h
  exact ⟨A ++ r1, h1.trans ((List.perm_append_comm.append_right r1).trans
    (List.Perm.of_eq (List.append_assoc X A r1)))⟩

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {f g : FormRs} {tf tg : Option Node}
  {m0 : MachineData} {σ : RtState} {fc : FormRs} {n : Option Node} {xs : List (BitVec 64 × Nat)}
  {d d' : MachineData}

/-- An occupied `tf` keeps the world's tree occupied. -/
theorem world_occ (hW : World rt σ0 m0 tf σ fc n xs d) : Occupied tf → Occupied n :=
  hW.2.2.2.2.2.2.2.2.2

/-- `World`'s runtime part. -/
theorem world_m (hW : World rt σ0 m0 tf σ fc n xs d) : WorldM rt σ0 m0 tf σ (formBlocks n ++ xs) d := by
  obtain ⟨h1, h2, -, -, h5, h6, h7, -⟩ := hW
  exact ⟨h1, h2, h5, h6, h7⟩

/-- **A byte of `self` or of the world's blocks** (`WorldM`'s): data memory, none of the runtime's, off
the entry's stack. -/
theorem worldM_byte (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : 368 ≤ S)
    (hk0 : KeptRel (rtRel σ0.own) m0.dmem d.dmem)
    {bl : List (BitVec 64 × Nat)} (hW : WorldM rt σ0 m0 tf σ bl d) {a : BitVec 64}
    (ha : InRange (reg m0 .rdi) 24 a ∨ InRegions bl a) :
    (d.dmem.get? a).isSome ∧ ¬σ.own a ∧ ¬scratchRet m0 S a := by
  have hC := ctx hpre hS
  obtain ⟨hrt, -, -, hnew, -⟩ := hW
  have hout : ∀ a, InRegions (xs0 m0 tf) a → (d.dmem.get? a).isSome ∧ ¬σ.own a ∧ ¬scratchRet m0 S a :=
    fun a ha => by
      obtain ⟨hm, ho, hs⟩ := hC.xs a ha
      refine ⟨hk0.getRt ho hm, fun h => ?_, hs⟩
      rcases hrt.2 a h with h | h
      · exact ho h
      · unfold Unm at h; rw [Option.isNone_iff_eq_none.mp h] at hm; cases hm
  rcases ha with ha | ha
  · exact hout a ⟨_, List.mem_cons_self, ha⟩
  obtain ⟨b, hb, i, hi, rfl⟩ := InRegions.cases ha
  rcases hnew b hb with hb | hb
  · exact hout _ ⟨b, List.mem_cons_of_mem _ hb, Clone.inRange_add hi⟩
  · refine ⟨hb.1 i hi, (hb.2.2 i hi).2, fun hs => ?_⟩
    obtain ⟨hm, ho⟩ := stack_ok hC hs
    rcases (hb.2.2 i hi).1 with h | h
    · exact ho h
    · unfold Unm at h; rw [Option.isNone_iff_eq_none.mp h] at hm; cases hm

/-- **A byte of `self` or of the world's blocks**: data memory, none of the runtime's, off the entry's
stack. -/
theorem world_byte (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : 368 ≤ S)
    (hk0 : KeptRel (rtRel σ0.own) m0.dmem d.dmem)
    (hW : World rt σ0 m0 tf σ fc n xs d) {a : BitVec 64}
    (ha : InRange (reg m0 .rdi) 24 a ∨ InRegions (formBlocks n ++ xs) a) :
    (d.dmem.get? a).isSome ∧ ¬σ.own a ∧ ¬scratchRet m0 S a :=
  worldM_byte hpre hS hk0 (world_m hW) ha

/-- **The world across memory that changes off `self`, its tree and the runtime's memory**, the
runtime as it was. -/
theorem world_frame (hW : World rt σ0 m0 tf σ fc n xs d) (hk : Kept d.dmem d'.dmem)
    {R : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem R) (hh : HoleKept d d')
    (hR : ∀ a, R a → ¬σ.own a ∧ ¬InRange (reg m0 .rdi) 24 a ∧ ¬InRegions (formBlocks n) a)
    (hg : ∀ l ∈ runtimeSyms, ∀ i < 8, ¬R (gotAddr l + BitVec.ofNat 64 i)) (hdf : d'.df = false) :
    World rt σ0 m0 tf σ fc n xs d' := by
  obtain ⟨hrt, -, hfa, hso, hsw, hnew, hpw, hht⟩ := hW
  have hHk : HeightsAt d.dmem (reg m0 .rdi) 1 0 → HeightsAt d'.dmem (reg m0 .rdi) 1 0 := ?_
  refine ⟨hrt.frame hs hk hh (fun a h => (hR a h).1) hg, hdf,
    formAt_congr hfa fun p hp => hs p fun hr => hp fun h => h.elim (hR p hr).2.1 (hR p hr).2.2,
    hso, hsw, fun b hb => (hnew b hb).imp id fun h => h.kept hk, hpw,
    fun h0 => (hht.1 h0).imp_left hHk, fun h0 => (hht.2.1 h0).imp_left hHk, hht.2.2⟩
  intro h i hi
  obtain ⟨v, hv, hle⟩ := h i hi
  obtain rfl : i = 0 := by omega
  exact ⟨v, Clone.usizeAt_congr hs hv fun j hj hr => (hR _ hr).2.1 (word_in (by omega) hj), hle⟩

/-- A block handed out before a runtime call, none of whose bytes the caller gives it, after it. -/
theorem newBlk_post {Sr : Nat} {σ' : RtState} {G : BitVec 64 → Prop} {b : BitVec 64} {sz : Nat}
    (hb : NewBlk σ0 m0 σ d b sz) (hpost : RtPostFree rt Sr σ σ' G d d')
    (hG : ∀ i < sz, ¬G (b + BitVec.ofNat 64 i)) : NewBlk σ0 m0 σ' d' b sz :=
  ⟨fun i hi => hpost.keepFree.getRt (fun h => h.elim (hb.2.2 i hi).2 (hG i hi)) (hb.1 i hi), hb.2.1, fun i hi =>
      ⟨(hb.2.2 i hi).1, fun ho => by
    rcases hpost.2.2.2.2.1 _ ho with h | h | h
    · exact (hb.2.2 i hi).2 h
    · have := hb.1 i hi
      rw [Option.isNone_iff_eq_none.mp h] at this
      cases this
    · exact hG i hi h⟩⟩

/-- **The world across a runtime call** from the frame (RSP `368` below the entry's) that the caller
gives `G`, bytes of no block of `self`'s tree: the spare blocks `xs` become `xs'`, new blocks. -/
theorem world_post (hpre : AddScaledPre rt S σ0 f g tf tg m0) {Sr : Nat} (hSr : Sr + 368 ≤ S)
    (hk0 : KeptRel (rtRel σ0.own) m0.dmem d.dmem) (hW : World rt σ0 m0 tf σ fc n xs d)
    (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 368) {σ' : RtState} {G : BitVec 64 → Prop}
    (hpost : RtPostFree rt Sr σ σ' G d d') (hh : HoleKept d d') (hdf : d'.df = false)
    (hG : ∀ a, G a → (σ0.own a ∨ Unm m0 a) ∧ ¬InRange (reg m0 .rdi) 24 a ∧ ¬InRegions (formBlocks n) a)
    {xs' : List (BitVec 64 × Nat)} (hsw : SwapLive σ σ' xs xs')
    (hnew : ∀ b ∈ xs', NewBlk σ0 m0 σ' d' b.1 b.2)
    (hpw : (formBlocks n ++ xs').Pairwise fun b b' => Apart b.1 b.2 b'.1 b'.2) :
    World rt σ0 m0 tf σ' fc n xs' d' := by
  have hS : 368 ≤ S := by omega
  have hC := ctx hpre hS
  have hby := fun a ha => world_byte hpre hS hk0 hW (a := a) ha
  obtain ⟨hrt, -, hfa, hso, hsw0, hnew0, -, hht⟩ := hW
  -- a byte of `self` or `self`'s tree is none of `free`'s, `malloc`'s
  have hnot : ∀ a, (InRange (reg m0 .rdi) 24 a ∨ InRegions (formBlocks n) a) →
      ¬(σ.own a ∨ scratch d Sr a ∨ G a ∨ (d.dmem.get? a).isNone) := fun a ha h => by
    have hb := hby a (ha.imp_right fun h => by
      obtain ⟨b, hb, hr⟩ := h; exact ⟨b, List.mem_append_left _ hb, hr⟩)
    rcases h with h | h | h | h
    · exact hb.2.1 h
    · exact hb.2.2 (callee_out hC hSr hd h).2.2
    · exact ha.elim (hG a h).2.1 (hG a h).2.2
    · rw [Option.isNone_iff_eq_none.mp h] at hb; exact absurd hb.1 (by simp)
  have hHk : HeightsAt d.dmem (reg m0 .rdi) 1 0 → HeightsAt d'.dmem (reg m0 .rdi) 1 0 := ?_
  refine ⟨⟨hpost.rtAt, fun a h => ?_, hrt.hole.trans hh,
    hpost.threads.1.trans hrt.threads.1, hpost.threads.2.trans hrt.threads.2⟩, hdf,
    formAt_congr hfa fun p hp => hpost.2.2.2.1 p fun h => hp fun h' => hnot p h' h,
    hso, swapLive_trans hsw0 hsw, fun b hb => ?_, hpw, fun h0 => (hht.1 h0).imp_left hHk,
    fun h0 => (hht.2.1 h0).imp_left hHk, hht.2.2⟩
  · rcases hpost.2.2.2.2.1 a h with h | h | h
    · exact hrt.2 a h
    · exact (hk0.isNoneRt h)
    · exact (hG a h).1
  · rcases List.mem_append.mp hb with hb | hb
    · refine (hnew0 b (List.mem_append_left _ hb)).imp id fun h => newBlk_post h hpost fun i hi hg => ?_
      exact (hG _ hg).2.2 ⟨b, hb, Clone.inRange_add hi⟩
    · exact .inr (hnew b hb)
  · intro h i hi
    obtain ⟨v, hv, hle⟩ := h i hi
    obtain rfl : i = 0 := by omega
    exact ⟨v, Clone.usizeAt_congr hpost.2.2.2.1 hv fun j hj hr => hnot _ (.inl (word_in (by omega) hj)) hr, hle⟩

/-- The world's blocks (`WorldM`'s) do not wrap. -/
theorem worldM_nowrap (hpre : AddScaledPre rt S σ0 f g tf tg m0) {bl : List (BitVec 64 × Nat)}
    (hW : WorldM rt σ0 m0 tf σ bl d) {b : BitVec 64 × Nat} (hb : b ∈ bl) : NoWrap b.1 b.2 :=
  (hW.2.2.2.1 b hb).elim (fun h => (blk_ok hpre (List.mem_append_left _ h)).2.2.1) fun h => h.2.1

/-- The world's blocks do not wrap. -/
theorem world_nowrap (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hW : World rt σ0 m0 tf σ fc n xs d)
    {b : BitVec 64 × Nat} (hb : b ∈ formBlocks n ++ xs) : NoWrap b.1 b.2 :=
  worldM_nowrap hpre (world_m hW) hb

/-- **A byte of a spare block** was the runtime's or not data memory at the entry, and is not `self`'s
nor of `self`'s tree. -/
theorem spare_byte (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : 368 ≤ S)
    (hW : World rt σ0 m0 tf σ fc n xs d) (hSp : Spare σ0 m0 σ xs d) {x : BitVec 64 × Nat} (hx : x ∈ xs)
    {a : BitVec 64} (ha : InRange x.1 x.2 a) :
    (σ0.own a ∨ Unm m0 a) ∧ ¬InRange (reg m0 .rdi) 24 a ∧ ¬InRegions (formBlocks n) a := by
  have hC := ctx hpre hS
  obtain ⟨i, hi, rfl⟩ : ∃ i < x.2, a = x.1 + BitVec.ofNat 64 i := by
    obtain ⟨b, hb, i, hi, he⟩ := InRegions.cases (rs := [x]) ⟨x, List.mem_singleton_self x, ha⟩
    rw [List.mem_singleton.mp hb] at hi he
    exact ⟨i, hi, he⟩
  have hnew := (hSp x hx).2.2 i hi
  -- a byte that was data memory at the entry, none of the runtime's, is none of the spare block's
  have hclean : ¬((m0.dmem.get? (x.1 + BitVec.ofNat 64 i)).isSome ∧ ¬σ0.own (x.1 + BitVec.ofNat 64 i)) :=
    fun ⟨hm, ho⟩ => hnew.1.elim ho fun h => by
      unfold Unm at h; rw [Option.isNone_iff_eq_none.mp h] at hm; cases hm
  refine ⟨hnew.1, fun h => hclean ⟨(hC.xs _ ⟨_, List.mem_cons_self, h⟩).1,
    (hC.xs _ ⟨_, List.mem_cons_self, h⟩).2.1⟩, fun h => ?_⟩
  obtain ⟨b, hb, j, hj, he⟩ := InRegions.cases h
  rcases hW.2.2.2.2.2.1 b (List.mem_append_left _ hb) with hbt | -
  · have := hC.xs _ ⟨b, List.mem_cons_of_mem _ hbt, he ▸ Clone.inRange_add hj⟩
    exact hclean ⟨this.1, this.2.1⟩
  · have hap := (List.pairwise_append.mp hW.2.2.2.2.2.2.1).2.2 b hb x hx
    have hnb := world_nowrap hpre hW (List.mem_append_left _ hb)
    have hnx := world_nowrap hpre hW (List.mem_append_right _ hx)
    rw [he] at ha
    exact not_inRange_of_apart hnb hnx hap hj ha

/-- **A runtime call's footprint misses a `Std0` cut's regions**: the runtime's memory, the callee's
scratch stack and what the caller gives it (bytes the runtime owned or that were not data memory at
the entry), given the regions from 6 on miss them. -/
theorem call_apart0 (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : 368 ≤ S) {k : Nat} {c : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g' : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) c P g' st (rtRel σ0.own)) (hc : Std0 c = true)
    {Sr : Nat} (hSr : Sr + 368 ≤ S) (hrt : RtOk rt σ0 m0 σ d) (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 368)
    {G : BitVec 64 → Prop} (hG : ∀ a, G a → σ0.own a ∨ Unm m0 a) {D : MachineData}
    (hrest : ∀ r, 6 ≤ r → ∀ b sz, (c.envAt k g' D).regions[r]? = some (b, sz) → ∀ i < sz,
      ¬σ.own (b + BitVec.ofNat 64 i) ∧ ¬scratchRet m0 S (b + BitVec.ofNat 64 i) ∧ ¬G (b + BitVec.ofNat 64 i)) :
    ∀ (r : Nat) (b : BitVec 64) (sz : Nat), (c.envAt k g' D).regions[r]? = some (b, sz) → ∀ i < sz,
      ¬(σ.own (b + BitVec.ofNat 64 i) ∨ scratch d Sr (b + BitVec.ofNat 64 i) ∨ G (b + BitVec.ofNat 64 i)) := by
  have hC := ctx hpre hS
  have hstd := std_cut hpre hA hc
  -- a byte that was data memory at the entry, none of the runtime's
  have hclean : ∀ a, (m0.dmem.get? a).isSome → ¬σ0.own a → ¬σ.own a ∧ ¬G a := fun a hm ho => by
    have hu : ¬Unm m0 a := fun h => by unfold Unm at h; rw [Option.isNone_iff_eq_none.mp h] at hm; cases hm
    exact ⟨fun h => (hrt.2 a h).elim ho hu, fun h => (hG a h).elim ho hu⟩
  intro r b sz hr i hi h
  rcases Nat.lt_or_ge r 6 with h6 | h6
  · rcases Nat.lt_or_ge r 5 with h5 | h5
    · rcases hstd.cases h5 hr with ⟨-, rfl, rfl⟩ | ⟨-, -, -, hmine⟩
      · obtain ⟨hm, ho, -⟩ := frame_ok hC (frame_in hC hi).1 (frame_in hC hi).2
        rcases h with h | h | h
        · exact (hclean _ hm ho).1 h
        · have := (callee_out hC hSr hd h).2.1
          have := (frame_in hC hi).1
          omega
        · exact (hclean _ hm ho).2 h
      · obtain ⟨hm, ho, hs, -⟩ := hmine i hi
        rcases h with h | h | h
        · exact (hclean _ hm ho).1 h
        · exact hs (callee_out hC hSr hd h).2.2
        · exact (hclean _ hm ho).2 h
    · obtain rfl : r = 5 := by omega
      rw [self_region hA hc, Option.some.injEq, Prod.mk.injEq] at hr
      obtain ⟨rfl, rfl⟩ := hr
      obtain ⟨hm, ho, hs⟩ := hC.xs _ ⟨_, List.mem_cons_self, Clone.inRange_add hi⟩
      rcases h with h | h | h
      · exact (hclean _ hm ho).1 h
      · exact hs (callee_out hC hSr hd h).2.2
      · exact (hclean _ hm ho).2 h
  · obtain ⟨h1, h2, h3⟩ := hrest r h6 b sz hr i hi
    rcases h with h | h | h
    · exact h1 h
    · exact h2 (callee_out hC hSr hd h).2.2
    · exact h3 h

end

end

end ProverAsm.Bus.X64.LayoutTables.AddScaled
