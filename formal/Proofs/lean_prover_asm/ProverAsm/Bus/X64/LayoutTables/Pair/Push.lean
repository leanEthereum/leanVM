module

public import ProverAsm.Bus.X64.LayoutTables.Pair.Frame
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.LayoutTables.Pair.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Verifier.FlushesPair

/-!
# `pair`: `push`'s store and `pull`'s `grow_one`

From `t1` the code stores the moved `push` `Vec` in the slot and `push`'s length one more, reads `pull`'s
length and capacity, and when they differ jumps to `j2`, else calls `grow_one` on `pull`, which returns to
`j2` (`t1_step`). At `j2` `push` holds its old elements and the moved bytes (`PJ2`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.Pair

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverX64V3Clmul.Verifier.FlushesPair

set_option Elab.async false

@[expose] public section

/-! ## Ranges -/

/-- `InLim` on a larger list of ranges. -/
theorem inLim_sub {env : Env} {l l' : List (Nat × Nat × Nat)} (h : ∀ q ∈ l, q ∈ l') {a : BitVec 64}
    (ha : InLim env l a) : InLim env l' a := by
  obtain ⟨q, hq, rest⟩ := ha
  exact ⟨q, h q hq, rest⟩

/-- A byte of one range of a region that does not wrap. -/
theorem inLim_one {env : Env} {r hi : Nat} {b : BitVec 64} {sz : Nat} (hb : env.regions[r]? = some (b, sz))
    (hnw : NoWrap b sz) (hhi : hi ≤ sz) {a : BitVec 64} (h : InLim env [(r, 0, hi)] a) : InRange b hi a := by
  obtain ⟨q, hq, b', sz', hb', h1, h2⟩ := h
  rw [List.mem_singleton] at hq
  subst hq
  rw [hb, Option.some.injEq, Prod.mk.injEq] at hb'
  obtain ⟨rfl, rfl⟩ := hb'
  unfold NoWrap at hnw
  rw [inRange_iff (by omega)]
  simp only at h1 h2
  omega

/-- A byte of ranges of one region that does not wrap. -/
theorem inLim_region {env : Env} {l : List (Nat × Nat × Nat)} {r n : Nat} (hl : ∀ q ∈ l, q.1 = r ∧ q.2.2 ≤ n)
    {b : BitVec 64} {sz : Nat} (hb : env.regions[r]? = some (b, sz)) (hnw : NoWrap b n) {a : BitVec 64}
    (h : InLim env l a) : InRange b n a := by
  obtain ⟨q, hq, b', sz', hb', h1, h2⟩ := h
  obtain ⟨rfl, hn⟩ := hl q hq
  rw [hb, Option.some.injEq, Prod.mk.injEq] at hb'
  obtain ⟨rfl, rfl⟩ := hb'
  unfold NoWrap at hnw
  rw [inRange_iff hnw]
  omega

/-- A word the cut knows and the leaf did not write, as a `usize`. -/
theorem usize_known [Host] {k : Nat} {m0 : MachineData} {Out : BitVec 64 → Prop}
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} {rel : Option (BitVec 64 → Prop)}
    (hA : At2 k m0 48 Out H c P g st rel) {Sy : SState} {d' : MachineData}
    (hm : Match (c.envAt k g st.data) Sy d') {r off : Nat} {v : Sym} (hw : ⟨r, off, 8, v⟩ ∈ c.words)
    {b : BitVec 64} {n : Nat} (hb : (c.envAt k g st.data).regions[r]? = some (b, n)) (hn : off + 8 ≤ n)
    (hnone : ∀ i < 8, findWrite r (off + i) Sy.mem = none) :
    UsizeAt d'.dmem (b + BitVec.ofNat 64 off) (v.eval (c.envAt k g st.data)).toNat :=
  usizeAt_of_bytes fun i hi => by
    rw [addr_add]
    exact known_byte hA hm hw hb hn hnone i hi

/-! ## The leaf's ranges -/

/-- The leaf's writes: the frame, `push`'s length, the slot. -/
abbrev limT1 : List (Nat × Nat × Nat) := [(0, 0, 48), (1, 16, 24), (4, 0, 24)]

sym_walk wT1 := run code (jumpTable code) cuts t1.i t1.S

/-- **The edge of `pull`'s `jne`** to `j2`. -/
theorem t1_jne_edge : edgeOk2 [] t1 j2 3 wT1.S0 limT1 = true := by decide +kernel

/-- **The edge of `pull`'s `grow_one`** to `j2`: its capacity and pointer (24, 25) read back from the
`Flushes`. -/
theorem t1_call_edge :
    callOk2 [] [] [(1, 24, 24), (1, 32, 25)] t1 j2 3 wT1.S1 limT1 [(1, 24, 40)] [] = true := by
  decide +kernel

theorem slot_writes0 : ∀ j < 3, ∀ t < 8, findWrite 4 (8 * j + t) wT1.S0.mem = some (.load 2 (8 * j) 8, t) := by
  decide +kernel

theorem slot_writes1 : ∀ j < 3, ∀ t < 8, findWrite 4 (8 * j + t) wT1.S1.mem = some (.load 2 (8 * j) 8, t) := by
  decide +kernel

theorem pull_unwritten : ∀ i < 8, findWrite 1 (24 + i) wT1.S1.mem = none ∧ findWrite 1 (32 + i) wT1.S1.mem = none := by
  decide +kernel

section
variable [Host] {k : Nat} {rt : Runtime} {S Sg : Nat} {σ0 : RtState} {bP bL : Buf} {lP lL : Nat}
  {m0 : MachineData}

/-- **The store**: a leaf from `t1` with `t1`'s writes (`limT1`), the slot holding the moved `push` `Vec`'s
bytes, grows `push`'s buffer by them. -/
theorem t1_heap (hpre : PairPre rt S σ0 bP bL lP lL m0) (hS : 48 ≤ S) {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m0 48 (Out σ0 bP bL S m0) (Hp σ0 bP bL m0) t1 (PT1 rt σ0 bP bL lP lL m0) g st (rtRel (σX σ0 bP bL).own))
        {Sy : SState}
    (hm : Match (t1.envAt k g st.data) Sy st'.data) (hw : writesWithin Sy limT1 = true)
    (hslot : ∀ j < 3, ∀ t < 8, findWrite 4 (8 * j + t) Sy.mem = some (.load 2 (8 * j) 8, t)) :
    Heap rt σ0 bP bL m0 (bufOf g 20 21) (bufOf g 24 25)
      (NativeRustcX64.bytesOf m0.dmem bP.ptr (24 * lP) ++ NativeRustcX64.bytesOf m0.dmem (reg m0 .rsi) 24)
      (NativeRustcX64.bytesOf m0.dmem bL.ptr (24 * lL)) st'.data := by
  obtain ⟨⟨-, h22, hlt, -, -, hheap⟩, h23⟩ := hA.p
  have hxl : (NativeRustcX64.bytesOf m0.dmem bP.ptr (24 * lP)).length = 24 * lP := by
    simp [NativeRustcX64.bytesOf]
  have hb4 : (t1.envAt k g st.data).regions[4]? = some (g 21 + BitVec.ofNat 64 (24 * lP), 24) := by
    rw [← h23]; rfl
  have hb2 : (t1.regions g)[2]? = some (reg m0 .rsi, 24) := by
    rw [show reg m0 .rsi = g 4 from (hA.fixed.regs .rsi).symm]; rfl
  refine hheap.push (hm.sameOutside_within hA.wf hw) (hm.kept_ro hA.wf) (holeKept_of_match hm hA.wf rfl)
    (fun a ha => ?_)
    (by
      rw [hxl]; simp only [NativeRustcX64.bytesOf, List.length_map, List.length_range]
      show _ ≤ 24 * (g 20).toNat; omega)
    (by
      rw [hxl]
      exact moved_bytes hm (rs := 2) hb4 hslot fun i hi => by
        rw [show (t1.envAt k g st.data).base 2 = reg m0 .rsi from Env.base_eq hb2]
        exact fixed_kept hpre hS hA hb2 (fun q hq => by
          rw [show t1.rs[2]? = some (4, 24) from rfl, Option.some.injEq] at hq; subst hq; decide)
          (by decide +kernel) hi)
  rcases inLim_append.mp (inLim_sub (l' := [(0, 0, 48), (1, 16, 24)] ++ [(4, 0, 24)]) (by decide) ha) with h | h
  · obtain ⟨hmine, hg⟩ := limW_ok hpre hS hA.fixed (c := t1) (by decide +kernel) h
    exact .inl ⟨⟨hmine.not_x, hmine.not_unm⟩, hg⟩
  · refine .inr ?_
    rw [hxl]
    simp only [NativeRustcX64.bytesOf, List.length_map, List.length_range]
    exact inLim_one hb4 (hA.wf.noWrap 4 _ _ hb4) le_rfl h

/-- **From `t1` to `j2`**: `push`'s store, then `pull`'s length and capacity read, `grow_one` on `pull`
when they are equal. -/
theorem t1_step (hp : Placed code k)
    (hgrow : Statement.RawVec.GrowOneSpecFor formsGrowOneLabel 24 8 rt Sg) (hSg : Sg + 48 ≤ S)
    (hpre : PairPre rt S σ0 bP bL lP lL m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out σ0 bP bL S m0) (Hp σ0 bP bL m0) t1 (PT1 rt σ0 bP bL lP lL m0) g st
        (rtRel (σX σ0 bP bL).own)) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g',
      At2 k m0 48 (Out σ0 bP bL S m0) (Hp σ0 bP bL m0) j2 (PJ2 rt σ0 bP bL lP lL m0) g' st'
          (rtRel (σX σ0 bP bL).own)) st := by
  have hS : 48 ≤ S := by omega
  obtain ⟨⟨hdf, h22, hlt, h26, hle, hheap⟩, h23⟩ := hA.p
  obtain ⟨σA, -, -, hPA, -⟩ := id hheap
  have hb1 : (t1.envAt k g st.data).regions[1]? = some (reg m0 .rdi, 48) := by
    rw [show reg m0 .rdi = g 5 from (hA.fixed.regs .rdi).symm]; rfl
  have hb4 : (t1.envAt k g st.data).regions[4]? = some (g 21 + BitVec.ofNat 64 (24 * lP), 24) := by
    rw [← h23]; rfl
  have hn : ∀ {n : Nat}, n < 2 ^ 64 → (BitVec.ofNat 64 n).toNat = n := fun h => by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]
  -- a byte of the slot: in `push`'s buffer
  have hslotB : ∀ a, InLim (t1.envAt k g st.data) [(4, 0, 24)] a → ∃ j < 24 * (g 20).toNat,
      a = g 21 + BitVec.ofNat 64 j := fun a h => by
    have hin := inLim_one hb4 (hA.wf.noWrap 4 _ _ hb4) le_rfl h
    have hb0 := hPA.blk (i := 24 * lP) (by show _ < 24 * (g 20).toNat; omega)
    have hnw := hb0.2.2.2.2.1
    replace hnw : (g 21).toNat + 24 * (g 20).toNat ≤ 2 ^ 64 := hnw
    rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at hin
    obtain ⟨j, hj, rfl⟩ := addr_of_range (b := g 21) (a := a) (n := 24 * (g 20).toNat) (by omega) (by omega)
    exact ⟨j, hj, rfl⟩
  -- the ranges the leaf and the cut cover: the frame and the `Flushes` (`j2`'s) or the slot (heap)
  have hcov : ∀ {l : List (Nat × Nat × Nat)}, (∀ q ∈ l, q ∈ [(0, 0, 48), (1, 0, 48), (1, 16, 24), (1, 24, 40)] ++
      [(4, 0, 24)]) → ∀ {g' : Nat → BitVec 64} {d' : MachineData},
      GOk [] (exOf [] [(1, 24, 24), (1, 32, 25)]) (t1.envAt k g st.data) g' →
      ∀ a, InLim (t1.envAt k g st.data) l a ∨ Hp σ0 bP bL m0 g a →
        InLim (j2.envAt k g' d') j2.dirty a ∨ Hp σ0 bP bL m0 g' a := fun hl g' d' hv a h => by
    rcases h with h | h
    · rcases inLim_append.mp (inLim_sub hl h) with h | h
      · exact .inl (covered_all hv (by decide +kernel) h)
      · obtain ⟨j, hj, rfl⟩ := hslotB a h
        exact .inr (hPA.blk hj).1
    · exact .inr h
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wT1 ⟨trivial, rfl, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- `jne` taken: `pull`'s length below its capacity
    have hne : g 26 ≠ g 24 := fun he => by
      have := (eq_cond hc.1).mpr he
      cases this
    have hne' : lL ≠ (g 24).toNat := fun he => hne (BitVec.eq_of_toNat_eq (h26.trans he))
    refine .done _ (.inr ⟨_, hA.next (B := j2) hm hpc t1_jne_edge (fresh2_none (by decide))
      (fun q hq => by cases hq) (fun q hq => by cases hq)
      (fun a h => hcov (l := t1.dirty ++ limT1) (by decide) (fun _ _ => rfl) a h)
      ⟨hm.df.trans hdf, h22, hlt, h26, show lL < (g 24).toNat by omega,
        t1_heap hpre hS hA hm (by decide +kernel) slot_writes0⟩⟩)
  · -- `grow_one` on `pull`, full
    have heq : g 26 = g 24 := (eq_cond hc.1).mp rfl
    have hlL : lL = (g 24).toNat := by rw [← h26, heq]
    have hk1 : KeptRel (rtRel (σX σ0 bP bL).own) m0.dmem st1.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
    have hrsp : rspOf st1.data = rspOf m0 - BitVec.ofNat 64 48 := by
      rw [show rspOf st1.data = _ from hm.regs .rsp (.ptr 0 0) rfl]
      show g 17 + BitVec.ofInt 64 0 = _
      rw [← hA.fixed.base, BitVec.add_sub_cancel]
      exact BitVec.add_zero _
    have hrdi : reg st1.data .rdi = reg m0 .rdi + BitVec.ofNat 64 24 := by
      rw [show reg st1.data .rdi = _ from hm.regs .rdi (.ptr 1 24) rfl]
      show (t1.envAt k g st.data).base 1 + BitVec.ofInt 64 24 = _
      rw [Env.base_eq hb1]
      rfl
    have hheap1 := t1_heap hpre hS hA hm (by decide +kernel) slot_writes1
    obtain ⟨σ, hrt, hperm, hcP, hcL⟩ := hheap1
    -- `pull`'s header, as at `t1`
    have u24 := usize_known hA hm (r := 1) (off := 24) (v := .var 24) (by decide) hb1 (by decide)
      fun i hi => (pull_unwritten i hi).1
    have u32 := usize_known hA hm (r := 1) (off := 32) (v := .var 25) (by decide) hb1 (by decide)
      fun i hi => (pull_unwritten i hi).2
    have hraw : Statement.RawVec.RawVecAt st1.data.dmem (reg st1.data .rdi)
        ⟨BitVec.ofNat 64 (g 24).toNat, g 25⟩ := by
      rw [hrdi]
      refine ⟨?_, ?_⟩
      · rw [hn (g 24).isLt]; exact wordAt_of_usizeAt u24
      · rw [addr_add]; exact wordAt_of_usizeAt u32
    have hperm' : σ.live.Perm ((bufOf g 24 25).block 24 ++ (bufOf g 20 21).block 24 ++
        (old bP bL).foldl List.erase σ0.live) :=
      hperm.trans (List.perm_append_comm.append_right _)
    refine Eventually.mono (At2.callS hA hm hpc (hgrow σ ⟨BitVec.ofNat 64 (g 24).toNat, g 25⟩)
      (grow_pre hpre hSg hrsp hk1 (hm.df.trans hdf) hrt (o := 24) (by decide) hrdi hcL hraw) rfl
      (σ := []) (res := []) (resM := [(1, 24, 24), (1, 32, 25)]) (p := 3) (lim := limT1)
      (clim := [(1, 24, 40)]) (cp := [])
      (Rc := fun a => σ.own a ∨ scratch st1.data Sg a ∨ InRegions ((bufOf g 24 25).block 24) a ∨
        (st1.data.dmem.get? a).isNone) t1_call_edge ?_) fun st2 h => h.elim (fun h => .inr ⟨_, h⟩) .inl
    intro st2 hpost
    have hfull : (NativeRustcX64.bytesOf m0.dmem bL.ptr (24 * lL)).length = 24 * (bufOf g 24 25).cap := by
      simp [NativeRustcX64.bytesOf, hlL, bufOf]
    obtain ⟨σ', c', hcap', hpost', hrt', hperm'', hc', ho', hraw', hdf'⟩ :=
      grow_post hpre hSg hrsp hk1 (o := 24) (by decide) hrdi hrt hperm' hcL hcP hfull hpost
    have hc'n : c'.cap < 2 ^ 64 := by have := hc'.1; omega
    have hw24 : word st2.data.dmem ((t1.envAt k g st.data).base 1 + BitVec.ofNat 64 24) =
        BitVec.ofNat 64 c'.cap := by
      rw [Env.base_eq hb1, ← hrdi, word_of_wordAt hraw'.1 (BitVec.isLt _), BitVec.ofNat_toNat, BitVec.setWidth_eq]
    have hw25 : word st2.data.dmem ((t1.envAt k g st.data).base 1 + BitVec.ofNat 64 32) = c'.ptr := by
      have := word_of_wordAt hraw'.2 (BitVec.isLt _)
      rw [hrdi, addr_add] at this
      rw [Env.base_eq hb1, this, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    refine ⟨callEff_grow hpre hSg hrsp hk1 hrt (fun x hx => (hcL.2.2.2.2.1 x hx).2) hpost'
        (fun a h => by
          rw [hrdi] at h
          exact inLim_hdr hb1 (arg_facts (r := (reg m0 .rdi, 48)) hpre (by simp)).2.1 (by decide) h)
        (fun r b n hr i hi => hm.kept_ro hA.wf _ (hA.wf.mapped r b n hr i hi))
        (fun r b n hr i hi => ?_),
      (fun c hc => by cases hc), fresh2_none (by decide), (fun q hq => by cases hq), (fun q hq => by cases hq),
      fun a h => (hcov (l := t1.dirty ++ limT1 ++ [(1, 24, 40)]) (by decide) (gC_gok _ _ _ _ _) a h).elim
        .inl fun h => .inr (.inl h),
      hdf', h22, hlt, h26, ?_, ?_⟩
    · -- the regions miss the call's footprint
      have hr5 : r < 5 := regions_lt (B := t1.toCut) hr
      rcases Nat.lt_or_ge r 4 with h4 | h4
      · exact (region_mine (k := k) (c := t1) (d := st.data) hpre hS hA.fixed hr
          (fun q hq => rs_take_fixed (c := t1) (p := 4) (by decide) h4 hq) hi).call_apart hpre hSg hrsp hrt hcL
      · obtain rfl : r = 4 := by omega
        rw [hb4, Option.some.injEq, Prod.mk.injEq] at hr
        obtain ⟨rfl, rfl⟩ := hr
        rw [addr_add]
        have hx := hcP.blk (i := 24 * lP + i) (by show _ < 24 * (g 20).toNat; omega)
        refine ⟨hx.2.1, fun hs => (scratch_not_hp hpre hSg hrsp hs).elim (fun h1 h2 => hx.1.elim h1 h2), ?_⟩
        rintro ⟨y, hy, hin⟩
        obtain ⟨rfl, hy0⟩ := mem_block hy
        have hpw : ((bufOf g 20 21).block 24 ++ (bufOf g 24 25).block 24 ++
            (old bP bL).foldl List.erase σ0.live).Pairwise fun b b' ↦ Apart b.1 b.2 b'.1 b'.2 :=
          (hperm.pairwise_iff fun {a b} h ↦ by unfold Apart at h ⊢; omega).mp hrt.1.2.1.2.1
        have hap := (List.pairwise_append.mp (List.pairwise_append.mp hpw).1).2.2
          ((bufOf g 20 21).ptr, 24 * (bufOf g 20 21).cap) (by unfold Buf.block; simp [show (bufOf g 20 21).cap ≠ 0 by
            show (g 20).toNat ≠ 0; omega]) _ hy
        have hyB := hcL.blk (i := 0) (by omega)
        have h1 := (inRange_iff hx.2.2.2.2.1).mp hx.2.2.2.1
        rw [inRange_iff hyB.2.2.2.2.1] at hin
        unfold Apart at hap
        simp only [bufOf] at hap h1 hin
        omega
    · show lL < (word st2.data.dmem ((t1.envAt k g st.data).base 1 + BitVec.ofNat 64 24)).toNat
      rw [hw24, hn hc'n, hcap']
      show lL < max (2 * (g 24).toNat) 4
      omega
    · show Heap rt σ0 bP bL m0 (bufOf g 20 21)
        ⟨(word st2.data.dmem ((t1.envAt k g st.data).base 1 + BitVec.ofNat 64 24)).toNat,
          word st2.data.dmem ((t1.envAt k g st.data).base 1 + BitVec.ofNat 64 32)⟩ _ _ st2.data
      rw [hw24, hw25, hn hc'n]
      exact ⟨σ', hrt', hperm''.trans (List.perm_append_comm.append_right _), ho', hc'⟩

end

end

end ProverAsm.Bus.X64.LayoutTables.Pair
