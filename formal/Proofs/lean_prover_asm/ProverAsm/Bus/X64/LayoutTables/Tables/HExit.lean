module

public import ProverAsm.Bus.X64.LayoutTables.Tables.HMal

/-!
# `tables`' phase H: the result and the return

From `h347` the code zeroes the padding's last element, copies the five `Table`s, JUMP's columns and JUMP's flushes
into the result's buffer, writes JUMP's padding's header and opcode and the result's header, and returns
(`h347_step`): the result holds `tablesRs`, its blocks the call's new live blocks (`TablesPostI`). Phase H from
`h343` is `phaseH`.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier
open ProverX64V3Clmul.Verifier.LayoutTables

set_option Elab.async false

@[expose] public section

/-- Where a run of `tables` ends: the return with `TablesPostI`, or a stop entry. -/
def Done [Host] (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData) (st : MachineState) : Prop :=
  (st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ TablesPostI rt S σ0 m0 st.data) ∨ AtStop st

/-- JUMP's `Table`'s shape, its padding in the block at `p`. -/
def HShape.jump (s : HShape) (p : BitVec 64) : TableShape := ⟨s.cols, s.names, ⟨14, p⟩, s.flushes⟩

/-- The result's shape: its buffer at `b`, the six `Table`s', JUMP's padding at `p`. -/
def HShape.result (s : HShape) (b p : BitVec 64) : TablesShape :=
  ⟨⟨6, b⟩, [s.xor, s.mul, s.set, s.deref, s.jump p, s.keccak]⟩

/-- **The result's blocks** are the buffer, JUMP's padding and the records'. -/
theorem HShape.result_perm (s : HShape) (b p : BitVec 64) :
    (s.result b p).blocks.Perm ((p, 336) :: (b, 624) :: s.blocks) := by
  have hX : (s.result b p).blocks = (b, 624) :: ((s.xor.blocks ++ s.mul.blocks ++ s.set.blocks ++ s.deref.blocks ++
      s.colBlocks) ++ (p, 336) :: (s.flushes.blocks ++ s.keccak.blocks)) := by
    simp [HShape.result, HShape.jump, TablesShape.blocks, TableShape.blocks, HShape.colBlocks, Buf.block]
  have hY : s.blocks = (s.xor.blocks ++ s.mul.blocks ++ s.set.blocks ++ s.deref.blocks ++ s.colBlocks) ++
      (s.flushes.blocks ++ s.keccak.blocks) := by
    simp [HShape.blocks]
  rw [hX, hY]
  exact (List.Perm.cons _ List.perm_middle).trans (List.Perm.swap _ _ _)

theorem zero_toBytes : (0 : E).toBytes = List.replicate 24 0 := by decide

/-- A padding row of zeros, in bytes. -/
theorem zeros_bytes (n : Nat) : (List.replicate n (0 : E)).flatMap E.toBytes = List.replicate (24 * n) 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, List.flatMap_cons, ih, zero_toBytes, Nat.mul_succ, Nat.add_comm (24 * n) 24,
      List.replicate_add]

/-- JUMP's `Table`. -/
theorem tab4 : tab 4 = ⟨4, jumpColumnsRs, List.replicate 14 0, flushesJumpRs⟩ := rfl

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {m0 : MachineData}

/-- **From `h347` to the return**: the result holds `tablesRs`. -/
theorem h347_step (hp : Placed code k) (hpre : TablesPreI rt S σ0 m0) (hS : 2064 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtT k S σ0 m0 h347 (P347 rt σ0 m0) g st) :
    Eventually (step1 Host.exe) (Done rt S σ0 m0) st := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  obtain ⟨⟨h24, h25, hn0, h8, ⟨hdf, ⟨h22, h22a⟩, σ, s, hrt, hperm, hnb, ht⟩, hby⟩, h26⟩ := hA.p
  have hstd : Std0 h347 = true := by decide
  have h5 := (base0 hA hstd).2.1
  set E0 := h347.envAt k g st.data with hE0
  have hb0 : E0.regions[0]? = some (rspOf m0 - BitVec.ofNat 64 2064, 2072) := frame_region hA hstd
  have hb1 : E0.regions[1]? = some (reg m0 .rdi, 24) := by
    rw [region_get hstd (by decide), ← h5]
    rfl
  have hb6 : E0.regions[6]? = some (g 22, 624) := rfl
  have hb7 : E0.regions[7]? = some (g 26, 24) := rfl
  have hB := hnb (g 23, 336) (by simp)
  have hBnw : (g 23).toNat + 336 ≤ 2 ^ 64 := hB.2.1
  have hpw := live_pairwise hrt hperm
  have hnwL : ∀ x ∈ [(g 23, 336)] ++ hBlocks g s, NoWrap x.1 x.2 := fun x hx => (hnb x hx).2.1
  have hlive : ∀ x ∈ [(g 23, 336)] ++ hBlocks g s, x ∈ σ.live := fun x hx =>
    hperm.mem_iff.mpr (List.mem_append_left _ hx)
  have h312 : (g 23 + BitVec.ofNat 64 312).toNat = (g 23).toNat + 312 := toNat_add_ofNat _ _ (by omega)
  have hin7 : ∀ i < 24, InRange (g 23) 336 (g 26 + BitVec.ofNat 64 i) := fun i hi => by
    rw [h26, addr_add]
    exact inRange_add (by omega)
  have hblk : ∀ r, 6 ≤ r → ∀ b n, (h347.regions g)[r]? = some (b, n) →
      ∃ x ∈ σ.live, ∀ i < n, InRange x.1 x.2 (b + BitVec.ofNat 64 i) := by
    intro r hr b n hb
    have hr8 : r < 8 := by
      have := regions_lt (B := h347.toCut) (g' := g) hb
      have : h347.rs.length = 8 := rfl
      omega
    rcases (by omega : r = 6 ∨ r = 7) with rfl | rfl
    · rw [show (h347.regions g)[6]? = some (g 22, 624) from rfl, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      exact ⟨(g 22, 624), hlive _ (by simp [hBlocks]), fun i hi => inRange_add hi⟩
    · rw [show (h347.regions g)[7]? = some (g 26, 24) from rfl, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      exact ⟨(g 23, 336), hlive _ (by simp), hin7⟩
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wH347 ⟨trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, _, hpc⟩ => ?_, trivial⟩
  obtain ⟨e1, e2, e3, e4⟩ := hA.exit hm hpc h347_exit
  have hs := hm.sameOutside_within hA.wf (exitOk_within h347_exit)
  have hk : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
  have hrt' : RtOk rt σ0 m0 σ st'.data :=
    RtOk.write hrt hs hk (holeKept_of_match hm hA.wf rfl) fun a ha => lim_safe hpre hS hA hstd hrt (by decide) hblk ha
  -- a byte the leaf wrote: the caller's, the result's buffer's or the padding's last element's
  have hwr : ∀ {p}, InLim E0 [(0, 0, 2064), (6, 0, 624), (1, 0, 24), (7, 0, 24)] p →
      Mine σ0 S m0 p ∨ InRange (g 22) 624 p ∨ InRange (g 26) 24 p := fun {p} hl => by
    rcases lim_cases hpre hS hA hstd (by decide) hl with ⟨hm', -⟩ | h | ⟨r, hr, b, n, hb, i, hi, rfl⟩
    · exact .inl hm'
    · have hnw : (reg m0 .rdi).toNat + 24 ≤ 2 ^ 64 := by
        obtain ⟨-, -, -, ⟨hall, -⟩, -⟩ := pre_parts hpre
        exact (hall (reg m0 .rdi, 24) (by simp)).1.1
      have h' := (inRange_iff hnw).mp h
      obtain ⟨i, hi, rfl⟩ := addr_of_range h'.1 h'.2
      exact .inl (res_mine hpre hi)
    · have hr8 : r < 8 := by
        have := regions_lt (B := h347.toCut) (g' := g) hb
        have : h347.rs.length = 8 := rfl
        omega
      rcases (by omega : r = 6 ∨ r = 7) with rfl | rfl
      · rw [show (h347.regions g)[6]? = some (g 22, 624) from rfl, Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        exact .inr (.inl (inRange_add hi))
      · rw [show (h347.regions g)[7]? = some (g 26, 24) from rfl, Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        exact .inr (.inr (inRange_add hi))
  have h26nw : (g 26).toNat + 24 ≤ 2 ^ 64 := by rw [h26, h312]; omega
  have h7 : ∀ {p}, InRange (g 26) 24 p → (g 23).toNat + 312 ≤ p.toNat ∧ InRange (g 23) 336 p := fun {p} hp => by
    have hp' := (inRange_iff h26nw).mp hp
    rw [h26, h312] at hp'
    exact ⟨hp'.1, (inRange_iff hBnw).mpr ⟨by omega, by omega⟩⟩
  -- the records' blocks are unchanged
  have hagS : Agree st.data.dmem st'.data.dmem s.blocks := fun p hp => hs p fun hl => by
    have hpb : InRegions ([(g 23, 336)] ++ hBlocks g s) p := by
      obtain ⟨x, hx, hxp⟩ := hp
      exact ⟨x, by simp [hBlocks, hx], hxp⟩
    rcases hwr hl with h | h | h
    · exact (newBlk_byte (S := S) hnb hpb).2.2.1 h
    · exact not_in_rest (y := (g 22, 624)) (L := s.blocks) (hpw.sublist (List.sublist_cons_self _ _))
        (fun x hx => hnwL x (List.mem_cons_of_mem _ hx)) h hp
    · obtain ⟨x, hx, hxp⟩ := hp
      exact not_in_rest (y := (g 23, 336)) (L := hBlocks g s) hpw hnwL (h7 h).2 ⟨x, List.mem_cons_of_mem _ hx, hxp⟩
  -- the copies and the words
  have hcopy : ∀ c ∈ copiesExit, Same st.data.dmem st'.data.dmem
      (rspOf m0 - BitVec.ofNat 64 2064 + BitVec.ofNat 64 c.2.1) (g 22 + BitVec.ofNat 64 c.1) (8 * c.2.2) :=
    fun c hc => by
      have hsz : c.2.1 + 8 * c.2.2 ≤ 2072 ∧ c.1 + 8 * c.2.2 ≤ 624 := by
        revert c; decide
      have hmap : Mapped E0.mem0 (E0.base 0 + BitVec.ofNat 64 c.2.1) (8 * c.2.2) := fun i hi => by
        rw [Env.base_eq hb0, addr_add]
        exact hA.wf.mapped 0 _ _ hb0 (c.2.1 + i) (by omega)
      have := copy_same hm hb6 hsz.2 (List.all_eq_true.mp h347_writes.1 c hc) hmap
      rwa [Env.base_eq hb0] at this
  have hword : ∀ w ∈ wordsExit, ∀ t < 8, findWrite w.1 (w.2.1 + t) wH347.S0.mem = some (w.2.2, t) :=
    fun w hw => wrote_spec (List.all_eq_true.mp h347_writes.2 w hw)
  have hwsz : ∀ w ∈ wordsExit, (w.1 = 6 → w.2.1 + 8 ≤ 624) ∧ (w.1 = 1 → w.2.1 + 8 ≤ 24) := by decide
  have hu6 : ∀ {o v}, (6, o, v) ∈ wordsExit →
      UsizeAt st'.data.dmem (g 22 + BitVec.ofNat 64 o) (v.eval E0).toNat := fun {o v} hw =>
    usize_leaf hm hb6 ((hwsz _ hw).1 rfl) (hword _ hw)
  have hu1 : ∀ {o v}, (1, o, v) ∈ wordsExit →
      UsizeAt st'.data.dmem (reg m0 .rdi + BitVec.ofNat 64 o) (v.eval E0).toNat := fun {o v} hw =>
    usize_leaf hm hb1 ((hwsz _ hw).2 rfl) (hword _ hw)
  have hagx : ∀ {l : List (BitVec 64 × Nat)}, (∀ x ∈ l, x ∈ s.blocks) → Agree st.data.dmem st'.data.dmem l :=
    fun hl => hagS.mono hl
  -- JUMP's padding: fourteen zeros in the block, the last element the leaf's
  have hpad : EsAt st'.data.dmem (g 23) (List.replicate 14 0) := by
    refine ⟨by simp only [NoWrap, List.length_replicate]; omega, ?_⟩
    rw [zeros_bytes]
    intro i hi
    rw [List.length_replicate] at hi
    rw [List.getElem_replicate]
    by_cases hlo : i < 312
    · rw [hs _ fun hl => ?_]
      · exact (hby i (by rw [List.length_replicate]; exact hlo)).trans (by rw [List.getElem_replicate])
      · rcases hwr hl with h | h | h
        · exact NewBlk.not_mine (S := S) hB (show i < 336 by omega) h
        · exact apart_ne (x := (g 23, 336)) (y := (g 22, 624))
            (List.rel_of_pairwise_cons (show ((g 23, 336) :: (g 22, 624) :: s.blocks).Pairwise _ from hpw)
              List.mem_cons_self) hBnw (hnwL _ (by simp [hBlocks])) (inRange_add (by omega)) h
        · have := (h7 h).1
          rw [toNat_add_ofNat _ _ (by omega)] at this
          omega
    · obtain ⟨j, t, ht', hij⟩ : ∃ j t, t < 8 ∧ i = 312 + 8 * j + t := ⟨(i - 312) / 8, (i - 312) % 8, by omega, by omega⟩
      have hj : j < 3 := by omega
      have hw7 : (7, 8 * j, Sym.lit 0) ∈ wordsExit := by
        interval_cases j <;> decide
      have := bytes_at hm hb7 (off := 8 * j) (w := 8) (v := .lit 0) (by omega) (hword _ hw7) t ht'
      rw [h26, addr_add, addr_add, show 312 + (8 * j + t) = i by omega] at this
      rw [this]
      simp [byteOf, Sym.eval]
  -- the records moved into the result's buffer
  have hmv : ∀ {dst src w}, (dst, src, w) ∈ copiesExit → Same st.data.dmem st'.data.dmem
      (off (rspOf m0 - BitVec.ofNat 64 2064) src) (off (g 22) dst) (8 * w) := fun hc => hcopy _ hc
  obtain ⟨tx, tm, tset, tder, tkec, tcol, tfl⟩ := ht
  have hres : TablesAt st'.data.dmem (reg m0 .rdi) tablesRs (s.result (g 22) (g 23)) := by
    have r0 := hu1 (o := 0) (v := .lit 6) (List.getElem_mem (l := wordsExit) (n := 4) (by decide))
    have r8 := hu1 (o := 8) (v := .ptr 6 0) (List.getElem_mem (l := wordsExit) (n := 5) (by decide))
    have r16 := hu1 (o := 16) (v := .lit 6) (List.getElem_mem (l := wordsExit) (n := 6) (by decide))
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at r0
    refine ⟨⟨r0, ?_, r16, le_rfl, show 6 < 2 ^ 63 by decide, h22, h22a⟩, rfl, fun i hi hi' => ?_⟩
    · have : ((Sym.ptr 6 0).eval E0).toNat = (g 22).toNat := by
        show (E0.base 6 + BitVec.ofInt 64 0).toNat = _
        rw [Env.base_eq hb6, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
      rwa [this] at r8
    have hi6 : i < 6 := hi
    match i, hi6 with
    | 0, _ =>
      exact tx.move (hmv (dst := 0) (src := 1176) (w := 13) (by decide)) (hagx fun x hx => by simp [HShape.blocks, hx])
    | 1, _ =>
      exact tm.move (hmv (dst := 104) (src := 1032) (w := 13) (by decide))
          (hagx fun x hx => by simp [HShape.blocks, hx])
    | 2, _ =>
      exact tset.move (hmv (dst := 208) (src := 920) (w := 13) (by decide))
          (hagx fun x hx => by simp [HShape.blocks, hx])
    | 3, _ =>
      exact tder.move (hmv (dst := 312) (src := 88) (w := 13) (by decide))
          (hagx fun x hx => by simp [HShape.blocks, hx])
    | 5, _ =>
      exact tkec.move (hmv (dst := 520) (src := 1832) (w := 13) (by decide))
        (hagx fun x hx => by simp [HShape.blocks, hx])
    | 4, _ =>
      show TableAt st'.data.dmem (off (g 22) 416) ⟨4, jumpColumnsRs, List.replicate 14 0, flushesJumpRs⟩
        (s.jump (g 23))
      have w440 := hu6 (o := 440) (v := .var 24) (List.getElem_mem (l := wordsExit) (n := 0) (by decide))
      have w448 := hu6 (o := 448) (v := .var 23) (List.getElem_mem (l := wordsExit) (n := 1) (by decide))
      have w456 := hu6 (o := 456) (v := .var 24) (List.getElem_mem (l := wordsExit) (n := 2) (by decide))
      have w512 := hu6 (o := 512) (v := .lit 4) (List.getElem_mem (l := wordsExit) (n := 3) (by decide))
      simp only [Sym.eval] at w440 w448 w456
      rw [show E0.vars 24 = 14 from h24] at w440 w456
      refine ⟨tcol.move (hmv (dst := 416) (src := 872) (w := 3) (by decide)) (hagx fun x hx => by
        simp only [HShape.blocks, HShape.colBlocks, List.mem_append] at hx ⊢; tauto),
        ⟨?_, ?_, ?_, le_rfl, show 14 < 2 ^ 63 by decide, hn0, h8⟩, hpad, ?_, ?_⟩
      · show UsizeAt _ (g 22 + BitVec.ofNat 64 416 + BitVec.ofNat 64 24) _
        rw [addr_add]; exact w440
      · show UsizeAt _ (g 22 + BitVec.ofNat 64 416 + BitVec.ofNat 64 24 + BitVec.ofNat 64 8) _
        rw [addr_add, addr_add]; exact w448
      · show UsizeAt _ (g 22 + BitVec.ofNat 64 416 + BitVec.ofNat 64 24 + BitVec.ofNat 64 16) _
        rw [addr_add, addr_add]; exact w456
      · show FlushesAt _ (g 22 + BitVec.ofNat 64 416 + BitVec.ofNat 64 48) _ _
        rw [addr_add]
        exact tfl.move (hmv (dst := 464) (src := 440) (w := 6) (by decide))
          (hagx fun x hx => by simp [HShape.blocks, hx])
      · show UsizeAt _ (g 22 + BitVec.ofNat 64 416 + BitVec.ofNat 64 96) _
        rw [addr_add]; exact w512
  -- the blocks: the result's are the new ones
  have hRp := s.result_perm (g 22) (g 23)
  have hnew : ∀ x ∈ (s.result (g 22) (g 23)).blocks, NewBlk σ0 m0 σ st'.data x.1 x.2 := fun x hx =>
    (hnb x (hRp.mem_iff.mp hx)).kept hk
  have hS0' := hS0
  refine .done _ (.inl ⟨e1, e2, σ, s.result (g 22) (g 23), ⟨rtPost_saved e3 fun _ h => h, hrt'.1.1, hrt'.1.2.1,
    e4.mono fun a h => ?_,
    fun a h => (hrt'.2 a h).imp id .inl, hrt'.1.2.2, hrt'.threads⟩, hrt'.2, hres,
    ⟨fun x hx => ⟨(hnew x hx).1, (hnew x hx).2.1, fun i hi => ⟨((hnew x hx).2.2 i hi).1.imp id .inl,
      ((hnew x hx).2.2 i hi).2, NewBlk.not_stack hpre (hnew x hx) hi⟩⟩,
      (hRp.pairwise_iff fun {a b} h => by unfold Apart at h ⊢; omega).mpr hpw,
      hperm.trans (List.Perm.append_right _ hRp.symm)⟩, hm.df.trans hdf, hrt'.hole⟩)
  -- what changed: the frame, the result, the blocks handed out, the outer memory, what was unmapped
  have hout : ∀ {a}, Out σ0 S m0 a → σ0.own a ∨ scratch m0 S a := fun {a} h => h.imp id fun h => by
    unfold scratch
    rw [inRange_iff (by rw [rsp_sub hS0']; omega)] at h ⊢
    omega
  rcases h with h | h | h | h
  · rcases lim_cases hpre hS hA hstd (by decide) h with ⟨-, hsc, -⟩ | h | ⟨r, hr, b, n, hb, i, hi, rfl⟩
    · exact .inr (.inl hsc)
    · exact .inr (.inr (.inl h))
    · -- a block's byte: the runtime's at the entry or not data memory then
      have hown : ∀ {x}, x ∈ [(g 23, 336)] ++ hBlocks g s → ∀ {j}, j < x.2 →
          σ0.own (x.1 + BitVec.ofNat 64 j) ∨ scratch m0 S (x.1 + BitVec.ofNat 64 j) ∨
            InRange (reg m0 .rdi) 24 (x.1 + BitVec.ofNat 64 j) ∨
            (m0.dmem.get? (x.1 + BitVec.ofNat 64 j)).isNone := fun hx _ hj =>
        ((hnb _ hx).2.2 _ hj).1.elim .inl fun hu => .inr (.inr (.inr hu))
      have hr8 : r < 8 := by
        have := regions_lt (B := h347.toCut) (g' := g) hb
        have : h347.rs.length = 8 := rfl
        omega
      rcases (by omega : r = 6 ∨ r = 7) with rfl | rfl
      · rw [show (h347.regions g)[6]? = some (g 22, 624) from rfl, Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        exact hown (x := (g 22, 624)) (by simp [hBlocks]) hi
      · rw [show (h347.regions g)[7]? = some (g 26, 24) from rfl, Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        rw [h26, addr_add]
        exact hown (x := (g 23, 336)) (by simp) (show 312 + i < 336 by omega)
  · exact h.elim .inl fun hu => .inr (.inr (.inr hu))
  · exact (hout h).elim .inl fun h => .inr (.inl h)
  · exact .inr (.inr (.inr h))

/-- **Phase H**: from `h343` to the return, or a stop entry. -/
theorem phaseH (hp : Placed code k) (hmal : MallocSpec rt Sr) (hset : MemsetSpec Sr) (hSr : Sr + 2064 ≤ S)
    (hpre : TablesPreI rt S σ0 m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 h343 (HFacts rt σ0 m0 280 []) g st) :
    Eventually (step1 Host.exe) (Done rt S σ0 m0) st := by
  have hS : 2064 ≤ S := by omega
  refine Eventually.bind (h343_step hp hmal hSr hpre hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (hMal_step hp hset hSr hpre hA) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inr h)
  refine Eventually.bind (hSet_step hp hpre hS hA) fun st ⟨g, hA⟩ => ?_
  exact h347_step hp hpre hS hA

end

end

end ProverAsm.Bus.X64.LayoutTables.Tables
