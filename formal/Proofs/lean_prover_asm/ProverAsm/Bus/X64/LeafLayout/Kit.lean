module

public import ProverAsm.Bus.X64.LeafLayout.Entry
public import ProverAsm.Bus.X64.Coarsen.Vec
public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.Sort

/-!
# `leaf::layout`: what its cut proofs share

Every cut has the entry's four regions first (`rs0`: the frame, the result, the GOT slots of `malloc` and `free`;
`std_regions`). Their bytes are the frame's (on the stack) or the function's to read (`Mine`), and a byte of the
buffer it allocates is the runtime's at the entry or no data memory then (`heap_not_stack`, `heap_not_mine`): so a
copy loop's new regions, a part of the blocks and a part of the buffer, are apart from the rest (`fresh_loop`). A leaf
that writes the frame only keeps the runtime's state (`rtAt_leaf`) and the buffer's bytes (`heap_kept`); one that
writes the frame and a part of the buffer keeps the runtime's state too (`rtAt_copy`).
-/

namespace ProverAsm.Bus.X64.LeafLayout

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Whir ProverAsm.Contract.Bus.LeafLayout ProverAsm.Model.Bus.Balance
open ProverAsm.Bus.X64 (RtAt NewBlk)
open ProverAsm.Bus.X64.LayoutOf.StackOffsets (Out Hp Mine DirtyOk FrOnly base17 apart_of_disj)
open ProverAsm.Commit.X64 (toNat_sub_ofNat)

set_option Elab.async false

@[expose] public section

/-- Two apart ranges share no byte. -/
theorem not_both_of_apart {a b x : BitVec 64} {n m : Nat} (hna : NoWrap a n) (hnb : NoWrap b m)
    (h : Apart a n b m) (ha : InRange a n x) (hb : InRange b m x) : False := by
  unfold NoWrap at hna hnb
  unfold Apart at h
  rw [inRange_iff hna] at ha
  rw [inRange_iff hnb] at hb
  omega

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {bs : List Block} {m0 : MachineData}
  {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
  {Sy : SState}

/-- **A cut's first four regions are the entry's**: the frame, the result, the GOT slots. -/
theorem std_regions (hA : At2 k m0 80 (Out σ0 S m0) (Hp σ0 m0) c P g st) (hrs : ∀ r < 4, c.rs[r]? = rs0[r]?)
    (hcl : c.labels = labels0) :
    (c.regions g)[0]? = some (rspOf m0 - BitVec.ofNat 64 80, 88) ∧ (c.regions g)[1]? = some (reg m0 .rdi, 32) ∧
      (c.regions g)[2]? = some (gotAddr "malloc", 8) ∧ (c.regions g)[3]? = some (gotAddr "free", 8) := by
  have hlab : ∀ (j : Nat) (l : Label), c.labels.lookup (gotLabel l) = some (2 + j) →
      c.rs[2 + j]? = some (18 + j, 8) → (c.regions g)[2 + j]? = some (gotAddr l, 8) := fun j l hl hr => by
    have hb : (c.envAt k g st.data).regions[2 + j]? = some (g (18 + j), 8) := by
      show (c.regions g)[2 + j]? = _; rw [Cut.regions_get, hr]; rfl
    have := hA.m.labels _ _ hl
    rw [Env.base_eq hb] at this
    show (c.regions g)[2 + j]? = _
    rw [Cut.regions_get, hr]
    simp only [Option.map_some, this]; rfl
  refine ⟨?_, ?_, hlab 0 "malloc" (by rw [hcl]; rfl) (hrs 2 (by decide)),
    hlab 1 "free" (by rw [hcl]; rfl) (hrs 3 (by decide))⟩
  · rw [Cut.regions_get, hrs 0 (by decide)]
    show some (g 17, 88) = _
    rw [base17 hA]
  · rw [Cut.regions_get, hrs 1 (by decide)]
    show some (g 5, 32) = _
    rw [show (5 : Nat) = Reg64.rdi.idx from rfl, hA.fixed.regs .rdi]

/-- **The bytes of a cut's first four regions**: data memory at the entry, not the runtime's; the frame's on the
stack, the others the function's to read. -/
theorem std_bytes (hpre : LeafLayoutPre rt S σ0 bs m0) (hS : 80 ≤ S)
    (hA : At2 k m0 80 (Out σ0 S m0) (Hp σ0 m0) c P g st) (hrs : ∀ r < 4, c.rs[r]? = rs0[r]?)
    (hcl : c.labels = labels0) {r : Nat} (hr : r < 4) {b : BitVec 64} {n : Nat}
    (h : (c.regions g)[r]? = some (b, n)) :
    0 < n ∧ NoWrap b n ∧ ∀ i < n, (m0.dmem.get? (b + BitVec.ofNat 64 i)).isSome ∧ ¬σ0.own (b + BitVec.ofNat 64 i) ∧
      (if r = 0 then scratchRet m0 S (b + BitVec.ofNat 64 i) else Mine σ0 S m0 (b + BitVec.ofNat 64 i)) := by
  have hrt := pre_rt hpre
  obtain ⟨hS0, hS1⟩ := stack_facts hrt
  have h80 := toNat_sub_ofNat (x := rspOf m0) (n := 80) (by omega)
  obtain ⟨h0, h1, h2, h3⟩ := std_regions hA hrs hcl
  obtain ⟨hr1, -⟩ := rest_facts hpre
  have hrest : ∀ x ∈ (reg m0 .rdi, 32) :: gotRs, x = (b, n) → 0 < n ∧ NoWrap b n ∧ ∀ i < n,
      (m0.dmem.get? (b + BitVec.ofNat 64 i)).isSome ∧ ¬σ0.own (b + BitVec.ofNat 64 i) ∧
        Mine σ0 S m0 (b + BitVec.ofNat 64 i) := fun x hx he => by
    subst he
    obtain ⟨hnw, -, hm⟩ := hr1 _ hx
    refine ⟨?_, hnw, fun i hi => ⟨(hm i hi).1, (hm i hi).2.1, hm i hi⟩⟩
    simp only [List.mem_cons, gotRs, List.mem_map] at hx
    rcases hx with he | ⟨l, -, he⟩ <;> (rw [Prod.mk.injEq] at he; omega)
  match r, hr with
  | 0, _ =>
    rw [h0, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨by decide, by unfold NoWrap; rw [h80]; omega, fun i hi => ?_⟩
    have hfr : (rspOf m0 - BitVec.ofNat 64 80 + BitVec.ofNat 64 i).toNat = (rspOf m0).toNat - 80 + i := by
      rw [toNat_add_ofNat _ _ (by omega), h80]
    obtain ⟨hm, ho, -⟩ := frame_ok hrt hS (by rw [hfr]; omega) (by rw [hfr]; omega)
    exact ⟨hm, ho, frame_stack hrt hS (by rw [hfr]; omega) (by rw [hfr]; omega)⟩
  | 1, _ =>
    rw [h1, Option.some.injEq] at h
    obtain ⟨hn, hnw, hb⟩ := hrest _ List.mem_cons_self h
    exact ⟨hn, hnw, fun i hi => ⟨(hb i hi).1, (hb i hi).2.1, by simpa using (hb i hi).2.2⟩⟩
  | 2, _ =>
    rw [h2, Option.some.injEq] at h
    obtain ⟨hn, hnw, hb⟩ := hrest _ (by simp [gotRs, syms]) h
    exact ⟨hn, hnw, fun i hi => ⟨(hb i hi).1, (hb i hi).2.1, by simpa using (hb i hi).2.2⟩⟩
  | 3, _ =>
    rw [h3, Option.some.injEq] at h
    obtain ⟨hn, hnw, hb⟩ := hrest _ (by simp [gotRs, syms]) h
    exact ⟨hn, hnw, fun i hi => ⟨(hb i hi).1, (hb i hi).2.1, by simpa using (hb i hi).2.2⟩⟩

/-- **A copy loop's new regions**, region 4 (read-only) a part of the blocks, region 5 (born) a part of the buffer:
data memory now, not wrapping, apart from the others, the blocks' not outer memory, the buffer's outer memory or no
data memory at the entry. -/
theorem fresh_loop (hpre : LeafLayoutPre rt S σ0 bs m0) (hS : 80 ≤ S)
    (hA : At2 k m0 80 (Out σ0 S m0) (Hp σ0 m0) c P g st) (hrs : ∀ r < 4, c.rs[r]? = rs0[r]?)
    (hcl : c.labels = labels0) {B : Cut2} {g' : Nat → BitVec 64}
    (hB : ∀ r < 4, (B.regions g')[r]? = (c.regions g)[r]?) (hlen : B.rs.length = 6) (hro : B.ro = [2, 3, 4])
    (hborn : B.born = [5]) {d : MachineData} (hk : Kept m0.dmem d.dmem) {j L o : Nat} (hL : 0 < L)
    (hjL : 40 * j + o + L ≤ 40 * bs.length)
    (h4 : (B.regions g')[4]? = some (reg m0 .rsi + BitVec.ofNat 64 (40 * j + o), L)) {σ : RtState} {b : BitVec 64}
    {W : Nat} (hW : 0 < W) (h5 : (B.regions g')[5]? = some (b, W)) (hnb : NewBlk σ0 m0 σ d b W) :
    Fresh2 m0 d (Out σ0 S m0) B g' 4 := by
  have hrt := pre_rt hpre
  have hn40 := len40 hpre
  obtain ⟨-, -, ⟨hnwp, hmapp, -⟩, -⟩ := pre_parts hpre
  unfold NoWrap at hnwp
  have hap1 : Apart (reg m0 .rdi) 32 (reg m0 .rsi) (40 * bs.length) := by
    have := (pre_regions hpre).2
    simp only [leafAreas, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false] at this
    exact this.1 _ (.inl rfl)
  have hnwr : NoWrap (reg m0 .rdi) 32 := ((pre_regions hpre).1 (reg m0 .rdi, 32) (by simp [leafAreas])).1.1
  -- the blocks' part: the function's to read, in the blocks
  have hs : ∀ i < L, Mine σ0 S m0 (reg m0 .rsi + BitVec.ofNat 64 (40 * j + o) + BitVec.ofNat 64 i) ∧
      InRange (reg m0 .rsi) (40 * bs.length) (reg m0 .rsi + BitVec.ofNat 64 (40 * j + o) + BitVec.ofNat 64 i) :=
    fun i hi => by
      rw [addr_add]
      exact ⟨blocks_mine hpre (by omega), ProverAsm.Commit.X64.inRange_add _ (by omega)⟩
  have hnw4 : NoWrap (reg m0 .rsi + BitVec.ofNat 64 (40 * j + o)) L := NoWrap.shift hnwp hjL hL
  -- the buffer's part: the runtime's at the entry or no data memory then
  have hh : ∀ i < W, σ0.own (b + BitVec.ofNat 64 i) ∨ Unm m0 (b + BitVec.ofNat 64 i) := fun i hi =>
    (hnb.2.2 i hi).1
  -- the others: the entry's
  have hstd := fun r (hr : r < 4) b2 n2 (h2 : (B.regions g')[r]? = some (b2, n2)) =>
    std_bytes hpre hS hA hrs hcl hr (by rw [← hB r hr]; exact h2)
  intro r hr b' n' hb'
  have hr6 : r < 6 := by
    have := regions_lt (B := B.toCut) hb'; omega
  obtain rfl | rfl : r = 4 ∨ r = 5 := by omega
  · rw [h4, Option.some.injEq, Prod.mk.injEq] at hb'
    obtain ⟨rfl, rfl⟩ := hb'
    refine ⟨fun i hi => hk _ (by rw [addr_add]; exact hmapp _ (by omega)), hnw4, fun r2 b2 n2 hne h2 hro2 => ?_,
      fun _ i hi => mine_not_out hrt (hs i hi).1, fun h => by rw [hborn] at h; simp at h⟩
    have hr2 : r2 < 6 := by
      have := regions_lt (B := B.toCut) h2; omega
    match r2, hne, hr2, hro2 with
    | 0, _, _, _ =>
      obtain ⟨hn2, -, hb2⟩ := hstd 0 (by decide) b2 n2 h2
      exact apart_of_disj hL hn2 (fun i hi => (hs i hi).1) (fun i hi => (hb2 i hi).2.2)
        fun a h1 h2 => h1.2.2 (by simpa using h2)
    | 1, _, _, _ =>
      have e1 := (std_regions hA hrs hcl).2.1
      rw [← hB 1 (by decide), h2, Option.some.injEq, Prod.mk.injEq] at e1
      obtain ⟨rfl, rfl⟩ := e1
      exact apart_of_disj hL (by decide) (fun i hi => (hs i hi).2)
        (fun i hi => ProverAsm.Commit.X64.inRange_add _ hi)
        fun a h1 h2 => not_both_of_apart hnwr hnwp hap1 h2 h1
    | 2, _, _, hro2 => rw [hro] at hro2; simp at hro2
    | 3, _, _, hro2 => rw [hro] at hro2; simp at hro2
    | 5, _, _, _ =>
      rw [h5, Option.some.injEq, Prod.mk.injEq] at h2
      obtain ⟨rfl, rfl⟩ := h2
      exact apart_of_disj hL hW (fun i hi => (hs i hi).1) hh fun a h1 h2 => heap_not_mine h2 h1
    | _ + 6, _, h, _ => exact absurd h (by omega)
  · rw [h5, Option.some.injEq, Prod.mk.injEq] at hb'
    obtain ⟨rfl, rfl⟩ := hb'
    refine ⟨hnb.1, hnb.2.1, fun r2 b2 n2 hne h2 _ => ?_, fun h => absurd (by rw [hborn]; simp) h,
      fun _ i hi => (hh i hi).imp .inl fun h => Option.isNone_iff_eq_none.mp h⟩
    have hr2 : r2 < 6 := by
      have := regions_lt (B := B.toCut) h2; omega
    match r2, hne, hr2 with
    | 4, _, _ =>
      rw [h4, Option.some.injEq, Prod.mk.injEq] at h2
      obtain ⟨rfl, rfl⟩ := h2
      exact apart_of_disj hW hL hh (fun i hi => (hs i hi).1) fun a h1 h2 => heap_not_mine h1 h2
    | 0, _, _ | 1, _, _ | 2, _, _ | 3, _, _ =>
      obtain ⟨hn2, -, hb2⟩ := hstd _ (by decide) b2 n2 h2
      exact ProverAsm.Bus.X64.Coarsen.apart_newBlk hW hh hn2 fun i hi => ⟨(hb2 i hi).1, (hb2 i hi).2.1⟩
    | 5, hne, _ => exact absurd rfl hne
    | _ + 6, _, h => exact absurd h (by omega)

/-! ## Leaves -/

/-- **A byte of a frame range.** -/
theorem inLim_frame (hrt : RtPre rt S σ0 m0) (hS : 80 ≤ S) (hA : At2 k m0 80 (Out σ0 S m0) (Hp σ0 m0) c P g st)
    (hrs0 : c.rs[0]? = some (17, 88)) {lim : List (Nat × Nat × Nat)} (hl : FrOnly lim = true) {a : BitVec 64}
    (h : InLim (c.envAt k g st.data) lim a) :
    (rspOf m0).toNat - 80 ≤ a.toNat ∧ a.toNat < (rspOf m0).toNat + 8 := by
  obtain ⟨hS0, hS1⟩ := stack_facts hrt
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  have hb' : (c.regions g)[q.1]? = some (b, sz) := hb
  simp only [FrOnly, List.all_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hl
  obtain ⟨hq0, hq88⟩ := hl q hq
  rw [hq0, Cut.regions_get, hrs0] at hb'
  simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb'
  obtain ⟨rfl, rfl⟩ := hb'
  have hnw := hA.wf.noWrap q.1 _ _ hb
  rw [base17 hA] at h1 h2 hnw
  have h80 := toNat_sub_ofNat (x := rspOf m0) (n := 80) (by omega)
  rw [h80] at h1 h2 hnw
  exact ⟨by omega, by omega⟩

/-- The runtime owns no frame byte. -/
theorem frame_not_own (hrt : RtPre rt S σ0 m0) (hS : 80 ≤ S) {σ : RtState} {d : MachineData}
    (hra : RtAt rt σ0 m0 σ d) {a : BitVec 64} (h1 : (rspOf m0).toNat - 80 ≤ a.toNat)
    (h2 : a.toNat < (rspOf m0).toNat + 8) : ¬σ.own a := fun ho => by
  obtain ⟨hm, hn, -⟩ := frame_ok hrt hS h1 h2
  rcases hra.2.2 a ho with h | h
  · exact hn h
  · unfold Unm at h; rw [Option.isNone_iff_eq_none.mp h] at hm; cases hm

/-- The runtime owns no byte the function only reads. -/
theorem mine_not_own {σ : RtState} {d : MachineData} (hra : RtAt rt σ0 m0 σ d) {a : BitVec 64}
    (h : Mine σ0 S m0 a) : ¬σ.own a := fun ho => heap_not_mine (hra.2.2 a ho) h

/-- **The runtime across a leaf** that writes the frame only. -/
theorem rtAt_leaf (hrt : RtPre rt S σ0 m0) (hS : 80 ≤ S) (hA : At2 k m0 80 (Out σ0 S m0) (Hp σ0 m0) c P g st)
    (hrs0 : c.rs[0]? = some (17, 88)) (hm : Match (c.envAt k g st.data) Sy st'.data)
    {lim : List (Nat × Nat × Nat)} (hw : writesWithin Sy lim = true) (hl : FrOnly lim = true) {σ : RtState}
    (hra : RtAt rt σ0 m0 σ st.data) : RtAt rt σ0 m0 σ st'.data :=
  hra.frame (hm.sameOutside_within hA.wf hw) (hm.kept_ro hA.wf) (fun a ha => by
    obtain ⟨h1, h2⟩ := inLim_frame hrt hS hA hrs0 hl ha
    exact frame_not_own hrt hS hra h1 h2) fun l hl' i hi ha => by
    obtain ⟨h1, h2⟩ := inLim_frame hrt hS hA hrs0 hl ha
    exact hrt.2.2.2.2.2 l hl' i hi (frame_stack hrt hS h1 h2)

/-- **A byte the runtime owned or that was no data memory at the entry, across a leaf** that writes the frame
only. -/
theorem heap_kept (hrt : RtPre rt S σ0 m0) (hS : 80 ≤ S) (hA : At2 k m0 80 (Out σ0 S m0) (Hp σ0 m0) c P g st)
    (hrs0 : c.rs[0]? = some (17, 88)) (hm : Match (c.envAt k g st.data) Sy st'.data)
    {lim : List (Nat × Nat × Nat)} (hw : writesWithin Sy lim = true) (hl : FrOnly lim = true) {a : BitVec 64}
    (ha : σ0.own a ∨ Unm m0 a) : st'.data.dmem.get? a = st.data.dmem.get? a :=
  hm.sameOutside_within hA.wf hw a fun h => by
    obtain ⟨h1, h2⟩ := inLim_frame hrt hS hA hrs0 hl h
    exact heap_not_stack hrt ha (frame_stack hrt hS h1 h2)

/-- **A dirty byte** is on the stack, the runtime's at the entry, or was not data memory then. -/
theorem dirty_cases (hrt : RtPre rt S σ0 m0) (hS : 80 ≤ S) (hA : At2 k m0 80 (Out σ0 S m0) (Hp σ0 m0) c P g st)
    (hc : DirtyOk c = true) {a : BitVec 64} (h : InLim (c.envAt k g st.data) c.dirty a) :
    scratchRet m0 S a ∨ σ0.own a ∨ Unm m0 a := by
  obtain ⟨hS0, hS1⟩ := stack_facts hrt
  simp only [DirtyOk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Bool.or_eq_true, List.contains_eq_mem,
    decide_eq_true_eq] at hc
  obtain ⟨hrs, hd⟩ := hc
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  have hb' : (c.regions g)[q.1]? = some (b, sz) := hb
  obtain ⟨hr, hsz⟩ := hd q hq
  rw [sizeAt_of hb'] at hsz
  have hnw := hA.wf.noWrap q.1 b sz hb
  rcases hr with h0 | hborn
  · rw [h0] at hb'
    rw [Cut.regions_get, hrs] at hb'
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb'
    obtain ⟨rfl, rfl⟩ := hb'
    rw [base17 hA, toNat_sub_ofNat (by omega)] at h1 h2
    exact .inl (frame_stack hrt hS (by omega) (by omega))
  · obtain ⟨i, hi, rfl⟩ := addr_of_range (b := b) (a := a) (n := sz) (by omega) (by omega)
    rcases hA.born q.1 hborn b sz hb' i hi with h | h
    · exact (out_cases hrt h).elim (fun h => .inr (.inl h)) .inl
    · exact .inr (.inr (by unfold Unm; rw [h]; rfl))

/-- **A byte the function only reads is as at the entry.** -/
theorem mine_kept (hrt : RtPre rt S σ0 m0) (hS : 80 ≤ S) (hA : At2 k m0 80 (Out σ0 S m0) (Hp σ0 m0) c P g st)
    (hc : DirtyOk c = true) {a : BitVec 64} (ha : Mine σ0 S m0 a) : st.data.dmem.get? a = m0.dmem.get? a := by
  refine hA.frame a fun h => ?_
  rcases h with h | h | h | h
  · rcases dirty_cases hrt hS hA hc h with h | h | h
    · exact ha.2.2 h
    · exact ha.2.1 h
    · exact ha.not_unm h
  · exact h.elim ha.2.1 ha.not_unm
  · exact mine_not_out hrt ha h
  · exact ha.not_unm h

/-! ## The stack of a callee -/

variable {Sr : Nat}

/-- A callee's stack, entered 80 bytes below the entry's RSP with `Sr` bytes, is the function's. -/
theorem callee_stack (hrt : RtPre rt S σ0 m0) (hSr : Sr + 80 ≤ S) {d : MachineData}
    (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 80) {a : BitVec 64} (ha : scratchRet d Sr a) :
    scratchRet m0 S a ∧ a.toNat < (rspOf m0).toNat - 72 := by
  obtain ⟨hS0, hS1⟩ := stack_facts hrt
  have h80 := toNat_sub_ofNat (x := rspOf m0) (n := 80) (by omega)
  unfold scratchRet at ha ⊢
  rw [hd] at ha
  have h3 : (rspOf m0 - BitVec.ofNat 64 80 - BitVec.ofNat 64 Sr).toNat = (rspOf m0).toNat - 80 - Sr := by
    rw [toNat_sub_ofNat (by omega), h80]
  rw [inRange_iff (by omega), h3] at ha
  rw [inRange_iff (by rw [toNat_sub_ofNat hS0]; omega), toNat_sub_ofNat hS0]
  omega

/-- A callee's scratch stack: below the frame, the function's outer memory. -/
theorem callee_scratch (hrt : RtPre rt S σ0 m0) (hSr : Sr + 80 ≤ S) {d : MachineData}
    (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 80) {a : BitVec 64} (ha : scratch d Sr a) :
    Out σ0 S m0 a ∧ a.toNat < (rspOf m0).toNat - 80 ∧ scratchRet m0 S a := by
  obtain ⟨hS0, hS1⟩ := stack_facts hrt
  have h80 := toNat_sub_ofNat (x := rspOf m0) (n := 80) (by omega)
  unfold scratch at ha
  rw [hd] at ha
  have h3 : (rspOf m0 - BitVec.ofNat 64 80 - BitVec.ofNat 64 Sr).toNat = (rspOf m0).toNat - 80 - Sr := by
    rw [toNat_sub_ofNat (by omega), h80]
  rw [inRange_iff (by omega), h3] at ha
  refine ⟨.inr ?_, by omega, ?_⟩
  · rw [inRange_iff (by rw [toNat_sub_ofNat hS0]; omega), toNat_sub_ofNat hS0]
    omega
  · unfold scratchRet
    rw [inRange_iff (by rw [toNat_sub_ofNat hS0]; omega), toNat_sub_ofNat hS0]
    omega

/-- **A callee's runtime precondition**, entered 80 bytes below the entry's RSP. -/
theorem callee_rtPre (hrt : RtPre rt S σ0 m0) (hSr : Sr + 80 ≤ S) {σ : RtState} {d : MachineData}
    (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 80) (hk : Kept m0.dmem d.dmem) (hra : RtAt rt σ0 m0 σ d) :
    RtPre rt Sr σ d := by
  obtain ⟨hS0, hS1⟩ := stack_facts hrt
  have h80 := toNat_sub_ofNat (x := rspOf m0) (n := 80) (by omega)
  refine ⟨⟨by rw [hd, h80]; omega, by rw [hd, h80]; omega, fun i hi => ?_⟩, hra.1, hra.2.1.1,
    fun a ha ho => ?_, hra.2.1.2, fun l hl i hi h => hrt.2.2.2.2.2 l hl i hi (callee_stack hrt hSr hd h).1⟩
  · have := hk _ (hrt.1.2.2 (S - 80 - Sr + i) (by omega))
    have he : rspOf m0 - BitVec.ofNat 64 S + BitVec.ofNat 64 (S - 80 - Sr + i) =
        rspOf d - BitVec.ofNat 64 Sr + BitVec.ofNat 64 i := by
      apply BitVec.eq_of_toNat_eq
      rw [hd, toNat_add_ofNat _ _ (by rw [toNat_sub_ofNat hS0]; omega), toNat_sub_ofNat hS0,
        toNat_add_ofNat _ _ (by rw [toNat_sub_ofNat (by omega), h80]; omega), toNat_sub_ofNat (by omega), h80]
      omega
    rwa [he] at this
  · exact heap_not_stack hrt (hra.2.2 a ho) (callee_stack hrt hSr hd ha).1

end

end

end ProverAsm.Bus.X64.LeafLayout
