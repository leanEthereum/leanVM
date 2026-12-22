module

public import ProverAsm.Bus.X64.LayoutTables.Extend.Entry

/-!
# `spec_extend`: `do_reserve_and_handle`

When fewer than `n` elements are free, `do_reserve_and_handle(&vec.buf, len, n)` with `24` in RCX, entered at the
frame's base from the entry's leaf: its precondition (`reserve_pre`), its effect on the cut's regions
(`reserve_eff`), and the heap after it, a buffer with room for the `n` forms (`reserve_heap`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.Extend

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier ProverAsm.Bus.X64.LayoutTables.Term
open ProverAsm.Statement.TranscriptTier (BlocksLive LiveSwap NotOwned stackRegion)

set_option Elab.async false

@[expose] public section

/-- The old buffer as `RawVec`'s header has it. -/
abbrev hdr (b : Buf) : Statement.TranscriptTier.VecHdr := ⟨BitVec.ofNat 64 b.cap, b.ptr⟩

theorem bytesOf_congr {d d' : DataMem} {a : BitVec 64} {n : Nat}
    (h : ∀ i < n, d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) :
    NativeRustcX64.bytesOf d' a n = NativeRustcX64.bytesOf d a n := by
  simp only [NativeRustcX64.bytesOf]
  exact List.map_congr_left fun i hi => by rw [h i (List.mem_range.mp hi)]

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr H : Nat} {σ0 : RtState} {b : Buf} {l : Nat} {fs : List FormRs}
  {ts : List (Option Node)} {hs : List Nat} {m0 : MachineData}

/-- A byte of the callee's stack and return address, entered at the frame's base, is the function's stack. -/
theorem callee_byte (hC : Ctx 96 S [] (σX σ0 b) m0) (hSr : Sr + 96 ≤ S) {d1 : MachineData}
    (hrsp : rspOf d1 = rspOf m0 - BitVec.ofNat 64 96) {i : Nat} (hi : i < Sr + 8) :
    scratchRet m0 S (rspOf d1 - BitVec.ofNat 64 Sr + BitVec.ofNat 64 i) :=
  (callee_stack hC hSr hrsp (inRange_add hi)).1

/-- **A range off the stack is apart from the callee's stack.** -/
theorem apart_callee (hC : Ctx 96 S [] (σX σ0 b) m0) (hSr : Sr + 96 ≤ S) {d1 : MachineData}
    (hrsp : rspOf d1 = rspOf m0 - BitVec.ofNat 64 96) {a : BitVec 64} {n : Nat} (hn : 0 < n) (hnw : NoWrap a n)
    (hst : Apart a n (rspOf m0 - BitVec.ofNat 64 S) (S + 8)) :
    Apart a n (rspOf d1 - BitVec.ofNat 64 Sr) (Sr + 8) :=
  apart_of_sep (Q := fun p => ¬scratchRet m0 S p) hn (by omega)
    (fun i hi => not_scratchRet_of_apart hnw hst hC.stack.1 hC.stack.2 hi)
    fun i hi hq => hq (callee_byte hC hSr hrsp hi)

/-- **`do_reserve_and_handle`'s precondition**, entered at the frame's base with the `Vec` and its old buffer as at
the entry. -/
theorem reserve_pre (h : SpecExtendPre rt S H σ0 b l fs ts hs m0) (hC : Ctx 96 S [] (σX σ0 b) m0)
    (hSr : Sr + 96 ≤ S) {d1 : MachineData} (hrsp : rspOf d1 = rspOf m0 - BitVec.ofNat 64 96)
    (hk : Kept m0.dmem d1.dmem) (hdf : d1.df = false) (hrt : RtOk rt (σX σ0 b) m0 σ0 d1)
    (hsame : ∀ i < 24, d1.dmem.get? (reg m0 .rdi + BitVec.ofNat 64 i) = m0.dmem.get? (reg m0 .rdi + BitVec.ofNat 64 i))
    (hrdi : reg d1 .rdi = reg m0 .rdi) (hrsi : (reg d1 .rsi).toNat = l) (hrcx : (reg d1 .rcx).toNat = 24) :
    Statement.RawVec.ReservePreFor 24 8 false rt Sr σ0 (hdr b) d1 ∧ (reg d1 .rcx).toNat = 24 := by
  obtain ⟨hcap0, hptr0, -, hl, hc63, -, -⟩ := h.2.2.2.1
  obtain ⟨hnwV, hstV, hblV, hnoV⟩ := pre_rs h (r := (reg m0 .rdi, 24)) (List.mem_cons_self ..)
  have hcn : b.cap < 2 ^ 64 := by omega
  have hcap : (BitVec.ofNat 64 b.cap).toNat = b.cap := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcn]
  have hblk : (hdr b).block 24 = b.block 24 := Pair.hdr_block b hcn
  have hold : ∀ x ∈ b.block 24, x ∈ σ0.live ∧ Mapped m0.dmem x.1 x.2 ∧ NoWrap x.1 x.2 ∧ 0 < x.2 ∧
      Apart x.1 x.2 (rspOf m0 - BitVec.ofNat 64 S) (S + 8) := fun x hx =>
    let hb := pre_blk h (List.mem_append_left _ hx)
    ⟨hb.1, hb.2.1, hb.2.2.1, Counted.Buf.block_pos (by decide) x hx, hb.2.2.2.1⟩
  have hsame' : ∀ o, o + 8 ≤ 24 → ∀ i < 8, d1.dmem.get? (off (reg m0 .rdi) o + BitVec.ofNat 64 i) =
      m0.dmem.get? (off (reg m0 .rdi) o + BitVec.ofNat 64 i) := fun o ho i hi => by
    rw [off, addr_add]; exact hsame _ (by omega)
  have hnwS : NoWrap (rspOf d1 - BitVec.ofNat 64 Sr) (Sr + 8) := by
    obtain ⟨hS0, hS1⟩ := hC.stack
    unfold NoWrap; rw [hrsp, rsp_sub (by rw [rsp_sub (by omega)]; omega), rsp_sub (by omega)]; omega
  have hnwV' : (reg m0 .rdi).toNat + 24 ≤ 2 ^ 64 := hnwV
  have hstV' : Apart (reg m0 .rdi) 24 (rspOf m0 - BitVec.ofNat 64 S) (S + 8) := hstV
  have hV16 : NoWrap (reg m0 .rdi) 16 := by unfold NoWrap; omega
  have hVS : Apart (reg m0 .rdi) 16 (rspOf d1 - BitVec.ofNat 64 Sr) (Sr + 8) :=
    apart_callee hC hSr hrsp (by decide) hV16 (by unfold Apart at hstV' ⊢; omega)
  refine ⟨⟨hdf, callee_rtPre hC hSr hrsp hk hrt, ?_, by rw [hrsi, hcap]; exact hl, ?_,
    ⟨fun h => absurd h Bool.false_ne_true, ?_, ?_, ?_⟩⟩, hrcx⟩
  · rw [hrdi]
    refine ⟨Pair.wordAt_of_usizeAt ?_, Pair.wordAt_of_usizeAt ?_⟩
    · rw [hcap]
      exact UsizeAt.of_eq hcap0 fun i hi => hsame i (by omega)
    · exact UsizeAt.of_eq hptr0 (hsame' 8 (by omega))
  · rw [hblk]
    exact fun x hx => ⟨(hold x hx).1, fun i hi => hk _ ((hold x hx).2.1 i hi), (hold x hx).2.2.1⟩
  · rw [hblk, hrdi]
    refine ⟨fun r hr => ?_, ?_⟩
    · simp only [List.mem_cons] at hr
      rcases hr with rfl | rfl | hr
      · exact hV16
      · exact hnwS
      · exact (hold r hr).2.2.1
    · refine List.Pairwise.cons (fun y hy => ?_) (List.Pairwise.cons (fun y hy => ?_) ?_)
      · simp only [List.mem_cons] at hy
        rcases hy with rfl | hy
        · exact hVS
        · have := hblV y (List.mem_append_left _ hy)
          unfold Apart at this ⊢; dsimp only at this ⊢; omega
      · obtain ⟨-, -, hnw, hpos, hst⟩ := hold y hy
        exact Or.symm (apart_callee hC hSr hrsp hpos hnw hst)
      · rcases (show b.block 24 = [] ∨ b.block 24 = [(b.ptr, 24 * b.cap)] by
          unfold Buf.block; split <;> simp) with h0 | h1
        · rw [h0]; exact List.Pairwise.nil
        · rw [h1]; exact List.pairwise_singleton _ _
  · rw [hrdi]
    rintro p ⟨r, hr, hin⟩
    simp only [List.mem_singleton] at hr
    subst hr
    have hnw' : (reg m0 .rdi).toNat + 24 ≤ 2 ^ 64 := hnwV
    have hin' : InRange (reg m0 .rdi) 24 p := by
      unfold InRange at hin ⊢; simp only at hin; omega
    exact h.2.2.2.2.2.2.2.2.2.2.1 p ⟨_, List.mem_cons_self .., hin'⟩
  · rw [hrdi]
    intro lb hlb t ht hin
    exact h.2.2.2.2.2.2.2.2.2.2.2.1 lb hlb t ht (by unfold InRange at hin ⊢; omega)

/-- **A byte of the function's own, off the header** at RDI, across `do_reserve_and_handle`. -/
theorem mine_post (hC : Ctx 96 S [] (σX σ0 b) m0) (hSr : Sr + 96 ≤ S) {d1 d2 : MachineData}
    (hrsp : rspOf d1 = rspOf m0 - BitVec.ofNat 64 96) (hk : Kept m0.dmem d1.dmem) {σ' : RtState}
    (hpost : RtPost rt Sr σ0 σ' (fun p ↦ InRange (reg d1 .rdi) 16 p ∨ InRegions (b.block 24) p) d1 d2)
    {p : BitVec 64} (hp : Mine [] (σX σ0 b) S m0 p) (hv : ¬InRange (reg d1 .rdi) 16 p) :
    d2.dmem.get? p = d1.dmem.get? p :=
  hpost.2.2.2.1 p fun hR => by
    rcases hR with h | h | (h | h) | h
    · exact hp.2.1 (.inl h)
    · exact hp.2.2.1 (callee_out hC hSr hrsp h).2.2
    · exact hv h
    · exact hp.2.1 (.inr h)
    · have := hk _ hp.1; rw [Option.isNone_iff_eq_none.mp h] at this; cases this

/-- **The heap after `do_reserve_and_handle`**: a buffer with room for the `n` forms, no clone. -/
theorem reserve_heap (h : SpecExtendPre rt S H σ0 b l fs ts hs m0) (hC : Ctx 96 S [] (σX σ0 b) m0)
    (hSr : Sr + 96 ≤ S) {d1 d2 : MachineData} (hrsp : rspOf d1 = rspOf m0 - BitVec.ofNat 64 96)
    (hk : Kept m0.dmem d1.dmem)
    (hsame : ∀ a, InRange (reg m0 .rdi) 24 a ∨ InRegions (b.block 24) a → d1.dmem.get? a = m0.dmem.get? a)
    (hrdi : reg d1 .rdi = reg m0 .rdi) (hrsi : (reg d1 .rsi).toNat = l) (hrdx : (reg d1 .rdx).toNat = fs.length)
    (hn : 0 < fs.length) (hpost : Statement.RawVec.ReservePostFor 24 8 rt Sr σ0 (hdr b) d1 d2) :
    ∃ b', Heap rt σ0 b l fs m0 b' [] d2 := by
  obtain ⟨hcap0, hptr0, hlen0, hl, hc63, -, -⟩ := h.2.2.2.1
  obtain ⟨hnwV, -, -, hnoV⟩ := pre_rs h (r := (reg m0 .rdi, 24)) (List.mem_cons_self ..)
  have hnwV' : (reg m0 .rdi).toNat + 24 ≤ 2 ^ 64 := hnwV
  have hcn : b.cap < 2 ^ 64 := by omega
  obtain ⟨σ', h', hrp, hraw, hcap', hsz, hal, hbl, hby, hlive, hmov, hno, -, -⟩ := hpost
  rw [Pair.hdr_block b hcn] at hrp hlive hmov
  let b' : Buf := ⟨h'.cap.toNat, h'.ptr⟩
  have hb' : b'.block 24 = h'.block 24 := Pair.buf_block h'
  rw [← hb'] at hbl hlive hmov
  rw [hrsi, hrdx] at hcap'
  have hc'pos : 0 < b'.cap := by show 0 < h'.cap.toNat; omega
  have hmem' := buf_block_mem hc'pos
  have hpw0 := (pre_rt h).2.2.1.2.1
  have hvm : ∀ p, InRange (reg m0 .rdi) 24 p → Mine [] (σX σ0 b) S m0 p := fun p hp => by
    rw [inRange_iff hnwV'] at hp
    obtain ⟨j, hj, rfl⟩ := addr_of_range hp.1 hp.2
    exact vec_mine h hj
  have hown : ∀ a, σ'.own a → (σX σ0 b).own a ∨ Unm m0 a := fun a ho => by
    rcases hrp.2.2.2.2.1 a ho with h1 | h1 | h1 | h1
    · exact .inl (.inl h1)
    · exact .inr (unm_of_kept hk h1)
    · exact absurd ho (hno a ⟨_, List.mem_singleton_self _, h1⟩)
    · exact .inl (.inr h1)
  refine ⟨b', σ', ⟨⟨hrp.2.1, hrp.2.2.1, hrp.2.2.2.2.2⟩, hown⟩, ⟨?_, ?_, ?_, by show l ≤ h'.cap.toNat; omega, by show h'.cap.toNat < 2 ^ 63; omega,
    (hrp.2.2.1.2.2 _ (hbl _ hmem').1).2.2, hal⟩, by show l + fs.length ≤ h'.cap.toNat; omega, hsz, ?_, ?_,
    fun x hx => ?_, ?_, ?_⟩
  · rw [← hrdi]
    exact usizeAt_of_wordAt hraw.1 (BitVec.isLt _)
  · rw [← hrdi]
    exact usizeAt_of_wordAt hraw.2 (BitVec.isLt _)
  · -- the length, untouched
    refine UsizeAt.of_eq hlen0 fun i hi => ?_
    have hin : InRange (reg m0 .rdi) 24 (off (reg m0 .rdi) 16 + BitVec.ofNat 64 i) := by
      rw [off, addr_add]; exact inRange_add (by omega)
    rw [mine_post hC hSr hrsp hk hrp (hvm _ hin) (by
      rw [hrdi, inRange_iff (by omega), off, addr_add, toNat_add_ofNat _ _ (by omega)]; omega),
      hsame _ (.inl hin)]
  · -- the old elements' bytes
    have e : NativeRustcX64.bytesOf d1.dmem (hdr b).ptr (24 * l) = NativeRustcX64.bytesOf m0.dmem b.ptr (24 * l) :=
      bytesOf_congr fun i hi => hsame _ (.inr ⟨_, buf_block_mem (b := b) (by omega), inRange_add (by omega)⟩)
    rw [hrsi] at hby
    rw [← e]
    exact hby
  · intro x
    rw [hlive, List.mem_append, Pair.mem_foldl_erase hpw0 fun y hy => Pair.not_apart_self
      (Counted.Buf.block_pos (by decide) y hy), List.flatMap_nil, List.append_nil]
    tauto
  · rw [List.flatMap_nil, List.append_nil] at hx
    obtain ⟨hxl, hxm, hxn⟩ := hbl x hx
    refine ⟨hxm, hxn, fun i hi => ⟨?_, hrp.2.2.1.1 x hxl i hi⟩⟩
    rcases hmov with he | hH
    · rw [he] at hx
      exact .inl (.inr ⟨x, hx, inRange_add hi⟩)
    · rcases ((hH x hx).2.2 i hi).1 with h1 | h1 | h1
      · exact .inl (.inl h1)
      · exact .inr (unm_of_kept hk h1)
      · exact .inl (.inr h1)
  · rw [List.flatMap_nil, List.append_nil]
    rcases (show b'.block 24 = [] ∨ b'.block 24 = [(b'.ptr, 24 * b'.cap)] by
      unfold Buf.block; split <;> simp) with h0 | h1
    · rw [h0]; exact List.Pairwise.nil
    · rw [h1]; exact List.pairwise_singleton _ _
  · rintro p ⟨r, hr, hin⟩ ho
    simp only [List.mem_singleton] at hr
    subst hr
    by_cases h16 : InRange (reg d1 .rdi) 16 p
    · exact hno p ⟨_, List.mem_singleton_self _, h16⟩ ho
    · have hm := hvm p hin
      rcases hrp.2.2.2.2.1 p ho with h1 | h1 | h1 | h1
      · exact hm.2.1 (.inl h1)
      · have := hk _ hm.1; rw [Option.isNone_iff_eq_none.mp h1] at this; cases this
      · exact h16 h1
      · exact hm.2.1 (.inr h1)

/-- **`do_reserve_and_handle`'s effect on the entry's regions**: it writes the header (`(1, 0, 16)`), the
runtime's memory, its stack, the old buffer and what was unmapped. -/
theorem reserve_eff (h : SpecExtendPre rt S H σ0 b l fs ts hs m0) (hC : Ctx 96 S [] (σX σ0 b) m0)
    (hSr : Sr + 96 ≤ S) {d1 d2 : MachineData} (hrsp : rspOf d1 = rspOf m0 - BitVec.ofNat 64 96)
    (hk : Kept m0.dmem d1.dmem) (hrdi : reg d1 .rdi = reg m0 .rdi) {σ' : RtState}
    (hpost : RtPost rt Sr σ0 σ' (fun p ↦ InRange (reg d1 .rdi) 16 p ∨ InRegions (b.block 24) p) d1 d2)
    {B : Cut2} {g' : Nat → BitVec 64} {p : Nat} :
    CallEff (entry.envAt k (g0 m0) m0) (Out 96 [] (σX σ0 b) S m0) m0 B g' p [(1, 0, 16)]
      (fun a => σ0.own a ∨ scratch d1 Sr a ∨ InRegions (b.block 24) a ∨ (d1.dmem.get? a).isNone) d1 d2 where
  frame := hpost.2.2.2.1.mono fun a hx => by
    rcases hx with hx | hx | (hx | hx) | hx
    · exact .inr (.inl (.inl hx))
    · exact .inr (.inl (.inr (.inl hx)))
    · obtain ⟨hnwV, -, -, -⟩ := pre_rs h (r := (reg m0 .rdi, 24)) (List.mem_cons_self ..)
      have hnwV' : (reg m0 .rdi).toNat + 24 ≤ 2 ^ 64 := hnwV
      rw [hrdi, inRange_iff (by omega)] at hx
      exact .inl ⟨(1, 0, 16), List.mem_singleton_self _, reg m0 .rdi, 24, by rw [entry_regions]; rfl,
        by simp only; omega, by simp only; omega⟩
    · exact .inr (.inl (.inr (.inr (.inl hx))))
    · exact .inr (.inl (.inr (.inr (.inr hx))))
  rc a h := by
    rcases h with h | h | h | h
    · exact .inl (.inl (.inl h))
    · exact .inl (callee_out hC hSr hrsp h).1
    · exact .inl (.inl (.inr h))
    · exact .inr (unm_of_kept hk h)
  apart r bb n hr i hi hR := by
    rw [entry_regions] at hr
    have hm : (m0.dmem.get? (bb + BitVec.ofNat 64 i)).isSome ∧ ¬(σX σ0 b).own (bb + BitVec.ofNat 64 i) ∧
        ¬scratchRet m0 S (bb + BitVec.ofNat 64 i) ∨
        ((rspOf m0).toNat - 96 ≤ (bb + BitVec.ofNat 64 i).toNat ∧
          (m0.dmem.get? (bb + BitVec.ofNat 64 i)).isSome ∧ ¬(σX σ0 b).own (bb + BitVec.ofNat 64 i)) := by
      match r, hr with
      | 0, hr =>
        cases hr
        have hf := frame_ok hC (frame_in hC hi).1 (frame_in hC hi).2
        exact .inr ⟨(frame_in hC hi).1, hf.1, hf.2.1⟩
      | 1, hr => cases hr; exact .inl ⟨(vec_mine h hi).1, (vec_mine h hi).2.1, (vec_mine h hi).2.2.1⟩
    have hmap : (m0.dmem.get? (bb + BitVec.ofNat 64 i)).isSome := hm.elim (·.1) (·.2.1)
    have hno : ¬(σX σ0 b).own (bb + BitVec.ofNat 64 i) := hm.elim (·.2.1) (·.2.2)
    rcases hR with h1 | h1 | h1 | h1
    · exact hno (.inl h1)
    · obtain ⟨-, hlt, hsr⟩ := callee_out hC hSr hrsp h1
      rcases hm with h2 | h2
      · exact h2.2.2 hsr
      · omega
    · exact hno (.inr h1)
    · have := hk _ hmap; rw [Option.isNone_iff_eq_none.mp h1] at this; cases this
  kept := hpost.1.2
  saved := hpost.1.1

end

end

end ProverAsm.Bus.X64.LayoutTables.Extend
