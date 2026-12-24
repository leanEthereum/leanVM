module

public import ProverX64V3Clmul.Ntt.Deep.DeferZero
public import ProverX64V3Clmul.Ntt.Deep.Callees
public import ProverX64V3Clmul.Ntt.Scratch.Regrow
public meta import ProverX64V3Clmul.Ntt.Deep.Walks

/-!
# `DeepPass::in_place`'s closure: a deferred task's lines regrown

With the lines needed past the capacity, `c233` calls `pcs`'s `do_reserve_and_handle` on worker `0`'s
`RawVecInner` (the cell's bytes `8` to `24`), through `ReserveSpecFor` (`c233_c240`).

`Ok.runF_regrow`: `GrownPost` on the borrowed claim. The new block `l'` is handed out (`Moved`: the runtime's,
unmapped or the old line's bytes), so it was not live before, and it replaces the old line among the live blocks; the
call's writes (the runtime's memory, the call's stack, the `RawVecInner`, the old line, unmapped memory) are the claim's
stack or memory the runtime could change at the claim's start outside the blocks handed out since. `acc_rt` keeps the
sinks' accumulator with worker `0`'s line now `l'`; worker `0`'s scratch holds `l'` (`ScratchF.regrow`); the window's
words are kept; the heap's blocks are apart from the new line, and worker `0`'s line at the start, if still live, is
`l'` or a block of the heap.
-/

namespace ProverX64V3Clmul.Ntt.Deep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Commit.TransformJobs
open ProverX64V3Clmul.Ntt.DeepDeepPassClosure0
open ProverX64V3Clmul.Ntt (ScratchF hdrOf block_hdrOf inRegions_hdrOf block_of_pos cell8_sub not_cell8)
open ProverX64V3Clmul.Ntt.HandOver (Acc acc_rt inRange_add' inRange_one live_not_rtMem isNone_of_kept some_none
  ofNat_toNat')
open ProverAsm.Statement.TranscriptTier (VecHdr BlocksLive NotOwned Moved stackRegion)
open ProverAsm.Statement.RawVec (RawVecAt ReserveSpecFor ReservePreFor)
open ProverX64V3Clmul.Ntt.Transpose (pcsReserveSym)
open ProverAsm.Witness.X64.Tramp (eq_add_of_inRange)
open ProverAsm.Witness.X64.Tramp.Run (apart_of_ne)

set_option Elab.async false

public section

/-- `do_reserve_and_handle`'s copy in `pcs`, as the walk names it. -/
@[expose] def pcsLbl : Label :=
  "_RINvNvMs2_NtCsgFX3jaOk65H_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECs1Q7I9Pn6ABD_14pcs_x86v3clmul"

theorem pcsLbl_eq : pcsLbl = pcsReserveSym := by simp [pcsLbl, pcsReserveSym]

/-- The old lines' block, as `hdrOf` gives it. -/
theorem block_hdrOf' {l : BitVec 64 × Nat} (hl : l.2 < 2 ^ 64) :
    (hdrOf l).block lineBytes = if l.2 = 0 then [] else [lineBlock l] :=
  block_hdrOf hl

/-- A byte of a sublist's range is one of the list's. -/
theorem inLim_mono {env : Env} {l1 l2 : List (Nat × Nat × Nat)} (h : ∀ q ∈ l1, q ∈ l2) {a : BitVec 64}
    (ha : InLim env l1 a) : InLim env l2 a :=
  let ⟨q, hq, rest⟩ := ha
  ⟨q, h q hq, rest⟩

namespace DCtx

variable {x : DCtx} [Host] {k : Nat}

/-- **`do_reserve_and_handle`'s `GrownPost` keeps the borrowed claim**, worker `0`'s line now the new block. -/
theorem Ok.runF_regrow (hx : x.Ok) {Em : DataMem} {G : BitVec 64 → Prop} {σ : RtState} {l : BitVec 64 × Nat}
    {f len : Nat} {d1 d2 : MachineData} (h : x.RunF Em G σ l f len d1) {n' Sc' : Nat}
    (hrsp : rspOf d1 = rspOf x.m0 - BitVec.ofNat 64 n') (hn : Sc' + n' ≤ x.S) {σ' : RtState} {h' : VecHdr}
    (hpost : RtPost x.rt Sc' σ σ' (fun p ↦ InRange (x.cell0 + 8#64) 16 p ∨
      ProverAsm.Statement.TranscriptTier.InRegions ((hdrOf l).block lineBytes) p) d1 d2)
    (hraw : RawVecAt d2.dmem (x.cell0 + 8#64) h') (hgt : l.2 < h'.cap.toNat) (hlen : len ≤ h'.cap.toNat)
    (hal : h'.ptr.toNat % lineBytes = 0) (hbl : BlocksLive σ' d2.dmem (h'.block lineBytes))
    (hlive : σ'.live = h'.block lineBytes ++ ((hdrOf l).block lineBytes).foldl List.erase σ.live)
    (hmv : Moved Sc' σ σ' d1 d2 ((hdrOf l).block lineBytes) (h'.block lineBytes))
    (hno : NotOwned σ' [(x.cell0 + 8#64, 16)]) (hhk : HoleKept d1 d2) (hdf : d2.df = false) :
    ∃ G', x.RunF Em G' σ' (h'.ptr, h'.cap.toNat) f len d2 := by
  have acc := h.acc
  have hT := hx.T_pos
  have hL0 : (Function.update x.lines 0 l) 0 = l := by simp
  have hL'0 : (Function.update x.lines 0 (h'.ptr, h'.cap.toNat)) 0 = (h'.ptr, h'.cap.toNat) := by simp
  have hlbl : (lineBlock l).2 = 64 * l.2 := rfl
  have hlbn : (lineBlock (h'.ptr, h'.cap.toNat)).2 = 64 * h'.cap.toNat := rfl
  have hc0 : 0 < h'.cap.toNat := by omega
  have hblk : h'.block lineBytes = [lineBlock (h'.ptr, h'.cap.toNat)] := by unfold lineBytes; exact block_of_pos hc0
  have hmem' : lineBlock (h'.ptr, h'.cap.toNat) ∈ h'.block lineBytes := by rw [hblk]; exact List.mem_singleton_self _
  obtain ⟨hlv', hmap', hnw'⟩ := hbl _ hmem'
  have hrt' : RtAt x.rt σ' d2.dmem := ⟨hpost.2.1, hpost.2.2.1, hpost.2.2.2.2.2⟩
  have hk : Kept d1.dmem d2.dmem := hpost.1.2
  have hstk : ∀ p, scratch d1 Sc' p → scratch x.m0 x.S p := fun p hp ↦ (hx.callee_stk hrsp hn hp).1
  have hcnw : NoWrap x.cell0 scratchCellBytes := h.scr.2.2.2.2.2.2.2.2.2
  have hl64 : l.2 < 2 ^ 64 := by have := h.scr.2.2.2.2.2.2.1; unfold NoWrap lineBytes at this; omega
  have hbo := block_hdrOf' hl64
  have hold : ∀ p, ProverAsm.Statement.TranscriptTier.InRegions ((hdrOf l).block lineBytes) p →
      InRange (lineBlock l).1 (lineBlock l).2 p := fun p hp ↦ inRegions_hdrOf hp
  have hlo := fun p (hp : InRange (lineBlock l).1 (lineBlock l).2 p) ↦ hx.line_rtMem h hp
  have hpos' : 0 < (lineBlock (h'.ptr, h'.cap.toNat)).2 := by rw [hlbn]; omega
  -- the new block: handed out of the runtime's memory, unmapped memory or the old line
  have hHand : ∀ j < (lineBlock (h'.ptr, h'.cap.toNat)).2, (σ.own ((lineBlock (h'.ptr, h'.cap.toNat)).1 + BitVec.ofNat 64 j) ∨
      (d1.dmem.get? ((lineBlock (h'.ptr, h'.cap.toNat)).1 + BitVec.ofNat 64 j)).isNone ∨
      ProverAsm.Statement.TranscriptTier.InRegions ((hdrOf l).block lineBytes) ((lineBlock (h'.ptr, h'.cap.toNat)).1 + BitVec.ofNat 64 j)) := by
    rcases hmv with he | hH
    · exfalso
      rw [hblk, hbo] at he
      split at he
      · exact List.cons_ne_nil _ _ he
      · have := congrArg Prod.snd (List.cons.inj he).1
        omega
    · exact fun j hj ↦ ((hH _ hmem').2.2 j hj).1
  have hnewb : ∀ p, InRange (lineBlock (h'.ptr, h'.cap.toNat)).1 (lineBlock (h'.ptr, h'.cap.toNat)).2 p →
      σ.own p ∨ (d1.dmem.get? p).isNone ∨ InRange (lineBlock l).1 (lineBlock l).2 p := fun p hp ↦ by
    obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hp
    rcases hHand j hj with h1 | h1 | h1
    · exact .inl h1
    · exact .inr (.inl h1)
    · exact .inr (.inr (hold _ h1))
  -- the new block was not live
  have hfresh : lineBlock (h'.ptr, h'.cap.toNat) ∉ σ.live := fun hb ↦ by
    have hp0 : InRange (lineBlock (h'.ptr, h'.cap.toNat)).1 (lineBlock (h'.ptr, h'.cap.toNat)).2 ((lineBlock (h'.ptr, h'.cap.toNat)).1 + BitVec.ofNat 64 0) := inRange_add' hpos'
    obtain ⟨hno0, hmap0⟩ := live_not_rtMem acc.rtAt hb hp0
    rcases hnewb _ hp0 with h1 | h1 | h1
    · exact hno0 h1
    · exact some_none hmap0 h1
    · have hne : lineBlock (h'.ptr, h'.cap.toNat) ≠ lineBlock l := fun he ↦ by
        have := congrArg Prod.snd he
        omega
      exact live_apart acc.rtAt hb (hlo _ h1).2.2 hne hp0 h1
  -- the live blocks after the call
  have hnd : σ.live.Nodup := List.Pairwise.imp_of_mem (fun ha _ hap he ↦ by
    subst he
    have := (acc.rtAt.2.1.2.2 _ ha).2.2.2.2.1
    rcases hap with h | h <;> omega) acc.rtAt.2.1.2.1
  have hlive' : ∀ b ∈ σ'.live, b = lineBlock ((Function.update x.lines 0 (h'.ptr, h'.cap.toNat)) 0) ∨ (b ∈ σ.live ∧ b ≠ lineBlock ((Function.update x.lines 0 l) 0)) := by
    intro b hb
    rw [hlive, List.mem_append, hblk, hbo] at hb
    rw [hL'0, hL0]
    rcases hb with hb | hb
    · exact .inl (List.mem_singleton.mp hb)
    · refine .inr ?_
      by_cases hl0 : l.2 = 0
      · simp only [hl0, ↓reduceIte, List.foldl_nil] at hb
        refine ⟨hb, fun he ↦ ?_⟩
        have := (acc.rtAt.2.1.2.2 _ hb).2.2.2.2.1
        rw [he, hlbl, hl0] at this
        omega
      · simp only [hl0, ↓reduceIte, List.foldl_cons, List.foldl_nil] at hb
        exact ⟨((List.Nodup.mem_erase_iff hnd).mp hb).2, ((List.Nodup.mem_erase_iff hnd).mp hb).1⟩
  have hkeep' : ∀ b ∈ σ.live, b ≠ lineBlock ((Function.update x.lines 0 l) 0) → b ∈ σ'.live := by
    intro b hb hne
    rw [hL0] at hne
    rw [hlive, hbo]
    refine List.mem_append_right _ ?_
    by_cases hl0 : l.2 = 0
    · simp only [hl0, ↓reduceIte, List.foldl_nil]; exact hb
    · simp only [hl0, ↓reduceIte, List.foldl_cons, List.foldl_nil]
      exact (List.mem_erase_of_ne hne).mpr hb
  -- another worker's line is not worker `0`'s
  have hother : ∀ k < x.T, k ≠ 0 → 0 < (x.lines k).2 → lineBlock (x.lines k) ≠ lineBlock l := by
    intro k hk hk0 hpos he
    have hlk0 : lineBlock (x.lines k) ∈ x.σ0.live := (hx.tls k hk).2.1 hpos
    have hl0live : lineBlock ((Function.update x.lines 0 l) 0) ∈ x.σ0.live := by rw [hL0, ← he]; exact hlk0
    have h00 := acc.linesNew 0 hT hl0live
    rw [hL0] at h00
    have hpk : InRange (lineBlock (x.lines k)).1 (lineBlock (x.lines k)).2
        ((lineBlock (x.lines k)).1 + BitVec.ofNat 64 0) :=
      inRange_add' (by show 0 < lineBytes * (x.lines k).2; unfold lineBytes; omega)
    exact (hx.tls k hk).2.2.1 0 hT hk0 _ (.inr hpk) (.inr (by rw [← (he.trans h00)]; exact hpk))
  have hll : ∀ k < x.T, 0 < ((Function.update x.lines 0 (h'.ptr, h'.cap.toNat)) k).2 → lineBlock ((Function.update x.lines 0 (h'.ptr, h'.cap.toNat)) k) ∈ σ'.live := by
    intro k hk hpos
    by_cases hk0 : k = 0
    · subst hk0; rw [hL'0]; exact hlv'
    · have e1 : (Function.update x.lines 0 (h'.ptr, h'.cap.toNat)) k = x.lines k := Function.update_of_ne hk0 _ _
      have e2 : (Function.update x.lines 0 l) k = x.lines k := Function.update_of_ne hk0 _ _
      rw [e1] at hpos ⊢
      have hlv := acc.linesLive k hk (by rw [e2]; exact hpos)
      rw [e2] at hlv
      exact hkeep' _ hlv (by rw [hL0]; exact hother k hk hk0 hpos)
  have hnew0 : lineBlock ((Function.update x.lines 0 (h'.ptr, h'.cap.toNat)) 0) ∈ x.σ0.live → lineBlock ((Function.update x.lines 0 (h'.ptr, h'.cap.toNat)) 0) = lineBlock (x.lines 0) := by
    rw [hL'0]
    intro h0
    by_cases hex : ∃ i < x.T, lineBlock (h'.ptr, h'.cap.toNat) = lineBlock (x.lines i)
    · obtain ⟨i, hi, he⟩ := hex
      by_cases hi0 : i = 0
      · subst hi0; exact he
      · exfalso
        have hpi : 0 < (x.lines i).2 := by
          have := congrArg Prod.snd he
          have : (lineBlock (x.lines i)).2 = 64 * (x.lines i).2 := rfl
          omega
        have e2 : (Function.update x.lines 0 l) i = x.lines i := Function.update_of_ne hi0 _ _
        have hlv := acc.linesLive i hi (by rw [e2]; exact hpi)
        rw [e2, ← he] at hlv
        exact hfresh hlv
    · exact absurd (acc.keeps _ h0 fun i hi he ↦ hex ⟨i, hi, he⟩) hfresh
  have hnewl : ∀ p, InRange (lineBlock ((Function.update x.lines 0 (h'.ptr, h'.cap.toNat)) 0)).1 (lineBlock ((Function.update x.lines 0 (h'.ptr, h'.cap.toNat)) 0)).2 p → RtMem x.σ0 x.T x.lines x.m0.dmem p := by
    rw [hL'0]
    intro p hp
    rcases hnewb p hp with h1 | h1 | h1
    · exact acc.own p h1
    · exact .inr (.inl (isNone_of_kept acc.kept h1))
    · exact (hlo p h1).1
  have hown : ∀ p, σ'.own p → σ.own p ∨ (d1.dmem.get? p).isNone ∨
      InRange (lineBlock ((Function.update x.lines 0 l) 0)).1 (lineBlock ((Function.update x.lines 0 l) 0)).2 p := by
    rw [hL0]
    intro p hp
    rcases hpost.2.2.2.2.1 p hp with h1 | h1 | (h1 | h1)
    · exact .inl h1
    · exact .inr (.inl h1)
    · exact absurd hp (hno p ⟨_, List.mem_singleton_self _, h1⟩)
    · exact .inr (.inr (hold p h1))
  have hHl : ∀ b ∈ x.H d1.dmem, b ≠ lineBlock ((Function.update x.lines 0 l) 0) := by
    rw [hL0]
    intro b hb he
    have hpos := (acc.rtAt.2.1.2.2 b (acc.heapLive b hb)).2.2.2.2.1
    have hin : InRange b.1 b.2 (b.1 + BitVec.ofNat 64 0) := inRange_add' hpos
    exact hx.line_heap h (by rw [← he]; exact hin) b hb hin
  -- the call's writes
  have hnn : ∀ p, (∀ b ∈ σ.live, b ≠ lineBlock l → ¬ InRange b.1 b.2 p) →
      ¬ NewLive x.σ0 σ' x.T x.lines (Function.update x.lines 0 (h'.ptr, h'.cap.toNat)) p := by
    rintro p hp ⟨b, hb, -, hne, hin⟩
    rcases hlive' b hb with he | ⟨hbσ, hne'⟩
    · exact hne 0 hT he
    · exact hp b hbσ (by rwa [hL0] at hne') hin
  let W : BitVec 64 → Prop := fun p ↦ σ.own p ∨ scratch d1 Sc' p ∨
    (InRange (x.cell0 + 8#64) 16 p ∨ ProverAsm.Statement.TranscriptTier.InRegions ((hdrOf l).block lineBytes) p) ∨
    (d1.dmem.get? p).isNone
  have hs : SameOutside d1.dmem d2.dmem W := hpost.2.2.2.1
  have hW : ∀ p, W p → x.Stk p ∨ (RtMem x.σ0 x.T x.lines x.m0.dmem p ∧ ¬ NewLive x.σ0 σ' x.T x.lines (Function.update x.lines 0 (h'.ptr, h'.cap.toNat)) p) := by
    rintro p (ho | hsc | (hc | hol) | hun)
    · exact .inr ⟨acc.own p ho, hnn p fun b hb _ hin ↦ (live_not_rtMem acc.rtAt hb hin).1 ho⟩
    · exact .inl (.inl (hstk p hsc))
    · exact .inl (.inr (cell8_sub hcnw hc))
    · exact .inr ⟨(hlo p (hold p hol)).1, hnn p fun b hb hne hin ↦ live_apart acc.rtAt hb (hlo p (hold p hol)).2.2 hne hin
        (hold p hol)⟩
    · exact .inr ⟨.inr (.inl (isNone_of_kept acc.kept hun)), hnn p fun b hb _ hin ↦
        some_none (live_not_rtMem acc.rtAt hb hin).2 hun⟩
  have hWJ : ∀ p, W p → ¬ x.Jx p := fun p hw hj ↦ (hW p hw).elim (fun hs ↦ (hx.stk_safe hs).1 hj)
    fun ⟨hr, _⟩ ↦ hx.jx_rtMem hj hr
  have hWH : ∀ p, W p → ∀ b ∈ x.H d1.dmem, ¬ InRange b.1 b.2 p := by
    rintro p (ho | hsc | (hc | hol) | hun) b hb hin
    · exact (live_not_rtMem acc.rtAt (acc.heapLive b hb) hin).1 ho
    · exact acc.safe_not_heap (hx.stk_safe (.inl (hstk p hsc))) b hb hin
    · exact acc.safe_not_heap (hx.stk_safe (.inr (cell8_sub hcnw hc))) b hb hin
    · exact hx.line_heap h (hold p hol) b hb hin
    · exact some_none (live_not_rtMem acc.rtAt (acc.heapLive b hb) hin).2 hun
  have hH : x.H d2.dmem = x.H d1.dmem := (hx.heapReads d1.dmem d2.dmem fun p hp ↦ (hs p fun hw ↦
    hp.elim (hWJ p hw) fun ⟨b, hb, hin⟩ ↦ hWH p hw b hb hin).symm).symm
  have acc' := acc_rt (w := 0) (lines'' := (Function.update x.lines 0 (h'.ptr, h'.cap.toNat))) acc hT hrt' hk hs hH hW hWJ hWH
    (fun k hk ↦ by show Function.update x.lines 0 (h'.ptr, h'.cap.toNat) k = Function.update x.lines 0 l k
                   rw [Function.update_of_ne hk, Function.update_of_ne hk])
    hlive' hkeep' hll (by rw [hL'0]; exact hfresh) hnew0 hnewl hown hHl hhk
  -- worker `0`'s scratch, the window, the claim's writes
  have hscr : ScratchF d2.dmem x.cell0 (h'.ptr, h'.cap.toNat) f len := by
    refine ScratchF.regrow h.scr hk hs (fun i hi hi' hRp ↦ ?_) hraw.1
      (by rw [show x.cell0 + 16#64 = x.cell0 + 8#64 + 8#64 by rw [BitVec.add_assoc]; rfl]; exact hraw.2)
      hlen hal hnw' hmap'
    have hci : InRange x.cell0 scratchCellBytes (x.cell0 + BitVec.ofNat 64 i) := inRange_add' hi
    rcases hRp with ho | hsc | (hc | hol) | hun
    · exact acc.safe_not_own (hx.cell_safe hT hci) ho
    · exact (hx.offRt _ (.inr (hx.scratch_ret (hstk _ hsc)))).2.2 0 hT (.inl hci)
    · exact not_cell8 hcnw hi hi' hc
    · exact (hx.cell_safe hT hci).not_rtMem (hlo _ (hold _ hol)).1
    · exact some_none (h.scr.2.2.2.2.2.2.2.2.1 i hi) hun
  refine ⟨_, acc', hscr, fun i hi ↦ ?_, (h.wr.trans hs).mono fun p hp ↦ hp.elim id fun hw ↦ ?_, hdf,
    fun b hb hb0 p hin hp' ↦ ?_, fun hl0 ↦ ?_⟩
  · have hwin := win_mem (x := x) (inRange_add' hi)
    have hsafe := hx.jb_safe hwin
    rw [hs _ fun hw ↦ ?_]
    · exact h.win i hi
    · rcases hw with ho | hsc | (hc | hol) | hun
      · exact acc.safe_not_own hsafe ho
      · exact hx.stackJ _ (hx.scratch_ret (hstk _ hsc)) (.inl hwin)
      · exact (hx.offRt _ (.inl (.inl hwin))).2.2 0 hT (.inl (cell8_sub hcnw hc))
      · exact hsafe.not_rtMem (hlo _ (hold _ hol)).1
      · exact some_none (acc.kept _ hsafe.2.2.1) hun
  · rcases hW p hw with hs' | ⟨hr, -⟩
    · exact .inl hs'
    · exact .inr (.inr (.inr (.inr hr)))
  · rw [hH] at hb
    have hbσ := acc.heapLive b hb
    have hne : b ≠ lineBlock (h'.ptr, h'.cap.toNat) := fun he ↦ hfresh (he ▸ hbσ)
    exact live_apart hrt' (hkeep' b hbσ (hHl b hb)) hlv' hne hin hp'
  · rcases hlive' _ hl0 with he | ⟨hbσ, hne⟩
    · exact .inl (by rw [he, hL'0])
    · rw [hH]
      exact .inr ((h.lineOld hbσ).resolve_left (by rwa [hL0] at hne))

/-- **`do_reserve_and_handle`'s call** (`c233`), to `c240` with the lines grown past the lines needed, or a stop:
its precondition on worker `0`'s `RawVecInner`, then `runF_regrow`. -/
theorem c233_c240 (hp : Placed code k) (hx : x.Ok) (hres : ReserveSpecFor pcsReserveSym lineBytes lineBytes true x.rt x.Sc)
    {t : Nat} {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k x.m0 208 x.Out NoH c233 (x.P233 t) g st) :
    Eventually (step1 Host.exe)
      (fun st' ↦ (∃ g', At2 k x.m0 208 x.Out NoH c240 (x.P240 t) g' st') ∨ AtStop st') st := by
  obtain ⟨hpd, G, σ, l, len, hF, hln, hcl, g48, g53⟩ := hA.p
  have hgh := hpd.1
  let env := c233.envAt k g st.data
  have hT := hx.T_pos
  have hfb := hx.fb_toNat; have := hx.rsp_lt; have := hx.S_le; have := hx.sr; have hsc := hx.sc
  have hcnw : NoWrap x.cell0 scratchCellBytes := hF.scr.2.2.2.2.2.2.2.2.2
  have hnw : l.1.toNat + 64 * l.2 ≤ 2 ^ 64 := hF.scr.2.2.2.2.2.2.1
  have hl64 : l.2 < 2 ^ 64 := by omega
  have hlenl : len ≤ l.2 := hF.scr.2.2.2.1.2
  have htk : t < x.held / 2 ^ x.lt := Nat.lt_of_lt_of_le hpd.2.2.2.1 hx.stop_le
  have hc8' : 8 * x.chunk ≤ 2 ^ 64 := by
    have := hx.win_nw; have := hx.len_eq
    have : x.chunk ≤ x.len := by rw [hx.len_eq]; exact Nat.le_mul_of_pos_left _ (by omega)
    omega
  have hc8 : x.chunk + 7 < 2 ^ 64 := by omega
  have hnl64 : x.need < 2 ^ 64 := by unfold need; omega
  have hreg0 : env.regions[0]? = some (x.fb, 216) := by
    rw [show env.regions[0]? = _ from regions_rsH (c := c233) (by decide) hgh (r := 0) (by decide)]; rfl
  have hb7 : env.regions[7]? = some (x.cell0, 40) := by
    rw [show env.regions[7]? = _ from regions_rsH (c := c233) (by decide) hgh (r := 7) (by decide)]; rfl
  refine At2.walk hp hA w233 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  obtain ⟨rsp0, rdi0, rsi0, rdx0, rcx0, r80⟩ := w233_0_regs
  have hk := hm.kept_ro hA.wf
  have hwi : writesWithin w233.S0 [(0, 48, 72)] = true := by
    have := w233_0
    simp only [callOk2, Bool.and_eq_true] at this
    exact this.1.1.1.1.2
  have hW := hm.sameOutside_within hA.wf hwi
  have hF1 := hx.runF_own hF (fun a h ↦ .inl (hx.lim_scratch (c := c233) rfl hgh.1 (by decide) h)) hW hk
    (hm.df.trans hF.df) (hF.scr.of_sameOutside hk hW fun i hi hw ↦
      (hx.offRt _ (.inr (hx.scratch_ret (hx.lim_scratch (c := c233) rfl hgh.1 (by decide) hw)))).2.2 0 hT
        (.inl (inRange_add' hi)))
  have hrsp : rspOf st1.data = rspOf x.m0 - BitVec.ofNat 64 160 := (hm.regs .rsp _ rsp0).trans (by
    show env.base 0 + BitVec.ofInt 64 48 = _
    rw [Env.base_eq hreg0]
    exact fb48 _)
  have hrdi : reg st1.data .rdi = x.cell0 + 8#64 := (hm.regs .rdi _ rdi0).trans hgh.2.2.2.2.2.2.2.2.1
  have hrsiN : (reg st1.data .rsi).toNat = len := by
    rw [show reg st1.data .rsi = _ from hm.regs .rsi _ rsi0]
    show (g 48).toNat = _
    rw [g48, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hrdxN : (reg st1.data .rdx).toNat = x.need - len := by
    rw [show reg st1.data .rdx = _ from hm.regs .rdx _ rdx0]
    show (g 53 - g 48).toNat = _
    rw [g53, g48, ofNat_sub_ofNat' (by omega) hnl64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  obtain ⟨hpre, hstkR⟩ := hx.rtPre_callF hF1 hrsp (n := 160) (S' := x.Sc) (by omega)
  have hcapN : (hdrOf l).cap.toNat = l.2 := by
    show (BitVec.ofNat 64 l.2).toNat = l.2
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hl64]
  have hbo := block_hdrOf' hl64
  have hlo := fun p (hp : InRange (lineBlock l).1 (lineBlock l).2 p) ↦ hx.line_rtMem hF1 hp
  have cel : ∀ i < 16, InRange x.cell0 scratchCellBytes (x.cell0 + 8#64 + BitVec.ofNat 64 i) :=
    fun i hi ↦ cell8_sub hcnw (inRange_add' hi)
  have e1 : (rspOf st1.data).toNat = (rspOf x.m0).toNat - 160 := by
    rw [hrsp, BitVec.toNat_sub_of_le (by rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega),
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have e2 : (rspOf st1.data - BitVec.ofNat 64 x.Sc).toNat = (rspOf x.m0).toNat - 160 - x.Sc := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega),
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), e1]
  have stk : ∀ j < x.Sc + 8, scratchRet x.m0 x.S (rspOf st1.data - BitVec.ofNat 64 x.Sc + BitVec.ofNat 64 j) :=
    fun j hj ↦ hstkR _ (inRange_add' hj)
  have hpreR : ReservePreFor lineBytes lineBytes true x.rt x.Sc σ (hdrOf l) st1.data := by
    have nw1 : NoWrap (x.cell0 + 8#64) 16 := by
      unfold NoWrap scratchCellBytes at *
      rw [NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega)]
      omega
    have nw2 : NoWrap (rspOf st1.data - BitVec.ofNat 64 x.Sc) (x.Sc + 8) := by unfold NoWrap; rw [e2]; omega
    have ap12 : Apart (x.cell0 + 8#64) 16 (rspOf st1.data - BitVec.ofNat 64 x.Sc) (x.Sc + 8) :=
      apart_of_ne (by decide) (by omega) fun i hi j hj he ↦
        (hx.offRt _ (.inr (stk j hj))).2.2 0 hT (.inl (he ▸ cel i hi))
    refine ⟨hF1.df, hpre, ?_, ?_, ?_, fun _ ↦ ⟨?_, ?_⟩, ?_, fun p hp ↦ ?_, fun s hs i hi hin ↦ ?_⟩
    · rw [hrdi]
      refine ⟨by rw [hcapN]; exact hF1.scr.2.1, ?_⟩
      rw [BitVec.add_assoc]
      exact hF1.scr.2.2.1
    · rw [hrsiN, hcapN]; exact hlenl
    · show BlocksLive σ st1.data.dmem ((hdrOf l).block lineBytes)
      rw [hbo]
      split
      · intro b hb; exact absurd hb List.not_mem_nil
      · next hl0 =>
        intro b hb
        rw [List.mem_singleton] at hb
        subst hb
        have hp0 : InRange (lineBlock l).1 (lineBlock l).2 ((lineBlock l).1 + BitVec.ofNat 64 0) :=
          inRange_add' (by show 0 < lineBytes * l.2; unfold lineBytes; omega)
        exact ⟨(hlo _ hp0).2.2, hF1.scr.2.2.2.2.2.2.2.1, hF1.scr.2.2.2.2.2.2.1⟩
    · rw [show reg st1.data .rcx = _ from hm.regs .rcx _ rcx0]; rfl
    · rw [show reg st1.data .r8 = _ from hm.regs .r8 _ r80]; rfl
    · rw [hrdi]
      show ProverAsm.Statement.TranscriptTier.Disjoint
        ((x.cell0 + 8#64, 16) :: (rspOf st1.data - BitVec.ofNat 64 x.Sc, x.Sc + 8) :: (hdrOf l).block lineBytes)
      rw [hbo]
      split
      · refine ⟨fun r hr ↦ ?_, List.pairwise_pair.mpr ap12⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · exact nw1
        · exact nw2
      · next hl0 =>
        have hlp : 0 < lineBytes * l.2 := by unfold lineBytes; omega
        have lin : ∀ j < lineBytes * l.2, InRange (lineBlock l).1 (lineBlock l).2 (l.1 + BitVec.ofNat 64 j) :=
          fun j hj ↦ inRange_add' hj
        refine ⟨fun r hr ↦ ?_, List.Pairwise.cons (fun r hr ↦ ?_)
          (List.Pairwise.cons (fun r hr ↦ ?_) (List.pairwise_singleton _ _))⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl
          · exact nw1
          · exact nw2
          · exact hF1.scr.2.2.2.2.2.2.1
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl
          · exact ap12
          · exact apart_of_ne (Nat.succ_pos _) hlp fun i hi j hj he ↦
              (hx.cell_safe hT (he ▸ cel i hi)).not_rtMem (hlo _ (lin j hj)).1
        · rw [List.mem_singleton] at hr
          subst hr
          exact apart_of_ne (by omega) hlp fun i hi j hj he ↦
            (hx.stack_safe (he ▸ stk i hi)).not_rtMem (hlo _ (lin j hj)).1
    · rw [hrdi] at hp
      obtain ⟨b, hb, hp⟩ := hp
      rw [List.mem_singleton] at hb
      subst hb
      exact hF1.acc.safe_not_own (hx.cell_safe hT (cell8_sub hcnw hp))
    · rw [hrdi] at hin
      exact hx.stk_got (.inr (cell8_sub hcnw hin)) s hs i hi (inRange_one.mpr rfl)
  have hpc' : Stop.Ok env k st1 (.call pcsLbl 240) := hpc
  rw [pcsLbl_eq] at hpc'
  have hstk : ∀ p, scratch st1.data x.Sc p → scratch x.m0 x.S p ∧
      (rspOf x.m0).toNat - 160 - x.Sc ≤ p.toNat ∧ p.toNat < (rspOf x.m0).toNat - 160 :=
    fun p hp ↦ hx.callee_stk hrsp (by omega) hp
  have hlim : ∀ a, x.fb.toNat ≤ a.toNat → a.toNat < x.fb.toNat + 48 → InLim env [(0, 0, 48)] a :=
    fun a h1 h2 ↦ ⟨(0, 0, 48), List.mem_singleton_self _, x.fb, 216, hreg0, by simpa using h1, h2⟩
  let clim : List (Nat × Nat × Nat) := [(0, 0, 48), (7, 8, 24)]
  have hcl8 : ∀ a, InRange (x.cell0 + 8#64) 16 a → InLim env clim a := fun a h ↦ by
    unfold NoWrap scratchCellBytes at hcnw
    have e : (x.cell0 + 8#64).toNat = x.cell0.toNat + 8 := NativeRustcX64.Sym.toNat_add_ofNat _ 8 (by omega)
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [e]; omega), e] at h
    exact ⟨(7, 8, 24), by simp [clim], x.cell0, 40, hb7, by dsimp only; omega, by dsimp only; omega⟩
  have hline : ∀ a, ProverAsm.Statement.TranscriptTier.InRegions ((hdrOf l).block lineBytes) a →
      InRange (lineBlock l).1 (lineBlock l).2 a := fun a h ↦ inRegions_hdrOf h
  let Rc : BitVec 64 → Prop := fun a ↦ σ.own a ∨ (scratch st1.data x.Sc a ∧ ¬ InLim env clim a) ∨
    ProverAsm.Statement.TranscriptTier.InRegions ((hdrOf l).block lineBytes) a ∨ (st1.data.dmem.get? a).isNone
  have rcOut : ∀ a, Rc a → x.Out a ∨ Unm x.m0 a := fun a h ↦ by
    rcases h with h | ⟨h, hl⟩ | h | h
    · exact .inl (hx.own_out hF1.acc h)
    · obtain ⟨hs, h1, h2⟩ := hstk a h
      refine .inl (hx.stack_out (hx.scratch_ret hs) fun hf ↦ hl (inLim_mono (by simp [clim]) (hlim a ?_ (by omega))))
      rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega)] at hf
      exact hf.1
    · exact .inl fun ho ↦ (hx.own_safe ho).not_rtMem (hlo a (hline a h)).1
    · exact .inr (isNone_of_kept (hA.kept.trans hk) h)
  refine (At2.callS (Stp := AtStop) (H' := NoH) (P' := x.P240 t) hA hm hpc' (hres σ (hdrOf l)) hpreR rfl
    (σ := []) (res := []) (resM := []) (p := 17) (lim := [(0, 48, 72)]) (clim := clim) (cp := []) (Rc := Rc) w233_0
    fun st2 hq ↦ ?_).mono fun st' h ↦ h.imp (fun h ↦ ⟨_, h⟩) id
  obtain ⟨σ', h', hpost, hraw, hroom, -, hal', hbl', -, hlive, hmv, hno, -, hhk, hdf2⟩ := hq
  rw [hrdi] at hpost hraw hno
  rw [hrsiN, hrdxN] at hroom
  obtain ⟨G', hrunR⟩ := hx.runF_regrow hF1 hrsp (n' := 160) (Sc' := x.Sc) (by omega) hpost hraw (by omega) (by omega)
    hal' hbl' hlive hmv hno hhk hdf2
  refine ⟨⟨hpost.2.2.2.1.mono fun a h ↦ ?_, fun a h ↦ rcOut a h, fun r b n hr i hi hrc ↦ ?_, hpost.1.2, hpost.1.1⟩,
    fun c hc ↦ absurd hc List.not_mem_nil, fresh2_none (by decide),
    aliasesD_ok (c := c240) (by decide) rfl hpd (hx.runF_E hrunR), fun q hq ↦ by simp [c240, base] at hq,
    fun a h ↦ ?_, ⟨hpd, G', σ', (h'.ptr, h'.cap.toNat), len, hrunR, hln, by show x.need ≤ h'.cap.toNat; omega, g48, g53⟩⟩
  · by_cases hl : InLim env clim a
    · exact .inl hl
    · refine .inr (.inl ?_)
      rcases h with h | h | (h | h) | h
      · exact .inl h
      · exact .inr (.inl ⟨h, hl⟩)
      · exact absurd (hcl8 a h) hl
      · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr h))
  · have hlt : r < 17 := lt_of_regions (c := c233) hr
    have hr' : x.rsJ[r]? = some (b, n) := (regions_rsH (c := c233) (by decide) hgh hlt).symm.trans hr
    have hown := cls_own ((hx.rsJ_cls hr').2.2 i hi)
    rcases hrc with h1 | ⟨h1, hl⟩ | h1 | h1
    · exact hx.own_out hF1.acc h1 hown
    · obtain ⟨hs, -, -⟩ := hstk _ h1
      rcases (hx.rsJ_cls hr').2.2 i hi with ⟨-, hf⟩ | ⟨-, hg⟩ | ⟨-, hc⟩ | ⟨-, -, -, hrs⟩
      · have := hx.fb_toNat
        rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega)] at hf
        obtain ⟨-, h1', h2'⟩ := hstk _ h1
        exact hl (inLim_mono (by simp [clim]) (hlim _ hf.1 (by omega)))
      · obtain ⟨e, hj⟩ := ProverX64V3Clmul.Ntt.HandOver.inRange_base hg
        exact (hx.stack_got (hx.scratch_ret hs) memset_mem hj e).elim
      · exact ((hx.offRt _ (.inr (hx.scratch_ret hs))).2.2 0 hT (.inl hc)).elim
      · exact absurd (hx.scratch_ret hs) (hx.rs_stack hrs)
    · exact (hx.own_safe hown).not_rtMem (hlo _ (hline _ h1)).1
    · exact some_none (hk _ (hA.wf.mapped r b n hr i hi)) h1
  · rcases covered_cov (H' := fun _ ↦ False) (gC_gok _ _ _ _ _) w233_0_cov (fun _ h ↦ h) a h with h | h
    · exact .inl h
    · exact h.elim

end DCtx

end

end ProverX64V3Clmul.Ntt.Deep
