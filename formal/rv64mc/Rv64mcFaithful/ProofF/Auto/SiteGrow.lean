/-
  Rv64mcFaithful.ProofF.Auto.SiteGrow

  **A grow's call site, at the caller's header and with the caller's stop** (wave L1b, beside `Auto/Site.lean`'s
  `GrowSpecT.site`, which stays as it is). `GrowSpecT.site` states its pre, post and new capacity over
  `hdrCap`/`hdrPtr`/`oldBlocks` of the call's register file and stops with the raw `GrowStop`, so every caller
  rewrites them to its own header and re-derives `¬ Room` from the model's `none`. Here:

  * `growStop_heapStop`: `GrowSpecT.summary`'s reading of a grow's stop, for a site: an overflow or the model's `none`
    leaves no `Room` for the new buffer.
  * `GrowSpecT.siteH`: `GrowSpecT.site` with the stop `HeapStop` at `alignSize (sz * nc)`, which a caller weakens to
    its own peak with `HeapStop.mono`.
  * `GrowSpecT.siteHdr`: `siteH` at the caller's header `a`, its capacity `cap`, pointer `ptr`, old buffer `own`,
    element size `s` and new capacity `n` as numbers: the precondition asks each equal to the call's, and the post,
    the write set and the stop are stated over them.

  ## Main results

  * `growStop_heapStop`, `GrowSpecT.siteH`, `GrowSpecT.siteHdr`

  ## Main definitions

  * `GrowHdrW`, `GrowHdr`
-/

import Rv64mcFaithful.ProofF.Auto.Site

namespace Rv64mc.ProofF.Auto

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Alloc.Hyps

/-- **A grow's stop leaves no `Room`** for the new buffer: an overflow by `not_room_of_ovf`, the model's `none` by
`growStep_some` (as in `GrowSpecT.summary`). -/
theorem growStop_heapStop {ae : AllocEnv} {g : LHeap} {lv : List Hole} {τ cap ptr nc al sz : Nat}
    {regs r' : Reg → Word} {m m' : MachineState} (htop : ae.top ≤ 0x78000000) (hg : GhostOk ae g lv)
    (hτ : g.list.hi ≤ τ) (hal : al ∣ 8) (hold : ∀ b ∈ oldBlocks cap ptr sz, b ∈ lv)
    (hs : r' .x10 = 2 ∧ (GrowOvf nc al sz ∨ growStep g cap ptr nc al sz = none)) :
    HeapStop ae τ (alignSize (sz * nc)) regs m r' m' := by
  refine ⟨hs.1, fun hroom => ?_⟩
  rcases hs.2 with ho | hn
  · exact not_room_of_ovf htop hal ho hroom
  · obtain ⟨r, hr⟩ := growStep_some hg hτ hal (fun _ hb => hb) hold hroom
    rw [hn] at hr; cases hr

/-- **A grow's write set at the caller's header** `a`: the heap's, the old buffer `own` freed, and the header's two
words; a def, so that the executor carries it as one fact (`GrowW` at the caller's numbers). -/
def GrowHdrW (env : EnvH) (lv own : List Hole) (a : Word) : (Reg → Word) → MachineState → Word → Prop :=
  HeapW env lv own fun _ _ x => x = a ∨ x = a + 8

/-- **A grow's call at the caller's header**: the header at `a` with capacity `cap` and pointer `ptr`, `s`-byte
elements grown to `n`. A structure, so that the executor leaves it to the caller whole. -/
structure GrowHdr {al : Nat} (sz : (Reg → Word) → Nat) (nc : (Reg → Word) → MachineState → Nat)
    (regs : Reg → Word) (m : MachineState) (a : Word) (cap ptr s n : Nat) : Prop where
  intro ::
  x10 : regs .x10 = a
  cap : hdrCap regs m = cap
  ptr : hdrPtr regs m = ptr
  sz : sz regs = s
  nc : nc regs m = n

section Sites

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {f need : Nat}

/-- **A grow at a call site, stopping with `HeapStop`** at the new buffer's aligned size: `GrowSpecT.site` with its
stop read by `growStop_heapStop`. -/
theorem _root_.Rv64mc.ProofF.Alloc.Hyps.GrowSpecT.siteH {al : Nat} {sz : (Reg → Word) → Nat}
    {nc : (Reg → Word) → MachineState → Nat} (h : GrowSpecT env al sz nc p f need) (hae : env.alloc = AllocEnv.image)
    {g : LHeap} {lv : List Hole} {τ : Nat} (hτ : g.list.hi ≤ τ) :
    HoldsTH env p f need
      (fun regs m => AllocAtS env m g lv ∧ 8 % al = 0 ∧ 0 < sz regs ∧
        HdrOk lv (oldBlocks (hdrCap regs m) (hdrPtr regs m) (sz regs)) (regs .x2) (regs .x10).toNat ∧
        ∀ b ∈ oldBlocks (hdrCap regs m) (hdrPtr regs m) (sz regs), b ∈ lv)
      (fun regs m _ m' => ∃ q g', GrowNew env g lv τ (hdrCap regs m) (hdrPtr regs m) (nc regs m) al (sz regs) q g' m' ∧
        memNat m' (regs .x10).toNat = nc regs m ∧ memNat m' ((regs .x10).toNat + 8) = q ∧
        Copied m m' (hdrPtr regs m) q (sz regs * hdrCap regs m))
      (fun regs m => GrowW env (sz regs) lv regs m)
      (fun regs m r' m' => HeapStop env.alloc τ (alignSize (sz regs * nc regs m)) regs m r' m') :=
  HoldsTH.of_forall (X := Unit) (fun _ => h.site hae (lv := lv) hτ) fun _ _ _ hw hpre =>
    ⟨(), hpre, fun _ _ h => h, fun _ h => h, fun _ _ hs =>
      growStop_heapStop hw.heapEnd_le hpre.1.1.1 hτ (Nat.dvd_of_mod_eq_zero hpre.2.1) hpre.2.2.2.2 hs⟩

/-- **A grow at a call site, at the caller's header**: the header at `a` with capacity `cap` and pointer `ptr`, its
old buffer `own` (`oldBlocks cap ptr s`), `s`-byte elements grown to `n`, each asked equal to the call's in the
precondition (the header's words as `hdrCap`/`hdrPtr`, which the executor does not unfold); the post is `GrowNew` of these and the header's new words, the write set the heap's with `own` freed
and the header's two words, the stop `HeapStop` at `alignSize (s * n)`. -/
theorem _root_.Rv64mc.ProofF.Alloc.Hyps.GrowSpecT.siteHdr {al : Nat} {sz : (Reg → Word) → Nat}
    {nc : (Reg → Word) → MachineState → Nat} (h : GrowSpecT env al sz nc p f need) (hae : env.alloc = AllocEnv.image)
    {g : LHeap} {lv : List Hole} {τ : Nat} (hτ : g.list.hi ≤ τ) {a : Word} {cap ptr s n : Nat} {own : List Hole}
    (hown : oldBlocks cap ptr s = own) :
    HoldsTH env p f need
      (fun regs m => AllocAtS env m g lv ∧ 8 % al = 0 ∧ 0 < s ∧ GrowHdr (al := al) sz nc regs m a cap ptr s n ∧
        HdrOk lv own (regs .x2) a.toNat ∧
        ∀ b ∈ own, b ∈ lv)
      (fun _ m _ m' => ∃ q g', GrowNew env g lv τ cap ptr n al s q g' m' ∧ memNat m' a.toNat = n ∧
        memNat m' (a.toNat + 8) = q ∧ Copied m m' ptr q (s * cap))
      (GrowHdrW env lv own a)
      (fun regs m r' m' => HeapStop env.alloc τ (alignSize (s * n)) regs m r' m') := by
  subst hown
  refine HoldsTH.of_forall (X := Unit) (fun _ => h.siteH hae (lv := lv) hτ) fun _ regs m _ ⟨hA, h8, hs, ⟨ha, hc, hp, hsz, hn⟩,
    hhdr, hold⟩ => ?_
  refine ⟨(), ⟨hA, h8, hsz ▸ hs, ?_, ?_⟩, fun _ _ hpo => ?_, fun x hx => ?_, fun _ _ hst => ?_⟩
  · rw [hc, hp, hsz, ha]; exact hhdr
  · rw [hc, hp, hsz]; exact hold
  · rw [hc, hp, hsz, hn, ha] at hpo; exact hpo
  · unfold GrowW HeapW at hx; simp only [hc, hp, hsz, ha] at hx; unfold GrowHdrW HeapW; exact hx
  · rw [hsz, hn] at hst; exact hst

end Sites

end Rv64mc.ProofF.Auto
