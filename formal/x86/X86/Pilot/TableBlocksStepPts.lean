module

public import X86.Pilot.TableBlocksStepCuts

/-!
# `cpu::layout::table_blocks`: the cuts from the allocation to the store

Flush `i`'s padding block `p` (`Blk`: new, live, apart from the other paddings, `out`'s block and the window), the cuts
`CA` (back from `__rust_alloc`), `CI` (the inner head, coordinate `j`), `CE` (back from `coord_at`), `CM` (the
padding done), `CS` (the store), and what a write in the window keeps (`hdr_keepW`, `Blk.keepW`, `done_keepW`).
-/

namespace X86.Pilot.TableBlocks

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.CoordModel X86.Cfg

@[expose] public section

/-- The frame as a `CallFrame` from the current state. -/
theorem frame_cf {m d : MachineData} (h : Frame m d) : CallFrame d (G m) (ws m) d :=
  CallFrame.rebase h h.df (Kept.refl _)

/-- The frame through a `CallFrame` from the current state. -/
theorem frame_of {m d d' : MachineData} (h : Frame m d) (h' : CallFrame d (G m) (ws m) d') : Frame m d' :=
  ⟨h'.words, h'.df.trans h.df, fun q hq hm => h'.kept q (h.kept q hq hm)⟩

section
variable [AllocModel] [XHostV]

/-- **Flush `i`'s padding block** `p`: nonnull, new, live, apart from the other paddings, `out`'s block, the window. -/
structure Blk (D : Nat) (m : MachineData) (ps : Nat → BitVec 64) (i : Nat) (d : DataMem) (p : BitVec 64) : Prop where
  p0 : p ≠ 0
  pF : FreshOut m d p (8 * hlen m i)
  pL : live d p = some (8 * hlen m i)
  pA : ∀ k < i, hlen m k ≠ 0 → Apart p (8 * hlen m i) (ps k) (8 * hlen m k)
  pB : capAt d (outOf m) ≠ 0 → Apart p (8 * hlen m i) (ptrAt d (outOf m)) (capAt d (outOf m) * 80)
  pX : Apart p (8 * hlen m i) (X D m) (xlo D + 16)

/-- **The outer loop's head**, flush `i` (as `Head`, with `HeapP`). -/
structure HeadC (D k : Nat) (m : MachineData) (ps : Nat → BitVec 64) (i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 27)
  lt : i < fn m
  rax : reg st.data .rax = hd m i
  rbp : reg st.data .rbp = padP m
  rsp : rspOf st.data = G m + BitVec.ofNat 64 16
  fr : Frame m st.data
  heap : HeapP D m st.data.dmem ps i (fun _ => False)

/-- **Back from `__rust_alloc(8 n, 8)`** for flush `i`, `n` its nonzero length, `p` the block. -/
structure CA (D k : Nat) (m : MachineData) (ps : Nat → BitVec 64) (i : Nat) (p : BitVec 64) (st : MachineState) :
    Prop where
  pc : st.pc = Host.addrOf (k + 42)
  lt : i < fn m
  ne : hlen m i ≠ 0
  rax : reg st.data .rax = p
  rbx : reg st.data .rbx = hptr m i
  r14 : reg st.data .r14 = hlenW m i
  rbp : reg st.data .rbp = padP m
  rsp : rspOf st.data = G m + BitVec.ofNat 64 16
  fr : Frame m st.data
  fw : WordsAt st.data.dmem (G m) (flushW m i)
  heap : HeapP D m st.data.dmem ps i (InRange p (8 * hlen m i))
  blk : Blk D m ps i st.data.dmem p

/-- **The inner loop's head**, coordinate `j` of flush `i`, its padding block `p`. -/
structure CI (D k : Nat) (m : MachineData) (ps : Nat → BitVec 64) (i : Nat) (p : BitVec 64) (j : Nat)
    (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 53)
  lt : i < fn m
  jlt : j < hlen m i
  rbx : reg st.data .rbx = cp m i j
  rbp : reg st.data .rbp = padP m
  r12 : reg st.data .r12 = reg m .r9
  r13 : reg st.data .r13 = baseOf m
  r14 : reg st.data .r14 = hlenW m i
  r15 : reg st.data .r15 = BitVec.ofNat 64 j
  rsp : rspOf st.data = G m + BitVec.ofNat 64 16
  fr : Frame m st.data
  fw : WordsAt st.data.dmem (G m) (fillW m i p)
  heap : HeapP D m st.data.dmem ps i (InRange p (8 * hlen m i))
  blk : Blk D m ps i st.data.dmem p
  done : Done m st.data.dmem i p j

/-- **Back from `coord_at`** for coordinate `j` of flush `i`: RAX its value, the rest as at `CI`. -/
structure CE (D k : Nat) (m : MachineData) (ps : Nat → BitVec 64) (i : Nat) (p : BitVec 64) (j : Nat)
    (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 59)
  lt : i < fn m
  jlt : j < hlen m i
  rax : reg st.data .rax = val m i j
  rbx : reg st.data .rbx = cp m i j
  rbp : reg st.data .rbp = padP m
  r12 : reg st.data .r12 = reg m .r9
  r13 : reg st.data .r13 = baseOf m
  r14 : reg st.data .r14 = hlenW m i
  r15 : reg st.data .r15 = BitVec.ofNat 64 j
  rsp : rspOf st.data = G m + BitVec.ofNat 64 16
  fr : Frame m st.data
  fw : WordsAt st.data.dmem (G m) (fillW m i p)
  heap : HeapP D m st.data.dmem ps i (InRange p (8 * hlen m i))
  blk : Blk D m ps i st.data.dmem p
  done : Done m st.data.dmem i p j

/-- **Flush `i`'s padding done** (77): `ps i` its block (dangling for none) holding the values. -/
structure CM (D k : Nat) (m : MachineData) (ps : Nat → BitVec 64) (i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 77)
  lt : i < fn m
  rax : reg st.data .rax = ps i
  r12 : reg st.data .r12 = hlenW m i
  r15 : reg st.data .r15 = hlenW m i
  rbp : reg st.data .rbp = padP m
  rsp : rspOf st.data = G m + BitVec.ofNat 64 16
  fr : Frame m st.data
  fw : WordsAt st.data.dmem (G m) ((144, hlenW m i) :: flushW m i)
  heap : HeapP D m st.data.dmem ps i (InRange (ps i) (8 * hlen m i))
  e0 : hlen m i = 0 → ps i = 8
  blk : hlen m i ≠ 0 → Blk D m ps i st.data.dmem (ps i)
  done : Done m st.data.dmem i (ps i) (hlen m i)

/-- **At the store** (85): `out`'s header at R14, not full, its length in RBX. -/
structure CS (D k : Nat) (m : MachineData) (ps : Nat → BitVec 64) (i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 85)
  lt : i < fn m
  rbx : reg st.data .rbx = BitVec.ofNat 64 (lenM m + i)
  r12 : reg st.data .r12 = hlenW m i
  r14 : reg st.data .r14 = outOf m
  rbp : reg st.data .rbp = padP m
  rsp : rspOf st.data = G m + BitVec.ofNat 64 16
  fr : Frame m st.data
  fw : WordsAt st.data.dmem (G m) (storeW m i (ps i))
  heap : HeapP D m st.data.dmem ps i (InRange (ps i) (8 * hlen m i))
  room : lenM m + i < capAt st.data.dmem (outOf m)
  e0 : hlen m i = 0 → ps i = 8
  blk : hlen m i ≠ 0 → Blk D m ps i st.data.dmem (ps i)
  done : Done m st.data.dmem i (ps i) (hlen m i)

/-- A byte of the frame below the return address lies in the window. -/
theorem inXG {D : Nat} {m : MachineData} (hpre : Pre D m) {q : BitVec 64} (h1 : (G m).toNat ≤ q.toNat)
    (h2 : q.toNat < (G m).toNat + 216) : InRange (X D m) (xlo D) q := by
  obtain ⟨gx, gg, glo, gtop, -, -, -⟩ := hpre.geo
  have h216 : 216 ≤ xlo D := by unfold xlo; omega
  rw [inRange_iff (by omega)]
  omega

/-- The frame and the return address, data memory through the loop. -/
theorem frameM {D : Nat} {m d : MachineData} (hpre : Pre D m) (hfr : Frame m d) :
    Mapped d.dmem (G m) 232 ∧ NoWrap (G m) 232 := by
  obtain ⟨hM, hN⟩ := frame_ok hpre
  obtain ⟨gx, gg, glo, gtop, -, -, -⟩ := hpre.geo
  have h216 : 216 ≤ xlo D := by unfold xlo; omega
  exact ⟨CallFrameOut.kept_of hfr hM (oldOut hpre hN fun hc => apart_sub (hpre.bW hc) (by omega) (by omega)), hN⟩

/-- **`out`'s header through window writes.** -/
theorem hdr_keepW {D : Nat} {m : MachineData} {d d' : DataMem} (hpre : Pre D m)
    (hf : SameOutside d d' (InRange (X D m) (xlo D))) :
    capAt d' (outOf m) = capAt d (outOf m) ∧ ptrAt d' (outOf m) = ptrAt d (outOf m) ∧
      lenAt d' (outOf m) = lenAt d (outOf m) ∧ ∀ q, live d' q = live d q := by
  have hw : ∀ o, o + 8 ≤ 24 → word d' (outOf m + BitVec.ofNat 64 o) = word d (outOf m + BitVec.ofNat 64 o) :=
    fun o ho => word_miss hf ho fun b hb hx => (winF hpre (hx.mono (by omega))).2.1 (inRange_add hpre.oNw hb)
  have h0 : word d' (outOf m) = word d (outOf m) := by
    have := hw 0 (by decide)
    rwa [add_ofNat_zero] at this
  refine ⟨by unfold capAt; rw [h0], hw 8 (by decide), by unfold lenAt; rw [hw 16 (by decide)],
    live_eq hf fun b hb hx => (winF hpre (hx.mono (by omega))).2.2.2 (inRange_add base_nw hb)⟩

/-- **The block through window writes.** -/
theorem Blk.keepW {D : Nat} {m : MachineData} {ps : Nat → BitVec 64} {i : Nat} {d d' : DataMem} {p : BitVec 64}
    (hpre : Pre D m) (h : Blk D m ps i d p) (hf : SameOutside d d' (InRange (X D m) (xlo D))) (hk : Kept d d') :
    Blk D m ps i d' p := by
  obtain ⟨hc, hp, -, hl⟩ := hdr_keepW hpre hf
  exact ⟨h.p0, ⟨h.pF.1, h.pF.2.1, h.pF.2.2.1.of_kept hk, h.pF.2.2.2⟩, (hl p).trans h.pL, h.pA,
    by rw [hc, hp]; exact h.pB, h.pX⟩

/-- **The values written through window writes.** -/
theorem done_keepW {D : Nat} {m : MachineData} {d d' : DataMem} {i j : Nat} {p : BitVec 64} (hpre : Pre D m)
    (hF : FreshOut m d p (8 * hlen m i)) (hj : j ≤ hlen m i) (h : Done m d i p j)
    (hf : SameOutside d d' (InRange (X D m) (xlo D))) : Done m d' i p j := fun j' hj' => by
  rw [word_miss hf (n := 8 * hlen m i) (by omega) fun b hb => notX (fresh_notW hpre hF hb)]
  exact h j' hj'

/-- **A range apart from all the loop writes keeps its words** from the entry. -/
theorem rng_keep {D : Nat} {m : MachineData} {d : DataMem} {ps : Nat → BitVec 64} {i : Nat} {Z : BitVec 64 → Prop}
    (hpre : Pre D m) (h : HeapP D m d ps i Z) (hZ : ∀ q, Z q → (m.dmem.get? q).isSome → InRange (ptrM m) (blkM m) q)
    {a : BitVec 64} {n : Nat} (hM : Mapped m.dmem a n) (hN : NoWrap a n) (ho : Apart a n (outOf m) 24)
    (hb : capM m ≠ 0 → Apart a n (ptrM m) (capM m * 80)) (hg : Apart a n base size)
    (hw : Apart a n (X D m) (xlo D + 16)) {o : Nat} (hon : o + 8 ≤ n) :
    word d (a + BitVec.ofNat 64 o) = word m.dmem (a + BitVec.ofNat 64 o) :=
  word_congr fun b hb' => by
    rw [← add_ofNat_add]
    exact keepP h hZ (hM _ (by omega)) (not_inRange_of_apart ho hN hpre.oNw (by omega))
      (oldOut hpre hN (fun hc => (hb hc).symm) _ (by omega)) (not_inRange_of_apart hg hN base_nw (by omega))
      (notX (not_inRange_of_apart hw hN hpre.wNw (by omega)))

/-- **The postcondition**, `Post` with the registry as `AddScalars.LiveKeep` states it: `Post`'s `LiveOut` claims every
other entry kept and the old block gone, false when a later `grow_one` frees an intermediate block or a padding block
takes the old block's address. -/
def PostC (D : Nat) (m m' : MachineData) : Prop :=
  ∃ ps : Nat → BitVec 64, VecAt m'.dmem (outOf m) 80 ∧ lenAt m'.dmem (outOf m) = lenM m + fn m ∧
    elems m'.dmem (ptrAt m'.dmem (outOf m)) 10 (lenM m + fn m) =
      xsOf m ++ (List.range (fn m)).map (fun i => blockW m i (ps i)) ∧
    Pads m m'.dmem ps (fn m) ∧
    (∀ i < fn m, hlen m i ≠ 0 →
      Apart (ps i) (8 * hlen m i) (ptrAt m'.dmem (outOf m)) (capAt m'.dmem (outOf m) * 80)) ∧
    (∀ i < capAt m'.dmem (outOf m) * 80,
      ¬InRange (ptrM m) (blkM m) (ptrAt m'.dmem (outOf m) + BitVec.ofNat 64 i) →
      m.dmem.get? (ptrAt m'.dmem (outOf m) + BitVec.ofNat 64 i) = none) ∧
    (∀ i < fblk m, m'.dmem.get? (fptr m + BitVec.ofNat 64 i) = none) ∧
    (fcap m ≠ 0 → live m'.dmem (fptr m) = none) ∧
    (∀ q, (m.dmem.get? q).isSome → ¬InRange (ptrM m) (blkM m) q → ¬InRange (fptr m) (fblk m) q →
      live m'.dmem q = live m.dmem q) ∧
    SameOutside m.dmem m'.dmem (Wr D m m'.dmem ps) ∧
    SavedOut m m' (fun q => InRange (ptrM m) (blkM m) q ∨ InRange (fptr m) (fblk m) q)

def RetC (D : Nat) (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ PostC D m st.data

/-- A different `Z`. -/
theorem HeapP.monoZ {D : Nat} {m : MachineData} {d : DataMem} {ps : Nat → BitVec 64} {i : Nat}
    {Z Z' : BitVec 64 → Prop} (h : HeapP D m d ps i Z) (hZ : ∀ q, Z q → Z' q) : HeapP D m d ps i Z' :=
  ⟨h.vec, h.len, h.el, h.pads, h.padB, h.newB, h.live, h.fr.mono fun q h => h.elim .inl fun h => .inr (hZ q h), h.ko⟩

end

theorem wordsAt_cons {d : DataMem} {B v : BitVec 64} {o : Nat} {tbl : List (Nat × BitVec 64)}
    (h : word d (B + BitVec.ofNat 64 o) = v) (ht : WordsAt d B tbl) : WordsAt d B ((o, v) :: tbl) := fun p hp => by
  rcases List.mem_cons.mp hp with rfl | hp
  · exact h
  · exact ht p hp

theorem wordsAt_nil (d : DataMem) (B : BitVec 64) : WordsAt d B [] := fun _ hp => absurd hp List.not_mem_nil

end

end X86.Pilot.TableBlocks
