module

public import ProverX64V3Clmul.Ntt.Transpose.MsgLoop
public import ProverX64V3Clmul.KeccakGkr.Blocks

/-!
# `transpose_lane_major`'s task closure: writes in the output

The copy out writes tile `t` of the output, which is no region of the cuts and no outer memory. Its
bytes are none of `.L…_13`'s regions (`regV_notOut`), the call's stack, the runtime's or a scratch's
(`outByte_off`), so a write there keeps the runtime (`RtIn.frameOut`), the bytes the closure only
reads (`MemOk.transOut`) and the tiles before (`Done.transOut`). `At2.reOut` moves bytes between a
cut's outer memory and its heap part.
-/

namespace ProverX64V3Clmul.Ntt.Transpose

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Witness.X64.Tramp.Run (inRange_one)
open ProverX64V3Clmul.KeccakGkr (not_inRange_of_apart')

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

@[expose] public section

/-- Tile `t` of the output: its bytes. -/
def OutTile (x : Ctx) (t : Nat) (p : BitVec 64) : Prop := InRange (x.c.outAddr t 0) (8 * x.c.chunk) p

/-- **The heap part at a tile's end**: the tiles `[lo, t]` of the output, and what was not data
memory at the entry. -/
def Hd [Kraken.Labels] (x : Ctx) (g : Nat → BitVec 64) (p : BitVec 64) : Prop :=
  Hh x g p ∨ OutTile x (g 30).toNat p

end

public section

section
variable [Host] {k : Nat} {m0 : MachineData} {fsz : Nat} {Out Out' : BitVec 64 → Prop}
  {H H' : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2}
  {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}

/-- **Another outer memory and heap part**: bytes the frame lets change stay in the heap part or the
outer memory, the regions are none of the new outer memory, born regions' outer bytes outer still. -/
theorem _root_.NativeRustcX64.Sym.Cfg.At2.reOut (hA : At2 k m0 fsz Out H A P g st) (hfr : ∀ a, H g a ∨ Out a → H' g a ∨ Out' a)
    (hout : ∀ r b n, (A.regions g)[r]? = some (b, n) → r ∉ A.born → ∀ i < n, ¬ Out' (b + BitVec.ofNat 64 i))
    (hborn : A.born ≠ [] → ∀ a, Out a → Out' a) (hP : P' g st.data) : At2 k m0 fsz Out' H' A P' g st :=
  ⟨hA.pc, hA.fixed, hA.wf, hA.m, hA.kept, hA.frame.mono fun a h ↦ by
      rcases h with h | h | h | h
      · exact .inl h
      · exact (hfr a (.inl h)).elim (.inr ∘ .inl) (.inr ∘ .inr ∘ .inl)
      · exact (hfr a (.inr h)).elim (.inr ∘ .inl) (.inr ∘ .inr ∘ .inl)
      · exact .inr (.inr (.inr h)), hout,
    fun r hr b n hb i hi ↦ (hA.born r hr b n hb i hi).imp (hborn (List.ne_nil_of_mem hr) _) id, hP⟩

end

section
variable [Kraken.Labels] {x : Ctx}

theorem out_mem' : (x.c.out, 8 * x.c.outLen) ∈ tlmRegions x.c x.a := by simp [tlmRegions]

/-- A byte of the output: off the call's stack, the runtime's memory at the entry, the GOT slots and
every scratch, data memory at the entry, not outer memory. -/
theorem outByte_off (hx : Ok x) {p : BitVec 64} (hp : InRange x.c.out (8 * x.c.outLen) p) :
    ¬ scratchRet x.m0 x.n p ∧ ¬ RtMem x.σ0 x.T x.lines x.m0.dmem p ∧ GotApart p 1 ∧
      (∀ i < x.T, ¬ InScratch (scratchCell (x.tbs i) x.off) (x.lines i) p) ∧ ¬ x.Out p ∧
      (x.m0.dmem.get? p).isSome := by
  have hc := hx.regions _ out_mem' _ hp
  have hm := mapped_of_inRange hx.2.2.2.2.2.2.2.2.1 hp
  refine ⟨hc.1, fun h ↦ ?_, hc.2.2.1, hc.2.2.2, not_out hc.1 hc.2.1 (hc.2.2.2 0 hx.tlsT), hm⟩
  rcases h with h | h | ⟨i, hi, h⟩
  · exact hc.2.1 h
  · rw [Option.isNone_iff_eq_none.mp h] at hm; cases hm
  · exact hc.2.2.2 i hi (.inr h)

/-- A byte of a region the closure only reads is no byte of the output. -/
theorem ro_notOut (hx : Ok x) {q : BitVec 64 × Nat} (hq : q ∈ roRegions x) {p : BitVec 64}
    (hp : InRange q.1 q.2 p) : ¬ InRange x.c.out (8 * x.c.outLen) p := fun ho ↦
  not_inRange_of_apart' (hx.noWrapR _ out_mem') (hx.noWrapR _ (List.mem_of_mem_tail hq))
    (hx.2.2.2.2.2.2.2.2.2.2.2.1 _ hq) ho hp

/-- A tile of the job is in the output. -/
theorem OutTile.out (hx : Ok x) {t : Nat} (hlo : (reg x.m0 .rsi).toNat ≤ t) (ht : t < (reg x.m0 .rdx).toNat)
    {p : BitVec 64} (hp : OutTile x t p) : InRange x.c.out (8 * x.c.outLen) p := by
  have hle := hx.tile_le ht hlo
  have hnw := hx.noWrapR _ out_mem'
  unfold NoWrap at hnw
  dsimp only at hnw
  unfold OutTile TCapture.outAddr at hp
  obtain ⟨j, hj, rfl⟩ := ProverAsm.Witness.X64.Tramp.eq_add_of_inRange hp
  rw [ProverAsm.Runtime.add_ofNat_add]
  refine inRange_self ?_
  rw [Nat.mul_comm x.c.chunk t] at hle
  omega

/-- **`.L…_13`'s regions are no byte of the output.** -/
theorem regV_notOut (hx : Ok x) {c : Cut2} (hc : c.rs.take 14 = rsV) {g : Nat → BitVec 64}
    (hHG : HG x g) (hVG : VG x g) (e17 : g 17 = x.fb) (e5 : g 5 = x.a)
    (e18 : g 18 = gotAddr "memcpy") (e19 : g 19 = gotAddr "memset") {r : Nat}
    (hr : r < 14) {b : BitVec 64} {n : Nat} (hb : (c.regions g)[r]? = some (b, n)) :
    ∀ i < n, ¬ InRange x.c.out (8 * x.c.outLen) (b + BitVec.ofNat 64 i) := by
  have ro : ∀ {q : BitVec 64 × Nat}, q ∈ roRegions x → ∀ i < q.2,
      ¬ InRange x.c.out (8 * x.c.outLen) (q.1 + BitVec.ofNat 64 i) :=
    fun hq i hi ↦ ro_notOut hx hq (inRange_self hi)
  have got : ∀ {l : Label}, l ∈ runtimeSyms → ∀ i < 8,
      ¬ InRange x.c.out (8 * x.c.outLen) (gotAddr l + BitVec.ofNat 64 i) :=
    fun hl i hi ho ↦ (outByte_off hx ho).2.2.1 _ hl i hi (inRange_one.mpr rfl)
  obtain ⟨h20, h21, h22, h23, h29, -⟩ := hHG
  obtain ⟨e24, e25, e26, e27, e28, -⟩ := hVG
  rw [Cut.regions_get, ← List.getElem?_take_of_lt hr, hc] at hb
  rcases r with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | r
  all_goals simp only [rsV, rsH, rs0, List.cons_append, List.nil_append, List.getElem?_cons_succ,
    List.getElem?_cons_zero, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb
  · obtain ⟨rfl, rfl⟩ := hb
    rw [e17]
    exact fun i hi ho ↦ (outByte_off hx ho).1 (hx.frameByte hi).2.1
  · obtain ⟨rfl, rfl⟩ := hb; rw [e5]
    exact ro (q := (x.a, 8)) (by simp [roRegions, tlmRegions, TCapture.reads])
  · obtain ⟨rfl, rfl⟩ := hb; rw [e18]; exact got memcpy_mem
  · obtain ⟨rfl, rfl⟩ := hb; rw [e19]; exact got memset_mem
  · obtain ⟨rfl, rfl⟩ := hb; rw [h20]; exact ro cl_mem
  · obtain ⟨rfl, rfl⟩ := hb; rw [h21]; exact ro fp_mem
  · obtain ⟨rfl, rfl⟩ := hb; rw [h22]; exact ro view_mem
  · obtain ⟨rfl, rfl⟩ := hb; rw [h23]; exact ro cap_mem
  · obtain ⟨rfl, rfl⟩ := hb
    rw [h29]
    exact fun i hi ho ↦ (outByte_off hx ho).2.2.2.1 0 hx.tlsT (.inl (inRange_self hi))
  · obtain ⟨rfl, rfl⟩ := hb; rw [e24]; exact ro tr_mem
  · obtain ⟨rfl, rfl⟩ := hb; rw [e25]; exact ro rw_mem
  · obtain ⟨rfl, rfl⟩ := hb; rw [e26]; exact ro pad_mem
  · obtain ⟨rfl, rfl⟩ := hb; rw [e27]; exact ro rows_mem
  · obtain ⟨rfl, rfl⟩ := hb; rw [e28]; exact ro st_mem
  · omega

/-- **A write on the call's stack or in the output** keeps the runtime with the scratch borrowed. -/
theorem RtIn.frameOut (hx : Ok x) {d d' : MachineData} {l : BitVec 64 × Nat} {len f : Nat}
    (h : RtIn x.scr d l len f) (hk : Kept d.dmem d'.dmem) {W : BitVec 64 → Prop}
    (hs : SameOutside d.dmem d'.dmem W)
    (hW : ∀ p, W p → scratchRet x.m0 x.n p ∨ InRange x.c.out (8 * x.c.outLen) p) : RtIn x.scr d' l len f := by
  obtain ⟨σ, hrt, hf, hot, hF, hh⟩ := h
  have h0 := hx.tlsT
  have notOwn : ∀ p, W p → ¬ σ.own p := fun p hp hown ↦ by
    rcases hW p hp with h | h
    · exact hF.stack hx.scr h hown
    · have ho := outByte_off hx h
      rcases hF.2.2.2.2.2.1 p hown with h' | h'
      · exact ho.2.2.2.2.1 h'
      · change (x.m0.dmem.get? p).isNone at h'
        have := ho.2.2.2.2.2
        rw [Option.isNone_iff_eq_none.mp h'] at this
        cases this
  have notCell : ∀ p, W p → ¬ InScratch x.cell (x.lines 0) p := fun p hp h ↦ by
    rcases hW p hp with h' | h'
    · exact (hx.linesOff p h).1 h'
    · exact (outByte_off hx h').2.2.2.1 0 h0 h
  refine ⟨σ, ⟨x.rt.inv_frame σ _ _ hrt.1 fun p hp ↦ hs p fun hw ↦ notOwn p hw hp,
    ProverX64V3Clmul.Runtime.LiveApart.of_kept hrt.2.1 hk,
    ProverX64V3Clmul.Runtime.GotSlots.of_sameOutside hrt.2.2 hs fun s hs' i hi hw ↦ ?_⟩,
    hf.of_sameOutside hk hs fun i hi hw ↦ notCell _ hw (.inl (inRange_self hi)),
    fun i hi hi0 ↦ (hot i hi hi0).of_sameOutside hk hs fun j hj _ hw ↦ ?_, hF,
    hh.frame hs fun p hw hu ↦ ?_⟩
  · rcases hW _ hw with h | h
    · exact hx.gotOffStack hs' hi h
    · exact (outByte_off hx h).2.2.1 s hs' i hi (inRange_one.mpr rfl)
  · have hin : InScratch (scratchCell (x.tbs i) x.off) (x.lines i) _ := inScratch_cell hj
    rcases hW _ hw with h | h
    · exact hx.scratchOff i hi _ hin h
    · exact (outByte_off hx h).2.2.2.1 i hi hin
  · -- The stack and the output were data memory at the entry.
    have hm : (x.m0.dmem.get? p).isSome :=
      (hW p hw).elim hx.stackMapped fun h ↦ (outByte_off hx h).2.2.2.2.2
    rw [Option.isNone_iff_eq_none.mp (show (x.m0.dmem.get? p).isNone from hu)] at hm
    cases hm

/-- **A write on the call's stack or in the output** keeps the bytes the closure only reads. -/
theorem MemOk.transOut (hx : Ok x) {d d' : DataMem} (h : MemOk x d) {W : BitVec 64 → Prop}
    (hs : SameOutside d d' W)
    (hW : ∀ a, W a → scratchRet x.m0 x.n a ∨ InRange x.c.out (8 * x.c.outLen) a) : MemOk x d' :=
  fun q hq p hp hm ↦ (hs p fun hw ↦ by
    rcases hW p hw with h | h
    · exact (hx.regions _ (List.mem_of_mem_tail hq) p hp).1 h
    · exact ro_notOut hx hq hp h).trans (h q hq p hp hm)

end

end

end ProverX64V3Clmul.Ntt.Transpose
