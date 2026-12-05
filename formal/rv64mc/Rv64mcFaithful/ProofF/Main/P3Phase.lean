/-
  Rv64mcFaithful.ProofF.Main.P3Phase

  **A phase's start** (labels 173 to 202, and 376 to 383), from `M3P`: no word left halts at 173 (an input stop);
  the paths' count `npa` read, above the bound `0x0249249249249249` in `s1` it aborts in `capacity_overflow` (175,
  an input stop: three words a path). The phase's index, the stream's pointer and the bound saved (176 to 181). No
  path (`56 npa = 0`) stores an empty paths' vector (376 to 383) and goes on to the phase's end (`X384`). Otherwise
  the inlined `allocate_first_fit` of `56 npa` bytes into `sp + 0xe8` (187); its `Err` halts at 189, an input stop on
  an input that does not decode and else a heap stop (`PathsFits`); its `Ok` raises `used`, saves the paths' pointer,
  count and the stream's length (190 to 201), to `M3Q` with no path built. Each target is at a lower measure: one
  word read.

  ## Main results

  * `size56`: the paths' bytes as the code computes them
  * `emp376`: the empty phase, to `X384`
  * `ok187`: the allocation's `Ok`, to `M3Q`
  * `seg173`: `K173b` at `N` from the heads below `N` and `K400`, under `PathsFits`
-/

import Rv64mcFaithful.ProofF.Main.P3End

namespace Rv64mc.ProofF.Main

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
  LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile Rv64mc.MainDecode
open Rv64mc.ProofF.Main.Cut
open Rv64mc.GenF.Main (Link tmpl)
open Rv64mc.ProofF.Auto (AllocAtS AllocNew AffNew AffErr)

variable {V : Ent} {L : Link} {need : Nat}

/-- **`56 n` as the code computes it** (`n << 6 - n << 3`), for `n` within the paths' bound. -/
theorem size56 {n : Word} (h : n.toNat ≤ 0x0249249249249249) : (n <<< 6 - n <<< 3).toNat = 56 * n.toNat := by
  rw [BitVec.toNat_sub, BitVec.toNat_shiftLeft, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (a := n.toNat * 2 ^ 6) (by omega), Nat.mod_eq_of_lt (a := n.toNat * 2 ^ 3) (by omega)]
  omega

/-- A word within the paths' bound is `0` exactly where its `56` multiple is. -/
theorem size56_zero {n : Word} (h : n.toNat ≤ 0x0249249249249249) : n <<< 6 - n <<< 3 = 0#64 ↔ n = 0#64 := by
  refine ⟨fun e => BitVec.eq_of_toNat_eq ?_, fun e => by rw [e]; rfl⟩
  have := congrArg BitVec.toNat e
  rw [size56 h] at this
  simp only [BitVec.toNat_ofNat, Nat.zero_mod] at this ⊢
  omega

/-- A store into the frame below `0x138` misses every heap block. -/
theorem Ok.low_heap (hO : Ok V L need) {x : Hole} (hx : InHeapB V.env x) {a : Word}
    (ha : V.sp.toNat ≤ a.toNat) : ¬ x.Mem a.toNat := by
  have hw := hO.win
  unfold WinFacts at hw
  have hfrn := hO.frn
  unfold InHeapB at hx
  unfold Hole.Mem Hole.stop
  omega

/-- A store into the frame below `0x138` keeps what a heap cut needs of it. -/
theorem Ok.low_keep (hO : Ok V L need) {a : Word} (ha : V.sp.toNat ≤ a.toNat ∧ a.toNat < V.sp.toNat + 0x138) :
    (a.toNat < V.env.alloc.heap ∨ V.env.alloc.heap + V.env.alloc.statSize ≤ a.toNat) ∧
      (a.toNat < V.env.alloc.bottom ∨ V.env.alloc.top ≤ a.toNat) := by
  have hw := hO.win
  unfold WinFacts at hw
  have hfrn := hO.frn
  omega

/-- **The empty phase** (labels 376 to 383): the paths' capacity `0` and pointer `8` stored, the reader past the
count; at `X384` with no path. -/
theorem emp376 (hO : Ok V L need) {h : Head} {b : Model.BytecodeRust} {bbs bst bop lv : List Hole} {nph : Nat}
    {acc : List (List Opening)} {r : Reg → Word} {M : MachineState} {pos : Nat}
    (hd : Hd V.env V.words V.R0 V.m0 r M h.bytecode h.publicInput b bbs) (hs : StreamAt r M h bst)
    (hlt : acc.length < nph) (h50 : M.getMem (sl V.R0 0x50) = BitVec.ofNat 64 nph)
    (hout : BufPre GenF.Layouts.Vec.byteSize PhaseAtH M (r .x8) nph acc bop)
    (hheap : HeapM V.env lv M (bbs ++ bst ++ bop) (phasesSpent h nph acc)) (hp1 : pos + 1 ≤ V.words.length)
    (hTn : Tracks V.words (.phase h (nph - acc.length - 1) (acc ++ [[]])) (V.words.drop (pos + 1)))
    (r' : Reg → Word) (h2' : r' .x2 = V.sp) (h20' : r' .x20 = allocW V.env) (h8' : r' .x8 = r .x8)
    (h19' : r' .x19 = 1#64) (h21' : r' .x21 = BitVec.ofNat 64 nph)
    (h23' : r' .x23 = inputBase + BitVec.ofNat 64 (8 * pos) + 8#64)
    (h24' : r' .x24 = BitVec.ofNat 64 h.stream.length) (h25' : r' .x25 = r .x24)
    (h26' : r' .x26 = BitVec.ofNat 64 (V.words.length - pos) + 18446744073709551615#64)
    (h27' : r' .x27 = 0#64) :
    X384 V.env V.words V.R0 V.m0 lv r' (((((M.setMem (V.sp + 32#64) (BitVec.ofNat 64 acc.length)).setMem
      (V.sp + 48#64) (r .x22)).setMem (V.sp + 40#64) 0x0249249249249249#64).setMem (V.sp + 24#64) 0#64).setMem
      (V.sp + 72#64) 8#64) h b bbs bst bop [] nph acc [] := by
  have hfr := hd.fr
  have hfrn := hO.frn
  have hlen : V.words.length < 2 ^ 24 := hfr.len
  obtain ⟨h24, h25, hbuf⟩ := hs
  set M' := ((((M.setMem (V.sp + 32#64) (BitVec.ofNat 64 acc.length)).setMem (V.sp + 48#64) (r .x22)).setMem
    (V.sp + 40#64) 0x0249249249249249#64).setMem (V.sp + 24#64) 0#64).setMem (V.sp + 72#64) 8#64 with hM'
  have e : ∀ o, o < 0x1a0 → (V.sp + BitVec.ofNat 64 o).toNat = V.sp.toNat + o := fun o ho => hO.sl_toNat ho
  have hW : ∀ a : Word, (a = V.sp + 32#64 ∨ a = V.sp + 48#64 ∨ a = V.sp + 40#64 ∨ a = V.sp + 24#64 ∨
      a = V.sp + 72#64) → V.sp.toNat ≤ a.toNat ∧ a.toNat < V.sp.toNat + 0x58 := by
    rintro a (rfl | rfl | rfl | rfl | rfl) <;> rw [e _ (by decide)] <;> omega
  have hf : FrameW (fun a => a = V.sp + 32#64 ∨ a = V.sp + 48#64 ∨ a = V.sp + 40#64 ∨ a = V.sp + 24#64 ∨
      a = V.sp + 72#64) M M' := by
    intro a ha
    simp only [not_or] at ha
    rw [hM', MachineState.getMem_setMem_ne ha.2.2.2.2, MachineState.getMem_setMem_ne ha.2.2.2.1,
      MachineState.getMem_setMem_ne ha.2.2.1, MachineState.getMem_setMem_ne ha.2.1,
      MachineState.getMem_setMem_ne ha.1]
  have hnb : ∀ a, (a = V.sp + 32#64 ∨ a = V.sp + 48#64 ∨ a = V.sp + 40#64 ∨ a = V.sp + 24#64 ∨
      a = V.sp + 72#64) → ∀ x ∈ bbs ++ bst ++ bop, ¬ x.Mem a.toNat := fun a ha x hx =>
    hO.low_heap (hheap.heap x hx) (hW a ha).1
  have hgs : ∀ o, o < 0x1a0 → o ≠ 0x20 → o ≠ 0x30 → o ≠ 0x28 → o ≠ 0x18 → o ≠ 0x48 →
      M'.getMem (sl V.R0 o) = M.getMem (sl V.R0 o) := fun o ho h1 h2 h3 h4 h5 => hf _ fun hs => by
    rcases hs with e' | e' | e' | e' | e' <;> exact absurd (congrArg BitVec.toNat e') (by
      rw [hO.sl_toNat ho, e _ (by decide)]; omega)
  have hl64 : V.words.length - pos < 2 ^ 64 := by omega
  refine ⟨hO.hd_keep hd (fun x hx => hheap.heap x (by simp [hx])) hf (fun a ha => ⟨?_, ?_, fun x hx =>
      hnb a ha x (by simp [hx])⟩) (by simp only [hM', MachineState.code_setMem]) (h2'.trans hfr.sp.symm)
      (h20'.trans hfr.alloc.symm), ⟨h24', by rw [h25', h24', h24], ?_⟩,
    ⟨hlt, ?_, h21', (hgs 0x50 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h50,
      h19'⟩,
    h8' ▸ BufPre.keepW hout (by decide) (by decide) (fun x hx => (hheap.heap x (by simp [hx])).2.2)
      (hheap.nodup.sublist (by simp)) hf (fun a ha x hx => hnb a ha x (by simp [hx]))
      (fun p x eb _ h1 h2 h3 he => phaseAt_el p x eb h1 h2 h3 he),
    ⟨?_, by rw [h27']; rfl, ?_⟩, ?_, ⟨pos + 1, ?_, ?_, hp1, hTn⟩, ?_⟩
  · have := hW a ha; unfold MW; omega
  · have := hW a ha; omega
  · have e30 : M'.getMem (sl V.R0 0x30) = r .x22 := by
      rw [hM', MachineState.getMem_setMem_ne (hO.sl_ne (by decide) (by decide) (by decide)),
        MachineState.getMem_setMem_ne (hO.sl_ne (by decide) (by decide) (by decide)),
        MachineState.getMem_setMem_ne (hO.sl_ne (by decide) (by decide) (by decide))]
      exact MachineState.getMem_setMem_eq
    rw [e30]
    exact BufPre.keep (fun M M' p x eb ⟨he, heb⟩ hp hk' _ => ⟨EAtH.keep (fun y h1 h2 => hk' y h1
      (by simpa [GenF.Layouts.E.byteSize] using h2)) he (by simp only [GenF.Layouts.E.byteSize] at hp; omega),
      heb⟩) hbuf hf fun a ha x hx => hnb a ha x (by simp [hx])
  · rw [hM', MachineState.getMem_setMem_ne (hO.sl_ne (by decide) (by decide) (by decide)),
      MachineState.getMem_setMem_ne (hO.sl_ne (by decide) (by decide) (by decide)),
      MachineState.getMem_setMem_ne (hO.sl_ne (by decide) (by decide) (by decide)),
      MachineState.getMem_setMem_ne (hO.sl_ne (by decide) (by decide) (by decide))]
    exact MachineState.getMem_setMem_eq
  · rw [hM', MachineState.getMem_setMem_ne (hO.sl_ne (by decide) (by decide) (by decide))]
    exact MachineState.getMem_setMem_eq
  · have e48 : M'.getMem (sl V.R0 0x48) = 8#64 := by rw [hM']; exact MachineState.getMem_setMem_eq
    rw [e48]
    exact ⟨[], [], le_refl _, by decide, by decide, .inl ⟨rfl, rfl⟩, fun _ => rfl, rfl,
      fun k hk => absurd hk (by simp), rfl⟩
  · rw [hM', MachineState.getMem_setMem_ne (hO.sl_ne (by decide) (by decide) (by decide)),
      MachineState.getMem_setMem_ne (hO.sl_ne (by decide) (by decide) (by decide))]
    exact MachineState.getMem_setMem_eq
  · rw [h23']; exact inputAddr_add pos 1
  · rw [h26']
    apply BitVec.eq_of_toNat_eq
    rw [toNat_add_lit (k := 1) rfl (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hl64]; omega),
      BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hl64, Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [show phasesSpent h nph (acc ++ [[]]) = phasesSpent h nph acc by
      simp [phasesSpent, pathCounts, phaseBytes, vecBytes]]
    exact Rv64mc.ProofF.Main.HeapM.keep (by simpa using hheap) hf fun a ha => by
      have := hW a ha
      exact ⟨(hO.low_keep ⟨this.1, by omega⟩).1, .inl (hO.low_keep ⟨this.1, by omega⟩).2⟩

/-- The allocator's write set misses the frame. -/
theorem Ok.stepW_low (hO : Ok V L need) {lv : List Hole} {a : Word} (ha : V.sp.toNat ≤ a.toNat)
    (ha' : a.toNat < V.sp.toNat + 0x1a0) : ¬ StepW V.env lv V.sp a := by
  have hw := hO.win
  unfold WinFacts at hw
  have hfrn := hO.frn
  rintro (h | h | h | ⟨h1, h2, -⟩)
  · omega
  · exact h
  · omega
  · omega

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
/-- **The allocation's `Ok`** (labels 190 to 201): `used` raised by the block's size, the paths' pointer saved at
`0x48` and their count at `0x18`, the stream's length at `0x10`, the reader past the count; on to `M3Q` with no
path built, at a lower measure. -/
theorem ok187 (hO : Ok V L need) {N' : Nat} (h202 : K202b V N') {h : Head} {b : Model.BytecodeRust}
    {bbs bst bop lv : List Hole} {nph : Nat} {acc : List (List Opening)} {r : Reg → Word} {M m1 : MachineState}
    {pos : Nat} {w : Word} {g g' : LHeap} {τc q : Nat}
    (hd : Hd V.env V.words V.R0 V.m0 r M h.bytecode h.publicInput b bbs) (hs : StreamAt r M h bst)
    (hlt : acc.length < nph) (h50 : M.getMem (sl V.R0 0x50) = BitVec.ofNat 64 nph)
    (hout : BufPre GenF.Layouts.Vec.byteSize PhaseAtH M (r .x8) nph acc bop)
    (hheap : HeapM V.env lv M (bbs ++ bst ++ bop) (phasesSpent h nph acc))
    (hτb : τc ≤ V.env.alloc.bottom + phasesSpent h nph acc) (hp1 : pos + 1 ≤ V.words.length)
    (hN' : 4 * (V.words.length - (pos + 1)) + 1 ≤ N')
    (hTn : Tracks V.words (.path ⟨h, nph - acc.length - 1, acc, w.toNat, []⟩) (V.words.drop (pos + 1)))
    (hw0 : w ≠ 0#64) (hwb : w.toNat ≤ 0x0249249249249249)
    (hN : AffNew V.env g lv τc (56 * w.toNat) 8 q g' (V.sp.toNat + 232) (allocW V.env) m1)
    (hf : ∀ a, ¬(StepW V.env lv V.sp a ∨ a = V.sp + 232#64 ∨ a = V.sp + 232#64 + 8 ∨ a = V.sp + 232#64 + 16) →
      m1.getMem a = (((M.setMem (V.sp + 32#64) (BitVec.ofNat 64 acc.length)).setMem (V.sp + 48#64)
        (r .x22)).setMem (V.sp + 40#64) 0x0249249249249249#64).getMem a)
    (hcode : m1.code = (((M.setMem (V.sp + 32#64) (BitVec.ofNat 64 acc.length)).setMem (V.sp + 48#64)
        (r .x22)).setMem (V.sp + 40#64) 0x0249249249249249#64).code)
    (r' : Reg → Word) (h2' : r' .x2 = V.sp) (h20' : r' .x20 = allocW V.env) (h8' : r' .x8 = r .x8)
    (h9' : r' .x9 = inputBase + BitVec.ofNat 64 (8 * pos) + 8#64) (h19' : r' .x19 = 1#64)
    (h21' : r' .x21 = BitVec.ofNat 64 nph)
    (h22' : r' .x22 = BitVec.ofNat 64 (V.words.length - pos) + 18446744073709551615#64)
    (h24' : r' .x24 = BitVec.ofNat 64 h.stream.length) (h25' : r' .x25 = r .x24) (h27' : r' .x27 = w) :
    At V 400 r' (((m1.setMem (V.sp + 72#64) (m1.getMem (V.sp + 232#64))).setMem (allocW V.env)
      (m1.getMem (allocW V.env) + m1.getMem (V.sp + 248#64))).setMem (V.sp + 24#64) w) := by
  have hfr := hd.fr
  have hp := hO.fx.hp
  have hL := hO.fx.hL
  have hw := hO.win
  unfold WinFacts at hw
  have hfrn := hO.frn
  have hi := hO.img
  unfold ImgFacts at hi
  have hlen : V.words.length < 2 ^ 24 := hfr.len
  obtain ⟨h24, h25, hbuf⟩ := hs
  have hR := And.intro h2' (And.intro h20' (And.intro h8' (And.intro h9' (And.intro h19' (And.intro h21'
    (And.intro h22' (And.intro h24' (And.intro h25' h27'))))))))
  unfold At
  rv_introT hR
  have hWs : WindowsH V.env V.top M := hO.fx.win.after hfr.code
  rv_symTH hp stop [404] with [hL] using []
  all_goals first
    | (with_reducible show RiscvZkvm.Rv64.noCodeAt _ _ _ = true
       refine WindowsH.noCodeAt_of_code hWs (by simp only [code_setMem']; rw [hcode]; simp only [code_setMem'])
         ?_ (by decide)
       rw [inWindow_iff, hO.sl_toNat (o := 16) (by decide)]; omega)
    | skip
  -- 202: `M3Q` with no path built
  have eA : (allocW V.env).toNat = V.env.alloc.heap := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have e : ∀ o, o < 0x1a0 → (V.sp + BitVec.ofNat 64 o).toNat = V.sp.toNat + o := fun o ho => hO.sl_toNat ho
  have e232 : (V.sp + 232#64).toNat = V.sp.toNat + 232 := e _ (by decide)
  have e248 : (V.sp + 248#64).toNat = V.sp.toNat + 232 + 16 := e _ (by decide)
  have hs1 : (V.sp + 232#64 + 8).toNat = V.sp.toNat + 240 := by
    rw [BitVec.toNat_add, e232, show (8 : Word).toNat = 8 from rfl]; omega
  have hs2 : (V.sp + 232#64 + 16).toNat = V.sp.toNat + 248 := by
    rw [BitVec.toNat_add, e232, show (16 : Word).toNat = 16 from rfl]; omega
  have hAne : ∀ o, o < 0x1a0 → V.sp + BitVec.ofNat 64 o ≠ allocW V.env := fun o ho he => by
    have := congrArg BitVec.toNat he; rw [e o ho, eA] at this; omega
  have hNw := hN.done (V.sp + 248#64) e248
  have hptr : (m1.getMem (V.sp + 232#64)).toNat = q := hN.ptr _ e232
  obtain ⟨hlo, hhi, hal⟩ := hNw.inHeap (le_refl _)
  have hsz := le_alignSize (56 * w.toNat)
  have hw0' : w.toNat ≠ 0 := fun h => hw0 (BitVec.eq_of_toNat_eq h)
  set blk : Hole := ⟨q, alignSize (56 * w.toNat)⟩ with hblk
  set M0 := ((M.setMem (V.sp + 32#64) (BitVec.ofNat 64 acc.length)).setMem (V.sp + 48#64) (r .x22)).setMem
    (V.sp + 40#64) 0x0249249249249249#64 with hM0
  set M1 := m1.setMem (allocW V.env) (m1.getMem (allocW V.env) + m1.getMem (V.sp + 248#64)) with hM1
  set M3 := ((((m1.setMem (V.sp + 72#64) (m1.getMem (V.sp + 232#64))).setMem (allocW V.env)
    (m1.getMem (allocW V.env) + m1.getMem (V.sp + 248#64))).setMem (V.sp + 24#64) w).setMem (V.sp + 16#64)
    (r .x24)) with hM3
  -- the frame's words below `0xb8` are the stores' or the entry's
  have hm1 : ∀ a : Word, V.sp.toNat ≤ a.toNat → a.toNat < V.sp.toNat + 0xb8 → m1.getMem a = M0.getMem a :=
    fun a h1 h2 => hf a fun hh => by
      rcases hh with hh | rfl | rfl | rfl
      · exact hO.stepW_low h1 (by omega) hh
      · rw [e232] at h2; omega
      · rw [hs1] at h2; omega
      · rw [hs2] at h2; omega
  have hlow : ∀ o, o < 0xb8 → o ≠ 0x48 → o ≠ 0x18 → o ≠ 0x10 → M3.getMem (sl V.R0 o) = M0.getMem (sl V.R0 o) :=
    fun o ho h1 h2 h3 => by
      rw [hM3, MachineState.getMem_setMem_ne (hO.sl_ne (by omega) (by decide) h3),
        MachineState.getMem_setMem_ne (hO.sl_ne (by omega) (by decide) h2),
        MachineState.getMem_setMem_ne (hAne o (by omega)),
        MachineState.getMem_setMem_ne (hO.sl_ne (by omega) (by decide) h1)]
      exact hm1 _ (by rw [hO.sl_toNat (by omega)]; omega) (by rw [hO.sl_toNat (by omega)]; omega)
  have hW3 : ∀ a, ¬(StepW V.env lv V.sp a ∨ (V.sp.toNat ≤ a.toNat ∧ a.toNat < V.sp.toNat + 0x58) ∨
      (V.sp.toNat + 0xb8 ≤ a.toNat ∧ a.toNat < V.sp.toNat + 0x138) ∨ a = allocW V.env) →
      M3.getMem a = M.getMem a := by
    intro a ha
    have hl : ∀ o, o < 0x58 → a ≠ V.sp + BitVec.ofNat 64 o := fun o ho he =>
      ha (.inr (.inl ⟨by rw [he, e o (by omega)]; omega, by rw [he, e o (by omega)]; omega⟩))
    rw [hM3, MachineState.getMem_setMem_ne (hl 16 (by decide)), MachineState.getMem_setMem_ne (hl 24 (by decide)),
      MachineState.getMem_setMem_ne fun h => ha (.inr (.inr (.inr h))),
      MachineState.getMem_setMem_ne (hl 72 (by decide)), hf a fun hh => by
        rcases hh with hh | rfl | rfl | rfl
        · exact ha (.inl hh)
        · exact ha (.inr (.inr (.inl ⟨by omega, by omega⟩)))
        · exact ha (.inr (.inr (.inl ⟨by omega, by omega⟩)))
        · exact ha (.inr (.inr (.inl ⟨by omega, by omega⟩))),
      hM0, MachineState.getMem_setMem_ne (hl 40 (by decide)), MachineState.getMem_setMem_ne (hl 48 (by decide)),
      MachineState.getMem_setMem_ne (hl 32 (by decide))]
  have hlvs : ∀ x ∈ bbs ++ bst ++ bop, x ∈ lv := fun x hx => hheap.perm.mem_iff.2 hx
  have hsW := fun {a : Word} ha => hO.siteW (lv := lv) hlvs hheap.heap (a := a) ha
  have hcode3 : M3.code = M.code := by
    simp only [hM3, MachineState.code_setMem]; rw [hcode]; simp only [hM0, MachineState.code_setMem]
  have hbH : ∀ x ∈ bbs, InHeapB V.env x := fun x hx => hheap.heap x (by simp [hx])
  have hx9 : inputBase + BitVec.ofNat 64 (8 * pos) + 8#64 = inputBase + BitVec.ofNat 64 (8 * (pos + 1)) :=
    inputAddr_add pos 1
  have hl64 : V.words.length - pos < 2 ^ 64 := by omega
  have hheap1 := heapM_alloc hheap hτb hNw
  have hheap3 : HeapM V.env (blk :: lv) M3 (bbs ++ bst ++ bop ++ [blk])
      (phasesSpent h nph acc + alignSize (56 * w.toNat)) := by
    refine Rv64mc.ProofF.Main.HeapM.keep hheap1 (W := fun a => a = V.sp + 72#64 ∨ a = V.sp + 24#64 ∨
      a = V.sp + 16#64) (fun a ha => ?_) fun a ha => ?_
    · simp only [not_or] at ha
      rw [hM3, MachineState.getMem_setMem_ne ha.2.2, MachineState.getMem_setMem_ne ha.2.1]
      by_cases hA : a = allocW V.env
      · rw [hA, MachineState.getMem_setMem_eq, hM1, MachineState.getMem_setMem_eq]
      · rw [MachineState.getMem_setMem_ne hA, MachineState.getMem_setMem_ne ha.1, hM1,
          MachineState.getMem_setMem_ne hA]
    · have hb : V.sp.toNat ≤ a.toNat ∧ a.toNat < V.sp.toNat + 0x138 := by
        rcases ha with rfl | rfl | rfl <;> rw [e _ (by decide)] <;> omega
      exact ⟨(hO.low_keep hb).1, .inl (hO.low_keep hb).2⟩
  refine h202 h b bbs bst bop [blk] nph w.toNat ⟨h, nph - acc.length - 1, acc, w.toNat, []⟩ (blk :: lv) _ _
    ⟨⟨⟨hO.hd_keep hd hbH hW3 (fun a ha => ⟨(hsW ha).1, (hsW ha).2.1, fun x hx => (hsW ha).2.2 x (by simp [hx])⟩)
      hcode3 (by exact hfr.sp.symm) (by exact hfr.alloc.symm), rfl, ⟨rfl, ?_, ?_⟩,
      ⟨hlt, ?_, rfl, ?_, show nph - acc.length - 1 + 1 + acc.length = nph by omega⟩,
      BufPre.keepW hout (by decide) (by decide) (fun x hx => (hheap.heap x (by simp [hx])).2.2)
        (hheap.nodup.sublist (by simp)) hW3 (fun a ha x hx => (hsW ha).2.2 x (by simp [hx]))
        (fun p x eb _ h1 h2 h3 he => phaseAt_el p x eb h1 h2 h3 he),
      ⟨?_, (by simp only [List.length_nil]; omega), ?_⟩, ?_⟩, ⟨rfl, show w = _ by simp, rfl, by simp⟩,
      ⟨pos + 1, hx9, ?_, hp1, hTn⟩, Rv64mc.ProofF.Main.HeapM.mono hheap3 (le_of_eq ?_)⟩, ?_⟩
  · rw [hM3, show sl V.R0 0x10 = V.sp + 16#64 from rfl, MachineState.getMem_setMem_eq, h24]
  · rw [hlow 0x30 (by decide) (by decide) (by decide) (by decide), hM0,
      MachineState.getMem_setMem_ne (hO.sl_ne (by decide) (by decide) (by decide)), MachineState.getMem_setMem_eq]
    exact BufPre.keep (fun M M' p x eb ⟨he, heb⟩ hp hk' _ => ⟨EAtH.keep (fun y h1 h2 => hk' y h1
      (by simpa [GenF.Layouts.E.byteSize] using h2)) he (by simp only [GenF.Layouts.E.byteSize] at hp; omega),
      heb⟩) hbuf hW3 fun a ha x hx => (hsW ha).2.2 x (by simp [hx])
  · rw [hlow 0x20 (by decide) (by decide) (by decide) (by decide), hM0,
      MachineState.getMem_setMem_ne (hO.sl_ne (by decide) (by decide) (by decide)),
      MachineState.getMem_setMem_ne (hO.sl_ne (by decide) (by decide) (by decide)), MachineState.getMem_setMem_eq]
  · rw [hlow 0x50 (by decide) (by decide) (by decide) (by decide), hM0,
      MachineState.getMem_setMem_ne (hO.sl_ne (by decide) (by decide) (by decide)),
      MachineState.getMem_setMem_ne (hO.sl_ne (by decide) (by decide) (by decide)),
      MachineState.getMem_setMem_ne (hO.sl_ne (by decide) (by decide) (by decide)), h50]
  · rw [hM3, MachineState.getMem_setMem_ne (hO.sl_ne (by decide) (by decide) (by decide)),
      show sl V.R0 0x18 = V.sp + 24#64 from rfl, MachineState.getMem_setMem_eq]
    simp
  · rw [hM3, MachineState.getMem_setMem_ne (hO.sl_ne (by decide) (by decide) (by decide)),
      MachineState.getMem_setMem_ne (hO.sl_ne (by decide) (by decide) (by decide)),
      MachineState.getMem_setMem_ne (hAne 0x48 (by decide)), MachineState.getMem_setMem_eq]
    have hn64 : w.toNat < 2 ^ 64 := w.isLt
    refine ⟨[blk], [], by simp, hn64, ?_, .inr ⟨by simp [GenF.Layouts.MerklePath.byteSize]; omega, blk, rfl, ?_, ?_⟩,
      fun h => absurd h hw0', rfl, fun k hk => absurd hk (by simp), by simp⟩
    · rw [hptr]; simp only [GenF.Layouts.MerklePath.byteSize]; omega
    · rw [hptr]
    · simp [GenF.Layouts.MerklePath.byteSize, hblk]
  · rw [hlow 0x28 (by decide) (by decide) (by decide) (by decide), hM0, MachineState.getMem_setMem_eq]
  · show BitVec.ofNat 64 (V.words.length - pos) + 18446744073709551615#64 = _
    apply BitVec.eq_of_toNat_eq
    rw [toNat_add_lit (k := 1) rfl (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hl64]; omega),
      BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hl64, Nat.mod_eq_of_lt (by omega)]
    omega
  · simp [pathsSpent, pathCounts, vecBytes, hw0']
  · show MuLe V (inputBase + BitVec.ofNat 64 (8 * pos) + 8#64) 1 N'
    rw [hx9]
    exact fun p hp he => le_trans (muLe_of hlen hp1 p hp he) hN'

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
set_option rv_sym.heap true in
/-- **Labels 173 to 201, and 376 to 383** from `M3P` at measure `N`: the halts at 173 and 189, the capacity abort,
no path to `X384`, else the paths' vector allocated and on to `M3Q`. -/
theorem seg173 (hO : Ok V L need) (hPF : PathsFits) (h400 : K400 V) (N : Nat) (ih : ∀ m < N, HeadsB V m) :
    K173b V N := by
  intro h b bbs bst bop nph acc lv r M ⟨hC, hmu⟩
  obtain ⟨hd, hs, ⟨hlt, h12, h21, h27, h50, h19⟩, hout, h9, ⟨pos, hptr, hleft, hpos, hT⟩, hheap⟩ := id hC
  obtain ⟨h24, h25, -⟩ := id hs
  have hfr := hd.fr
  have h2 : r .x2 = V.sp := hfr.sp
  have h20 := hfr.alloc
  have hp := hO.fx.hp
  have hL := hO.fx.hL
  have hH := hO.callees.halt
  have hCO := hO.callees.capOvf
  have hae := hO.fx.hae
  have hWs : WindowsH V.env V.top M := hO.fx.win.after hfr.code
  have hlen : V.words.length < 2 ^ 24 := hfr.len
  have hw := hO.win
  unfold WinFacts at hw
  have hfrn := hO.frn
  have hi := hO.img
  unfold ImgFacts at hi
  obtain ⟨τc, ⟨g, hA, -, hτ⟩, hbud⟩ := hheap.budget
  have eA : (allocW V.env).toNat = V.env.alloc.heap := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have ha := hO.callees.aff.site hae (g := g) (lv := lv) hτ eA
  have hA' := AllocAtS.intro hA
  have hl64 : V.words.length - pos < 2 ^ 64 := by omega
  have hmu0 := hmu pos hpos hptr
  have h50' : M.getMem (sl V.R0 0x50) = BitVec.ofNat 64 nph := h50.trans h27
  have hR := And.intro h2 (And.intro h20 (And.intro hptr (And.intro hleft (And.intro h24 (And.intro h25
    (And.intro h12 (And.intro h21 (And.intro h27 (And.intro h19 h9)))))))))
  unfold At
  rv_introT hR
  rv_symTH hp stop [400, 768, 282] with [hL] using [ha, hH]
  all_goals first
    | exact hfr.static
    | skip
  · -- 173: no word left
    intro fr st' r' m' h10 hacc
    have h0 : V.words.length - pos = 0 := ofNat_inj hl64 (by decide) hc
    rw [List.drop_eq_nil_of_le (by omega)] at hT
    rw [show nph - acc.length = (nph - acc.length - 1) + 1 by omega] at hT
    exact hO.stop_abort hT rfl h10 hacc
  -- the count
  all_goals
    have hp1 : pos + 1 ≤ V.words.length := by
      have h0 : ¬ BitVec.ofNat 64 (V.words.length - pos) = 0#64 := by assumption
      have h1 : V.words.length - pos ≠ 0 := fun h => h0 (by rw [h]; try rfl)
      omega
  all_goals obtain ⟨hm0, eI0, hwin0⟩ := hO.input hfr (i := pos) (by omega)
  all_goals rw [drop_cons (i := pos) (by omega), show nph - acc.length = (nph - acc.length - 1) + 1 by omega] at hT
  all_goals
    have hTn : Tracks V.words (.path ⟨h, nph - acc.length - 1, acc, V.words[pos].toNat, []⟩)
        (V.words.drop (pos + 1)) := hT.next rfl
  all_goals first
    | exact hwin0
    | (rw [eI0]; omega)
    | skip
  · -- 175: the count above the bound, `capacity_overflow`
    have hgt : 0x0249249249249249 < V.words[pos].toNat := by
      have := BitVec.lt_def.1 hc; rw [hm0] at this; exact this
    rv_symTH hp stop [] with [hL] using [hCO]
    all_goals first
      | exact hfr.static
      | (with_reducible show WindowsH _ _ _
         exact (hO.fx.win.after hfr.code).callee (by omega))
      | skip
    intro fr st' r' m' h10 hacc
    refine hO.stop_input ?_ h10 hacc
    by_contra hne
    have := Tracks.path_le hTn hne
    simp only [List.length_drop] at this
    omega
  -- the count's bound, from the capacity test's pass
  all_goals
    have hle : (M.getMem (inputBase + BitVec.ofNat 64 (8 * pos))).toNat ≤ 0x0249249249249249 := by
      have := BitVec.le_def.1 hc_2; exact this
  · -- 381 to 400 with a nonzero count whose size is `0`: none
    exact absurd ((size56_zero hle).1 hc_3) hc
  · -- 376 to 383: no path, to `X384`
    have h0 : V.words[pos] = 0#64 := hm0 ▸ hc
    rw [h0] at hTn
    have hTx := hTn.next rfl
    have hlt' : 4 * (V.words.length - (pos + 1)) < N := by omega
    have hx23 : inputBase + BitVec.ofNat 64 (8 * pos) + 8#64 = inputBase + BitVec.ofNat 64 (8 * (pos + 1)) :=
      inputAddr_add pos 1
    refine seg384 hO h400 (ih _ hlt').1 (emp376 hO hd hs hlt h50' hout hheap hp1 hTx _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      ?_) ?_
    all_goals first
      | rfl | exact h24 | exact h25.trans h24 | exact h25 | exact h24.symm | exact hc
      | (show MuLe V (inputBase + BitVec.ofNat 64 (8 * pos) + 8#64) 0 _
         rw [hx23]
         exact muLe_of hlen hp1)
  · -- the stores keep the static data
    refine EnvH.static_setMem_stack (EnvH.static_setMem_stack (EnvH.static_setMem_stack hfr.static ?_) ?_) ?_ <;>
      rw [hO.sl_toNat (by decide)] <;> omega
  · -- the size's bound, the site's precondition
    rw [size56 hle, show (8#64 : Word).toNat = 8 from rfl]; omega
  · -- 189: `allocate_first_fit`'s `Err`, `halt`
    intro fr st' r' m' h10 hacc
    by_cases hdn : decodeInput V.words = none
    · exact hO.stop_input hdn h10 hacc
    refine hO.stop_heap ?_ h10 hacc
    have hn := AffErr.of_eq hret2_16 (w := V.sp + 240#64)
      (by rw [hO.sl_toNat (by decide), hO.sl_toNat (by decide)]) hc
    have hnr := galloc_none_not_room hA.1 hτ (by decide) hn
    rw [size56 hle, hm0] at hnr
    have hns0 : V.words[pos].toNat ≠ 0 := fun h' =>
      hc_3 ((size56_zero hle).2 (by rw [hm0]; exact BitVec.eq_of_toNat_eq h'))
    have hb := hPF V.words h nph V.words[pos].toNat _ _ b hTn hd.bytecode.1 rfl
      (show nph - acc.length - 1 + 1 + acc.length = nph by omega)
      (by simp) hdn
    have hv : vecBytes V.words[pos].toNat 56 = alignSize (56 * V.words[pos].toNat) := by simp [vecBytes, hns0]
    simp only [pathsSpent, pathCounts, List.map_nil, List.sum_nil, Nat.add_zero, hv] at hb
    exact fun hr => hnr (by unfold Room at hr ⊢; omega)
  · -- 384 with a zero count after a nonzero size: none
    exact absurd ((size56_zero hle).2 hc) hc_3
  · -- 190 to 201: the allocation's `Ok`, to `M3Q`
    simp only [size56 hle, show (8#64 : Word).toNat = 8 from rfl, hO.sl_toNat (o := 232) (by decide)] at hret2_16
    obtain ⟨q, g', hN⟩ := AffNew.of_ne hret2_16 (w := V.sp + 240#64) (by rw [hO.sl_toNat (by decide)]) hc_4
    have hlt' : 4 * (V.words.length - (pos + 1)) + 1 < N := by omega
    exact ok187 hO (ih _ hlt').2.1 hd hs hlt h50' hout hheap hbud hp1 (le_refl _) (by rw [hm0]; exact hTn) hc
      hle hN hret2_14 hret2_17 _ (Tactic.rf_get_x2 ..) (Tactic.rf_get_x20 ..) (Tactic.rf_get_x8 ..)
      (Tactic.rf_get_x9 ..) (Tactic.rf_get_x19 ..) (Tactic.rf_get_x21 ..) (Tactic.rf_get_x22 ..)
      (Tactic.rf_get_x24 ..) (Tactic.rf_get_x25 ..) (Tactic.rf_get_x27 ..)

/-! ## Axioms -/

/-- info: 'Rv64mc.ProofF.Main.emp376' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms emp376

/-- info: 'Rv64mc.ProofF.Main.ok187' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ok187

/-- info: 'Rv64mc.ProofF.Main.seg173' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms seg173

end Rv64mc.ProofF.Main
