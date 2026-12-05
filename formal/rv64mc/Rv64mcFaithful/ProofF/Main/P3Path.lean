/-
  Rv64mcFaithful.ProofF.Main.P3Path

  **A path's leaf index and length** (labels 202 to 228), from `M3Q`: fewer than two words left halt at 202 and 203,
  a length above the words left after them halts at 206 (input stops, `WindowsH` for the halt's frame); the path's
  number saved at `0x40`. An empty leaf goes on with the dangling pointer `8` to the siblings' count (`X236`).
  Otherwise the inlined `allocate_first_fit` of `8 l` bytes into `sp + 0xe8` (217); its `Err` halts at 219, an input
  stop on an input that does not decode and else a heap stop (`LeafFits`); its `Ok` raises `used`, on to `M3L` with no
  word copied.

  ## Main results

  * `emp202`: an empty leaf, to `X236`
  * `ok217`: the allocation's `Ok`, to `M3L`
  * `seg202`: `K202b` from the heads below its measure, `K400`, `LeafFits` and `SibsFits`
-/

import Rv64mcFaithful.ProofF.Main.P3T236

namespace Rv64mc.ProofF.Main

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
  LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile Rv64mc.MainDecode
open Rv64mc.ProofF.Main.Cut
open Rv64mc.GenF.Main (Link tmpl)
open Rv64mc.ProofF.Auto (AllocAtS AllocNew AffNew AffErr)

variable {V : Ent} {L : Link} {need : Nat}

/-! ## The decoder's reads -/

/-- A path with fewer than two words left aborts. -/
theorem path_abort {words : List Word} {q : Loop} {m pos : Nat} (hm : q.paths = m + 1)
    (h : words.length - pos < 2) : MainDecode.step (.path q) (words.drop pos) = Out.abort := by
  rcases e : words.drop pos with _ | ⟨a, _ | ⟨c, t⟩⟩
  · simp only [MainDecode.step, hm]
  · simp only [MainDecode.step, hm]
  · have := congrArg List.length e
    simp only [List.length_drop, List.length_cons] at this
    omega

/-- A path's index and length read. -/
theorem path_next {words : List Word} {q : Loop} {m pos : Nat} (hm : q.paths = m + 1) (hl : pos + 2 ≤ words.length)
    (hT : Tracks words (.path q) (words.drop pos)) :
    Tracks words (.leaf { q with paths := m } words[pos].toNat words[pos + 1].toNat) (words.drop (pos + 2)) :=
  hT.next (by rw [drop_cons (by omega), drop_cons (by omega)]; simp only [MainDecode.step, hm])

/-- A leaf longer than the words left aborts. -/
theorem leaf_abort {words : List Word} {q : Loop} {idx l p : Nat} (h : words.length - p < l) :
    MainDecode.step (.leaf q idx l) (words.drop p) = Out.abort := by
  simp only [MainDecode.step, List.length_drop, show ¬ l ≤ words.length - p by omega, ↓reduceIte]

/-- An empty leaf read. -/
theorem leaf_nil {words : List Word} {q : Loop} {idx l p : Nat} (hT : Tracks words (.leaf q idx l) (words.drop p))
    (hl : l = 0) : Tracks words (.sibCount q idx []) (words.drop (p + 0)) :=
  hT.next (by subst hl; simp [MainDecode.step])

/-- `8 l` as the code computes it, for `l` below `2^61`. -/
theorem shl3 {w : Word} (h : w.toNat < 2 ^ 61) : (w <<< 3).toNat = 8 * w.toNat := by
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega

/-- The words left after two words, as the code computes them. -/
theorem sub2 {a : Nat} (h2 : 2 ≤ a) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a + 18446744073709551614#64 = BitVec.ofNat 64 (a - 2) := by
  apply BitVec.eq_of_toNat_eq
  rw [toNat_add_lit (k := 2) rfl (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha]; omega), BitVec.toNat_ofNat,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt (by omega)]

/-- The reader two words on. -/
theorem in16 (pos : Nat) :
    inputBase + BitVec.ofNat 64 (8 * pos) + 16#64 = inputBase + BitVec.ofNat 64 (8 * (pos + 2)) := by
  rw [show (16#64 : Word) = BitVec.ofNat 64 (8 * 2) from rfl, inputAddr_add]

/-- One store at `sp + 0x40` keeps the rest. -/
theorem frame40 {M : MachineState} {sp v : Word} :
    FrameW (fun a => a = sp + 64#64) M (M.setMem (sp + 64#64) v) := fun _ ha => MachineState.getMem_setMem_ne ha

/-- The paths' cuts' common part does not see the paths left. -/
theorem Pq.withPaths {regs : Reg → Word} {m : MachineState} {h : Head} {b : Model.BytecodeRust}
    {bbs bst bop bpa : List Hole}
    {nph npa : Nat} {q : Loop} (hP : Pq V.env V.words V.R0 V.m0 regs m h b bbs bst bop bpa nph npa q) (k : Nat) :
    Pq V.env V.words V.R0 V.m0 regs m h b bbs bst bop bpa nph npa { q with paths := k } :=
  ⟨hP.hd, hP.head, hP.stream, hP.phase, hP.outer, hP.paths, hP.bound⟩

/-! ## An empty leaf -/

/-- **An empty leaf** (labels 207 to 211 and 235 with `l = 0`): the path's number at `0x40`, the leaf's dangling
pointer `8`, the reader past the length; at `X236`. -/
theorem emp202 (hO : Ok V L need) {h : Head} {b : Model.BytecodeRust} {bbs bst bop bpa lv : List Hole}
    {nph npa m : Nat} {q : Loop} {r : Reg → Word} {M : MachineState} {pos : Nat}
    (hP : Pq V.env V.words V.R0 V.m0 r M h b bbs bst bop bpa nph npa q) (hm : q.paths = m + 1)
    (hnp : q.paths + q.pacc.length = npa)
    (hheap : HeapM V.env lv M (bbs ++ bst ++ bop ++ bpa) (pathsSpent h nph npa q))
    (hl2 : pos + 2 ≤ V.words.length) (hT : Tracks V.words (.path q) (V.words.drop pos))
    (hw1 : V.words[pos + 1] = 0#64)
    (r' : Reg → Word) (h2' : r' .x2 = V.sp) (h20' : r' .x20 = allocW V.env) (h8' : r' .x8 = r .x8)
    (h9' : r' .x9 = inputBase + BitVec.ofNat 64 (8 * pos))
    (h13' : r' .x13 = BitVec.ofNat 64 (V.words.length - pos) + 18446744073709551614#64)
    (h18' : r' .x18 = V.words[pos + 1]) (h19' : r' .x19 = inputBase + BitVec.ofNat 64 (8 * pos) + 16#64)
    (h21' : r' .x21 = r .x21) (h22' : r' .x22 = BitVec.ofNat 64 (V.words.length - pos))
    (h23' : r' .x23 = V.words[pos]) (h24' : r' .x24 = r .x24) (h26' : r' .x26 = V.words[pos + 1] <<< 3)
    (h27' : r' .x27 = BitVec.ofNat 64 npa) (h29' : r' .x29 = 8#64) :
    X236 V.env V.words V.R0 V.m0 lv r' (M.setMem (V.sp + 64#64) (BitVec.ofNat 64 q.pacc.length)) h b bbs bst bop
      bpa [] nph npa { q with paths := m } V.words[pos].toNat [] := by
  have hfr := hP.hd.fr
  have hlen : V.words.length < 2 ^ 24 := hfr.len
  have hw := hO.win
  unfold WinFacts at hw
  have hfrn := hO.frn
  have e64 : (V.sp + 64#64).toNat = V.sp.toNat + 64 := hO.sl_toNat (by decide)
  have hH : ∀ x ∈ bbs ++ bst ++ bop ++ bpa, InHeapB V.env x := hheap.heap
  have hWk : ∀ a, a = V.sp + 64#64 → MW V a ∧ ¬ (V.sp.toNat + 0x58 ≤ a.toNat ∧ a.toNat < V.sp.toNat + 0xb8) ∧
      ∀ x ∈ bbs ++ bst ++ bop ++ bpa, ¬ x.Mem a.toNat := by
    rintro a rfl
    exact ⟨by unfold MW; omega, by omega, fun x hx => hO.low_heap (hH x hx) (by omega)⟩
  have hsl : ∀ o, (o = 0x10 ∨ o = 0x18 ∨ o = 0x20 ∨ o = 0x28 ∨ o = 0x30 ∨ o = 0x48 ∨ o = 0x50) →
      (M.setMem (V.sp + 64#64) (BitVec.ofNat 64 q.pacc.length)).getMem (sl V.R0 o) = M.getMem (sl V.R0 o) :=
    fun o ho => MachineState.getMem_setMem_ne fun e => by
      have := congrArg BitVec.toNat e
      rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [hO.sl_toNat (by decide), e64] at this <;> omega
  have hT2 := leaf_nil (path_next hm hl2 hT) (by rw [hw1]; rfl)
  refine ⟨Pq.keep hO (Pq.withPaths hP m) hH hheap.nodup frame40 hWk hsl (by simp only [code_setMem'])
      (h2'.trans hfr.sp.symm) (h20'.trans hfr.alloc.symm) h8' h21' h24',
    ⟨MachineState.getMem_setMem_eq, by simp only; omega, by rw [h23']; simp, by rw [h18', hw1]; rfl,
      by rw [h26', hw1]; rfl⟩,
    ?_, h27', ⟨pos + 2, by rw [h19', in16], by simp; omega, by simpa using hT2, by rw [h9', h19'],
      by rw [h22']; congr 1; omega, by rw [h13', sub2 (by omega) (by omega)]; congr 1⟩, ?_⟩
  · rw [h29']
    exact ⟨[], [], le_refl _, by decide, by decide, .inl ⟨by simp, rfl⟩, fun _ => rfl, rfl,
      fun k hk => absurd hk (by simp), rfl⟩
  · simpa [vecBytes, pathsSpent] using Rv64mc.ProofF.Main.HeapM.keep hheap frame40 fun a ha => by
      subst ha
      exact ⟨(hO.low_keep ⟨by omega, by omega⟩).1, .inl (hO.low_keep ⟨by omega, by omega⟩).2⟩

/-! ## The leaf's buffer -/

/-- **The allocation's `Ok`** (labels 220 to 227): `used` raised by the block's size, the leaf's end in `a0`, no word
copied; on to `M3L` at a lower measure. -/
theorem ok217 (hO : Ok V L need) {N' : Nat} (h228 : K228b V N') {h : Head} {b : Model.BytecodeRust}
    {bbs bst bop bpa lv : List Hole} {nph npa m : Nat} {q : Loop} {r : Reg → Word} {M m4 : MachineState} {pos : Nat}
    {g g' : LHeap} {τc qb : Nat}
    (hP : Pq V.env V.words V.R0 V.m0 r M h b bbs bst bop bpa nph npa q) (hm : q.paths = m + 1)
    (hnp : q.paths + q.pacc.length = npa)
    (hheap : HeapM V.env lv M (bbs ++ bst ++ bop ++ bpa) (pathsSpent h nph npa q))
    (hl2 : pos + 2 ≤ V.words.length) (hT : Tracks V.words (.path q) (V.words.drop pos))
    (hw1 : V.words[pos + 1] ≠ 0#64) (hle : V.words[pos + 1].toNat ≤ V.words.length - pos - 2)
    (hN' : 4 * (V.words.length - (pos + 2)) + 2 ≤ N')
    (hτb : τc ≤ V.env.alloc.bottom + pathsSpent h nph npa q)
    (hN : AffNew V.env g lv τc (8 * V.words[pos + 1].toNat) 8 qb g' (V.sp.toNat + 232) (allocW V.env) m4)
    (hf : ∀ a, ¬(StepW V.env lv V.sp a ∨ a = V.sp + 232#64 ∨ a = V.sp + 232#64 + 8 ∨ a = V.sp + 232#64 + 16) →
      m4.getMem a = (M.setMem (V.sp + 64#64) (BitVec.ofNat 64 q.pacc.length)).getMem a)
    (hcode : m4.code = (M.setMem (V.sp + 64#64) (BitVec.ofNat 64 q.pacc.length)).code)
    (r' : Reg → Word) (h2' : r' .x2 = V.sp) (h20' : r' .x20 = allocW V.env) (h8' : r' .x8 = r .x8)
    (h9' : r' .x9 = inputBase + BitVec.ofNat 64 (8 * pos))
    (h10' : r' .x10 = m4.getMem (V.sp + 232#64) + V.words[pos + 1] <<< 3)
    (h11' : r' .x11 = inputBase + BitVec.ofNat 64 (8 * pos) + 16#64) (h12' : r' .x12 = m4.getMem (V.sp + 232#64))
    (h18' : r' .x18 = V.words[pos + 1]) (h19' : r' .x19 = inputBase + BitVec.ofNat 64 (8 * pos) + 16#64)
    (h21' : r' .x21 = r .x21) (h22' : r' .x22 = BitVec.ofNat 64 (V.words.length - pos))
    (h23' : r' .x23 = V.words[pos]) (h24' : r' .x24 = r .x24) (h26' : r' .x26 = V.words[pos + 1] <<< 3)
    (h27' : r' .x27 = BitVec.ofNat 64 npa) (h29' : r' .x29 = m4.getMem (V.sp + 232#64)) :
    At V 456 r' (m4.setMem (allocW V.env) (m4.getMem (allocW V.env) + m4.getMem (V.sp + 248#64))) := by
  have hfr := hP.hd.fr
  have hw' := hO.win
  unfold WinFacts at hw'
  have hfrn := hO.frn
  have hi := hO.img
  unfold ImgFacts at hi
  have hlen : V.words.length < 2 ^ 24 := hfr.len
  have eA : (allocW V.env).toNat = V.env.alloc.heap := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have e : ∀ o, o < 0x1a0 → (V.sp + BitVec.ofNat 64 o).toNat = V.sp.toNat + o := fun o ho => hO.sl_toNat ho
  have e64 : (V.sp + 64#64).toNat = V.sp.toNat + 64 := e _ (by decide)
  have e232 : (V.sp + 232#64).toNat = V.sp.toNat + 232 := e _ (by decide)
  have e248 : (V.sp + 248#64).toNat = V.sp.toNat + 232 + 16 := e _ (by decide)
  have hs1 : (V.sp + 232#64 + 8).toNat = V.sp.toNat + 240 := by
    rw [BitVec.toNat_add, e232, show (8 : Word).toNat = 8 from rfl]; omega
  have hs2 : (V.sp + 232#64 + 16).toNat = V.sp.toNat + 248 := by
    rw [BitVec.toNat_add, e232, show (16 : Word).toNat = 16 from rfl]; omega
  have hAne : ∀ o, o < 0x1a0 → V.sp + BitVec.ofNat 64 o ≠ allocW V.env := fun o ho he => by
    have := congrArg BitVec.toNat he; rw [e o ho, eA] at this; omega
  have hNw := hN.done (V.sp + 248#64) e248
  have hptr : (m4.getMem (V.sp + 232#64)).toNat = qb := hN.ptr _ e232
  obtain ⟨hlo, hhi, hal⟩ := hNw.inHeap (le_refl _)
  have hsz := le_alignSize (8 * V.words[pos + 1].toNat)
  have hw0' : V.words[pos + 1].toNat ≠ 0 := fun h => hw1 (BitVec.eq_of_toNat_eq h)
  set blk : Hole := ⟨qb, alignSize (8 * V.words[pos + 1].toNat)⟩ with hblk
  set M1 := M.setMem (V.sp + 64#64) (BitVec.ofNat 64 q.pacc.length) with hM1
  set M3 := m4.setMem (allocW V.env) (m4.getMem (allocW V.env) + m4.getMem (V.sp + 248#64)) with hM3
  have hm4 : ∀ a : Word, V.sp.toNat ≤ a.toNat → a.toNat < V.sp.toNat + 0xb8 → m4.getMem a = M1.getMem a :=
    fun a h1 h2 => hf a fun hh => by
      rcases hh with hh | rfl | rfl | rfl
      · exact hO.stepW_low h1 (by omega) hh
      · rw [e232] at h2; omega
      · rw [hs1] at h2; omega
      · rw [hs2] at h2; omega
  have hlow : ∀ o, o < 0xb8 → M3.getMem (sl V.R0 o) = M1.getMem (sl V.R0 o) := fun o ho => by
    rw [hM3, MachineState.getMem_setMem_ne (hAne o (by omega))]
    exact hm4 _ (by rw [hO.sl_toNat (by omega)]; omega) (by rw [hO.sl_toNat (by omega)]; omega)
  have hM1s : ∀ o, o < 0x1a0 → o ≠ 0x40 → M1.getMem (sl V.R0 o) = M.getMem (sl V.R0 o) := fun o ho h1 => by
    rw [hM1, MachineState.getMem_setMem_ne (hO.sl_ne (o' := 64) ho (by decide) h1)]
  have hW3 : ∀ a, ¬(StepW V.env lv V.sp a ∨ (V.sp.toNat ≤ a.toNat ∧ a.toNat < V.sp.toNat + 0x58) ∨
      (V.sp.toNat + 0xb8 ≤ a.toNat ∧ a.toNat < V.sp.toNat + 0x138) ∨ a = allocW V.env) →
      M3.getMem a = M.getMem a := by
    intro a ha
    have hl : a ≠ V.sp + 64#64 := fun he =>
      ha (.inr (.inl ⟨by rw [he, e64]; omega, by rw [he, e64]; omega⟩))
    rw [hM3, MachineState.getMem_setMem_ne fun h => ha (.inr (.inr (.inr h))), hf a fun hh => by
        rcases hh with hh | rfl | rfl | rfl
        · exact ha (.inl hh)
        · exact ha (.inr (.inr (.inl ⟨by omega, by omega⟩)))
        · exact ha (.inr (.inr (.inl ⟨by omega, by omega⟩)))
        · exact ha (.inr (.inr (.inl ⟨by omega, by omega⟩))),
      hM1, MachineState.getMem_setMem_ne hl]
  have hlvs : ∀ x ∈ bbs ++ bst ++ bop ++ bpa, x ∈ lv := fun x hx => hheap.perm.mem_iff.2 hx
  have hsW := fun {a : Word} ha => hO.siteW (lv := lv) hlvs hheap.heap (a := a) ha
  have hcode3 : M3.code = M.code := by
    simp only [hM3, MachineState.code_setMem]; rw [hcode]; simp only [hM1, MachineState.code_setMem]
  have hheap1 := heapM_alloc hheap hτb hNw
  have hl24 : V.words[pos + 1].toNat < 2 ^ 24 := by omega
  have h3 : V.words[pos + 1] <<< 3 = BitVec.ofNat 64 (8 * V.words[pos + 1].toNat) := BitVec.eq_of_toNat_eq (by
    rw [shl3 (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
  have hTl := path_next hm hl2 hT
  refine h228 h b bbs bst bop bpa [blk] nph npa { q with paths := m } V.words[pos].toNat V.words[pos + 1].toNat 0
    (blk :: lv) r' M3
    ⟨⟨Pq.keep hO (Pq.withPaths hP m) hheap.heap hheap.nodup hW3
      (fun a ha => ⟨(hsW ha).1, (hsW ha).2.1, (hsW ha).2.2⟩)
      (fun o ho => by
        rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          exact (hlow _ (by decide)).trans (hM1s _ (by decide) (by decide)))
      hcode3 (h2'.trans hfr.sp.symm) (h20'.trans hfr.alloc.symm) h8' h21' h24',
      ⟨(hlow 0x40 (by decide)).trans MachineState.getMem_setMem_eq, by simp only; omega, by rw [h23']; simp,
        by rw [h18']; simp, by rw [h26', h3]⟩,
      ⟨Nat.pos_of_ne_zero hw0', ?_, by rw [h10', h29', h3], by rw [h11', h19']; simp, by rw [h12', h29']; simp,
        fun j hj => absurd hj (by omega)⟩, h27',
      ⟨pos + 2, ⟨by rw [h19', in16], rfl, hl2, hTl⟩, by rw [h9', h19'], by rw [h22']; congr 1; omega, by omega⟩,
      ?_⟩, ?_⟩
  · rw [h29']
    exact .inr ⟨by omega, blk, rfl, hptr.symm, rfl⟩
  · have hv : vecBytes V.words[pos + 1].toNat 8 = alignSize (8 * V.words[pos + 1].toNat) := by simp [vecBytes, hw0']
    rw [hv]
    exact Rv64mc.ProofF.Main.HeapM.keep hheap1 (W := fun a => False) (fun a _ => by rw [hM3]) fun a ha => ha.elim
  · rw [h19', in16]
    exact fun p hp he => le_trans (muLe_of hlen hl2 p hp he) hN'

/-! ## Labels 202 to 228 -/

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
set_option rv_sym.heap true in
/-- **Labels 202 to 228** from `M3Q` at measure `N`: the halts at 202, 203 and 206, an empty leaf on to `X236`, else
the leaf's buffer allocated (its `Err` halts at 219) and on to `M3L`. -/
theorem seg202 (hO : Ok V L need) (hLF : LeafFits) (hSF : SibsFits) (h400 : K400 V) (N : Nat)
    (ih : ∀ m < N, HeadsB V m) : K202b V N := by
  intro h b bbs bst bop bpa nph npa q lv r M ⟨hC, hmu⟩
  obtain ⟨hP, ⟨h10, h27, h19, hnp⟩, ⟨pos, hptr, hleft, hpos, hT⟩, hheap⟩ := id hC
  have hd := hP.hd
  have hfr := hd.fr
  have h2 : r .x2 = V.sp := hfr.sp
  have h20 := hfr.alloc
  have hp := hO.fx.hp
  have hL := hO.fx.hL
  have hH := hO.callees.halt
  have hae := hO.fx.hae
  have hlen : V.words.length < 2 ^ 24 := hfr.len
  have hw := hO.win
  unfold WinFacts at hw
  have hfrn := hO.frn
  have hi := hO.img
  unfold ImgFacts at hi
  obtain ⟨m, hm⟩ : ∃ m, q.paths = m + 1 := ⟨q.paths - 1, by have := hP.paths.2.1; omega⟩
  obtain ⟨τc, ⟨g, hA, -, hτ⟩, hbud⟩ := hheap.budget
  have eA : (allocW V.env).toNat = V.env.alloc.heap := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have ha := hO.callees.aff.site hae (g := g) (lv := lv) hτ eA
  have hA' := AllocAtS.intro hA
  have hmu0 : 4 * (V.words.length - pos) + 1 ≤ N := hmu pos hpos hptr
  have hR := And.intro h2 (And.intro h20 (And.intro hptr (And.intro hleft (And.intro h10 (And.intro h27
    h19)))))
  have hWs : WindowsH V.env V.top M := hO.fx.win.after hfr.code
  unfold At
  rv_introT hR
  rv_symTH hp stop [456, 472] with [hL] using [ha, hH]
  all_goals first
    | exact hfr.static
    | (refine EnvH.static_setMem_stack hfr.static ?_; rw [hO.sl_toNat (by decide)]; omega)
    | (with_reducible show RiscvZkvm.Rv64.noCodeAt _ _ _ = true
       refine WindowsH.noCodeAt_of_code hWs (by
         first | rfl | simp only [code_setMem'] | (rw [hret4_17]; simp only [code_setMem']))
         ?_ (by decide)
       rw [inWindow_iff]
       first | (rw [hO.sl_toNat (by decide)]; omega) | (rw [eA]; omega))
    | (with_reducible show WindowsH _ _ _
       first
         | exact hWs.callee (by omega)
         | exact (hWs.callee (by omega)).after (by
             first | simp only [code_setMem'] | (rw [hret4_17]; simp only [code_setMem'])))
    | skip
  -- 202, 203: fewer than two words left
  all_goals first
    | (intro fr st' r' m' h10 hacc
       have h0 : V.words.length - pos = 0 := ofNat_inj (by omega) (by decide)
         ‹BitVec.ofNat 64 (V.words.length - pos) = 0#64›
       exact hO.stop_abort hT (path_abort hm (by omega)) h10 hacc)
    | (intro fr st' r' m' h10 hacc
       have h0 : V.words.length - pos = 1 := ofNat_inj (by omega) (by decide)
         ‹BitVec.ofNat 64 (V.words.length - pos) = 1#64›
       exact hO.stop_abort hT (path_abort hm (by omega)) h10 hacc)
    | skip
  all_goals try
    have hl2 : pos + 2 ≤ V.words.length := by
      by_contra hn
      rcases (by omega : V.words.length - pos = 0 ∨ V.words.length - pos = 1) with e0 | e0
      · exact ‹¬BitVec.ofNat 64 (V.words.length - pos) = 0#64› (by rw [e0])
      · exact ‹¬BitVec.ofNat 64 (V.words.length - pos) = 1#64› (by rw [e0])
    obtain ⟨hm0, eI0, hwin0⟩ := hO.input hfr (i := pos) (by omega)
    obtain ⟨hm1, eI1, hwin1⟩ := hO.input hfr (i := pos + 1) (by omega)
    have e8 : inputBase + BitVec.ofNat 64 (8 * pos) + 8#64 = inputBase + BitVec.ofNat 64 (8 * (pos + 1)) := by
      rw [show (8#64 : Word) = BitVec.ofNat 64 (8 * 1) from rfl, inputAddr_add]
    have eJ : (M.setMem (V.sp + 64#64) (BitVec.ofNat 64 q.pacc.length)).getMem
        (inputBase + BitVec.ofNat 64 (8 * pos)) = V.words[pos]'(by omega) := by
      rw [MachineState.getMem_setMem_ne (fun e => by
        have := congrArg BitVec.toNat e
        rw [eI0, hO.sl_toNat (o := 64) (by decide)] at this; omega), hm0]
    have eK : M.getMem (inputBase + BitVec.ofNat 64 (8 * pos) + 8#64) = V.words[pos + 1]'(by omega) := by
      rw [e8, hm1]
    simp only [eJ, eK] at *
  all_goals first
    | (rw [e8]; exact hwin1)
    | (rw [e8, eI1]; omega)
    | exact hwin0
    | (rw [eI0]; omega)
    | skip
  -- 206: the leaf longer than the words left
  · rw [sub2 (by omega) (by omega), BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hc
    intro fr st' r' m' h10 hacc
    exact hO.stop_abort (path_next hm hl2 hT) (leaf_abort (by omega)) h10 hacc
  all_goals
    rw [sub2 (by omega) (by omega), BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hc_3
  -- 235: an empty leaf
  · have hmu' : MuLe V (inputBase + BitVec.ofNat 64 (8 * pos) + 16#64 + BitVec.ofNat 64 (8 * ([] : List K).length))
        0 N := by
      rw [List.length_nil, Nat.mul_zero, BitVec.add_zero, in16]
      exact fun p hp he => le_trans (muLe_of hlen hl2 p hp he) (by omega)
    exact seg236 hO hSF h400 N ih (emp202 hO hP hm hnp hheap hl2 hT hc _ (Tactic.rf_get_x2 ..)
      (Tactic.rf_get_x20 ..) (Tactic.rf_get_x8 ..) (Tactic.rf_get_x9 ..) (Tactic.rf_get_x13 ..)
      (Tactic.rf_get_x18 ..) (Tactic.rf_get_x19 ..) (Tactic.rf_get_x21 ..) (Tactic.rf_get_x22 ..)
      (Tactic.rf_get_x23 ..) (Tactic.rf_get_x24 ..) (Tactic.rf_get_x26 ..) (Tactic.rf_get_x27 ..)
      (Tactic.rf_get_x29 ..)) hmu'
  -- the size's bound, the site's precondition
  · rw [shl3 (by omega), show (8#64 : Word).toNat = 8 from rfl]; omega
  -- 219: `allocate_first_fit`'s `Err`, `halt`
  · intro fr st' r' m' h10 hacc
    by_cases hdn : decodeInput V.words = none
    · exact hO.stop_input hdn h10 hacc
    refine hO.stop_heap ?_ h10 hacc
    have hn := AffErr.of_eq hret4_16 (w := V.sp + 240#64)
      (by rw [hO.sl_toNat (by decide), hO.sl_toNat (by decide)]) hc
    have hnr := galloc_none_not_room hA.1 hτ (by decide) hn
    rw [shl3 (by omega)] at hnr
    have hns0 : V.words[pos + 1].toNat ≠ 0 := fun h' => hc_4 (BitVec.eq_of_toNat_eq h')
    have hb := hLF V.words h nph npa { q with paths := m } V.words[pos].toNat V.words[pos + 1].toNat _ b
      (path_next hm hl2 hT) hd.bytecode.1 hP.head hP.phase.2.2.2.2 (by simp only; omega) hdn
    change pathsSpent h nph npa q + _ ≤ _ at hb
    have hv : vecBytes V.words[pos + 1].toNat 8 = alignSize (8 * V.words[pos + 1].toNat) := by
      simp [vecBytes, hns0]
    rw [hv] at hb
    exact fun hr => hnr (by unfold Room at hr ⊢; omega)
  -- 220 to 227: the leaf's buffer, on to `M3L`
  · rw [shl3 (by omega)] at hret4_16
    simp only [show (8#64 : Word).toNat = 8 from rfl, hO.sl_toNat (o := 232) (by decide)] at hret4_16
    obtain ⟨qb, g', hN⟩ := AffNew.of_ne hret4_16 (w := V.sp + 240#64) (by rw [hO.sl_toNat (by decide)]) hc
    have hm' : 4 * (V.words.length - (pos + 2)) + 2 < N := by omega
    exact ok217 hO (ih _ hm').2.2.1 hP hm hnp hheap hl2 hT hc_4 hc_3 (le_refl _) hbud hN hret4_14 hret4_17 _
      (Tactic.rf_get_x2 ..) (Tactic.rf_get_x20 ..) (Tactic.rf_get_x8 ..) (Tactic.rf_get_x9 ..)
      (Tactic.rf_get_x10 ..) (Tactic.rf_get_x11 ..) (Tactic.rf_get_x12 ..) (Tactic.rf_get_x18 ..)
      (Tactic.rf_get_x19 ..) (Tactic.rf_get_x21 ..) (Tactic.rf_get_x22 ..) (Tactic.rf_get_x23 ..)
      (Tactic.rf_get_x24 ..) (Tactic.rf_get_x26 ..) (Tactic.rf_get_x27 ..) (Tactic.rf_get_x29 ..)

/-! ## Axioms -/

/-- info: 'Rv64mc.ProofF.Main.seg202' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms seg202

end Rv64mc.ProofF.Main
