/-
  Rv64mcFaithful.ProofF.Main.P3T236

  **A path's siblings' count** (labels 236 to 285), from `X236`: the leaf index saved at `0x38`; no word left halts at
  237 (an input stop); the count `hs` read, at or above `2^58` it aborts in `capacity_overflow` (245, an input stop);
  `8 l` saved at `0x8`. No sibling stores an empty siblings' vector (266, 267) and goes on to the path's end
  (`X354`). Otherwise the inlined `allocate_first_fit` of `32 hs` bytes into `sp + 0xe8` (254); its `Err` halts at 256,
  an input stop on an input that does not decode and else a heap stop (`SibsFits`); its `Ok` raises `used`; the
  siblings checked within the words left (280, else a halt, an input stop), on to `M3S` with no sibling read.

  ## Main results

  * `emp236`: no sibling, to `X354`
  * `ok254`: the allocation's `Ok` and the check, to `M3S`
  * `seg236`: `X236` is total from 236, given the heads below its measure, `K400` and `SibsFits`
-/

import Rv64mcFaithful.ProofF.Main.P3T354

namespace Rv64mc.ProofF.Main

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
  LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile Rv64mc.MainDecode
open Rv64mc.ProofF.Main.Cut
open Rv64mc.GenF.Main (Link tmpl)
open Rv64mc.ProofF.Auto (AllocAtS AllocNew AffNew AffErr)

variable {V : Ent} {L : Link} {need : Nat}

/-- `a - l - 1` as the code computes it (`a + (l ^ -1)`). -/
theorem add_not {a l : Nat} (hl : l < a) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a + (BitVec.ofNat 64 l ^^^ 18446744073709551615#64) = BitVec.ofNat 64 (a - l - 1) := by
  have e : BitVec.ofNat 64 l ^^^ 18446744073709551615#64 = ~~~(BitVec.ofNat 64 l) := by
    rw [show (18446744073709551615#64) = BitVec.allOnes 64 from rfl, BitVec.xor_allOnes]
  apply BitVec.eq_of_toNat_eq
  rw [e, BitVec.toNat_add, BitVec.toNat_not, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (a := l) (by omega), Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt (a := a - l - 1) (by omega)]
  omega

/-- The siblings' `32 hs` below `2^63` when the overflow test passes. -/
theorem ovf_lt5 {w : Word} (h : (BinOp.ult.eval (0#64) (w >>> 59) ||| w <<< 5 >>> 63) = 0#64) :
    (w <<< 5).toNat < 2 ^ 63 := by
  by_contra hc
  have h1 : w <<< 5 >>> 63 = 1#64 := BitVec.eq_of_toNat_eq (by
    have := (w <<< 5).isLt
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by decide : 1 < 2 ^ 64)]
    omega)
  rw [h1] at h
  have := congrArg (fun x => x.getLsbD 0) h
  simp at this

/-- The siblings' count below `2^59` when the overflow test passes. -/
theorem ovf_lt {w : Word} (h : (BinOp.ult.eval (0#64) (w >>> 59) ||| w <<< 5 >>> 63) = 0#64) :
    w.toNat < 2 ^ 59 := by
  by_contra hc
  have hx : BitVec.ult (0#64) (w >>> 59) = true := by
    rw [BitVec.ult_eq_decide]; simp only [decide_eq_true_eq]
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; simp; omega
  have := congrArg (fun x => x.getLsbD 0) h
  simp [BinOp.eval, hx] at this

/-- The siblings' count at least `2^58` when the overflow test fails. -/
theorem ovf_ge {w : Word} (h : ¬ (BinOp.ult.eval (0#64) (w >>> 59) ||| w <<< 5 >>> 63) = 0#64) : 2 ^ 58 ≤ w.toNat := by
  by_contra hc
  apply h
  have h1 : w >>> 59 = 0#64 := BitVec.eq_of_toNat_eq (by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; simp; omega)
  have h2 : w <<< 5 >>> 63 = 0#64 := BitVec.eq_of_toNat_eq (by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt (by omega)]; simp; omega)
  rw [h1, h2]; decide

/-- A word less one. -/
theorem sub1 {w : Word} (hw : 1 ≤ w.toNat) : (w + 18446744073709551615#64).toNat = w.toNat - 1 :=
  toNat_add_lit (k := 1) rfl hw

/-- `a - l - k` as words. -/
theorem subE {a l k : Nat} (h : l + k ≤ a) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a - (BitVec.ofNat 64 l + BitVec.ofNat 64 k) = BitVec.ofNat 64 (a - l - k) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := l) (by omega), Nat.mod_eq_of_lt (a := k) (by omega),
    Nat.mod_eq_of_lt (a := l + k) (by omega), Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt (a := a - l - k) (by omega)]
  omega

/-- **The siblings' check at 280** with three or more words after the count: it passes exactly when `4 hs` words
are left. -/
theorem chkA {w : Word} {a l : Nat} (hw : 1 ≤ w.toNat) (hs : l + 4 ≤ a) (ha : a < 2 ^ 32) :
    w + 18446744073709551615#64 < (BitVec.ofNat 64 (a + 2) - (BitVec.ofNat 64 l + 3#64)) >>> 2 ↔
      4 * w.toNat ≤ a - l - 1 := by
  rw [show (3#64 : Word) = BitVec.ofNat 64 3 from rfl, subE (by omega) (by omega), BitVec.lt_def, sub1 hw,
    BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

/-- **The siblings' check at 280** with fewer than three words after the count fails. -/
theorem chkB {w : Word} {a l s : Nat} (hw : 1 ≤ w.toNat) (hs : s = a - l - 1) (h3 : s < 3) (hl : l + 1 ≤ a)
    (ha : a < 2 ^ 32) :
    ¬ w + 18446744073709551615#64 < (BitVec.ofNat 64 (a + 2) - (BitVec.ofNat 64 l + BitVec.ofNat 64 s)) >>> 2 := by
  rw [subE (by omega) (by omega), BitVec.lt_def, sub1 hw,
    BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

/-- `a - l - 1` as the code computes it from `a + 2`. -/
theorem add2_not {a l : Nat} (hl : l < a) (ha : a < 2 ^ 32) :
    BitVec.ofNat 64 (a + 2) + 18446744073709551614#64 + (BitVec.ofNat 64 l ^^^ 18446744073709551615#64) =
      BitVec.ofNat 64 (a - l - 1) := by
  rw [show BitVec.ofNat 64 (a + 2) + 18446744073709551614#64 = BitVec.ofNat 64 a from BitVec.eq_of_toNat_eq (by
    rw [toNat_add_lit (k := 2) rfl (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega),
      BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega)]
  exact add_not hl (by omega)

/-- The siblings' end, `s1 - 16 + y + 24`. -/
theorem sub16 (X Y : Word) : X - 16#64 + Y + 24#64 = X + Y + 8#64 := by
  apply BitVec.eq_of_toNat_eq
  have := X.isLt; have := Y.isLt
  simp only [BitVec.toNat_add, BitVec.toNat_sub, show (16#64 : Word).toNat = 16 from rfl,
    show (24#64 : Word).toNat = 24 from rfl, show (8#64 : Word).toNat = 8 from rfl]
  omega

/-- **Two stores into the frame below `0x58`** keep the paths' common part, the leaf's buffer and the heap. -/
theorem Ok.low2 (hO : Ok V L need) {M : MachineState} {o1 o2 : Nat} {v1 v2 : Word} (h1 : o1 < 0x58) (h2 : o2 < 0x58) :
    FrameW (fun a => a = V.sp + BitVec.ofNat 64 o1 ∨ a = V.sp + BitVec.ofNat 64 o2) M
      ((M.setMem (V.sp + BitVec.ofNat 64 o1) v1).setMem (V.sp + BitVec.ofNat 64 o2) v2) ∧
    ∀ a : Word, (a = V.sp + BitVec.ofNat 64 o1 ∨ a = V.sp + BitVec.ofNat 64 o2) →
      V.sp.toNat ≤ a.toNat ∧ a.toNat < V.sp.toNat + 0x58 := by
  refine ⟨fun a ha => ?_, ?_⟩
  · simp only [not_or] at ha
    rw [MachineState.getMem_setMem_ne ha.2, MachineState.getMem_setMem_ne ha.1]
  · rintro a (rfl | rfl) <;> rw [hO.sl_toNat (by omega)] <;> omega

/-- **No sibling** (labels 266 to 271 with `hs = 0`): the empty siblings' vector (capacity `0`, pointer `1`), the
reader past the count; at `X354` with the path read. -/
theorem emp236 (hO : Ok V L need) {h : Head} {b : Model.BytecodeRust} {bbs bst bop bpa bl lv : List Hole}
    {nph npa : Nat} {q : Loop} {idx : Nat} {leaf : List K} {r : Reg → Word} {M : MachineState} {pos : Nat}
    (hX : X236 V.env V.words V.R0 V.m0 lv r M h b bbs bst bop bpa bl nph npa q idx leaf)
    (hl : pos + leaf.length < V.words.length)
    (hT : Tracks V.words (.sibCount q idx leaf) (V.words.drop (pos + leaf.length)))
    (hw0 : V.words[pos + leaf.length] = 0#64)
    (r' : Reg → Word) (h2' : r' .x2 = V.sp) (h20' : r' .x20 = allocW V.env) (h8' : r' .x8 = r .x8)
    (h10' : r' .x10 = 1#64) (h11' : r' .x11 = 0#64) (h18' : r' .x18 = BitVec.ofNat 64 leaf.length)
    (h21' : r' .x21 = r .x21)
    (h23' : r' .x23 = inputBase + BitVec.ofNat 64 (8 * pos) + BitVec.ofNat 64 (8 * leaf.length) + 8#64)
    (h24' : r' .x24 = r .x24) (h25' : r' .x25 = 0#64)
    (h26' : r' .x26 =
      BitVec.ofNat 64 (V.words.length - pos) + (BitVec.ofNat 64 leaf.length ^^^ 18446744073709551615#64))
    (h27' : r' .x27 = r .x27) (h29' : r' .x29 = r .x29) :
    X354 V.env V.words V.R0 V.m0 lv r' ((M.setMem (V.sp + 56#64) (BitVec.ofNat 64 idx)).setMem (V.sp + 8#64)
      (BitVec.ofNat 64 (8 * leaf.length))) h b bbs bst bop bpa bl [] nph npa q idx leaf [] := by
  obtain ⟨hP, ⟨e40, hix, -, h18, -⟩, hlf, h27, -, hheap⟩ := hX
  have hfr := hP.hd.fr
  have hlen : V.words.length < 2 ^ 24 := hfr.len
  obtain ⟨hf, hW⟩ := hO.low2 (M := M) (o1 := 56) (o2 := 8) (v1 := BitVec.ofNat 64 idx)
    (v2 := BitVec.ofNat 64 (8 * leaf.length)) (by decide) (by decide)
  have hH : ∀ x ∈ bbs ++ bst ++ bop ++ bpa ++ bl, InHeapB V.env x := hheap.heap
  have hnb : ∀ a, (a = V.sp + BitVec.ofNat 64 56 ∨ a = V.sp + BitVec.ofNat 64 8) →
      ∀ x ∈ bbs ++ bst ++ bop ++ bpa ++ bl, ¬ x.Mem a.toNat := fun a ha x hx =>
    hO.low_heap (hH x hx) (hW a ha).1
  have hsl : ∀ o, o < 0x1a0 → o ≠ 0x38 → o ≠ 0x8 →
      ((M.setMem (V.sp + 56#64) (BitVec.ofNat 64 idx)).setMem (V.sp + 8#64)
        (BitVec.ofNat 64 (8 * leaf.length))).getMem (sl V.R0 o) = M.getMem (sl V.R0 o) := fun o ho h1 h2 =>
    hf _ fun hs => by
      rcases hs with e' | e' <;> exact absurd (congrArg BitVec.toNat e') (by
        rw [hO.sl_toNat ho, hO.sl_toNat (by decide)]; omega)
  have hl64 : V.words.length - pos < 2 ^ 64 := by omega
  have hT2 := (hT.next (s' := .sib q idx leaf 0 []) (r' := V.words.drop (pos + leaf.length + 1))
    (by rw [drop_cons hl, hw0]; rfl)).next (s' := .path (q.push idx leaf []))
    (r' := V.words.drop (pos + leaf.length + 1))
    (by rfl)
  have hWk : ∀ a, (a = V.sp + BitVec.ofNat 64 56 ∨ a = V.sp + BitVec.ofNat 64 8) → MW V a ∧
      ¬ (V.sp.toNat + 0x58 ≤ a.toNat ∧ a.toNat < V.sp.toNat + 0xb8) ∧
      ∀ x ∈ bbs ++ bst ++ bop ++ bpa, ¬ x.Mem a.toNat := fun a ha => by
    have := hW a ha
    have := hO.frn
    have hw := hO.win
    unfold WinFacts at hw
    exact ⟨by unfold MW; omega, by omega, fun x hx => hnb a ha x (List.mem_append_left _ hx)⟩
  have hsl' : ∀ o, (o = 0x10 ∨ o = 0x18 ∨ o = 0x20 ∨ o = 0x28 ∨ o = 0x30 ∨ o = 0x48 ∨ o = 0x50) →
      ((M.setMem (V.sp + 56#64) (BitVec.ofNat 64 idx)).setMem (V.sp + 8#64)
        (BitVec.ofNat 64 (8 * leaf.length))).getMem (sl V.R0 o) = M.getMem (sl V.R0 o) := fun o ho => by
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact hsl _ (by decide) (by decide) (by decide)
  refine ⟨Pq.keep hO hP (fun x hx => hH x (List.mem_append_left _ hx))
      (hheap.nodup.sublist (List.sublist_append_left _ _)) hf
      hWk hsl' (by simp only [code_setMem']) (h2'.trans hfr.sp.symm) (h20'.trans hfr.alloc.symm) h8' h21' h24',
    ⟨(hsl 0x40 (by decide) (by decide) (by decide)).trans e40, hix, ?_⟩, ⟨h18'.trans h18.symm ▸ h18', ?_⟩,
    ⟨by rw [h25']; rfl, by rw [h11', h25'], .inl ⟨rfl, h10', rfl⟩⟩, h27'.trans h27,
    ⟨pos + leaf.length + 1, ?_, ?_, by omega, hT2⟩, ?_⟩
  · rw [show sl V.R0 0x38 = V.sp + 56#64 from rfl, MachineState.getMem_setMem_ne (fun e => by
      have := congrArg BitVec.toNat e; rw [hO.sl_toNat (o := 56) (by decide), hO.sl_toNat (o := 8) (by decide)] at this
      omega)]
    exact MachineState.getMem_setMem_eq
  · rw [h29']
    exact LeafAt.keepW hlf (fun x hx => (hH x (by simp [hx])).2.2) (hheap.nodup.sublist (List.sublist_append_right _ _))
      hf fun a ha x hx => hnb a ha x (by simp [hx])
  · rw [h23', inputAddr_add, show (8#64 : Word) = BitVec.ofNat 64 (8 * 1) from rfl, inputAddr_add]
  · rw [h26', add_not (by omega) hl64]
    congr 1; omega
  · simpa [vecBytes] using Rv64mc.ProofF.Main.HeapM.keep hheap hf fun a ha => by
      have := hW a ha
      exact ⟨(hO.low_keep ⟨this.1, by omega⟩).1, .inl (hO.low_keep ⟨this.1, by omega⟩).2⟩

/-- `32 w` as the code computes it, for `w` below `2^59`. -/
theorem shl32 {w : Word} (h : w.toNat < 2 ^ 59) : (w <<< 5).toNat = 32 * w.toNat := by
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega

/-- **The allocation's `Ok` and the check** (labels 257 to 285): `used` raised by the block's size, the siblings'
end in the input in `a3`; on to `M3S` with no sibling read, at a lower measure. -/
theorem ok254 (hO : Ok V L need) {N' : Nat} (h286 : K286b V N') {h : Head} {b : Model.BytecodeRust}
    {bbs bst bop bpa bl lv : List Hole} {nph npa : Nat} {q : Loop} {idx : Nat} {leaf : List K} {r : Reg → Word}
    {M m4 : MachineState} {pos : Nat} {w : Word} {g g' : LHeap} {τc qb : Nat}
    (hX : X236 V.env V.words V.R0 V.m0 lv r M h b bbs bst bop bpa bl nph npa q idx leaf)
    (hl : pos + leaf.length < V.words.length)
    (hT : Tracks V.words (.sibCount q idx leaf) (V.words.drop (pos + leaf.length)))
    (hw : V.words[pos + leaf.length] = w) (hw0 : w ≠ 0#64) (hw59 : w.toNat < 2 ^ 59)
    (h4 : 4 * w.toNat ≤ V.words.length - (pos + leaf.length + 1))
    (hN' : 4 * (V.words.length - (pos + leaf.length + 1)) + 2 ≤ N')
    (hτb : τc ≤ V.env.alloc.bottom + (pathsSpent h nph npa q + vecBytes leaf.length 8))
    (hN : AffNew V.env g lv τc (32 * w.toNat) 1 qb g' (V.sp.toNat + 232) (allocW V.env) m4)
    (hf : ∀ a, ¬(StepW V.env lv V.sp a ∨ a = V.sp + 232#64 ∨ a = V.sp + 232#64 + 8 ∨ a = V.sp + 232#64 + 16) →
      m4.getMem a = ((M.setMem (V.sp + 56#64) (BitVec.ofNat 64 idx)).setMem (V.sp + 8#64)
        (BitVec.ofNat 64 (8 * leaf.length))).getMem a)
    (hcode : m4.code = ((M.setMem (V.sp + 56#64) (BitVec.ofNat 64 idx)).setMem (V.sp + 8#64)
        (BitVec.ofNat 64 (8 * leaf.length))).code)
    (r' : Reg → Word) (h2' : r' .x2 = V.sp) (h20' : r' .x20 = allocW V.env) (h8' : r' .x8 = r .x8)
    (h10' : r' .x10 = m4.getMem (V.sp + 232#64)) (h11' : r' .x11 = w)
    (h12' : r' .x12 = m4.getMem (V.sp + 232#64) + 16#64)
    (h13' : r' .x13 = inputBase + BitVec.ofNat 64 (8 * pos) - 16#64 + (w <<< 5 + m4.getMem (V.sp + 8#64)) + 24#64)
    (h18' : r' .x18 = BitVec.ofNat 64 leaf.length) (h21' : r' .x21 = r .x21)
    (h23' : r' .x23 = inputBase + BitVec.ofNat 64 (8 * pos) + BitVec.ofNat 64 (8 * leaf.length) + 8#64)
    (h24' : r' .x24 = r .x24) (h25' : r' .x25 = w)
    (h26' : r' .x26 = BitVec.ofNat 64 (V.words.length - pos + 2) + 18446744073709551614#64 +
      (BitVec.ofNat 64 leaf.length ^^^ 18446744073709551615#64))
    (h27' : r' .x27 = BitVec.ofNat 64 npa) (h29' : r' .x29 = r .x29) :
    At V 572 r' (m4.setMem (allocW V.env) (m4.getMem (allocW V.env) + m4.getMem (V.sp + 248#64))) := by
  obtain ⟨hP, ⟨e40, hix, -, h18, -⟩, hlf, -, -, hheap⟩ := hX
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
  have hsz := le_alignSize (32 * w.toNat)
  have hw0' : w.toNat ≠ 0 := fun h => hw0 (BitVec.eq_of_toNat_eq h)
  set blk : Hole := ⟨qb, alignSize (32 * w.toNat)⟩ with hblk
  set M1 := (M.setMem (V.sp + 56#64) (BitVec.ofNat 64 idx)).setMem (V.sp + 8#64)
    (BitVec.ofNat 64 (8 * leaf.length)) with hM1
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
  have hM1s : ∀ o, o < 0x1a0 → o ≠ 0x38 → o ≠ 0x8 → M1.getMem (sl V.R0 o) = M.getMem (sl V.R0 o) :=
    fun o ho h1 h2 => by
      rw [hM1, MachineState.getMem_setMem_ne (hO.sl_ne (o' := 8) ho (by decide) h2),
        MachineState.getMem_setMem_ne (hO.sl_ne (o' := 56) ho (by decide) h1)]
  have h8l : m4.getMem (V.sp + 8#64) = BitVec.ofNat 64 (8 * leaf.length) := by
    rw [hm4 _ (by rw [e 8 (by decide)]; omega) (by rw [e 8 (by decide)]; omega), hM1]
    exact MachineState.getMem_setMem_eq
  have hW3 : ∀ a, ¬(StepW V.env lv V.sp a ∨ (V.sp.toNat ≤ a.toNat ∧ a.toNat < V.sp.toNat + 0x58) ∨
      (V.sp.toNat + 0xb8 ≤ a.toNat ∧ a.toNat < V.sp.toNat + 0x138) ∨ a = allocW V.env) →
      M3.getMem a = M.getMem a := by
    intro a ha
    have hl : ∀ o, o < 0x58 → a ≠ V.sp + BitVec.ofNat 64 o := fun o ho he =>
      ha (.inr (.inl ⟨by rw [he, e o (by omega)]; omega, by rw [he, e o (by omega)]; omega⟩))
    rw [hM3, MachineState.getMem_setMem_ne fun h => ha (.inr (.inr (.inr h))), hf a fun hh => by
        rcases hh with hh | rfl | rfl | rfl
        · exact ha (.inl hh)
        · exact ha (.inr (.inr (.inl ⟨by omega, by omega⟩)))
        · exact ha (.inr (.inr (.inl ⟨by omega, by omega⟩)))
        · exact ha (.inr (.inr (.inl ⟨by omega, by omega⟩))),
      hM1, MachineState.getMem_setMem_ne (hl 8 (by decide)), MachineState.getMem_setMem_ne (hl 56 (by decide))]
  have hlvs : ∀ x ∈ bbs ++ bst ++ bop ++ bpa ++ bl, x ∈ lv := fun x hx => hheap.perm.mem_iff.2 hx
  have hsW := fun {a : Word} ha => hO.siteW (lv := lv) hlvs hheap.heap (a := a) ha
  have hcode3 : M3.code = M.code := by
    simp only [hM3, MachineState.code_setMem]; rw [hcode]; simp only [hM1, MachineState.code_setMem]
  have hheap1 := heapM_alloc hheap hτb hNw
  have hl64 : V.words.length - pos + 2 < 2 ^ 64 := by omega
  have hp1 : pos + leaf.length + 1 ≤ V.words.length := hl
  have hx23 : inputBase + BitVec.ofNat 64 (8 * pos) + BitVec.ofNat 64 (8 * leaf.length) + 8#64 =
      inputBase + BitVec.ofNat 64 (8 * (pos + leaf.length + 1)) := by
    rw [inputAddr_add, show (8#64 : Word) = BitVec.ofNat 64 (8 * 1) from rfl, inputAddr_add]
  have h5 : w <<< 5 = BitVec.ofNat 64 (32 * w.toNat) := BitVec.eq_of_toNat_eq (by
    rw [shl32 hw59, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
  have hTs := hT.next (s' := .sib q idx leaf w.toNat []) (r' := V.words.drop (pos + leaf.length + 1))
    (by rw [drop_cons hl, hw]; rfl)
  refine h286 h b bbs bst bop bpa bl [blk] nph npa q idx leaf w.toNat [] (blk :: lv) r' M3
    ⟨⟨Pq.keep hO hP (fun x hx => hheap.heap x (List.mem_append_left _ hx))
      (hheap.nodup.sublist (List.sublist_append_left _ _)) hW3
      (fun a ha => ⟨(hsW ha).1, (hsW ha).2.1, fun x hx => (hsW ha).2.2 x (List.mem_append_left _ hx)⟩)
      (fun o ho => by
        rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          exact (hlow _ (by decide)).trans (hM1s _ (by decide) (by decide) (by decide)))
      hcode3 (h2'.trans hfr.sp.symm) (h20'.trans hfr.alloc.symm) h8' h21' h24',
      ⟨(hlow 0x40 (by decide)).trans ((hM1s _ (by decide) (by decide) (by decide)).trans e40), hix, ?_, ?_⟩,
      ⟨h18', ?_⟩, ⟨by simp; omega, h25'.trans (by simp), h11'.trans h25'.symm, ?_, ?_⟩, h27',
      ⟨pos + leaf.length + 1, ⟨h23'.trans hx23, rfl, hp1, by simpa using hTs⟩, ?_, ?_, by simpa using h4⟩,
      ?_⟩, ?_⟩
  · rw [hlow 0x38 (by decide), hM1, MachineState.getMem_setMem_ne (hO.sl_ne (by decide) (by decide) (by decide))]
    exact MachineState.getMem_setMem_eq
  · rw [hlow 0x8 (by decide), hM1]; exact MachineState.getMem_setMem_eq
  · rw [h29']
    exact LeafAt.keepW hlf (fun x hx => (hheap.heap x (by simp [hx])).2.2)
      (hheap.nodup.sublist (List.sublist_append_right _ _)) hW3 fun a ha x hx => (hsW ha).2.2 x (by simp [hx])
  · rw [h10']
    have hn64 : w.toNat < 2 ^ 64 := w.isLt
    refine ⟨[blk], [], by simp, hn64, ?_, .inr ⟨by simp [GenF.Layouts.Digest.byteSize]; omega, blk, rfl, ?_, ?_⟩,
      fun h => absurd h hw0', rfl, fun k hk => absurd hk (by simp), by simp⟩
    · rw [hptr]; simp only [GenF.Layouts.Digest.byteSize]; omega
    · rw [hptr]
    · simp [GenF.Layouts.Digest.byteSize, hblk]
  · rw [h12', h10']; simp
  · rw [h13', h23', h5, h8l, sub16]
    simp only [List.length_nil, Nat.sub_zero]
    ac_rfl
  · rw [h26', add2_not (by omega) (by omega)]
    congr 1; omega
  · have hv : vecBytes w.toNat 32 = alignSize (32 * w.toNat) := by simp [vecBytes, hw0']
    rw [hv, show bbs ++ bst ++ bop ++ bpa ++ bl ++ [blk] = bbs ++ bst ++ bop ++ bpa ++ bl ++ [blk] from rfl]
    exact Rv64mc.ProofF.Main.HeapM.keep hheap1 (W := fun a => False) (fun a _ => by rw [hM3]) fun a ha => ha.elim
  · rw [h23', hx23]
    exact fun p hp he => le_trans (muLe_of hlen hp1 p hp he) hN'

/-- A count below `2^59` whose `32` multiple is `0` is `0`. -/
theorem shl5_zero {w : Word} (h2 : (BinOp.ult.eval (0#64) (w >>> 59) ||| w <<< 5 >>> 63) = 0#64) (h3 : w <<< 5 = 0#64)
    (h4 : ¬ w = 0#64) : False := by
  have := shl32 (ovf_lt h2)
  rw [h3] at this
  exact h4 (BitVec.eq_of_toNat_eq (by simp at this ⊢; omega))

/-- The siblings' count read: the reader at the siblings. -/
theorem sib236 {words : List Word} {q : Loop} {idx pos : Nat} {leaf : List K}
    (hT : Tracks words (.sibCount q idx leaf) (words.drop (pos + leaf.length)))
    (hl : pos + leaf.length < words.length) :
    Tracks words (.sib q idx leaf words[pos + leaf.length].toNat []) (words.drop (pos + leaf.length + 1)) :=
  hT.next (by rw [drop_cons hl]; rfl)

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
set_option rv_sym.heap true in
/-- **Labels 236 to 285** from `X236` at measure `N`: the halts at 237, 256 and after the check at 280, the capacity
abort, no sibling to `X354`, else the siblings' vector allocated and on to `M3S`. -/
theorem seg236 (hO : Ok V L need) (hSF : SibsFits) (h400 : K400 V) (N : Nat) (ih : ∀ m < N, HeadsB V m) {h : Head}
    {b : Model.BytecodeRust} {bbs bst bop bpa bl lv : List Hole} {nph npa : Nat} {q : Loop} {idx : Nat}
    {leaf : List K} {r : Reg → Word} {M : MachineState}
    (hX : X236 V.env V.words V.R0 V.m0 lv r M h b bbs bst bop bpa bl nph npa q idx leaf)
    (hmu : MuLe V (r .x19 + BitVec.ofNat 64 (8 * leaf.length)) 0 N) : At V 472 r M := by
  obtain ⟨⟨hd, hq, -, ⟨-, -, -, -, hph5⟩, -, -, -⟩, ⟨-, hix, h23, h18, h26⟩, -, h27, ⟨pos, h19, hpl, hT, h9e, h22, h13⟩,
    hheap⟩ := id hX
  have hfr := hd.fr
  have h2 : r .x2 = V.sp := hfr.sp
  have h20 := hfr.alloc
  have hp := hO.fx.hp
  have hL := hO.fx.hL
  have hH := hO.callees.halt
  have hCO := hO.callees.capOvf
  have hae := hO.fx.hae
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
  have h9 : r .x9 = inputBase + BitVec.ofNat 64 (8 * pos) - 16#64 := by
    rw [← h19, ← h9e]; exact (BitVec.add_sub_cancel _ _).symm
  have hmu0 : 4 * (V.words.length - (pos + leaf.length)) ≤ N :=
    hmu (pos + leaf.length) hpl (by rw [h19, inputAddr_add])
  have hR := And.intro h2 (And.intro h20 (And.intro h23 (And.intro h18 (And.intro h26 (And.intro h13
    (And.intro h19 (And.intro h9 (And.intro h22 h27))))))))
  have hWs : WindowsH V.env V.top M := hO.fx.win.after hfr.code
  unfold At
  rv_introT hR
  rv_symTH hp stop [572, 708] with [hL] using [ha, hH, hCO]
  all_goals first
    | exact hfr.static
    | (refine EnvH.static_setMem_stack (EnvH.static_setMem_stack hfr.static ?_) ?_ <;>
        rw [hO.sl_toNat (by decide)] <;> omega)
    | (refine EnvH.static_setMem_stack hfr.static ?_; rw [hO.sl_toNat (by decide)]; omega)
    | skip
  -- 237: no word left after the leaf
  all_goals first
    | (intro fr st' r' m' h10 hacc
       have h0 : V.words.length - pos = leaf.length := ofNat_inj (by omega) (by omega)
         ‹BitVec.ofNat 64 (V.words.length - pos) = BitVec.ofNat 64 leaf.length›
       rw [List.drop_eq_nil_of_le (by omega)] at hT
       exact hO.stop_abort hT rfl h10 hacc)
    | skip
  all_goals first
    | (with_reducible show RiscvZkvm.Rv64.noCodeAt _ _ _ = true
       refine WindowsH.noCodeAt_of_code hWs (by
         first | simp only [code_setMem'] | (rw [hret4_17]; simp only [code_setMem']))
         ?_ (by decide)
       rw [inWindow_iff]
       first | (rw [hO.sl_toNat (by decide)]; omega) | (rw [eA]; omega))
    | (with_reducible show WindowsH _ _ _
       exact (hWs.callee (by omega)).after (by
         first | simp only [code_setMem'] | (rw [hret4_17]; simp only [code_setMem'])))
    | skip
  all_goals try
    have hl : pos + leaf.length < V.words.length := by
      by_contra hn
      apply ‹¬BitVec.ofNat 64 (V.words.length - pos) = BitVec.ofNat 64 leaf.length›
      congr 1; omega
    obtain ⟨hm0, eI0, hwin0⟩ := hO.input hfr hl
    have eI : (M.setMem (V.sp + 56#64) (BitVec.ofNat 64 idx)).getMem
        (inputBase + BitVec.ofNat 64 (8 * pos) + BitVec.ofNat 64 (8 * leaf.length)) =
        V.words[pos + leaf.length] := by
      rw [inputAddr_add, MachineState.getMem_setMem_ne (fun e => by
        have := congrArg BitVec.toNat e; rw [eI0, hO.sl_toNat (o := 56) (by decide)] at this; omega), hm0]
    simp only [eI] at *
  all_goals first
    | (rw [inputAddr_add]; exact hwin0)
    | (rw [inputAddr_add, eI0]; omega)
    | skip
  -- 282: the count above the bound, `capacity_overflow`
  · have hge := ovf_ge hc
    rv_symTH hp stop [] with [hL] using [hCO]
    all_goals first
      | (refine EnvH.static_setMem_stack hfr.static ?_; rw [hO.sl_toNat (by decide)]; omega)
      | (with_reducible show WindowsH _ _ _
         exact (hWs.callee (by omega)).after (by simp only [code_setMem']))
      | skip
    intro fr st' r' m' h10 hacc
    refine hO.stop_input ?_ h10 hacc
    by_contra hne
    have := Tracks.sib_le (sib236 hT hl) hne
    simp only [List.length_drop] at this
    omega
  -- 708: no sibling
  · have e23 : inputBase + BitVec.ofNat 64 (8 * pos) + BitVec.ofNat 64 (8 * leaf.length) + 8#64 =
        inputBase + BitVec.ofNat 64 (8 * (pos + leaf.length + 1)) := by
      rw [inputAddr_add, show (8#64 : Word) = BitVec.ofNat 64 (8 * 1) from rfl, inputAddr_add]
    exact seg354 hO h400 N ih (emp236 hO hX hl hT hc _ (Tactic.rf_get_x2 ..) (Tactic.rf_get_x20 ..)
      (Tactic.rf_get_x8 ..) (Tactic.rf_get_x10 ..) (Tactic.rf_get_x11 ..) (Tactic.rf_get_x18 ..)
      (Tactic.rf_get_x21 ..) (Tactic.rf_get_x23 ..) (Tactic.rf_get_x24 ..) ((Tactic.rf_get_x25 ..).trans hc)
      (Tactic.rf_get_x26 ..) ((Tactic.rf_get_x27 ..).trans h27.symm) (Tactic.rf_get_x29 ..))
      (fun p hp he => le_trans (muLe_of hlen (k := 2) (show pos + leaf.length + 1 ≤ _ by omega) p hp
        (e23.symm.trans he)) (by omega))
  -- a zero size from a nonzero count: none
  · exact (shl5_zero hc_2 hc_3 hc_4).elim
  · exact (shl5_zero hc_2 hc_3 hc_4).elim
  · exact (shl5_zero hc_2 hc_3 hc_4).elim
  · exact (shl5_zero hc_2 hc_3 hc_4).elim
  -- the size's bound, the site's precondition
  · have := ovf_lt5 hc_2
    simp only [show (1#64 : Word).toNat = 1 from rfl]; omega
  -- 256: `allocate_first_fit`'s `Err`, `halt`
  · intro fr st' r' m' h10 hacc
    by_cases hdn : decodeInput V.words = none
    · exact hO.stop_input hdn h10 hacc
    refine hO.stop_heap ?_ h10 hacc
    have hw59 := ovf_lt hc_2
    have hn := AffErr.of_eq hret4_16 (w := V.sp + 240#64)
      (by rw [hO.sl_toNat (by decide), hO.sl_toNat (by decide)]) hc
    have hnr := galloc_none_not_room hA.1 hτ (by decide) hn
    rw [shl32 hw59] at hnr
    have hns0 : V.words[pos + leaf.length].toNat ≠ 0 := fun h' =>
      hc_3 (by rw [show V.words[pos + leaf.length] = 0#64 from BitVec.eq_of_toNat_eq h', BitVec.zero_shiftLeft])
    have hb := hSF V.words h nph npa q idx leaf V.words[pos + leaf.length].toNat [] _ b
      (by rw [List.length_nil, Nat.sub_zero]; exact sib236 hT hl) hd.bytecode.1 hq hph5 hix (by simp) hdn
    have hv : vecBytes V.words[pos + leaf.length].toNat 32 = alignSize (32 * V.words[pos + leaf.length].toNat) := by
      simp [vecBytes, hns0]
    rw [hv] at hb
    exact fun hr => hnr (by unfold Room at hr ⊢; omega)
  -- a zero count after a nonzero size: none
  · exact (hc_3 (by rw [hc, BitVec.zero_shiftLeft])).elim
  -- fewer than three words left: the count's check fails, `halt`
  · intro fr st' r' m' h10 hacc
    refine hO.stop_input ?_ h10 hacc
    by_contra hne
    have := Tracks.sib_le (sib236 hT hl) hne
    simp only [List.length_drop] at this
    rw [add2_not (by omega) (by omega), BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hc_6
    have : 1 ≤ V.words[pos + leaf.length].toNat := Nat.pos_of_ne_zero fun h' =>
      hc_5 (BitVec.eq_of_toNat_eq h')
    simp only [show (3#64 : Word).toNat = 3 from rfl] at hc_6
    omega
  · rw [add2_not (by omega) (by omega)] at hc hc_6
    rw [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hc_6
    simp only [show (3#64 : Word).toNat = 3 from rfl] at hc_6
    exact (chkB (Nat.pos_of_ne_zero fun h' => hc_5 (BitVec.eq_of_toNat_eq h')) rfl hc_6 (by omega)
      (by omega) hc).elim
  -- at least three words left, too few for the siblings: `halt`
  · intro fr st' r' m' h10 hacc
    refine hO.stop_input ?_ h10 hacc
    by_contra hne
    have := Tracks.sib_le (sib236 hT hl) hne
    simp only [List.length_drop] at this
    rw [add2_not (by omega) (by omega), BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hc_6
    have h1 : 1 ≤ V.words[pos + leaf.length].toNat := Nat.pos_of_ne_zero fun h' =>
      hc_5 (BitVec.eq_of_toNat_eq h')
    exact absurd ((chkA h1 (by omega) (by omega)).2 (by omega)) (BitVec.not_lt.2 hc)
  -- 257 to 285: the siblings' vector allocated, on to `K286`
  · have hw59 := ovf_lt hc_2
    rw [add2_not (by omega) (by omega), BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hc_6
    have h6 : 3 ≤ V.words.length - pos - leaf.length - 1 := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hc_6; exact hc_6
    have h1 : 1 ≤ (V.words[pos + leaf.length]'hl).toNat := Nat.pos_of_ne_zero fun h' =>
      hc_5 (BitVec.eq_of_toNat_eq h')
    have h4 := (chkA h1 (by omega) (by omega)).1 hc
    simp only [shl32 hw59, show (1#64 : Word).toNat = 1 from rfl, hO.sl_toNat (o := 232) (by decide)] at hret4_16
    obtain ⟨qb, g', hN⟩ := AffNew.of_ne hret4_16 (w := V.sp + 240#64) (by rw [hO.sl_toNat (by decide)]) hc_4
    have hm : 4 * (V.words.length - (pos + leaf.length + 1)) + 2 < N := by omega
    exact ok254 hO (ih _ hm).2.2.2 hX hl hT rfl hc_5 hw59 (by omega) (le_refl _) hbud hN hret4_14 hret4_17 _
      (Tactic.rf_get_x2 ..) (Tactic.rf_get_x20 ..) (Tactic.rf_get_x8 ..) (Tactic.rf_get_x10 ..)
      (Tactic.rf_get_x11 ..) (Tactic.rf_get_x12 ..) (Tactic.rf_get_x13 ..) (Tactic.rf_get_x18 ..)
      (Tactic.rf_get_x21 ..) (Tactic.rf_get_x23 ..) (Tactic.rf_get_x24 ..) (Tactic.rf_get_x25 ..)
      (Tactic.rf_get_x26 ..) (Tactic.rf_get_x27 ..) (Tactic.rf_get_x29 ..)

/-! ## Axioms -/

/-- info: 'Rv64mc.ProofF.Main.seg236' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms seg236

end Rv64mc.ProofF.Main
