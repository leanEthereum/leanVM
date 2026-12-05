/-
  Rv64mcFaithful.ProofF.Main.P3Sibs

  **A path's siblings read** (labels 286 to 353), from `M3S`: four input words read and stored byte by byte as the
  next digest of the siblings' buffer; back to 286 with one sibling more, or with the last sibling read on to the
  path's end (`X354`). Each iteration reads four words, so it lowers the measure.

  ## Main results

  * `setByte8`: eight byte stores filling a doubleword are the store of the doubleword
  * `core286`: the four stores, what they keep, the siblings' buffer grown by the digest
  * `next286`, `fin286`: back to `M3S` with one sibling more, or on to `X354` with the last
  * `seg286`: `K286b` from the heads below its measure and `K400`
-/

import Rv64mcFaithful.ProofF.Main.P3Leaf

namespace Rv64mc.ProofF.Main

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
  LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile Rv64mc.MainDecode
open Rv64mc.ProofF.Main.Cut
open Rv64mc.GenF.Main (Link tmpl)

variable {V : Ent} {L : Link} {need : Nat}

/-! ## Byte stores -/

theorem setMem_setMem' {M : MachineState} {A x y : Word} : (M.setMem A x).setMem A y = M.setMem A y := by
  cases M
  simp only [MachineState.setMem, MachineState.mk.injEq, and_true, true_and]
  funext a'
  split <;> rfl

/-- A byte store as the store of its doubleword. -/
theorem setByte_at {M : MachineState} {a A : Word} {i : Nat} {v : BitVec 8} (hA : A.toNat % 8 = 0)
    (ha : a.toNat = A.toNat + i) (hi : i < 8) :
    M.setByte a v = M.setMem A (replaceByte (M.getMem A) i v) := by
  have e1 : alignToDword a = A := BitVec.eq_of_toNat_eq (by rw [toNat_alignToDword, ha]; omega)
  have e2 : byteOffset a = i := by rw [byteOffset_eq_toNat_mod, ha]; omega
  simp only [MachineState.setByte, e1, e2]

theorem byte_same {w : Word} {k : Nat} {b : BitVec 8} (hk : k < 8) : extractByte (replaceByte w k b) k = b :=
  extractByte_replaceByte_same w ⟨k, hk⟩ b

/-- **Eight byte stores filling a doubleword** with the bytes of `w`, in the order the siblings' loop stores them, are
the store of `w`. -/
theorem setByte8 {M : MachineState} {A w a0 a1 a2 a3 a4 a5 a6 a7 : Word} (hA : A.toNat % 8 = 0)
    (e0 : a0.toNat = A.toNat + 0) (e1 : a1.toNat = A.toNat + 1) (e2 : a2.toNat = A.toNat + 2)
    (e3 : a3.toNat = A.toNat + 3) (e4 : a4.toNat = A.toNat + 4) (e5 : a5.toNat = A.toNat + 5)
    (e6 : a6.toNat = A.toNat + 6) (e7 : a7.toNat = A.toNat + 7) :
    ((((((((M.setByte a4 (BitVec.truncate 8 (w >>> 32))).setByte a5 (BitVec.truncate 8 (w >>> 40))).setByte a6
      (BitVec.truncate 8 (w >>> 48))).setByte a7 (BitVec.truncate 8 (w >>> 56))).setByte a0
      (BitVec.truncate 8 w)).setByte a1 (BitVec.truncate 8 (w >>> 8))).setByte a2
      (BitVec.truncate 8 (w >>> 16))).setByte a3 (BitVec.truncate 8 (w >>> 24))) = M.setMem A w := by
  simp only [setByte_at hA e0 (by decide), setByte_at hA e1 (by decide), setByte_at hA e2 (by decide),
    setByte_at hA e3 (by decide), setByte_at hA e4 (by decide), setByte_at hA e5 (by decide),
    setByte_at hA e6 (by decide), setByte_at hA e7 (by decide), MachineState.getMem_setMem_eq, setMem_setMem']
  congr 1
  apply eq_of_forall_extractByte
  intro j hj
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp (disch := decide) only [extractByte_replaceByte_diff, byte_same] <;> simp [extractByte]

/-- A word plus a literal below it. -/
theorem toNat_sub_lit {t c : Word} {k : Nat} (hc : c.toNat + k = 2 ^ 64) (hk : k ≤ t.toNat) :
    (t + c).toNat = t.toNat - k := toNat_add_lit hc hk

/-- **The siblings' loop's 32 byte stores** around `a2` (the digest at `a2 - 16`): the four words stored. -/
theorem chain286 {M : MachineState} {A w0 w1 w2 w3 : Word} (hA : A.toNat % 8 = 0) (h16 : 16 ≤ A.toNat)
    (hn : A.toNat + 16 < 2 ^ 64) :
    (((((((((((((((((((((((((((((((M.setByte (A + 18446744073709551604#64) (BitVec.truncate 8 (w0 >>> 32))).setByte
      (A + 18446744073709551605#64) (BitVec.truncate 8 (w0 >>> 40))).setByte (A + 18446744073709551606#64)
      (BitVec.truncate 8 (w0 >>> 48))).setByte (A + 18446744073709551607#64) (BitVec.truncate 8 (w0 >>> 56))).setByte
      (A + 18446744073709551600#64) (BitVec.truncate 8 w0)).setByte (A + 18446744073709551601#64)
      (BitVec.truncate 8 (w0 >>> 8))).setByte (A + 18446744073709551602#64) (BitVec.truncate 8 (w0 >>> 16))).setByte
      (A + 18446744073709551603#64) (BitVec.truncate 8 (w0 >>> 24))).setByte (A + 18446744073709551612#64)
      (BitVec.truncate 8 (w1 >>> 32))).setByte (A + 18446744073709551613#64) (BitVec.truncate 8 (w1 >>> 40))).setByte
      (A + 18446744073709551614#64) (BitVec.truncate 8 (w1 >>> 48))).setByte (A + 18446744073709551615#64)
      (BitVec.truncate 8 (w1 >>> 56))).setByte (A + 18446744073709551608#64) (BitVec.truncate 8 w1)).setByte
      (A + 18446744073709551609#64) (BitVec.truncate 8 (w1 >>> 8))).setByte (A + 18446744073709551610#64)
      (BitVec.truncate 8 (w1 >>> 16))).setByte (A + 18446744073709551611#64) (BitVec.truncate 8 (w1 >>> 24))).setByte
      (A + 4#64) (BitVec.truncate 8 (w2 >>> 32))).setByte (A + 5#64) (BitVec.truncate 8 (w2 >>> 40))).setByte
      (A + 6#64) (BitVec.truncate 8 (w2 >>> 48))).setByte (A + 7#64) (BitVec.truncate 8 (w2 >>> 56))).setByte A
      (BitVec.truncate 8 w2)).setByte (A + 1#64) (BitVec.truncate 8 (w2 >>> 8))).setByte (A + 2#64)
      (BitVec.truncate 8 (w2 >>> 16))).setByte (A + 3#64) (BitVec.truncate 8 (w2 >>> 24))).setByte (A + 12#64)
      (BitVec.truncate 8 (w3 >>> 32))).setByte (A + 13#64) (BitVec.truncate 8 (w3 >>> 40))).setByte (A + 14#64)
      (BitVec.truncate 8 (w3 >>> 48))).setByte (A + 15#64) (BitVec.truncate 8 (w3 >>> 56))).setByte (A + 8#64)
      (BitVec.truncate 8 w3)).setByte (A + 9#64) (BitVec.truncate 8 (w3 >>> 8))).setByte (A + 10#64)
      (BitVec.truncate 8 (w3 >>> 16))).setByte (A + 11#64) (BitVec.truncate 8 (w3 >>> 24)) =
    (((M.setMem (A + 18446744073709551600#64) w0).setMem (A + 18446744073709551608#64) w1).setMem A w2).setMem
      (A + 8#64) w3 := by
  have em : ∀ k, 0 < k → k ≤ 16 → (A + BitVec.ofNat 64 (2 ^ 64 - k)).toNat = A.toNat - k := fun k h1 h2 =>
    toNat_add_lit (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega) (by omega)
  have ep : ∀ k, k < 16 → (A + BitVec.ofNat 64 k).toNat = A.toNat + k := fun k hk =>
    toNat_add_ofNat (by omega)
  have m16 : (A + 18446744073709551600#64).toNat = A.toNat - 16 := em 16 (by decide) (by decide)
  have m15 : (A + 18446744073709551601#64).toNat = A.toNat - 15 := em 15 (by decide) (by decide)
  have m14 : (A + 18446744073709551602#64).toNat = A.toNat - 14 := em 14 (by decide) (by decide)
  have m13 : (A + 18446744073709551603#64).toNat = A.toNat - 13 := em 13 (by decide) (by decide)
  have m12 : (A + 18446744073709551604#64).toNat = A.toNat - 12 := em 12 (by decide) (by decide)
  have m11 : (A + 18446744073709551605#64).toNat = A.toNat - 11 := em 11 (by decide) (by decide)
  have m10 : (A + 18446744073709551606#64).toNat = A.toNat - 10 := em 10 (by decide) (by decide)
  have m9 : (A + 18446744073709551607#64).toNat = A.toNat - 9 := em 9 (by decide) (by decide)
  have m8 : (A + 18446744073709551608#64).toNat = A.toNat - 8 := em 8 (by decide) (by decide)
  have m7 : (A + 18446744073709551609#64).toNat = A.toNat - 7 := em 7 (by decide) (by decide)
  have m6 : (A + 18446744073709551610#64).toNat = A.toNat - 6 := em 6 (by decide) (by decide)
  have m5 : (A + 18446744073709551611#64).toNat = A.toNat - 5 := em 5 (by decide) (by decide)
  have m4 : (A + 18446744073709551612#64).toNat = A.toNat - 4 := em 4 (by decide) (by decide)
  have m3 : (A + 18446744073709551613#64).toNat = A.toNat - 3 := em 3 (by decide) (by decide)
  have m2 : (A + 18446744073709551614#64).toNat = A.toNat - 2 := em 2 (by decide) (by decide)
  have m1 : (A + 18446744073709551615#64).toNat = A.toNat - 1 := em 1 (by decide) (by decide)
  have p1 : (A + 1#64).toNat = A.toNat + 1 := ep 1 (by decide)
  have p2 : (A + 2#64).toNat = A.toNat + 2 := ep 2 (by decide)
  have p3 : (A + 3#64).toNat = A.toNat + 3 := ep 3 (by decide)
  have p4 : (A + 4#64).toNat = A.toNat + 4 := ep 4 (by decide)
  have p5 : (A + 5#64).toNat = A.toNat + 5 := ep 5 (by decide)
  have p6 : (A + 6#64).toNat = A.toNat + 6 := ep 6 (by decide)
  have p7 : (A + 7#64).toNat = A.toNat + 7 := ep 7 (by decide)
  have p8 : (A + 8#64).toNat = A.toNat + 8 := ep 8 (by decide)
  have p9 : (A + 9#64).toNat = A.toNat + 9 := ep 9 (by decide)
  have p10 : (A + 10#64).toNat = A.toNat + 10 := ep 10 (by decide)
  have p11 : (A + 11#64).toNat = A.toNat + 11 := ep 11 (by decide)
  have p12 : (A + 12#64).toNat = A.toNat + 12 := ep 12 (by decide)
  have p13 : (A + 13#64).toNat = A.toNat + 13 := ep 13 (by decide)
  have p14 : (A + 14#64).toNat = A.toNat + 14 := ep 14 (by decide)
  have p15 : (A + 15#64).toNat = A.toNat + 15 := ep 15 (by decide)
  rw [setByte8 (A := A + 8#64) (w := w3)
    (a0 := A + 8#64) (a1 := A + 9#64) (a2 := A + 10#64) (a3 := A + 11#64)
    (a4 := A + 12#64) (a5 := A + 13#64) (a6 := A + 14#64) (a7 := A + 15#64)
    (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)
    (by omega) (by omega)]
  rw [setByte8 (A := A) (w := w2)
    (a0 := A) (a1 := A + 1#64) (a2 := A + 2#64) (a3 := A + 3#64)
    (a4 := A + 4#64) (a5 := A + 5#64) (a6 := A + 6#64) (a7 := A + 7#64)
    hA (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)
    (by omega) (by omega)]
  rw [setByte8 (A := A + 18446744073709551608#64) (w := w1)
    (a0 := A + 18446744073709551608#64) (a1 := A + 18446744073709551609#64)
    (a2 := A + 18446744073709551610#64) (a3 := A + 18446744073709551611#64)
    (a4 := A + 18446744073709551612#64) (a5 := A + 18446744073709551613#64)
    (a6 := A + 18446744073709551614#64) (a7 := A + 18446744073709551615#64)
    (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)
    (by omega) (by omega)]
  rw [setByte8 (A := A + 18446744073709551600#64) (w := w0)
    (a0 := A + 18446744073709551600#64) (a1 := A + 18446744073709551601#64)
    (a2 := A + 18446744073709551602#64) (a3 := A + 18446744073709551603#64)
    (a4 := A + 18446744073709551604#64) (a5 := A + 18446744073709551605#64)
    (a6 := A + 18446744073709551606#64) (a7 := A + 18446744073709551607#64)
    (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)
    (by omega) (by omega)]

/-! ## The four stores -/

/-- **The digest stored** (labels 286 to 353): the four words past the reader stored at the siblings' buffer's next
slot `a2 - 16`; the reader past them, the paths' cuts' common part, the heap, the frame's slots and the leaf kept, the
siblings' buffer grown by the digest. -/
theorem core286 (hO : Ok V L need) {h : Head} {b : Model.BytecodeRust} {bbs bst bop bpa bl bsb lv : List Hole}
    {nph npa : Nat} {q : Loop} {idx : Nat} {leaf : List K} {hs : Nat} {sacc : List Digest} {r : Reg → Word}
    {M : MachineState}
    (hC : M3S V.env V.words V.R0 V.m0 lv r M h b bbs bst bop bpa bl bsb nph npa q idx leaf hs sacc) {pos : Nat}
    (hp4 : pos + 4 ≤ V.words.length) (hT : Tracks V.words (.sib q idx leaf (hs - sacc.length) sacc) (V.words.drop pos))
    {A : Word} (hA : A = r .x10 + BitVec.ofNat 64 (32 * sacc.length + 16)) :
    Tracks V.words (.sib q idx leaf (hs - (sacc.length + 1)) (sacc ++ [digestOf (V.words[pos]'(by omega))
      (V.words[pos + 1]'(by omega)) (V.words[pos + 2]'(by omega)) (V.words[pos + 3]'(by omega))]))
      (V.words.drop (pos + 4)) ∧
    (∀ regs : Reg → Word, regs .x2 = r .x2 → regs .x20 = r .x20 → regs .x8 = r .x8 → regs .x21 = r .x21 →
      regs .x24 = r .x24 → Pq V.env V.words V.R0 V.m0 regs ((((M.setMem (A + 18446744073709551600#64)
        (V.words[pos]'(by omega))).setMem (A + 18446744073709551608#64) (V.words[pos + 1]'(by omega))).setMem A
        (V.words[pos + 2]'(by omega))).setMem (A + 8#64) (V.words[pos + 3]'(by omega))) h b bbs bst bop bpa nph npa q) ∧
    HeapM V.env lv ((((M.setMem (A + 18446744073709551600#64) (V.words[pos]'(by omega))).setMem
        (A + 18446744073709551608#64) (V.words[pos + 1]'(by omega))).setMem A (V.words[pos + 2]'(by omega))).setMem
        (A + 8#64) (V.words[pos + 3]'(by omega))) (bbs ++ bst ++ bop ++ bpa ++ bl ++ bsb)
      (pathsSpent h nph npa q + vecBytes leaf.length 8 + vecBytes hs 32) ∧
    (∀ o, o < 0x1a0 → ((((M.setMem (A + 18446744073709551600#64) (V.words[pos]'(by omega))).setMem
        (A + 18446744073709551608#64) (V.words[pos + 1]'(by omega))).setMem A (V.words[pos + 2]'(by omega))).setMem
        (A + 8#64) (V.words[pos + 3]'(by omega))).getMem (sl V.R0 o) = M.getMem (sl V.R0 o)) ∧
    LeafAt ((((M.setMem (A + 18446744073709551600#64) (V.words[pos]'(by omega))).setMem
        (A + 18446744073709551608#64) (V.words[pos + 1]'(by omega))).setMem A (V.words[pos + 2]'(by omega))).setMem
        (A + 8#64) (V.words[pos + 3]'(by omega))) (r .x29) leaf bl ∧
    BufPre GenF.Layouts.Digest.byteSize (fun M a d eb => DigestAtH M a (Model.digestBits d) ∧ eb = [])
      ((((M.setMem (A + 18446744073709551600#64) (V.words[pos]'(by omega))).setMem
        (A + 18446744073709551608#64) (V.words[pos + 1]'(by omega))).setMem A (V.words[pos + 2]'(by omega))).setMem
        (A + 8#64) (V.words[pos + 3]'(by omega))) (r .x10) hs
      (sacc ++ [digestOf (V.words[pos]'(by omega)) (V.words[pos + 1]'(by omega)) (V.words[pos + 2]'(by omega))
        (V.words[pos + 3]'(by omega))]) bsb := by
  obtain ⟨hP, -, ⟨-, hlf⟩, ⟨hlt, -, -, hsb, -⟩, -, -, hheap⟩ := hC
  have hfr := hP.hd.fr
  have hwf := hO.win
  unfold WinFacts at hwf
  have hfrn := hO.frn
  have hi := hO.img
  unfold ImgFacts at hi
  have hlen : V.words.length < 2 ^ 24 := hfr.len
  set w0 := V.words[pos]'(by omega) with hw0
  set w1 := V.words[pos + 1]'(by omega) with hw1
  set w2 := V.words[pos + 2]'(by omega) with hw2
  set w3 := V.words[pos + 3]'(by omega) with hw3
  set M4 := (((M.setMem (A + 18446744073709551600#64) w0).setMem (A + 18446744073709551608#64) w1).setMem A
    w2).setMem (A + 8#64) w3 with hM4
  -- the siblings' block
  obtain ⟨buf, ebs, hle, hcap, hov, hB, h8, hlen', he, hbs⟩ := id hsb
  obtain ⟨-, blk, rfl, hba, hbsz⟩ :=
    hB.resolve_left (fun h' => by simp only [GenF.Layouts.Digest.byteSize] at h'; omega)
  have hown : blk ∈ bbs ++ bst ++ bop ++ bpa ++ bl ++ bsb := by simp [hbs]
  have hbH := hheap.heap _ hown
  unfold InHeapB at hbH
  simp only [GenF.Layouts.Digest.byteSize] at hbsz hov
  have hsz := le_alignSize (32 * hs)
  have hx10 : (r .x10).toNat % 8 = 0 := by omega
  have eA : A.toNat = (r .x10).toNat + 32 * sacc.length + 16 := by rw [hA, toNat_add_ofNat (by omega)]; omega
  have e0 : (A + 18446744073709551600#64).toNat = (r .x10).toNat + 32 * sacc.length :=
    by rw [toNat_add_lit (k := 16) rfl (by omega)]; omega
  have e1 : (A + 18446744073709551608#64).toNat = (r .x10).toNat + 32 * sacc.length + 8 :=
    by rw [toNat_add_lit (k := 8) rfl (by omega)]; omega
  have e3 : (A + 8#64).toNat = (r .x10).toNat + 32 * sacc.length + 24 := by rw [toNat_add_ofNat (by omega)]; omega
  set W : Word → Prop := fun a => a = A + 18446744073709551600#64 ∨ a = A + 18446744073709551608#64 ∨ a = A ∨
    a = A + 8#64 with hWd
  have hin : ∀ a, W a → blk.Mem a.toNat ∧ (r .x10).toNat + 32 * sacc.length ≤ a.toNat ∧
      a.toNat + 8 ≤ (r .x10).toNat + 32 * sacc.length + 32 := by
    rintro a (rfl | rfl | rfl | rfl) <;> simp only [Hole.Mem, Hole.stop, e0, e1, eA, e3] <;> omega
  have hf : FrameW W M M4 := by
    intro a ha
    simp only [hWd, not_or] at ha
    rw [hM4, MachineState.getMem_setMem_ne ha.2.2.2, MachineState.getMem_setMem_ne ha.2.2.1,
      MachineState.getMem_setMem_ne ha.2.1, MachineState.getMem_setMem_ne ha.1]
  have hnO : ∀ x ∈ bbs ++ bst ++ bop ++ bpa ++ bl ++ bsb, x ≠ blk → ∀ a, W a → ¬ x.Mem a.toNat :=
    fun x hx hne a ha => Rv64mc.ProofF.Main.HeapM.notMem hheap hx hown hne (hin a ha).1
  have hnd := hheap.nodup
  have hpre : ∀ x ∈ bbs ++ bst ++ bop ++ bpa ++ bl, x ≠ blk := fun x hx =>
    ne_own (l1 := bbs ++ bst ++ bop ++ bpa ++ bl) (l2 := bsb) hnd hx (by simp [hbs])
  have hsp : V.env.alloc.top < V.sp.toNat := by omega
  have hslot : ∀ o, o < 0x1a0 → ¬ W (sl V.R0 o) := fun o ho hs' => by
    have := (hin _ hs').2.2
    rw [hO.sl_toNat ho] at this
    omega
  have hblk : blk = ⟨(r .x10).toNat, alignSize (32 * hs)⟩ := by
    cases blk; simp only at hba hbsz; subst hba; subst hbsz; rfl
  refine ⟨?_, fun regs h2' h20' h8' h21' h24' => ?_, ?_, fun o ho => hf _ (hslot o ho), ?_, ?_⟩
  · refine hT.next ?_
    rw [show hs - sacc.length = hs - (sacc.length + 1) + 1 by omega, drop_cons (by omega), drop_cons (by omega),
      drop_cons (by omega), drop_cons (by omega)]
    rfl
  · refine Pq.keep hO hP (fun x hx => hheap.heap x (List.mem_append_left _ (List.mem_append_left _ hx)))
      (hnd.sublist (by
      simpa only [List.append_assoc] using List.sublist_append_left (bbs ++ bst ++ bop ++ bpa) (bl ++ bsb))) hf
      (fun a ha => ⟨.inr (.inr ⟨by have := hin a ha; omega, by have := hin a ha; omega⟩),
        by have := hin a ha; omega,
        fun x hx => hnO x (List.mem_append_left _ (List.mem_append_left _ hx))
          (hpre x (List.mem_append_left _ hx)) a ha⟩)
      (fun o ho => hf _ (hslot _ (by rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)))
      (by simp only [hM4, code_setMem']) h2' h20' h8' h21' h24'
  · exact Rv64mc.ProofF.Main.HeapM.keep hheap hf fun a ha =>
      ⟨.inl (by have := (hin a ha).2.2; omega), .inr ⟨blk, hown, (hin a ha).1⟩⟩
  · exact LeafAt.keepW hlf (fun x hx => (hheap.heap x (List.mem_append_left _ (List.mem_append_right _ hx))).2.2)
      (hnd.sublist (by
      simpa only [List.append_assoc, List.append_nil] using
        (List.infix_append (bbs ++ bst ++ bop ++ bpa) bl bsb).sublist)) hf
      fun a ha x hx => hnO x (List.mem_append_left _ (List.mem_append_right _ hx))
        (hpre x (List.mem_append_right _ hx)) a ha
  · have hgrow := BufPre.agree (M' := M4) hsb (by decide) (by decide) hx10
      (hnd.sublist (List.sublist_append_right _ _))
      (fun y h1 h2 => hf y fun hy => by have := (hin y hy).2.1; simp only [GenF.Layouts.Digest.byteSize] at h2; omega)
      (fun x hx hne => fun y h1 h2 => hf y fun hy => by
        have hxH := hheap.heap x (List.mem_append_right _ hx)
        unfold InHeapB at hxH
        exact hnO x (List.mem_append_right _ hx) (by rw [hblk]; exact hne) y hy (by unfold Hole.Mem Hole.stop; omega))
      (fun p _ _ hp _ h2 _ ⟨he', heb⟩ => ⟨Rv64mc.Proof.Transcript.digest_keep he' fun y h1 h3 => h2 y (by
        rw [toNat_alignToDword] at h1; omega) h3, heb⟩)
    rw [show bsb = bsb ++ [] from (List.append_nil _).symm]
    refine BufPre.snoc hgrow hlt ⟨?_, rfl⟩
    have eQ : r .x10 + BitVec.ofNat 64 (GenF.Layouts.Digest.byteSize * sacc.length) = A + 18446744073709551600#64 :=
      BitVec.eq_of_toNat_eq (by
        rw [e0, toNat_add_ofNat (by simp only [GenF.Layouts.Digest.byteSize]; omega)])
    rw [eQ]
    have q1 : A + 18446744073709551600#64 + 8#64 = A + 18446744073709551608#64 := by
      rw [BitVec.add_assoc]; rfl
    have q2 : A + 18446744073709551600#64 + 16#64 = A := by rw [BitVec.add_assoc]; exact BitVec.add_zero _
    have q3 : A + 18446744073709551600#64 + 24#64 = A + 8#64 := by rw [BitVec.add_assoc]; rfl
    have ne : ∀ x y : Word, x.toNat ≠ y.toNat → x ≠ y := fun x y h e => h (congrArg _ e)
    refine Rv64mc.ProofF.Main.piAt_of_words (by omega) (by omega) ?_ ?_ ?_ ?_
    · rw [hM4, MachineState.getMem_setMem_ne (ne _ _ (by omega)), MachineState.getMem_setMem_ne (ne _ _ (by omega)),
        MachineState.getMem_setMem_ne (ne _ _ (by omega)), MachineState.getMem_setMem_eq]
    · rw [q1, hM4, MachineState.getMem_setMem_ne (ne _ _ (by omega)),
        MachineState.getMem_setMem_ne (ne _ _ (by omega)), MachineState.getMem_setMem_eq]
    · rw [q2, hM4, MachineState.getMem_setMem_ne (ne _ _ (by omega)), MachineState.getMem_setMem_eq]
    · rw [q3, hM4, MachineState.getMem_setMem_eq]

/-- A byte within 16 of `A` lies in `A`'s window. -/
theorem byteWin {A c : Word} (hA : (0x10000000 ≤ A.toNat - 16 ∧ A.toNat + 16 ≤ 0x78000000) ∨
    (0xa0000000 ≤ A.toNat - 16 ∧ A.toNat + 16 ≤ 0xc0000000)) (h16 : 16 ≤ A.toNat)
    (hc : c.toNat < 16 ∨ 2 ^ 64 - 16 ≤ c.toNat) : inWindow (A + c) 1 = true := by
  rw [inWindow_iff, BitVec.toNat_add]; have := c.isLt; omega

/-- Four words fewer to read. -/
theorem sub4 {a : Nat} (h : 4 ≤ a) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a + 18446744073709551612#64 = BitVec.ofNat 64 (a - 4) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

/-- The reader past four words. -/
theorem in32 (pos : Nat) :
    inputBase + BitVec.ofNat 64 (8 * pos) + 32#64 = inputBase + BitVec.ofNat 64 (8 * (pos + 4)) :=
  inputAddr_add pos 4

/-- The siblings' end `I + 32 k` reached after one more: `k = 1`. -/
theorem last32 {I : Word} {k : Nat} (hk : k < 2 ^ 24) : I + 32#64 = I + BitVec.ofNat 64 (32 * k) ↔ k = 1 := by
  constructor
  · intro e
    have e' := congrArg BitVec.toNat e
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at e'
    have := I.isLt
    omega
  · rintro rfl; rfl

/-- **Back to label 286** with one more sibling stored (`hs` not reached). -/
theorem next286 (hO : Ok V L need) {h : Head} {b : Model.BytecodeRust} {bbs bst bop bpa bl bsb lv : List Hole}
    {nph npa : Nat} {q : Loop} {idx : Nat} {leaf : List K} {hs : Nat} {sacc : List Digest} {r : Reg → Word}
    {M : MachineState}
    (hC : M3S V.env V.words V.R0 V.m0 lv r M h b bbs bst bop bpa bl bsb nph npa q idx leaf hs sacc) {pos : Nat}
    (hp4 : pos + 4 ≤ V.words.length) (h23 : r .x23 = inputBase + BitVec.ofNat 64 (8 * pos))
    (hT : Tracks V.words (.sib q idx leaf (hs - sacc.length) sacc) (V.words.drop pos))
    (h13 : r .x13 = r .x23 + BitVec.ofNat 64 (32 * (hs - sacc.length)))
    (h4 : 4 * (hs - sacc.length) ≤ V.words.length - pos)
    {A : Word} (hA : A = r .x10 + BitVec.ofNat 64 (32 * sacc.length + 16))
    (r' : Reg → Word) (e2 : r' .x2 = V.sp) (e20 : r' .x20 = allocW V.env) (e8 : r' .x8 = r .x8)
    (e10 : r' .x10 = r .x10) (e11 : r' .x11 = r .x25) (e12 : r' .x12 = A + 32#64) (e13 : r' .x13 = r .x13)
    (e18 : r' .x18 = r .x18) (e21 : r' .x21 = r .x21) (e23 : r' .x23 = inputBase + BitVec.ofNat 64 (8 * pos) + 32#64)
    (e24 : r' .x24 = r .x24) (e25 : r' .x25 = BitVec.ofNat 64 hs)
    (e26 : r' .x26 = BitVec.ofNat 64 (V.words.length - pos) + 18446744073709551612#64) (e27 : r' .x27 = r .x27)
    (e29 : r' .x29 = r .x29)
    (hk : sacc.length + 1 < hs) :
    M3S V.env V.words V.R0 V.m0 lv r' ((((M.setMem (A + 18446744073709551600#64) (V.words[pos]'(by omega))).setMem
      (A + 18446744073709551608#64) (V.words[pos + 1]'(by omega))).setMem A (V.words[pos + 2]'(by omega))).setMem
      (A + 8#64) (V.words[pos + 3]'(by omega))) h b bbs bst bop bpa bl bsb nph npa q idx leaf hs
      (sacc ++ [digestOf (V.words[pos]'(by omega)) (V.words[pos + 1]'(by omega))
      (V.words[pos + 2]'(by omega)) (V.words[pos + 3]'(by omega))]) ∧
    MuLe V (r' .x23) 2 (4 * (V.words.length - (pos + 4)) + 2) := by
  obtain ⟨cT, cP, cH, cS, cL, cB⟩ := core286 hO hC hp4 hT hA
  obtain ⟨hP, ⟨e40, hix, e38, e8'⟩, ⟨h18, -⟩, ⟨-, h25, -, -, -⟩, h27, -, -⟩ := hC
  have hfr := hP.hd.fr
  have hlen : V.words.length < 2 ^ 24 := hfr.len
  have hl : (sacc ++ [digestOf (V.words[pos]'(by omega)) (V.words[pos + 1]'(by omega))
      (V.words[pos + 2]'(by omega)) (V.words[pos + 3]'(by omega))]).length = sacc.length + 1 := by
    simp only [List.length_append, List.length_singleton]
  refine ⟨⟨cP r' (e2.trans hfr.sp.symm) (e20.trans hfr.alloc.symm) e8 e21 e24,
    ⟨(cS _ (by decide)).trans e40, hix, (cS _ (by decide)).trans e38, (cS _ (by decide)).trans e8'⟩,
    ⟨e18.trans h18, by rw [e29]; exact cL⟩, ⟨by rw [hl]; omega, e25, by rw [e11, e25, h25], by rw [e10]; exact cB, ?_⟩,
    e27.trans h27, ⟨pos + 4, ⟨by rw [e23, in32], rfl, hp4, by rw [hl]; exact cT⟩, ?_, ?_, by rw [hl]; omega⟩, cH⟩, ?_⟩
  · rw [e12, e10, hA, hl, BitVec.add_assoc, show (32#64 : Word) = BitVec.ofNat 64 32 from rfl, ← BitVec.ofNat_add]
    congr 2
  · rw [e13, e23, h13, h23, hl, BitVec.add_assoc (inputBase + BitVec.ofNat 64 (8 * pos)) 32#64,
      show (32#64 : Word) = BitVec.ofNat 64 32 from rfl,
      ← BitVec.ofNat_add]
    congr 2; omega
  · rw [e26, sub4 (by omega) (by omega)]
    congr 1
  · rw [e23, in32]; exact muLe_of hlen hp4

/-- **On to label 354** with the last sibling stored: the path's siblings complete. -/
theorem fin286 (hO : Ok V L need) {h : Head} {b : Model.BytecodeRust} {bbs bst bop bpa bl bsb lv : List Hole}
    {nph npa : Nat} {q : Loop} {idx : Nat} {leaf : List K} {hs : Nat} {sacc : List Digest} {r : Reg → Word}
    {M : MachineState}
    (hC : M3S V.env V.words V.R0 V.m0 lv r M h b bbs bst bop bpa bl bsb nph npa q idx leaf hs sacc) {pos : Nat}
    (hp4 : pos + 4 ≤ V.words.length) (_h23 : r .x23 = inputBase + BitVec.ofNat 64 (8 * pos))
    (hT : Tracks V.words (.sib q idx leaf (hs - sacc.length) sacc) (V.words.drop pos))
    (_h13 : r .x13 = r .x23 + BitVec.ofNat 64 (32 * (hs - sacc.length)))
    (h4 : 4 * (hs - sacc.length) ≤ V.words.length - pos)
    {A : Word} (hA : A = r .x10 + BitVec.ofNat 64 (32 * sacc.length + 16))
    (r' : Reg → Word) (e2 : r' .x2 = V.sp) (e20 : r' .x20 = allocW V.env) (e8 : r' .x8 = r .x8)
    (e10 : r' .x10 = r .x10) (e11 : r' .x11 = r .x25) (_e12 : r' .x12 = A + 32#64) (_e13 : r' .x13 = r .x13)
    (e18 : r' .x18 = r .x18) (e21 : r' .x21 = r .x21) (e23 : r' .x23 = inputBase + BitVec.ofNat 64 (8 * pos) + 32#64)
    (e24 : r' .x24 = r .x24) (e25 : r' .x25 = BitVec.ofNat 64 hs)
    (e26 : r' .x26 = BitVec.ofNat 64 (V.words.length - pos) + 18446744073709551612#64) (e27 : r' .x27 = r .x27)
    (e29 : r' .x29 = r .x29)
    (hk : hs - sacc.length = 1) :
    X354 V.env V.words V.R0 V.m0 lv r' ((((M.setMem (A + 18446744073709551600#64) (V.words[pos]'(by omega))).setMem
      (A + 18446744073709551608#64) (V.words[pos + 1]'(by omega))).setMem A (V.words[pos + 2]'(by omega))).setMem
      (A + 8#64) (V.words[pos + 3]'(by omega))) h b bbs bst bop bpa bl bsb nph npa q idx leaf
      (sacc ++ [digestOf (V.words[pos]'(by omega)) (V.words[pos + 1]'(by omega))
      (V.words[pos + 2]'(by omega)) (V.words[pos + 3]'(by omega))]) ∧
    MuLe V (r' .x23) 2 (4 * (V.words.length - (pos + 4)) + 2) := by
  obtain ⟨cT, cP, cH, cS, cL, cB⟩ := core286 hO hC hp4 hT hA
  obtain ⟨hP, ⟨e40, hix, e38, -⟩, ⟨h18, -⟩, ⟨hlt, h25, -, -, -⟩, h27, -, -⟩ := hC
  have hfr := hP.hd.fr
  have hlen : V.words.length < 2 ^ 24 := hfr.len
  have hl : (sacc ++ [digestOf (V.words[pos]'(by omega)) (V.words[pos + 1]'(by omega))
      (V.words[pos + 2]'(by omega)) (V.words[pos + 3]'(by omega))]).length = hs := by
    simp only [List.length_append, List.length_singleton]; omega
  have e0 : hs - (sacc.length + 1) = 0 := by omega
  rw [e0] at cT
  refine ⟨⟨cP r' (e2.trans hfr.sp.symm) (e20.trans hfr.alloc.symm) e8 e21 e24,
    ⟨(cS _ (by decide)).trans e40, hix, (cS _ (by decide)).trans e38⟩,
    ⟨e18.trans h18, by rw [e29]; exact cL⟩,
    ⟨by rw [e25, hl], by rw [e11, e25, h25], .inr ⟨by simp, by rw [e10, hl]; exact cB⟩⟩,
    e27.trans h27, ⟨pos + 4, by rw [e23, in32], ?_, hp4, cT.next (by rfl)⟩, by rw [hl]; exact cH⟩, ?_⟩
  · rw [e26, sub4 (by omega) (by omega)]
    congr 1
  · rw [e23, in32]; exact muLe_of hlen hp4

/-! ## Labels 286 to 353 -/

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
-- The 32 byte stores and their window checks are one symbolic run: no cut lies between them.
set_option maxHeartbeats 250000 in
/-- **Labels 286 to 353** from `M3S` at measure `N`: a sibling read and stored, back to `M3S` at a lower measure, or
with the last sibling on to `X354`. -/
theorem seg286 (hO : Ok V L need) (h400 : K400 V) (N : Nat) (ih : ∀ m < N, HeadsB V m) : K286b V N := by
  intro h b bbs bst bop bpa bl bsb nph npa q idx leaf hs sacc lv r M ⟨hC, hmu⟩
  obtain ⟨hP, ⟨e40, hix, e38, e8⟩, ⟨h18, hlf⟩, ⟨hlt, h25, h11, hsb, h12⟩, h27, ⟨pos, ⟨h23, hleft, hpos, hT⟩, h13,
    h26, h4⟩, hheap⟩ := id hC
  have hfr := hP.hd.fr
  have h2 : r .x2 = V.sp := hfr.sp
  have h20 := hfr.alloc
  have hp := hO.fx.hp
  have hL := hO.fx.hL
  have hlen : V.words.length < 2 ^ 24 := hfr.len
  have hwf := hO.win
  unfold WinFacts at hwf
  have hfrn := hO.frn
  have hWs : WindowsH V.env V.top M := hO.fx.win.after hfr.code
  have hp4 : pos + 4 ≤ V.words.length := by omega
  have hmu0 : 4 * (V.words.length - pos) + 2 ≤ N := hmu pos hpos h23
  obtain ⟨hm0, eI0, hwin0⟩ := hO.input hfr (i := pos) (by omega)
  obtain ⟨hm1, eI1, hwin1⟩ := hO.input hfr (i := pos + 1) (by omega)
  obtain ⟨hm2, eI2, hwin2⟩ := hO.input hfr (i := pos + 2) (by omega)
  obtain ⟨hm3, eI3, hwin3⟩ := hO.input hfr (i := pos + 3) (by omega)
  have ea : ∀ j, inputBase + BitVec.ofNat 64 (8 * pos) + BitVec.ofNat 64 (8 * j) =
      inputBase + BitVec.ofNat 64 (8 * (pos + j)) := fun j => inputAddr_add pos j
  have g1 : M.getMem (inputBase + BitVec.ofNat 64 (8 * pos) + 8#64) = V.words[pos + 1] := by rw [ea 1, hm1]
  have g2 : M.getMem (inputBase + BitVec.ofNat 64 (8 * pos) + 16#64) = V.words[pos + 2] := by rw [ea 2, hm2]
  have g3 : M.getMem (inputBase + BitVec.ofNat 64 (8 * pos) + 24#64) = V.words[pos + 3] := by rw [ea 3, hm3]
  have w1 : inWindow (inputBase + BitVec.ofNat 64 (8 * pos) + 8#64) 8 = true := by rw [ea 1]; exact hwin1
  have w2 : inWindow (inputBase + BitVec.ofNat 64 (8 * pos) + 16#64) 8 = true := by rw [ea 2]; exact hwin2
  have w3 : inWindow (inputBase + BitVec.ofNat 64 (8 * pos) + 24#64) 8 = true := by rw [ea 3]; exact hwin3
  -- the siblings' block, the stores' addresses
  obtain ⟨buf, ebs, -, -, hov, hB, -, -, -, hbs⟩ := id hsb
  obtain ⟨-, blk, rfl, hba, hbsz⟩ :=
    hB.resolve_left (fun h' => by simp only [GenF.Layouts.Digest.byteSize] at h'; omega)
  have hbH := hheap.heap blk (by simp [hbs])
  unfold InHeapB at hbH
  simp only [GenF.Layouts.Digest.byteSize] at hbsz hov
  have hsz := le_alignSize (32 * hs)
  obtain ⟨A, hA⟩ : ∃ A, A = r .x10 + BitVec.ofNat 64 (32 * sacc.length + 16) := ⟨_, rfl⟩
  have eA : A.toNat = (r .x10).toNat + 32 * sacc.length + 16 := by rw [hA, toNat_add_ofNat (by omega)]; omega
  have hA8 : A.toNat % 8 = 0 := by omega
  have hA16 : 16 ≤ A.toNat := by omega
  have hAn : A.toNat + 16 < 2 ^ 64 := by omega
  have hAW : (0x10000000 ≤ A.toNat - 16 ∧ A.toNat + 16 ≤ 0x78000000) ∨
      (0xa0000000 ≤ A.toNat - 16 ∧ A.toNat + 16 ≤ 0xc0000000) := by omega
  have hBW : ∀ c : Word, c.toNat < 16 ∨ 2 ^ 64 - 16 ≤ c.toNat →
      inWindow (r .x10 + BitVec.ofNat 64 (32 * sacc.length + 16) + c) 1 = true := fun c hc => by
    rw [← hA]; exact byteWin hAW hA16 hc
  clear hAW
  have hR := And.intro h2 (And.intro h20 (And.intro h23 (And.intro h26 (And.intro h12 (And.intro h11 h25)))))
  have hBW0 : ∀ _u : Unit, inWindow (r .x10 + BitVec.ofNat 64 (32 * sacc.length + 16)) 1 = true := fun _ => by
    have h0 := hBW 0#64 (by decide)
    rwa [BitVec.add_zero] at h0
  unfold At
  rv_introT hR
  rv_symTH hp stop [572, 708] with [hL] using []
  all_goals first
    | with_reducible exact hwin0
    | with_reducible exact w1
    | with_reducible exact w2
    | with_reducible exact w3
    | (with_reducible show inWindow (_ + _ + _) 1 = true
       exact hBW _ (by decide))
    | (with_reducible show inWindow (r .x10 + _) 1 = true
       exact hBW0 ())
    | (with_reducible show RiscvZkvm.Rv64.noCodeAt _ _ _ = true
       refine WindowsH.noCodeAt_of_code (n := 1) hWs ?_ ?_ (by decide)
       · first | simp only [MachineState.code_setByte] | rfl
       · first
           | (with_reducible show inWindow (_ + _ + _) 1 = true
              exact hBW _ (by decide))
           | (with_reducible show inWindow (r .x10 + _) 1 = true
              exact hBW0 ()))
    | skip
  all_goals rw [← hA, chain286 hA8 hA16 hAn]
  all_goals simp only [hm0, g1, g2, g3]
  · -- 286: more siblings
    have hk : sacc.length + 1 < hs := by
      have : hs - sacc.length ≠ 1 := fun e => ‹¬inputBase + BitVec.ofNat 64 (8 * pos) + 32#64 = r .x13›
        (((last32 (I := inputBase + BitVec.ofNat 64 (8 * pos)) (by omega)).2 e).trans (by rw [h13, h23]))
      omega
    exact (ih _ (by omega : 4 * (V.words.length - (pos + 4)) + 2 < N)).2.2.2 h b bbs bst bop bpa bl bsb nph npa q
      idx leaf hs _ lv _ _ (next286 hO hC hp4 h23 hT h13 h4 hA _ (Tactic.rf_get_x2 ..) (Tactic.rf_get_x20 ..)
        (Tactic.rf_get_x8 ..) (Tactic.rf_get_x10 ..) (Tactic.rf_get_x11 ..) (Tactic.rf_get_x12 ..)
        (Tactic.rf_get_x13 ..) (Tactic.rf_get_x18 ..) (Tactic.rf_get_x21 ..) (Tactic.rf_get_x23 ..)
        (Tactic.rf_get_x24 ..) (Tactic.rf_get_x25 ..) (Tactic.rf_get_x26 ..) (Tactic.rf_get_x27 ..)
        (Tactic.rf_get_x29 ..) hk)
  · -- 354: the last sibling
    have hk : hs - sacc.length = 1 := (last32 (I := inputBase + BitVec.ofNat 64 (8 * pos)) (by omega)).1
      (by rw [‹inputBase + BitVec.ofNat 64 (8 * pos) + 32#64 = r .x13›, h13, h23])
    obtain ⟨hX, hmu'⟩ := fin286 hO hC hp4 h23 hT h13 h4 hA _ (Tactic.rf_get_x2 ..) (Tactic.rf_get_x20 ..)
      (Tactic.rf_get_x8 ..) (Tactic.rf_get_x10 ..) (Tactic.rf_get_x11 ..) (Tactic.rf_get_x12 ..)
      (Tactic.rf_get_x13 ..) (Tactic.rf_get_x18 ..) (Tactic.rf_get_x21 ..) (Tactic.rf_get_x23 ..)
      (Tactic.rf_get_x24 ..) (Tactic.rf_get_x25 ..) (Tactic.rf_get_x26 ..) (Tactic.rf_get_x27 ..)
      (Tactic.rf_get_x29 ..) hk
    exact seg354 hO h400 N ih hX fun p hp he => (hmu' p hp he).trans (by omega)

/-- info: 'Rv64mc.ProofF.Main.seg286' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms seg286

end Rv64mc.ProofF.Main
