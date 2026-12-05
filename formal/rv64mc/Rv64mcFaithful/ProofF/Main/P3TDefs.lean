/-
  Rv64mcFaithful.ProofF.Main.P3TDefs

  **The boundaries inside a path** (not frozen cuts): label 236 (`X236`), a path's leaf read and copied into its
  buffer, before its siblings' count; label 354 (`X354`), a path's siblings read too, before the path is stored into
  the paths' buffer. A path's `MerklePath` from its header words, its leaf's buffer and its siblings' (`pathAt_of`).

  ## Main definitions

  * `X236`, `X354`, `SibsAt`

  ## Main results

  * `BufPre.map`, `pathAt_of`
-/

import Rv64mcFaithful.ProofF.Main.P3Defs

namespace Rv64mc.ProofF.Main

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
  LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile Rv64mc.MainDecode
open Rv64mc.ProofF.Main.Cut
open Rv64mc.GenF.Main (Link tmpl)

/-- **A leaf's words in a buffer**: the `K`s of `leaf` at `ptr`, a buffer of capacity `leaf.length`. -/
abbrev LeafAt (m : MachineState) (ptr : Word) (leaf : List K) (bl : List Hole) : Prop :=
  BufPre GenF.Layouts.K.byteSize (fun M a k eb => M.getMem a = k.toBitVec ∧ eb = []) m ptr leaf.length leaf bl

/-- **A path's siblings in a buffer** at `ptr`, of capacity `path.length`: none with the dangling pointer `1`, or
the digests of `path`. -/
def SibsAt (m : MachineState) (ptr : Word) (path : List Digest) (bsb : List Hole) : Prop :=
  (path = [] ∧ ptr = 1#64 ∧ bsb = []) ∨
    (path ≠ [] ∧ BufPre GenF.Layouts.Digest.byteSize (fun M a d eb => DigestAtH M a (Model.digestBits d) ∧ eb = [])
      m ptr path.length path bsb)

section X

variable (env : EnvH) (words : List Word) (R0 : Reg → Word) (m0 : MachineState) (live : List Hole)
  (regs : Reg → Word) (m : MachineState)

/-- **Label 236, path `i`'s leaf read**: the paths' cuts' common part, path `i` at `0x40`, the leaf index in `s7`,
the leaf (`s2` words, `8 l` in `s10`) in its buffer at `t4`; `s3` the leaf's first word `pos`, the decoder past the leaf
(`a3` the words left from `pos`, `s6` those from the path's start `s1`). -/
structure X236 (h : Head) (b : Model.BytecodeRust) (bbs bst bop bpa bl : List Hole) (nph npa : Nat) (q : Loop)
    (idx : Nat) (leaf : List K) : Prop where
  pq : Pq env words R0 m0 regs m h b bbs bst bop bpa nph npa q
  ix : m.getMem (sl R0 0x40) = BitVec.ofNat 64 q.pacc.length ∧ q.paths + 1 + q.pacc.length = npa ∧
    regs .x23 = BitVec.ofNat 64 idx ∧ regs .x18 = BitVec.ofNat 64 leaf.length ∧
    regs .x26 = BitVec.ofNat 64 (8 * leaf.length)
  lf : LeafAt m (regs .x29) leaf bl
  npaReg : regs .x27 = BitVec.ofNat 64 npa
  reader : ∃ pos, regs .x19 = inputBase + BitVec.ofNat 64 (8 * pos) ∧ pos + leaf.length ≤ words.length ∧
    Tracks words (.sibCount q idx leaf) (words.drop (pos + leaf.length)) ∧ regs .x9 + 16#64 = regs .x19 ∧
    regs .x22 = BitVec.ofNat 64 (words.length - pos + 2) ∧ regs .x13 = BitVec.ofNat 64 (words.length - pos)
  heap : HeapM env live m (bbs ++ bst ++ bop ++ bpa ++ bl) (pathsSpent h nph npa q + vecBytes leaf.length 8)

/-- **Label 354, path `i` read**: the paths' cuts' common part, path `i` at `0x40`, the leaf index at `0x38`, the
leaf (`s2` words) in its buffer at `t4`, the siblings (`s9` of them, capacity `a1`) at `a0`; `s7` the reader at the
next path, `s10` the words left. -/
structure X354 (h : Head) (b : Model.BytecodeRust) (bbs bst bop bpa bl bsb : List Hole) (nph npa : Nat) (q : Loop)
    (idx : Nat) (leaf : List K) (path : List Digest) : Prop where
  pq : Pq env words R0 m0 regs m h b bbs bst bop bpa nph npa q
  ix : m.getMem (sl R0 0x40) = BitVec.ofNat 64 q.pacc.length ∧ q.paths + 1 + q.pacc.length = npa ∧
    m.getMem (sl R0 0x38) = BitVec.ofNat 64 idx
  lf : regs .x18 = BitVec.ofNat 64 leaf.length ∧ LeafAt m (regs .x29) leaf bl
  sibs : regs .x25 = BitVec.ofNat 64 path.length ∧ regs .x11 = regs .x25 ∧ SibsAt m (regs .x10) path bsb
  npaReg : regs .x27 = BitVec.ofNat 64 npa
  reader : ∃ pos, Rd words (.path (q.push idx leaf path)) pos (regs .x23) (regs .x26)
  heap : HeapM env live m (bbs ++ bst ++ bop ++ bpa ++ bl ++ bsb)
    (pathsSpent h nph npa q + vecBytes leaf.length 8 + vecBytes path.length 32)

end X

/-- **A buffer of plain elements read through a map.** -/
theorem BufPre.map {α β : Type} {sz : Nat} {P : MachineState → Word → β → Prop} {f : α → β} {M : MachineState}
    {ptr : Word} {cap : Nat} {xs : List α} {bs : List Hole}
    (h : BufPre sz (fun M a x eb => P M a (f x) ∧ eb = []) M ptr cap xs bs) :
    BufPre sz (fun M a y eb => P M a y ∧ eb = []) M ptr cap (xs.map f) bs := by
  obtain ⟨buf, ebs, hle, hcap, hov, hB, h8, hlen, he, rfl⟩ := h
  exact ⟨buf, ebs, by simpa using hle, hcap, hov, hB, h8, by simpa using hlen,
    fun k hk hk' => by simpa using he k (by simpa using hk) hk', rfl⟩

/-- **A path's `MerklePath`** at `a`: its leaf's header (capacity, pointer, length) and buffer, its siblings' and
buffer, its leaf index. -/
theorem pathAt_of {M : MachineState} {a pl ps : Word} {o : Opening} {bl bsb : List Hole}
    (hl : LeafAt M pl o.leaf bl) (hs : SibsAt M ps o.path bsb)
    (h0 : M.getMem a = BitVec.ofNat 64 o.leaf.length) (h8 : M.getMem (a + 8#64) = pl)
    (h16 : M.getMem (a + 16#64) = BitVec.ofNat 64 o.leaf.length)
    (h24 : M.getMem (a + 24#64) = BitVec.ofNat 64 o.path.length) (h32 : M.getMem (a + 32#64) = ps)
    (h40 : M.getMem (a + 40#64) = BitVec.ofNat 64 o.path.length)
    (h48 : M.getMem (a + 48#64) = BitVec.ofNat 64 o.leafIndex) : PathAtH M a o (bl ++ bsb) := by
  have e32 : a + 24#64 + 8#64 = a + 32#64 := by rw [BitVec.add_assoc]; rfl
  have e40 : a + 24#64 + 16#64 = a + 40#64 := by rw [BitVec.add_assoc]; rfl
  refine ⟨bl, bsb, ?_, ?_, h48, rfl⟩
  · have hm := BufPre.map (P := fun M a w => M.getMem a = w) (f := BF64.toBitVec) hl
    obtain ⟨buf, ebs, hle, hcap, hov, hB, -, hlen, he, rfl⟩ := hm
    refine ⟨o.leaf.length, pl, buf, ebs, ?_, ?_, ?_,
      by simp [Model.MerklePathRust.ofOpening], hcap, hov, hB, hlen, he, rfl⟩ <;>
      simp [GenF.Layouts.MerklePath.leaf, GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr, GenF.Layouts.Vec.len,
        Model.MerklePathRust.ofOpening, h0, h8, h16]
  · rcases hs with ⟨he, rfl, rfl⟩ | ⟨-, hb⟩
    · have hl0 : (Model.MerklePathRust.ofOpening o).siblings.length = 0 := by
        simp [Model.MerklePathRust.ofOpening, he]
      refine ⟨0, 1#64, [], [], ?_, ?_, ?_, by omega, by decide, by decide, .inl ⟨rfl, rfl⟩, by simp [hl0],
        fun k hk => absurd hk (by omega), rfl⟩ <;>
        simp [GenF.Layouts.MerklePath.siblings, GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr, GenF.Layouts.Vec.len,
          Model.MerklePathRust.ofOpening, he, h24, h32, h40, e32, e40]
    · have hm := BufPre.map (P := DigestAtH) (f := Model.digestBits) hb
      obtain ⟨buf, ebs, hle, hcap, hov, hB, -, hlen, he, rfl⟩ := hm
      refine ⟨o.path.length, ps, buf, ebs, ?_, ?_, ?_,
        by simp [Model.MerklePathRust.ofOpening], hcap, hov, hB, hlen, he, rfl⟩ <;>
        simp [GenF.Layouts.MerklePath.siblings, GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr, GenF.Layouts.Vec.len,
          Model.MerklePathRust.ofOpening, h24, h32, h40, e32, e40]

/-- A read at an address whose number differs from the store's. -/
theorem getMem_setMem_toNat {M : MachineState} {a b v : Word} (h : b.toNat ≠ a.toNat) :
    (M.setMem a v).getMem b = M.getMem b :=
  MachineState.getMem_setMem_ne fun e => h (congrArg BitVec.toNat e)

/-- **A leaf's buffer kept** by a frame missing its blocks. -/
theorem LeafAt.keepW {M M' : MachineState} {ptr : Word} {leaf : List K} {bl : List Hole} {W : Word → Prop}
    (h : LeafAt M ptr leaf bl) (hal : ∀ b ∈ bl, b.addr % 8 = 0) (hnd : bl.Nodup) (hf : FrameW W M M')
    (hW : ∀ a, W a → ∀ b ∈ bl, ¬ b.Mem a.toNat) : LeafAt M' ptr leaf bl :=
  BufPre.keepW h (by decide) (by decide) hal hnd hf hW fun p _ _ _ _ h2 _ ⟨he, heb⟩ =>
    ⟨(h2 p le_rfl (by simp only [GenF.Layouts.K.byteSize]; omega)).trans he, heb⟩

/-- **A path's siblings kept** by a frame missing their blocks. -/
theorem SibsAt.keepW {M M' : MachineState} {ptr : Word} {path : List Digest} {bsb : List Hole} {W : Word → Prop}
    (h : SibsAt M ptr path bsb) (hal : ∀ b ∈ bsb, b.addr % 8 = 0) (hnd : bsb.Nodup) (hf : FrameW W M M')
    (hW : ∀ a, W a → ∀ b ∈ bsb, ¬ b.Mem a.toNat) : SibsAt M' ptr path bsb := by
  rcases h with h | ⟨hne, h⟩
  · exact .inl h
  refine .inr ⟨hne, BufPre.keepW h (by decide) (by decide) hal hnd hf hW fun p _ _ hp _ h2 _ ⟨he, heb⟩ =>
    ⟨Rv64mc.Proof.Transcript.digest_keep he fun y h1 h3 => h2 y ?_ h3, heb⟩⟩
  rw [toNat_alignToDword] at h1
  omega

/-- **The six header stores of a path** at `A`, the leaf's and the siblings' headers. -/
abbrev st6 (M : MachineState) (A v0 v1 v3 v4 v5 : Word) : MachineState :=
  (((((M.setMem A v0).setMem (A + 8#64) v1).setMem (A + 16#64) v0).setMem (A + 24#64) v3).setMem (A + 32#64)
    v4).setMem (A + 40#64) v5

/-- **The seven stores of a path** at `A` (labels 362 to 369), its leaf index last. -/
abbrev st354 (M : MachineState) (A v0 v1 v3 v4 v5 v6 : Word) : MachineState :=
  (st6 M A v0 v1 v3 v4 v5).setMem (A + 48#64) v6

variable {V : Ent} {L : Link} {need : Nat}

/-- **The paths' cuts' common part kept** by a run writing inside `MW`, outside the bytecode's and the public input's
slots and every block the part owns, that keeps the slots the part reads, the code, `sp`, `s4`, `s0`, `s5` and `s8`.
-/
theorem Pq.keep (hO : Ok V L need) {regs regs' : Reg → Word} {m m' : MachineState} {h : Head}
    {b : Model.BytecodeRust} {bbs bst bop bpa : List Hole} {nph npa : Nat} {q : Loop} {W : Word → Prop}
    (hP : Pq V.env V.words V.R0 V.m0 regs m h b bbs bst bop bpa nph npa q)
    (hH : ∀ x ∈ bbs ++ bst ++ bop ++ bpa, InHeapB V.env x) (hnd : (bbs ++ bst ++ bop ++ bpa).Nodup)
    (hf : FrameW W m m') (hW : ∀ a, W a → MW V a ∧ ¬ (V.sp.toNat + 0x58 ≤ a.toNat ∧ a.toNat < V.sp.toNat + 0xb8) ∧
      ∀ x ∈ bbs ++ bst ++ bop ++ bpa, ¬ x.Mem a.toNat)
    (hsl : ∀ o, (o = 0x10 ∨ o = 0x18 ∨ o = 0x20 ∨ o = 0x28 ∨ o = 0x30 ∨ o = 0x48 ∨ o = 0x50) →
      m'.getMem (sl V.R0 o) = m.getMem (sl V.R0 o)) (hc : m'.code = m.code) (h2 : regs' .x2 = regs .x2)
    (h20 : regs' .x20 = regs .x20) (h8 : regs' .x8 = regs .x8) (h21 : regs' .x21 = regs .x21)
    (h24 : regs' .x24 = regs .x24) : Pq V.env V.words V.R0 V.m0 regs' m' h b bbs bst bop bpa nph npa q := by
  obtain ⟨hd, hq, ⟨s24, s10, hst⟩, ⟨p1, p2, p3, p4, p5⟩, hout, ⟨a18, alt, hpa⟩, b28⟩ := hP
  have hal : ∀ x ∈ bbs ++ bst ++ bop ++ bpa, x.addr % 8 = 0 := fun x hx => (hH x hx).2.2
  have hWo : ∀ a, W a → ∀ x ∈ bbs ++ bst ++ bop ++ bpa, ¬ x.Mem a.toNat := fun a ha => (hW a ha).2.2
  refine ⟨hO.hd_keep hd (fun x hx => hH x (by simp [hx])) hf (fun a ha => ⟨(hW a ha).1, (hW a ha).2.1,
      fun x hx => hWo a ha x (by simp [hx])⟩) hc h2 h20, hq, ⟨h24.trans s24, (hsl _ (by simp)).trans s10, ?_⟩,
    ⟨p1, (hsl _ (by simp)).trans p2, h21.trans p3, (hsl _ (by simp)).trans p4, p5⟩, ?_,
    ⟨(hsl _ (by simp)).trans a18, alt, ?_⟩, (hsl _ (by simp)).trans b28⟩
  · rw [hsl _ (by simp)]
    exact BufPre.keep (fun M M' p x eb ⟨he, heb⟩ hp hk' _ => ⟨EAtH.keep (fun y h1 h2 => hk' y h1
      (by simpa [GenF.Layouts.E.byteSize] using h2)) he (by simp only [GenF.Layouts.E.byteSize] at hp; omega), heb⟩)
      hst hf fun a ha x hx => hWo a ha x (by simp [hx])
  · rw [h8]
    exact BufPre.keepW hout (by decide) (by decide) (fun x hx => hal x (by simp [hx]))
      (hnd.sublist (by simpa only [List.append_assoc, List.append_nil] using
        (List.infix_append (bbs ++ bst) bop bpa).sublist)) hf (fun a ha x hx => hWo a ha x (by simp [hx]))
      (fun p x eb _ h1 h2 h3 he => phaseAt_el p x eb h1 h2 h3 he)
  · rw [hsl _ (by simp)]
    exact BufPre.keepW hpa (by decide) (by decide) (fun x hx => hal x (by simp [hx]))
      (hnd.sublist (List.sublist_append_right _ _)) hf (fun a ha x hx => hWo a ha x (by simp [hx]))
      (fun p x eb hal h1 h2 h3 he => pathAt_el p x eb hal h1 h2 h3 he)

/-! ## Axioms -/

/-- info: 'Rv64mc.ProofF.Main.pathAt_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms pathAt_of

end Rv64mc.ProofF.Main
