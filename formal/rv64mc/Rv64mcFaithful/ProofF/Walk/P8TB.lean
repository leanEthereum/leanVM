/-
  Rv64mcFaithful.ProofF.Walk.P8TB

  **P8's second segment** (labels 725 to 755): from `S725`, the variable count read (`0` to the panic at 1334, the
  bounds check of `public_point[0]`), the challenge stored as the public point's first element (731, 732), the zip
  over the digest's halves built at `sp + 0x418` (733 to 748), `next` (752), the point's pointer saved at `0xc0`
  (754), to `C8` at claim `0`.

  ## Main definitions

  * `m18`, `mh8`, `Zo8`, `Z8`

  ## Main results

  * `evec_set08`: a `Vec<E>`'s element `0` replaced by two stores
  * `seg8B`
  * `pubPoint_limbs8`, `m18_keep`, `m18_get`, `post8`, `c8_of8`, `ptr8`
-/

import Rv64mcFaithful.ProofF.Walk.P8TA

namespace Rv64mc.ProofF.Walk

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Parameters LeanVM.Protocol.Compile
open Rv64mc.GenF.Verifier.Walk (Link tmpl)
open Rv64mc.ProofF.Multilinear.ExtendClaims (BK)
open Rv64mc.ProofF.Walk.Helpers (ZipNextC ZipNextPre ZipNextPost)

variable {V : Ent} {L : Link} {need : Nat}

/-- **A `Vec<E>`'s element `0` replaced** by two stores at its pointer, the header apart from them. -/
theorem evec_set08 {M : MachineState} {a : Word} {es : List (Word × Word)} {bs : List Hole} (e : Word × Word)
    (h : EVecAtH M a es bs) (hl : 0 < es.length) (ha : a.toNat + 24 < 2 ^ 64)
    (hd : a.toNat + 24 ≤ (M.getMem (a + 8#64)).toNat ∨ (M.getMem (a + 8#64)).toNat + 16 ≤ a.toNat) :
    EVecAtH ((M.setMem (M.getMem (a + 8#64)) e.1).setMem (M.getMem (a + 8#64) + 8#64) e.2) a (es.set 0 e) bs := by
  obtain ⟨cap, ptr, buf, ebs, hc, hp, hlen, hle, hlt, hw, hb, hel, he, rfl⟩ := h
  simp only [GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr, GenF.Layouts.Vec.len, GenF.Layouts.E.byteSize,
    BitVec.add_zero] at hc hp hlen hw he ⊢
  change M.getMem (a + 8#64) = ptr at hp
  rw [hp] at hd ⊢
  have hc1 : 1 ≤ cap := by omega
  have e8 : (ptr + 8#64).toNat = ptr.toNat + 8 := toNat_add_ofNat (by omega)
  have ka : ∀ o, o < 24 → (a + BitVec.ofNat 64 o).toNat = a.toNat + o := fun o ho => toNat_add_ofNat (by omega)
  have kh : ∀ o, o < 24 → ((M.setMem ptr e.1).setMem (ptr + 8#64) e.2).getMem (a + BitVec.ofNat 64 o) =
      M.getMem (a + BitVec.ofNat 64 o) := fun o ho => by
    rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [ka o ho, e8]; omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [ka o ho]; omega))]
  refine ⟨cap, ptr, buf, ebs, ?_, ?_, ?_, by simpa using hle, hlt, hw, hb, by simpa using hel,
    fun k hk hk' => ?_, rfl⟩
  · exact (kh 0 (by decide)).trans (by simpa using hc)
  · exact (kh 8 (by decide)).trans hp
  · rw [kh 16 (by decide), List.length_set]; exact hlen
  · rw [List.length_set] at hk
    refine ⟨?_, (he k hk hk').2⟩
    have hkc : 16 * k + 16 ≤ 16 * cap := by omega
    have ek : (ptr + BitVec.ofNat 64 (16 * k)).toNat = ptr.toNat + 16 * k := toNat_add_ofNat (by omega)
    have ek8 : (ptr + BitVec.ofNat 64 (16 * k) + BitVec.ofNat 64 8).toNat = ptr.toNat + 16 * k + 8 := by
      rw [toNat_add_ofNat (by omega), ek]
    obtain ⟨h0, h1⟩ := (he k hk hk').1
    simp only [EAtH, GenF.Layouts.E.c0, GenF.Layouts.E.c1, BitVec.add_zero] at h0 h1 ⊢
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · simp only [List.getElem_set_self, Nat.mul_zero, BitVec.add_zero]
      refine ⟨?_, ?_⟩
      · rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e8]; omega)), MachineState.getMem_setMem_eq]
      · rw [show ptr + BitVec.ofNat 64 8 = ptr + 8#64 from rfl, MachineState.getMem_setMem_eq]
    · rw [List.getElem_set_ne (by omega)]
      refine ⟨?_, ?_⟩
      · rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [ek, e8]; omega)),
          MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [ek]; omega)), h0]
      · rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [ek8, e8]; omega)),
          MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [ek8]; omega)), h1]

/-- The public point's limbs: the zeros', the challenge's first. -/
theorem pubPoint_limbs8 (n : Nat) (pc : E) :
    (Cut.pubPoint n pc).map Model.limbs = (List.replicate n (0#64, 0#64)).set 0 (Model.limbs pc) := by
  rw [Cut.pubPoint, List.map_set, List.map_replicate, Model.limbs_zero]
  rfl

/-- **The memory at `next`'s call** (labels 733 to 748): the zip's words stored at `sp + 0x418` over `Mh`, the
public input's words read from `Mh` (`PubWords`, at `0xc8` to `0xe0`). -/
def m18 (Mh : MachineState) (sp : Word) : MachineState :=
  Mh.setMem (sp + 1048#64) 0#64
    |>.setMem (sp + 1056#64) 2#64
    |>.setMem (sp + 1064#64) 0#64
    |>.setMem (sp + 1072#64) 1#64
    |>.setMem (sp + 1080#64) 0#64
    |>.setMem (sp + 1088#64) 2#64
    |>.setMem (sp + 1096#64) (Mh.getMem (sp + 224#64))
    |>.setMem (sp + 1104#64) (Mh.getMem (sp + 208#64))
    |>.setMem (sp + 1112#64) (Mh.getMem (sp + 216#64))
    |>.setMem (sp + 1120#64) (Mh.getMem (sp + 200#64))
    |>.setMem (sp + 1128#64) 0#64
    |>.setMem (sp + 1136#64) 0#64

/-- `m18` keeps every word outside the zip's `0x418` to `0x478`. -/
theorem m18_keep {Mh : MachineState} {sp a : Word} (hsp : sp.toNat + 0x620 ≤ 2 ^ 64)
    (ha : ¬ (sp.toNat + 1048 ≤ a.toNat ∧ a.toNat < sp.toNat + 1144)) : (m18 Mh sp).getMem a = Mh.getMem a := by
  have n : ∀ o, 1048 ≤ o → o < 1144 → a ≠ sp + BitVec.ofNat 64 o := fun o h1 h2 he => ha (by
    subst he; rw [toNat_add_ofNat (by omega)]; omega)
  unfold m18
  rw [MachineState.getMem_setMem_ne (n 1136 (by omega) (by omega)),
    MachineState.getMem_setMem_ne (n 1128 (by omega) (by omega)),
    MachineState.getMem_setMem_ne (n 1120 (by omega) (by omega)),
    MachineState.getMem_setMem_ne (n 1112 (by omega) (by omega)),
    MachineState.getMem_setMem_ne (n 1104 (by omega) (by omega)),
    MachineState.getMem_setMem_ne (n 1096 (by omega) (by omega)),
    MachineState.getMem_setMem_ne (n 1088 (by omega) (by omega)),
    MachineState.getMem_setMem_ne (n 1080 (by omega) (by omega)),
    MachineState.getMem_setMem_ne (n 1072 (by omega) (by omega)),
    MachineState.getMem_setMem_ne (n 1064 (by omega) (by omega)),
    MachineState.getMem_setMem_ne (n 1056 (by omega) (by omega)),
    MachineState.getMem_setMem_ne (n 1048 (by omega) (by omega))]

/-- `m18`'s words at the zip. -/
theorem m18_get {Mh : MachineState} {sp : Word} :
    (m18 Mh sp).getMem (sp + 1048#64) = 0#64 ∧ (m18 Mh sp).getMem (sp + 1056#64) = 2#64 ∧
    (m18 Mh sp).getMem (sp + 1064#64) = 0#64 ∧ (m18 Mh sp).getMem (sp + 1072#64) = 1#64 ∧
    (m18 Mh sp).getMem (sp + 1080#64) = 0#64 ∧ (m18 Mh sp).getMem (sp + 1088#64) = 2#64 ∧
    (m18 Mh sp).getMem (sp + 1096#64) = Mh.getMem (sp + 224#64) ∧
    (m18 Mh sp).getMem (sp + 1104#64) = Mh.getMem (sp + 208#64) ∧
    (m18 Mh sp).getMem (sp + 1112#64) = Mh.getMem (sp + 216#64) ∧
    (m18 Mh sp).getMem (sp + 1120#64) = Mh.getMem (sp + 200#64) := by
  unfold m18
  simp only [MachineState.getMem_setMem_eq, ne_eq, BitVec.add_right_inj, BitVec.reduceEq, not_false_eq_true,
    MachineState.getMem_setMem_ne, and_self]

/-- **The two heap stores** (labels 731, 732): the challenge's limbs at the public point's pointer (`sp + 0x348`). -/
def mh8 (M : MachineState) (sp : Word) (r : Reg → Word) : MachineState :=
  (M.setMem (M.getMem (sp + 840#64)) (r .x24)).setMem (M.getMem (sp + 840#64) + 8#64) (r .x27)

/-- **`next`'s writes** from `sp`: the item at `sp + 0x358` and the zip's two starts. -/
def Zo8 (sp a : Word) : Prop :=
  (sp.toNat + 0x358 ≤ a.toNat ∧ a.toNat < sp.toNat + 0x378) ∨
    (sp.toNat + 0x418 ≤ a.toNat ∧ a.toNat < sp.toNat + 0x420) ∨
    (sp.toNat + 0x438 ≤ a.toNat ∧ a.toNat < sp.toNat + 0x440)

/-- **The segment's frame slots**: the point's pointer at `0xc0`, `next`'s item and the zip. -/
def Z8 (sp a : Word) : Prop :=
  (sp.toNat + 0xc0 ≤ a.toNat ∧ a.toNat < sp.toNat + 0xc8) ∨
    (sp.toNat + 0x358 ≤ a.toNat ∧ a.toNat < sp.toNat + 0x378) ∨
    (sp.toNat + 0x418 ≤ a.toNat ∧ a.toNat < sp.toNat + 0x478)

-- The unfolded `if` over the twelve stores of `m18` nests deeper than the default recursion depth.
set_option maxRecDepth 4000 in
/-- **`next`'s result** on the zip `m18` built (`ZipNextPost` at `a0 = sp + 0x358`, `a1 = sp + 0x418`, as the
executor leaves it): `Some (0, (word 0, word 2))`, both starts advanced. -/
theorem post8 {Mh : MachineState} {sp : Word} {m' : MachineState}
    (h : if (m18 Mh sp).getMem (sp + 1048#64) = (m18 Mh sp).getMem (sp + 1048#64 + 8#64) then
        m'.getMem (sp + 856#64) = 0#64 ∧ m'.getMem (sp + 1048#64) = (m18 Mh sp).getMem (sp + 1048#64) ∧
          m'.getMem (sp + 1048#64 + 32#64) = (m18 Mh sp).getMem (sp + 1048#64 + 32#64)
      else if (m18 Mh sp).getMem (sp + 1048#64 + 32#64) = (m18 Mh sp).getMem (sp + 1048#64 + 40#64) then
        m'.getMem (sp + 856#64) = 0#64 ∧ m'.getMem (sp + 1048#64) = (m18 Mh sp).getMem (sp + 1048#64) + 1#64 ∧
          m'.getMem (sp + 1048#64 + 32#64) = (m18 Mh sp).getMem (sp + 1048#64 + 32#64)
      else
        m'.getMem (sp + 856#64) = 1#64 ∧
          m'.getMem (sp + 856#64 + 8#64) = (m18 Mh sp).getMem
            (sp + 1048#64 + BitVec.ofNat 64 (16 + 8 * ((m18 Mh sp).getMem (sp + 1048#64)).toNat)) ∧
          m'.getMem (sp + 856#64 + 16#64) = (m18 Mh sp).getMem
            (sp + 1048#64 + BitVec.ofNat 64 (48 + 16 * ((m18 Mh sp).getMem (sp + 1048#64 + 32#64)).toNat)) ∧
          m'.getMem (sp + 856#64 + 24#64) = (m18 Mh sp).getMem
            (sp + 1048#64 + BitVec.ofNat 64 (56 + 16 * ((m18 Mh sp).getMem (sp + 1048#64 + 32#64)).toNat)) ∧
          m'.getMem (sp + 1048#64) = (m18 Mh sp).getMem (sp + 1048#64) + 1#64 ∧
          m'.getMem (sp + 1048#64 + 32#64) = (m18 Mh sp).getMem (sp + 1048#64 + 32#64) + 1#64) :
    m'.getMem (sp + 856#64) = 1#64 ∧ m'.getMem (sp + 864#64) = 0#64 ∧
      m'.getMem (sp + 872#64) = Mh.getMem (sp + 224#64) ∧ m'.getMem (sp + 880#64) = Mh.getMem (sp + 208#64) ∧
      m'.getMem (sp + 1048#64) = 1#64 ∧ m'.getMem (sp + 1080#64) = 1#64 := by
  obtain ⟨g0, g1, g2, g3, g4, g5, g6, g7, -, -⟩ := m18_get (Mh := Mh) (sp := sp)
  simp only [BitVec.add_assoc, BitVec.reduceAdd, g0, g1, g4, g5, BitVec.reduceEq, ↓reduceIte,
    BitVec.toNat_ofNat, Nat.zero_mod, Nat.mul_zero, Nat.add_zero] at h
  obtain ⟨h0, h8, h16, h24, hz, hz2⟩ := h
  rw [g2] at h8
  rw [g6] at h16
  rw [g7] at h24
  exact ⟨h0, h8, h16, h24, hz, hz2⟩

/-- **`C8` at claim `0`** past the segment, from `S725` with a variable: the heap stores into the point's buffer
(`mh8`), the zip (`m18`), `next`'s writes and result, the point's pointer at `0xc0`. -/
theorem c8_of8 (hO : Ok V L need) {v : Cut.V} {k : Cut.Bk} {lv : List Hole} {r : Reg → Word} {M : MachineState}
    (hS : S725 V v k lv r M) (hv : 0 < v.m0p.variableCount) {r' : Reg → Word} {m2 : MachineState}
    (hf : FrameW (StackW V.env V.sp (Zo8 V.sp)) (m18 (mh8 M V.sp r) V.sp) m2)
    (hpost : m2.getMem (V.sp + 856#64) = 1#64 ∧ m2.getMem (V.sp + 864#64) = 0#64 ∧
      m2.getMem (V.sp + 872#64) = (mh8 M V.sp r).getMem (V.sp + 224#64) ∧
      m2.getMem (V.sp + 880#64) = (mh8 M V.sp r).getMem (V.sp + 208#64) ∧
      m2.getMem (V.sp + 1048#64) = 1#64 ∧ m2.getMem (V.sp + 1080#64) = 1#64)
    (hst : V.env.Static m2) (hcd : m2.code = M.code)
    (h2 : r' .x2 = V.sp) (h20 : r' .x20 = M.getMem (V.sp + 840#64)) (h21 : r' .x21 = M.getMem (V.sp + 88#64))
    (h23 : r' .x23 = V.R0 .x10) (h24 : r' .x24 = r .x24) (h26 : r' .x26 = M.getMem (V.sp + 848#64))
    (h27 : r' .x27 = r .x27) :
    V.on Cut.C8 lv r' (m2.setMem (V.sp + 192#64) (M.getMem (V.sp + 840#64))) v k 0 k.bC := by
  have hfrn := hO.frn
  have hly := V.env.layout
  have hsp : V.sp.toNat + 0x620 ≤ 2 ^ 64 := by omega
  have esl : ∀ o, o < 0x620 → (V.sp + BitVec.ofNat 64 o).toNat = V.sp.toNat + o := fun o ho => hO.sl_toNat ho
  obtain ⟨hF, hrun, hsm, hm0, hpcs, ⟨hcl, hcap⟩, ⟨-, hlim⟩, ⟨hpt, hpc⟩, htr, hH⟩ := hS
  rw [hO.sl_eq] at hpt hpc
  have hpt' := hpt
  unfold EVecAtH PVecAtH at hpt'
  have hlen := hpt'.len_eq
  have eh : ∀ o, o < 24 → (V.sp + BitVec.ofNat 64 832 + BitVec.ofNat 64 o).toNat = V.sp.toNat + 832 + o :=
    fun o ho => by rw [toNat_add_ofNat (by rw [esl 832 (by decide)]; omega), esl 832 (by decide)]
  have ep : V.sp + BitVec.ofNat 64 832 + 8#64 = V.sp + 840#64 := by rw [BitVec.add_assoc]; rfl
  have el : V.sp + BitVec.ofNat 64 832 + BitVec.ofNat 64 GenF.Layouts.Vec.len = V.sp + 848#64 := by
    rw [BitVec.add_assoc]; rfl
  rw [el, List.length_replicate] at hlen
  -- the point's buffer: one block in the heap at the pointer
  obtain ⟨cap, buf, -, hle, -, hpw, hbuf, hpre⟩ := hpt'.header
  have ep' : V.sp + BitVec.ofNat 64 832 + BitVec.ofNat 64 GenF.Layouts.Vec.ptr = V.sp + 840#64 := ep
  rw [ep'] at hpw hbuf
  simp only [List.length_replicate, GenF.Layouts.E.byteSize] at hle hpw hbuf
  obtain ⟨-, b, rfl, hba, hbs⟩ := hbuf.resolve_left (by omega)
  have hbP : b ∈ k.bP := hpre.subset (List.mem_singleton_self b)
  have hbo : b ∈ k.toM ++ k.bC ++ k.bP := List.mem_append_right _ hbP
  obtain ⟨hbl, hbi⟩ := hH.fresh b hbo
  unfold InHeapB at hbi
  have h16 := le_alignSize (16 * cap)
  have hlv : ∀ c ∈ k.toM ++ k.bC ++ V.live, c ∈ lv := fun c hc => by
    rcases List.mem_append.1 hc with hc | hc
    · exact heapAt_mem8 hH (List.mem_append_left _ hc)
    · exact heapAt_sub hH c hc
  have hbn : b ∉ k.toM ++ k.bC ++ V.live := fun hm => by
    rcases List.mem_append.1 hm with hm | hm
    · have hnd := hH.nodup
      rw [List.nodup_append] at hnd
      exact hnd.2.2 b hm b hbP rfl
    · exact hbl hm
  have hbM : b ∈ lv := heapAt_mem8 hH hbo
  have hnp : ∀ y : Word, (M.getMem (V.sp + 840#64)).toNat ≤ y.toNat →
      y.toNat < (M.getMem (V.sp + 840#64)).toNat + 16 → ¬ Prot (k.toM ++ k.bC ++ V.live) [] y.toNat :=
    fun y h1 h2 ⟨c, hc, _, hm⟩ => hbn (heapAt_disj8 hH c (hlv c hc) b hbM y.toNat hm
      (by simp only [Hole.Mem, Hole.stop]; omega) ▸ hc)
  -- the two heap stores
  have e8 : (M.getMem (V.sp + 840#64) + 8#64).toNat = (M.getMem (V.sp + 840#64)).toNat + 8 :=
    toNat_add_ofNat (by omega)
  have hMh : FrameW (fun y => (M.getMem (V.sp + 840#64)).toNat ≤ y.toNat ∧
      y.toNat < (M.getMem (V.sp + 840#64)).toNat + 16) M (mh8 M V.sp r) := fun y hy => by
    unfold mh8
    rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e8]; omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]
  -- the stack stores, `next` and the store at `0xc0`
  have hW2 : FrameW (StackW V.env V.sp (Z8 V.sp)) (mh8 M V.sp r)
      (m2.setMem (V.sp + 192#64) (M.getMem (V.sp + 840#64))) := fun a ha => by
    unfold StackW Z8 at ha
    rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [esl 192 (by decide)]; omega)),
      hf a (fun h => ha (by unfold StackW Zo8 at h; omega)), m18_keep hsp (by omega)]
  have hW3 : FrameW (WS V (k.toM ++ k.bC ++ V.live) (Z8 V.sp)) M
      (m2.setMem (V.sp + 192#64) (M.getMem (V.sp + 840#64))) := fun a ha => by
    rw [hW2 a (fun h => ha (by rcases h with h | h; exact .inl h; exact .inr (.inl h))),
      hMh a (fun h => ha (.inr (.inr (.inr ⟨by omega, by omega, hnp a h.1 h.2⟩))))]
  have kw : ∀ o, o + 8 ≤ 0x620 →
      (o + 8 ≤ 0xc0 ∨ (0xc8 ≤ o ∧ o + 8 ≤ 0x358) ∨ (0x378 ≤ o ∧ o + 8 ≤ 0x418) ∨ 0x478 ≤ o) → (m2.setMem (V.sp + 192#64) (M.getMem (V.sp + 840#64))).getMem (V.sp + BitVec.ofNat 64 o) =
        M.getMem (V.sp + BitVec.ofNat 64 o) := fun o h1 h2 =>
    hW3 _ (hO.mw_frame (by rw [esl o (by omega)]; omega) (by unfold Z8; rw [esl o (by omega)]; omega))
  have k2 : ∀ o, o + 8 ≤ 0x620 → o ≠ 192 → (m2.setMem (V.sp + 192#64) (M.getMem (V.sp + 840#64))).getMem
      (V.sp + BitVec.ofNat 64 o) = m2.getMem (V.sp + BitVec.ofNat 64 o) := fun o h1 ho =>
    MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [esl o (by omega), esl 192 (by decide)]; omega))
  have km : ∀ o, o + 8 ≤ 0x620 →
      ¬ ((856 ≤ o ∧ o < 888) ∨ (1048 ≤ o ∧ o < 1056) ∨ (1080 ≤ o ∧ o < 1088)) →
      m2.getMem (V.sp + BitVec.ofNat 64 o) = (m18 (mh8 M V.sp r) V.sp).getMem (V.sp + BitVec.ofNat 64 o) :=
    fun o h1 h2 => hf _ (fun h => by unfold StackW Zo8 at h; rw [esl o (by omega)] at h; omega)
  have kM : ∀ o, o + 8 ≤ 0x620 → (mh8 M V.sp r).getMem (V.sp + BitVec.ofNat 64 o) =
      M.getMem (V.sp + BitVec.ofNat 64 o) :=
    fun o h1 => hMh _ (fun h => by simp only [esl o (by omega)] at h; omega)
  have hst3 : V.env.Static (m2.setMem (V.sp + 192#64) (M.getMem (V.sp + 840#64))) :=
    V.env.static_setMem_stack hst (by rw [esl 192 (by decide)]; omega)
  have hcd3 : (m2.setMem (V.sp + 192#64) (M.getMem (V.sp + 840#64))).code = M.code := by
    rw [MachineState.code_setMem]; exact hcd
  have hF3 := hO.fix8_keep hF hH (fun c hc => List.mem_append_left _ (List.mem_append_left _ hc)) hW3
    (fun a ha => by unfold Z8 at ha; unfold O8; omega) (fun c hc => by
      rcases List.mem_append.1 hc with hc | hc
      · exact List.mem_append_left _ (List.mem_append_left _ hc)
      · exact List.mem_append_right _ hc) h2 hst3 hcd3
  obtain ⟨w3, w2, w1, w0⟩ := hF.md.words
  rw [hO.sl_eq] at w3 w2 w1 w0
  obtain ⟨g0, g1, g2, g3, g4, g5, g6, g7, g8, g9⟩ := m18_get (Mh := mh8 M V.sp r) (sp := V.sp)
  obtain ⟨p0, p1, p2, p3, p4, p5⟩ := hpost
  -- the claims' blocks are outside the write set
  have hBC : BK M (m2.setMem (V.sp + 192#64) (M.getMem (V.sp + 840#64))) k.bC := fun y ⟨c, hc, hm⟩ => by
    have hco : c ∈ k.toM ++ k.bC ++ k.bP := List.mem_append_left _ (List.mem_append_right _ hc)
    have hi := (hH.fresh c hco).2
    unfold InHeapB at hi
    simp only [Hole.Mem, Hole.stop] at hm
    refine hW3 y ?_
    rintro (h | h | h | ⟨-, -, h⟩)
    · omega
    · unfold Z8 at h; omega
    · have := V.env.alloc_ok; unfold AllocEnv.Ok at this; omega
    · exact h ⟨c, List.mem_append_left _ (List.mem_append_right _ hc), List.not_mem_nil,
        by simp only [Hole.Mem, Hole.stop]; omega⟩
  refine ⟨hF3.md, hF3.root, ⟨hrun, by rw [hpcs]; exact Cut.pub_eq8 hsm hm0 hv, ⟨_, hsm⟩, hm0, hv, hpcs⟩,
    by decide, h23, hF3.ood, ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  -- the public point
  · have hE := evec_set08 (r .x24, r .x27) hpt (by simp; omega) (by rw [esl 832 (by decide)]; omega)
      (by rw [ep]; right; rw [esl 832 (by decide)]; omega)
    rw [ep] at hE
    rw [hO.sl_eq, pubPoint_limbs8, ← hlim]
    refine EVecAtH.keep hE hW2 ⟨?_, ?_, ?_⟩ fun c hc y h1 h2 hy => ?_
    · show ¬ StackW V.env V.sp (Z8 V.sp) (V.sp + BitVec.ofNat 64 832 + BitVec.ofNat 64 0)
      unfold StackW Z8; rw [eh 0 (by decide)]; omega
    · show ¬ StackW V.env V.sp (Z8 V.sp) (V.sp + BitVec.ofNat 64 832 + BitVec.ofNat 64 8)
      unfold StackW Z8; rw [eh 8 (by decide)]; omega
    · show ¬ StackW V.env V.sp (Z8 V.sp) (V.sp + BitVec.ofNat 64 832 + BitVec.ofNat 64 16)
      unfold StackW Z8; rw [eh 16 (by decide)]; omega
    · have hi := (hH.fresh c (List.mem_append_right _ hc)).2
      unfold InHeapB at hi
      unfold StackW Z8 at hy
      omega
  · rw [hO.sl_eq, kw 832 (by decide) (by decide)]; exact hpc
  · rw [hO.sl_eq, hO.sl_eq, kw 840 (by decide) (by decide)]; exact MachineState.getMem_setMem_eq
  · rw [h20, hO.sl_eq, kw 840 (by decide) (by decide)]
  · rw [h26, hlen]
  · rw [h24, h27]; exact hlim
  · rw [h21, hO.sl_eq, kw 88 (by decide) (by decide)]
  -- the zip
  · rw [hO.sl_eq, k2 1048 (by decide) (by decide)]; exact p4
  · rw [hO.sl_eq, k2 1056 (by decide) (by decide), km 1056 (by decide) (by decide)]; exact g1
  · rw [hO.sl_eq, k2 1064 (by decide) (by decide), km 1064 (by decide) (by decide)]; exact g2
  · rw [hO.sl_eq, k2 1072 (by decide) (by decide), km 1072 (by decide) (by decide)]; exact g3
  · rw [hO.sl_eq, k2 1080 (by decide) (by decide)]; exact p5
  · rw [hO.sl_eq, k2 1088 (by decide) (by decide), km 1088 (by decide) (by decide)]; exact g5
  · rw [hO.sl_eq, k2 1096 (by decide) (by decide), km 1096 (by decide) (by decide)]
    exact g6.trans ((kM 224 (by decide)).trans w0)
  · rw [hO.sl_eq, k2 1104 (by decide) (by decide), km 1104 (by decide) (by decide)]
    exact g7.trans ((kM 208 (by decide)).trans w2)
  · rw [hO.sl_eq, k2 1112 (by decide) (by decide), km 1112 (by decide) (by decide)]
    exact g8.trans ((kM 216 (by decide)).trans w1)
  · rw [hO.sl_eq, k2 1120 (by decide) (by decide), km 1120 (by decide) (by decide)]
    exact g9.trans ((kM 200 (by decide)).trans w3)
  -- `next`'s item
  · rw [hO.sl_eq, k2 856 (by decide) (by decide)]; exact p0
  · rw [hO.sl_eq, k2 864 (by decide) (by decide)]; exact p1
  · rw [hO.sl_eq, k2 872 (by decide) (by decide)]; exact p2.trans ((kM 224 (by decide)).trans w0)
  · rw [hO.sl_eq, k2 880 (by decide) (by decide)]; exact p3.trans ((kM 208 (by decide)).trans w2)
  -- the claims, the transcript, the heap
  · rw [List.take_zero, List.append_nil]
    refine claims_keep8 hcl ?_ ?_ ?_ hBC
    · rw [hO.sl_eq]; exact kw 808 (by decide) (by decide)
    · rw [hO.sl_eq, BitVec.add_assoc]; exact kw 816 (by decide) (by decide)
    · rw [hO.sl_eq, BitVec.add_assoc]; exact kw 824 (by decide) (by decide)
  · rw [Nat.add_zero, hrun.g.b.capTo_capT, ← hcap, hO.sl_eq]; exact kw 808 (by decide) (by decide)
  · exact hO.tr_ws (fun a ha => by unfold Z8 at ha; omega)
      (fun a ha => by unfold Z8 at ha; simp only [GenF.Layouts.Transcript.byteSize]; omega) htr hW3
      (fun c hc => List.mem_append_right _ hc)
  · exact heapAt_stk (heapAt_blk8 hH hMh fun a ha => ⟨b, hbo, by simp only [Hole.Mem, Hole.stop]; omega⟩) hW2
      (fun a ha => by unfold StackW Z8 at ha; omega)

/-- **The public point's length and buffer**: its length word (`sp + 0x350`) the variable count, at most `30`; with
a variable, its pointer (`sp + 0x348`) 8-aligned with 16 bytes inside the heap. -/
theorem ptr8 (hO : Ok V L need) {v : Cut.V} {k : Cut.Bk} {lv : List Hole} {r : Reg → Word} {M : MachineState}
    (hS : S725 V v k lv r M) :
    M.getMem (V.sp + 848#64) = BitVec.ofNat 64 v.m0p.variableCount ∧ v.m0p.variableCount ≤ 30 ∧
      (0 < v.m0p.variableCount → (M.getMem (V.sp + 840#64)).toNat % 8 = 0 ∧
        V.env.alloc.bottom ≤ (M.getMem (V.sp + 840#64)).toNat ∧
        (M.getMem (V.sp + 840#64)).toNat + 16 ≤ V.env.alloc.top) := by
  have hpt := hS.point.1
  rw [hO.sl_eq] at hpt
  unfold EVecAtH PVecAtH at hpt
  have hlen := hpt.len_eq
  have el : V.sp + BitVec.ofNat 64 832 + BitVec.ofNat 64 GenF.Layouts.Vec.len = V.sp + 848#64 := by
    rw [BitVec.add_assoc]; rfl
  rw [el, List.length_replicate] at hlen
  refine ⟨hlen, hS.model.g.b.a.vc_le8 hS.m0, fun hv => ?_⟩
  obtain ⟨cap, buf, -, hle, -, -, hbuf, hpre⟩ := hpt.header
  have ep : V.sp + BitVec.ofNat 64 832 + BitVec.ofNat 64 GenF.Layouts.Vec.ptr = V.sp + 840#64 := by
    rw [BitVec.add_assoc]; rfl
  rw [ep] at hbuf
  simp only [List.length_replicate, GenF.Layouts.E.byteSize] at hle hbuf
  obtain ⟨-, b, rfl, hba, hbs⟩ := hbuf.resolve_left (by omega)
  have hi := (hS.heap.fresh b (List.mem_append_right _ (hpre.subset (List.mem_singleton_self b)))).2
  unfold InHeapB at hi
  have := le_alignSize (16 * cap)
  omega

-- The symbolic run with `next`'s call and the panic's, and `C8`'s assembly; `ZipNextPost`'s unfolded `if` over
-- the twelve stores of `m18` nests deeper than the default recursion depth.
set_option maxHeartbeats 300000 in
set_option maxRecDepth 4000 in
set_option rv_sym.heap true in
/-- **Labels 725 to 755**: from `S725` to `C8` at claim `0`; a zero variable count to the panic at 1334. -/
theorem seg8B (hO : Ok V L need) (hK : ∀ v, K8 V v 0) {v : Cut.V} {k : Cut.Bk} {lv : List Hole}
    {r : Reg → Word} {M : MachineState} (hS : S725 V v k lv r M) : At V 1450 r M := by
  have hfr := hS.fix.md.fr
  have hp := hO.fx.ctx.hp
  have hL := hO.fx.hL
  have hfrn := hO.frn
  have hly := V.env.layout
  have hsl := V.env.stat_le_stack
  obtain ⟨nZ, hzc, hnZ⟩ := hO.callees.next
  have h2 : r .x2 = V.sp := hfr.sp.trans hO.sp_eq
  have hWs : WindowsH V.env V.top M := hO.fx.ctx.win.after hfr.code
  have hpb := hO.callees.panicBoundsCheck
  obtain ⟨hlen, hvc, hP⟩ := ptr8 hO hS
  have hsp : V.sp.toNat + 0x620 ≤ 2 ^ 64 := by omega
  have esl : ∀ o, o < 0x620 → (V.sp + BitVec.ofNat 64 o).toNat = V.sp.toNat + o := fun o ho => hO.sl_toNat ho
  have hv : M.getMem (V.sp + 848#64) ≠ 0#64 → 0 < v.m0p.variableCount := fun h => by
    rw [hlen] at h
    rcases Nat.eq_zero_or_pos v.m0p.variableCount with h0 | h0
    · rw [h0] at h; exact absurd rfl h
    · exact h0
  have e8 : 0 < v.m0p.variableCount →
      (M.getMem (V.sp + 840#64) + 8#64).toNat = (M.getMem (V.sp + 840#64)).toNat + 8 := fun h =>
    toNat_add_ofNat (by have := hP h; omega)
  unfold At Layout.Frame.At
  have hR := And.intro h2 hS.regs.1
  rv_introT hR
  rv_symTH hp stop [1512, 1680] with [hL, hnZ] using [hzc, hpb]
  · exact hfr.static
  · intro fr st r' m' hs hacc
    have h0 : v.m0p.variableCount = 0 := by
      rw [hlen] at hc
      have := congrArg BitVec.toNat hc
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
      exact this
    -- Budget note: `public_point[0]`'s bounds check (label 727) fails exactly when `MEMORY_0` has no variables,
    -- `publicFail` past step 4, a `walkFail` disjunct (`RunC.walkFail_pub8`).
    exact hO.hstop fr st r' m'
      ⟨hs, .inr (hS.model.walkFail_pub8 ⟨v.pc, v.t6, hS.sample, v.m0p, hS.m0, h0⟩)⟩ hacc
  · have := hP (hv hc); exact hWs.heap (by omega) (by omega)
  · exact (hP (hv hc)).1
  · have := hP (hv hc); exact hWs.noCodeAt (hWs.heap (by omega) (by omega)) (by decide)
  · have := hP (hv hc); exact hWs.heap (by rw [e8 (hv hc)]; omega) (by rw [e8 (hv hc)]; omega)
  · have := hP (hv hc); rw [e8 (hv hc)]; omega
  · have := hP (hv hc)
    exact (hWs.after (MachineState.code_setMem ..)).noCodeAt
      (hWs.heap (by rw [e8 (hv hc)]; omega) (by rw [e8 (hv hc)]; omega))
      (by decide)
  · have := hP (hv hc)
    have hst : V.env.Static (mh8 M V.sp r) := by
      unfold mh8
      exact V.env.static_setMem (V.env.static_setMem hfr.static (.inl (by omega))) (.inl (by rw [e8 (hv hc)]; omega))
    exact V.env.static_frameW hst (fun a ha => m18_keep hsp ha) (fun a ha => .inr (by omega))
  · exact hO.readOk (o := 1048) (n := 80) (by decide) (by decide)
  · exfalso
    have hmm := (rfl : m18 (mh8 M V.sp r) V.sp = m18 (mh8 M V.sp r) V.sp)
    conv at hmm => rhs; unfold m18 mh8
    rw [← hmm] at hret2_16
    have hpost := post8 hret2_16
    rw [hpost.1] at hc
    exact absurd hc (by decide)
  · have hmm := (rfl : m18 (mh8 M V.sp r) V.sp = m18 (mh8 M V.sp r) V.sp)
    conv at hmm => rhs; unfold m18 mh8
    rw [← hmm] at hret2_14 hret2_16 hret2_17
    have hpost := post8 hret2_16
    refine hK v k k.bC lv _ _ (c8_of8 hO hS (hv hc_1) (fun a ha => hret2_14 a fun h => ha ?_) hpost hret2_15
      (by rw [hret2_17]; simp only [m18, mh8, MachineState.code_setMem]) (Tactic.rf_get_x2 ..) (Tactic.rf_get_x20 ..)
      (Tactic.rf_get_x21 ..) (Tactic.rf_get_x23 ..) (Tactic.rf_get_x24 ..) (Tactic.rf_get_x26 ..)
      (Tactic.rf_get_x27 ..))
    unfold StackW Helpers.ZipNextOut at h
    simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf_get_x10, Tactic.rf_get_x11] at h
    unfold StackW Zo8
    rw [esl 856 (by decide), esl 1048 (by decide)] at h
    omega

/-- info: 'Rv64mc.ProofF.Walk.evec_set08' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms evec_set08

/-- info: 'Rv64mc.ProofF.Walk.pubPoint_limbs8' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pubPoint_limbs8

/-- info: 'Rv64mc.ProofF.Walk.m18_keep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms m18_keep

/-- info: 'Rv64mc.ProofF.Walk.m18_get' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms m18_get

/-- info: 'Rv64mc.ProofF.Walk.post8' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms post8

/-- info: 'Rv64mc.ProofF.Walk.c8_of8' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms c8_of8

/-- info: 'Rv64mc.ProofF.Walk.ptr8' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ptr8

/-- info: 'Rv64mc.ProofF.Walk.seg8B' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms seg8B

end Rv64mc.ProofF.Walk
