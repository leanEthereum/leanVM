module

public import X86Bridge.PinChildRoomM

/-!
# The layout holds a child's values

`holds_room`: a machine with RDI at `2 ^ 42`, the image loaded and `lay nT iv kb pi pv` written from `2 ^ 42` holds the
values at slot 0 (`Node.Holds`): every word `TaskH`'s and `proofOf`'s reads find is the layout's (`lay_parts`, then
`word_at` per field), and every range `chRd` names lies in the layout.
-/

@[expose] public section

namespace X86Bridge.Pin

open X86
open X86.Pilot.NodeAggModel (ProofV)
open X86.Pilot.ToBytes (Path)
open X86.Pilot.FieldPowers (lo hi)
open X86.Model.Aggregation.Node (Holds chRd)

section
variable {d : DataMem} {nT : ℕ} {iv : List UInt8} {kb : ℕ} {pi : List X86.Model.V} {pv : ProofV}

/-- **The layout's parts at their addresses.** -/
structure Parts (d : DataMem) (nT : ℕ) (iv : List UInt8) (kb : ℕ) (pi : List X86.Model.V) (pv : ProofV) : Prop where
  cl : BytesAt d (aN 0) clB
  piH : BytesAt d (aN 64) piHdr
  piE : BytesAt d (aN 96) (piEl pi)
  kbW : BytesAt d (aN 128) (wl [BitVec.ofNat 64 kb])
  nTW : BytesAt d (aN 376) (wl [BitVec.ofNat 64 nT])
  ivB : BytesAt d (aN 384) iv
  g : BytesAt d (aN 256) (gRec nT iv)
  ch : BytesAt d (aN 512) (chRec pv)
  pr : BytesAt d (aN 624) (prRec pv)
  hd : BytesAt d (aN 1024) (blocks 8 24 (hdr pv))
  st : BytesAt d (aN 4096) (strB pv)
  pa : BytesAt d (aN 135168) (pathsB pv)
  le : BytesAt d (aN 266240) (leavesB pv)
  sb : BytesAt d (aN 2363392) (sibsB pv)

theorem lay_parts (h : BytesAt d (aN 0) (lay nT iv kb pi pv)) (hiv : iv.length = 32) (hf : Fits pv) :
    Parts d nT iv kb pi pv := by
  have hst := hf.st
  have h' := h
  simp only [lay, List.append_assoc] at h'
  obtain ⟨hH, r1⟩ := segA (o' := 4096) h' (by rw [head_len nT iv kb pi pv hiv]; omega) (by norm_num)
  obtain ⟨hS, r2⟩ := segA (o' := 135168) r1 (by rw [strB_len]; omega) (by norm_num)
  obtain ⟨hP, r3⟩ := splitA (o' := 266240) r2 (by rw [pathsB, blocks_length (paths_len hf)])
  obtain ⟨hL, hB⟩ := splitA (o' := 2363392) r3 (by rw [leavesB, blocks_length (leaves_len hf)])
  simp only [head, List.append_assoc] at hH
  obtain ⟨h1, q1⟩ := segA (o' := 64) hH (by simp [clB, wl_length]) (by norm_num)
  obtain ⟨h2, q2⟩ := segA (o' := 96) q1 (by simp [piHdr, wl_length]) (by norm_num)
  obtain ⟨h3, q3⟩ := segA (o' := 128) q2 (by rw [piEl_len]) (by norm_num)
  obtain ⟨h4, q4⟩ := segA (o' := 256) q3 (by simp [wl_length]) (by norm_num)
  obtain ⟨h5, q5⟩ := segA (o' := 512) q4 (by simp [gRec, wl_length, hiv]) (by norm_num)
  obtain ⟨h6, h7⟩ := segA (o' := 1024) q5 (by simp [chRec, prRec, wl_length]) (by norm_num)
  have h5' := h5
  simp only [gRec, List.append_assoc] at h5'
  obtain ⟨-, g1⟩ := splitA (o' := 376) h5' (by simp)
  obtain ⟨g2, g3⟩ := splitA (o' := 384) g1 (by simp [wl_length])
  obtain ⟨-, g4⟩ := splitA (o' := 624) h6 (by simp)
  exact ⟨h1, h2, h3, h4, g2, g3, h5, h6, g4, h7, hS, hP, hL, hB⟩

theorem hdr_words (P : Parts d nT iv kb pi pv) {k : ℕ} (hk : k < 8) :
    word d (aN 1024 + BitVec.ofNat 64 (24 * k) + 8#64) = aN (135168 + k * 16384) ∧
      word d (aN 1024 + BitVec.ofNat 64 (24 * k) + 16#64) = BitVec.ofNat 64 (phK pv k).length := by
  have h := blockA (hdr_len pv) P.hd hk rfl
  have e : aN 1024 + BitVec.ofNat 64 (24 * k) = aN (1024 + k * 24) := aN_add (by ring)
  rw [e]
  exact ⟨word_at h 1 (by simp) (aN_add rfl), word_at h 2 (by simp) (aN_add rfl)⟩

/-- Path `j` of phase `k`'s record. -/
theorem rec_at (P : Parts d nT iv kb pi pv) (hf : Fits pv) {k j : ℕ} (hk : k < 8) (hj : j < (phK pv k).length) :
    BytesAt d (aN (135168 + k * 16384 + j * 56)) (pathRec pv k j) :=
  blockA (pathRec_len pv k) (blockA (paths_len hf) P.pa hk rfl) hj rfl

theorem rec_addr (k j : ℕ) :
    aN (135168 + k * 16384) + BitVec.ofNat 64 (56 * j) = aN (135168 + k * 16384 + j * 56) := aN_add (by ring)

/-- Path `j` of phase `k`'s record's words. -/
theorem rec_words (P : Parts d nT iv kb pi pv) (hf : Fits pv) {k j : ℕ} (hk : k < 8) (hj : j < (phK pv k).length) :
    word d (aN (135168 + k * 16384) + BitVec.ofNat 64 (56 * j) + 8#64) = aN (leafA k j) ∧
      word d (aN (135168 + k * 16384) + BitVec.ofNat 64 (56 * j) + 16#64) =
        BitVec.ofNat 64 (pthK pv k j).leaf.length ∧
      word d (aN (135168 + k * 16384) + BitVec.ofNat 64 (56 * j) + 32#64) = aN (sibA k j) ∧
      word d (aN (135168 + k * 16384) + BitVec.ofNat 64 (56 * j) + 40#64) =
        BitVec.ofNat 64 (pthK pv k j).sibs.length ∧
      word d (aN (135168 + k * 16384) + BitVec.ofNat 64 (56 * j) + 48#64) = BitVec.ofNat 64 (pthK pv k j).idx := by
  have hr := rec_at P hf hk hj
  rw [rec_addr]
  exact ⟨word_at hr 1 (by simp) (aN_add rfl), word_at hr 2 (by simp) (aN_add rfl),
    word_at hr 4 (by simp) (aN_add rfl), word_at hr 5 (by simp) (aN_add rfl), word_at hr 6 (by simp) (aN_add rfl)⟩

theorem leaf_at (P : Parts d nT iv kb pi pv) (hf : Fits pv) {k j : ℕ} (hk : k < 8) (hj : j < 256) :
    BytesAt d (aN (leafA k j)) (wl (pthK pv k j).leaf) :=
  blockA (leaf_len hf k) (blockA (leaves_len hf) P.le hk rfl) hj rfl

theorem sib_at (P : Parts d nT iv kb pi pv) (hf : Fits pv) {k j : ℕ} (hk : k < 8) (hj : j < 256) :
    BytesAt d (aN (sibA k j)) (blocks (pthK pv k j).sibs.length 32 fun s => (pthK pv k j).sibs.getD s []) :=
  blockA (sib_len hf k) (blockA (sibs_len hf) P.sb hk rfl) hj rfl

/-- **Path `j` of phase `k`** as `ToBytes.pathAt` reads it. -/
theorem path_room (P : Parts d nT iv kb pi pv) (hf : Fits pv) {k j : ℕ} (hk : k < 8) (hj : j < (phK pv k).length) :
    X86.Pilot.ToBytes.pathAt d (aN (135168 + k * 16384) + BitVec.ofNat 64 (56 * j)) = pthK pv k j := by
  have hj256 : j < 256 := lt_of_lt_of_le hj (hf.ph k)
  obtain ⟨w8, w16, w32, w40, w48⟩ := rec_words P hf hk hj
  have hl := leaf_at P hf hk hj256
  have hs := sib_at P hf hk hj256
  unfold X86.Pilot.ToBytes.pathAt
  rw [w8, w16, w32, w40, w48, toNat_ofNat_lt (hf.idx k j), toNat_ofNat_lt (by have := hf.leaf k j; omega),
    toNat_ofNat_lt (by have := hf.sibs k j; omega)]
  show _ = X86.Pilot.ToBytes.Path.mk (pthK pv k j).idx (pthK pv k j).leaf (pthK pv k j).sibs
  congr 1
  · apply List.ext_getElem (by simp)
    intro i h1 h2
    simp only [List.getElem_map, List.getElem_range]
    exact word_at hl i h2 (aN_add rfl)
  · apply List.ext_getElem (by simp)
    intro i h1 h2
    simp only [List.getElem_map, List.getElem_range]
    have hb := blockA (hf.sib k j) hs h2 rfl
    have e := X86.Pilot.EndGate.bytesOf_of_bytesAt hb
    rw [hf.sib32 k j i h2, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some] at e
    rw [aN_add (show sibA k j + 32 * i = sibA k j + i * 32 by ring), e]

/-- **`proofOf` reads the proof** at child 0's proof record. -/
theorem proof_room (P : Parts d nT iv kb pi pv) (hf : Fits pv) :
    X86.Pilot.NodeAggCallees.proofOf d (aN 624) = pv := by
  have p8 : word d (aN 624 + 8#64) = aN 4096 := word_at P.pr 1 (by simp) (aN_add rfl)
  have p16 : word d (aN 624 + 16#64) = BitVec.ofNat 64 pv.stream.length := word_at P.pr 2 (by simp) (aN_add rfl)
  have p32 : word d (aN 624 + 32#64) = aN 1024 := word_at P.pr 4 (by simp) (aN_add rfl)
  have p40 : word d (aN 624 + 40#64) = BitVec.ofNat 64 pv.phases.length := word_at P.pr 5 (by simp) (aN_add rfl)
  have hs := hf.st
  have hn := hf.nph
  simp only [X86.Pilot.NodeAggCallees.proofOf, p8, p16, p32, p40, toNat_ofNat_lt (show pv.stream.length < 2 ^ 64 by
    omega), toNat_ofNat_lt (show pv.phases.length < 2 ^ 64 by omega)]
  show ProofV.mk _ _ = ProofV.mk pv.stream pv.phases
  congr 1
  · apply List.ext_getElem (by simp [X86.Pilot.NodeAggCallees.pairsAt])
    intro i h1 h2
    have hb := blockA (fun _ => by simp [wl_length]) P.st h2 rfl
    have e0 : word d (aN (4096 + i * 16)) = (pv.stream.getD i (0, 0)).1 := word_at hb 0 (by simp) rfl
    have e1 : word d (aN (4096 + i * 16 + 8 * 1)) = (pv.stream.getD i (0, 0)).2 := word_at hb 1 (by simp) rfl
    simp only [X86.Pilot.NodeAggCallees.pairsAt, List.getElem_map, List.getElem_range]
    rw [aN_add (show 4096 + 16 * i = 4096 + i * 16 by ring),
      aN_add (show 4096 + (16 * i + 8) = 4096 + i * 16 + 8 * 1 by ring), e0, e1, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem h2, Option.getD_some]
  · apply List.ext_getElem (by simp)
    intro k h1 h2
    have hk8 : k < 8 := by omega
    obtain ⟨w1, w2⟩ := hdr_words P hk8
    have hph : phK pv k = pv.phases[k] := by
      rw [phK, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some]
    simp only [List.getElem_map, List.getElem_range]
    rw [w1, w2, toNat_ofNat_lt (by have := hf.ph k; omega)]
    apply List.ext_getElem (by simp [hph])
    intro j g1 g2
    simp only [List.getElem_map, List.getElem_range]
    rw [path_room P hf hk8 (by rw [hph]; exact g2), pthK, hph, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem g2, Option.getD_some]

/-- **A machine with the layout holds the values at slot 0.** -/
theorem holds_room {hHost : XHost} {m : MachineData} (himg : X86.Code.ImageLoaded m)
    (hcl : X86.Pilot.NewCall0Model.clOf m = aN 0) (hb : BytesAt m.dmem (aN 0) (lay nT iv kb pi pv))
    (hnT : nT < 2 ^ 64) (hiv : iv.length = 32) (hkb : kb < 2 ^ 64) (hpi : pi.length = 2) (hf : Fits pv) :
    Holds m 0 nT iv kb pi pv := by
  have P := lay_parts hb hiv hf
  have cw : ∀ (o : ℕ) (i : ℕ) (hi : i < 6), o = 8 * i →
      X86.Pilot.NewCall0Model.cw m o = [0, aN 64, aN 512, 0, aN 256, aN 128][i] := fun o i hi ho => by
    show word m.dmem (X86.Pilot.NewCall0Model.clOf m + BitVec.ofNat 64 o) = _
    rw [hcl]
    exact word_at P.cl i (by simpa using hi) (aN_add (by omega))
  have c8 : X86.Pilot.NewCall0Model.cw m 8 = aN 64 := cw 8 1 (by decide) rfl
  have c16 : X86.Pilot.NewCall0Model.cw m 16 = aN 512 := cw 16 2 (by decide) rfl
  have c32 : X86.Pilot.NewCall0Model.cw m 32 = aN 256 := cw 32 4 (by decide) rfl
  have c40 : X86.Pilot.NewCall0Model.cw m 40 = aN 128 := cw 40 5 (by decide) rfl
  have hgA : X86.Pilot.NodeAggCallees.TaskH.gA m = aN 256 := c32
  have hpiA : X86.Pilot.NodeAggCallees.TaskH.piA m 0 = aN 96 := by
    show word m.dmem (X86.Pilot.NewCall0Model.cw m 8 + BitVec.ofNat 64 8) + BitVec.ofNat 64 (32 * 0) = _
    rw [c8, word_at P.piH 1 (by simp) (aN_add rfl)]
    exact aN_add rfl
  have hchA : X86.Pilot.NodeAggCallees.TaskH.chA m 0 = aN 512 := by
    show X86.Pilot.NewCall0Model.cw m 16 + BitVec.ofNat 64 (160 * 0) = _
    rw [c16]
    exact aN_add rfl
  have hprA : X86.Pilot.NodeAggCallees.TaskH.prA m 0 = aN 624 := by
    show X86.Pilot.NodeAggCallees.TaskH.chA m 0 + 112#64 = _
    rw [hchA]
    exact aN_add rfl
  have hpv := proof_room P hf
  have hs := hf.st
  have hn := hf.nph
  refine ⟨himg, fun r hr => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [chRd, List.mem_cons] at hr
    rw [hgA, c40, c8, hpiA, hchA, hprA] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | hr
    · have := Mapped.of_bytesAt P.g
      rwa [show (gRec nT iv).length = 160 by simp [gRec, wl_length, hiv]] at this
    · exact Mapped.of_bytesAt P.kbW
    · exact Mapped.of_bytesAt P.piH
    · have := Mapped.of_bytesAt P.piE
      rwa [piEl_len] at this
    · have := Mapped.of_bytesAt P.ch
      rwa [show (chRec pv).length = 160 by simp [chRec, prRec, wl_length]] at this
    · have p8 : word m.dmem (aN 624 + 8#64) = aN 4096 := word_at P.pr 1 (by simp) (aN_add rfl)
      have p16 : word m.dmem (aN 624 + 16#64) = BitVec.ofNat 64 pv.stream.length :=
        word_at P.pr 2 (by simp) (aN_add rfl)
      have p32 : word m.dmem (aN 624 + 32#64) = aN 1024 := word_at P.pr 4 (by simp) (aN_add rfl)
      have p40 : word m.dmem (aN 624 + 40#64) = BitVec.ofNat 64 pv.phases.length :=
        word_at P.pr 5 (by simp) (aN_add rfl)
      simp only [X86.Pilot.NodeAggCallees.proofFoot, p8, p16, p32, p40, List.mem_cons, List.mem_flatMap,
        List.mem_range, toNat_ofNat_lt (show pv.stream.length < 2 ^ 64 by omega),
        toNat_ofNat_lt (show pv.phases.length < 2 ^ 64 by omega)] at hr
      rcases hr with rfl | rfl | rfl | ⟨k, hk, hr⟩
      · have := Mapped.of_bytesAt P.pr
        rwa [show (prRec pv).length = 48 by simp [prRec, wl_length]] at this
      · have := Mapped.of_bytesAt P.st
        rwa [strB_len] at this
      · refine mapped_le (Mapped.of_bytesAt P.hd) ?_
        rw [blocks_length (hdr_len pv)]
        omega
      · have hk8 : k < 8 := by omega
        obtain ⟨w1, w2⟩ := hdr_words P hk8
        rw [w1, w2, toNat_ofNat_lt (by have := hf.ph k; omega)] at hr
        rcases hr with rfl | ⟨j, hj, hr⟩
        · show Mapped m.dmem (aN (135168 + k * 16384)) (56 * (phK pv k).length)
          have := Mapped.of_bytesAt (blockA (o' := 135168 + k * 16384) (paths_len hf) P.pa hk8 rfl)
          rwa [blocks_length (pathRec_len pv k), Nat.mul_comm (phK pv k).length 56] at this
        · have hj256 : j < 256 := lt_of_lt_of_le hj (hf.ph k)
          obtain ⟨v8, v16, v32, v40, -⟩ := rec_words P hf hk8 hj
          rw [v8, v16, v32, v40, toNat_ofNat_lt (by have := hf.leaf k j; omega),
            toNat_ofNat_lt (by have := hf.sibs k j; omega)] at hr
          simp only [List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl
          · have := Mapped.of_bytesAt (leaf_at P hf hk8 hj256)
            rwa [wl_length] at this
          · have := Mapped.of_bytesAt (sib_at P hf hk8 hj256)
            rwa [blocks_length (hf.sib k j), Nat.mul_comm (pthK pv k j).sibs.length 32] at this
  · show (word m.dmem (X86.Pilot.NodeAggCallees.TaskH.gA m + 120#64)).toNat = nT
    have e : word m.dmem (aN 376) = BitVec.ofNat 64 nT := word_at P.nTW 0 (by simp) rfl
    rw [hgA, aN_add (show 256 + 120 = 376 by norm_num), e, toNat_ofNat_lt hnT]
  · show X86.Pilot.ADCallees.bytesAt m.dmem (X86.Pilot.NodeAggCallees.TaskH.gA m + 128#64) 32 = iv
    rw [hgA, aN_add (show 256 + 128 = 384 by norm_num), ← hiv]
    exact X86.Pilot.NewCall0XKit4.bytesAt_of P.ivB
  · show (word m.dmem (X86.Pilot.NewCall0Model.cw m 40)).toNat = kb
    have e : word m.dmem (aN 128) = BitVec.ofNat 64 kb := word_at P.kbW 0 (by simp) rfl
    rw [c40, e, toNat_ofNat_lt hkb]
  · rw [hpiA]
    apply List.ext_getElem (by simp [X86.Pilot.ADCallees.elV, hpi])
    intro t h1 h2
    have hb := blockA (fun _ => by simp [wl_length]) P.piE (show t < 2 by omega) rfl
    simp only [X86.Pilot.ADCallees.elV, List.getElem_map, List.getElem_range]
    show word m.dmem (aN 96 + BitVec.ofNat 64 (16 * t) + BitVec.ofNat 64 8) ++
      word m.dmem (aN 96 + BitVec.ofNat 64 (16 * t)) = pi[t]
    have e1 : word m.dmem (aN (96 + t * 16) + BitVec.ofNat 64 8) = hi (pi.getD t 0) :=
      word_at hb 1 (by simp) (aN_add rfl)
    have e0 : word m.dmem (aN (96 + t * 16)) = lo (pi.getD t 0) := word_at hb 0 (by simp) rfl
    rw [aN_add (show 96 + 16 * t = 96 + t * 16 by ring), e1, e0]
    show hi (pi.getD t 0) ++ lo (pi.getD t 0) = pi[t]
    rw [hi_lo, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some]
  · rw [hprA]
    exact hpv

end

end X86Bridge.Pin

end
