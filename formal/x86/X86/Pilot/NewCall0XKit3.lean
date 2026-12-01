module

public import X86.Pilot.NewCall0XKit2

/-!
# `__aggregate_with`'s witness task (`New_call`): a leanXMSS slot's result from its hints

The hints at `v` as the slot's words (`hintsW_of`: `HintsAt` is `HintsW` of its header's words), the slot's blocks
among the hints' (`blkW_sub`), the streams after the last push (`hs_end`, `hsL_one`), the codewords' result (`lx_some`).
-/

namespace X86.Pilot.NewCall0XKit3

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.ADCallees X86.Pilot.NewCall0XModel
  X86.Pilot.NewCall0XCuts

@[expose] public section

theorem byte0_merge (x : BitVec 64) (n : Nat) (hn : n < 256) :
    (BinOp.apply .merge .W8 x (BitVec.ofNat 64 n)).toNat % 256 = n := by
  have h := byteOf_merge_lo x (BitVec.ofNat 64 n) .W8 (t := 0) (by decide)
  simp only [BinOp.apply]
  have e : ∀ y : BitVec 64, (byteOf y 0).toNat = y.toNat % 256 := fun y => by
    rw [byteOf_mod]
    simp
  rw [← e, h, e, BitVec.toNat_ofNat]
  omega

variable [XHostV]

theorem hsL_one (d : DataMem) (T : BitVec 64) :
    hsL d T 1 = chP d T 0 (midH d T 0 (xL d T 0) (hsL d T 0)) 58 := by
  simp only [hsL, xL, ite_true, Nat.one_ne_zero, ite_false, layerHs_eq]

theorem hs_end (d : DataMem) (T : BitVec 64) :
    chP d T 1 (midH d T 1 (xL d T 1) (hsL d T 1)) 58 = layerHs d T 1 (dgT d T) (layerHs d T 0 (dgB d T) (hs0 d T)) := by
  simp only [hsL, xL, Nat.one_ne_zero, ite_false, layerHs_eq]

theorem lx_some {d : DataMem} {T : BitVec 64} (h0 : WotsCodeword.isCodeword (dgB d T) = true)
    (h1 : WotsCodeword.isCodeword (dgT d T) = true) :
    lxHs d T = some (layerHs d T 1 (dgT d T) (layerHs d T 0 (dgB d T) (hs0 d T))) := by
  simp only [lxHs, h0, h1, Bool.and_self, ite_true]

variable [AllocModel]

omit [XHostV] in
/-- **The hints at `v` are `HintsW` of their header's words.** -/
theorem hintsW_of {d : DataMem} {v : BitVec 64} {hs : List Strm} (h : HintsAt d v hs) :
    HintsW d (word d v) (ptrAt d v) (word d (v + BitVec.ofNat 64 16)) hs := by
  obtain ⟨hV, hl, he⟩ := h
  exact ⟨hV.le, hV.capOk, fun hc => by
    obtain ⟨a, b, c, e, f, -⟩ := hV.own hc
    exact ⟨a, b, c, e, f⟩, hl, fun i hi => he i hi⟩

omit [XHostV] [AllocModel] in
/-- **The slot's blocks are the hints' nonempty ones.** -/
theorem blkW_sub {d : DataMem} {v : BitVec 64} {hs : List Strm} {x : BitVec 64 × Nat}
    (hx : x ∈ hBlksW d (word d v) (ptrAt d v) hs.length fun j => (hs.getD j ([], [])).2.length) :
    x ∈ hBlksOf d v hs ∧ x.2 ≠ 0 := by
  obtain ⟨hx, hne⟩ := List.mem_filter.mp hx
  have hne' : x.2 ≠ 0 := by simpa using hne
  refine ⟨?_, hne'⟩
  rcases List.mem_cons.mp hx with rfl | hx
  · have hc : capAt d v ≠ 0 := fun h0 => hne' (by simp only [capAt] at h0; simp [h0])
    show _ ∈ blkR d v 48 :: _
    refine List.mem_cons.mpr (.inl ?_)
    simp only [blkR, blkAt, hc, ite_false]
    rfl
  · exact List.mem_cons_of_mem _ hx

end

end X86.Pilot.NewCall0XKit3
