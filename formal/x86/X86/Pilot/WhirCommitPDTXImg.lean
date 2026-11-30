module

public import X86.Pilot.WhirCommitPDTXE1
public import X86.Pilot.ImageFacts
public import X86.Pilot.EndGateMem
public import X86.Pilot.PushKit

/-!
# `butterfly`'s table and `done`'s vtable from the loaded image

`Bfly` and `Vt` at every entry (`bflyOk_of`, `vtOk_of`): their bytes from `Pre.img`, their apartness from the window
and the registry from `Pre.imgSep`, not wrapping from their labels below `2^32`.
-/

namespace X86.Pilot.WhirCommit

open X86 X86.Sym X86.Alloc X86.AllocModel

@[expose] public section

/-- The bytes directives fill are data memory. -/
theorem dirs_mapped [Labels] {d : DataMem} :
    ∀ {ds : List Directive} {a : Int64}, DirsAt d a ds → Mapped d a.toBitVec (usizes ds)
  | [], _, _, i, hi => by simp [usizes] at hi
  | .label _ :: ds, a, h, i, hi => dirs_mapped (ds := ds) h i (by simpa [usizes, usize] using hi)
  | .byteArray arr :: ds, a, ⟨h1, h2⟩, i, hi => by
    simp only [usizes, List.map_cons, List.sum_cons, usize] at hi
    by_cases hlt : i < arr.size
    · rw [h1 i (by simpa using hlt)]; rfl
    · have := dirs_mapped h2 (i - arr.size) (by simp only [usizes]; omega)
      rwa [toBitVec_add_ofNat, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_sub_cancel' (by omega)] at this
  | .word n e :: ds, a, ⟨h1, h2⟩, i, hi => by
    simp only [usizes, List.map_cons, List.sum_cons, usize] at hi
    by_cases hlt : i < n
    · rw [h1 i (by simpa [leBytesOf] using hlt)]; rfl
    · have := dirs_mapped h2 (i - n) (by simp only [usizes]; omega)
      rwa [toBitVec_add_ofNat, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_sub_cancel' (by omega)] at this
  | .instr _ :: _, _, h, _, _ => h.elim

section
variable [XHost] [AllocModel]

/-- A byte of an item of the image is not in `ImgR`. -/
theorem img_out {SX : Nat} {m : MachineData} (hpre : Pre SX m) {l : Label} {n : Nat}
    (hc : (X86.Code.image.find l).any (fun p => decide (n ≤ usizes p.1)) = true) {i : Nat} (hi : i < n) :
    ¬ImgR SX m ((Labels.label l).toBitVec + BitVec.ofNat 64 i) := by
  cases hf : X86.Code.image.find l with
  | none => rw [hf] at hc; simp at hc
  | some p =>
    obtain ⟨ds, a⟩ := p
    rw [hf] at hc
    have hn : n ≤ usizes ds := by simpa using hc
    exact DataTree.All.find hpre.imgSep hf i (by omega)

/-- An item of the image apart from a range inside `ImgR`. -/
theorem img_apart {SX : Nat} {m : MachineData} (hpre : Pre SX m) {l : Label} {n : Nat}
    (hc : (X86.Code.image.find l).any (fun p => decide (n ≤ usizes p.1)) = true) (hn : 0 < n) {a : BitVec 64}
    {k : Nat} (hnw : NoWrap a k) (hk : 0 < k) (hR : ∀ q, InRange a k q → ImgR SX m q) :
    Apart (Labels.label l).toBitVec n a k :=
  Or.symm (PushKit.apart_of_out hnw hk hn fun _ hi hin => img_out hpre hc hi (hR _ hin))

/-- **`butterfly`'s table at every entry.** -/
theorem bflyOk_of {SX : Nat} (hsz : 0 < size)
    (hbL : (Labels.label NttButterfly.tblL).toBitVec.toNat < 2 ^ 32) : BflyOk SX := fun m hpre => by
  have hb : BytesAt m.dmem Lay.tbl ImageFacts.gSpill := Loaded.bytesAt hpre.img (by decide +kernel)
  obtain ⟨g0, g1⟩ := ImageFacts.gSpill_words hb
  have hc : (X86.Code.image.find NttButterfly.tblL).any (fun p => decide (16 ≤ usizes p.1)) = true := by
    decide +kernel
  refine ⟨Mapped.of_bytesAt hb, ?_, img_apart hpre hc (by decide) hpre.wNw (by omega) fun _ h => .inl h,
    img_apart hpre hc (by decide) base_nw hsz fun _ h => .inr (.inl h), g0, g1⟩
  show (Labels.label NttButterfly.tblL).toBitVec.toNat + 16 ≤ 2 ^ 64
  omega

/-- **`done`'s vtable at every entry.** -/
theorem vtOk_of {SX : Nat} (hsz : 0 < size) (hvL : (Labels.label vtL).toBitVec.toNat < 2 ^ 32) : VtOk SX :=
  fun m hpre => by
  have hd : DirsAt m.dmem (Labels.label vtL) X86.Code.Data.d185 := Loaded.dirsAt hpre.img (by decide +kernel)
  have hc : (X86.Code.image.find vtL).any (fun p => decide (48 ≤ usizes p.1)) = true := by decide +kernel
  have hM : Mapped m.dmem (Labels.label vtL).toBitVec 48 := dirs_mapped hd
  have hs := EndGate.DirsAt.split (xs := X86.Code.Data.d185.take 4) (ys := X86.Code.Data.d185.drop 4)
    (by decide +kernel) (by rw [List.take_append_drop]; exact hd)
  have e4 : usizes (X86.Code.Data.d185.take 4) = 40 := by decide +kernel
  have hw := ImageFacts.DirsAt.words (ls := [TfB.clL]) hs.2 0 (by decide)
  rw [e4, toBitVec_add_ofNat, BitVec.add_assoc, ← BitVec.ofNat_add] at hw
  refine ⟨hM, ?_, img_apart hpre hc (by decide) hpre.wNw (by omega) fun _ h => .inl h,
    img_apart hpre hc (by decide) base_nw hsz fun _ h => .inr (.inl h), hw⟩
  show (Labels.label vtL).toBitVec.toNat + 48 ≤ 2 ^ 64
  omega

end

end

end X86.Pilot.WhirCommit
