module

public import X86.Auto.LinkCallK
public import X86.Spec.Bytes

/-!
# `Mem::link` by autoproof: a range of the `Mem`'s blocks as a heap range

`slotOK`: a range inside a block of the `Mem` at an effect from the entry is what `At2H.outToHeap` asks (not
wrapping, data memory, apart from the callees' window, the registry, the frame and the header) and not data memory at
the erased entry (`At2H.heapToOut`'s `J1.bytes`). `ev_loadN`, `wordN_leaf`: a template's and a leaf's narrow loads.
-/

namespace X86.Auto.Link

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.ExecPages X86.Pilot.PushKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsMemCall X86.Pilot.ExecScalarsCuts
open X86.Pilot.ExecScalarsMemSpec X86.Pilot.ExecScalarsLink X86.Pilot.PBits X86.Pilot.ExecScalarsRead

@[expose] public section

variable [AllocModel] {m : MachineData}

/-- **A range of a block of the `Mem`** at an effect from the entry, as a heap range. -/
theorem slotOK (hpre : Pre m) {d : MachineData} {mw : MemW} (he : Ef m (MOf m) d mw) {b : BitVec 64 × Nat}
    (hb : b ∈ memBlocks d.dmem (MOf m))
    {x : BitVec 64} {l : Nat} (hw : Within x l b.1 b.2) (hl : 0 < l) :
    NoWrap x l ∧ Mapped d.dmem x l ∧ (∀ o ∈ OA m, Apart x l o.1 o.2) ∧
      Apart x l (rspOf m - BitVec.ofNat 64 96) 104 ∧ Apart x l (MOf m) 144 ∧
      (∀ i < l, (E0 m).dmem.get? (x + BitVec.ofNat 64 i) = none) := by
  have hM := hpre.1.memAt
  have hb0 : b.2 ≠ 0 := by unfold Within at hw; omega
  obtain ⟨bm, bn⟩ := he.inv.own b hb hb0
  have xn := nowrap_within hw bn
  have xm := mapped_within hw bn bm
  have hin : ∀ i < l, InMem d.dmem (MOf m) (x + BitVec.ofNat 64 i) := fun i hi =>
    ⟨b, hb, by
      unfold Within at hw
      unfold NoWrap at xn bn
      rw [X86.Sym.inRange_iff bn, X86.Sym.toNat_add_ofNat _ _ (by omega)]
      omega⟩
  have hap : ∀ {y : BitVec 64} {n : Nat}, NoWrap y n → 0 < n →
      (∀ q, InRange y n q → ¬InMem d.dmem (MOf m) q) → Apart x l y n := fun hy hn h =>
    apart_symm (apart_of_out hy hn hl fun i hi hq => h _ hq (hin i hi))
  obtain ⟨e0, -, hsp, hn⟩ := frame hpre
  refine ⟨xn, xm, fun o ho => ?_, ?_, ?_, fun i hi => ?_⟩
  · have honw := (allocWin hpre).onw o ho
    have ho' := ho
    simp only [OA, allocO, List.mem_cons, List.not_mem_nil, or_false] at ho'
    rcases ho' with rfl | rfl
    · exact hap honw (by rw [cW_eq]; omega) fun q hq hm => oa_out hpre he ⟨_, ho, hq⟩ hm
    · exact apart_within hw (he.inv.gh b hb hb0)
  · have n1 : NoWrap (rspOf m - BitVec.ofNat 64 96) 104 := by unfold NoWrap; omega_only [e0, hn, hsp]
    exact hap n1 (by decide) fun q hq hm => Ef.winOut hM he (frameWin hpre hq) hm
  · exact hap hM.hNw (by decide) fun q hq hm => by
      obtain ⟨b', hb', hq'⟩ := hm
      exact (Ef.blkOut hM he hb' hq').2 hq
  · show (eraseM m _).dmem.get? _ = none
    rw [eraseM_get]
    split
    · rfl
    · rename_i hx
      obtain ⟨b', hb', hq'⟩ := hin i hi
      obtain ⟨hk, e⟩ := inRange_eq hq'
      rcases he.new b' hb' _ hk with h | h
      · rw [e] at h; exact absurd h hx
      · rw [e] at h; exact h

omit [AllocModel] in
/-- A template's narrow load, read from memory. -/
theorem ev_loadN [XHostV] {k : Nat} {c : X86.Cfg.Cut} {g : Nat → BitVec 64} {d : MachineData} {r o w : Nat}
    {b : BitVec 64} {n : Nat} (hb : (c.regions g)[r]? = some (b, n)) (hmap : Mapped d.dmem b n) (ho : o + w ≤ n) :
    (Sym.load r o w).eval (c.envAt k g d) = wordN d.dmem (b + BitVec.ofNat 64 o) w :=
  load_eqN hb hmap ho

omit [AllocModel] in
/-- A leaf's narrow word: its symbolic load. -/
theorem wordN_leaf [Labels] {env : Env} {S : SState} {d : MachineData} (hm : Match env S d) (hwf : env.WF)
    {r o n : Nat} {b : BitVec 64} {sz : Nat} (hb : env.regions[r]? = some (b, sz)) (hle : o + n ≤ sz) (hn : n ≤ 8) :
    wordN d.dmem (b + BitVec.ofNat 64 o) n = (loadSym S.mem r o n).eval env := by
  have h := hm.loadSym hwf hb hle hn
  unfold wordN
  rw [h.1]
  simp


omit [AllocModel] in
/-- A `u32` stored as a word, read as 4 bytes. -/
theorem wordN4_ofW {d : DataMem} {a : BitVec 64} (hm : Mapped d a 8) {v : Nat} (hv : v < 2 ^ 32)
    (h : word d a = BitVec.ofNat 64 v) : wordN d a 4 = BitVec.ofNat 64 v := by
  have h1 := X86.Sym.loadInt_of_get? d a 4 (fun i => (d.get? (a + BitVec.ofNat 64 i)).getD 0) fun i hi => by
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (hm i (by omega))
    rw [hb]
    rfl
  have b0 := byteOf_word hm h (i := 0) (by decide)
  have b1 := byteOf_word hm h (i := 1) (by decide)
  have b2 := byteOf_word hm h (i := 2) (by decide)
  have b3 := byteOf_word hm h (i := 3) (by decide)
  have u : ∀ x : Nat, (UInt8.ofNat x).toNat = x % 256 := fun x => by simp
  unfold wordN
  rw [h1, show List.range 4 = [0, 1, 2, 3] from rfl]
  apply BitVec.eq_of_toNat_eq
  simp only [List.map_cons, List.map_nil, X86.Sym.ofBytes_natCast, Option.getD_some, BitVec.ofInt_natCast,
    Nat.ofBytes, List.foldr_cons, List.foldr_nil, BitVec.toNat_ofNat, b0, b1, b2, b3, u]
  omega

end

end X86.Auto.Link
