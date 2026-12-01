module

public import X86.Pilot.NC3Entry
public import X86.Pilot.RustAllocNN
public import X86.Pilot.Memset
public import X86.Cfg.Tac2

/-!
# `product::polynomial`'s pool task (`New_call_3`): the sums' allocation

The item kept through writes in `Z` (`it_keep`); an item's head to `posix_memalign` and back (`istep`, to 43), the
result checked and the sums zeroed by `memset` (`astep`, to 52).
-/

namespace X86.Pilot.NC3Item

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_b312df2e X86.Pilot.NC3Walks X86.Pilot.NC3Model
open X86.Pilot.NC3Kit X86.Pilot.NC3Entry

@[expose] public section

variable [AllocModel]

omit [AllocModel] in
theorem in_off {a q : BitVec 64} {n : Nat} (h : InRange a n q) : ∃ i < n, q = a + BitVec.ofNat 64 i :=
  ⟨(q - a).toNat, h, by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]⟩

omit [AllocModel] in
/-- A block whose bytes were not data memory is apart from a range that was. -/
theorem fresh_apart {d0 : DataMem} {p a : BitVec 64} {n k : Nat}
    (hb : ∀ i < n, d0.get? (p + BitVec.ofNat 64 i) = none) (hp : NoWrap p n) (hm : Mapped d0 a k) (hn : 0 < n)
    (hk : 0 < k) : Apart p n a k := by
  unfold NoWrap at hp
  unfold Apart
  rcases Nat.le_total a.toNat p.toNat with h | h
  · by_cases hc : a.toNat + k ≤ p.toNat
    · exact .inr hc
    have e : a + BitVec.ofNat 64 (p.toNat - a.toNat) = p := by
      apply BitVec.eq_of_toNat_eq
      rw [toNat_add_ofNat _ _ (by omega)]
      omega
    have h1 := hm (p.toNat - a.toNat) (by omega)
    have h0 := hb 0 hn
    rw [BitVec.add_zero] at h0
    rw [e, h0] at h1
    exact absurd h1 (by decide)
  · by_cases hc : p.toNat + n ≤ a.toNat
    · exact .inl hc
    have e : p + BitVec.ofNat 64 (a.toNat - p.toNat) = a := by
      apply BitVec.eq_of_toNat_eq
      rw [toNat_add_ofNat _ _ (by omega)]
      omega
    have h1 := hm 0 hk
    have h0 := hb (a.toNat - p.toNat) (by omega)
    rw [e] at h0
    rw [BitVec.add_zero, h0] at h1
    exact absurd h1 (by decide)

omit [AllocModel] in
/-- A zero-filled range reads as zero words. -/
theorem word_zero_of {d : DataMem} {a : BitVec 64} {n : Nat} (h : bytesOf d a n = List.replicate n 0)
    (hm : Mapped d a n) {o : Nat} (ho : o + 8 ≤ n) : word d (a + BitVec.ofNat 64 o) = 0 := by
  have hget : ∀ i < 8, d.get? (a + BitVec.ofNat 64 o + BitVec.ofNat 64 i) = some ((fun _ => (0 : UInt8)) i) :=
    fun i hi => by
      rw [← add_ofNat_add]
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (hm (o + i) (by omega))
      have hb := congrArg (fun l => l[o + i]?) h
      simp only [bytesOf, List.getElem?_map, List.getElem?_range (show o + i < n by omega), Option.map_some, hy,
        Option.getD_some, List.getElem?_replicate, show o + i < n by omega, ↓reduceIte] at hb
      rw [hy, hb]
  unfold word
  rw [loadInt_of_get? _ _ 8 _ hget]
  rfl

omit [AllocModel] in
theorem eax0 {x : BitVec 64} (h : x.toNat % 2 ^ 32 = 0) :
    CmpOp.apply .eq .W32 (BinOp.apply .and .W32 x x) 0 = true := by
  have h32 : low .W32 x = 0 := BitVec.eq_of_toNat_eq (by rw [low, BitVec.toNat_setWidth]; exact h)
  simp only [CmpOp.apply, BinOp.apply, h32, BitVec.and_self]
  rfl

section
variable [XHostV]

/-- What writes in `Z` miss: the caller's words. -/
theorem ws_avoidZ {m : MachineData} (hpre : Pre m) {d : DataMem} (hkd : Kept m.dmem d) {X : BitVec 64 → Prop}
    (hX : ∀ p, X p → Z m d p) : ∀ p ∈ ws m, ∀ j < 8, ¬X (SA m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 j) := by
  obtain ⟨-, h1, h2, h3, h4, h5⟩ := gp hpre
  intro p hp j hj h
  have hp8 : p.1 + 8 ≤ 56 := by
    simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact Nat.le_of_ble_eq_true rfl
  have ha : (SA m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 j).toNat = (SA m).toNat + p.1 + j := by
    rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)]
  have hs := stk_out hpre hkd (p := SA m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 j) ⟨by omega, by omega⟩
  rcases hX _ h with ⟨⟨-, hx⟩, -⟩ | hx | hx
  · omega
  · exact hs.1 hx
  · exact hs.2 hx

/-- **The item**, through writes in `Z` (relative to the item's head) missing the item's index. -/
theorem it_keep {c : Cf} {m : MachineData} (hpre : Pre m) {i : Nat} {d0 : DataMem} {st st' : MachineState}
    (hI : It c m i d0 st) {X : BitVec 64 → Prop} (hf : SameOutside st.data.dmem st'.data.dmem X)
    (hX : ∀ p, X p → Z m d0 p)
    (h72 : ∀ p, X p → Lo m p → p.toNat < (F m).toNat + 72 ∨ (F m).toNat + 80 ≤ p.toNat)
    (hrsp : rspOf st'.data = F m + BitVec.ofNat 64 32)
    (hrbp : st'.data.regs.get64 .rbp = st.data.regs.get64 .rbp)
    (hrbx : st'.data.regs.get64 .rbx = st.data.regs.get64 .rbx)
    (hr13 : st'.data.regs.get64 .r13 = st.data.regs.get64 .r13)
    (hr14 : st'.data.regs.get64 .r14 = st.data.regs.get64 .r14) (hdf : st'.data.df = st.data.df)
    (hk : Kept st.data.dmem st'.data.dmem) : It c m i d0 st' := by
  obtain ⟨-, h1, h2, h3, h4, h5⟩ := gp hpre
  refine ⟨hI.ge, hI.lt, hrsp, fx_keep hpre hI.fx hI.k0 hf hX hrbp hrbx hr13 hr14 hdf hk, ?_, hI.dn, hI.k0,
    hI.kd.trans hk, (hI.fr.trans hf).mono fun q h => h.elim id fun h => ?_⟩
  · refine (fw_keep hpre hf (o := 72) (by decide) fun p hp => ?_).trans hI.w72
    by_cases hin : (T0 m).toNat ≤ p.toNat ∧ p.toNat < (T0 m).toNat + stack + 43864
    · have hs := stk_out hpre hI.k0 hin
      rcases hX p hp with ⟨hl, -⟩ | hx | hx
      · exact h72 p hp hl
      · exact absurd hx hs.1
      · exact absurd hx hs.2
    · omega
  · rcases hX q h with ⟨⟨a, b⟩, -⟩ | hx | hx
    · exact .inl (inT0 hpre ⟨a, by omega⟩)
    · exact .inr (.inl hx)
    · exact .inr (.inr hx)

/-! ## `posix_memalign` -/

theorem f10984 {m : MachineData} (hpre : Pre m) : (F m + BitVec.ofNat 64 10984).toNat = (F m).toNat + 10984 :=
  f_add hpre (by decide)

end

end

end X86.Pilot.NC3Item
