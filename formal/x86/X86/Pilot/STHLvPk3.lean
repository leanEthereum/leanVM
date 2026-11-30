module

public import X86.Pilot.STHLvPk2

/-!
# `push_packed` on the streams: the postcondition

`packedPost`: `NewCall0XPacked.Post` from `Post 328` across `Hints::push` (called in `m1`, `STPacked.KP`), data
memory as it left it: the name read at `m1` is `m`'s (`nameE`), the entry's elements the 16 source bytes (`vecE'`);
the fresh block `p` was not data memory at `m`, the hints' blocks at `m1` are `m`'s, the registry kept but at `p`.
-/

namespace X86.Pilot.STHLv

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.ADCallees X86.Model
  X86.Pilot.STHPush X86.Pilot.STKAt X86.Pilot.NewCall0XPacked

@[expose] public section

variable [AllocModel]

section
variable {hs : List Strm} {m m1 mP m' : MachineData} {p : BitVec 64}

theorem nameE (hsz : 0 < size) (h : Pre hs m) (hk : STPacked.KP m m1 p) :
    HPush.nameOf m1 = NewCall0XPacked.nameOf m := by
  unfold HPush.nameOf NewCall0XPacked.nameOf HPush.nmOf HPush.nlOf
  rw [hk.rsi, hk.rdx]
  unfold bytesAt
  by_cases h0 : (reg m .rdx).toNat = 0
  · rw [h0]
    rfl
  · exact List.map_congr_left fun i hi => by
      rw [kat_kb hk h.stk h.nMap.1 h.nMap.2 (h.nG h0 (by omega)) (h.nW h0) i (List.mem_range.mp hi)]

theorem vecE' (hk : STPacked.KP m m1 p) : vecV m1.dmem (eA m) = [word128 m.dmem (reg m .rcx)] := by
  obtain ⟨-, pp, l⟩ := entW hk
  unfold vecV elV
  rw [pp, l]
  simp only [List.range_one, List.map_cons, List.map_nil, Nat.mul_zero, BitVec.add_zero]
  unfold word128
  rw [hk.w0, hk.w1]
  rfl

omit [AllocModel] in
theorem inRange_mono {a q : BitVec 64} {n n' : Nat} (h : InRange a n q) (hn : n ≤ n') : InRange a n' q := by
  unfold InRange at *
  omega

/-- **`NewCall0XPacked.Post` across `Hints::push`.** -/
theorem packedPost (hsz : 0 < size) (h : Pre hs m) (hk : STPacked.KP m m1 p) (hp : Post 328 hs m1 mP)
    (hsame : SameOutside mP.dmem m'.dmem (fun _ => False)) (hcs : ∀ q, calleeSaved q = true → reg m' q = reg m q)
    (hdf : m'.df = m.df) : NewCall0XPacked.Post hs m m' := by
  have hd : m'.dmem = mP.dmem := Std.ExtHashMap.ext_getElem? fun a => by
    rw [← Std.ExtHashMap.get?_eq_getElem?, ← Std.ExtHashMap.get?_eq_getElem?]
    exact hsame a id
  have hd1 : HPush.hOf m1 = reg m .rdi := hk.rdi
  have he1 : HPush.eOf m1 = eA m := hk.rcx
  obtain ⟨-, HB⟩ := keep1 hsz h hk
  obtain ⟨⟨p1, p2, p3, p4, p5⟩, l1, l2⟩ := hp
  rw [hd1, he1, nameE hsz h hk, vecE' hk] at p1 p2 l1
  rw [hd1, he1, nameE hsz h hk, vecE' hk, blkE hk, HB] at p3
  rw [hd1, HB] at p4 p5 l2
  have pN : ∀ {q : BitVec 64}, InRange p 16 q → m.dmem.get? q = none := fun hq => by
    obtain ⟨t, ht, rfl⟩ := PushSiteKit.of_inRange hq
    exact hk.fresh.2.1 t ht
  unfold NewCall0XPacked.Post hsP
  rw [hd]
  refine ⟨p1, p2, fun r hr h0 => ?_, fun q hq hn => ?_, fun q hq => ?_,
    ⟨hcs, fun q hn hq => by rw [hd]; exact p5.2.1 q hn (hk.kept q hq), hdf⟩⟩
  · obtain ⟨a1, a2, a3, a4⟩ := l1 r hr h0
    refine ⟨a1, a2, a3, a4, fun i hi => ?_⟩
    rcases p3 r hr i hi with ⟨r', hr', hin⟩ | hn
    · rcases List.mem_cons.mp hr' with rfl | hr'
      · exact .inr (pN hin)
      · exact .inl ⟨r', hr', hin⟩
    · exact .inr (STPush.none_of_kept hk.kept hn)
  · rw [l2 q (hk.kept q hq) hn]
    refine hk.adds.2 q fun he => ?_
    rw [he, pN (q := p) (by unfold InRange; rw [BitVec.sub_self]; decide)] at hq
    exact absurd hq (by decide)
  · simp only [not_or] at hq
    obtain ⟨n1, n2, n3, n4, n5⟩ := hq
    have hq5 : (m.dmem.get? q).isSome := Option.ne_none_iff_isSome.mp n5
    refine (p4 q fun hx => ?_).trans (hk.fr q fun hx => ?_)
    · rcases hx with hx | hx | hx | hx | hx
      · exact n1 hx
      · exact n2 hx
      · exact n3 hx
      · rw [eW h hk] at hx
        exact n4 (inRange_mono hx (by rw [kw]; omega))
      · exact n5 (STPush.none_of_kept hk.kept hx)
    · rcases hx with hx | hx | hx
      · rw [pN hx] at hq5
        exact absurd hq5 (by decide)
      · exact n3 hx
      · exact n4 hx

end

end

end X86.Pilot.STHLv
