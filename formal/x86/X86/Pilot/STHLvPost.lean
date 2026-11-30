module

public import X86.Pilot.STHLvKit

/-!
# `Hints::push` with liveness: the postcondition

`live_of`: from `Hints::push`'s register-level postcondition, every registry entry at data memory outside the old
blocks kept (through the call's entry, `Hints::stream` on a hit or a miss, the push onto the stream's vector);
`post_of`: `Post` from it, `STHPush.post_of` and `blks_live`.
-/

namespace X86.Pilot.STHLv

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.ADCallees X86.Model
  X86.Pilot.STHPush

@[expose] public section

variable [AllocModel]

section
variable {K : Nat} {hs : List Strm} {m m1 mS m' : MachineData}

/-- A hit: stream `i`'s old block is one of the hints'. -/
theorem hitLive (hsz : 0 < size) (hK : 328 ≤ K) (h : HPush.Pre K hs m) (hA : STPush.AtCall m m1) {i : Nat}
    (hidx : STStream.idxOf m1 = some i) (hrax : reg mS .rax = STStream.ptrM m1 + BitVec.ofNat 64 (48 * i + 24))
    (hfr : SameOutside m1.dmem mS.dmem (InRange (STStream.W m1) (stack + 280))) (hk : Kept m1.dmem mS.dmem)
    (hl : ∀ a, live mS.dmem a = live m1.dmem a)
    (hvp : STPush.VPush (reg mS .rax) (STPush.ewords m) mS.dmem m'.dmem (InRange (STPush.W m) (stack + 328)))
    {q : BitVec 64} (hq : (m.dmem.get? q).isSome) (hn : ¬InAny (hBlksOf m.dmem (HPush.hOf m) hs) q) :
    live m'.dmem q = live m.dmem q := by
  have F := far_of hsz h
  have kS : ∀ {a : BitVec 64} {n : Nat}, NoWrap a n → Apart a n (W K m) (stack + K + 8) →
      KB m.dmem mS.dmem a n := fun hN hW t ht => by
    rw [hfr _ (notWin hK h hA hN hW ht).2]
    exact kb1 hK h hA hN hW t ht
  have lS : ∀ a, live mS.dmem a = live m.dmem a := fun a => (hl a).trans (STHPush.at_live hK h.stk hA a)
  have bS : ∀ r ∈ blkR m.dmem (HPush.eOf m) 16 :: hBlksOf m.dmem (HPush.hOf m) hs, BK m.dmem mS.dmem r :=
    fun r hr h0 => ⟨kS (blkFar hsz h hr h0).1 (blkFar hsz h hr h0).2, lS r.1⟩
  obtain ⟨-, hS⟩ := sep_cons.mp (sepE h)
  obtain ⟨-, hS⟩ := sep_cons.mp hS
  obtain ⟨-, BS⟩ := hints_keep h.hints hS (kS h.hMap.2 F.hW) fun r hr => bS r (List.mem_cons_of_mem _ hr)
  have hi : i < hs.length := by
    have := List.mem_range.mp (List.mem_of_find?_eq_some hidx)
    rwa [lenM1 hsz hK h hA] at this
  have pS : ptrAt mS.dmem (HPush.hOf m) = STStream.ptrM m1 := by
    rw [(hdr_at (x := HPush.hOf m) (x' := HPush.hOf m) (kS h.hMap.2 F.hW) (Nat.le_refl _)).2.1]
    unfold STStream.ptrM STStream.vOf
    rw [hA.rdi]
    exact ((hdr hK h F hA).2.1).symm
  have hr : reg mS .rax = sA mS.dmem (HPush.hOf m) i := by
    rw [hrax]
    unfold sA hEnt
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, pS]
  have hO : ¬InRange (ptrAt mS.dmem (reg mS .rax)) (blkAt mS.dmem (reg mS .rax) 24) q := fun hin => by
    have hm := mem_O (d := mS.dmem) (v := HPush.hOf m) hi
    rw [BS] at hm
    rw [hr] at hin
    exact hn ⟨_, hm, hin⟩
  rw [vp_live hvp (hk q (hA.kept q hq)) hO, lS]

/-- A miss: the new stream has no block; `Hints::stream`'s old block is the hints'. -/
theorem missLive (hsz : 0 < size) (hK : 328 ≤ K) (h : HPush.Pre K hs m) (hA : STPush.AtCall m m1)
    (hsv : SavedOut m1 mS (InRange (STStream.ptrM m1) (STStream.blkM m1))) (hpp : STStream.PushPost m1 mS)
    (hvp : STPush.VPush (reg mS .rax) (STPush.ewords m) mS.dmem m'.dmem (InRange (STPush.W m) (stack + 328)))
    {q : BitVec 64} (hq : (m.dmem.get? q).isSome) (hn : ¬InAny (hBlksOf m.dmem (HPush.hOf m) hs) q) :
    live m'.dmem q = live m.dmem q := by
  have F := far_of hsz h
  obtain ⟨q', pp⟩ := pp_iff.mp hpp
  have hv : STStream.vOf m1 = HPush.hOf m := hA.rdi
  have hB1 : blkR m1.dmem (HPush.hOf m) 48 = blkR m.dmem (HPush.hOf m) 48 := by
    obtain ⟨c, p, -⟩ := hdr_at (x := HPush.hOf m) (x' := HPush.hOf m) (kb1 hK h hA h.hMap.2 F.hW) (Nat.le_refl _)
    exact blkR_eq c p 48
  have hO1 : ¬InRange (STStream.ptrM m1) (STStream.blkM m1) q := fun hin => by
    unfold STStream.ptrM STStream.blkM at hin
    rw [hv] at hin
    have : InRange (blkR m1.dmem (HPush.hOf m) 48).1 (blkR m1.dmem (HPush.hOf m) 48).2 q := hin
    rw [hB1] at this
    exact hn ⟨_, mem_blk0, this⟩
  have hq1 := hA.kept q hq
  have hO : ¬InRange (ptrAt mS.dmem (reg mS .rax)) (blkAt mS.dmem (reg mS .rax) 24) q := fun hin => by
    rw [pp_cap0 pp] at hin
    unfold InRange at hin
    omega
  rw [vp_live hvp (hsv.2.1 q hO1 hq1) hO, pp_live pp hq1 hO1, STHPush.at_live hK h.stk hA q]

/-- **Every registry entry at data memory outside the old blocks kept.** -/
theorem live_of (hsz : 0 < size) (hK : 328 ≤ K) (h : HPush.Pre K hs m) (hp : STPush.PostF m m') :
    ∀ q, (m.dmem.get? q).isSome → ¬InAny (hBlksOf m.dmem (HPush.hOf m) hs) q →
      live m'.dmem q = live m.dmem q := by
  obtain ⟨⟨m1, mS, hA, ⟨hsv, hc⟩, hvp, -, -, -⟩, -⟩ := hp
  intro q hq hn
  rcases hidx : STStream.idxOf m1 with _ | i
  · rw [hidx] at hc
    exact missLive hsz hK h hA hsv hc hvp hq hn
  · rw [hidx] at hc
    obtain ⟨hrax, hf, hk, hl⟩ := hc
    exact hitLive hsz hK h hA hidx hrax hf hk hl hvp hq hn

/-- **`Post` from `Hints::push`'s register-level postcondition.** -/
theorem post_of (hsz : 0 < size) (hK : 328 ≤ K) (h : HPush.Pre K hs m) (hp : STPush.PostF m m') :
    Post K hs m m' := by
  have hP := STHPush.post_of hsz hK h hp
  exact ⟨hP, fun r hr h0 => blks_live hP.1 r hr h0, live_of hsz hK h hp⟩

end

end

end X86.Pilot.STHLv
