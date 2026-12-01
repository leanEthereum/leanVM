module

public import X86.Pilot.CoarsenDefs

/-!
# `gkr::coarsen`: the entry

`entry`: the walk `wE` to the empty vector's return (`retEmpty`) or `__rust_alloc`; back from it (`afterAlloc`), the
walk `wA` to the loop's head (`H 0`): the fresh block the vector's (`vecRel_fresh`).
-/

namespace X86.Pilot.Coarsen

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.RustAllocKit X86.Pilot.PushKit
  X86.Pilot.PushLoopKit
open X86.Pilot.CoarsenWalks X86.Code.F.Gkr_coarsen_2f593fe4

@[expose] public section

variable [AllocModel]

/-- **A fresh block's vector**: the header's capacity `n` and pointer `p`, the block of `16 n` bytes not data memory at
the entry, in the registry, every other entry kept. -/
theorem vecRel_fresh {d0 d : DataMem} {v p : BitVec 64} {n : Nat} (hn : n ≠ 0) (hc : capAt d v = n)
    (hp : ptrAt d v = p) (hl : lenAt d v ≤ n) (h63 : n * 16 < 2 ^ 63) (hp0 : p ≠ 0) (hN : NoWrap p (n * 16))
    (hnb : ∀ i < n * 16, d0.get? (p + BitVec.ofNat 64 i) = none) (hM : Mapped d p (n * 16))
    (hG : Apart p (n * 16) base size) (hlv : live d p = some (n * 16)) (hlq : ∀ q, q ≠ p → live d q = live d0 q)
    (hv : Apart p (n * 16) v 24) (hk : Kept d0 d) : VecRel d0 d v 16 8 0 := by
  subst hc hp
  exact ⟨⟨hl, h63, fun _ => ⟨hp0, hlv, hM, hN, hG, hv⟩⟩, Nat.zero_le _, fun i hi _ => hnb i hi,
    fun h => absurd rfl h, fun q _ hq => .inl (hlq q (hq hn)), fun q _ hs => hk q hs⟩

omit [AllocModel] in
theorem ws_off {m : MachineData} {p : Nat × BitVec 64} (hp : p ∈ ws m) : 40 ≤ p.1 ∧ p.1 ≤ 96 := by
  simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

omit [AllocModel] in
/-- A frame's words from 40 on miss a change below it in the frame or outside the stack and the frame. -/
theorem ws_keep {m : MachineData} {d d' : DataMem} (h : WordsAt d (B m) (ws m)) {X : BitVec 64 → Prop}
    (hf : SameOutside d d' X) (hX : ∀ o, 40 ≤ o → o < 104 → ¬X (B m + BitVec.ofNat 64 o)) :
    WordsAt d' (B m) (ws m) :=
  h.keep hf fun p hp i hi => by
    have := ws_off hp
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hX _ (by omega) (by omega)

variable [XHostV]

/-- The entry's environment: the frame, `out`; the return address after the call. -/
abbrev E0 (k : Nat) (m : MachineData) : Env :=
  Env.ofMachine m [(B m, 104), (outOf m, 24)] (fun _ => 0) (Host.addrOf (k + 19)).toBitVec

theorem E0_ok {k : Nat} {m : MachineData} (hpre : Pre m) : (E0 k m).WF ∧ Match (E0 k m) SE m := by
  obtain ⟨hB, hW, h0, w0⟩ := geo hpre
  obtain ⟨hBm, hBn⟩ := B_ok hpre (Kept.refl _)
  have hBO : Apart (B m) 104 (outOf m) 24 := by
    have := hpre.oW; unfold Apart at this ⊢; omega
  refine ⟨Env.wf_of ⟨⟨hBm, hBn⟩, ⟨hpre.oM, hpre.oN⟩, trivial⟩ (by simp [hBO]), ?_⟩
  refine match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨((eval_ptr rfl 96).trans (r_add 96 m)).symm, trivial⟩ trivial trivial
    ⟨?_, trivial⟩
  show reg m .rdi = (E0 k m).base 1 + BitVec.ofInt 64 0
  rw [Env.base_eq (r := 1) rfl, show BitVec.ofInt 64 0 = 0#64 by decide, BitVec.add_zero]
  rfl

/-- **The empty vector's return**. -/
theorem retEmpty {k : Nat} {m : MachineData} (hpre : Pre m) (hn : nOf m = 0) {st' : MachineState}
    (hm' : Match (E0 k m) wE.S0 st'.data)
    (hpc' : st'.pc = Int64.ofBitVec ((Sym.load 0 96 8).eval (E0 k m))) : Ret m st' := by
  obtain ⟨hwf, -⟩ := E0_ok (k := k) hpre
  obtain ⟨hBm, hBn⟩ := B_ok hpre (Kept.refl _)
  ok_split wE_ok with s0cs s0sp s0o0 s0o8 s0o16 s0ww s0rg s1bx s1di s1si s1sp s1r12 s1r14 s1r15 s1kp s1ret s1o40
    s1pu s1ww s1rg
  have hk := hm'.kept hwf
  have hw : ∀ o, o + 8 ≤ 24 → word st'.data.dmem (outOf m + BitVec.ofNat 64 o) =
      (loadSym wE.S0.mem 1 o 8).eval (E0 k m) := fun o ho => hm'.word hwf (r := 1) (sz := 24) (by rw [s0rg]; rfl) rfl ho
  have hc0 : capAt st'.data.dmem (outOf m) = 0 := by
    unfold capAt; rw [show outOf m = outOf m + BitVec.ofNat 64 0 from (BitVec.add_zero _).symm, hw 0 (by decide), s0o0]
    rfl
  have hp8 : ptrAt st'.data.dmem (outOf m) = 8 := by unfold ptrAt; rw [hw 8 (by decide), s0o8]; rfl
  have hl0 : lenAt st'.data.dmem (outOf m) = 0 := by unfold lenAt; rw [hw 16 (by decide), s0o16]; rfl
  have hfr : SameOutside m.dmem st'.data.dmem fun q => InRange (outOf m) 24 q ∨ InRange (W m) (stack + 128) q := by
    refine (hm'.sameOutside_within hwf s0ww).mono fun a ⟨p, hp, b, sz, hb, h1, h2⟩ => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    have hBn' := hBn
    have oN := hpre.oN
    unfold NoWrap at hBn' oN
    rcases hp with rfl | rfl
    · simp only [Env.ofMachine_regions, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      refine .inr (B_in hpre (lo := 0) (n := 96) (by decide) ?_)
      rw [BitVec.add_zero, inRange_iff (by omega)]
      simp only at h1 h2
      omega
    · simp only [Env.ofMachine_regions, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
        Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      refine .inl ?_
      rw [inRange_iff (by omega)]
      simp only at h1 h2
      omega
  have hlv : ∀ q, live st'.data.dmem q = live m.dmem q := MallocKit.live_eq hfr fun i hi hq => by
    rcases hq with hq | hq
    · exact nin' base_nw hpre.oN hpre.oG.symm (Nat.le_refl _) hi hq
    · exact nin' base_nw (wNw hpre) (wG hpre).symm (by omega_only []) hi hq
  refine ⟨exit_ret (r := 0) rfl hBm (o := 96) (by decide) (by unfold B; rw [r_add]) hpc',
    exit_rsp hm' rfl s0sp (k := 104) (by unfold B; rw [show BitVec.ofNat 64 104 = BitVec.ofNat 64 96 +
      BitVec.ofNat 64 8 from rfl, ← BitVec.add_assoc, r_add]),
    ⟨⟨by rw [hl0, hc0]; exact Nat.le_refl _, by rw [hc0]; decide, fun h => absurd hc0 h⟩, Nat.zero_le _,
      fun i hi => by rw [hc0] at hi; omega, fun h => absurd rfl h, fun q _ _ => .inl (hlv q),
      fun q _ h => hk q h⟩, by rw [hc0, hn], ?_, hfr.mono fun q hq => ?_,
    fun r hr => hm'.calleeSaved s0cs r hr, hk, hm'.df⟩
  · rw [hl0, ← pre_eq, hn]
    rfl
  · rcases hq with hq | hq
    · exact .inl hq
    · exact .inr (.inr (.inr hq))

end

end X86.Pilot.Coarsen
