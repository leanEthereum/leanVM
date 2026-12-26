module

public import ProverAsm.Runtime.X64.Reserve
public meta import ProverAsm.Runtime.X64.Reserve

/-!
# `RawVec<T>::grow_one`'s frame, for every copy

`RawVec<T>::grow_one(&mut vec.buf)` (RDI) is `do_reserve_and_handle` (`Reserve.lean`) without its
length and its overflow branch, in the same frame (two pushes, 24 bytes, the callee's return slot:
48 bytes) and with `finish_grow`'s result at the same offset: the new capacity is twice the old one,
at least 4 (`ncapS`). The lemmas of `Reserve.lean` on `ReservePreFor` are restated here on
`GrowOnePreFor` (suffix `G`), with the same proofs, for `GrowOneKg.lean` (lane A's `GrowOne.lean` proves every copy by `grow_one_gen`; dedupe later).
-/

namespace ProverAsm.Runtime.X64.GrowOneFrame

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Runtime.X64.FinishGrow
open ProverAsm.Runtime.X64.Reserve (OutR EntR frameR cut_regionsR not_entR RtAtR
  bytesAt_prefix apart_of wordAt_at g0R inLim_frame inLim_outR load_wordAt wordAt_of_bytes dblS)

set_option Elab.async false

public section

@[expose] public section

/-- The new capacity (R14, RCX at the call of `finish_grow`): twice the old one, at least 4. -/
def ncapS : Sym := .ite (.not (.cmp .ult .W64 dblS (.lit 5))) dblS (.lit 4)

end


/-- **The new capacity**: `max (2 · cap) 4`, for a capacity below `2^63`. -/
theorem ncap_spec [Kraken.Labels] {env : Env} {c : Nat} (hc : (env.load 1 0 8).toNat = c)
    (hc63 : c < 2 ^ 63) : (ncapS.eval env).toNat = max (2 * c) 4 := by
  have hd : (dblS.eval env).toNat = 2 * c := by
    simp only [dblS, Sym.eval, BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq,
      BitVec.toNat_add, hc]
    omega
  have e : ncapS.eval env = if (!(dblS.eval env).ult (BitVec.ofNat 64 5)) = true then dblS.eval env
      else BitVec.ofNat 64 4 := by
    simp only [ncapS, Sym.eval, SBool.eval, CmpOp.apply, low, Width.bits, BitVec.setWidth_eq]
  rw [e, ProverAsm.Runtime.X64.Reserve.ult_eq]
  have h5 : (BitVec.ofNat 64 5).toNat = 5 := rfl
  rw [hd, h5]
  split
  · rename_i hh
    simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hh
    rw [hd]
    omega
  · rename_i hh
    have h2 : 2 * c < 5 := Classical.byContradiction fun hn ↦ hh (by simp [hn])
    show (BitVec.ofNat 64 4).toNat = _
    simp only [BitVec.toNat_ofNat]
    omega

/-! ## The contract's parts -/

open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec

section
variable [Host] {k : Nat} {rt : Runtime} {S Sf size : Nat} {σ0 : RtState}
  {h : VecHdr} {m0 : MachineData}

/-- The precondition's parts. -/
theorem pre_partsG (hpre : GrowOnePreFor size rt S σ0 h m0) :
    (rspOf m0).toNat + 8 ≤ 2 ^ 64 ∧ S ≤ (rspOf m0).toNat ∧ NoWrap (reg m0 .rdi) 16 ∧
      Apart (reg m0 .rdi) 16 (rspOf m0 - BitVec.ofNat 64 S) (S + 8) ∧
      (∀ r ∈ h.block size, NoWrap r.1 r.2 ∧ Apart (reg m0 .rdi) 16 r.1 r.2 ∧
        Apart (rspOf m0 - BitVec.ofNat 64 S) (S + 8) r.1 r.2) := by
  obtain ⟨-, ⟨⟨hS0, hS1, -⟩, -⟩, -, -, hlive, ⟨hnw, hpw⟩, -⟩ := hpre
  simp only [List.pairwise_cons, List.mem_cons, forall_eq_or_imp] at hpw
  obtain ⟨⟨hst, hold⟩, hold2, -⟩ := hpw
  refine ⟨hS1, hS0, hnw (reg m0 .rdi, 16) (by simp), hst, fun r hr => ⟨(hlive r hr).2.2, hold r hr, hold2 r hr⟩⟩

/-- An address of the stack, the return address included, is data memory, not the runtime's and
not the old block. -/
theorem stack_okG (hpre : GrowOnePreFor size rt S σ0 h m0) {a : BitVec 64}
    (h1 : (rspOf m0).toNat - S ≤ a.toNat) (h2 : a.toNat < (rspOf m0).toNat + 8) :
    (m0.dmem.get? a).isSome ∧ ¬σ0.own a ∧ ¬InRegions (h.block size) a := by
  obtain ⟨-, ⟨⟨hS0, hS1, hmap⟩, -, -, hscr, -⟩, -⟩ := id hpre
  have hlo := rsp_sub (x := rspOf m0) hS0
  obtain ⟨-, -, -, -, hold⟩ := pre_partsG hpre
  obtain ⟨i, hi, rfl⟩ := addr_of_range (b := rspOf m0 - BitVec.ofNat 64 S) (a := a) (n := S + 8)
    (by omega) (by omega)
  refine ⟨hmap i hi, hscr _ ?_, fun ⟨r, hr, hin⟩ => ?_⟩
  · unfold scratchRet InRange
    rw [add_ofNat_sub, Nat.mod_eq_of_lt (by omega)]
    exact hi
  · obtain ⟨hnw, -, hap⟩ := hold r hr
    rw [inRange_nat hnw] at hin
    unfold Apart at hap
    rw [hlo] at hap
    omega

/-- **The regions of the cuts are the function's**, do not wrap and are apart. -/
theorem frame_factsG (hpre : GrowOnePreFor size rt S σ0 h m0) (hS : 48 ≤ S) :
    (∀ x ∈ frameR m0, NoWrap x.1 x.2 ∧ ∀ i < x.2, EntR σ0 S size h m0 (x.1 + BitVec.ofNat 64 i)) ∧
      (frameR m0).Pairwise fun x y => Apart x.1 x.2 y.1 y.2 := by
  obtain ⟨hS1, hS0, hnwa, hapa, hold⟩ := pre_partsG hpre
  have hlo := rsp_sub (x := rspOf m0) hS0
  have h48 := rsp_sub (x := rspOf m0) (n := 48) (by omega)
  have hraw := hpre.2.2.1
  have hno := hpre.2.2.2.2.2.2.1
  unfold Apart at hapa
  unfold NoWrap at hnwa
  rw [hlo] at hapa
  have hent : ∀ a : BitVec 64, (m0.dmem.get? a).isSome → ¬σ0.own a →
      ¬((rspOf m0).toNat - S ≤ a.toNat ∧ a.toNat < (rspOf m0).toNat - 48) →
      ¬InRegions (h.block size) a → EntR σ0 S size h m0 a := by
    intro a hm ho hb hr
    refine ⟨hm, fun hc => hc.elim ho fun hc => hc.elim (fun hc => hb ?_) hr⟩
    rw [inRange_iff (by rw [hlo]; omega), hlo] at hc
    omega
  refine ⟨?_, ?_⟩
  · simp only [frameR, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨⟨by unfold NoWrap; rw [h48]; omega, fun i hi => ?_⟩, ⟨hnwa, fun i hi => ?_⟩⟩
    · have ht : (rspOf m0 - BitVec.ofNat 64 48 + BitVec.ofNat 64 i).toNat =
          (rspOf m0).toNat - 48 + i := by rw [toNat_add_ofNat _ _ (by omega), h48]
      obtain ⟨hm, ho, hr⟩ := stack_okG hpre (a := rspOf m0 - BitVec.ofNat 64 48 + BitVec.ofNat 64 i)
        (by omega) (by omega)
      exact hent _ hm ho (by omega) hr
    · have ht : (reg m0 .rdi + BitVec.ofNat 64 i).toNat = (reg m0 .rdi).toNat + i :=
        toNat_add_ofNat _ _ (by omega)
      have hm : (m0.dmem.get? (reg m0 .rdi + BitVec.ofNat 64 i)).isSome := by
        by_cases hi8 : i < 8
        · exact hraw.1.1 i hi8
        · have := hraw.2.1 (i - 8) (by omega)
          rwa [BitVec.add_assoc, ← BitVec.ofNat_add, show 8 + (i - 8) = i by omega] at this
      have hin0 : InRange (reg m0 .rdi) 16 (reg m0 .rdi + BitVec.ofNat 64 i) := by
        rw [inRange_nat (by unfold NoWrap; omega)]; omega
      refine hent _ hm (hno _ ⟨_, List.mem_singleton_self _, hin0⟩) (by omega) fun ⟨r, hr, hin⟩ => ?_
      obtain ⟨hnw, hap, -⟩ := hold r hr
      rw [inRange_nat hnw] at hin
      unfold Apart at hap
      omega
  · simp only [frameR, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq, Apart, List.Pairwise.nil, and_true, false_implies, implies_true]
    rw [h48]
    have := Nat.sub_add_cancel hS0
    have := Nat.sub_add_cancel (show 48 ≤ (rspOf m0).toNat by omega)
    omega

/-- The regions are the function's bytes. -/
theorem regions_entG (hpre : GrowOnePreFor size rt S σ0 h m0) (hS : 48 ≤ S)
    {rs : List Region} (he : rs = frameR m0) {r : Nat} {b : BitVec 64} {n : Nat}
    (hr : rs[r]? = some (b, n)) :
    NoWrap b n ∧ ∀ i < n, EntR σ0 S size h m0 (b + BitVec.ofNat 64 i) := by
  rw [he] at hr
  exact (frame_factsG hpre hS).1 _ (List.mem_of_getElem? hr)

/-- A byte a walk wrote is the function's. -/
theorem inLim_entG (hpre : GrowOnePreFor size rt S σ0 h m0) (hS : 48 ≤ S) {env : Env}
    (he : env.regions = frameR m0) {L : List (Nat × Nat × Nat)} (hL : L.all ProverAsm.Runtime.X64.Reserve.okq = true)
    {a : BitVec 64} (hin : InLim env L a) : EntR σ0 S size h m0 a := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := hin
  have hq' := List.all_eq_true.mp hL q hq
  have hsz : q.2.2 ≤ sz := by
    rw [he] at hb
    rcases q with ⟨_ | _ | r, lo, hi⟩ <;> dsimp only at hq' ⊢ <;> simp [ProverAsm.Runtime.X64.Reserve.okq] at hq' <;>
      simp [frameR] at hb <;> omega
  obtain ⟨hnw, hent⟩ := regions_entG hpre hS he hb
  unfold NoWrap at hnw
  obtain ⟨i, hi, rfl⟩ := addr_of_range (b := b) (a := a) (n := sz) (by omega) (by omega)
  exact hent i hi

/-- **The entry.** -/
theorem entry_atG (hpre : GrowOnePreFor size rt S σ0 h m0) (hS : 48 ≤ S) {ret : Nat} :
    At2 k m0 48 (OutR σ0 S size h m0) NoH (Cut2.entry 48 [(5, 16)] [] [] ret)
      (fun _ d => d.df = false) (g0R m0) ⟨m0, Host.addrOf k⟩ := by
  have hreg : (Cut2.entry 48 [(5, 16)] [] [] ret).regions (g0R m0) = frameR m0 := by
    show [(g0R m0 17, 56), (g0R m0 5, 16)] = _
    rw [g0R, entryG_low (by decide), entryG_low (by decide)]
    show [(fixedG m0 48 17, 56), (fixedG m0 48 Reg64.rdi.idx, 16)] = _
    rw [fixedG_reg]
    rfl
  obtain ⟨h1, h2⟩ := frame_factsG hpre hS
  have he : ((Cut2.entry 48 [(5, 16)] [] [] ret).envAt k (entryG m0 48 []) m0).regions =
      frameR m0 := hreg
  exact At2.entry2 (rest := [(5, 16)]) (labs := []) (lw := []) (ret := ret) (ro := [])
    (wfro_of (by rw [he]; exact fun x hx => (h1 x hx).1)
      (by rw [he]; exact fun x hx i hi => ((h1 x hx).2 i hi).1) (by rw [he]; exact h2))
    (fun w hw => by cases hw)
    (fun _ _ _ hr i hi => (regions_entG hpre hS hreg hr).2 i hi |>.2) hpre.1

/-- A byte of the stack, the return address included, is no byte of the runtime's GOT slots. -/
theorem not_got_stackG (hpre : GrowOnePreFor size rt S σ0 h m0) {a : BitVec 64}
    (h1 : (rspOf m0).toNat - S ≤ a.toNat) (h2 : a.toNat < (rspOf m0).toNat + 8) :
    ∀ l ∈ runtimeSyms, ∀ i < 8, a ≠ gotAddr l + BitVec.ofNat 64 i := by
  intro l hl i hi ha
  obtain ⟨-, ⟨⟨hS0, hS1, -⟩, -, -, -, -, hoff⟩, -⟩ := id hpre
  refine hoff l hl i hi ?_
  rw [← ha]
  unfold scratchRet
  rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0]
  omega

/-- A write to the frame's first 48 bytes is no byte of the runtime's GOT slots. -/
theorem frame_not_gotG (hpre : GrowOnePreFor size rt S σ0 h m0) (hS : 48 ≤ S) {env : Env}
    (he : env.regions = frameR m0) :
    ∀ l ∈ runtimeSyms, ∀ i < 8, ¬InLim env [(0, 0, 48)] (gotAddr l + BitVec.ofNat 64 i) :=
  fun l hl i hi hin => by
    have hS0 := (pre_partsG hpre).2.1
    have := inLim_frame (by omega) he hin
    exact not_got_stackG hpre (by omega) (by omega) l hl i hi rfl

/-- A write to the `RawVecInner` (region 1) is no byte of the runtime's GOT slots. -/
theorem raw_not_gotG (hpre : GrowOnePreFor size rt S σ0 h m0) {env : Env}
    (hb1 : env.regions[1]? = some (reg m0 .rdi, 16)) :
    ∀ l ∈ runtimeSyms, ∀ i < 8, ¬InLim env [(1, 0, 16)] (gotAddr l + BitVec.ofNat 64 i) := by
  intro l hl i hi hin
  obtain ⟨q, hq, b, sz, hbq, hq1, hq2⟩ := hin
  simp only [List.mem_singleton] at hq
  subst hq
  rw [hb1, Option.some.injEq, Prod.mk.injEq] at hbq
  obtain ⟨rfl, rfl⟩ := hbq
  refine hpre.2.2.2.2.2.2.2 l hl i hi ?_
  rw [inRange_nat (pre_partsG hpre).2.2.1]
  simp only at hq1 hq2
  omega

/-- **A callee's stack**: entered with RSP 48 bytes below the entry's. -/
theorem rtpre_calleeG (hpre : GrowOnePreFor size rt S σ0 h m0) (hS : Sf + 48 ≤ S)
    {d : MachineData} (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 48) (hk : Kept m0.dmem d.dmem)
    (hinv : rt.Inv σ0 d.dmem) (hgs : GotSlots σ0 d.dmem) : RtPre rt Sf σ0 d := by
  obtain ⟨-, ⟨⟨hS0, hS1, hmap⟩, -, hla, -⟩, -⟩ := id hpre
  have hlo := rsp_sub (x := rspOf m0) hS0
  have h48 := rsp_sub (x := rspOf m0) (n := 48) (by omega)
  have hin : ∀ a, scratchRet d Sf a →
      (rspOf m0).toNat - S ≤ a.toNat ∧ a.toNat < (rspOf m0).toNat + 8 := fun a ha => by
    unfold scratchRet at ha
    rw [hd] at ha
    have h3 : (rspOf m0 - BitVec.ofNat 64 48 - BitVec.ofNat 64 Sf).toNat =
        (rspOf m0).toNat - 48 - Sf := by rw [rsp_sub (by omega), h48]
    rw [inRange_iff (by omega), h3] at ha
    omega
  refine ⟨⟨by rw [hd, h48]; omega, by rw [hd, h48]; omega, fun i hi => ?_⟩, hinv,
    ProverX64V3Clmul.Runtime.LiveApart.of_kept hla hk, fun a ha ho => ?_, hgs,
    fun l hl i hi ha => not_got_stackG hpre (hin _ ha).1 (hin _ ha).2 l hl i hi rfl⟩
  · have := hk _ (hmap (S - 48 - Sf + i) (by omega))
    have he : rspOf m0 - BitVec.ofNat 64 48 - BitVec.ofNat 64 Sf + BitVec.ofNat 64 i =
        rspOf m0 - BitVec.ofNat 64 S + BitVec.ofNat 64 (S - 48 - Sf + i) := by
      apply BitVec.eq_of_toNat_eq
      rw [toNat_add_ofNat _ _ (by rw [rsp_sub (by omega), h48]; omega), rsp_sub (by omega), h48,
        toNat_add_ofNat _ _ (by omega), hlo]
      omega
    rw [hd, he]
    exact this
  · unfold scratchRet at ha
    rw [hd] at ha
    have h3 : (rspOf m0 - BitVec.ofNat 64 48 - BitVec.ofNat 64 Sf).toNat =
        (rspOf m0).toNat - 48 - Sf := by rw [rsp_sub (by omega), h48]
    rw [inRange_iff (by omega), h3] at ha
    exact (stack_okG hpre (a := a) (by omega) (by omega)).2.1 ho


/-- After `finish_grow`: the new capacity (ghost 20); the tag (ghost 21) is `1`, or `0`, the hole
as at the entry and the pointer (ghost 22) the new block. -/
@[expose] def PostQ (rt : Runtime) (σ0 : RtState) (S size : Nat) (h : VecHdr) (m0 : MachineData)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  d.df = false ∧ (g 20).toNat = max (2 * h.cap.toNat) 4 ∧
    (g 21 = 1#64 ∨ (g 21 = 0#64 ∧ ∃ σ1, RtAtR rt σ0 size h m0 σ1 d ∧ HoleKept m0 d ∧
      size * (g 20).toNat + 8 ≤ 2 ^ 63 ∧ g 22 ≠ 0 ∧ (g 22).toNat % 8 = 0 ∧
      Handed S σ0 σ1 (InRegions (h.block size)) m0 d (g 22) (size * (g 20).toNat) ∧
      BytesAt d.dmem (g 22) (NativeRustcX64.bytesOf m0.dmem h.ptr (size * h.cap.toNat)) ∧
      σ1.live = (g 22, size * (g 20).toNat) :: (h.block size).foldl List.erase σ0.live))


end

end

end ProverAsm.Runtime.X64.GrowOneFrame
