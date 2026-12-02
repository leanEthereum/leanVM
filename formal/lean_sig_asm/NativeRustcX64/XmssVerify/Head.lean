module

public import NativeRustcX64.XmssVerify.Callee
public import NativeRustcX64.XmssVerify.Exec
public import NativeRustcX64.Got

/-!
# `xmss_verify`: the frame as the executor's region (x86-64)

The frame region as an environment's region 0, alone (`frame_wf`) or with the two ordinary-memory
`memcpy` and `memset` GOT slots as regions 1 and 2 (`frameRs`, `frameG_wf`, `match_stG`); what a
block writing the frame keeps (`frame_keep`, `frame_keep2`, `Common.block`).
-/

namespace NativeRustcX64.Xmss.XmssVerify

open NativeRustcX64.Sym LeanVM.Protocol.KeccakHash

set_option Elab.async false

@[expose] public section

/-- A word's `u32` zero-extended. -/
def u32W (x : UInt64) : BitVec 64 := (x.toBitVec.setWidth 32).setWidth 64

end

public section

/-! ## Environments -/

variable [Labels] {w : Inputs} {m₀ : MachineData}

/-- The frame region as an environment's region. -/
abbrev frR (m₀ : MachineData) : BitVec 64 × Nat := (ad m₀ fr, 3368)

theorem frame_wf (P : Pre w m₀) {m : MachineData} (hk : Kept m₀.dmem m.dmem)
    {vs : Nat → BitVec 64} {ret : BitVec 64} : (Env.ofMachine m [frR m₀] vs ret).WF :=
  Env.wf_of ⟨⟨(P.mapped.sub (i := fr) (k := 3368) (by fro)).kept hk, P.ad_nw (by fro)⟩, trivial⟩
    (List.pairwise_singleton _ _)

omit [Labels] in
theorem ad_int (m₀ : MachineData) (q : Nat) :
    ad m₀ fr + BitVec.ofInt 64 (q : Int) = ad m₀ (fr + q) := by
  rw [BitVec.ofInt_natCast, ad_add]

/-- One environment includes the frame and both loader-provided slots. -/
abbrev frameRs (m₀ : MachineData) : List (BitVec 64 × Nat) :=
  [frR m₀, (gotAddr "memcpy", 8), (gotAddr "memset", 8)]

theorem frameG_wf (P : Pre w m₀) {m : MachineData} (hk : Kept m₀.dmem m.dmem)
    {vs : Nat → BitVec 64} {ret : BitVec 64} : (Env.ofMachine m (frameRs m₀) vs ret).WF := by
  have hc := P.got.1 "memcpy" (by simp)
  have hs := P.got.1 "memset" (by simp)
  exact Env.wf_of
    ⟨⟨(P.mapped.sub (i := fr) (k := 3368) (by fro)).kept hk, P.ad_nw (by fro)⟩,
      ⟨(P.got.mapped (by simp)).kept hk, hc.2.1⟩,
      ⟨(P.got.mapped (by simp)).kept hk, hs.2.1⟩, trivial⟩
    (pairwise3 (got_apart P (by simp) (by fro) (by change 0 < 3368; decide)).symm
      (got_apart P (by simp) (by fro) (by change 0 < 3368; decide)).symm
      (by simpa using P.got.2))

theorem got_byte (P : Pre w m₀) {m : MachineData}
    (hs : SameOutside m₀.dmem m.dmem (InRange (lo m₀) 7392))
    {l : Label} (hl : l ∈ ["memcpy", "memset"]) {i : Nat} (hi : i < 8) :
    m.dmem.get? (gotAddr l + BitVec.ofNat 64 i) =
      some (byteOf (Labels.label l).toBitVec i) := by
  have hg := P.got.1 l hl
  rw [hs _ (fun hin => not_inRange_of_apart P.loNW
    ((hg.2.2.1.sub_left hg.2.1 (by omega) (by omega)).symm) (P.lo_mono hin))]
  exact P.got.byte hl hi

theorem match_stG (P : Pre w m₀) {m : MachineData}
    (hs : SameOutside m₀.dmem m.dmem (InRange (lo m₀) 7392))
    {ret : BitVec 64} {sp : Nat} {known : List (Reg64 × Sym)}
    (hsp : rspOf m = ad m₀ (fr + sp))
    (hk : AllOf (fun p => reg m p.1 =
      p.2.eval (Env.ofMachine m (frameRs m₀) (fun _ => 0) ret)) known) :
    Match (Env.ofMachine m (frameRs m₀) (fun _ => 0) ret) (stG sp known) m := by
  apply Match.withKnownBytes
  · apply Match.withKnownBytes
    · apply match_ofMachine
      · exact ⟨rfl, rfl, rfl, trivial⟩
      · exact ⟨hsp.trans (ad_int m₀ sp).symm, hk⟩
      · exact trivial
      · exact trivial
      · exact ⟨by simp [Sym.eval, Env.base, frameRs, gotAddr],
          by simp [Sym.eval, Env.base, frameRs, gotAddr], trivial⟩
    · intro i hi
      simpa [Sym.eval, Env.base, frameRs] using got_byte P hs (by simp : "memcpy" ∈ _) hi
  · intro i hi
    simpa [Sym.eval, Env.base, frameRs] using got_byte P hs (by simp : "memset" ∈ _) hi

omit [Labels] in
theorem sp_eq (m₀ : MachineData) : ad m₀ (fr + 3360) = rspOf m₀ := by
  unfold ad lo stackBelow
  rw [show BitVec.ofNat 64 (fr + 3360) = BitVec.ofNat 64 xmssVerifyStack from rfl,
    BitVec.sub_add_cancel]

/-- Bytes of the frame region from `B` on are kept by a block writing the frame region only
below `B`. -/
theorem frame_keep (P : Pre w m₀) {m m' : MachineData} {N : Nat} {rest : List (BitVec 64 × Nat)}
    {vs : Nat → BitVec 64} {ret : BitVec 64} {S' : SState}
    (hwf : (Env.ofMachine m ((ad m₀ fr, N) :: rest) vs ret).WF)
    (hm : Match (Env.ofMachine m ((ad m₀ fr, N) :: rest) vs ret) S' m') {B : Nat}
    (hw : writesBelow S' [(0, B)] = true) {x : Nat} {bs : List UInt8}
    (hb : BytesAt m.dmem (ad m₀ (fr + x)) bs) (hx : B ≤ x) (hle : x + bs.length ≤ 3368) :
    BytesAt m'.dmem (ad m₀ (fr + x)) bs := by
  refine hb.sameOutside (hm.sameOutside_below hwf hw) fun t ht => ?_
  rintro ⟨rb, hrb, b, sz, hb', hin⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hrb
  subst hrb
  simp only [Env.ofMachine_regions, List.getElem?_cons_zero, Option.some.injEq,
    Prod.mk.injEq] at hb'
  obtain ⟨rfl, rfl⟩ := hb'
  rw [ad_add, Nat.add_assoc] at hin
  exact P.not_inRange_ad (by fro) (by fro) (by omega) hin

/-- Bytes of the frame region in `[L, H)` are kept by a block writing the frame region only
below `L` or from `H`. -/
theorem frame_keep2 (P : Pre w m₀) {m m' : MachineData} {vs : Nat → BitVec 64} {ret : BitVec 64}
    {N : Nat} {rest : List (BitVec 64 × Nat)} {S' : SState}
    (hwf : (Env.ofMachine m ((ad m₀ fr, N) :: rest) vs ret).WF)
    (hm : Match (Env.ofMachine m ((ad m₀ fr, N) :: rest) vs ret) S' m') {L H : Nat}
    (hw : ∀ w ∈ S'.mem, w.r = 0 ∧ (w.off + w.n ≤ L ∨ H ≤ w.off)) {x : Nat} {bs : List UInt8}
    (hb : BytesAt m.dmem (ad m₀ (fr + x)) bs) (hx : L ≤ x) (hxe : x + bs.length ≤ H)
    (hle : x + bs.length ≤ 3368) : BytesAt m'.dmem (ad m₀ (fr + x)) bs := by
  intro t ht
  rw [hm.get?_mem0 hwf ?_]
  · exact hb t ht
  rintro ⟨w', hw', b, sz, hb', h1, h2⟩
  obtain ⟨hr, hoff⟩ := hw w' hw'
  rw [hr] at hb'
  simp only [Env.ofMachine_regions, List.getElem?_cons_zero, Option.some.injEq,
    Prod.mk.injEq] at hb'
  obtain ⟨rfl, rfl⟩ := hb'
  rw [ad_add, P.ad_toNat (by fro), P.ad_toNat (by fro)] at h1 h2
  omega

/-- **A block keeps `Common`** when it writes only the frame region below the pushed
registers. -/
theorem Common.block (P : Pre w m₀) {m m' : MachineData} (C : Common m₀ m) {N : Nat}
    {rest : List (BitVec 64 × Nat)} {vs : Nat → BitVec 64} {ret : BitVec 64} {S' : SState}
    (hwf : (Env.ofMachine m ((ad m₀ fr, N) :: rest) vs ret).WF)
    (hm : Match (Env.ofMachine m ((ad m₀ fr, N) :: rest) vs ret) S' m') {B : Nat}
    (hw : writesBelow S' [(0, B)] = true) (hB : B ≤ 3312 := by decide) : Common m₀ m' where
  save j hj := by
    refine (C.save j hj).sameOutside (hm.sameOutside_below hwf hw) fun t ht => ?_
    rintro ⟨rb, hrb, b, sz, hb, hin⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hrb
    subst hrb
    simp only [Env.ofMachine_regions, List.getElem?_cons_zero, Option.some.injEq,
      Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    rw [length_regBytes] at ht
    rw [ad_add] at hin
    exact P.not_inRange_ad (by fro) (by fro) (by omega) hin
  same := (C.same.trans (hm.sameOutside_below hwf hw)).mono fun p hp =>
    hp.elim id fun ⟨rb, hrb, b, sz, hb, hin⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hrb
      subst hrb
      simp only [Env.ofMachine_regions, List.getElem?_cons_zero, Option.some.injEq,
        Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      exact P.inRange_lo (by fro) hin
  kept := C.kept.trans (hm.kept hwf)

/-- The frame region's offset `q` as a symbolic pointer. -/
theorem eval_ptr0 {m : MachineData} {vs : Nat → BitVec 64} {ret : BitVec 64} {N : Nat}
    {rest : List (BitVec 64 × Nat)} (q : Nat) :
    (Sym.ptr 0 q).eval (Env.ofMachine m ((ad m₀ fr, N) :: rest) vs ret) = ad m₀ (fr + q) :=
  ad_int m₀ q

end

end NativeRustcX64.Xmss.XmssVerify
