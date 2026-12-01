module

public import X86.Pilot.StackOpenBasis508Kit

/-!
# `stack_open::open`'s basis: a lane's element stored (`post519`)

From cut 508 (lane `l` of claim `c`) to a state whose memory differs by stack bytes outside the frame and the 16 bytes
of `a[c + l n_terms]` (holding `lambda_c gamma[l]`): `M508` with lane `l + 1` (`FixB` from the base, the terms from
the base, `A` by `esAt_set` and `aRows_succ`, `gamma`, the frame words).
-/

namespace X86.Pilot.StackOpenBasis

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Cfg
  X86.Pilot.StackOpenModel X86.Pilot.StackOpenDefs X86.Pilot.StackOpenCuts X86.Pilot.StackOpenPs
  X86.Pilot.StackOpenSpec X86.Pilot.StackOpenHead X86.Pilot.StackOpenBasis309

@[expose] public section

section
variable [XHostV] [AllocModel]

/-- What the lanes' cuts keep but the registers: `At508`'s and `At525`'s memory. -/
structure M508 (C : Callees) (K : Nat) (m : MachineData) (lam : V) (phi : List V) (c l : Nat) (st : MachineState) :
    Prop where
  fx : FixB C K m lam phi st
  tb : TabR m lam c l st.data.dmem
  rw : RowW m c st.data.dmem
  gLen : lenAt st.data.dmem (at' (B m) 688) = 64
  gam : vecE st.data.dmem (at' (B m) 688) = gamC m c
  gO : OwnV m st.data.dmem (at' (B m) 688) 16
  w72 : word st.data.dmem (at' (B m) 72) = word st.data.dmem (at' (B m) 688)
  w40 : word st.data.dmem (at' (B m) 40) = ptrAt st.data.dmem (at' (B m) 688)
  base : ∃ sb, BaseA C K m lam phi sb st ∧
    ∀ q, InBlk st.data.dmem (at' (B m) 688) 16 q → sb.data.dmem.get? q = none
  gA : ∀ q, InBlk st.data.dmem (at' (B m) 688) 16 q → ¬InBlk st.data.dmem (at' (B m) 560) 16 q

/-- **Lane `l`'s element stored.** -/
theorem post519 {C : Callees} {K k : Nat} {m : MachineData} (hpre : Pre C K m) {lam : V} {phi : List V} {c l : Nat}
    {st st3 : MachineState} (a : At508 C K k m lam phi c l st) {d2 : DataMem}
    (hS : SameOutside st.data.dmem d2 (InStk K m)) (hk1 : Kept st.data.dmem d2)
    (hfr : ∀ q, InRange (B m) 5424 q → d2.get? q = st.data.dmem.get? q)
    (hA : SameOutside d2 st3.data.dmem (InRange (aE m st.data.dmem c l) 16)) (hk2 : Kept d2 st3.data.dmem)
    (hsp : rspOf st3.data = B m) (hcf : CallFrame (mE m) (B m) (svWs m) st3.data) {lo hi : BitVec 64}
    (hlo : word st3.data.dmem (aE m st.data.dmem c l) = lo)
    (hhi : word st3.data.dmem (aE m st.data.dmem c l + BitVec.ofNat 64 8) = hi)
    (hv : pair hi lo = aClaim (logN m) (lvOf m) (claimsOf m) (lamsOf m lam) (nPts m) c l) :
    M508 C K m lam phi c (l + 1) st3 ∧ ptrAt st3.data.dmem (at' (B m) 688) = ptrAt st.data.dmem (at' (B m) 688) ∧
      ptrAt st3.data.dmem (at' (B m) 560) = ptrAt st.data.dmem (at' (B m) 560) ∧
      word st3.data.dmem (at' (ptrAt st3.data.dmem (at' (B m) 1128)) (16 * (nPts m + c) + 8)) =
        word st.data.dmem (at' (ptrAt st.data.dmem (at' (B m) 1128)) (16 * (nPts m + c) + 8)) := by
  have fx := a.fx
  obtain ⟨hB, hG, hS1, hS2, h0, h8⟩ := geo hpre
  obtain ⟨sb, hb, hg⟩ := a.base
  obtain ⟨aIn, aM, aN, aNone, aAp, hidx, aNW⟩ := aE_blk a.tb a.lt a.ll
  have hk : Kept st.data.dmem st3.data.dmem := hk1.trans hk2
  have hl : ∀ q, live st3.data.dmem q = live st.data.dmem q := fun q =>
    (GrowKit.live_of_same hA (fun i hi hy => notIn_of_apart aAp aN base_nw hy (inRange_add base_nw hi)) q).trans
      (live_stk hpre hS q)
  have hri : Alloc.RegInv st3.data.dmem := Reg0Alloc.regInv_same fx.bd.ri hl hk
  have hY : SameOutside st.data.dmem st3.data.dmem fun q => InStk K m q ∨ InRange (aE m st.data.dmem c l) 16 q :=
    hS.trans hA
  -- the frame
  have kF : ∀ q, InRange (B m) 5424 q → st3.data.dmem.get? q = st.data.dmem.get? q := fun q hq =>
    (hA q fun h => by
      have := aNone q h
      have hs : InStk K m q := by
        have e : B m = at' (B m) 0 := (BitVec.add_zero _).symm
        rw [e] at hq
        exact stkR hpre (o := 0) (n := 5424) (by decide) hq
      rw [inStk_mE hpre hs |> Option.isSome_iff_exists.mp |>.choose_spec] at this
      exact absurd this (by simp)).trans (hfr q hq)
  have kB : ∀ o n, o + n ≤ 5424 → ∀ q, InRange (at' (B m) o) n q → st3.data.dmem.get? q = st.data.dmem.get? q :=
    fun o n h q hq => kF q (inR_shift hq h)
  have kZ : ∀ o, o + 8 ≤ 5424 → word st3.data.dmem (at' (B m) o) = word st.data.dmem (at' (B m) o) := fun o h => by
    obtain ⟨-, fN, -⟩ := frameP hpre (o := o) (n := 8) h (by decide)
    exact word_congr fun j hj => kB o 8 h _ (inRange_add fN hj)
  have kb : ∀ q, InRange (at' (B m) 1128) 24 q ∨ InRange (at' (B m) 304) 24 q ∨ InRange (at' (B m) 352) 24 q →
      st3.data.dmem.get? q = st.data.dmem.get? q := fun q hq => by
    rcases hq with hq | hq | hq
    · exact kB 1128 24 (by decide) q hq
    · exact kB 304 24 (by decide) q hq
    · exact kB 352 24 (by decide) q hq
  have s3 := hb.since.step (hY.mono fun q h => h.elim (fun h => .inl (.inl h)) fun h => .inr (hb.aF q (aIn q h)))
    (fun q _ h => hk q h) (fun q _ => hl q) (fun o ho _ _ => kZ o (by have := keepB_le ho; omega))
    (kZ 136 (by decide)) (kZ 624 (by decide)) kb
  have fx3 := FixB.moveW hpre hb.fx s3.fr s3.kp hsp hcf s3.lv hri s3.kw s3.k136 s3.k624
    fun q hq => s3.kb q (.inl hq)
  have kt3 : ∀ q, InRange (at' (B m) 304) 80 q → st3.data.dmem.get? q = sb.data.dmem.get? q := fun q hq =>
    (kB 304 80 (by decide) q hq).trans (hb.kt q hq)
  obtain ⟨own3, t3⟩ := terms_keepC hpre hb.own hb.terms rfl s3.fr s3.kp s3.lv kt3
  -- headers
  have h560 := kB 560 24 (by decide)
  have h688 := kB 688 24 (by decide)
  have h1128 := kB 1128 24 (by decide)
  obtain ⟨p560, l560⟩ := hdr_in (a := at' (B m) 560) (o := 0) (by decide) h560
  obtain ⟨p688, l688⟩ := hdr_in (a := at' (B m) 688) (o := 0) (by decide) h688
  obtain ⟨p1128, -⟩ := hdr_in (a := at' (B m) 1128) (o := 0) (by decide) h1128
  rw [show at' (at' (B m) 560) 0 = at' (B m) 560 from BitVec.add_zero _] at p560 l560
  rw [show at' (at' (B m) 688) 0 = at' (B m) 688 from BitVec.add_zero _] at p688 l688
  rw [show at' (at' (B m) 1128) 0 = at' (B m) 1128 from BitVec.add_zero _] at p1128
  have bA : InBlk st3.data.dmem (at' (B m) 560) 16 = InBlk st.data.dmem (at' (B m) 560) 16 := by
    unfold InBlk capAt; rw [p560, kZ 560 (by decide)]
  have bG : InBlk st3.data.dmem (at' (B m) 688) 16 = InBlk st.data.dmem (at' (B m) 688) 16 := by
    unfold InBlk capAt; rw [p688, kZ 688 (by decide)]
  -- bytes of the heap outside `a[c + l n_terms]`
  have kH : ∀ q, (mE m).dmem.get? q = none → ¬InRange (aE m st.data.dmem c l) 16 q →
      st3.data.dmem.get? q = st.data.dmem.get? q := fun q hn ha => hY q fun h => h.elim
    (fun h => by have := inStk_mE hpre h; rw [hn] at this; exact absurd this (by decide)) ha
  -- `A`
  have aO3 := a.tb.aO.keepK h560 hl hk
  have aV3 : vecE st3.data.dmem (at' (B m) 560) = aRows m lam c (l + 1) := by
    rw [aRows_succ lam a.lt, ← a.tb.aV, ← hv]
    unfold vecE
    rw [p560, l560]
    refine esAt_set hidx aNW (fun q hq hq' => kH q ?_ hq') hlo ?_
    · have hle := a.tb.aO.vec.le
      have h0 : capAt st.data.dmem (at' (B m) 560) ≠ 0 := by omega
      exact a.tb.aO.fr h0 q (inR_mono hq (by omega))
    · rw [← hhi]; unfold aE at'; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  -- `gamma`
  have gO3 := a.gO.keepK h688 hl hk
  have gel : ∀ q, InRange (ptrAt st.data.dmem (at' (B m) 688)) (capAt st.data.dmem (at' (B m) 688) * 16) q →
      st3.data.dmem.get? q = st.data.dmem.get? q := fun q hq => by
    have h0 : capAt st.data.dmem (at' (B m) 688) ≠ 0 := fun h0 => by
      rw [h0, Nat.zero_mul] at hq; unfold InRange at hq; omega
    exact kH q (a.gO.fr h0 q hq) fun h => a.gA q hq (aIn q h)
  -- `lambda_c`
  obtain ⟨eL, lS⟩ := lam_sb hb a.lt
  obtain ⟨-, lN, -, -⟩ := lam_blk fx a.lt
  have lamB : ∀ q, InRange (lamP m st.data.dmem c) 16 q → st3.data.dmem.get? q = st.data.dmem.get? q := fun q hq =>
    hY q fun h => h.elim (fun h => by
      obtain ⟨-, -, lE, -⟩ := lam_blk fx a.lt
      have := inStk_mE hpre h; rw [lE q hq] at this; exact absurd this (by decide)) fun h => by
      have := lS q hq; rw [hb.aF q (aIn q h)] at this; exact absurd this (by decide)
  have lamW : ∀ o, o + 8 ≤ 16 → word st3.data.dmem (at' (lamP m st.data.dmem c) o) =
      word st.data.dmem (at' (lamP m st.data.dmem c) o) := fun o ho => word_congr fun j hj => lamB _ (by
    rw [show at' (lamP m st.data.dmem c) o + BitVec.ofNat 64 j = lamP m st.data.dmem c + BitVec.ofNat 64 (o + j) by
      simp only [at']; rw [BitVec.add_assoc, ← BitVec.ofNat_add]]
    exact inRange_add lN (by omega))
  have hl0 := lamW 0 (by decide)
  rw [show at' (lamP m st.data.dmem c) 0 = lamP m st.data.dmem c from BitVec.add_zero _] at hl0
  refine ⟨⟨fx3, ⟨t3, own3, aV3, aO3, (kZ 80 (by decide)).trans a.tb.w80⟩,
    a.rw.keep (fun o _ => kZ o (by omega)) p1128 p560 l560 hl0, l688.trans a.gLen,
    (vecE_keep a.gO.vec h688 gel).trans a.gam, gO3, by rw [kZ 72 (by decide), kZ 688 (by decide)]; exact a.w72,
    by rw [kZ 40 (by decide), p688]; exact a.w40,
    ⟨sb, ⟨hb.fx, hb.terms, hb.own, s3, kt3, fun q hq => hb.aF q (by rw [← bA]; exact hq)⟩,
      fun q hq => hg q (by rw [← bG]; exact hq)⟩,
    fun q hq hA' => a.gA q (by rw [← bG]; exact hq) (by rw [← bA]; exact hA')⟩, p688, p560, ?_⟩
  rw [p1128, ← at2]
  exact lamW 8 (by decide)

end

end

end X86.Pilot.StackOpenBasis
