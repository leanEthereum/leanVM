module

public import X86.Pilot.RoundTr

/-!
# `Sumcheck::round`: `add_round_poly`

At the call (`Arp`): `add_round_poly`'s precondition (`arpPre`), the coefficients it sends (`doneL_eq`: `c1`, `c2`);
back from it, `Mid m (t1 m)` (`arpMid`).
-/

namespace X86.Pilot.Round

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.ProverTr
  X86.Model.Keccak
open X86.Pilot.KeccakF (rcL rcBytes rcBytes_length tbl)

@[expose] public section

variable [AllocModel] [XHostV]

/-- `add_round_poly`'s stack window is the stack window. -/
theorem w648 {m : MachineData} (hpre : Pre m) {d : MachineData} (hsp : rspOf d = B m) : W 648 d = W 760 m := by
  obtain ⟨hB, hW, h0, -, -, -, -, -, -, -, -, -, -, -⟩ := geo hpre
  apply BitVec.eq_of_toNat_eq
  rw [hW]
  unfold W
  rw [hsp, toNat_below (by omega_only [hB, h0]), hB]
  omega_only [h0]

/-- A word of the prover state through writes below the return address. -/
theorem psW {m : MachineData} (hpre : Pre m) {d : DataMem}
    (hf : SameOutside m.dmem d (InRange (W 760 m) (stack + 760))) {o : Nat} (ho : o + 8 ≤ 256) :
    word d (psOf m + BitVec.ofNat 64 o) = word m.dmem (psOf m + BitVec.ofNat 64 o) :=
  keepW hpre hf hpre.pW hpre.pN ho

omit [AllocModel] [XHostV] in
theorem vS_add (m : MachineData) (o : Nat) : vS m + BitVec.ofNat 64 o = psOf m + BitVec.ofNat 64 (232 + o) := by
  unfold vS; rw [BitVec.add_assoc, ← BitVec.ofNat_add]

/-- The stream's header through writes below the return address. -/
theorem hdrW {m : MachineData} (hpre : Pre m) {d : DataMem}
    (hf : SameOutside m.dmem d (InRange (W 760 m) (stack + 760))) :
    word d (vS m) = word m.dmem (vS m) ∧ ptrAt d (vS m) = ptrS m ∧ lenAt d (vS m) = lenS m := by
  have h0 := psW hpre hf (o := 232) (by decide)
  have h8 := psW hpre hf (o := 240) (by decide)
  have h16 := psW hpre hf (o := 248) (by decide)
  refine ⟨?_, ?_, ?_⟩
  · rw [← BitVec.add_zero (vS m), vS_add]; exact h0
  · unfold ptrAt ptrS ptrAt; rw [vS_add]; exact h8
  · unfold lenAt lenS lenAt; rw [vS_add]; exact congrArg BitVec.toNat h16

/-- The stream's block misses the stack window. -/
theorem blkS_out {m : MachineData} (hpre : Pre m) {q : BitVec 64} (h : InRange (ptrS m) (capS m * 16) q)
    (hc : capS m ≠ 0) : ¬InRange (W 760 m) (stack + 760) q := by
  obtain ⟨-, -, -, o4, -, -⟩ := hpre.vecS.own hc
  have e : ptrS m + BitVec.ofNat 64 (q - ptrS m).toNat = q := RoundPoly.inRange_eq
  unfold InRange at h
  rw [← e]
  exact out_W (hpre.sW hc) o4 hpre.fN _ h

/-- **`add_round_poly`'s precondition** at the call. -/
theorem arpPre {m : MachineData} (hpre : Pre m) {st : MachineState} (hA : Arp m st) : RoundPoly.Pre st.data := by
  obtain ⟨hB, hW, h0, w0, wG, b0, p0, pW, pG, -, -, -, -, hv⟩ := geo hpre
  have hk := hA.cf.kept
  have hf := hA.fr
  have hs : RoundPoly.selfOf st.data = psOf m := hA.rdi
  have hvv : RoundPoly.vOf st.data = vS m := by unfold RoundPoly.vOf vS; rw [hs]
  have hw := w648 hpre hA.rsp
  have hlive : ∀ q, live st.data.dmem q = live m.dmem q :=
    GrowKit.live_of_same hf fun i hi => out_W hpre.fG.symm base_nw hpre.fN i hi
  obtain ⟨h0', h8', h16'⟩ := hdrW hpre hf
  have hcap : RoundPoly.capM st.data = capS m := by
    unfold RoundPoly.capM capS capAt; rw [hvv, h0']
  have hptr : RoundPoly.ptrM st.data = ptrS m := by unfold RoundPoly.ptrM; rw [hvv, h8']
  have hlen : RoundPoly.lenM st.data = lenS m := by unfold RoundPoly.lenM; rw [hvv, h16']
  have hn3 : RoundPoly.nOf st.data = 3 := by unfold RoundPoly.nOf; rw [hA.rdx]; rfl
  have hx : RoundPoly.xsP st.data = B m + BitVec.ofNat 64 16 := hA.rsi
  have hxn : (B m + BitVec.ofNat 64 16).toNat = (B m).toNat + 16 :=
    toNat_add_ofNat _ _ (by omega_only [hB, h0, w0])
  have fW := hpre.fN
  unfold NoWrap at fW
  have pW' := hpre.pW
  unfold Apart at pW'
  have ht := (teq_tOf (d' := st.data.dmem) (d := m.dmem) (s := psOf m) fun o ho =>
    psW hpre hf (by omega_only [ho])).2
  refine ⟨⟨by rw [hA.rsp]; omega_only [hB, h0], ?_, ?_, ?_, hA.cf.df.trans hpre.df⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    fun hc => ?_, fun hc => ?_, ?_, hpre.rcNw, ?_, ?_, hpre.rcG, fun hc => ?_, ?_, ?_, ?_, ?_, ?_, fun hc => ?_, ?_,
    ?_, ?_⟩
  · rw [hw]; exact (hpre.fM.mono (by omega_only [])).of_kept hk
  · rw [hw]; exact hpre.fN.mono (by omega_only [])
  · rw [hw]; exact hpre.fG.mono (by omega_only []) (Nat.le_refl _)
  · rw [hA.rsp, hB]; have := hpre.al; omega_only [h0, this]
  · rw [hs, ← BitVec.add_zero (psOf m), psW hpre hf (by decide), BitVec.add_zero]; exact hpre.ground
  · unfold RoundPoly.t0; rw [hs, ht]; exact hpre.n4
  · rw [hs]; exact hpre.pM.of_kept hk
  · rw [hs]; exact hpre.pN
  · rw [hs]; exact hpre.pG
  · rw [hs, hw]; exact hpre.pW.mono (Nat.le_refl _) (by omega_only [])
  · rw [hvv]; exact hpre.vecS.keep h0' h8' h16' hlive hk
  · rw [hcap] at hc; rw [hptr, hcap, hw]; exact (hpre.sW hc).mono (Nat.le_refl _) (by omega_only [])
  · rw [hcap] at hc; rw [hptr, hcap, hs]; exact hpre.sP hc
  · exact hpre.rcAt.of_sameOutside hf fun i hi => out_W hpre.rcW hpre.rcNw hpre.fN i
      (by rw [rcBytes_length] at hi; exact hi)
  · rw [hs]; exact hpre.rcP
  · rw [hw]; exact hpre.rcW.mono (Nat.le_refl _) (by omega_only [])
  · rw [hcap] at hc; rw [hptr, hcap]; exact hpre.rcS hc
  · rw [hx, hn3]
    exact (part_ok hpre.fM hpre.fN hk (by rw [hxn]; omega_only [hB, hW, h0])
      (by rw [hxn]; omega_only [hB, hW, h0])).1
  · rw [hx, hn3]; unfold NoWrap; rw [hxn]; omega_only [hB, h0, w0]
  · rw [hx, hn3, hs]; unfold Apart; rw [hxn]; omega_only [hB, hW, h0, pW']
  · rw [hx, hn3, hw]; unfold Apart; rw [hxn]; omega_only [hB, hW, h0]
  · rw [hx, hn3]; unfold Apart; rw [hxn]; omega_only [hB, hW, h0, w0, wG]
  · rw [hcap] at hc
    rw [hx, hn3, hptr, hcap]
    have := hpre.sW hc
    unfold Apart at this ⊢
    rw [hxn]
    omega_only [this, hB, hW, h0]
  · rw [hlen, hn3]; exact hpre.fitS
  · unfold RoundPoly.eqOf; rw [hA.rcx]; decide
  · rw [hn3]; decide

/-- **The coefficients `add_round_poly` sends**: `c1` and `c2`. -/
theorem doneL_eq {m : MachineData} {st : MachineState} (hA : Arp m st) : RoundPoly.doneL st.data 3 = sent m := by
  have hfix : RoundPoly.fixOf st.data = 0 := by
    unfold RoundPoly.fixOf RoundPoly.eqOf; rw [hA.rcx]; rfl
  have he : ∀ t, RoundPoly.elemAt st.data t = elem st.data.dmem (B m + BitVec.ofNat 64 16) 2 t := fun t => by
    unfold RoundPoly.elemAt RoundPoly.xsP; rw [hA.rsi]
  have h0 : RoundPoly.doneL st.data 0 = [] := rfl
  have cw : ∀ p ∈ coefWs m, word st.data.dmem (B m + BitVec.ofNat 64 p.1) = p.2 := fun p hp =>
    hA.cf.words p (List.mem_append_right _ hp)
  rw [RoundPoly.doneL_succ, RoundPoly.doneL_succ, RoundPoly.doneL_succ, h0, hfix, he 1, he 2]
  simp only [List.nil_append, List.append_nil, show (1 : Nat) ≠ 0 from by decide,
    show (2 : Nat) ≠ 0 from by decide, ↓reduceIte, AddScalar.elem2]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [cw (32, c1lo m) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)),
    cw (40, c1hi m) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))),
    cw (48, i0 m) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ List.mem_cons_self)))),
    cw (56, i1 m) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))]
  rfl

end

end X86.Pilot.Round
