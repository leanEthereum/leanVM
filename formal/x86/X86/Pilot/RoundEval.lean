module

public import X86.Pilot.RoundSampleCall
public meta import X86.Code.F.Round_2cec2052
public meta import X86.Sym

/-!
# `Sumcheck::round`: `poly_eval(&coeffs, challenge)`

The walk to the call (`wE`), `poly_eval`'s precondition over the coefficients in the frame (its 72 bytes of stack
below `B`, `mul`'s table), and back with the new `value` in RAX:RDX, the challenge in R14:R15 (`Pe`, `peStep`).
-/

namespace X86.Pilot.Round

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.ProverTr
  X86.Model X86.Pilot.RoundWalks X86.Code.F.Round_2cec2052
open X86.Pilot.AddScalar (keep_of)

@[expose] public section

variable [AllocModel] [XHostV]

/-- Back from `poly_eval`. -/
structure Pe (m : MachineData) (st : MachineState) : Prop where
  rax : reg st.data .rax = (nv m).extractLsb' 0 64
  rdx : reg st.data .rdx = (nv m).extractLsb' 64 64
  r14 : reg st.data .r14 = ch0 m
  r15 : reg st.data .r15 = ch1 m
  mid : Mid m (t2 m) st

/-- `mul`'s table through `Mid`'s frame and a write to the stack window. -/
theorem fmKeep {m : MachineData} (hpre : Pre m) {d d' : DataMem} (hf : SameOutside m.dmem d (FrA m))
    {X : BitVec 64 → Prop} (hf' : SameOutside d d' X) (hX : ∀ q, X q → InRange (W 760 m) (stack + 760) q) :
    word128 d' FieldMul.tableAddr = gF m := by
  have h : ∀ o, o + 8 ≤ 16 → word d' (FieldMul.tableAddr + BitVec.ofNat 64 o) =
      word m.dmem (FieldMul.tableAddr + BitVec.ofNat 64 o) := fun o ho => (hf.trans hf').word fun i hi h => by
    have hw : ¬InRange (W 760 m) (stack + 760) (FieldMul.tableAddr + BitVec.ofNat 64 (o + i)) :=
      out_W hpre.fmW hpre.fmN hpre.fN (o + i) (by omega_only [ho, hi])
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at h
    rcases h with (h | h | h | h | h) | h
    · exact not_inRange_of_apart hpre.fmP hpre.fmN hpre.pN (by omega_only [ho, hi]) h
    · exact sOut hpre hpre.fmN (fun hc => (hpre.fmS hc).symm) _ (by omega_only [ho, hi]) h
    · exact not_inRange_of_apart hpre.fmG hpre.fmN base_nw (by omega_only [ho, hi]) h
    · exact hw h
    · have := hpre.fmM (o + i) (by omega_only [ho, hi]); rw [h] at this; cases this
    · exact hw (hX _ h)
  unfold word128 gF word128
  rw [h 8 (by decide), ← BitVec.add_zero FieldMul.tableAddr, h 0 (by decide)]

/-- `poly_eval`'s stack (RSP at `B`): the 72 bytes from its `W`, in the stack window. -/
theorem pe_w {m : MachineData} (hpre : Pre m) {d : MachineData} (hsp : rspOf d = B m) :
    (X86.Auto.PE.W d).toNat = (B m).toNat - 64 ∧ (W 760 m).toNat ≤ (X86.Auto.PE.W d).toNat ∧
      (X86.Auto.PE.W d).toNat + 72 ≤ (W 760 m).toNat + (stack + 792) := by
  obtain ⟨hB, hW, h0, w0, -, -, -, -, -, -, -, -, -, -⟩ := geo hpre
  have e : (X86.Auto.PE.W d).toNat = (B m).toNat - 64 := by
    unfold X86.Auto.PE.W
    rw [hsp, toNat_below (by omega_only [hB, h0])]
  exact ⟨e, by rw [e]; omega_only [hB, hW, h0], by rw [e]; omega_only [hB, hW, h0]⟩

/-- The transcript and the tag through writes to the stack window. -/
theorem Mid.trW {m : MachineData} (hpre : Pre m) {t : T} {st : MachineState} (hM : Mid m t st) {d' : DataMem}
    {X : BitVec 64 → Prop} (hf : SameOutside st.data.dmem d' X)
    (hX : ∀ q, X q → InRange (W 760 m) (stack + 760) q) : TAt d' (psOf m) t ∧ word d' (psOf m) = 0 := by
  have ho : ∀ o i, o + i < 256 → ¬X (psOf m + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := fun o i hi h => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at h
    exact out_W hpre.pW hpre.pN hpre.fN (o + i) hi (hX _ h)
  refine ⟨⟨fun j hj => (hf.word fun i hi => ho _ i (by omega_only [hj, hi])).trans (hM.tr.1 j hj),
    (hf.word fun i hi => ho _ i (by omega_only [hi])).trans hM.tr.2⟩, ?_⟩
  rw [← BitVec.add_zero (psOf m), hf.word fun i hi => ho 0 i (by omega_only [hi]), BitVec.add_zero]
  exact hM.gr

/-- **The call to `poly_eval`**: back with `Pe`. -/
theorem peStep {k : Nat} (hp : Placed code k)
    (hpe : Spec (Labels.label peL) X86.Auto.PE.Pre X86.Auto.PE.Post) {m : MachineData} (hpre : Pre m)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + 54)) (hax : reg st.data .rax = ch0 m)
    (hdx : reg st.data .rdx = ch1 m) (hM : Mid m (t2 m) st) :
    Eventually (stepX) (fun st' => st'.pc = Host.addrOf (k + 61) ∧ Pe m st') st := by
  obtain ⟨hB, hW, h0, w0, -, -, -, -, -, -, -, -, -, -⟩ := geo hpre
  obtain ⟨hBm0, hBn, hBs⟩ := frameS hpre
  have hBm := keptM hM.ko hBm0 (sOut hpre hBn hBs)
  have hwf : (EB k 61 m st).WF := by env_with [⟨hBm, hBn⟩] []
  have hrsp := hM.rsp
  have hm : Match (EB k 61 m st) SB st.data := by match_with using [SB] [hrsp] []
  ok_split wE_ok with hk hcx hdx2 hsi hdi h14 h15 hsp hw0 hww hr
  refine walk_then hp wE hwf (by walk_ret) hpc hm ⟨fun st2 ⟨hm2, _, hpc2⟩ => ?_, trivial⟩
  have hf2 := walk_fr hm2 hwf rfl hBn (n := 8) (by decide) hww
  have hk2 : Kept st.data.dmem st2.data.dmem := hm2.kept hwf
  have hsp2 : rspOf st2.data = B m := (reg_of hm2 hsp).trans (ptr0 rfl)
  have hdi2 : reg st2.data .rdi = B m + BitVec.ofNat 64 16 := (reg_of hm2 hdi).trans hM.r12
  have hn2 : (reg st2.data .rsi).toNat = 3 := by rw [show reg st2.data .rsi = _ from reg_of hm2 hsi]; rfl
  have hn2' : X86.Auto.PE.nOf st2.data = 3 := hn2
  have hb2 : X86.Auto.PE.baseOf st2.data = B m + BitVec.ofNat 64 16 := hdi2
  have hB16 : (B m + BitVec.ofNat 64 16).toNat = (B m).toNat + 16 := toNat_add_ofNat _ _ (by omega_only [hB, h0, w0])
  have hws : WordsAt st2.data.dmem (B m) (wsC m) :=
    words_keepB hpre hM.words (lo := 0) (hi := 8) (by rw [Nat.sub_zero, BitVec.add_zero]; exact hf2)
      (by rw [wsC_fst]; decide) (by decide)
  have hX8 : ∀ q, InRange (B m) 8 q → InRange (W 760 m) (stack + 760) q := fun q h =>
    B_in hpre (o := 0) (n := 8) (by decide) (by rw [BitVec.add_zero]; exact h)
  obtain ⟨eW, eW1, eW2⟩ := pe_w hpre hsp2
  obtain ⟨wM, wN⟩ := winM hpre hM.ko (b := X86.Auto.PE.W st2.data) (n := 72) eW1 eW2
  have hfW := hpre.fmW
  unfold Apart at hfW
  have hpre2 : X86.Auto.PE.Pre st2.data := by
    refine ⟨by rw [hn2']; decide, by rw [hn2']; decide, ?_, ?_, wM.of_kept hk2, wN, ?_,
      (keptM hM.ko hpre.fmM (sOut hpre hpre.fmN fun hc => (hpre.fmS hc).symm)).of_kept hk2, hpre.fmN, hpre.fmA,
      ?_, ?_⟩
    · rw [hn2', hb2]
      exact mapped_sub (hBm.of_kept hk2) hBn (by rw [hB16]; omega_only []) (by rw [hB16]; omega_only [])
    · rw [hn2', hb2]; unfold NoWrap; rw [hB16]; omega_only [hB, h0, w0]
    · rw [hn2', hb2]; unfold Apart; rw [hB16, eW]; omega_only [hB, h0]
    · unfold X86.Auto.PE.tab Apart; omega_only [hfW, eW1, eW2]
    · rw [hn2', hb2]; unfold X86.Auto.PE.tab Apart; rw [hB16]; omega_only [hfW, hB, hW, h0]
  refine call_leaf hpc2 hpe hpre2 fun st3 hpc3 hsp3 hq => .done _ ⟨hpc3, ?_⟩
  obtain ⟨hax3, hdx3, hd3, hcs, hk3, hdf3⟩ := hq
  have cw : ∀ p ∈ coefWs m, word st2.data.dmem (B m + BitVec.ofNat 64 p.1) = p.2 := fun p hp =>
    hws p (List.mem_append_right _ hp)
  have hcoef : PolyEval.coeffs st2.data = [pair (z1 m) (z0 m), pair (c1hi m) (c1lo m), pair (i1 m) (i0 m)] := by
    unfold PolyEval.coeffs
    rw [hn2, hdi2, show List.range 3 = [0, 1, 2] from rfl]
    simp only [List.map_cons, List.map_nil, word128, BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [cw (16, z0 m) List.mem_cons_self, cw (24, z1 m) (List.mem_cons_of_mem _ List.mem_cons_self),
      cw (32, c1lo m) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)),
      cw (40, c1hi m) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))),
      cw (48, i0 m) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ List.mem_cons_self)))),
      cw (56, i1 m) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))]
  have hpt : PolyEval.point st2.data = pair (ch1 m) (ch0 m) := by
    unfold PolyEval.point
    rw [show reg st2.data .rcx = ch1 m from (reg_of hm2 hcx).trans hdx,
      show reg st2.data .rdx = ch0 m from (reg_of hm2 hdx2).trans hax]
  have hacc : X86.Auto.PE.acc st2.data 0 = nv m := by
    unfold X86.Auto.PE.acc nv
    rw [fmKeep hpre hM.fr hf2 hX8, List.drop_zero, hcoef, hpt]
  have hXs : ∀ q, (InRange (B m) 8 q ∨ InRange (X86.Auto.PE.W st2.data) 64 q) →
      InRange (W 760 m) (stack + 656) q := by
    intro q h
    have := q.isLt
    rcases h with h | h
    · unfold InRange at h ⊢
      rw [BitVec.toNat_sub] at h ⊢
      omega_only [h, this, hB, hW, h0]
    · unfold InRange at h ⊢
      rw [BitVec.toNat_sub, eW] at h
      rw [BitVec.toNat_sub]
      omega_only [h, this, hB, hW, h0]
  have hXw : ∀ q, (InRange (B m) 8 q ∨ InRange (X86.Auto.PE.W st2.data) 64 q) →
      InRange (W 760 m) (stack + 760) q := fun q h => by
    have h1 := hXs q h
    unfold InRange at h1 ⊢
    omega_only [h1]
  have hfr3 := hf2.trans hd3
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8⟩ := hM.mem hpre hfr3 (fun q h => .inr (hXs q h)) (hk2.trans hk3)
  have htg := hM.trW hpre hfr3 hXw
  refine ⟨hax3.trans (by rw [hacc]), hdx3.trans (by rw [hacc]),
    (hcs _ rfl).trans ((reg_of hm2 h14).trans hax), (hcs _ rfl).trans ((reg_of hm2 h15).trans hdx),
    ⟨(hcs _ rfl).trans ((keep_of hm2 hk (by simp)).trans hM.rbx),
    (hcs _ rfl).trans ((keep_of hm2 hk (by simp)).trans hM.r12), by rw [hsp3, hsp2], m1,
    hdf3.trans (hm2.df.trans hM.df), htg.1, htg.2, m2, m3, m4, m5, m6, m7, m8⟩⟩

end

end X86.Pilot.Round
