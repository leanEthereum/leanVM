module

public import X86.Pilot.NC7Round7
public import X86.Pilot.NC7Round5
public import X86.Pilot.NC7Iota
public import X86.Pilot.NC7Iota2
public import X86.Pilot.NC7Iota3
public import X86.Pilot.NC7Iota4

/-!
# `New_call_7`: ι (484 to 518)

`i484`: round `r`'s walk (`wI r`, decided by `iOk r` for the 24 rounds) flips lane 0's words by the round constant
read from its table; the state is then `stateAt r` (`L518`).
-/

namespace X86.Pilot.NC7Round8

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Model.Keccak X86.Code.F.New_call_7 X86.Pilot.NC7Walks
  X86.Pilot.NC7Model X86.Pilot.NC7Inv1 X86.Pilot.NC7Inv2 X86.Pilot.NC7Steps1 X86.Pilot.NC7Steps3
  X86.Pilot.NC7Steps4 X86.Pilot.NC7Steps5 X86.Pilot.NC7Steps8 X86.Pilot.NC7Steps12 X86.Pilot.NC7Steps19
  X86.Pilot.NC7Steps23 X86.Pilot.NC7Iota X86.Pilot.NC7Round1 X86.Pilot.NC7Round2 X86.Pilot.NC7Round5
  X86.Pilot.NC7Round7

@[expose] public section

variable [Host] [AllocModel]

/-- **ι done** (518): round `r`'s state complete, `u` its `linear` input. -/
structure L518 (k : Nat) (m : MachineData) (g : Nat) (sP uP oP : BitVec 64) (r : Nat) (st : MachineState) :
    Prop where
  pc : st.pc = Host.addrOf (k + 518)
  rb : RB m g sP uP oP r st.data
  r10 : reg st.data .r10 = BitVec.ofNat 64 r
  r12 : reg st.data .r12 = sP
  rbp : reg st.data .rbp = G m + BitVec.ofNat 64 21216
  u : UDone m g uP r st.data.dmem
  sat : SAt m g sP r st.data.dmem

omit [Host] [AllocModel] in
theorem rc_alias (T : BitVec 64) (a : Nat) :
    BitVec.ofNat 64 (a + 16) + (T - BitVec.ofNat 64 16) = T + BitVec.ofNat 64 a := by
  rw [BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 16) (T - BitVec.ofNat 64 16),
    BitVec.sub_add_cancel, BitVec.add_comm]

omit [Host] [AllocModel] in
theorem rcBytes_len : rcBytes.length = 192 := by decide +kernel

omit [Host] [AllocModel] in
theorem i_ok {r : Nat} (h1 : 1 ≤ r) (h2 : r ≤ 24) : iOk r = true := by
  by_cases a : r ≤ 6
  · have := List.all_eq_true.mp i_ok1 (r - 1) (List.mem_range.mpr (by omega))
    rwa [Nat.sub_add_cancel h1] at this
  by_cases b : r ≤ 12
  · have := List.all_eq_true.mp i_ok2 (r - 7) (List.mem_range.mpr (by omega))
    rwa [Nat.sub_add_cancel (by omega)] at this
  by_cases c : r ≤ 18
  · have := List.all_eq_true.mp i_ok3 (r - 13) (List.mem_range.mpr (by omega))
    rwa [Nat.sub_add_cancel (by omega)] at this
  · have := List.all_eq_true.mp i_ok4 (r - 19) (List.mem_range.mpr (by omega))
    rwa [Nat.sub_add_cancel (by omega)] at this

omit [Host] [AllocModel] in
theorem iota_lo (r : Nat) (s : Buf) {k : Nat} (hk : k < 512) :
    iota r s k = if ((keccakRC.getD (r - 1) 0).toNat >>> (k / 8)) % 2 = 1 then ~~~s k else s k := by
  unfold iota
  simp only [show k / 8 < 64 by omega, true_and]

omit [Host] [AllocModel] in
theorem iota_hi (r : Nat) (s : Buf) {k : Nat} (hk : 512 ≤ k) : iota r s k = s k := by
  unfold iota
  simp only [show ¬k / 8 < 64 by omega, false_and, ↓reduceIte]

/-- **ι** (484 to 518). -/
theorem i484 {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : PreR m) {g : Nat} {sP uP oP : BitVec 64}
    {r : Nat} (st : MachineState) (hI : I484 k m g sP uP oP r st) :
    Eventually (step1 Host.exe) (L518 k m g sP uP oP r) st := by
  have hP := hpre.toPre
  have hT := hpre.toTables
  have htf := hI.rb.rf.tf
  have hcf := htf.cf
  have hr1 := hI.rb.r1
  have hrl := hI.rb.rl
  have hl24 := NC7Steps20.last_le m
  obtain ⟨hmG, hnG⟩ := mapG hP hcf.kept
  unfold NoWrap at hnG
  have hsB := htf.sB
  have hsG := s_frame hP hsB
  have hsnw := hsB.nw
  unfold NoWrap at hsnw
  have hrc : BytesAt st.data.dmem (tbl rcL) rcBytes := tbl_keep hpre (Nat.le_of_lt htf.hi) htf.frame hT.rcAt
    (by rw [rcBytes_len]; exact hT.rcNw) (by rw [rcBytes_len]; exact hT.rcF) (by rw [rcBytes_len]; exact hT.rcO)
    (by rw [rcBytes_len]; exact hT.rcR)
  have hmRc : Mapped st.data.dmem (tbl rcL) 192 := rcBytes_len ▸ Mapped.of_bytesAt hrc
  have hrcN := hT.rcNw
  unfold NoWrap at hrcN
  have hGrc := tbl_frame hP hT.rcF
  have hmRc0 : Mapped m.dmem (tbl rcL) 192 := rcBytes_len ▸ Mapped.of_bytesAt hT.rcAt
  have hsrc := AllocZeroed.fresh_apart ⟨hsB.nw, hsB.fresh, hsB.map, hsB.rg⟩ (by decide) hmRc0 (by decide) hT.rcNw
  unfold Apart at hsrc
  have hmS := hsB.map
  let E := Env.ofMachine st.data [(G m, 41720), (sP, 102400), (tbl rcL, 192)] (fun _ => 0) 0
  have hwf : E.WF := by env_auto
  have hm : Match E (SI r) st.data := by
    have h0 : Match E (init [41720, 102400, 192] [(.rsp, .ptr 0 8), (.r10, .lit r)]) st.data :=
      match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨htf.rsp.trans (eval_ptr rfl 8).symm, hI.r10, trivial⟩ trivial
        trivial trivial
    unfold SI
    refine ((h0.withKnownWords fun w hw => ?_).withAlias ?_).withKnownTable (r := 2) hrc rc_ok
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      subst hw
      exact ⟨rfl, G m, 41720, rfl, hmG.shift (by decide),
        (hcf.word_at (by simp [wsR, wsB])).trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm⟩
    · rw [Env.base_eq rfl]
      first
      | rw [show (8 * ((r : Int) - 1)) = ((8 * (r - 1) : Nat) : Int) by omega]
      | skip
      rw [BitVec.ofInt_natCast]
      simp only [rcS, Sym.eval, BinOp.apply, low_W64, ext_W64]
      rw [show 8 * (r + 1) = 8 * (r - 1) + 16 by omega]
      exact rc_alias _ _
  have hok := i_ok hr1 (by omega)
  unfold iOk at hok
  split at hok
  · next lf hw =>
    ok_split hok with hstop hcond hvals hww hsp hbp hr12 hr10 hkp hrg
    refine walk_cases hp hw hwf (fun l hl => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      subst hl
      rw [hstop]
      exact trivial) hI.pc hm fun l hl st1 ⟨hm1, hc1, hpc1⟩ => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    subst hl
    rw [hstop] at hpc1
    simp only [Stop.Ok] at hpc1
    have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (sP + BitVec.ofNat 64 0) (4096 - 0)) :=
      hm1.sameOutside_range hwf hww (r := 1) (sz := 102400) (lo := 0) (hi := 4096) rfl (by unfold NoWrap; omega)
        (by decide)
    have hXs : ∀ q, InRange (sP + BitVec.ofNat 64 0) (4096 - 0) q → InRange sP 102400 q :=
      fun q h => h.widen (by decide) hsB.nw (by decide)
    have hk1 := hm1.kept hwf
    have hnF : ∀ o, o < 41720 → ¬InRange (sP + BitVec.ofNat 64 0) (4096 - 0) (G m + BitVec.ofNat 64 o) :=
      fun o ho h => frame_notS hP hsB ho (hXs _ h)
    have hcf1 : CallFrame m (G m) (wsR m g sP uP oP) st1.data :=
      hcf.keep hf1 (fun p hp j' hj' h => hnF (p.1 + j')
        (by have := inFrame_of (ws := wsR m g sP uP oP) (by simp [wsR, wsB, wsG, wsE, wsX]) p hp; omega)
        (by rwa [BitVec.add_assoc, ← BitVec.ofNat_add] at h)) hm1.df hk1
    have hsp1 : rspOf st1.data = G m + BitVec.ofNat 64 8 := by
      show st1.data.regs.get64 .rsp = _
      rw [reg_of hm1 hsp]
      exact eval_ptr rfl 8
    have hrf1 : RF m g sP uP oP st1.data := RF.step hP hI.rb.rf hcf1 hsp1 hf1
      (fun q h => .inr (.inl (hXs q h))) hk1 (hnF 23 (by decide))
    have h14 : st1.data.regs.get64 .r14 = st.data.regs.get64 .r14 := reg_all hm1 hkp (by simp)
    refine .done _ ⟨hpc1, RB.next hI.rb hrf1
      (hf1.word fun i hi h => hnF (80 + i) (by omega) (by rwa [BitVec.add_assoc, ← BitVec.ofNat_add] at h))
      (hf1.word fun i hi h => hnF (96 + i) (by omega) (by rwa [BitVec.add_assoc, ← BitVec.ofNat_add] at h))
      h14 (fun j' hj' => by
        rw [hf1.word fun i hi h => not_inRange_of_apart hI.rb.rf.os hI.rb.rf.oB.nw hsB.nw (i := 8 * j' + i)
          (by omega) (hXs _ (by rwa [BitVec.add_assoc, ← BitVec.ofNat_add] at h))]
        exact hI.rb.out j' hj'), ?_, ?_, ?_, fun k' hk' => ?_, fun k' hk' => ?_⟩
    · show st1.data.regs.get64 .r10 = _
      rw [reg_of hm1 hr10]
      rfl
    · show st1.data.regs.get64 .r12 = _
      rw [reg_of hm1 hr12]
      exact (eval_ptr rfl 0).trans (BitVec.add_zero _)
    · show st1.data.regs.get64 .rbp = _
      rw [reg_of hm1 hbp]
      exact eval_ptr rfl 21216
    · rw [hf1.word fun i hi h => not_inRange_of_apart htf.su.symm htf.uB.nw hsB.nw (i := 8 * k' + i) (by omega)
        (hXs _ (by rwa [BitVec.add_assoc, ← BitVec.ofNat_add] at h))]
      exact hI.u k' hk'
    · obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
      show _ = iota (r' + 1) (chi (linear (stateAt (inpOf m) g r'))) k'
      have hcv := hI.cv k' hk'
      rw [Nat.add_sub_cancel] at hcv
      by_cases hlo : k' < 512
      · rw [iota_lo _ _ hlo, hm1.word hwf (r := 1) (sz := 102400) (o := 8 * k') (by rw [hrg]; rfl) rfl (by omega)]
        have hv := List.all_eq_true.mp hvals k' (List.mem_range.mpr hlo)
        simp only [beq_iff_eq] at hv
        rw [hv]
        unfold iotaS
        have hld : E.load 1 (8 * k') 8 = chi (linear (stateAt (inpOf m) g r')) k' := by
          rw [load_eq (r := 1) rfl hmS (by omega)]
          exact hcv
        split
        · next h => simp only [Sym.eval, UnOp.apply, low_W64, ext_W64, hld]
        · next h => simp only [Sym.eval, hld]
      · rw [iota_hi _ _ (by omega), hf1.word fun i hi h => notIn_blk hsB.nw (o := 0) (len := 4096 - 0)
          (a := 8 * k' + i) (by decide) (by decide) (by omega) (by omega)
          (by rwa [BitVec.add_assoc, ← BitVec.ofNat_add] at h)]
        exact hcv
  · exact absurd hok (by simp)

/-- **χ and ι** (446 to 518). -/
theorem qi {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : PreR m)
    (hal : Spec (Labels.label alongL) Along.Pre Along.Post) {g : Nat} {sP uP oP : BitVec 64} {r : Nat}
    (st : MachineState) (hQ : Q446 k m g sP uP oP r 0 st) : Eventually (step1 Host.exe) (L518 k m g sP uP oP r) st :=
  Eventually.bind (ql hp hpre hal st hQ) fun s1 h1 => i484 hp hpre s1 h1

end

end X86.Pilot.NC7Round8
