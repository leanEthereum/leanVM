module

public import NativeRustcProverX64.Transcript.Proof.AbsorbNonceInv
public import NativeRustcProverX64.Transcript.Proof.Frame
public import NativeRustcProverX64.Transcript.Proof.Rodata
public import NativeRustcX64.KeccakF.Spec

/-!
# `transcript_absorb_nonce` on x86-64

**`absorb_nonce_spec`**: rustc's `transcript_absorb_nonce`, placed anywhere in a program that
holds `keccak_f`, meets its contract (`AbsorbNoncePre`, `AbsorbNoncePost`). The prologue
pushes the registers and loads the count of waiting scalars (`enter_spec`); four waiting scalars
are permuted first and the rate zeroed (`full_spec`), else the count is the scalar's place
(`room_spec`); the nonce, two zero limbs and its tag are stored there and the state permuted
(`store_spec`); the epilogue (`b6`) keeps the challenge, zeroes the rate and the count, pops the
registers and returns.

**`absorb_nonce_confined`**, **`absorb_nonce_correct`**: the end statements of
`ProverAsm.Statement.Transcript.X64`, from the contract by the frame of a call (`returns_of_post`,
`returns_of_frame`).
-/

namespace NativeRustcProverX64.Transcript

open NativeRustc NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.KeccakF NativeRustcX64.Hasher
open ProverAsm.Statement.Transcript ProverAsm.Statement.Transcript.X64 NativeProver.Transcript
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash

namespace AbsorbNonce

public section

variable [Host] {k : Nat}

/-- **A permutation**: from a call of `keccak_f` on the state's lanes `A`, made after the
prologue with the return address pushed, to its return with lanes `keccakF1600 A`. -/
theorem call_spec
    (hkf : Spec (Labels.label NativeRustcX64.Common.KeccakF.entryLabel) KeccakFPre KeccakFPost)
    {m0 m : MachineData} (hpre : AbsorbNoncePre m0) {env : Env} {next : Int64}
    {st : MachineState} {A : KeccakState}
    (hpc : PcOk env (.call NativeRustcX64.Common.KeccakF.entryLabel) next st)
    (hfr : Frame m0 m) (hs : Saved m st.data) (hrsp : rspOf st.data = frm m0)
    (hrdi : reg st.data .rdi = fsAt m0 + BitVec.ofNat 64 32)
    (hd : ∀ p, ¬ChgL m0 p → st.data.dmem.get? p = m.dmem.get? p)
    (hA : BytesAt st.data.dmem (fsAt m0 + BitVec.ofNat 64 32) (Keccak.stateBytes A)) :
    Eventually (step1 Host.exe)
      (fun st' => st'.pc = next ∧ Permuted m0 (keccakF1600 A) st'.data) st := by
  have g := geo_of hpre
  have hfrN := frm_toNat g
  have hs320 := g.s
  have hsbN : (rspOf m0 - BitVec.ofNat 64 absorbNonceStackSize).toNat = (spAt m0).toNat - 320 :=
    Update.stackBelow_toNat hs320
  have hsb : stackBelow st.data 288 = rspOf m0 - BitVec.ofNat 64 absorbNonceStackSize := by
    apply BitVec.eq_of_toNat_eq
    rw [hsbN, stackBelow, hrsp, Update.toNat_sub_ofNat (by rw [hfrN]; omega), hfrN]
    omega
  have hrdiN : (fsAt m0 + BitVec.ofNat 64 32).toNat = (fsAt m0).toNat + 32 :=
    toNat_add_ofNat' (by have := g.f; omega)
  have hsame : SameOutside m0.dmem st.data.dmem (Chg m0) := fun p hp => by
    rw [hd p fun h => hp (chg_of_chgL g h)]
    exact hfr.same p hp
  have hkept : Kept m0.dmem st.data.dmem := fun p hp => hs.2 p (hfr.kept p hp)
  refine call_then hpc hkf ?pre fun st' hpc' hrsp' hpost => ?_
  case pre =>
    refine ⟨⟨?_, ?_, fun i hi => ?_⟩, ⟨fun i hi => ?_, g.nw, ?_⟩, fun i hi => ?_, ?_, ?_, ?_⟩
    · show 288 ≤ (rspOf st.data).toNat
      rw [hrsp, hfrN]
      omega
    · rw [hrsp, hfrN]
      have := g.s8
      omega
    · show (st.data.dmem.get? (stackBelow st.data 288 + _)).isSome
      rw [hsb]
      exact hkept _ (hpre.1.2.2 i (by
        have h' : keccakFStack = 288 := rfl
        rw [h'] at hi
        show i < 320 + 8
        omega))
    · have hi' := hi
      rw [Update.rcBytes_length] at hi'
      rw [hsame _ (by
        rw [chg_iff g, toNat_add_ofNat' (by have := g.nw; omega)]
        have := g.fr
        have := g.rs
        omega)]
      exact hpre.2.1.1 i hi
    · show _ + 192 ≤ (stackBelow st.data 288).toNat ∨ (stackBelow st.data 288).toNat + 296 ≤ _
      rw [hsb, hsbN]
      have := g.rs
      omega
    · show (st.data.dmem.get? (reg st.data .rdi + _)).isSome
      rw [hrdi, add_ofNat_add]
      exact hkept _ (hpre.2.2.2.1 _ (by omega))
    · show (reg st.data .rdi).toNat + 200 ≤ _
      rw [hrdi, hrdiN]
      have := g.f
      omega
    · show (reg st.data .rdi).toNat + 200 ≤ (stackBelow st.data 288).toNat ∨
        (stackBelow st.data 288).toNat + (288 + 8) ≤ (reg st.data .rdi).toNat
      rw [hrdi, hrdiN, hsb, hsbN]
      have := g.fs
      omega
    · show (reg st.data .rdi).toNat + 200 ≤ rcAddr.toNat ∨
        rcAddr.toNat + 192 ≤ (reg st.data .rdi).toNat
      rw [hrdi, hrdiN]
      have := g.fr
      omega
  obtain ⟨hbytesK, hsameK, hsavedK⟩ := hpost
  have hrdi' : reg st.data .rdi = _ := hrdi
  simp only [NativeRustcX64.reg] at hrdi'
  have hbytes : bytesOf st.data.dmem (fsAt m0 + BitVec.ofNat 64 32) 200 = Keccak.stateBytes A := by
    rw [← Keccak.length_stateBytes A]
    exact bytesOf_of_bytesAt hA
  simp only [hrdi', hbytes, Keccak.keccakF_stateBytes, show keccakFStack = 288 from rfl]
    at hbytesK hsameK
  rw [hsb] at hsameK
  refine Eventually.done _ ⟨hpc', hfr.update g (hs.trans hsavedK)
    (hrsp'.trans (by rw [hrsp, hfr.rsp])) fun p hp => ?_, hbytesK⟩
  rw [hsameK p fun hr => hp ?_, hd p hp]
  rw [chgL_iff g]
  rcases hr with hr | hr
  · rw [inRange_iff (by rw [hrdiN]; have := g.f; omega), hrdiN] at hr
    omega
  · rw [inRange_iff (by rw [hsbN]; have := g.s8; omega), hsbN] at hr
    omega

/-- **The prologue**: the registers pushed, the state's tag read as zero and the count loaded,
at the permutation of four waiting scalars or at `.LAbsorbNonce_3`. -/
theorem enter_spec (hp : Placed code k) {m0 : MachineData} (hpre : AbsorbNoncePre m0)
    {L : KeccakState} {n : UInt64} (hE : Held m0.dmem (fsAt m0) L n) :
    Eventually (step1 Host.exe)
      (fun st => st.pc = Host.addrOf (k + if n = 4 then b2Offset else b4Offset) ∧
        Entered m0 L n st.data)
      ⟨m0, Host.addrOf (k + b0Offset)⟩ := by
  have g := geo_of hpre
  have hfrN := frm_toNat g
  let env0 := Env.ofMachine m0 [(frm m0, 40), (fsAt m0, 240)]
  have hwf0 : env0.WF := by
    refine Env.wf_of ⟨⟨frm_mapped hpre, ?_⟩, ⟨hpre.2.2.2.1, g.f⟩, trivial⟩
      (List.pairwise_pair.mpr ?_)
    · show (frm m0).toNat + 40 ≤ _
      rw [hfrN]
      have := g.s8
      have := g.s
      omega
    · show (frm m0).toNat + 40 ≤ (fsAt m0).toNat ∨ (fsAt m0).toNat + 240 ≤ (frm m0).toNat
      rw [hfrN]
      have := g.fs
      have := g.s
      omega
  have hm0 : Match env0 entryS m0 :=
    match_ofMachine (sregions := [40, 240]) (known := [(.rsp, .ptr 0 32), (.rdi, .ptr 1 0)])
      (labels := []) (bounds := []) (aliases := []) ⟨rfl, rfl, trivial⟩
      ⟨show rspOf m0 = (spAt m0 - 32#64) + BitVec.ofInt 64 32 by
          rw [show BitVec.ofInt 64 32 = 32#64 from rfl]
          exact (BitVec.sub_add_cancel _ _).symm,
        (BitVec.add_zero _).symm, trivial⟩ trivial trivial trivial
  have htag : env0.load 1 0 8 = 0#64 := load_of_wordAt (r := 1) hE.tag
  have hcnt : env0.load 1 232 8 = n.toBitVec := load_of_wordAt (r := 1) hE.count
  refine exec_then (hb0 hp) run_b0 hwf0 nofun hm0 fun st1 hm1 hpc1 => ?_
  obtain ⟨m1, pc1⟩ := st1
  simp only [PcOk, SBool.eval, Sym.eval, CmpOp.apply, low_W64, htag, Nat.add_assoc, b0_next]
    at hpc1
  subst hpc1
  refine exec_then (hb1 hp) (exec_after run_b0 run_b1) hwf0 nofun hm1 fun st hm hpc => ?_
  simp only [PcOk, SBool.eval, Sym.eval, CmpOp.apply, low_W64, hcnt, Nat.add_assoc, b1_next]
    at hpc
  have hl := b1_mem
  rw [after_eq run_b0, after_eq (exec_after run_b0 run_b1)] at hl
  have hw : ∀ p, ¬((spAt m0).toNat - 24 ≤ p.toNat ∧ p.toNat < (spAt m0).toNat) →
      st.data.dmem.get? p = m0.dmem.get? p := fun p hp =>
    hm.get?_mem0 hwf0 fun ⟨w, hw, b, sz, hb, h1, h2⟩ => hp (by
      obtain ⟨hr, ho, hn⟩ := hl w hw
      change ([(frm m0, 40), (fsAt m0, 240)] : List (BitVec 64 × Nat))[w.r]? = some (b, sz) at hb
      rw [hr] at hb
      obtain ⟨rfl, rfl⟩ : frm m0 = b ∧ 40 = sz := by simpa using hb
      rw [hfrN] at h1 h2
      have := g.s
      omega)
  refine Eventually.done _ ⟨?_, ⟨?_, ?_, ?_, ?_, ?_, fun p hp => hw p ?_, hm.kept hwf0⟩, ?_, ?_⟩
  · rw [hpc]
    by_cases hn : n = 4
    · simp [hn]
    · have hn' : ¬n.toBitVec = 4#64 := fun h => hn (UInt64.toBitVec_inj.mp h)
      simp [hn, hn', lbl_3 hp]
  · exact (hm.regs .rbx _ rfl).trans (BitVec.add_zero _)
  · exact hm.regs .r14 _ rfl
  · exact (hm.regs .rsp _ rfl).trans rfl
  · simp only [AllOf, pushSlots]
    exact ⟨wordAt_write (v := .reg .rbx) (r := 0) (sz := 40) hm rfl (by decide) rfl,
      wordAt_write (v := .reg .r14) (r := 0) (sz := 40) hm rfl (by decide) rfl, trivial⟩
  · simp only [AllOf, keptRegs]
    exact ⟨hm.regs .rbp _ rfl, hm.regs .r12 _ rfl, hm.regs .r13 _ rfl, hm.regs .r15 _ rfl,
      trivial⟩
  · rw [chg_iff g] at hp
    have := g.s
    omega
  · refine hE.congr fun i hi => hw _ ?_
    rw [toNat_add_ofNat' (by have := g.f; omega)]
    have := g.fs
    have := g.s
    omega
  · exact (hm.regs .rdi _ rfl).trans hcnt

/-- **Four waiting scalars**: they are permuted, the rate and the count zeroed, and the nonce is
the first scalar of the next block. -/
theorem full_spec (hp : Placed code k)
    (hkf : Spec (Labels.label NativeRustcX64.Common.KeccakF.entryLabel) KeccakFPre KeccakFPost)
    {m0 m : MachineData} (hpre : AbsorbNoncePre m0) {L : KeccakState} {n : UInt64}
    (hent : Entered m0 L n m) :
    Eventually (step1 Host.exe)
      (fun st => st.pc = Host.addrOf (k + b5Offset) ∧ Mid m0 (duplexLanes L) 0 st.data)
      ⟨m, Host.addrOf (k + b2Offset)⟩ := by
  have g := geo_of hpre
  let env := Env.ofMachine m [(fsAt m0, 240), (frm m0, 40)] (fun _ => 0)
    (Host.addrOf (k + b3Offset)).toBitVec
  have hwf : env.WF := wf_head hpre hent.frame
  have hm : Match env headS m := match_headS hent.frame
  refine exec_then (hb2 hp) run_b2 hwf (fun _ _ => rfl) hm fun st2 hm2 hpc2 => ?_
  have hl := b2_mem
  rw [after_eq run_b2] at hl
  have hnw : ∀ p, ¬ChgL m0 p → st2.data.dmem.get? p = m.dmem.get? p := fun p hp =>
    hm2.get?_mem0 hwf fun hw => hp (chgL_of_written g (fun w hw => Or.inr (hl w hw)) hw)
  have hA : BytesAt st2.data.dmem (fsAt m0 + BitVec.ofNat 64 32) (Keccak.stateBytes L) :=
    fun i hi => by
      have hi200 : i < 200 := by simpa [Keccak.length_stateBytes] using hi
      rw [hm2.get?_mem0 hwf fun hw => ?_]
      · exact hent.held.lanes i hi
      · have := written_lim (r := 1) (lim := 8) rfl hl hw
        rw [frm_toNat g, add_ofNat_add, toNat_add_ofNat' (by have := g.f; omega)] at this
        have := g.fs
        have := g.s
        omega
  refine NativeRustcX64.Eventually.bind (call_spec hkf hpre hpc2 hent.frame
    (Match.saved hm hm2 hwf rfl (by decide)) ((hm2.regs .rsp _ rfl).trans (BitVec.add_zero _))
    ((hm2.regs .rdi _ rfl).trans rfl) hnw hA) fun st3 ⟨hpc3, hperm⟩ => ?_
  obtain ⟨m3, pc3⟩ := st3
  simp only at hpc3
  subst hpc3
  -- The rate and the count zeroed.
  let env3 := Env.ofMachine m3 [(fsAt m0, 240), (frm m0, 40)]
  have hwf3 : env3.WF := wf_head hpre hperm.frame
  have hm3 : Match env3 headS m3 := match_headS hperm.frame
  refine exec_then (hb3 hp) run_b3 hwf3 nofun hm3 fun st hm' hpc' => ?_
  have hl3 := b3_mem
  rw [after_eq run_b3] at hl3
  have hz := b3_lanes
  rw [after_eq run_b3] at hz
  simp only [PcOk, lbl_4 hp] at hpc'
  refine Eventually.done _ ⟨hpc', hperm.frame.update g (Match.saved hm3 hm' hwf3 rfl (by decide))
    (Match.reg_eq hm3 hm' rfl rfl) fun p hp => hm'.get?_mem0 hwf3 fun hw =>
      hp (chgL_of_written g (fun w hw => Or.inl (hl3 w hw)) hw), by decide,
    hm'.regs .rdi _ rfl, fun j hj => ?_⟩
  exact lanes_zeroRate hm' hz (fun j hj => hperm.lane hj) hj

/-- **Fewer than four waiting scalars**: the count, times four, is the lane the nonce is stored
at. -/
theorem room_spec (hp : Placed code k) {m0 m : MachineData} (hpre : AbsorbNoncePre m0)
    {L : KeccakState} {n : UInt64} (hent : Entered m0 L n m) (hn : n ≠ 4) :
    Eventually (step1 Host.exe)
      (fun st => st.pc = Host.addrOf (k + b5Offset) ∧ Mid m0 L n.toNat st.data)
      ⟨m, Host.addrOf (k + b4Offset)⟩ := by
  have g := geo_of hpre
  let env := Env.ofMachine m [(fsAt m0, 240), (frm m0, 40)]
  have hwf : env.WF := wf_head hpre hent.frame
  have hm : Match env headS m := match_headS hent.frame
  have hlt : n.toNat < 4 :=
    Nat.lt_of_le_of_ne hent.held.le fun h => hn (UInt64.toNat_inj.mp h)
  have hrdi : m.regs.get64 .rdi = n.toBitVec := hent.rdi
  have hshl : n.toBitVec <<< shiftCount .W64 (BitVec.ofNat 64 2) =
      BitVec.ofNat 64 (4 * n.toNat) := by
    apply BitVec.eq_of_toNat_eq
    rw [show shiftCount .W64 (BitVec.ofNat 64 2) = 2 from rfl, BitVec.toNat_shiftLeft,
      BitVec.toNat_ofNat, Nat.shiftLeft_eq, UInt64.toNat_toBitVec]
    omega
  refine exec_then (hb4 hp) run_b4 hwf nofun hm fun st hm' hpc => ?_
  have henv : ∀ r, env.regs r = m.regs.get64 r := fun _ => rfl
  simp only [PcOk, SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64, henv, hrdi,
    hshl, Nat.add_assoc, b4_next] at hpc
  have hmem : ∀ p, st.data.dmem.get? p = m.dmem.get? p := fun p =>
    hm'.get?_mem0 hwf fun ⟨_, hw, _⟩ => by simp at hw
  have hult : (BitVec.ofNat 64 (4 * n.toNat)).ult (BitVec.ofNat 64 22) = true := by
    rw [BitVec.ult, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    simp only [decide_eq_true_eq]
    omega
  rw [hult] at hpc
  refine Eventually.done _ ⟨hpc, hent.frame.update g (Match.saved hm hm' hwf rfl (by decide))
    (Match.reg_eq hm hm' rfl rfl) fun p _ => hmem p, hlt, ?_, fun j hj i hi => ?_⟩
  · rw [show reg st.data .rdi = _ from hm'.regs .rdi _ rfl]
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, henv, hrdi, hshl]
  · rw [hmem, ← add_ofNat_add]
    exact wordAt_of_stateBytes hent.held.lanes hj i hi

/-- **The nonce stored and permuted**: its word, two zero limbs and its tag over lanes `4 c` to
`4 c + 3`, then `keccak_f` on the lanes. -/
theorem store_spec (hp : Placed code k)
    (hkf : Spec (Labels.label NativeRustcX64.Common.KeccakF.entryLabel) KeccakFPre KeccakFPost)
    {m0 m : MachineData} (hpre : AbsorbNoncePre m0) {L : KeccakState} {c : Nat}
    (hmid : Mid m0 L c m) :
    Eventually (step1 Host.exe)
      (fun st => st.pc = Host.addrOf (k + b6Offset) ∧
        Permuted m0 (keccakF1600 (writeScalar L c (ofK (K.ofLane (nonceOf m0)))
          dsPowNonce.toUInt64)) st.data)
      ⟨m, Host.addrOf (k + b5Offset)⟩ := by
  have g := geo_of hpre
  let env := Env.ofMachine m [(fsAt m0, 240), (frm m0, 40)] (fun _ => 0)
    (Host.addrOf (k + b6Offset)).toBitVec
  have hwf : env.WF := wf_head hpre hmid.frame
  have hm : Match env (midS c) m := match_midS hmid.frame hmid.rdi
  obtain ⟨hrsp, hrdi, hkeeps⟩ := b5_regs c hmid.lt
  refine exec_then (hb5 hp) (run_b5 c hmid.lt) hwf (fun _ _ => rfl) hm fun st hm' hpc => ?_
  have hl := b5_mem c hmid.lt
  have hnw : ∀ p, ¬ChgL m0 p → st.data.dmem.get? p = m.dmem.get? p := fun p hp =>
    hm'.get?_mem0 hwf fun hw => hp (chgL_of_written g hl hw)
  have hA : BytesAt st.data.dmem (fsAt m0 + BitVec.ofNat 64 32)
      (Keccak.stateBytes (writeScalar L c (ofK (K.ofLane (nonceOf m0)))
        dsPowNonce.toUInt64)) := by
    refine bytesAt_stateBytes fun j hj => ?_
    have h := b5_lanes c hmid.lt j hj
    rw [add_ofNat_add, lane_writeScalar _ _ _ _ hj]
    by_cases h0 : j = 4 * c
    · rw [ite_pos' h0] at h ⊢
      exact wordAt_of_eq (wordAt_write (sz := 240) hm' rfl (by omega) h) hmid.frame.r14
    · rw [ite_neg' h0] at h ⊢
      by_cases h1 : j = 4 * c + 1
      · rw [ite_pos' h1] at h ⊢
        exact wordAt_write (sz := 240) hm' rfl (by omega) h
      · rw [ite_neg' h1] at h ⊢
        by_cases h2 : j = 4 * c + 2
        · rw [ite_pos' h2] at h ⊢
          exact wordAt_write (sz := 240) hm' rfl (by omega) h
        · rw [ite_neg' h2] at h ⊢
          by_cases h3 : j = 4 * c + 3
          · rw [ite_pos' h3] at h ⊢
            exact wordAt_write (sz := 240) hm' rfl (by omega) h
          · rw [ite_neg' h3] at h ⊢
            exact wordAt_keep (sz := 240) hm' rfl (by omega) h (hmid.lanes j hj)
  exact call_spec hkf hpre hpc hmid.frame (Match.saved hm hm' hwf rfl hkeeps)
    ((hm'.regs .rsp _ hrsp).trans (BitVec.add_zero _)) ((hm'.regs .rdi _ hrdi).trans rfl) hnw hA

end

end AbsorbNonce

open AbsorbNonce

public section

/-- **`transcript_absorb_nonce` meets its contract.** -/
theorem absorb_nonce_spec [Host] {k kKeccakF : Nat} (hp : Placed AbsorbNonce.code k)
    (hKeccakF : Placed Common.KeccakF.code kKeccakF) :
    Spec (Labels.label AbsorbNonce.entryLabel) AbsorbNoncePre AbsorbNoncePost := by
  intro m0 hpre
  have hkf := keccakF_spec hKeccakF
  have g := geo_of hpre
  obtain ⟨sponge0, hS0, hg0⟩ := hpre.2.2.1
  have hmap : Mapped m0.dmem (fsAt m0) 240 := hpre.2.2.2.1
  have hE := held_of_stateBytes hS0 hg0 hmap
  generalize duplexInput sponge0 = L at hE
  generalize sponge0.pending.length.toUInt64 = n at hE
  rw [lbl_entry hp]
  -- The prologue, and the lane the nonce is stored at.
  have hmid : Eventually (step1 Host.exe)
      (fun st => st.pc = Host.addrOf (k + b5Offset) ∧ ∃ L' c, Mid m0 L' c st.data ∧
        writeScalar L' c (ofK (K.ofLane (nonceOf m0))) dsPowNonce.toUInt64 =
          nonceInput L n (nonceOf m0))
      ⟨m0, Host.addrOf (k + b0Offset)⟩ := by
    refine NativeRustcX64.Eventually.bind (enter_spec hp hpre hE) fun st ⟨hpc, hent⟩ => ?_
    obtain ⟨d, pc⟩ := st
    simp only at hpc
    subst hpc
    by_cases hn : n = 4
    · rw [ite_pos' hn]
      refine NativeRustcX64.Eventually.mono (full_spec hp hkf hpre hent) fun st ⟨hpc, hm⟩ =>
        ⟨hpc, _, _, hm, ?_⟩
      rw [nonceInput, absorbLanes, ite_pos' hn]
    · rw [ite_neg' hn]
      refine NativeRustcX64.Eventually.mono (room_spec hp hpre hent hn) fun st ⟨hpc, hm⟩ =>
        ⟨hpc, _, _, hm, ?_⟩
      rw [nonceInput, absorbLanes, ite_neg' hn]
  refine NativeRustcX64.Eventually.bind hmid fun st ⟨hpc, L', c, hm, hin⟩ => ?_
  obtain ⟨d, pc⟩ := st
  simp only at hpc
  subst hpc
  -- The nonce stored and permuted.
  refine NativeRustcX64.Eventually.bind (store_spec hp hkf hpre hm) fun st ⟨hpc, hperm⟩ => ?_
  obtain ⟨d, pc⟩ := st
  simp only at hpc
  subst hpc
  rw [hin] at hperm
  generalize hK : keccakF1600 (nonceInput L n (nonceOf m0)) = A at hperm
  -- The epilogue.
  have hfr := hperm.frame
  let env := Env.ofMachine d [(fsAt m0, 240), (frm m0, 40)]
  have hwf : env.WF := wf_head hpre hfr
  have hm6 : Match env headS d := match_headS hfr
  have t32 : env.load 0 32 8 = (Keccak.lane A 0).toBitVec :=
    load_of_wordAt (r := 0) (hperm.lane (j := 0) (by decide))
  have t40 : env.load 0 40 8 = (Keccak.lane A 1).toBitVec :=
    load_of_wordAt (r := 0) (hperm.lane (j := 1) (by decide))
  have t48 : env.load 0 48 8 = (Keccak.lane A 2).toBitVec :=
    load_of_wordAt (r := 0) (hperm.lane (j := 2) (by decide))
  have t56 : env.load 0 56 8 = (Keccak.lane A 3).toBitVec :=
    load_of_wordAt (r := 0) (hperm.lane (j := 3) (by decide))
  have hsv := hfr.saved
  simp only [AllOf, pushSlots] at hsv
  obtain ⟨s0, s1, -⟩ := hsv
  have t16 : env.load 1 16 8 = reg m0 .rbx := load_of_wordAt (r := 1) s0
  have t24 : env.load 1 24 8 = reg m0 .r14 := load_of_wordAt (r := 1) s1
  have hrg := hfr.regs
  simp only [AllOf, keptRegs] at hrg
  obtain ⟨r0, r1, r2, r3, -⟩ := hrg
  refine exec_then (hb6 hp) run_b6 hwf nofun hm6 fun st hm' hpc' => ?_
  have hl := b6_mem
  rw [after_eq run_b6] at hl
  have hz := b6_lanes
  rw [after_eq run_b6] at hz
  have hmem' : ∀ p, ¬((fsAt m0).toNat ≤ p.toNat ∧ p.toNat < (fsAt m0).toNat + 240) →
      st.data.dmem.get? p = d.dmem.get? p := fun p hp =>
    hm'.get?_mem0 hwf fun hw => hp (written_in (r := 0) rfl hl hw)
  -- The state's 240 bytes.
  have hw0 : BytesAt st.data.dmem (fsAt m0 + BitVec.ofNat 64 0) (wordBytes 1) := by
    rw [wordBytes_toBitVec]
    exact wordAt_write (v := .lit 1) (r := 0) (sz := 240) hm' rfl (by decide) rfl
  have hw1 : BytesAt st.data.dmem (fsAt m0 + BitVec.ofNat 64 8)
      (wordBytes (Keccak.lane A 0 ^^^ Keccak.lane A 3)) := by
    rw [wordBytes_toBitVec, UInt64.toBitVec_xor, ← t32, ← t56]
    exact wordAt_write (v := .bin .xor .W64 (.load 0 32 8) (.load 0 56 8)) (r := 0) (sz := 240)
      hm' rfl (by decide) rfl
  have hw2 : BytesAt st.data.dmem (fsAt m0 + BitVec.ofNat 64 16)
      (wordBytes (Keccak.lane A 1 ^^^ Keccak.lane A 3)) := by
    rw [wordBytes_toBitVec, UInt64.toBitVec_xor, BitVec.xor_comm, ← t40, ← t56]
    exact wordAt_write (v := .bin .xor .W64 (.load 0 56 8) (.load 0 40 8)) (r := 0) (sz := 240)
      hm' rfl (by decide) rfl
  have hw3 : BytesAt st.data.dmem (fsAt m0 + BitVec.ofNat 64 24)
      (wordBytes (Keccak.lane A 2)) := by
    rw [wordBytes_toBitVec, ← t48]
    exact wordAt_write (v := .load 0 48 8) (r := 0) (sz := 240) hm' rfl (by decide) rfl
  have hlanes : BytesAt st.data.dmem (fsAt m0 + BitVec.ofNat 64 32)
      (lanesBytes (zeroRate A)) :=
    bytesAt_stateBytes fun j hj => by
      rw [add_ofNat_add]
      exact lanes_zeroRate hm' hz (fun j hj => hperm.lane hj) hj
  have hcnt : BytesAt st.data.dmem (fsAt m0 + BitVec.ofNat 64 232) (wordBytes 0) := by
    rw [wordBytes_toBitVec]
    exact wordAt_write (v := .lit 0) (r := 0) (sz := 240) hm' rfl (by decide) rfl
  have hfinal : bytesOf st.data.dmem (fsAt m0) 240 =
      wordBytes 1 ++ (challengeOf A).toBytes ++ lanesBytes (zeroRate A) ++ wordBytes 0 := by
    have hlen1 : (wordBytes (Keccak.lane A 0 ^^^ Keccak.lane A 3) ++
        wordBytes (Keccak.lane A 1 ^^^ Keccak.lane A 3)).length = 16 := by
      rw [List.length_append, length_wordBytes, length_wordBytes]
    have hlen2 : (wordBytes 1 ++ (challengeOf A).toBytes).length = 32 := by
      rw [List.length_append, length_wordBytes, length_toBytes]
      rfl
    have hlen3 : (wordBytes 1 ++ (challengeOf A).toBytes ++ lanesBytes (zeroRate A)).length =
        232 := by
      rw [List.length_append, hlen2, length_lanesBytes]
      rfl
    have hch : BytesAt st.data.dmem (fsAt m0 + BitVec.ofNat 64 8) (challengeOf A).toBytes := by
      rw [toBytes_challengeOf]
      exact bytesAt_append (o := 8) (n := 16)
        (bytesAt_append (o := 8) (n := 8) hw1 (length_wordBytes _) hw2) hlen1 hw3
    have hall := bytesAt_append (o := 0) (n := 232)
      (bytesAt_append (o := 0) (n := 32)
        (bytesAt_append (o := 0) (n := 8) hw0 (length_wordBytes _) hch) hlen2 hlanes) hlen3 hcnt
    rw [BitVec.add_zero] at hall
    have := bytesOf_of_bytesAt hall
    rwa [List.length_append, hlen3, length_wordBytes] at this
  refine Eventually.done _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [PcOk] at hpc'
    rw [hpc']
    simp only [Sym.eval]
    rw [retOf, load_ret g (frm_mapped hpre) hfr.same rfl rfl]
  · show reg st.data .rsp = _
    rw [show reg st.data .rsp = _ from hm'.regs .rsp _ rfl]
    show frm m0 + BitVec.ofInt 64 (40 : Nat) = _
    rw [frm, BitVec.ofInt_natCast]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
    have := (spAt m0).isLt
    show _ = ((spAt m0).toNat + 8) % _
    omega
  · -- The state has bound the nonce.
    intro sponge hS hgr
    obtain ⟨hL, hn⟩ := hE.unique (held_of_stateBytes hS hgr hmap)
    have := stateBytes_nonceBound hS (nonceOf m0)
    rw [← hL, ← hn] at this
    show StateBytes (bytesOf st.data.dmem (fsAt m0) 240) (nonceBound sponge (nonceOf m0))
    rw [hfinal, ← hK]
    exact this
  · -- Memory outside the state and the stack.
    intro p hp
    change ¬Chg m0 p at hp
    rw [hmem' p (by rw [chg_iff g] at hp; omega)]
    exact hfr.same p hp
  · -- The registers kept.
    intro r hr
    cases r <;> simp only [calleeSaved, Bool.false_eq_true] at hr
    · exact (hm'.regs .rbx _ rfl).trans t16
    · exact (hm'.regs .rbp _ rfl).trans r0
    · exact (hm'.regs .r12 _ rfl).trans r1
    · exact (hm'.regs .r13 _ rfl).trans r2
    · exact (hm'.regs .r14 _ rfl).trans t24
    · exact (hm'.regs .r15 _ rfl).trans r3
  · exact fun p hp => hm'.kept hwf p (hfr.kept p hp)

/-- `transcript_absorb_nonce` binds a grinding nonce, from an entry state with every byte outside
its regions unmapped. -/
theorem absorb_nonce_confined : AbsorbNonceConfined := by
  intro h kAbsorbNonce kKeccakF hAbsorbNonce hKeccakF sponge nonce initState retAddr hyps
  refine ⟨unmapped_confine _ _, ?_⟩
  have hL : @instLabelsOfHost (stripZmmsDfHost h) = @instLabelsOfHost h :=
    stripZmmsDfHost_labels h
  have hspec := @absorb_nonce_spec (stripZmmsDfHost h) _ _
    (hAbsorbNonce.toStripZmmsDf AbsorbNonce.code_noZmmsDf)
    (hKeccakF.toStripZmmsDf Common.KeccakF.code_noZmmsDf)
  rw [hL] at hspec
  have hcall := callHyps_confine (regions := absorbNonceRegions initState) hyps.call (.head _)
    (.tail _ (.tail _ (.head _)))
  have hstate := writableBuf_confine (regions := absorbNonceRegions initState) hyps.state
    (.tail _ (.head _))
  obtain ⟨bytes, hb, hat⟩ := stateAt_confine (regions := absorbNonceRegions initState) hyps.holds
    (.tail _ (.head _))
  have hbytes := bytesOf_of_bytesAt hat
  rw [length_stateBytes hb] at hbytes
  have hrc : roundConstsSize = 192 := by
    show rcTable.length = 192
    rw [rcTable_eq]
    exact Update.rcBytes_length
  refine returns_of_post hspec hcall
    ⟨hcall.stackOk, rcAt_of_callHyps hcall, ⟨sponge, hbytes ▸ hb, hyps.noGround⟩, hstate.1,
      hstate.2.1, hstate.2.2.1, hrc ▸ hstate.2.2.2⟩
    fun m' ⟨hbound, hsame, hsaved⟩ => ⟨⟨_, ?_, bytesAt_bytesOf fun i hi =>
      hsaved.2 _ (hstate.1 i hi)⟩, hsame, hsaved⟩
  have := hbound sponge (hbytes ▸ hb) hyps.noGround
  rwa [show reg initState .rsi = nonce.toBitVec from hyps.nonce] at this

/-- `transcript_absorb_nonce` binds a grinding nonce: `absorb_nonce_confined` on the whole
memory, by the frame of a restricted run. -/
theorem absorb_nonce_correct : AbsorbNonceCorrect :=
  fun hAbsorbNonce hKeccakF sponge nonce initState retAddr hyps =>
    returns_of_frame (fun _ _ hsub h ↦ stateAt_of_memSub hsub h)
      (absorb_nonce_confined hAbsorbNonce hKeccakF sponge nonce initState retAddr hyps).2

end

end NativeRustcProverX64.Transcript
