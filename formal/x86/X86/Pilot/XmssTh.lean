module

public import X86.Pilot.HashHasher
public import X86.Code.F.Hash_th_2
public meta import X86.Code.F.Hash_th_2
public meta import X86.Sym

/-!
# Pilot: `lean_xmss::hash::th`, a truncated Keccak-256 over a prefixed hasher

`th(pp, tw, payload) = truncate(hasher(pp, tw).update(payload).finalize())` (`crates/lean_xmss/src/hash.rs`):
`hash::hasher` (`X86.Pilot.HashHasher`) into a hasher on the stack, `update` with the payload, `finalize` into a digest
on the stack, its first 16 bytes the output. The output at RDI, the parameter at RSI, the tweak at RDX, the payload at
RCX with its length in R8. The contract: the output is the first two lanes of Keccak-256 of `pp | address(tw) |
payload` (`HasherModel.keccak256L`).
-/

namespace X86.Pilot.XmssTh

open X86.Sym X86.Model.Keccak X86.Code.F.Hash_th_2
open X86.Pilot.KeccakF (rcL rcBytes rcBytes_length tbl)
open X86.Pilot.HasherModel

@[expose] public section

def hshL : Label := "_RNvNtCs15Uoe0AK7G6_9lean_xmss4hash6hasher"
def updL : Label := "_RNvMCs2PBT4gprX9H_9keccak256NtB2_6Hasher6update"
def finL : Label := "_RNvMCs2PBT4gprX9H_9keccak256NtB2_6Hasher8finalize"

/-- The frame from the calls' return address up (region 0). -/
def SA : SState := init [424] [(.rsp, .ptr 0 416)]
/-- Between calls: the frame, the hasher in R12. -/
def SM : SState := init [424] [(.rsp, .ptr 0 8), (.r12, .ptr 0 40)]
/-- Back from `finalize`: the output (region 0), the frame (region 1), the digest in RBX. -/
def SF : SState := init [16, 424] [(.r15, .ptr 0 0), (.rbx, .ptr 1 8), (.rsp, .ptr 1 8)]

sym_walk wA := run code jumps [] 0 SA
sym_walk wB := run code jumps [] 12 SM
sym_walk wC := run code jumps [] 16 SM
sym_walk wD := run code jumps [] 20 SF

/-- The callee-saved registers the function never touches. -/
def kept2 : List Reg64 := [.rbp, .r13]

theorem wA_ok : (wA.S0.reg .rdi == some (.ptr 0 40) && wA.S0.reg .rsi == some (.reg .rsi) &&
    wA.S0.reg .rdx == some (.reg .rdx) && wA.S0.reg .rsp == some (.ptr 0 0) && wA.S0.reg .rbx == some (.reg .r8) &&
    wA.S0.reg .r12 == some (.ptr 0 40) && wA.S0.reg .r14 == some (.reg .rcx) && wA.S0.reg .r15 == some (.reg .rdi) &&
    kept2.all (fun q => wA.S0.reg q == some (.reg q)) &&
    loadSym wA.S0.mem 0 384 8 == .reg .rbx && loadSym wA.S0.mem 0 392 8 == .reg .r12 &&
    loadSym wA.S0.mem 0 400 8 == .reg .r14 && loadSym wA.S0.mem 0 408 8 == .reg .r15 &&
    writesWithin wA.S0 [(0, 0, 416)] && wA.S0.regions == [424]) = true := by decide +kernel

/-- A walk between calls: to the call with these arguments, the hasher in R12, the output in R15. -/
def midOk (S : SState) (rdi rsi : Sym) : Bool :=
  S.reg .rsp == some (.ptr 0 0) && S.reg .r15 == some (.reg .r15) && S.reg .r12 == some (.ptr 0 40) &&
    S.reg .rdi == some rdi && S.reg .rsi == some rsi && kept2.all (fun q => S.reg q == some (.reg q)) &&
    writesWithin S [(0, 0, 8)] && S.regions == [424]

theorem wB_ok : (midOk wB.S0 (.ptr 0 40) (.reg .r14) && wB.S0.reg .rdx == some (.reg .rbx)) = true := by
  decide +kernel
theorem wC_ok : (midOk wC.S0 (.ptr 0 8) (.ptr 0 40) && wC.S0.reg .rbx == some (.ptr 0 8)) = true := by
  decide +kernel
theorem wD_ok : (wD.S0.reg .rsp == some (.ptr 1 424) && wD.S0.reg .rbx == some (.load 1 384 8) &&
    wD.S0.reg .r12 == some (.load 1 392 8) && wD.S0.reg .r14 == some (.load 1 400 8) &&
    wD.S0.reg .r15 == some (.load 1 408 8) && kept2.all (fun q => wD.S0.reg q == some (.reg q)) &&
    loadSym wD.S0.mem 0 0 8 == .load 1 8 8 && loadSym wD.S0.mem 0 8 8 == .load 1 16 8 &&
    writesWithin wD.S0 [(0, 0, 16)] && wD.S0.regions == [16, 424]) = true := by decide +kernel

def outOf (m : MachineData) : BitVec 64 := m.regs.get64 .rdi
def plOf (m : MachineData) : BitVec 64 := m.regs.get64 .rcx
def plLen (m : MachineData) : Nat := (m.regs.get64 .r8).toNat
/-- The stack the function and its callees use: 1296 bytes below the return address. -/
def F (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 1296
/-- The frame from the calls' return address up. -/
def Fr (m : MachineData) : BitVec 64 := F m + BitVec.ofNat 64 880
/-- The hasher on the stack. -/
def hsh (m : MachineData) : BitVec 64 := F m + BitVec.ofNat 64 920
/-- The digest on the stack. -/
def dg (m : MachineData) : BitVec 64 := F m + BitVec.ofNat 64 888

/-- The hash input `pp | address(tw) | payload`. -/
def inp (m : MachineData) : List UInt8 :=
  HashHasher.ppB m ++ HashHasher.addrB m ++ bytesOf m.dmem (plOf m) (plLen m)

section
variable [Host]

/-- The precondition: the output, the parameter, the tweak, the payload and the stack data memory, each apart from
the stack, the parameter's and payload's ends addresses; the stack aligned and DF clear, as at a call; the round
constants, apart from the stack. -/
structure Pre (m : MachineData) : Prop where
  sp : 1296 ≤ (rspOf m).toNat
  fMap : Mapped m.dmem (F m) 1304
  fNw : NoWrap (F m) 1304
  al : (rspOf m).toNat % 16 = 8
  df : m.df = false
  oMap : Mapped m.dmem (outOf m) 16
  oNw : NoWrap (outOf m) 16
  oF : Apart (outOf m) 16 (F m) 1304
  pMap : Mapped m.dmem (HashHasher.ppOf m) 16
  pLt : (HashHasher.ppOf m).toNat + 16 < 2 ^ 64
  pF : Apart (HashHasher.ppOf m) 16 (F m) 1304
  tMap : Mapped m.dmem (HashHasher.twOf m) 10
  tNw : NoWrap (HashHasher.twOf m) 10
  tF : Apart (HashHasher.twOf m) 10 (F m) 1304
  mMap : Mapped m.dmem (plOf m) (plLen m)
  mLt : (plOf m).toNat + plLen m < 2 ^ 64
  mF : Apart (plOf m) (plLen m) (F m) 1304
  rcAt : BytesAt m.dmem (tbl rcL) rcBytes
  rcNw : NoWrap (tbl rcL) 192
  rcF : Apart (tbl rcL) 192 (F m) 1304

/-- The postcondition: the output the first two lanes of Keccak-256 of `pp | address(tw) | payload` (its first 16
bytes); every other byte as it was but the stack; the callee-saved registers kept. -/
def Post (m m' : MachineData) : Prop :=
  word m'.dmem (outOf m) = (lane (keccak256L (inp m)) 0).toBitVec ∧
    word m'.dmem (outOf m + BitVec.ofNat 64 8) = (lane (keccak256L (inp m)) 1).toBitVec ∧
    SameOutside m.dmem m'.dmem (fun p => InRange (outOf m) 16 p ∨ InRange (F m) 1296 p) ∧ Saved m m'

/-- The bounds the proofs use, on `toNat`. -/
structure Geo (m : MachineData) : Prop where
  f0 : (F m).toNat + 1304 ≤ 2 ^ 64
  fr : (F m).toNat + 1296 = (rspOf m).toNat
  frN : (Fr m).toNat = (F m).toNat + 880

theorem geo {m : MachineData} (hpre : Pre m) : Geo m := by
  have hs := hpre.sp
  have f0 := hpre.fNw
  unfold NoWrap at f0
  have hF : (F m).toNat + 1296 = (rspOf m).toNat := by
    unfold F
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  exact ⟨f0, hF, by unfold Fr; rw [toNat_add_ofNat _ _ (by omega)]⟩

omit [Host] in
theorem fr_off (m : MachineData) (o : Nat) : Fr m + BitVec.ofNat 64 o = F m + BitVec.ofNat 64 (880 + o) := by
  unfold Fr
  rw [← add_ofNat_add]

omit [Host] in
theorem fr_add (m : MachineData) : Fr m + BitVec.ofNat 64 416 = rspOf m := by
  rw [fr_off]
  exact BitVec.sub_add_cancel _ _

omit [Host] in
theorem bytesOf_congr {d d' : DataMem} {R : BitVec 64 → Prop} (hf : SameOutside d d' R) {a : BitVec 64} {n : Nat}
    (hR : ∀ i < n, ¬R (a + BitVec.ofNat 64 i)) : bytesOf d' a n = bytesOf d a n := by
  unfold bytesOf
  exact List.map_congr_left fun i hi => by rw [hf _ (hR i (List.mem_range.mp hi))]

/-- Between calls: RSP `o` above the calls' return address, the output in R15, the hasher in R12, the saves, the
frame, RBP and R13, DF. -/
structure Mid (m : MachineData) (o : Nat) (d : MachineData) : Prop where
  rsp : rspOf d = Fr m + BitVec.ofNat 64 o
  r15 : d.regs.get64 .r15 = outOf m
  r12 : d.regs.get64 .r12 = Fr m + BitVec.ofNat 64 40
  s384 : word d.dmem (Fr m + BitVec.ofNat 64 384) = m.regs.get64 .rbx
  s392 : word d.dmem (Fr m + BitVec.ofNat 64 392) = m.regs.get64 .r12
  s400 : word d.dmem (Fr m + BitVec.ofNat 64 400) = m.regs.get64 .r14
  s408 : word d.dmem (Fr m + BitVec.ofNat 64 408) = m.regs.get64 .r15
  cs : ∀ r ∈ kept2, d.regs.get64 r = m.regs.get64 r
  frame : SameOutside m.dmem d.dmem (InRange (F m) 1296)
  kept : Kept m.dmem d.dmem
  df : d.df = m.df

omit [Host] in
theorem kept2_cs : ∀ r ∈ kept2, calleeSaved r = true := by
  intro r hr
  simp only [kept2, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl <;> rfl

/-- **A call's return**: a callee writing below the saves keeps `Mid`. -/
theorem mid_ret {m : MachineData} (hpre : Pre m) {d d' : MachineData} (hM : Mid m 0 d) (hsv : Saved d d')
    (hsp : rspOf d' = rspOf d + 8#64) {R : BitVec 64 → Prop} (hf : SameOutside d.dmem d'.dmem R)
    (hR : ∀ p, R p → InRange (F m) 1264 p) : Mid m 8 d' := by
  obtain ⟨f0, _, frN⟩ := geo hpre
  refine ⟨by rw [hsp, hM.rsp, BitVec.add_zero], (hsv.1 .r15 rfl).trans hM.r15, (hsv.1 .r12 rfl).trans hM.r12,
    (hf.word fun i hi h => ?_).trans hM.s384, (hf.word fun i hi h => ?_).trans hM.s392,
    (hf.word fun i hi h => ?_).trans hM.s400, (hf.word fun i hi h => ?_).trans hM.s408,
    fun r hr => (hsv.1 r (kept2_cs r hr)).trans (hM.cs r hr),
    (hM.frame.trans hf).mono fun p h => h.elim id fun h => (hR p h).mono (by omega), hM.kept.trans hsv.2.1,
    hsv.2.2.trans hM.df⟩ <;>
  · have := hR _ h
    revert this
    range_omega

/-- The environment between calls. -/
abbrev EM (m d : MachineData) (ret : BitVec 64) : Env := Env.ofMachine d [(Fr m, 424)] (fun _ => 0) ret

theorem wf_EM {m d : MachineData} (hpre : Pre m) (hk : Kept m.dmem d.dmem) (ret : BitVec 64) : (EM m d ret).WF := by
  obtain ⟨f0, _, frN⟩ := geo hpre
  exact Env.wf_of ⟨⟨by unfold Fr; exact (hpre.fMap.shift (by omega)).of_kept hk, by
    unfold Fr; exact hpre.fNw.shift (by omega) (by omega)⟩, trivial⟩ (by simp)

theorem match_SM {m d : MachineData} {ret : BitVec 64} (hM : Mid m 8 d) : Match (EM m d ret) SM d :=
  match_ofMachine ⟨rfl, trivial⟩ ⟨hM.rsp.trans (eval_ptr rfl 8).symm, hM.r12.trans (eval_ptr rfl 40).symm, trivial⟩
    trivial trivial trivial

/-- **A walk between calls**: only the call's return address written. -/
theorem midWalk {m : MachineData} (hpre : Pre m) {d : MachineData} (hM : Mid m 8 d) {ret : BitVec 64} {S : SState}
    {st : MachineState} (hm : Match (EM m d ret) S st.data) (hwf : (EM m d ret).WF)
    (hsp : S.reg .rsp = some (.ptr 0 0)) (h15 : S.reg .r15 = some (.reg .r15)) (h12 : S.reg .r12 = some (.ptr 0 40))
    (hk2 : kept2.all (fun q => S.reg q == some (.reg q)) = true) (hww : writesWithin S [(0, 0, 8)] = true) :
    Mid m 0 st.data := by
  obtain ⟨f0, _, frN⟩ := geo hpre
  have hf : SameOutside d.dmem st.data.dmem (InRange (Fr m + BitVec.ofNat 64 0) (8 - 0)) :=
    hm.sameOutside_range hwf hww (r := 0) (sz := 424) (lo := 0) (hi := 8) rfl
      (by unfold NoWrap; omega) (by decide)
  simp only [BitVec.add_zero, Nat.sub_zero] at hf
  refine ⟨(hm.regs .rsp _ hsp).trans (eval_ptr rfl 0), (hm.regs .r15 _ h15).trans hM.r15,
    (hm.regs .r12 _ h12).trans (eval_ptr rfl 40), (hf.word fun i hi => ?_).trans hM.s384,
    (hf.word fun i hi => ?_).trans hM.s392, (hf.word fun i hi => ?_).trans hM.s400,
    (hf.word fun i hi => ?_).trans hM.s408,
    fun r hr => (hm.regs r _ (beq_iff_eq.mp (List.all_eq_true.mp hk2 r hr))).trans (hM.cs r hr),
    (hM.frame.trans hf).mono fun p h => h.elim id fun h => ?_, hM.kept.trans (hm.kept hwf), hm.df.trans hM.df⟩
  all_goals try range_omega
  unfold Fr at h
  exact h.widen (by omega) (hpre.fNw.mono (by omega)) (by decide)

/-- **`hash::hasher`**: the prefixed hasher of the parameter and the tweak at `p` and `t`. -/
theorem hasher_step {k : Nat} (hhs : Spec (Labels.label hshL) HashHasher.Pre HashHasher.Post) {m : MachineData}
    (hpre : Pre m) {st : MachineState} (hpc : st.pc = Labels.label hshL)
    (hret : retOf st.data = Host.addrOf (k + 12)) (hM : Mid m 0 st.data)
    (hdi : st.data.regs.get64 .rdi = Fr m + BitVec.ofNat 64 40)
    (hsi : st.data.regs.get64 .rsi = HashHasher.ppOf m) (hdx : st.data.regs.get64 .rdx = HashHasher.twOf m) :
    Eventually (step1 Host.exe) (fun st' => st'.pc = Host.addrOf (k + 12) ∧ Mid m 8 st'.data ∧
      Saved st.data st'.data ∧ HasherVal st'.data.dmem (hsh m) (HashHasher.hval m).1 (HashHasher.hval m).2) st := by
  obtain ⟨f0, fr, frN⟩ := geo hpre
  have hal := hpre.al
  have p0 := hpre.pLt; have t0 := hpre.tNw; have r0 := hpre.rcNw
  have pF := hpre.pF; have tF := hpre.tF; have rF := hpre.rcF
  unfold NoWrap at t0 r0
  unfold Apart at pF tF rF
  have hs : HashHasher.outOf st.data = hsh m := hdi.trans (fr_off m 40)
  have hFh : HashHasher.F st.data = F m := by
    unfold HashHasher.F
    rw [hM.rsp, BitVec.add_zero]
    unfold Fr
    exact BitVec.add_sub_cancel _ _
  have hpp : HashHasher.ppOf st.data = HashHasher.ppOf m := hsi
  have htw : HashHasher.twOf st.data = HashHasher.twOf m := hdx
  have hpreH : HashHasher.Pre st.data := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hpre.rcNw, ?_⟩ <;>
      try simp only [hs, hFh, hpp, htw]
    · rw [hM.rsp, BitVec.add_zero, frN]; omega
    · exact (hpre.fMap.mono (by omega)).of_kept hM.kept
    · exact hpre.fNw.mono (by omega)
    · rw [hM.rsp, BitVec.add_zero, frN]; omega
    · exact hM.df.trans hpre.df
    · exact (hpre.fMap.shift (by omega)).of_kept hM.kept
    · exact hpre.fNw.shift (by omega) (by omega)
    · unfold Apart hsh; rw [toNat_add_ofNat _ _ (by omega)]; omega
    · exact hpre.pMap.of_kept hM.kept
    · exact hpre.pLt
    · unfold Apart; omega
    · exact hpre.tMap.of_kept hM.kept
    · exact hpre.tNw
    · unfold Apart; omega
    · exact hpre.rcAt.of_sameOutside hM.frame fun i hi => by rw [rcBytes_length] at hi; range_omega
    · unfold Apart; omega
  refine call_leaf (env := EM m st.data 0) ⟨hpc, hret⟩ hhs hpreH fun st2 hpc2 hsp2 hQ => .done _ ?_
  obtain ⟨hv2, _, hf2, hsv2⟩ := hQ
  simp only [hs, hFh] at hv2 hf2
  have hval : HashHasher.hval st.data = HashHasher.hval m := by
    have hpp : HashHasher.ppB st.data = HashHasher.ppB m := by
      unfold HashHasher.ppB
      rw [show HashHasher.ppOf st.data = HashHasher.ppOf m from hsi]
      exact bytesOf_congr hM.frame fun j hj => by range_omega
    have htw : ∀ i < 10, HashHasher.twB st.data i = HashHasher.twB m i := fun i hi => by
      unfold HashHasher.twB
      rw [show HashHasher.twOf st.data = HashHasher.twOf m from hdx, hM.frame _ (by range_omega)]
    unfold HashHasher.hval HashHasher.addrB
    rw [hpp, htw 0 (by decide), htw 1 (by decide), htw 2 (by decide), htw 4 (by decide), htw 5 (by decide),
      htw 6 (by decide), htw 7 (by decide), htw 8 (by decide), htw 9 (by decide)]
  rw [hval] at hv2
  refine ⟨hpc2, mid_ret hpre hM hsv2 hsp2 hf2 fun q h => ?_, hsv2, hv2⟩
  rcases h with h | h
  · unfold hsh at h
    exact h.widen (by omega) (hpre.fNw.mono (by omega)) (by decide)
  · exact h.mono (by omega)

/-- **`Hasher::update`** with `L` bytes at `p`. -/
theorem update_step {k : Nat} (hup : Spec (Labels.label updL) HasherUpdate.Pre HasherUpdate.Post)
    {m : MachineData} (hpre : Pre m) {st : MachineState} (hpc : st.pc = Labels.label updL)
    (hret : retOf st.data = Host.addrOf (k + 16)) (hM : Mid m 0 st.data) {S : KeccakState} {bs : List UInt8}
    (hv : HasherVal st.data.dmem (hsh m) S bs) {p : BitVec 64} {L : Nat}
    (hdi : st.data.regs.get64 .rdi = Fr m + BitVec.ofNat 64 40) (hsi : st.data.regs.get64 .rsi = p)
    (hdx : st.data.regs.get64 .rdx = BitVec.ofNat 64 L) (hL : L < 2 ^ 64) (hpm : Mapped m.dmem p L)
    (hpLt : p.toNat + L < 2 ^ 64) (hpF : Apart p L (F m) 1304) :
    Eventually (step1 Host.exe) (fun st' => st'.pc = Host.addrOf (k + 16) ∧ Mid m 8 st'.data ∧
      Saved st.data st'.data ∧ HasherVal st'.data.dmem (hsh m) (updM S bs (bytesOf m.dmem p L)).1
        (updM S bs (bytesOf m.dmem p L)).2) st := by
  obtain ⟨f0, fr, frN⟩ := geo hpre
  have hal := hpre.al
  have r0 := hpre.rcNw
  have rF := hpre.rcF
  have pF := hpF
  unfold NoWrap at r0
  unfold Apart at rF pF
  have hs : HasherUpdate.selfOf st.data = hsh m := hdi.trans (fr_off m 40)
  have hd : HasherUpdate.dataOf st.data = p := hsi
  have hn : HasherUpdate.lenOf st.data = L := by
    unfold HasherUpdate.lenOf
    rw [hdx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hL]
  have hFu : HasherUpdate.F st.data = F m + BitVec.ofNat 64 400 := by
    unfold HasherUpdate.F
    rw [hM.rsp, BitVec.add_zero]
    unfold Fr
    rw [show BitVec.ofNat 64 880 = BitVec.ofNat 64 400 + BitVec.ofNat 64 480 from rfl, ← BitVec.add_assoc,
      BitVec.add_sub_cancel]
  have hlen := hv.len
  have hpreU : HasherUpdate.Pre st.data := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hpre.rcNw, ?_, ?_⟩ <;>
      try simp only [hs, hd, hn, hFu]
    · unfold HasherUpdate.nOf
      rw [hs, hv.blen, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      exact hlen
    · exact (hpre.fMap.shift (by omega)).of_kept hM.kept
    · exact hpre.fNw.shift (by omega) (by omega)
    · exact hpm.of_kept hM.kept
    · unfold NoWrap; omega
    · exact hpLt
    · rw [hM.rsp, BitVec.add_zero, frN]; omega
    · exact (hpre.fMap.shift (by omega)).of_kept hM.kept
    · exact hpre.fNw.shift (by omega) (by omega)
    · rw [hM.rsp, BitVec.add_zero, frN]; omega
    · exact hM.df.trans hpre.df
    · unfold Apart hsh; rw [toNat_add_ofNat _ _ (by omega)]; omega
    · unfold Apart hsh; rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]; omega
    · unfold Apart; rw [toNat_add_ofNat _ _ (by omega)]; omega
    · exact hpre.rcAt.of_sameOutside hM.frame fun i hi => by rw [rcBytes_length] at hi; range_omega
    · unfold Apart hsh; rw [toNat_add_ofNat _ _ (by omega)]; omega
    · unfold Apart; rw [toNat_add_ofNat _ _ (by omega)]; omega
  refine call_leaf (env := EM m st.data 0) ⟨hpc, hret⟩ hup hpreU fun st2 hpc2 hsp2 hQ => .done _ ?_
  have hv2 := update_val (hs ▸ hv) hQ
  obtain ⟨_, _, _, _, hf2, hsv2⟩ := hQ
  simp only [hs, hFu] at hf2
  have hdb : dataB st.data = bytesOf m.dmem p L := by
    unfold dataB
    rw [hd, hn]
    exact bytesOf_congr hM.frame fun j hj => by range_omega
  rw [hs, hdb] at hv2
  refine ⟨hpc2, mid_ret hpre hM hsv2 hsp2 hf2 fun q h => ?_, hsv2, hv2⟩
  rcases h with h | h
  · unfold hsh at h
    exact h.widen (by omega) (hpre.fNw.mono (by omega)) (by decide)
  · exact h.widen (by omega) (hpre.fNw.mono (by omega)) (by decide)

/-- **`Hasher::finalize`** into the digest on the stack. -/
theorem finalize_step {k : Nat} (hfin : Spec (Labels.label finL) Finalize.Pre Finalize.Post) {m : MachineData}
    (hpre : Pre m) {st : MachineState} (hpc : st.pc = Labels.label finL)
    (hret : retOf st.data = Host.addrOf (k + 20)) (hM : Mid m 0 st.data) {S : KeccakState} {bs : List UInt8}
    (hv : HasherVal st.data.dmem (hsh m) S bs) (hdi : st.data.regs.get64 .rdi = Fr m + BitVec.ofNat 64 8)
    (hsi : st.data.regs.get64 .rsi = Fr m + BitVec.ofNat 64 40) :
    Eventually (step1 Host.exe) (fun st' => st'.pc = Host.addrOf (k + 20) ∧ Mid m 8 st'.data ∧
      Saved st.data st'.data ∧
      ∀ j < 4, word st'.data.dmem (dg m + BitVec.ofNat 64 (8 * j)) = (lane (finM S bs) j).toBitVec) st := by
  obtain ⟨f0, fr, frN⟩ := geo hpre
  have hal := hpre.al
  have r0 := hpre.rcNw
  have rF := hpre.rcF
  unfold NoWrap at r0
  unfold Apart at rF
  have hs : Finalize.selfOf st.data = hsh m := hsi.trans (fr_off m 40)
  have ho : Finalize.outOf st.data = dg m := hdi.trans (fr_off m 8)
  have hFf : Finalize.F st.data = F m + BitVec.ofNat 64 224 := by
    unfold Finalize.F
    rw [hM.rsp, BitVec.add_zero]
    unfold Fr
    rw [show BitVec.ofNat 64 880 = BitVec.ofNat 64 224 + BitVec.ofNat 64 656 from rfl, ← BitVec.add_assoc,
      BitVec.add_sub_cancel]
  have hlen := hv.len
  have hpreF : Finalize.Pre st.data := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hpre.rcNw, ?_⟩ <;>
      try simp only [hs, ho, hFf]
    · unfold Finalize.nOf
      rw [hs, hv.blen, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      exact hlen
    · exact (hpre.fMap.shift (by omega)).of_kept hM.kept
    · exact hpre.fNw.shift (by omega) (by omega)
    · exact (hpre.fMap.shift (by omega)).of_kept hM.kept
    · exact hpre.fNw.shift (by omega) (by omega)
    · rw [hM.rsp, BitVec.add_zero, frN]; omega
    · exact (hpre.fMap.shift (by omega)).of_kept hM.kept
    · exact hpre.fNw.shift (by omega) (by omega)
    · rw [hM.rsp, BitVec.add_zero, frN]; omega
    · exact hM.df.trans hpre.df
    · unfold Apart hsh dg; rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]; omega
    · unfold Apart hsh; rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]; omega
    · unfold Apart dg; rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]; omega
    · exact hpre.rcAt.of_sameOutside hM.frame fun i hi => by rw [rcBytes_length] at hi; range_omega
    · unfold Apart; rw [toNat_add_ofNat _ _ (by omega)]; omega
  refine call_leaf (env := EM m st.data 0) ⟨hpc, hret⟩ hfin hpreF fun st2 hpc2 hsp2 hQ => .done _ ?_
  have hd2 := finalize_val (hs ▸ hv) hQ
  obtain ⟨_, hf2, hsv2⟩ := hQ
  simp only [ho, hFf] at hf2
  rw [ho] at hd2
  refine ⟨hpc2, mid_ret hpre hM hsv2 hsp2 hf2 fun q h => ?_, hsv2, hd2⟩
  rcases h with h | h
  · unfold dg at h
    exact h.widen (by omega) (hpre.fNw.mono (by omega)) (by decide)
  · exact h.widen (by omega) (hpre.fNw.mono (by omega)) (by decide)

/-- A point between calls, at directive `i`: the hasher `(S, bs)`, the payload's pointer and length kept. -/
structure Pt (k : Nat) (m : MachineData) (i : Nat) (S : KeccakState) (bs : List UInt8) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + i)
  mid : Mid m 8 st.data
  r14 : st.data.regs.get64 .r14 = plOf m
  rbx : st.data.regs.get64 .rbx = m.regs.get64 .r8
  hv : HasherVal st.data.dmem (hsh m) S bs

/-- **The entry**: the saves pushed, `hash::hasher`'s hasher. -/
theorem entry {k : Nat} (hp : Placed code k) (hhs : Spec (Labels.label hshL) HashHasher.Pre HashHasher.Post)
    {m : MachineData} (hpre : Pre m) :
    Eventually (step1 Host.exe) (Pt k m 12 (HashHasher.hval m).1 (HashHasher.hval m).2) ⟨m, Host.addrOf k⟩ := by
  obtain ⟨f0, _, frN⟩ := geo hpre
  let E := EM m m (Host.addrOf (k + 12)).toBitVec
  have hwf : E.WF := wf_EM hpre (Kept.refl _) _
  have hm : Match E SA m :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨((eval_ptr rfl 416).trans (fr_add m)).symm, trivial⟩ trivial trivial trivial
  have hok := wA_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hdi, hsi⟩, hdx⟩, hsp⟩, hbx⟩, h12⟩, h14⟩, h15⟩, hk2⟩, s384⟩, s392⟩, s400⟩, s408⟩, hww⟩,
    hr⟩ := hok
  refine walk_then hp wA hwf (by walk_ret) rfl hm ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  have hf : SameOutside m.dmem st1.data.dmem (InRange (Fr m + BitVec.ofNat 64 0) (416 - 0)) :=
    hm1.sameOutside_range hwf hww (r := 0) (sz := 424) (lo := 0) (hi := 416) rfl (by unfold NoWrap; omega)
      (by decide)
  simp only [BitVec.add_zero, Nat.sub_zero] at hf
  have hw : ∀ o, o + 8 ≤ 424 → word st1.data.dmem (Fr m + BitVec.ofNat 64 o) = (loadSym wA.S0.mem 0 o 8).eval E :=
    fun o ho => hm1.word hwf (r := 0) (sz := 424) (by rw [hr]; rfl) rfl ho
  have hM : Mid m 0 st1.data := ⟨(hm1.regs .rsp _ hsp).trans (eval_ptr rfl 0), hm1.regs .r15 _ h15,
    (hm1.regs .r12 _ h12).trans (eval_ptr rfl 40), by rw [hw 384 (by decide), s384]; rfl,
    by rw [hw 392 (by decide), s392]; rfl, by rw [hw 400 (by decide), s400]; rfl,
    by rw [hw 408 (by decide), s408]; rfl,
    fun r hr => hm1.regs r _ (beq_iff_eq.mp (List.all_eq_true.mp hk2 r hr)), hf.mono fun p h => by
      unfold Fr at h
      exact h.widen (by omega) (hpre.fNw.mono (by omega)) (by decide), hm1.kept hwf, hm1.df⟩
  have h14' : st1.data.regs.get64 .r14 = plOf m := hm1.regs .r14 _ h14
  have hbx' : st1.data.regs.get64 .rbx = m.regs.get64 .r8 := hm1.regs .rbx _ hbx
  exact Eventually.mono (hasher_step hhs hpre hpc1.1 hpc1.2 hM ((hm1.regs .rdi _ hdi).trans (eval_ptr rfl 40))
    (hm1.regs .rsi _ hsi) (hm1.regs .rdx _ hdx)) fun st2 ⟨hpc2, hM2, hsv2, hv2⟩ =>
      ⟨hpc2, hM2, (hsv2.1 .r14 rfl).trans h14', (hsv2.1 .rbx rfl).trans hbx', hv2⟩

/-- **The walk to `update`, and the call**: the payload absorbed. -/
theorem updStep {k : Nat} (hp : Placed code k) (hup : Spec (Labels.label updL) HasherUpdate.Pre HasherUpdate.Post)
    {m : MachineData} (hpre : Pre m) {S : KeccakState} {bs : List UInt8} {st : MachineState} (hP : Pt k m 12 S bs st) :
    Eventually (step1 Host.exe) (fun st' => st'.pc = Host.addrOf (k + 16) ∧ Mid m 8 st'.data ∧
      HasherVal st'.data.dmem (hsh m) (updM S bs (bytesOf m.dmem (plOf m) (plLen m))).1
        (updM S bs (bytesOf m.dmem (plOf m) (plLen m))).2) st := by
  obtain ⟨f0, _, frN⟩ := geo hpre
  let E := EM m st.data (Host.addrOf (k + 16)).toBitVec
  have hwf : E.WF := wf_EM hpre hP.mid.kept _
  have hok := wB_ok
  simp only [midOk, Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hsp, h15⟩, h12⟩, hdi⟩, hsi⟩, hk2⟩, hww⟩, -⟩, hdx⟩ := hok
  refine walk_then hp wB hwf (by walk_ret) hP.pc (match_SM hP.mid) ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  have hM1 := midWalk hpre hP.mid hm1 hwf hsp h15 h12 hk2 hww
  have hv1 : HasherVal st1.data.dmem (hsh m) S bs := hP.hv.congr (hm1.sameOutside_range hwf hww (r := 0) (sz := 424)
      (lo := 0) (hi := 8) rfl (by unfold NoWrap; omega) (by decide))
    fun j hj => by unfold hsh; range_omega
  have hl : plLen m < 2 ^ 64 := (m.regs.get64 .r8).isLt
  have h8 : m.regs.get64 .r8 = BitVec.ofNat 64 (plLen m) :=
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hl]; rfl)
  exact Eventually.mono (update_step hup hpre hpc1.1 hpc1.2 hM1 hv1 ((hm1.regs .rdi _ hdi).trans (eval_ptr rfl 40))
    ((hm1.regs .rsi _ hsi).trans hP.r14) ((hm1.regs .rdx _ hdx).trans (hP.rbx.trans h8)) hl hpre.mMap hpre.mLt
    hpre.mF) fun st2 ⟨hpc2, hM2, _, hv2⟩ => ⟨hpc2, hM2, hv2⟩

/-- **The walk to `finalize`, and the call**: the digest on the stack. -/
theorem finStep {k : Nat} (hp : Placed code k) (hfin : Spec (Labels.label finL) Finalize.Pre Finalize.Post)
    {m : MachineData} (hpre : Pre m) {S : KeccakState} {bs : List UInt8} {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + 16)) (hM : Mid m 8 st.data) (hv : HasherVal st.data.dmem (hsh m) S bs) :
    Eventually (step1 Host.exe) (fun st' => st'.pc = Host.addrOf (k + 20) ∧ Mid m 8 st'.data ∧
      st'.data.regs.get64 .rbx = Fr m + BitVec.ofNat 64 8 ∧
      ∀ j < 4, word st'.data.dmem (dg m + BitVec.ofNat 64 (8 * j)) = (lane (finM S bs) j).toBitVec) st := by
  obtain ⟨f0, _, frN⟩ := geo hpre
  let E := EM m st.data (Host.addrOf (k + 20)).toBitVec
  have hwf : E.WF := wf_EM hpre hM.kept _
  have hok := wC_ok
  simp only [midOk, Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hsp, h15⟩, h12⟩, hdi⟩, hsi⟩, hk2⟩, hww⟩, -⟩, hbx⟩ := hok
  refine walk_then hp wC hwf (by walk_ret) hpc (match_SM hM) ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  have hM1 := midWalk hpre hM hm1 hwf hsp h15 h12 hk2 hww
  have hv1 : HasherVal st1.data.dmem (hsh m) S bs := hv.congr (hm1.sameOutside_range hwf hww (r := 0) (sz := 424)
      (lo := 0) (hi := 8) rfl (by unfold NoWrap; omega) (by decide))
    fun j hj => by unfold hsh; range_omega
  have hbx1 : st1.data.regs.get64 .rbx = Fr m + BitVec.ofNat 64 8 := (hm1.regs .rbx _ hbx).trans (eval_ptr rfl 8)
  exact Eventually.mono (finalize_step hfin hpre hpc1.1 hpc1.2 hM1 hv1 ((hm1.regs .rdi _ hdi).trans (eval_ptr rfl 8))
    ((hm1.regs .rsi _ hsi).trans (eval_ptr rfl 40))) fun st2 ⟨hpc2, hM2, hsv2, hd2⟩ =>
      ⟨hpc2, hM2, (hsv2.1 .rbx rfl).trans hbx1, hd2⟩

/-- **The end**: the digest's first 16 bytes out, the saves popped. -/
theorem finish {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {K : KeccakState} {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + 20)) (hM : Mid m 8 st.data) (hbx : st.data.regs.get64 .rbx = Fr m + BitVec.ofNat 64 8)
    (hd : ∀ j < 4, word st.data.dmem (dg m + BitVec.ofNat 64 (8 * j)) = (lane K j).toBitVec) :
    Eventually (step1 Host.exe) (fun st' => st'.pc = retOf m ∧ rspOf st'.data = rspOf m + 8#64 ∧
      word st'.data.dmem (outOf m) = (lane K 0).toBitVec ∧
      word st'.data.dmem (outOf m + BitVec.ofNat 64 8) = (lane K 1).toBitVec ∧
      SameOutside m.dmem st'.data.dmem (fun p => InRange (outOf m) 16 p ∨ InRange (F m) 1296 p) ∧
      Saved m st'.data) st := by
  obtain ⟨f0, fr, frN⟩ := geo hpre
  have o0 := hpre.oNw
  have oF := hpre.oF
  unfold NoWrap at o0
  unfold Apart at oF
  have hap : Apart (outOf m) 16 (Fr m) 424 := by unfold Apart; omega
  let E := Env.ofMachine st.data [(outOf m, 16), (Fr m, 424)] (fun _ => 0) 0
  have hmF : Mapped st.data.dmem (Fr m) 424 := by unfold Fr; exact (hpre.fMap.shift (by omega)).of_kept hM.kept
  have hnF : NoWrap (Fr m) 424 := by unfold Fr; exact hpre.fNw.shift (by omega) (by omega)
  have hwf : E.WF := Env.wf_of ⟨⟨hpre.oMap.of_kept hM.kept, hpre.oNw⟩, ⟨hmF, hnF⟩, trivial⟩ (by simp [E, hap])
  have hm : Match E SF st.data :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hM.r15.trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm,
      hbx.trans (eval_ptr rfl 8).symm, hM.rsp.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
  have hok := wD_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hsp, hbx'⟩, h12⟩, h14⟩, h15⟩, hk2⟩, hw0⟩, hw8⟩, hww⟩, hr⟩ := hok
  refine walk_then hp wD hwf (by walk_ret) hpc hm ⟨fun st' ⟨hm', _, hpc'⟩ => .done _ ?_, trivial⟩
  have hL : ∀ o, o + 8 ≤ 424 → (Sym.load 1 o 8).eval E = word st.data.dmem (Fr m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq (r := 1) rfl hmF ho
  have hwo : ∀ o, o + 8 ≤ 16 → word st'.data.dmem (outOf m + BitVec.ofNat 64 o) = (loadSym wD.S0.mem 0 o 8).eval E :=
    fun o ho => hm'.word hwf (r := 0) (sz := 16) (by rw [hr]; rfl) rfl ho
  have hf : SameOutside st.data.dmem st'.data.dmem (InRange (outOf m + BitVec.ofNat 64 0) (16 - 0)) :=
    hm'.sameOutside_range hwf hww (r := 0) (sz := 16) (lo := 0) (hi := 16) rfl hpre.oNw (by decide)
  simp only [BitVec.add_zero, Nat.sub_zero] at hf
  refine ⟨?_, ?_, ?_, ?_, (hM.frame.trans hf).mono fun p h => h.elim .inr .inl, fun r hr' => ?_,
    hM.kept.trans (hm'.kept hwf), hm'.df.trans hM.df⟩
  · have hpc0 : st'.pc = Int64.ofBitVec ((Sym.load 1 416 8).eval E) := hpc'
    rw [hpc0, hL 416 (by decide), hM.frame.word fun i hi => by unfold Fr; range_omega, fr_add]
    rfl
  · refine (hm'.regs .rsp _ hsp).trans ((eval_ptr rfl 424).trans ?_)
    rw [← fr_add m, ← add_ofNat_add]
  · rw [show outOf m = outOf m + BitVec.ofNat 64 0 from (BitVec.add_zero _).symm, hwo 0 (by decide), hw0,
      hL 8 (by decide), show Fr m + BitVec.ofNat 64 8 = dg m + BitVec.ofNat 64 (8 * 0) by
        rw [fr_off]; unfold dg; rw [← add_ofNat_add]]
    exact hd 0 (by decide)
  · rw [hwo 8 (by decide), hw8, hL 16 (by decide), show Fr m + BitVec.ofNat 64 16 = dg m + BitVec.ofNat 64 (8 * 1) by
        rw [fr_off]; unfold dg; rw [← add_ofNat_add]]
    exact hd 1 (by decide)
  · have hcases : r = .rbx ∨ r = .r12 ∨ r = .r14 ∨ r = .r15 ∨ r ∈ kept2 := by
      cases r <;> simp_all [calleeSaved, kept2]
    rcases hcases with rfl | rfl | rfl | rfl | hmem
    · exact (hm'.regs .rbx _ hbx').trans ((hL 384 (by decide)).trans hM.s384)
    · exact (hm'.regs .r12 _ h12).trans ((hL 392 (by decide)).trans hM.s392)
    · exact (hm'.regs .r14 _ h14).trans ((hL 400 (by decide)).trans hM.s400)
    · exact (hm'.regs .r15 _ h15).trans ((hL 408 (by decide)).trans hM.s408)
    · exact (hm'.regs r _ (beq_iff_eq.mp (List.all_eq_true.mp hk2 r hmem))).trans (hM.cs r hmem)

omit [Host] in
/-- The prefix and the payload are one `update`: the parameter and the address stay within a block. -/
theorem chain {pB aB mB : List UInt8} (h1 : pB.length = 16) (h2 : aB.length = 16) :
    updM (updM (updM zeroState [] pB).1 (updM zeroState [] pB).2 aB).1
      (updM (updM zeroState [] pB).1 (updM zeroState [] pB).2 aB).2 mB = updM zeroState [] (pB ++ aB ++ mB) := by
  have e1 : updM zeroState [] pB = (zeroState, pB) := updM_small (by simp [h1])
  have e2 : updM zeroState pB aB = (zeroState, pB ++ aB) := updM_small (by simp [h1, h2])
  rw [e1]
  dsimp only
  rw [e2]
  dsimp only
  unfold updM
  rw [List.nil_append]

/-- **The contract**: placed anywhere, `th` writes the first 16 bytes of Keccak-256 of `pp | address(tw) | payload`. -/
theorem spec {k : Nat} (hp : Placed code k) (hhs : Spec (Labels.label hshL) HashHasher.Pre HashHasher.Post)
    (hup : Spec (Labels.label updL) HasherUpdate.Pre HasherUpdate.Post)
    (hfin : Spec (Labels.label finL) Finalize.Pre Finalize.Post) : Spec (Host.addrOf k) Pre Post := by
  intro m hpre
  refine Eventually.bind (entry hp hhs hpre) fun st1 h1 => ?_
  refine Eventually.bind (updStep hp hup hpre h1) fun st2 ⟨hpc2, hM2, hv2⟩ => ?_
  refine Eventually.bind (finStep hp hfin hpre hpc2 hM2 hv2) fun st3 ⟨hpc3, hM3, hbx3, hd3⟩ => ?_
  have hK := chain (pB := HashHasher.ppB m) (aB := HashHasher.addrB m) (mB := bytesOf m.dmem (plOf m) (plLen m))
    (bytesOf_length m.dmem (HashHasher.ppOf m) 16) (show (HashHasher.addrB m).length = 16 from rfl)
  unfold HashHasher.hval at hd3
  rw [hK] at hd3
  exact Eventually.mono (finish hp hpre hpc3 hM3 hbx3 hd3) fun st4 ⟨hpc4, hsp4, hw0, hw8, hf4, hsv4⟩ =>
    ⟨hpc4, hsp4, hw0, hw8, hf4, hsv4⟩

end

end

end X86.Pilot.XmssTh
