module

public import X86.Pilot.HasherModel
public import X86.Pilot.Memset
public import X86.Code.F.Hash_th
public meta import X86.Code.F.Hash_th
public meta import X86.Sym

/-!
# Pilot: `lean_sphincs::hash::th`, a truncated Keccak-256

`th(pk_seed, adrs, m) = truncate(hasher(pk_seed, adrs).update(m).finalize())` (`crates/lean_sphincs/src/hash.rs`): a
fresh `Hasher` (`memset`), `update` with the 16-byte seed, the 32-byte address and the message, `finalize` into a
digest on the stack, its first 16 bytes the output. The output at RDI, the seed at RSI, the address at RDX, the
message at RCX with its length in R8. The contract: the output is the first two lanes of Keccak-256 of
`pk_seed | adrs | m` (`HasherModel.keccak256L`), through the hasher value each call leaves (`HasherModel.HasherVal`).
-/

namespace X86.Pilot.HashTh

open X86.Sym X86.Model.Keccak X86.Code.F.Hash_th
open X86.Pilot.KeccakF (rcL rcBytes rcBytes_length tbl)
open X86.Pilot.HasherModel

@[expose] public section

def updL : Label := "_RNvMCs2PBT4gprX9H_9keccak256NtB2_6Hasher6update"
def finL : Label := "_RNvMCs2PBT4gprX9H_9keccak256NtB2_6Hasher8finalize"

/-- The frame from the calls' return address up (region 0). -/
def SA : SState := init [440] [(.rsp, .ptr 0 432)]
/-- Between calls: the frame, the hasher in R15. -/
def SM : SState := init [440] [(.rsp, .ptr 0 8), (.r15, .ptr 0 40)]
/-- Back from `finalize`: the output (region 0), the frame (region 1), the digest in R14. -/
def SF : SState := init [16, 440] [(.rbx, .ptr 0 0), (.r14, .ptr 1 8), (.rsp, .ptr 1 8)]

sym_walk wA := run code jumps [] 0 SA
sym_walk wB := run code jumps [] 18 SM
sym_walk wC := run code jumps [] 22 SM
sym_walk wD := run code jumps [] 26 SM
sym_walk wE := run code jumps [] 30 SM
sym_walk wF := run code jumps [] 34 SF

/-- A walk between calls: to the call with these arguments, the hasher in R15, the output in RBX. -/
def midOk (S : SState) (rdi rsi rdx : Sym) : Bool :=
  S.reg .rsp == some (.ptr 0 0) && S.reg .rbx == some (.reg .rbx) && S.reg .r15 == some (.ptr 0 40) &&
    S.reg .rdi == some rdi && S.reg .rsi == some rsi && S.reg .rdx == some rdx && writesWithin S [(0, 0, 8)] &&
    S.regions == [440]

/-- The input pointers kept. -/
def argOk (S : SState) : Bool := [Reg64.rbp, .r12, .r13, .r14].all fun q => S.reg q == some (.reg q)

theorem wA_ok : (wA.S0.reg .rdi == some (.ptr 0 40) && wA.S0.reg .rsi == some (.lit 0) &&
    wA.S0.reg .rdx == some (.lit 344) && wA.S0.reg .rsp == some (.ptr 0 0) && wA.S0.reg .rbx == some (.reg .rdi) &&
    wA.S0.reg .rbp == some (.reg .rsi) && wA.S0.reg .r13 == some (.reg .rdx) && wA.S0.reg .r12 == some (.reg .rcx) &&
    wA.S0.reg .r14 == some (.reg .r8) && wA.S0.reg .r15 == some (.ptr 0 40) &&
    loadSym wA.S0.mem 0 384 8 == .reg .rbx && loadSym wA.S0.mem 0 392 8 == .reg .r12 &&
    loadSym wA.S0.mem 0 400 8 == .reg .r13 && loadSym wA.S0.mem 0 408 8 == .reg .r14 &&
    loadSym wA.S0.mem 0 416 8 == .reg .r15 && loadSym wA.S0.mem 0 424 8 == .reg .rbp &&
    writesWithin wA.S0 [(0, 0, 432)] && wA.S0.regions == [440]) = true := by decide +kernel
theorem wB_ok : (midOk wB.S0 (.ptr 0 40) (.reg .rbp) (.lit 16) && argOk wB.S0) = true := by decide +kernel
theorem wC_ok : (midOk wC.S0 (.ptr 0 40) (.reg .r13) (.lit 32) && argOk wC.S0) = true := by decide +kernel
theorem wD_ok : (midOk wD.S0 (.ptr 0 40) (.reg .r12) (.reg .r14) && argOk wD.S0) = true := by decide +kernel
theorem wE_ok : (midOk wE.S0 (.ptr 0 8) (.ptr 0 40) (.reg .rdx) && wE.S0.reg .r14 == some (.ptr 0 8)) = true := by
  decide +kernel
theorem wF_ok : (wF.S0.reg .rsp == some (.ptr 1 440) && wF.S0.reg .rbx == some (.load 1 384 8) &&
    wF.S0.reg .r12 == some (.load 1 392 8) && wF.S0.reg .r13 == some (.load 1 400 8) &&
    wF.S0.reg .r14 == some (.load 1 408 8) && wF.S0.reg .r15 == some (.load 1 416 8) &&
    wF.S0.reg .rbp == some (.load 1 424 8) && loadSym wF.S0.mem 0 0 8 == .load 1 8 8 &&
    loadSym wF.S0.mem 0 8 8 == .load 1 16 8 && writesWithin wF.S0 [(0, 0, 16)] && wF.S0.regions == [16, 440]) =
    true := by decide +kernel

def outOf (m : MachineData) : BitVec 64 := m.regs.get64 .rdi
def pkOf (m : MachineData) : BitVec 64 := m.regs.get64 .rsi
def adOf (m : MachineData) : BitVec 64 := m.regs.get64 .rdx
def msOf (m : MachineData) : BitVec 64 := m.regs.get64 .rcx
def mlOf (m : MachineData) : Nat := (m.regs.get64 .r8).toNat
/-- The stack the function and its callees use: 1088 bytes below the return address. -/
def F (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 1088
/-- The frame from the calls' return address up. -/
def Fr (m : MachineData) : BitVec 64 := F m + BitVec.ofNat 64 656
/-- The hasher on the stack. -/
def hsh (m : MachineData) : BitVec 64 := F m + BitVec.ofNat 64 696
/-- The digest on the stack. -/
def dg (m : MachineData) : BitVec 64 := F m + BitVec.ofNat 64 664

/-- The hash input `pk_seed | adrs | m`. -/
def inp (m : MachineData) : List UInt8 :=
  bytesOf m.dmem (pkOf m) 16 ++ bytesOf m.dmem (adOf m) 32 ++ bytesOf m.dmem (msOf m) (mlOf m)

section
variable [Host]

/-- The precondition: the output, the seed, the address, the message and the stack data memory, the inputs and the
output apart from the stack, the inputs' ends addresses; the stack aligned and DF clear, as at a call; the round
constants, apart from the stack. -/
structure Pre (m : MachineData) : Prop where
  sp : 1088 ≤ (rspOf m).toNat
  fMap : Mapped m.dmem (F m) 1096
  fNw : NoWrap (F m) 1096
  al : (rspOf m).toNat % 16 = 8
  df : m.df = false
  oMap : Mapped m.dmem (outOf m) 16
  oNw : NoWrap (outOf m) 16
  oF : Apart (outOf m) 16 (F m) 1096
  pMap : Mapped m.dmem (pkOf m) 16
  pLt : (pkOf m).toNat + 16 < 2 ^ 64
  pF : Apart (pkOf m) 16 (F m) 1096
  aMap : Mapped m.dmem (adOf m) 32
  aLt : (adOf m).toNat + 32 < 2 ^ 64
  aF : Apart (adOf m) 32 (F m) 1096
  mMap : Mapped m.dmem (msOf m) (mlOf m)
  mLt : (msOf m).toNat + mlOf m < 2 ^ 64
  mF : Apart (msOf m) (mlOf m) (F m) 1096
  rcAt : BytesAt m.dmem (tbl rcL) rcBytes
  rcNw : NoWrap (tbl rcL) 192
  rcF : Apart (tbl rcL) 192 (F m) 1096

/-- The postcondition: the output the first two lanes of Keccak-256 of `pk_seed | adrs | m` (its first 16 bytes); every
other byte as it was but the stack; the callee-saved registers kept. -/
def Post (m m' : MachineData) : Prop :=
  word m'.dmem (outOf m) = (lane (keccak256L (inp m)) 0).toBitVec ∧
    word m'.dmem (outOf m + BitVec.ofNat 64 8) = (lane (keccak256L (inp m)) 1).toBitVec ∧
    SameOutside m.dmem m'.dmem (fun p => InRange (outOf m) 16 p ∨ InRange (F m) 1088 p) ∧ Saved m m'

/-- The bounds the proofs use, on `toNat`. -/
structure Geo (m : MachineData) : Prop where
  f0 : (F m).toNat + 1096 ≤ 2 ^ 64
  fr : (F m).toNat + 1088 = (rspOf m).toNat
  frN : (Fr m).toNat = (F m).toNat + 656

theorem geo {m : MachineData} (hpre : Pre m) : Geo m := by
  have hs := hpre.sp
  have f0 := hpre.fNw
  unfold NoWrap at f0
  have hF : (F m).toNat + 1088 = (rspOf m).toNat := by
    unfold F
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  exact ⟨f0, hF, by unfold Fr; rw [toNat_add_ofNat _ _ (by omega)]⟩

omit [Host] in
theorem fr_off (m : MachineData) (o : Nat) : Fr m + BitVec.ofNat 64 o = F m + BitVec.ofNat 64 (656 + o) := by
  unfold Fr
  rw [← add_ofNat_add]

omit [Host] in
theorem fr_add (m : MachineData) : Fr m + BitVec.ofNat 64 432 = rspOf m := by
  rw [fr_off]
  exact BitVec.sub_add_cancel _ _

omit [Host] in
theorem bytesOf_congr {d d' : DataMem} {R : BitVec 64 → Prop} (hf : SameOutside d d' R) {a : BitVec 64} {n : Nat}
    (hR : ∀ i < n, ¬R (a + BitVec.ofNat 64 i)) : bytesOf d' a n = bytesOf d a n := by
  unfold bytesOf
  exact List.map_congr_left fun i hi => by rw [hf _ (hR i (List.mem_range.mp hi))]

/-- Between calls: RSP `o` above the calls' return address, the output in RBX, the hasher in R15, the saves, the
frame, DF. -/
structure Mid (m : MachineData) (o : Nat) (d : MachineData) : Prop where
  rsp : rspOf d = Fr m + BitVec.ofNat 64 o
  rbx : d.regs.get64 .rbx = outOf m
  r15 : d.regs.get64 .r15 = Fr m + BitVec.ofNat 64 40
  s384 : word d.dmem (Fr m + BitVec.ofNat 64 384) = m.regs.get64 .rbx
  s392 : word d.dmem (Fr m + BitVec.ofNat 64 392) = m.regs.get64 .r12
  s400 : word d.dmem (Fr m + BitVec.ofNat 64 400) = m.regs.get64 .r13
  s408 : word d.dmem (Fr m + BitVec.ofNat 64 408) = m.regs.get64 .r14
  s416 : word d.dmem (Fr m + BitVec.ofNat 64 416) = m.regs.get64 .r15
  s424 : word d.dmem (Fr m + BitVec.ofNat 64 424) = m.regs.get64 .rbp
  frame : SameOutside m.dmem d.dmem (InRange (F m) 1088)
  kept : Kept m.dmem d.dmem
  df : d.df = m.df

/-- The inputs' pointers in the callee-saved registers. -/
structure Args (m : MachineData) (d : MachineData) : Prop where
  rbp : d.regs.get64 .rbp = pkOf m
  r12 : d.regs.get64 .r12 = msOf m
  r13 : d.regs.get64 .r13 = adOf m
  r14 : d.regs.get64 .r14 = m.regs.get64 .r8

omit [Host] in
theorem Args.of_saved {m d d' : MachineData} (h : Args m d) (hsv : Saved d d') : Args m d' :=
  ⟨(hsv.1 .rbp rfl).trans h.rbp, (hsv.1 .r12 rfl).trans h.r12, (hsv.1 .r13 rfl).trans h.r13,
    (hsv.1 .r14 rfl).trans h.r14⟩

/-- **A call's return**: a callee writing below the saves keeps `Mid`. -/
theorem mid_ret {m : MachineData} (hpre : Pre m) {d d' : MachineData} (hM : Mid m 0 d) (hsv : Saved d d')
    (hsp : rspOf d' = rspOf d + 8#64) {R : BitVec 64 → Prop} (hf : SameOutside d.dmem d'.dmem R)
    (hR : ∀ p, R p → InRange (F m) 1040 p) : Mid m 8 d' := by
  obtain ⟨f0, _, frN⟩ := geo hpre
  refine ⟨by rw [hsp, hM.rsp, BitVec.add_zero], (hsv.1 .rbx rfl).trans hM.rbx, (hsv.1 .r15 rfl).trans hM.r15,
    (hf.word fun i hi h => ?_).trans hM.s384, (hf.word fun i hi h => ?_).trans hM.s392,
    (hf.word fun i hi h => ?_).trans hM.s400, (hf.word fun i hi h => ?_).trans hM.s408,
    (hf.word fun i hi h => ?_).trans hM.s416, (hf.word fun i hi h => ?_).trans hM.s424,
    (hM.frame.trans hf).mono fun p h => h.elim id fun h => (hR p h).mono (by omega), hM.kept.trans hsv.2.1,
    hsv.2.2.trans hM.df⟩ <;>
  · have := hR _ h
    revert this
    range_omega

/-- The environment between calls. -/
abbrev EM (m d : MachineData) (ret : BitVec 64) : Env := Env.ofMachine d [(Fr m, 440)] (fun _ => 0) ret

theorem wf_EM {m d : MachineData} (hpre : Pre m) (hk : Kept m.dmem d.dmem) (ret : BitVec 64) : (EM m d ret).WF := by
  obtain ⟨f0, _, frN⟩ := geo hpre
  exact Env.wf_of ⟨⟨by unfold Fr; exact (hpre.fMap.shift (by omega)).of_kept hk, by
    unfold Fr; exact hpre.fNw.shift (by omega) (by omega)⟩, trivial⟩ (by simp)

theorem match_SM {m d : MachineData} {ret : BitVec 64} (hM : Mid m 8 d) : Match (EM m d ret) SM d :=
  match_ofMachine ⟨rfl, trivial⟩ ⟨hM.rsp.trans (eval_ptr rfl 8).symm, hM.r15.trans (eval_ptr rfl 40).symm, trivial⟩
    trivial trivial trivial

/-- **A walk between calls**: only the call's return address written. -/
theorem midWalk {m : MachineData} (hpre : Pre m) {d : MachineData} (hM : Mid m 8 d) {ret : BitVec 64} {S : SState}
    {st : MachineState} (hm : Match (EM m d ret) S st.data) (hwf : (EM m d ret).WF)
    (hsp : S.reg .rsp = some (.ptr 0 0)) (hbx : S.reg .rbx = some (.reg .rbx)) (h15 : S.reg .r15 = some (.ptr 0 40))
    (hww : writesWithin S [(0, 0, 8)] = true) : Mid m 0 st.data := by
  obtain ⟨f0, _, frN⟩ := geo hpre
  have hf : SameOutside d.dmem st.data.dmem (InRange (Fr m + BitVec.ofNat 64 0) (8 - 0)) :=
    hm.sameOutside_range hwf hww (r := 0) (sz := 440) (lo := 0) (hi := 8) rfl
      (by unfold NoWrap; omega) (by decide)
  simp only [BitVec.add_zero, Nat.sub_zero] at hf
  refine ⟨(hm.regs .rsp _ hsp).trans (eval_ptr rfl 0), (hm.regs .rbx _ hbx).trans hM.rbx,
    (hm.regs .r15 _ h15).trans (eval_ptr rfl 40), (hf.word fun i hi => ?_).trans hM.s384,
    (hf.word fun i hi => ?_).trans hM.s392, (hf.word fun i hi => ?_).trans hM.s400,
    (hf.word fun i hi => ?_).trans hM.s408, (hf.word fun i hi => ?_).trans hM.s416,
    (hf.word fun i hi => ?_).trans hM.s424, (hM.frame.trans hf).mono fun p h => h.elim id fun h => ?_,
    hM.kept.trans (hm.kept hwf), hm.df.trans hM.df⟩
  all_goals try range_omega
  unfold Fr at h
  exact h.widen (by omega) (hpre.fNw.mono (by omega)) (by decide)

/-- **`memset`**: a fresh hasher. -/
theorem memset_step {k : Nat} (hms : Spec (Labels.label "memset") Memset.Pre Memset.Post) {m : MachineData}
    (hpre : Pre m) {st : MachineState} (hpc : st.pc = Labels.label "memset")
    (hret : retOf st.data = Host.addrOf (k + 18)) (hM : Mid m 0 st.data)
    (hdi : st.data.regs.get64 .rdi = Fr m + BitVec.ofNat 64 40) (hsi : st.data.regs.get64 .rsi = BitVec.ofNat 64 0)
    (hdx : st.data.regs.get64 .rdx = BitVec.ofNat 64 344) :
    Eventually (step1 Host.exe) (fun st' => st'.pc = Host.addrOf (k + 18) ∧ Mid m 8 st'.data ∧
      Saved st.data st'.data ∧ HasherVal st'.data.dmem (hsh m) zeroState []) st := by
  obtain ⟨f0, fr, frN⟩ := geo hpre
  have hal := hpre.al
  have hd1 : Memset.dst st.data = hsh m := hdi.trans (fr_off m 40)
  have hn1 : Memset.len st.data = 344 := by unfold Memset.len reg; rw [hdx]; rfl
  have hb1 : Memset.byte st.data = 0 := by unfold Memset.byte reg; rw [hsi]; rfl
  have hz1 : Memset.zone st.data = F m + BitVec.ofNat 64 616 := by
    unfold Memset.zone
    rw [hM.rsp, BitVec.add_zero]
    unfold Fr
    rw [show BitVec.ofNat 64 656 = BitVec.ofNat 64 616 + BitVec.ofNat 64 40 from rfl, ← BitVec.add_assoc,
      BitVec.add_sub_cancel]
  have hpreM : Memset.Pre st.data := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> try simp only [hd1, hn1, hz1]
    · exact (hpre.fMap.shift (by omega)).of_kept hM.kept
    · exact hpre.fNw.shift (by omega) (by omega)
    · exact (hpre.fMap.shift (by omega)).of_kept hM.kept
    · exact hpre.fNw.shift (by omega) (by omega)
    · unfold Apart hsh; rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]; omega
    · rw [hM.rsp, BitVec.add_zero, frN]; omega
    · exact hM.df.trans hpre.df
  refine call_leaf (env := EM m st.data 0) ⟨hpc, hret⟩ hms hpreM fun st2 hpc2 hsp2 hQ => .done _ ?_
  obtain ⟨hbytes, _, hf2, hsv2⟩ := hQ
  simp only [hd1, hn1, hb1, hz1] at hbytes hf2
  refine ⟨hpc2, mid_ret hpre hM hsv2 hsp2 hf2 fun p h => ?_, hsv2,
    HasherVal.zero hbytes ((hpre.fMap.shift (by omega)).of_kept (hM.kept.trans hsv2.2.1))⟩
  rcases h with h | h
  · exact h.widen (by omega) (hpre.fNw.mono (by omega)) (by decide)
  · exact h.widen (by omega) (hpre.fNw.mono (by omega)) (by decide)

/-- **`Hasher::update`** with `L` bytes at `p`. -/
theorem update_step {k i : Nat} (hup : Spec (Labels.label updL) HasherUpdate.Pre HasherUpdate.Post)
    {m : MachineData} (hpre : Pre m) {st : MachineState} (hpc : st.pc = Labels.label updL)
    (hret : retOf st.data = Host.addrOf (k + i)) (hM : Mid m 0 st.data) {S : KeccakState} {bs : List UInt8}
    (hv : HasherVal st.data.dmem (hsh m) S bs) {p : BitVec 64} {L : Nat}
    (hdi : st.data.regs.get64 .rdi = Fr m + BitVec.ofNat 64 40) (hsi : st.data.regs.get64 .rsi = p)
    (hdx : st.data.regs.get64 .rdx = BitVec.ofNat 64 L) (hL : L < 2 ^ 64) (hpm : Mapped m.dmem p L)
    (hpLt : p.toNat + L < 2 ^ 64) (hpF : Apart p L (F m) 1096) :
    Eventually (step1 Host.exe) (fun st' => st'.pc = Host.addrOf (k + i) ∧ Mid m 8 st'.data ∧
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
  have hFu : HasherUpdate.F st.data = F m + BitVec.ofNat 64 176 := by
    unfold HasherUpdate.F
    rw [hM.rsp, BitVec.add_zero]
    unfold Fr
    rw [show BitVec.ofNat 64 656 = BitVec.ofNat 64 176 + BitVec.ofNat 64 480 from rfl, ← BitVec.add_assoc,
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
  · exact h.widen (by omega) (hpre.fNw.mono (by omega)) (by decide)
  · exact h.widen (by omega) (hpre.fNw.mono (by omega)) (by decide)

/-- **`Hasher::finalize`** into the digest on the stack. -/
theorem finalize_step {k : Nat} (hfin : Spec (Labels.label finL) Finalize.Pre Finalize.Post) {m : MachineData}
    (hpre : Pre m) {st : MachineState} (hpc : st.pc = Labels.label finL)
    (hret : retOf st.data = Host.addrOf (k + 34)) (hM : Mid m 0 st.data) {S : KeccakState} {bs : List UInt8}
    (hv : HasherVal st.data.dmem (hsh m) S bs) (hdi : st.data.regs.get64 .rdi = Fr m + BitVec.ofNat 64 8)
    (hsi : st.data.regs.get64 .rsi = Fr m + BitVec.ofNat 64 40) :
    Eventually (step1 Host.exe) (fun st' => st'.pc = Host.addrOf (k + 34) ∧ Mid m 8 st'.data ∧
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
  have hFf : Finalize.F st.data = F m := by
    unfold Finalize.F
    rw [hM.rsp, BitVec.add_zero]
    unfold Fr
    exact BitVec.add_sub_cancel _ _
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
    · exact (hpre.fMap.mono (by omega)).of_kept hM.kept
    · exact hpre.fNw.mono (by omega)
    · rw [hM.rsp, BitVec.add_zero, frN]; omega
    · exact hM.df.trans hpre.df
    · unfold Apart hsh dg; rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]; omega
    · unfold Apart hsh; rw [toNat_add_ofNat _ _ (by omega)]; omega
    · unfold Apart dg; rw [toNat_add_ofNat _ _ (by omega)]; omega
    · exact hpre.rcAt.of_sameOutside hM.frame fun i hi => by rw [rcBytes_length] at hi; range_omega
    · unfold Apart; omega
  refine call_leaf (env := EM m st.data 0) ⟨hpc, hret⟩ hfin hpreF fun st2 hpc2 hsp2 hQ => .done _ ?_
  have hd2 := finalize_val (hs ▸ hv) hQ
  obtain ⟨_, hf2, hsv2⟩ := hQ
  simp only [ho, hFf] at hf2
  rw [ho] at hd2
  refine ⟨hpc2, mid_ret hpre hM hsv2 hsp2 hf2 fun q h => ?_, hsv2, hd2⟩
  rcases h with h | h
  · exact h.widen (by omega) (hpre.fNw.mono (by omega)) (by decide)
  · exact h.mono (by omega)

/-- A point between calls, at directive `i`: the hasher `(S, bs)`. -/
structure Pt (k : Nat) (m : MachineData) (i : Nat) (S : KeccakState) (bs : List UInt8) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + i)
  mid : Mid m 8 st.data
  args : Args m st.data
  hv : HasherVal st.data.dmem (hsh m) S bs

/-- **A walk to `update`, and the call**. -/
theorem updWalk {k i0 i1 : Nat} (hp : Placed code k)
    (hup : Spec (Labels.label updL) HasherUpdate.Pre HasherUpdate.Post) {m : MachineData} (hpre : Pre m)
    {lf : Leaf} (hw : run code jumps [] i0 SM = some [lf]) (hstop : lf.stop = .call updL i1) {rsiS rdxS : Sym}
    (hok : (midOk lf.S (.ptr 0 40) rsiS rdxS && argOk lf.S) = true) {p : BitVec 64} {L : Nat}
    {S : KeccakState} {bs : List UInt8} {st : MachineState} (hP : Pt k m i0 S bs st)
    (hrsi : rsiS.eval (EM m st.data (Host.addrOf (k + i1)).toBitVec) = p)
    (hrdx : rdxS.eval (EM m st.data (Host.addrOf (k + i1)).toBitVec) = BitVec.ofNat 64 L) (hL : L < 2 ^ 64)
    (hpm : Mapped m.dmem p L) (hpLt : p.toNat + L < 2 ^ 64) (hpF : Apart p L (F m) 1096) :
    Eventually (step1 Host.exe) (Pt k m i1 (updM S bs (bytesOf m.dmem p L)).1 (updM S bs (bytesOf m.dmem p L)).2) st := by
  let E := EM m st.data (Host.addrOf (k + i1)).toBitVec
  have hwf : E.WF := wf_EM hpre hP.mid.kept _
  simp only [midOk, argOk, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hsp, hbx⟩, h15⟩, hdi⟩, hsi⟩, hdx⟩, hww⟩, _⟩, hbp, h12, h13, h14⟩ := hok
  refine walk_then hp hw hwf ⟨show Stop.RetOk E k lf.stop by rw [hstop]; rfl, trivial⟩ hP.pc (match_SM hP.mid)
    ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  rw [hstop] at hpc1
  have hM1 := midWalk hpre hP.mid hm1 hwf hsp hbx h15 hww
  have hA1 : Args m st1.data := ⟨(hm1.regs .rbp _ hbp).trans hP.args.rbp, (hm1.regs .r12 _ h12).trans hP.args.r12,
    (hm1.regs .r13 _ h13).trans hP.args.r13, (hm1.regs .r14 _ h14).trans hP.args.r14⟩
  have hv1 : HasherVal st1.data.dmem (hsh m) S bs := hP.hv.congr (hm1.sameOutside_range hwf hww (r := 0) (sz := 440)
      (lo := 0) (hi := 8) rfl (by obtain ⟨f0, _, frN⟩ := geo hpre; unfold NoWrap; omega) (by decide))
    fun j hj => by obtain ⟨f0, _, frN⟩ := geo hpre; unfold hsh; range_omega
  refine Eventually.mono (update_step hup hpre hpc1.1 hpc1.2 hM1 hv1 ((hm1.regs .rdi _ hdi).trans (eval_ptr rfl 40))
    ((hm1.regs .rsi _ hsi).trans hrsi) ((hm1.regs .rdx _ hdx).trans hrdx) hL hpm hpLt hpF)
    fun st2 ⟨hpc2, hM2, hsv2, hv2⟩ => ⟨hpc2, hM2, hA1.of_saved hsv2, hv2⟩


/-- **The entry**: the saves pushed, a fresh hasher. -/
theorem entry {k : Nat} (hp : Placed code k) (hms : Spec (Labels.label "memset") Memset.Pre Memset.Post)
    {m : MachineData} (hpre : Pre m) : Eventually (step1 Host.exe) (Pt k m 18 zeroState []) ⟨m, Host.addrOf k⟩ := by
  obtain ⟨f0, _, frN⟩ := geo hpre
  let E := EM m m (Host.addrOf (k + 18)).toBitVec
  have hwf : E.WF := wf_EM hpre (Kept.refl _) _
  have hm : Match E SA m :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨((eval_ptr rfl 432).trans (fr_add m)).symm, trivial⟩ trivial trivial trivial
  have hok := wA_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hdi, hsi⟩, hdx⟩, hsp⟩, hbx⟩, hbp⟩, h13⟩, h12⟩, h14⟩, h15⟩, s384⟩, s392⟩, s400⟩, s408⟩,
    s416⟩, s424⟩, hww⟩, hr⟩ := hok
  refine walk_then hp wA hwf (by walk_ret) rfl hm ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  have hf : SameOutside m.dmem st1.data.dmem (InRange (Fr m + BitVec.ofNat 64 0) (432 - 0)) :=
    hm1.sameOutside_range hwf hww (r := 0) (sz := 440) (lo := 0) (hi := 432) rfl (by unfold NoWrap; omega)
      (by decide)
  simp only [BitVec.add_zero, Nat.sub_zero] at hf
  have hw : ∀ o, o + 8 ≤ 440 → word st1.data.dmem (Fr m + BitVec.ofNat 64 o) = (loadSym wA.S0.mem 0 o 8).eval E :=
    fun o ho => hm1.word hwf (r := 0) (sz := 440) (by rw [hr]; rfl) rfl ho
  have hM : Mid m 0 st1.data := ⟨(hm1.regs .rsp _ hsp).trans (eval_ptr rfl 0), hm1.regs .rbx _ hbx,
    (hm1.regs .r15 _ h15).trans (eval_ptr rfl 40), by rw [hw 384 (by decide), s384]; rfl,
    by rw [hw 392 (by decide), s392]; rfl, by rw [hw 400 (by decide), s400]; rfl,
    by rw [hw 408 (by decide), s408]; rfl, by rw [hw 416 (by decide), s416]; rfl,
    by rw [hw 424 (by decide), s424]; rfl, hf.mono fun p h => by
      unfold Fr at h
      exact h.widen (by omega) (hpre.fNw.mono (by omega)) (by decide), hm1.kept hwf, hm1.df⟩
  have hA : Args m st1.data := ⟨hm1.regs .rbp _ hbp, hm1.regs .r12 _ h12, hm1.regs .r13 _ h13, hm1.regs .r14 _ h14⟩
  exact Eventually.mono (memset_step hms hpre hpc1.1 hpc1.2 hM ((hm1.regs .rdi _ hdi).trans (eval_ptr rfl 40))
    (hm1.regs .rsi _ hsi) (hm1.regs .rdx _ hdx)) fun st2 ⟨hpc2, hM2, hsv2, hv2⟩ => ⟨hpc2, hM2, hA.of_saved hsv2, hv2⟩

/-- **The walk to `finalize`, and the call**: the digest on the stack. -/
theorem finStep {k : Nat} (hp : Placed code k) (hfin : Spec (Labels.label finL) Finalize.Pre Finalize.Post)
    {m : MachineData} (hpre : Pre m) {S : KeccakState} {bs : List UInt8} {st : MachineState} (hP : Pt k m 30 S bs st) :
    Eventually (step1 Host.exe) (fun st' => st'.pc = Host.addrOf (k + 34) ∧ Mid m 8 st'.data ∧
      st'.data.regs.get64 .r14 = Fr m + BitVec.ofNat 64 8 ∧
      ∀ j < 4, word st'.data.dmem (dg m + BitVec.ofNat 64 (8 * j)) = (lane (finM S bs) j).toBitVec) st := by
  obtain ⟨f0, _, frN⟩ := geo hpre
  let E := EM m st.data (Host.addrOf (k + 34)).toBitVec
  have hwf : E.WF := wf_EM hpre hP.mid.kept _
  have hok := wE_ok
  simp only [midOk, Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hsp, hbx⟩, h15⟩, hdi⟩, hsi⟩, _⟩, hww⟩, _⟩, h14⟩ := hok
  refine walk_then hp wE hwf (by walk_ret) hP.pc (match_SM hP.mid) ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  have hM1 := midWalk hpre hP.mid hm1 hwf hsp hbx h15 hww
  have hv1 : HasherVal st1.data.dmem (hsh m) S bs := hP.hv.congr (hm1.sameOutside_range hwf hww (r := 0) (sz := 440)
      (lo := 0) (hi := 8) rfl (by unfold NoWrap; omega) (by decide))
    fun j hj => by unfold hsh; range_omega
  have h141 : st1.data.regs.get64 .r14 = Fr m + BitVec.ofNat 64 8 := (hm1.regs .r14 _ h14).trans (eval_ptr rfl 8)
  exact Eventually.mono (finalize_step hfin hpre hpc1.1 hpc1.2 hM1 hv1 ((hm1.regs .rdi _ hdi).trans (eval_ptr rfl 8))
    ((hm1.regs .rsi _ hsi).trans (eval_ptr rfl 40))) fun st2 ⟨hpc2, hM2, hsv2, hd2⟩ =>
      ⟨hpc2, hM2, (hsv2.1 .r14 rfl).trans h141, hd2⟩

/-- **The end**: the digest's first 16 bytes out, the saves popped. -/
theorem finish {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {K : KeccakState} {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + 34)) (hM : Mid m 8 st.data) (h14 : st.data.regs.get64 .r14 = Fr m + BitVec.ofNat 64 8)
    (hd : ∀ j < 4, word st.data.dmem (dg m + BitVec.ofNat 64 (8 * j)) = (lane K j).toBitVec) :
    Eventually (step1 Host.exe) (fun st' => st'.pc = retOf m ∧ rspOf st'.data = rspOf m + 8#64 ∧
      word st'.data.dmem (outOf m) = (lane K 0).toBitVec ∧
      word st'.data.dmem (outOf m + BitVec.ofNat 64 8) = (lane K 1).toBitVec ∧
      SameOutside m.dmem st'.data.dmem (fun p => InRange (outOf m) 16 p ∨ InRange (F m) 1088 p) ∧
      Saved m st'.data) st := by
  obtain ⟨f0, fr, frN⟩ := geo hpre
  have o0 := hpre.oNw
  have oF := hpre.oF
  unfold NoWrap at o0
  unfold Apart at oF
  have hap : Apart (outOf m) 16 (Fr m) 440 := by unfold Apart; omega
  let E := Env.ofMachine st.data [(outOf m, 16), (Fr m, 440)] (fun _ => 0) 0
  have hmF : Mapped st.data.dmem (Fr m) 440 := by unfold Fr; exact (hpre.fMap.shift (by omega)).of_kept hM.kept
  have hnF : NoWrap (Fr m) 440 := by unfold Fr; exact hpre.fNw.shift (by omega) (by omega)
  have hwf : E.WF := Env.wf_of ⟨⟨hpre.oMap.of_kept hM.kept, hpre.oNw⟩, ⟨hmF, hnF⟩, trivial⟩ (by simp [E, hap])
  have hm : Match E SF st.data :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hM.rbx.trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm,
      h14.trans (eval_ptr rfl 8).symm, hM.rsp.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
  have hok := wF_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hsp, hbx⟩, h12⟩, h13⟩, h14'⟩, h15⟩, hbp⟩, hw0⟩, hw8⟩, hww⟩, hr⟩ := hok
  refine walk_then hp wF hwf (by walk_ret) hpc hm ⟨fun st' ⟨hm', _, hpc'⟩ => .done _ ?_, trivial⟩
  have hL : ∀ o, o + 8 ≤ 440 → (Sym.load 1 o 8).eval E = word st.data.dmem (Fr m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq (r := 1) rfl hmF ho
  have hwo : ∀ o, o + 8 ≤ 16 → word st'.data.dmem (outOf m + BitVec.ofNat 64 o) = (loadSym wF.S0.mem 0 o 8).eval E :=
    fun o ho => hm'.word hwf (r := 0) (sz := 16) (by rw [hr]; rfl) rfl ho
  have hf : SameOutside st.data.dmem st'.data.dmem (InRange (outOf m + BitVec.ofNat 64 0) (16 - 0)) :=
    hm'.sameOutside_range hwf hww (r := 0) (sz := 16) (lo := 0) (hi := 16) rfl hpre.oNw (by decide)
  simp only [BitVec.add_zero, Nat.sub_zero] at hf
  refine ⟨?_, ?_, ?_, ?_, (hM.frame.trans hf).mono fun p h => h.elim .inr .inl, fun r hr' => ?_,
    hM.kept.trans (hm'.kept hwf), hm'.df.trans hM.df⟩
  · have hpc0 : st'.pc = Int64.ofBitVec ((Sym.load 1 432 8).eval E) := hpc'
    rw [hpc0, hL 432 (by decide), hM.frame.word fun i hi => by unfold Fr; range_omega, fr_add]
    rfl
  · refine (hm'.regs .rsp _ hsp).trans ((eval_ptr rfl 440).trans ?_)
    rw [← fr_add m, ← add_ofNat_add]
  · rw [show outOf m = outOf m + BitVec.ofNat 64 0 from (BitVec.add_zero _).symm, hwo 0 (by decide), hw0,
      hL 8 (by decide), show Fr m + BitVec.ofNat 64 8 = dg m + BitVec.ofNat 64 (8 * 0) by
        rw [fr_off]; unfold dg; rw [← add_ofNat_add]]
    exact hd 0 (by decide)
  · rw [hwo 8 (by decide), hw8, hL 16 (by decide), show Fr m + BitVec.ofNat 64 16 = dg m + BitVec.ofNat 64 (8 * 1) by
        rw [fr_off]; unfold dg; rw [← add_ofNat_add]]
    exact hd 1 (by decide)
  · have hcases : r = .rbx ∨ r = .r12 ∨ r = .r13 ∨ r = .r14 ∨ r = .r15 ∨ r = .rbp := by
      cases r <;> simp_all [calleeSaved]
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (hm'.regs .rbx _ hbx).trans ((hL 384 (by decide)).trans hM.s384)
    · exact (hm'.regs .r12 _ h12).trans ((hL 392 (by decide)).trans hM.s392)
    · exact (hm'.regs .r13 _ h13).trans ((hL 400 (by decide)).trans hM.s400)
    · exact (hm'.regs .r14 _ h14').trans ((hL 408 (by decide)).trans hM.s408)
    · exact (hm'.regs .r15 _ h15).trans ((hL 416 (by decide)).trans hM.s416)
    · exact (hm'.regs .rbp _ hbp).trans ((hL 424 (by decide)).trans hM.s424)

omit [Host] in
/-- The three `update`s are one over the whole input: the first two stay within a block. -/
theorem chain3 {pkB adB mB : List UInt8} (h1 : pkB.length = 16) (h2 : adB.length = 32) :
    updM (updM (updM zeroState [] pkB).1 (updM zeroState [] pkB).2 adB).1
      (updM (updM zeroState [] pkB).1 (updM zeroState [] pkB).2 adB).2 mB = updM zeroState [] (pkB ++ adB ++ mB) := by
  have e1 : updM zeroState [] pkB = (zeroState, pkB) := updM_small (by simp [h1])
  have e2 : updM zeroState pkB adB = (zeroState, pkB ++ adB) := updM_small (by simp [h1, h2])
  rw [e1]
  dsimp only
  rw [e2]
  dsimp only
  unfold updM
  rw [List.nil_append]

/-- **The contract**: placed anywhere, `th` writes the first 16 bytes of Keccak-256 of `pk_seed | adrs | m`. -/
theorem spec {k : Nat} (hp : Placed code k) (hms : Spec (Labels.label "memset") Memset.Pre Memset.Post)
    (hup : Spec (Labels.label updL) HasherUpdate.Pre HasherUpdate.Post)
    (hfin : Spec (Labels.label finL) Finalize.Pre Finalize.Post) : Spec (Host.addrOf k) Pre Post := by
  intro m hpre
  have hl : mlOf m < 2 ^ 64 := (m.regs.get64 .r8).isLt
  have h8 : m.regs.get64 .r8 = BitVec.ofNat 64 (mlOf m) :=
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hl]; rfl)
  refine Eventually.bind (entry hp hms hpre) fun st1 h1 => ?_
  refine Eventually.bind (updWalk (p := pkOf m) (L := 16) hp hup hpre wB rfl wB_ok h1 h1.args.rbp rfl (by decide)
    hpre.pMap hpre.pLt hpre.pF) fun st2 h2 => ?_
  refine Eventually.bind (updWalk (p := adOf m) (L := 32) hp hup hpre wC rfl wC_ok h2 h2.args.r13 rfl (by decide)
    hpre.aMap hpre.aLt hpre.aF) fun st3 h3 => ?_
  refine Eventually.bind (updWalk (p := msOf m) (L := mlOf m) hp hup hpre wD rfl wD_ok h3 h3.args.r12
    (h3.args.r14.trans h8) hl hpre.mMap hpre.mLt hpre.mF) fun st4 h4 => ?_
  refine Eventually.bind (finStep hp hfin hpre h4) fun st5 ⟨hpc5, hM5, h145, hd5⟩ => ?_
  have hK := chain3 (mB := bytesOf m.dmem (msOf m) (mlOf m)) (bytesOf_length m.dmem (pkOf m) 16)
    (bytesOf_length m.dmem (adOf m) 32)
  rw [hK] at hd5
  exact Eventually.mono (finish hp hpre hpc5 hM5 h145 hd5) fun st6 ⟨hpc6, hsp6, hw0, hw8, hf6, hsv6⟩ =>
    ⟨hpc6, hsp6, hw0, hw8, hf6, hsv6⟩

end

end

end X86.Pilot.HashTh
