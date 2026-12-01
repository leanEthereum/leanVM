module

public import X86.Pilot.Finalize
public import X86.Code.F.Absorb_b294ecf2
public meta import X86.Code.F.Absorb_b294ecf2
public meta import X86.Sym

/-!
# Pilot: `fiat_shamir_prover::FiatShamirState::<F128>::absorb`, a pending scalar recorded

`absorb(&mut self, x, tag)` (`crates/fiat_shamir_prover/src/lib.rs`): no challenge held (else `ud2`); with four scalars
pending, `duplex` first (inlined: `keccak_f` on the state, the rate's 16 lanes zeroed, the count zero); then
`[c0, c1, 0, tag]` the four lanes at four times the count, and the count one more. `self` at RDI (the held challenge's
tag at 0, the state at 24, the count at 224), the limbs in RSI and RDX, the tag in RCX. One walk per count up to 5,
decided together (`p_ok`), the challenge's tag and the count words the walks know.
-/

namespace X86.Pilot.FsAbsorb

open X86.Sym X86.Model.Keccak X86.Code.F.Absorb_b294ecf2
open X86.Pilot.KeccakF (rcL rcBytes rcBytes_length tbl lanesAt)
open X86.Pilot.Finalize (kfL zS zS_eval)

@[expose] public section

/-- `self` (region 0), the frame from the call's return address up (region 1); the challenge's tag and the count
known. -/
def SA (n : Nat) : SState :=
  (init [232, 56] [(.rdi, .ptr 0 0), (.rsp, .ptr 1 48)]).withKnownList [⟨0, 0, 8, .lit 0⟩, ⟨0, 224, 8, .lit n⟩]
/-- Back from `keccak_f`. -/
def SB : SState := init [232, 56] [(.r14, .ptr 0 0), (.rsp, .ptr 1 8)]

def wA (n : Nat) : Option (List Leaf) := run code jumps [] 0 (SA n)
sym_walk wB := run code jumps [] 17 SB

/-- Lane `j` after count `n`'s walk below or above four. -/
def laneA (n j : Nat) : Sym :=
  if 4 * n ≤ j ∧ j < 4 * n + 4 then [.reg .rsi, .reg .rdx, .lit 0, .reg .rcx].getD (j - 4 * n) (.lit 0)
  else .load 0 (24 + 8 * j) 8

/-- Lane `j` after the walk back from `keccak_f`. -/
def laneB (j : Nat) : Sym :=
  if j < 4 then [.reg .r12, .reg .r15, .lit 0, .reg .rbx].getD j (.lit 0)
  else if j < 16 then zS (.reg .mm0) (j % 4) else .load 0 (24 + 8 * j) 8

/-- Count `n`'s walk: at four, the call; else the entry recorded and the return. -/
def pOk (n : Nat) : Bool :=
  match wA n with
  | some [lf] =>
    if n = 4 then
      lf.stop == .call kfL 17 && lf.S.reg .rdi == some (.ptr 0 24) && lf.S.reg .rsp == some (.ptr 1 0) &&
        lf.S.reg .rbx == some (.reg .rcx) && lf.S.reg .r12 == some (.reg .rsi) && lf.S.reg .r14 == some (.ptr 0 0) &&
        lf.S.reg .r15 == some (.reg .rdx) && lf.S.reg .rbp == some (.reg .rbp) && lf.S.reg .r13 == some (.reg .r13) &&
        loadSym lf.S.mem 1 16 8 == .reg .rbx && loadSym lf.S.mem 1 24 8 == .reg .r12 &&
        loadSym lf.S.mem 1 32 8 == .reg .r14 && loadSym lf.S.mem 1 40 8 == .reg .r15 &&
        loadSym lf.S.mem 1 48 8 == .load 1 48 8 && writesWithin lf.S [(1, 0, 48)] && lf.S.regions == [232, 56]
    else
      lf.stop == .ret (.load 1 48 8) && lf.S.reg .rsp == some (.ptr 1 56) && csOk lf.S &&
        (List.range 25).all (fun j => loadSym lf.S.mem 0 (24 + 8 * j) 8 == laneA n j) &&
        loadSym lf.S.mem 0 224 8 == .lit (n + 1) &&
        writesWithin lf.S [(0, 24, 232), (1, 8, 48)] && lf.S.regions == [232, 56]
  | _ => false

theorem p_ok : ∀ n < 6, pOk n = true := by decide +kernel

theorem wB_ok : (wB.S0.reg .rsp == some (.ptr 1 56) && wB.S0.reg .rbx == some (.load 1 16 8) &&
    wB.S0.reg .r12 == some (.load 1 24 8) && wB.S0.reg .r14 == some (.load 1 32 8) &&
    wB.S0.reg .r15 == some (.load 1 40 8) && wB.S0.reg .rbp == some (.reg .rbp) && wB.S0.reg .r13 == some (.reg .r13) &&
    (List.range 25).all (fun j => loadSym wB.S0.mem 0 (24 + 8 * j) 8 == laneB j) &&
    loadSym wB.S0.mem 0 224 8 == .lit 1 && writesWithin wB.S0 [(0, 24, 232)] && wB.S0.regions == [232, 56]) = true := by
  decide +kernel

def selfOf (m : MachineData) : BitVec 64 := m.regs.get64 .rdi
/-- The pending count. -/
def nOf (m : MachineData) : Nat := (word m.dmem (selfOf m + BitVec.ofNat 64 224)).toNat
def c0Of (m : MachineData) : BitVec 64 := m.regs.get64 .rsi
def c1Of (m : MachineData) : BitVec 64 := m.regs.get64 .rdx
def tagOf (m : MachineData) : BitVec 64 := m.regs.get64 .rcx
/-- The stack the function and `keccak_f` use: 336 bytes below the return address. -/
def F (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 336

/-- The state's lanes. -/
def stOf (m : MachineData) : KeccakState := lanesAt m.dmem (selfOf m + BitVec.ofNat 64 24)
/-- Lane `t` of the entry, `[c0, c1, 0, tag]`. -/
def entryW (m : MachineData) (t : Nat) : BitVec 64 := [c0Of m, c1Of m, 0, tagOf m].getD t 0
/-- Lane `j` after `absorb`: at four pending, the duplexed state (rate zeroed) with the entry first; else the entry at
four times the count. -/
def laneAfter (m : MachineData) (j : Nat) : BitVec 64 :=
  if nOf m = 4 then
    (if j < 4 then entryW m j else if j < 16 then 0 else (lane (keccakF1600 (stOf m)) j).toBitVec)
  else if 4 * nOf m ≤ j ∧ j < 4 * nOf m + 4 then entryW m (j - 4 * nOf m)
  else word m.dmem (selfOf m + BitVec.ofNat 64 (24 + 8 * j))
/-- The count after `absorb`. -/
def nAfter (m : MachineData) : Nat := if nOf m = 4 then 1 else nOf m + 1

section
variable [XHostV]

/-- The precondition: no challenge held, at most five scalars pending (the entry within the state); `self` and the
stack data memory, apart, not wrapping; the round constants, apart from both. -/
structure Pre (m : MachineData) : Prop where
  ground : word m.dmem (selfOf m) = 0
  n5 : nOf m ≤ 5
  sMap : Mapped m.dmem (selfOf m) 232
  sNw : NoWrap (selfOf m) 232
  sp : 336 ≤ (rspOf m).toNat
  fMap : Mapped m.dmem (F m) 344
  fNw : NoWrap (F m) 344
  sF : Apart (selfOf m) 232 (F m) 344
  rcAt : BytesAt m.dmem (tbl rcL) rcBytes
  rcNw : NoWrap (tbl rcL) 192
  rcS : Apart (tbl rcL) 192 (selfOf m) 232
  rcF : Apart (tbl rcL) 192 (F m) 344

/-- The postcondition: the state's lanes and the count as `absorb` leaves them; every other byte as it was but the
stack; the callee-saved registers kept. -/
def Post (m m' : MachineData) : Prop :=
  (∀ j < 25, word m'.dmem (selfOf m + BitVec.ofNat 64 (24 + 8 * j)) = laneAfter m j) ∧
    word m'.dmem (selfOf m + BitVec.ofNat 64 224) = BitVec.ofNat 64 (nAfter m) ∧
    SameOutside m.dmem m'.dmem (fun p => InRange (selfOf m + BitVec.ofNat 64 24) 208 p ∨ InRange (F m) 336 p) ∧
    Saved m m'

/-- The return. -/
def Ret (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post m st.data

/-- The entry walk's environment. -/
abbrev EA (k : Nat) (m : MachineData) : Env :=
  Env.ofMachine m [(selfOf m, 232), (F m + BitVec.ofNat 64 288, 56)] (fun _ => 0) (Host.addrOf (k + 17)).toBitVec

omit [XHostV] in
theorem fr_add (m : MachineData) : F m + BitVec.ofNat 64 288 + BitVec.ofNat 64 48 = rspOf m := by
  rw [← add_ofNat_add]; exact BitVec.sub_add_cancel _ _

theorem fr_nat {m : MachineData} (hpre : Pre m) : (F m).toNat + 336 = (rspOf m).toNat := by
  have h := hpre.sp
  unfold F
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

theorem ret_frame' {m : MachineData} {d : MachineData} {R : List (BitVec 64 × Nat)} {ret : BitVec 64}
    (hr : R[1]? = some (F m + BitVec.ofNat 64 288, 56)) (hd : Mapped d.dmem (F m + BitVec.ofNat 64 288) 56)
    (hw : word d.dmem (F m + BitVec.ofNat 64 288 + BitVec.ofNat 64 48) = word m.dmem (rspOf m))
    {st : MachineState} (hpc : st.pc = Int64.ofBitVec ((Sym.load 1 48 8).eval (Env.ofMachine d R (fun _ => 0) ret)))
    {S : SState} (hm : Match (Env.ofMachine d R (fun _ => 0) ret) S st.data) (hsp : S.reg .rsp = some (.ptr 1 56)) :
    st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 := by
  refine ⟨?_, ?_⟩
  · rw [hpc, show (Sym.load 1 48 8).eval (Env.ofMachine d R (fun _ => 0) ret) = (Env.ofMachine d R (fun _ => 0) ret).load
      1 48 8 from rfl, load_eq hr hd (by decide), hw]
    rfl
  · rw [show rspOf st.data = _ from hm.regs .rsp _ hsp]
    refine (eval_ptr (env := Env.ofMachine d R (fun _ => 0) ret) (r := 1) (sz := 56) hr 56).trans ?_
    rw [← fr_add m, BitVec.add_assoc (F m + BitVec.ofNat 64 288) (BitVec.ofNat 64 48)]
    exact congrArg _ (by decide)

theorem entryW_getD {m : MachineData} {t : Nat} (ht : t < 4) {E : Env} (h0 : (Sym.reg .rsi).eval E = c0Of m)
    (h1 : (Sym.reg .rdx).eval E = c1Of m) (h2 : (Sym.reg .rcx).eval E = tagOf m) :
    ([.reg .rsi, .reg .rdx, .lit 0, .reg .rcx].getD t (.lit 0) : Sym).eval E = entryW m t := by
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 by omega) with rfl | rfl | rfl | rfl
  · exact h0
  · exact h1
  · rfl
  · exact h2

/-- Below or above four pending: the entry recorded and the return. -/
theorem lt_case {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) (hn4 : nOf m ≠ 4)
    (hok : pOk (nOf m) = true) (hm : Match (EA k m) (SA (nOf m)) m)
    (hwf : (EA k m).WF) : Eventually (stepX) (Ret m) ⟨m, Host.addrOf k⟩ := by
  have s0 := hpre.sNw
  have f0 := hpre.fNw
  have sF := hpre.sF
  have hn5 := hpre.n5
  have hk := fr_nat hpre
  unfold NoWrap at s0 f0
  unfold Apart at sF
  unfold pOk at hok
  split at hok
  rotate_left
  · exact absurd hok Bool.false_ne_true
  rename_i lf hlf
  simp only [eq_false hn4, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨hstop, hspA⟩, hcsA⟩, hlnA⟩, hpn⟩, hwwA⟩, hrA⟩ := hok
  have hmFr : Mapped m.dmem (F m + BitVec.ofNat 64 288) 56 := hpre.fMap.shift (by omega)
  refine walk_then hp hlf hwf ⟨show Stop.RetOk (EA k m) k lf.stop by rw [hstop]; trivial, trivial⟩ rfl hm
    ⟨fun st' ⟨hm', _, hpc'⟩ => .done _ ?_, trivial⟩
  rw [hstop] at hpc'
  have hw : ∀ o, o + 8 ≤ 232 → word st'.data.dmem (selfOf m + BitVec.ofNat 64 o) =
      (loadSym lf.S.mem 0 o 8).eval (EA k m) := fun o ho => hm'.word hwf (r := 0) (by rw [hrA]; rfl) rfl ho
  have hf : SameOutside m.dmem st'.data.dmem
      (fun p => InRange (selfOf m + BitVec.ofNat 64 24) 208 p ∨ InRange (F m) 336 p) :=
    (hm'.sameOutside_within hwf hwwA).mono fun q ⟨p, hp, b, sz, hbq, h1, h2⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · simp only [EA, Env.ofMachine_regions, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hbq
        obtain ⟨rfl, rfl⟩ := hbq
        dsimp only at h1 h2
        exact .inl ((inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega)).mpr
          ⟨by rw [toNat_add_ofNat _ _ (by omega)]; omega, by rw [toNat_add_ofNat _ _ (by omega)]; omega⟩)
      · simp only [EA, Env.ofMachine_regions, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
          Prod.mk.injEq] at hbq
        obtain ⟨rfl, rfl⟩ := hbq
        dsimp only at h1 h2
        rw [toNat_add_ofNat _ _ (by omega)] at h1 h2
        exact .inr ((inRange_iff (by omega)).mpr ⟨by omega, by omega⟩)
  have hret : word m.dmem (F m + BitVec.ofNat 64 288 + BitVec.ofNat 64 48) = word m.dmem (rspOf m) := by rw [fr_add]
  obtain ⟨hpcR, hspR⟩ := ret_frame' (d := m) rfl hmFr hret hpc' hm' hspA
  refine ⟨hpcR, hspR, fun j hj => ?_, ?_, hf, hm'.calleeSaved hcsA, hm'.kept hwf, hm'.df⟩
  · rw [hw _ (by omega), beq_iff_eq.mp (List.all_eq_true.mp hlnA j (List.mem_range.mpr hj))]
    unfold laneA laneAfter
    by_cases hc : 4 * nOf m ≤ j ∧ j < 4 * nOf m + 4
    · simp only [eq_false hn4, hc, and_self, ↓reduceIte]
      exact entryW_getD (by omega) rfl rfl rfl
    · simp only [eq_false hn4, hc, ↓reduceIte]
      exact load_eq (r := 0) rfl hpre.sMap (by omega)
  · rw [hw 224 (by decide), hpn]
    unfold nAfter
    simp only [eq_false hn4, ↓reduceIte]
    rfl

/-- At four pending: the entry walk to `keccak_f`, the call, and the walk back. -/
theorem eq_case {k : Nat} (hp : Placed code k) (hkf : Spec (Labels.label kfL) Permute.Pre Permute.Post)
    {m : MachineData} (hpre : Pre m) (hn : nOf m = 4) (hok : pOk (nOf m) = true) (hm : Match (EA k m) (SA (nOf m)) m) (hwf : (EA k m).WF) :
    Eventually (stepX) (Ret m) ⟨m, Host.addrOf k⟩ := by
  have s0 := hpre.sNw
  have f0 := hpre.fNw
  have r0 := hpre.rcNw
  have sF := hpre.sF
  have rF := hpre.rcF
  have rS := hpre.rcS
  have hk := fr_nat hpre
  unfold NoWrap at s0 f0 r0
  unfold Apart at sF rF rS
  unfold pOk at hok
  split at hok
  rotate_left
  · exact absurd hok Bool.false_ne_true
  rename_i lf hlf
  simp only [eq_true hn, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hstop, hdi1⟩, hsp1⟩, hbx1⟩, h121⟩, h141⟩, h151⟩, hbp1⟩, h131⟩, s16⟩, s24⟩, s32⟩, s40⟩,
    s48⟩, hww1⟩, hr1⟩ := hok
  have hmFr : Mapped m.dmem (F m + BitVec.ofNat 64 288) 56 := hpre.fMap.shift (by omega)
  have hnFr : NoWrap (F m + BitVec.ofNat 64 288) 56 := hpre.fNw.shift (by omega) (by omega)
  have hsFr : Apart (selfOf m) 232 (F m + BitVec.ofNat 64 288) 56 := by
    unfold Apart; rw [toNat_add_ofNat _ _ (by omega)]; omega
  refine walk_then hp hlf hwf ⟨show Stop.RetOk (EA k m) k lf.stop by rw [hstop]; rfl, trivial⟩ rfl hm
    ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  rw [hstop] at hpc1
  have hk1 : Kept m.dmem st1.data.dmem := hm1.kept hwf
  have hw1' : ∀ o, o + 8 ≤ 56 → word st1.data.dmem (F m + BitVec.ofNat 64 288 + BitVec.ofNat 64 o) =
      (loadSym lf.S.mem 1 o 8).eval (EA k m) := fun o ho => hm1.word hwf (r := 1) (by rw [hr1]; rfl) rfl ho
  have hf1 : SameOutside m.dmem st1.data.dmem (InRange (F m + BitVec.ofNat 64 288 + BitVec.ofNat 64 0) (48 - 0)) :=
    hm1.sameOutside_range hwf hww1 (r := 1) (sz := 56) (lo := 0) (hi := 48) rfl (hnFr.mono (by omega)) (by decide)
  simp only [BitVec.add_zero, Nat.sub_zero] at hf1
  have hsp1' : rspOf st1.data = F m + BitVec.ofNat 64 288 :=
    (hm1.regs .rsp _ hsp1).trans ((eval_ptr rfl 0).trans (BitVec.add_zero _))
  have ha1 : KeccakF.a st1.data = selfOf m + BitVec.ofNat 64 24 := (hm1.regs .rdi _ hdi1).trans (eval_ptr rfl 24)
  have hG1 : Permute.G st1.data = F m := by
    unfold Permute.G
    rw [hsp1']
    exact BitVec.add_sub_cancel _ _
  have hst1 : lanesAt st1.data.dmem (selfOf m + BitVec.ofNat 64 24) = stOf m := by
    unfold stOf lanesAt
    refine congrArg Vector.ofFn (funext fun j => congrArg UInt64.ofBitVec ?_)
    have hj := j.isLt
    exact hf1.word fun i hi => by range_omega
  have hpreK : Permute.Pre st1.data := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, hpre.rcNw, ?_, ?_⟩ <;> try simp only [ha1, hG1]
    · exact (hpre.sMap.shift (by omega)).of_kept hk1
    · exact hpre.sNw.shift (by omega) (by omega)
    · rw [hsp1', toNat_add_ofNat _ _ (by omega)]; omega
    · exact (hpre.fMap.mono (by omega)).of_kept hk1
    · exact hpre.fNw.mono (by omega)
    · unfold Apart; rw [toNat_add_ofNat _ _ (by omega)]; omega
    · exact hpre.rcAt.of_sameOutside hf1 fun i hi => by rw [rcBytes_length] at hi; range_omega
    · unfold Apart; rw [toNat_add_ofNat _ _ (by omega)]; omega
    · unfold Apart; omega
  refine call_leaf hpc1 hkf hpreK fun st2 hpc2 hsp2 hQ => ?_
  obtain ⟨hout, hf2, hsv2⟩ := hQ
  simp only [ha1, hG1] at hf2
  simp only [KeccakF.A, ha1, hst1] at hout
  have hk2 : Kept m.dmem st2.data.dmem := hk1.trans hsv2.2.1
  have hsp2' : rspOf st2.data = F m + BitVec.ofNat 64 288 + BitVec.ofNat 64 8 := hsp2.trans (by rw [hsp1'])
  have h142 : st2.data.regs.get64 .r14 = selfOf m :=
    (hsv2.1 .r14 rfl).trans ((hm1.regs .r14 _ h141).trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)))
  let EB := Env.ofMachine st2.data [(selfOf m, 232), (F m + BitVec.ofNat 64 288, 56)] (fun _ => 0) 0
  have hwf2 : EB.WF := Env.wf_of ⟨⟨hpre.sMap.of_kept hk2, hpre.sNw⟩, ⟨hmFr.of_kept hk2, hnFr⟩, trivial⟩
    (by simp [EB, hsFr])
  have hm2 : Match EB SB st2.data :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨h142.trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm,
      hsp2'.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
  have hokB := wB_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hokB
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hspB, hbxB⟩, h12B⟩, h14B⟩, h15B⟩, hbpB⟩, h13B⟩, hlnB⟩, qn⟩, hwwB⟩, hrB⟩ := hokB
  refine walk_then hp wB hwf2 (by walk_ret) hpc2 hm2 ⟨fun st3 ⟨hm3, _, hpc3⟩ => .done _ ?_, trivial⟩
  have hw3 : ∀ o, o + 8 ≤ 232 → word st3.data.dmem (selfOf m + BitVec.ofNat 64 o) =
      (loadSym wB.S0.mem 0 o 8).eval EB := fun o ho => hm3.word hwf2 (r := 0) (by rw [hrB]; rfl) rfl ho
  have hL2' : ∀ o, o + 8 ≤ 56 → (Sym.load 1 o 8).eval EB =
      word st2.data.dmem (F m + BitVec.ofNat 64 288 + BitVec.ofNat 64 o) :=
    fun o ho => load_eq (r := 1) rfl (hmFr.of_kept hk2) ho
  have hslot : ∀ o, o + 8 ≤ 56 → word st2.data.dmem (F m + BitVec.ofNat 64 288 + BitVec.ofNat 64 o) =
      (loadSym lf.S.mem 1 o 8).eval (EA k m) := fun o ho => by
    rw [hf2.word fun i hi => by range_omega, hw1' o ho]
  have hf3 : SameOutside st2.data.dmem st3.data.dmem (InRange (selfOf m + BitVec.ofNat 64 24) (232 - 24)) :=
    hm3.sameOutside_range hwf2 hwwB (r := 0) (sz := 232) (lo := 24) (hi := 232) rfl hpre.sNw (by decide)
  have hret : word st2.data.dmem (F m + BitVec.ofNat 64 288 + BitVec.ofNat 64 48) = word m.dmem (rspOf m) := by
    rw [hslot 48 (by decide), s48]
    show (EA k m).load 1 48 8 = _
    rw [load_eq (r := 1) rfl hmFr (by decide), fr_add]
  obtain ⟨hpcR, hspR⟩ := ret_frame' (d := st2.data) rfl (hmFr.of_kept hk2) hret hpc3 hm3 hspB
  have hr12 : st2.data.regs.get64 .r12 = c0Of m := (hsv2.1 .r12 rfl).trans (hm1.regs .r12 _ h121)
  have hr15 : st2.data.regs.get64 .r15 = c1Of m := (hsv2.1 .r15 rfl).trans (hm1.regs .r15 _ h151)
  have hrbx : st2.data.regs.get64 .rbx = tagOf m := (hsv2.1 .rbx rfl).trans (hm1.regs .rbx _ hbx1)
  refine ⟨hpcR, hspR, fun j hj => ?_, ?_, ?_, ?_⟩
  · rw [hw3 _ (by omega), beq_iff_eq.mp (List.all_eq_true.mp hlnB j (List.mem_range.mpr hj))]
    unfold laneB laneAfter
    simp only [eq_true hn, ↓reduceIte]
    by_cases h4 : j < 4
    · simp only [h4, ↓reduceIte]
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl | rfl
      · exact hr12
      · exact hr15
      · rfl
      · exact hrbx
    · by_cases h16 : j < 16
      · simp only [h4, h16, ↓reduceIte]
        exact zS_eval _ _ _
      · simp only [h4, h16, ↓reduceIte]
        rw [show (Sym.load 0 (24 + 8 * j) 8).eval EB = word st2.data.dmem (selfOf m + BitVec.ofNat 64 (24 + 8 * j)) from
          load_eq (r := 0) rfl (hpre.sMap.of_kept hk2) (by omega), add_ofNat_add]
        exact hout j hj
  · rw [hw3 224 (by decide), qn]
    unfold nAfter
    simp only [eq_true hn, ↓reduceIte]
    rfl
  · refine (hf1.trans (hf2.trans hf3)).mono fun p h => ?_
    rcases h with h | (h | h) | h
    · exact .inr ((show InRange (F m + BitVec.ofNat 64 288) 48 p from h).widen (by omega) (hpre.fNw.mono
        (by omega)) (by omega))
    · exact .inl (h.mono (by omega))
    · exact .inr (h.mono (by omega))
    · exact .inl (h.mono (by omega))
  · refine ⟨fun r hr => ?_, hk2.trans (hm3.kept hwf2), hm3.df.trans (hsv2.2.2.trans hm1.df)⟩
    have hcases : r = .rbx ∨ r = .r12 ∨ r = .r14 ∨ r = .r15 ∨ r = .rbp ∨ r = .r13 := by
      cases r <;> simp_all [calleeSaved]
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hm3.regs .rbx _ hbxB, hL2' 16 (by decide), hslot 16 (by decide), s16]; rfl
    · rw [hm3.regs .r12 _ h12B, hL2' 24 (by decide), hslot 24 (by decide), s24]; rfl
    · rw [hm3.regs .r14 _ h14B, hL2' 32 (by decide), hslot 32 (by decide), s32]; rfl
    · rw [hm3.regs .r15 _ h15B, hL2' 40 (by decide), hslot 40 (by decide), s40]; rfl
    · exact (hm3.regs .rbp _ hbpB).trans ((hsv2.1 .rbp rfl).trans (hm1.regs .rbp _ hbp1))
    · exact (hm3.regs .r13 _ h13B).trans ((hsv2.1 .r13 rfl).trans (hm1.regs .r13 _ h131))

/-- **The contract**: `absorb` records the entry, duplexing first at four pending. -/
theorem spec {k : Nat} (hp : Placed code k) (hkf : Spec (Labels.label kfL) Permute.Pre Permute.Post) :
    Spec (Host.addrOf k) Pre Post := by
  intro m hpre
  have s0 := hpre.sNw
  have f0 := hpre.fNw
  have sF := hpre.sF
  have hk := fr_nat hpre
  unfold NoWrap at s0 f0
  unfold Apart at sF
  have hmFr : Mapped m.dmem (F m + BitVec.ofNat 64 288) 56 := hpre.fMap.shift (by omega)
  have hnFr : NoWrap (F m + BitVec.ofNat 64 288) 56 := hpre.fNw.shift (by omega) (by omega)
  have hsFr : Apart (selfOf m) 232 (F m + BitVec.ofNat 64 288) 56 := by
    unfold Apart; rw [toNat_add_ofNat _ _ (by omega)]; omega
  have hwf : (EA k m).WF := Env.wf_of ⟨⟨hpre.sMap, hpre.sNw⟩, ⟨hmFr, hnFr⟩, trivial⟩ (by simp [hsFr])
  have hm : Match (EA k m) (SA (nOf m)) m := by
    have h0 : Match (EA k m) (init [232, 56] [(.rdi, .ptr 0 0), (.rsp, .ptr 1 48)]) m :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm,
        (fr_add m).symm.trans (eval_ptr rfl 48).symm, trivial⟩ trivial trivial trivial
    refine h0.withKnownWords fun w hw => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · refine ⟨rfl, selfOf m, 232, rfl, (hpre.sMap.shift (o := 0) (n' := 8) (by omega)), ?_⟩
      show word m.dmem (selfOf m + BitVec.ofNat 64 0) = BitVec.ofNat 64 0
      rw [BitVec.add_zero]
      exact hpre.ground
    · refine ⟨rfl, selfOf m, 232, rfl, (hpre.sMap.shift (o := 224) (n' := 8) (by omega)), ?_⟩
      show word m.dmem (selfOf m + BitVec.ofNat 64 224) = BitVec.ofNat 64 (nOf m)
      apply BitVec.eq_of_toNat_eq
      simp [nOf, selfOf]
  have hok := p_ok (nOf m) (by have := hpre.n5; omega)
  by_cases hn : nOf m = 4
  · exact eq_case hp hkf hpre hn hok hm hwf
  · exact lt_case hp hpre hn hok hm hwf

end

end

end X86.Pilot.FsAbsorb
