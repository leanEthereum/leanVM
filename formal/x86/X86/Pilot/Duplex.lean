module

public import X86.Pilot.SpongeNew
public import X86.Code.F.Duplex_e347ad61
public meta import X86.Code.F.Duplex_e347ad61
public meta import X86.Sym

/-!
# Pilot: `Sponge::duplex`, three calls and a walk per pending count

`Sponge::duplex(&mut self)` (`crates/verifier/src/transcript.rs`): the state copied to the frame by `memcpy`, its
rate's sixteen lanes zeroed and the pending scalars written there, four lanes each (`c0, c1, 0, tag`),
`verifier::hash::keccak_f` on it, `memcpy` back, the count zeroed. The count is at most 4 (else `ud2`): one walk per
count, decided together (`p_ok`), its count a word the state knows (`withKnownList`).
-/

namespace X86.Pilot.Duplex

open X86.Sym X86.Model.Keccak X86.Code.F.Duplex_e347ad61
open X86.Pilot.KeccakF (rcL rhoL piL rcBytes rhoBytes piBytes rcBytes_length rhoBytes_length piBytes_length tbl
  lanesAt)
open X86.Pilot.SpongeNew (zS zS_eval kept3 kfL)

@[expose] public section

/-- `self` (region 0), the frame from the calls' return address up (region 1). -/
def SA : SState := init [328, 248] [(.rdi, .ptr 0 0), (.rsp, .ptr 1 240)]
/-- Back from the first `memcpy`, the count `n`. -/
def SB (n : Nat) : SState :=
  (init [328, 248] [(.rbx, .ptr 0 0), (.r14, .ptr 0 24), (.r15, .ptr 1 8), (.rsp, .ptr 1 8)]).withKnownList
    [⟨0, 320, 8, .lit n⟩]
def SC : SState := init [328, 248] [(.rbx, .ptr 0 0), (.r14, .ptr 0 24), (.r15, .ptr 1 8), (.rsp, .ptr 1 8)]
def SD : SState := init [328, 248] [(.rbx, .ptr 0 0), (.rsp, .ptr 1 8)]

sym_walk wA := run code jumps [] 0 SA
def wB (n : Nat) : Option (List Leaf) := run code jumps [] 12 (SB n)
sym_walk wC := run code jumps [] 41 SC
sym_walk wD := run code jumps [] 45 SD

/-- Lane `j` of the permutation's input, count `n`. -/
def inS (n j : Nat) : Sym :=
  if j < 16 then
    (if j / 4 < n then [.load 0 (224 + 24 * (j / 4)) 8, .load 0 (232 + 24 * (j / 4)) 8, .lit 0,
      .load 0 (240 + 24 * (j / 4)) 8].getD (j % 4) (.lit 0) else zS (.reg .mm0) (j % 4))
  else .load 1 (8 + 8 * j) 8

/-- Count `n`'s walk reaches `keccak_f` with the input in the frame. -/
def pOk (n : Nat) : Bool :=
  match wB n with
  | some [lf] => lf.stop == .call kfL 41 && lf.S.reg .rdi == some (.ptr 1 8) && lf.S.reg .rsp == some (.ptr 1 0) &&
      lf.S.reg .rbx == some (.ptr 0 0) && lf.S.reg .r14 == some (.ptr 0 24) && lf.S.reg .r15 == some (.ptr 1 8) &&
      kept3.all (fun q => lf.S.reg q == some (.reg q)) &&
      (List.range 25).all (fun j => loadSym lf.S.mem 1 (8 + 8 * j) 8 == inS n j) &&
      writesWithin lf.S [(1, 0, 136)] && lf.S.regions == [328, 248]
  | _ => false

theorem p_ok : ∀ n < 5, pOk n = true := by decide +kernel

theorem wA_ok : (wA.S0.reg .rdi == some (.ptr 1 8) && wA.S0.reg .rsi == some (.ptr 0 24) &&
    wA.S0.reg .rdx == some (.lit 200) && wA.S0.reg .rsp == some (.ptr 1 0) && wA.S0.reg .rbx == some (.ptr 0 0) &&
    wA.S0.reg .r14 == some (.ptr 0 24) && wA.S0.reg .r15 == some (.ptr 1 8) &&
    kept3.all (fun q => wA.S0.reg q == some (.reg q)) &&
    loadSym wA.S0.mem 1 216 8 == .reg .rbx && loadSym wA.S0.mem 1 224 8 == .reg .r14 &&
    loadSym wA.S0.mem 1 232 8 == .reg .r15 && loadSym wA.S0.mem 1 240 8 == .load 1 240 8 &&
    writesWithin wA.S0 [(1, 0, 8), (1, 216, 240)] && wA.S0.regions == [328, 248]) = true := by decide +kernel

theorem wC_ok : (wC.S0.reg .rdi == some (.ptr 0 24) && wC.S0.reg .rsi == some (.ptr 1 8) &&
    wC.S0.reg .rdx == some (.lit 200) && wC.S0.reg .rsp == some (.ptr 1 0) && wC.S0.reg .rbx == some (.ptr 0 0) &&
    kept3.all (fun q => wC.S0.reg q == some (.reg q)) && writesWithin wC.S0 [(1, 0, 8)] &&
    wC.S0.regions == [328, 248]) = true := by decide +kernel

theorem wD_ok : (wD.S0.reg .rsp == some (.ptr 1 248) && wD.S0.reg .rbx == some (.load 1 216 8) &&
    wD.S0.reg .r14 == some (.load 1 224 8) && wD.S0.reg .r15 == some (.load 1 232 8) &&
    kept3.all (fun q => wD.S0.reg q == some (.reg q)) && loadSym wD.S0.mem 0 320 8 == .lit 0 &&
    (List.range 25).all (fun j => loadSym wD.S0.mem 0 (24 + 8 * j) 8 == .load 0 (24 + 8 * j) 8) &&
    writesWithin wD.S0 [(0, 320, 328)] && wD.S0.regions == [328, 248]) = true := by decide +kernel

def selfOf (m : MachineData) : BitVec 64 := m.regs.get64 .rdi
def F (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 920
def Fr (m : MachineData) : BitVec 64 := F m + BitVec.ofNat 64 680
/-- The pending count. -/
def nOf (m : MachineData) : Nat := (word m.dmem (selfOf m + BitVec.ofNat 64 320)).toNat
/-- Word `o` of pending scalar `i`. -/
def pend (m : MachineData) (i o : Nat) : BitVec 64 := word m.dmem (selfOf m + BitVec.ofNat 64 (224 + 24 * i + o))

/-- Lane `j` of the permutation's input. -/
def inW (m : MachineData) (j : Nat) : BitVec 64 :=
  if j < 16 then (if j / 4 < nOf m then [pend m (j / 4) 0, pend m (j / 4) 8, 0, pend m (j / 4) 16].getD (j % 4) 0
    else 0)
  else word m.dmem (selfOf m + BitVec.ofNat 64 (24 + 8 * j))

def inp (m : MachineData) : KeccakState := Vector.ofFn fun j => UInt64.ofBitVec (inW m j.val)

/-- The permutation's input reads only `self`'s state, pending scalars and count. -/
theorem inp_congr {m m' : MachineData} (hs : selfOf m' = selfOf m)
    (hw : ∀ o, 24 ≤ o → o + 8 ≤ 328 → word m'.dmem (selfOf m + BitVec.ofNat 64 o) = word m.dmem (selfOf m + BitVec.ofNat 64 o))
    (hn : nOf m ≤ 4) : inp m' = inp m := by
  have hn' : nOf m' = nOf m := by unfold nOf; rw [hs, hw 320 (by decide) (by decide)]
  unfold inp
  refine congrArg Vector.ofFn (funext fun j => congrArg UInt64.ofBitVec ?_)
  have hj := j.isLt
  unfold inW
  rw [hn']
  by_cases h1 : j.val < 16
  · by_cases h2 : j.val / 4 < nOf m
    · simp only [h1, h2, ↓reduceIte]
      unfold pend
      rw [hs, hw _ (by omega) (by omega), hw _ (by omega) (by omega), hw _ (by omega) (by omega)]
    · simp only [h1, h2, ↓reduceIte]
  · simp only [h1, ↓reduceIte]
    rw [hs, hw _ (by omega) (by omega)]

section
variable [XHostV]

/-- The precondition: at most four scalars pending; `self` and the stack data memory, apart, not wrapping; the
stack aligned and DF clear, as at a call; `keccak_f`'s tables, apart from the stack. -/
structure Pre (m : MachineData) : Prop where
  n4 : nOf m ≤ 4
  sMap : Mapped m.dmem (selfOf m) 328
  sNw : NoWrap (selfOf m) 328
  sp : 920 ≤ (rspOf m).toNat
  fMap : Mapped m.dmem (F m) 928
  fNw : NoWrap (F m) 928
  al : (rspOf m).toNat % 16 = 8
  df : m.df = false
  sF : Apart (selfOf m) 328 (F m) 928
  rcAt : BytesAt m.dmem (tbl rcL) rcBytes
  rcNw : NoWrap (tbl rcL) 192
  rcLo : (tbl rcL).toNat < 2 ^ 32
  rcF : Apart (tbl rcL) 192 (F m) 928
  rhoAt : BytesAt m.dmem (tbl rhoL) rhoBytes
  rhoNw : NoWrap (tbl rhoL) 100
  rhoF : Apart (tbl rhoL) 100 (F m) 928
  piAt : BytesAt m.dmem (tbl piL) piBytes
  piNw : NoWrap (tbl piL) 200
  piF : Apart (tbl piL) 200 (F m) 928
  rhoPi : Apart (tbl rhoL) 100 (tbl piL) 200

/-- The postcondition: the state Keccak-f[1600] of the old state with the rate zeroed and the pending scalars written
there; the count zero; every other byte as it was but `self` and the stack; the callee-saved registers kept. -/
def Post (m m' : MachineData) : Prop :=
  (∀ j < 25, word m'.dmem (selfOf m + BitVec.ofNat 64 (24 + 8 * j)) = (lane (keccakF1600 (inp m)) j).toBitVec) ∧
    word m'.dmem (selfOf m + BitVec.ofNat 64 320) = 0 ∧
    SameOutside m.dmem m'.dmem (fun p => InRange (selfOf m + BitVec.ofNat 64 24) 200 p ∨
      InRange (selfOf m + BitVec.ofNat 64 320) 8 p ∨ InRange (F m) 920 p) ∧ Saved m m'

theorem spec {k : Nat} (hp : Placed code k) (hkf : Spec (Labels.label kfL) KeccakF.Pre KeccakF.Post)
    (hmc : Spec (Labels.label "memcpy") Memcpy.Pre Memcpy.Post) : Spec (Host.addrOf k) Pre Post := by
  intro m hpre
  have s0 := hpre.sNw
  have f0 := hpre.fNw
  have r0 := hpre.rcNw
  have rh0 := hpre.rhoNw
  have pi0 := hpre.piNw
  have sF := hpre.sF
  have rF := hpre.rcF
  have rhF := hpre.rhoF
  have piF := hpre.piF
  have hsp := hpre.sp
  have hal := hpre.al
  have hn := hpre.n4
  unfold NoWrap at s0 f0 r0 rh0 pi0
  unfold Apart at sF rF rhF piF
  have hF : (F m).toNat = (rspOf m).toNat - 920 := by
    unfold F
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp; omega)]
    simp
  have hFr : (Fr m).toNat = (F m).toNat + 680 := by unfold Fr; rw [toNat_add_ofNat _ _ (by omega)]
  have hR : Fr m + BitVec.ofNat 64 240 = rspOf m := by
    unfold Fr
    rw [← add_ofNat_add]
    exact BitVec.sub_add_cancel _ _
  have hFr8 : Fr m + BitVec.ofNat 64 8 = F m + BitVec.ofNat 64 688 := by unfold Fr; rw [← add_ofNat_add]
  have hmFr : Mapped m.dmem (Fr m) 248 := hpre.fMap.shift (by omega)
  have hnFr : NoWrap (Fr m) 248 := hpre.fNw.shift (by omega) (by omega)
  have hn920 : NoWrap (F m) 920 := hpre.fNw.mono (by omega)
  have hsFr : Apart (selfOf m) 328 (Fr m) 248 := by unfold Apart; omega
  let EA := Env.ofMachine m [(selfOf m, 328), (Fr m, 248)] (fun _ => 0) (Host.addrOf (k + 12)).toBitVec
  have hwf : EA.WF := Env.wf_of ⟨⟨hpre.sMap, hpre.sNw⟩, ⟨hmFr, hnFr⟩, trivial⟩ (by simp [EA, hsFr])
  have hm : Match EA SA m :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm,
      hR.symm.trans (eval_ptr rfl 240).symm, trivial⟩ trivial trivial trivial
  have hokA := wA_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hokA
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hdiA, hsiA⟩, hdxA⟩, hspA⟩, hbxA⟩, h14A⟩, h15A⟩, hk3A⟩, hs216⟩, hs224⟩, hs232⟩, hs240⟩, hwwA⟩,
    hrA⟩ := hokA
  refine walk_then hp wA hwf (by walk_ret) rfl hm ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  have hk1 : Kept m.dmem st1.data.dmem := hm1.kept hwf
  have hw1 : ∀ o, o + 8 ≤ 248 → word st1.data.dmem (Fr m + BitVec.ofNat 64 o) = (loadSym wA.S0.mem 1 o 8).eval EA :=
    fun o ho => hm1.word hwf (r := 1) (by rw [hrA]; rfl) rfl ho
  have hf1 : SameOutside m.dmem st1.data.dmem (InRange (Fr m + BitVec.ofNat 64 0) (240 - 0)) :=
    hm1.sameOutside_range hwf hwwA (r := 1) (sz := 248) (lo := 0) (hi := 240) rfl (hnFr.mono (by omega)) (by decide)
  simp only [BitVec.add_zero, Nat.sub_zero] at hf1
  have hsp1 : rspOf st1.data = Fr m := (hm1.regs .rsp _ hspA).trans ((eval_ptr rfl 0).trans (BitVec.add_zero _))
  have hd1 : Memcpy.dst st1.data = Fr m + BitVec.ofNat 64 8 := (hm1.regs .rdi _ hdiA).trans (eval_ptr rfl 8)
  have hs1 : Memcpy.src st1.data = selfOf m + BitVec.ofNat 64 24 := (hm1.regs .rsi _ hsiA).trans (eval_ptr rfl 24)
  have hn1 : Memcpy.len st1.data = 200 := by
    unfold Memcpy.len reg
    rw [hm1.regs .rdx _ hdxA]
    rfl
  have hz1 : Memcpy.zone st1.data = F m + BitVec.ofNat 64 640 := by
    unfold Memcpy.zone
    rw [hsp1]
    unfold Fr
    rw [show BitVec.ofNat 64 680 = BitVec.ofNat 64 640 + BitVec.ofNat 64 40 from rfl, ← BitVec.add_assoc,
      BitVec.add_sub_cancel]
  have hpreM1 : Memcpy.Pre st1.data := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> try simp only [hd1, hs1, hn1, hz1]
    · exact (hmFr.shift (by omega)).of_kept hk1
    · exact hnFr.shift (by omega) (by omega)
    · exact (hpre.sMap.shift (by omega)).of_kept hk1
    · exact hpre.sNw.shift (by omega) (by omega)
    · unfold Apart; rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]; omega
    · exact (hpre.fMap.shift (by omega)).of_kept hk1
    · exact hpre.fNw.shift (by omega) (by omega)
    · unfold Apart; rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]; omega
    · unfold Apart; rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]; omega
    · rw [hsp1]; omega
    · exact hm1.df.trans hpre.df
  refine call_leaf hpc1 hmc hpreM1 fun st2 hpc2 hsp2 hQ => ?_
  obtain ⟨hbytes1, _, hf2, hsv2⟩ := hQ
  simp only [hd1, hs1, hn1, hz1] at hbytes1 hf2
  have hk2 : Kept m.dmem st2.data.dmem := hk1.trans hsv2.2.1
  have hcopy1 : ∀ j < 25, word st2.data.dmem (Fr m + BitVec.ofNat 64 (8 + 8 * j)) =
      word m.dmem (selfOf m + BitVec.ofNat 64 (24 + 8 * j)) := by
    intro j hj
    rw [add_ofNat_add (Fr m), add_ofNat_add (selfOf m),
      word_of_bytesOf hbytes1 ((hpre.sMap.shift (by omega)).of_kept hk1) ((hmFr.shift (by omega)).of_kept hk2)
        (by omega)]
    exact hf1.word fun i hi => by range_omega
  have hself2 : ∀ o, o + 8 ≤ 328 →
      word st2.data.dmem (selfOf m + BitVec.ofNat 64 o) = word m.dmem (selfOf m + BitVec.ofNat 64 o) := by
    intro o ho
    rw [hf2.word fun i hi => by range_omega, hf1.word fun i hi => by range_omega]
  have hsp2' : rspOf st2.data = Fr m + BitVec.ofNat 64 8 := hsp2.trans (by rw [hsp1])
  have hbx2 : st2.data.regs.get64 .rbx = selfOf m :=
    (hsv2.1 .rbx rfl).trans ((hm1.regs .rbx _ hbxA).trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)))
  have h142 : st2.data.regs.get64 .r14 = selfOf m + BitVec.ofNat 64 24 :=
    (hsv2.1 .r14 rfl).trans ((hm1.regs .r14 _ h14A).trans (eval_ptr rfl 24))
  have h152 : st2.data.regs.get64 .r15 = Fr m + BitVec.ofNat 64 8 :=
    (hsv2.1 .r15 rfl).trans ((hm1.regs .r15 _ h15A).trans (eval_ptr rfl 8))
  have hok := p_ok (nOf m) (by omega)
  unfold pOk at hok
  split at hok
  next lf hlf =>
    simp only [Bool.and_eq_true, beq_iff_eq] at hok
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hstop, hdiB⟩, hspB⟩, hbxB⟩, h14B⟩, h15B⟩, hk3B⟩, hinB⟩, hwwB⟩, hrB⟩ := hok
    let EB := Env.ofMachine st2.data [(selfOf m, 328), (Fr m, 248)] (fun _ => 0) (Host.addrOf (k + 41)).toBitVec
    have hwf2 : EB.WF := Env.wf_of ⟨⟨hpre.sMap.of_kept hk2, hpre.sNw⟩, ⟨hmFr.of_kept hk2, hnFr⟩, trivial⟩
      (by simp [EB, hsFr])
    have hm2 : Match EB (SB (nOf m)) st2.data := by
      have h0 : Match EB (init [328, 248] [(.rbx, .ptr 0 0), (.r14, .ptr 0 24), (.r15, .ptr 1 8), (.rsp, .ptr 1 8)])
          st2.data :=
        match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hbx2.trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm,
          h142.trans (eval_ptr rfl 24).symm, h152.trans (eval_ptr rfl 8).symm, hsp2'.trans (eval_ptr rfl 8).symm,
          trivial⟩ trivial trivial trivial
      refine h0.withKnownWords fun w hw => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      subst hw
      refine ⟨rfl, selfOf m, 328, rfl, (hpre.sMap.shift (o := 320) (n' := 8) (by omega)).of_kept hk2, ?_⟩
      show word st2.data.dmem (selfOf m + BitVec.ofNat 64 320) = BitVec.ofNat 64 (nOf m)
      rw [hself2 320 (by omega)]
      apply BitVec.eq_of_toNat_eq
      simp [nOf]
    refine walk_then hp hlf hwf2 ⟨show Stop.RetOk EB k lf.stop by rw [hstop]; rfl, trivial⟩ hpc2 hm2 ⟨fun st3 ⟨hm3, _, hpc3⟩ => ?_, trivial⟩
    rw [hstop] at hpc3
    have hk3 : Kept m.dmem st3.data.dmem := hk2.trans (hm3.kept hwf2)
    have hw3 : ∀ o, o + 8 ≤ 248 → word st3.data.dmem (Fr m + BitVec.ofNat 64 o) = (loadSym lf.S.mem 1 o 8).eval EB :=
      fun o ho => hm3.word hwf2 (r := 1) (by rw [hrB]; rfl) rfl ho
    have hf3 : SameOutside st2.data.dmem st3.data.dmem (InRange (Fr m + BitVec.ofNat 64 0) (136 - 0)) :=
      hm3.sameOutside_range hwf2 hwwB (r := 1) (sz := 248) (lo := 0) (hi := 136) rfl (hnFr.mono (by omega))
        (by decide)
    simp only [BitVec.add_zero, Nat.sub_zero] at hf3
    have hL2 : ∀ o, o + 8 ≤ 328 → (Sym.load 0 o 8).eval EB = word st2.data.dmem (selfOf m + BitVec.ofNat 64 o) :=
      fun o ho => load_eq (r := 0) rfl (hpre.sMap.of_kept hk2) ho
    have hL2' : ∀ o, o + 8 ≤ 248 → (Sym.load 1 o 8).eval EB = word st2.data.dmem (Fr m + BitVec.ofNat 64 o) :=
      fun o ho => load_eq (r := 1) rfl (hmFr.of_kept hk2) ho
    have hin3 : ∀ j < 25, word st3.data.dmem (Fr m + BitVec.ofNat 64 (8 + 8 * j)) = inW m j := by
      intro j hj
      rw [hw3 _ (by omega), beq_iff_eq.mp (List.all_eq_true.mp hinB j (List.mem_range.mpr hj))]
      unfold inS inW
      rcases Nat.lt_or_ge j 16 with h1 | h1
      · simp only [h1, ↓reduceIte]
        rcases Nat.lt_or_ge (j / 4) (nOf m) with h2 | h2
        · simp only [h2, ↓reduceIte]
          unfold pend
          rcases (show j % 4 = 0 ∨ j % 4 = 1 ∨ j % 4 = 2 ∨ j % 4 = 3 by omega) with h3 | h3 | h3 | h3 <;>
            simp only [h3, List.getD_cons_zero, List.getD_cons_succ]
          · rw [hL2 _ (by omega), hself2 _ (by omega)]
            rfl
          · rw [hL2 _ (by omega), hself2 _ (by omega), show 224 + 24 * (j / 4) + 8 = 232 + 24 * (j / 4) by omega]
          · rfl
          · rw [hL2 _ (by omega), hself2 _ (by omega), show 224 + 24 * (j / 4) + 16 = 240 + 24 * (j / 4) by omega]
        · simp only [show ¬j / 4 < nOf m by omega, ↓reduceIte]
          exact zS_eval _ _ _
      · simp only [show ¬j < 16 by omega, ↓reduceIte]
        rw [hL2' _ (by omega), hcopy1 j hj]
    have hlan3 : lanesAt st3.data.dmem (Fr m + BitVec.ofNat 64 8) = inp m := by
      unfold lanesAt inp
      exact congrArg Vector.ofFn (funext fun j => congrArg UInt64.ofBitVec (by
        rw [← add_ofNat_add]
        exact hin3 j.val j.isLt))
    have hsp3 : rspOf st3.data = Fr m := (hm3.regs .rsp _ hspB).trans ((eval_ptr rfl 0).trans (BitVec.add_zero _))
    have ha3 : KeccakF.a st3.data = Fr m + BitVec.ofNat 64 8 := (hm3.regs .rdi _ hdiB).trans (eval_ptr rfl 8)
    have hG3 : KeccakF.G st3.data = F m := by
      unfold KeccakF.G
      rw [hsp3]
      unfold Fr
      exact BitVec.add_sub_cancel _ _
    have hf13 := hf1.trans (hf2.trans hf3)
    have hpreK : KeccakF.Pre st3.data := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hpre.rcNw, hpre.rcLo, ?_, ?_, hpre.rhoNw, ?_, ?_, ?_, hpre.piNw, ?_,
        ?_, hpre.rhoPi⟩ <;> try simp only [ha3, hG3]
      · exact (hmFr.shift (by omega)).of_kept hk3
      · exact hnFr.shift (by omega) (by omega)
      · rw [hsp3]; omega
      · rw [hsp3]; omega
      · exact hm3.df.trans (hsv2.2.2.trans (hm1.df.trans hpre.df))
      · exact (hpre.fMap.mono (by omega)).of_kept hk3
      · exact hpre.fNw.mono (by omega)
      · unfold Apart; rw [toNat_add_ofNat _ _ (by omega)]; omega
      · exact hpre.rcAt.of_sameOutside hf13 fun i hi => by rw [rcBytes_length] at hi; range_omega
      · unfold Apart; omega
      · exact hpre.rhoAt.of_sameOutside hf13 fun i hi => by rw [rhoBytes_length] at hi; range_omega
      · unfold Apart; rw [toNat_add_ofNat _ _ (by omega)]; omega
      · unfold Apart; omega
      · exact hpre.piAt.of_sameOutside hf13 fun i hi => by rw [piBytes_length] at hi; range_omega
      · unfold Apart; rw [toNat_add_ofNat _ _ (by omega)]; omega
      · unfold Apart; omega
    refine call_leaf hpc3 hkf hpreK fun st4 hpc4 hsp4 hQ => ?_
    obtain ⟨hout, hf4, hsv4⟩ := hQ
    simp only [ha3, hG3] at hf4
    simp only [KeccakF.A, ha3, hlan3] at hout
    have hk4 : Kept m.dmem st4.data.dmem := hk3.trans hsv4.2.1
    have hsp4' : rspOf st4.data = Fr m + BitVec.ofNat 64 8 := hsp4.trans (by rw [hsp3])
    have hbx4 : st4.data.regs.get64 .rbx = selfOf m :=
      (hsv4.1 .rbx rfl).trans ((hm3.regs .rbx _ hbxB).trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)))
    have h144 : st4.data.regs.get64 .r14 = selfOf m + BitVec.ofNat 64 24 :=
      (hsv4.1 .r14 rfl).trans ((hm3.regs .r14 _ h14B).trans (eval_ptr rfl 24))
    have h154 : st4.data.regs.get64 .r15 = Fr m + BitVec.ofNat 64 8 :=
      (hsv4.1 .r15 rfl).trans ((hm3.regs .r15 _ h15B).trans (eval_ptr rfl 8))
    let EC := Env.ofMachine st4.data [(selfOf m, 328), (Fr m, 248)] (fun _ => 0) (Host.addrOf (k + 45)).toBitVec
    have hwf4 : EC.WF := Env.wf_of ⟨⟨hpre.sMap.of_kept hk4, hpre.sNw⟩, ⟨hmFr.of_kept hk4, hnFr⟩, trivial⟩
      (by simp [EC, hsFr])
    have hm4 : Match EC SC st4.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hbx4.trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm,
        h144.trans (eval_ptr rfl 24).symm, h154.trans (eval_ptr rfl 8).symm, hsp4'.trans (eval_ptr rfl 8).symm,
        trivial⟩ trivial trivial trivial
    have hokC := wC_ok
    simp only [Bool.and_eq_true, beq_iff_eq] at hokC
    obtain ⟨⟨⟨⟨⟨⟨⟨hdiC, hsiC⟩, hdxC⟩, hspC⟩, hbxC⟩, hk3C⟩, hwwC⟩, hrC⟩ := hokC
    refine walk_then hp wC hwf4 (by walk_ret) hpc4 hm4 ⟨fun st5 ⟨hm5, _, hpc5⟩ => ?_, trivial⟩
    have hk5 : Kept m.dmem st5.data.dmem := hk4.trans (hm5.kept hwf4)
    have hf5 : SameOutside st4.data.dmem st5.data.dmem (InRange (Fr m + BitVec.ofNat 64 0) (8 - 0)) :=
      hm5.sameOutside_range hwf4 hwwC (r := 1) (sz := 248) (lo := 0) (hi := 8) rfl (hnFr.mono (by omega)) (by decide)
    simp only [BitVec.add_zero, Nat.sub_zero] at hf5
    have hsp5 : rspOf st5.data = Fr m := (hm5.regs .rsp _ hspC).trans ((eval_ptr rfl 0).trans (BitVec.add_zero _))
    have hd5 : Memcpy.dst st5.data = selfOf m + BitVec.ofNat 64 24 := (hm5.regs .rdi _ hdiC).trans (eval_ptr rfl 24)
    have hs5 : Memcpy.src st5.data = Fr m + BitVec.ofNat 64 8 := (hm5.regs .rsi _ hsiC).trans (eval_ptr rfl 8)
    have hn5 : Memcpy.len st5.data = 200 := by
      unfold Memcpy.len reg
      rw [hm5.regs .rdx _ hdxC]
      rfl
    have hz5 : Memcpy.zone st5.data = F m + BitVec.ofNat 64 640 := by
      unfold Memcpy.zone
      rw [hsp5]
      unfold Fr
      rw [show BitVec.ofNat 64 680 = BitVec.ofNat 64 640 + BitVec.ofNat 64 40 from rfl, ← BitVec.add_assoc,
        BitVec.add_sub_cancel]
    have hpreM2 : Memcpy.Pre st5.data := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> try simp only [hd5, hs5, hn5, hz5]
      · exact (hpre.sMap.shift (by omega)).of_kept hk5
      · exact hpre.sNw.shift (by omega) (by omega)
      · exact (hmFr.shift (by omega)).of_kept hk5
      · exact hnFr.shift (by omega) (by omega)
      · unfold Apart; rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]; omega
      · exact (hpre.fMap.shift (by omega)).of_kept hk5
      · exact hpre.fNw.shift (by omega) (by omega)
      · unfold Apart; rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]; omega
      · unfold Apart; rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]; omega
      · rw [hsp5]; omega
      · exact hm5.df.trans (hsv4.2.2.trans (hm3.df.trans (hsv2.2.2.trans (hm1.df.trans hpre.df))))
    refine call_leaf hpc5 hmc hpreM2 fun st6 hpc6 hsp6 hQ => ?_
    obtain ⟨hbytes2, _, hf6, hsv6⟩ := hQ
    simp only [hd5, hs5, hn5, hz5] at hbytes2 hf6
    have hk6 : Kept m.dmem st6.data.dmem := hk5.trans hsv6.2.1
    have hcopy2 : ∀ j < 25, word st6.data.dmem (selfOf m + BitVec.ofNat 64 (24 + 8 * j)) =
        word st5.data.dmem (Fr m + BitVec.ofNat 64 (8 + 8 * j)) := by
      intro j hj
      rw [add_ofNat_add (selfOf m), add_ofNat_add (Fr m)]
      exact word_of_bytesOf hbytes2 ((hmFr.shift (by omega)).of_kept hk5) ((hpre.sMap.shift (by omega)).of_kept hk6)
        (by omega)
    have hlane : ∀ j < 25, word st5.data.dmem (Fr m + BitVec.ofNat 64 (8 + 8 * j)) =
        (lane (keccakF1600 (inp m)) j).toBitVec := fun j hj => by
      rw [hf5.word fun i hi => by range_omega, add_ofNat_add]
      exact hout j hj
    have hslot : ∀ o, 208 ≤ o → o + 8 ≤ 248 →
        word st6.data.dmem (Fr m + BitVec.ofNat 64 o) = word st1.data.dmem (Fr m + BitVec.ofNat 64 o) := by
      intro o h1 h2
      rw [hf6.word fun i hi => by range_omega, hf5.word fun i hi => by range_omega,
        hf4.word fun i hi => by range_omega, hf3.word fun i hi => by range_omega, hf2.word fun i hi => by range_omega]
    have hsp6' : rspOf st6.data = Fr m + BitVec.ofNat 64 8 := hsp6.trans (by rw [hsp5])
    have hbx6 : st6.data.regs.get64 .rbx = selfOf m :=
      (hsv6.1 .rbx rfl).trans ((hm5.regs .rbx _ hbxC).trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)))
    let ED := Env.ofMachine st6.data [(selfOf m, 328), (Fr m, 248)] (fun _ => 0) 0
    have hwf6 : ED.WF := Env.wf_of ⟨⟨hpre.sMap.of_kept hk6, hpre.sNw⟩, ⟨hmFr.of_kept hk6, hnFr⟩, trivial⟩
      (by simp [ED, hsFr])
    have hm6 : Match ED SD st6.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hbx6.trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm,
        hsp6'.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
    have hokD := wD_ok
    simp only [Bool.and_eq_true, beq_iff_eq] at hokD
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨hspD, hbxD⟩, h14D⟩, h15D⟩, hk3D⟩, hz320⟩, hkeepD⟩, hwwD⟩, hrD⟩ := hokD
    refine walk_then hp wD hwf6 (by walk_ret) hpc6 hm6 ⟨fun st7 ⟨hm7, _, hpc7⟩ => .done _ ?_, trivial⟩
    have hw7 : ∀ o, o + 8 ≤ 328 →
        word st7.data.dmem (selfOf m + BitVec.ofNat 64 o) = (loadSym wD.S0.mem 0 o 8).eval ED :=
      fun o ho => hm7.word hwf6 (r := 0) (by rw [hrD]; rfl) rfl ho
    have hL6 : ∀ o, o + 8 ≤ 328 → (Sym.load 0 o 8).eval ED = word st6.data.dmem (selfOf m + BitVec.ofNat 64 o) :=
      fun o ho => load_eq (r := 0) rfl (hpre.sMap.of_kept hk6) ho
    have hL6' : ∀ o, o + 8 ≤ 248 → (Sym.load 1 o 8).eval ED = word st6.data.dmem (Fr m + BitVec.ofNat 64 o) :=
      fun o ho => load_eq (r := 1) rfl (hmFr.of_kept hk6) ho
    have hf7 : SameOutside st6.data.dmem st7.data.dmem (InRange (selfOf m + BitVec.ofNat 64 320) (328 - 320)) :=
      hm7.sameOutside_range hwf6 hwwD (r := 0) (sz := 328) (lo := 320) (hi := 328) rfl hpre.sNw (by decide)
    have hret : word st6.data.dmem (Fr m + BitVec.ofNat 64 240) = word m.dmem (rspOf m) := by
      rw [hslot 240 (by omega) (by omega), hw1 240 (by omega), hs240, ← hR]
      exact load_eq (r := 1) rfl hmFr (by decide)
    have hpc7' : st7.pc = Int64.ofBitVec ((Sym.load 1 240 8).eval ED) := hpc7
    refine ⟨by rw [hpc7', hL6' 240 (by decide), hret]; rfl, (hm7.regs .rsp _ hspD).trans ((eval_ptr rfl 248).trans
      (by rw [← hR, ← add_ofNat_add])), fun j hj => ?_, ?_, ?_, ?_⟩
    · rw [hw7 _ (by omega), beq_iff_eq.mp (List.all_eq_true.mp hkeepD j (List.mem_range.mpr hj)), hL6 _ (by omega),
        hcopy2 j hj, hlane j hj]
    · rw [hw7 320 (by decide), hz320]
      rfl
    · refine (hf1.trans (hf2.trans (hf3.trans (hf4.trans (hf5.trans (hf6.trans hf7)))))).mono fun p h => ?_
      rcases h with h | (h | h) | h | (h | h) | h | (h | h) | h
      · exact .inr (.inr ((show InRange (F m + BitVec.ofNat 64 680) 240 p from h).widen (by omega) hn920 (by omega)))
      · rw [hFr8] at h
        exact .inr (.inr (h.widen (by omega) hn920 (by omega)))
      · exact .inr (.inr (h.widen (by omega) hn920 (by omega)))
      · exact .inr (.inr ((show InRange (F m + BitVec.ofNat 64 680) 136 p from h).widen (by omega) hn920 (by omega)))
      · rw [hFr8] at h
        exact .inr (.inr (h.widen (by omega) hn920 (by omega)))
      · exact .inr (.inr (h.mono (by omega)))
      · exact .inr (.inr ((show InRange (F m + BitVec.ofNat 64 680) 8 p from h).widen (by omega) hn920 (by omega)))
      · exact .inl h
      · exact .inr (.inr (h.widen (by omega) hn920 (by omega)))
      · exact .inr (.inl h)
    · refine ⟨fun r hr => ?_, hk6.trans (hm7.kept hwf6), hm7.df.trans (hsv6.2.2.trans (hm5.df.trans
        (hsv4.2.2.trans (hm3.df.trans (hsv2.2.2.trans hm1.df)))))⟩
      have hcases : r = .rbx ∨ r = .r14 ∨ r = .r15 ∨ r ∈ kept3 := by cases r <;> simp_all [calleeSaved, kept3]
      rcases hcases with rfl | rfl | rfl | hmem
      · rw [hm7.regs .rbx _ hbxD, hL6' 216 (by decide), hslot 216 (by omega) (by omega), hw1 216 (by omega), hs216]
        rfl
      · rw [hm7.regs .r14 _ h14D, hL6' 224 (by decide), hslot 224 (by omega) (by omega), hw1 224 (by omega), hs224]
        rfl
      · rw [hm7.regs .r15 _ h15D, hL6' 232 (by decide), hslot 232 (by omega) (by omega), hw1 232 (by omega), hs232]
        rfl
      · have hA := beq_iff_eq.mp (List.all_eq_true.mp hk3A r hmem)
        have hB := beq_iff_eq.mp (List.all_eq_true.mp hk3B r hmem)
        have hC := beq_iff_eq.mp (List.all_eq_true.mp hk3C r hmem)
        have hD := beq_iff_eq.mp (List.all_eq_true.mp hk3D r hmem)
        exact (hm7.regs r _ hD).trans ((hsv6.1 r hr).trans ((hm5.regs r _ hC).trans ((hsv4.1 r hr).trans
          ((hm3.regs r _ hB).trans ((hsv2.1 r hr).trans (hm1.regs r _ hA))))))
  next => exact absurd hok Bool.false_ne_true

end

end

end X86.Pilot.Duplex
