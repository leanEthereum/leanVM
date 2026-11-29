module

public import X86.Pilot.KeccakF
public import X86.Pilot.Memcpy
public import X86.Code.F.New_5
public meta import X86.Code.F.New_5
public meta import X86.Sym

/-!
# Pilot: `Sponge::new`, two calls between three walks

`Sponge::new(iv, public_input)` (`crates/verifier/src/transcript.rs`): the zero state with the IV's and the public
input's words as its first eight lanes, `verifier::hash::keccak_f` on it, `memcpy` of it into the sponge, the pending
scalars, their count and the held challenge zeroed. The output at RDI (the state at 24, the pending scalars at 224, the
count at 320), the IV at RSI, the public input at RDX; the state built in a frame of 208 bytes below three pushes.
`keccak_f`'s contract (`X86.Pilot.KeccakF`) and `memcpy`'s (`X86.Pilot.Memcpy`, its bytes read back as words by
`word_of_bytesOf`) apply at the calls.
-/

namespace X86.Pilot.SpongeNew

open X86.Sym X86.Model.Keccak X86.Code.F.New_5
open X86.Pilot.KeccakF (rcL rhoL piL rcBytes rhoBytes piBytes rcBytes_length rhoBytes_length piBytes_length tbl
  lanesAt)

@[expose] public section

/-- The IV (region 0), the public input (region 1), the frame from the call's return address up (region 2). -/
def SA : SState := init [32, 32, 248] [(.rsi, .ptr 0 0), (.rdx, .ptr 1 0), (.rsp, .ptr 2 240)]
/-- Back from `keccak_f`: the output (region 0), the frame (region 1). -/
def SB : SState := init [328, 248] [(.r14, .ptr 0 0), (.rbx, .ptr 1 8), (.rsp, .ptr 1 8)]
/-- Back from `memcpy`. -/
def SC : SState := init [328, 248] [(.r14, .ptr 0 0), (.rsp, .ptr 1 8)]

sym_walk wA := run code jumps [] 0 SA
sym_walk wB := run code jumps [] 21 SB
sym_walk wC := run code jumps [] 30 SC

def kfL : Label := "_RNvNtCskJOmfFTGJj7_8verifier4hash8keccak_f"

/-- A lane of a `vxorps` of a value with itself. -/
def zS (v : VSym) (k : Nat) : Sym := .vlane (.un .low .W256 (.bin .xor .W128 v v)) k

/-- The public input as the vector `vxorps` reads. -/
def piV : VSym := .lanes4 (.load 1 0 8) (.load 1 8 8) (.load 1 16 8) (.load 1 24 8)

/-- Lane `j` of the state the first walk builds. -/
def initS (j : Nat) : Sym :=
  if j < 4 then .load 0 (8 * j) 8 else if j < 8 then .load 1 (8 * (j - 4)) 8 else if j < 24 then zS piV (j % 4)
  else .lit 0

theorem zS_eval [Labels] (E : Env) (v : VSym) (k : Nat) : (zS v k).eval E = 0 := by
  simp only [zS, Sym.eval, VSym.eval, VBin.apply, VUn.apply, BitVec.xor_self, vext, vlow]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.take]

def kept3 : List Reg64 := [.rbp, .r12, .r13]

theorem wA_ok : (wA.S0.reg .rdi == some (.ptr 2 8) && wA.S0.reg .rsp == some (.ptr 2 0) &&
    wA.S0.reg .rbx == some (.ptr 2 8) && wA.S0.reg .r14 == some (.reg .rdi) && wA.S0.reg .r15 == some (.lit 0) &&
    kept3.all (fun q => wA.S0.reg q == some (.reg q)) &&
    (List.range 25).all (fun j => loadSym wA.S0.mem 2 (8 + 8 * j) 8 == initS j) &&
    loadSym wA.S0.mem 2 216 8 == .reg .rbx && loadSym wA.S0.mem 2 224 8 == .reg .r14 &&
    loadSym wA.S0.mem 2 232 8 == .reg .r15 && loadSym wA.S0.mem 2 240 8 == .load 2 240 8 &&
    writesWithin wA.S0 [(2, 0, 240)] && wA.S0.regions == [32, 32, 248]) = true := by decide +kernel

theorem wB_ok : (wB.S0.reg .rdi == some (.ptr 0 24) && wB.S0.reg .rsi == some (.ptr 1 8) &&
    wB.S0.reg .rdx == some (.lit 200) && wB.S0.reg .rsp == some (.ptr 1 0) && wB.S0.reg .r14 == some (.ptr 0 0) &&
    wB.S0.reg .r15 == some (.reg .r15) && kept3.all (fun q => wB.S0.reg q == some (.reg q)) &&
    (List.range 12).all (fun j => loadSym wB.S0.mem 0 (224 + 8 * j) 8 == zS (.reg .mm0) (j % 4)) &&
    writesWithin wB.S0 [(0, 224, 320), (1, 0, 8)] && wB.S0.regions == [328, 248]) = true := by decide +kernel

theorem wC_ok : (wC.S0.reg .rsp == some (.ptr 1 248) && wC.S0.reg .rbx == some (.load 1 216 8) &&
    wC.S0.reg .r14 == some (.load 1 224 8) && wC.S0.reg .r15 == some (.load 1 232 8) &&
    kept3.all (fun q => wC.S0.reg q == some (.reg q)) && loadSym wC.S0.mem 0 0 8 == .reg .r15 &&
    loadSym wC.S0.mem 0 320 8 == .reg .r15 &&
    (List.range 37).all (fun j => loadSym wC.S0.mem 0 (24 + 8 * j) 8 == .load 0 (24 + 8 * j) 8) &&
    writesWithin wC.S0 [(0, 0, 8), (0, 320, 328)] && wC.S0.regions == [328, 248]) = true := by decide +kernel

/-- `memcpy`'s bytes as words. -/
theorem word_of_bytesOf {d d' : DataMem} {a a' : BitVec 64} {n : Nat} (h : bytesOf d' a' n = bytesOf d a n)
    (hm : Mapped d a n) (hm' : Mapped d' a' n) {o : Nat} (ho : o + 8 ≤ n) :
    word d' (a' + BitVec.ofNat 64 o) = word d (a + BitVec.ofNat 64 o) := by
  have hget : ∀ i < 8, d.get? (a + BitVec.ofNat 64 o + BitVec.ofNat 64 i) =
      some ((d.get? (a + BitVec.ofNat 64 (o + i))).getD 0) := fun i hi => by
    rw [← add_ofNat_add]
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (hm (o + i) (by omega))
    rw [hy]
    rfl
  have hget' : ∀ i < 8, d'.get? (a' + BitVec.ofNat 64 o + BitVec.ofNat 64 i) =
      some ((d.get? (a + BitVec.ofNat 64 (o + i))).getD 0) := fun i hi => by
    rw [← add_ofNat_add]
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (hm' (o + i) (by omega))
    have hb := congrArg (fun l => l[o + i]?) h
    simp only [bytesOf, List.getElem?_map, List.getElem?_range (show o + i < n by omega), Option.map_some, hy,
      Option.getD_some, Option.some.injEq] at hb
    rw [hy, hb]
  unfold word
  rw [loadInt_of_get? _ _ 8 _ hget, loadInt_of_get? _ _ 8 _ hget']

def outOf (m : MachineData) : BitVec 64 := m.regs.get64 .rdi
def ivOf (m : MachineData) : BitVec 64 := m.regs.get64 .rsi
def puOf (m : MachineData) : BitVec 64 := m.regs.get64 .rdx
/-- The stack the function and its callees use: 920 bytes below the return address. -/
def F (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 920
/-- The frame from the calls' return address up. -/
def Fr (m : MachineData) : BitVec 64 := F m + BitVec.ofNat 64 680

/-- Word `j` of the state before the permutation. -/
def initW (m : MachineData) (j : Nat) : BitVec 64 :=
  if j < 4 then word m.dmem (ivOf m + BitVec.ofNat 64 (8 * j))
  else if j < 8 then word m.dmem (puOf m + BitVec.ofNat 64 (8 * (j - 4))) else 0

def init0 (m : MachineData) : KeccakState := Vector.ofFn fun j => UInt64.ofBitVec (initW m j.val)

section
variable [Host]

/-- The precondition: the output, the inputs and the stack data memory, apart, not wrapping; the stack aligned and
DF clear, as at a call; `keccak_f`'s tables, apart from the stack. -/
structure Pre (m : MachineData) : Prop where
  oMap : Mapped m.dmem (outOf m) 328
  oNw : NoWrap (outOf m) 328
  iMap : Mapped m.dmem (ivOf m) 32
  iNw : NoWrap (ivOf m) 32
  pMap : Mapped m.dmem (puOf m) 32
  pNw : NoWrap (puOf m) 32
  sp : 920 ≤ (rspOf m).toNat
  fMap : Mapped m.dmem (F m) 928
  fNw : NoWrap (F m) 928
  al : (rspOf m).toNat % 16 = 8
  df : m.df = false
  oi : Apart (outOf m) 328 (ivOf m) 32
  op : Apart (outOf m) 328 (puOf m) 32
  ip : Apart (ivOf m) 32 (puOf m) 32
  oF : Apart (outOf m) 328 (F m) 928
  iF : Apart (ivOf m) 32 (F m) 928
  pF : Apart (puOf m) 32 (F m) 928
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

/-- The postcondition: the sponge's state Keccak-f[1600] of the IV and the public input; the pending scalars, their
count and the held challenge's tag zero; every other byte as it was but the output and the stack; the callee-saved
registers kept. -/
def Post (m m' : MachineData) : Prop :=
  (∀ j < 25, word m'.dmem (outOf m + BitVec.ofNat 64 (24 + 8 * j)) = (lane (keccakF1600 (init0 m)) j).toBitVec) ∧
    (∀ j < 13, word m'.dmem (outOf m + BitVec.ofNat 64 (224 + 8 * j)) = 0) ∧ word m'.dmem (outOf m) = 0 ∧
    SameOutside m.dmem m'.dmem (fun p => InRange (outOf m) 328 p ∨ InRange (F m) 920 p) ∧ Saved m m'

theorem spec {k : Nat} (hp : Placed code k) (hkf : Spec (Labels.label kfL) KeccakF.Pre KeccakF.Post)
    (hmc : Spec (Labels.label "memcpy") Memcpy.Pre Memcpy.Post) : Spec (Host.addrOf k) Pre Post := by
  intro m hpre
  have o0 := hpre.oNw
  have i0 := hpre.iNw
  have p0 := hpre.pNw
  have f0 := hpre.fNw
  have r0 := hpre.rcNw
  have rh0 := hpre.rhoNw
  have pi0 := hpre.piNw
  have oF := hpre.oF
  have rF := hpre.rcF
  have rhF := hpre.rhoF
  have piF := hpre.piF
  have hsp := hpre.sp
  have hal := hpre.al
  unfold NoWrap at o0 i0 p0 f0 r0 rh0 pi0
  unfold Apart at oF rF rhF piF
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
  have hiFr : Apart (ivOf m) 32 (Fr m) 248 := by have := hpre.iF; unfold Apart at this ⊢; omega
  have hpFr : Apart (puOf m) 32 (Fr m) 248 := by have := hpre.pF; unfold Apart at this ⊢; omega
  have hoFr : Apart (outOf m) 328 (Fr m) 248 := by unfold Apart; omega
  let EA := Env.ofMachine m [(ivOf m, 32), (puOf m, 32), (Fr m, 248)] (fun _ => 0) (Host.addrOf (k + 21)).toBitVec
  have hwf : EA.WF := Env.wf_of ⟨⟨hpre.iMap, hpre.iNw⟩, ⟨hpre.pMap, hpre.pNw⟩, ⟨hmFr, hnFr⟩, trivial⟩
    (by simp [EA, hpre.ip, hiFr, hpFr])
  have hm : Match EA SA m :=
    match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm,
      ((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm, hR.symm.trans (eval_ptr rfl 240).symm, trivial⟩
      trivial trivial trivial
  have hokA := wA_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hokA
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hdi1, hsp1⟩, hbx1⟩, h141⟩, h151⟩, hk3A⟩, hinit⟩, hs216⟩, hs224⟩, hs232⟩, hs240⟩, hwwA⟩,
    hrA⟩ := hokA
  refine walk_then hp wA hwf (by walk_ret) rfl hm ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  have hk1 : Kept m.dmem st1.data.dmem := hm1.kept hwf
  have hw1 : ∀ o, o + 8 ≤ 248 → word st1.data.dmem (Fr m + BitVec.ofNat 64 o) = (loadSym wA.S0.mem 2 o 8).eval EA :=
    fun o ho => hm1.word hwf (r := 2) (by rw [hrA]; rfl) rfl ho
  have hf1 : SameOutside m.dmem st1.data.dmem (InRange (Fr m + BitVec.ofNat 64 0) (240 - 0)) :=
    hm1.sameOutside_range hwf hwwA (r := 2) (sz := 248) (lo := 0) (hi := 240) rfl (hnFr.mono (by omega)) (by decide)
  simp only [BitVec.add_zero, Nat.sub_zero] at hf1
  have hsp1' : rspOf st1.data = Fr m := (hm1.regs .rsp _ hsp1).trans ((eval_ptr rfl 0).trans (BitVec.add_zero _))
  have ha1 : KeccakF.a st1.data = Fr m + BitVec.ofNat 64 8 := (hm1.regs .rdi _ hdi1).trans (eval_ptr rfl 8)
  have hG1 : KeccakF.G st1.data = F m := by
    unfold KeccakF.G
    rw [hsp1']
    unfold Fr
    exact BitVec.add_sub_cancel _ _
  have hinit' : ∀ j < 25, word st1.data.dmem (Fr m + BitVec.ofNat 64 (8 + 8 * j)) = initW m j := by
    intro j hj
    rw [hw1 _ (by omega), beq_iff_eq.mp (List.all_eq_true.mp hinit j (List.mem_range.mpr hj))]
    rcases Nat.lt_or_ge j 4 with h1 | h1
    · simp only [initS, initW, h1, ↓reduceIte]
      exact load_eq (r := 0) rfl hpre.iMap (by omega)
    · rcases Nat.lt_or_ge j 8 with h2 | h2
      · simp only [initS, initW, show ¬j < 4 by omega, h2, ↓reduceIte]
        exact load_eq (r := 1) rfl hpre.pMap (by omega)
      · rcases Nat.lt_or_ge j 24 with h3 | h3
        · simp only [initS, initW, show ¬j < 4 by omega, show ¬j < 8 by omega, h3, ↓reduceIte]
          exact zS_eval _ _ _
        · simp only [initS, initW, show ¬j < 4 by omega, show ¬j < 8 by omega, show ¬j < 24 by omega, ↓reduceIte]
          rfl
  have hlan1 : lanesAt st1.data.dmem (Fr m + BitVec.ofNat 64 8) = init0 m := by
    unfold lanesAt init0
    exact congrArg Vector.ofFn (funext fun j => congrArg UInt64.ofBitVec (by
      rw [← add_ofNat_add]
      exact hinit' j.val j.isLt))
  have hpreK : KeccakF.Pre st1.data := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hpre.rcNw, hpre.rcLo, ?_, ?_, hpre.rhoNw, ?_, ?_, ?_, hpre.piNw, ?_, ?_,
      hpre.rhoPi⟩ <;> try simp only [ha1, hG1]
    · exact (hmFr.shift (by omega)).of_kept hk1
    · exact hnFr.shift (by omega) (by omega)
    · rw [hsp1']; omega
    · rw [hsp1']; omega
    · exact hm1.df.trans hpre.df
    · exact (hpre.fMap.mono (by omega)).of_kept hk1
    · exact hpre.fNw.mono (by omega)
    · unfold Apart; rw [toNat_add_ofNat _ _ (by omega)]; omega
    · exact hpre.rcAt.of_sameOutside hf1 fun i hi => by rw [rcBytes_length] at hi; range_omega
    · unfold Apart; omega
    · exact hpre.rhoAt.of_sameOutside hf1 fun i hi => by rw [rhoBytes_length] at hi; range_omega
    · unfold Apart; rw [toNat_add_ofNat _ _ (by omega)]; omega
    · unfold Apart; omega
    · exact hpre.piAt.of_sameOutside hf1 fun i hi => by rw [piBytes_length] at hi; range_omega
    · unfold Apart; rw [toNat_add_ofNat _ _ (by omega)]; omega
    · unfold Apart; omega
  refine call_leaf hpc1 hkf hpreK fun st2 hpc2 hsp2 hQ => ?_
  obtain ⟨hout, hf2, hsv2⟩ := hQ
  simp only [ha1, hG1] at hf2
  simp only [KeccakF.A, ha1, hlan1] at hout
  have hk2 : Kept m.dmem st2.data.dmem := hk1.trans hsv2.2.1
  have hsp2' : rspOf st2.data = Fr m + BitVec.ofNat 64 8 := hsp2.trans (by rw [hsp1'])
  have hr14_2 : st2.data.regs.get64 .r14 = outOf m := (hsv2.1 .r14 rfl).trans (hm1.regs .r14 _ h141)
  have hbx2 : st2.data.regs.get64 .rbx = Fr m + BitVec.ofNat 64 8 :=
    (hsv2.1 .rbx rfl).trans ((hm1.regs .rbx _ hbx1).trans (eval_ptr rfl 8))
  have hr15_2 : st2.data.regs.get64 .r15 = BitVec.ofNat 64 0 := (hsv2.1 .r15 rfl).trans (hm1.regs .r15 _ h151)
  let EB := Env.ofMachine st2.data [(outOf m, 328), (Fr m, 248)] (fun _ => 0) (Host.addrOf (k + 30)).toBitVec
  have hwf2 : EB.WF := Env.wf_of ⟨⟨hpre.oMap.of_kept hk2, hpre.oNw⟩, ⟨hmFr.of_kept hk2, hnFr⟩, trivial⟩
    (by simp [EB, hoFr])
  have hm2 : Match EB SB st2.data :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hr14_2.trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm,
      hbx2.trans (eval_ptr rfl 8).symm, hsp2'.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
  have hokB := wB_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hokB
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hdiB, hsiB⟩, hdxB⟩, hspB⟩, h14B⟩, h15B⟩, hk3B⟩, hzB⟩, hwwB⟩, hrB⟩ := hokB
  refine walk_then hp wB hwf2 (by walk_ret) hpc2 hm2 ⟨fun st3 ⟨hm3, _, hpc3⟩ => ?_, trivial⟩
  have hk3 : Kept m.dmem st3.data.dmem := hk2.trans (hm3.kept hwf2)
  have hw3 : ∀ o, o + 8 ≤ 328 → word st3.data.dmem (outOf m + BitVec.ofNat 64 o) = (loadSym wB.S0.mem 0 o 8).eval EB :=
    fun o ho => hm3.word hwf2 (r := 0) (by rw [hrB]; rfl) rfl ho
  have hf3 : SameOutside st2.data.dmem st3.data.dmem
      (fun q => InRange (outOf m + BitVec.ofNat 64 224) 96 q ∨ InRange (Fr m) 8 q) :=
    (hm3.sameOutside_within hwf2 hwwB).mono fun q ⟨p, hp, b, sz, hbq, h1, h2⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · simp only [EB, Env.ofMachine_regions, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hbq
        obtain ⟨rfl, rfl⟩ := hbq
        dsimp only at h1 h2
        exact .inl ((inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega)).mpr
          ⟨by rw [toNat_add_ofNat _ _ (by omega)]; omega, by rw [toNat_add_ofNat _ _ (by omega)]; omega⟩)
      · simp only [EB, Env.ofMachine_regions, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
          Prod.mk.injEq] at hbq
        obtain ⟨rfl, rfl⟩ := hbq
        dsimp only at h1 h2
        exact .inr ((inRange_iff (by omega)).mpr ⟨by omega, by omega⟩)
  have hsp3 : rspOf st3.data = Fr m := (hm3.regs .rsp _ hspB).trans ((eval_ptr rfl 0).trans (BitVec.add_zero _))
  have hd3 : Memcpy.dst st3.data = outOf m + BitVec.ofNat 64 24 := (hm3.regs .rdi _ hdiB).trans (eval_ptr rfl 24)
  have hs3 : Memcpy.src st3.data = Fr m + BitVec.ofNat 64 8 := (hm3.regs .rsi _ hsiB).trans (eval_ptr rfl 8)
  have hn3 : Memcpy.len st3.data = 200 := by
    unfold Memcpy.len reg
    rw [hm3.regs .rdx _ hdxB]
    rfl
  have hz3 : Memcpy.zone st3.data = F m + BitVec.ofNat 64 640 := by
    unfold Memcpy.zone
    rw [hsp3]
    unfold Fr
    rw [show BitVec.ofNat 64 680 = BitVec.ofNat 64 640 + BitVec.ofNat 64 40 from rfl, ← BitVec.add_assoc,
      BitVec.add_sub_cancel]
  have hpreM : Memcpy.Pre st3.data := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> try simp only [hd3, hs3, hn3, hz3]
    · exact (hpre.oMap.shift (by omega)).of_kept hk3
    · exact hpre.oNw.shift (by omega) (by omega)
    · exact (hmFr.shift (by omega)).of_kept hk3
    · exact hnFr.shift (by omega) (by omega)
    · unfold Apart; rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]; omega
    · exact (hpre.fMap.shift (by omega)).of_kept hk3
    · exact hpre.fNw.shift (by omega) (by omega)
    · unfold Apart; rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]; omega
    · unfold Apart; rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]; omega
    · rw [hsp3]; omega
    · exact hm3.df.trans (hsv2.2.2.trans (hm1.df.trans hpre.df))
  refine call_leaf hpc3 hmc hpreM fun st4 hpc4 hsp4 hQ => ?_
  obtain ⟨hbytes, _, hf4, hsv4⟩ := hQ
  simp only [hd3, hs3, hn3, hz3] at hbytes hf4
  have hk4 : Kept m.dmem st4.data.dmem := hk3.trans hsv4.2.1
  have hcopy : ∀ j < 25, word st4.data.dmem (outOf m + BitVec.ofNat 64 (24 + 8 * j)) =
      word st3.data.dmem (Fr m + BitVec.ofNat 64 (8 + 8 * j)) := by
    intro j hj
    rw [add_ofNat_add (outOf m), add_ofNat_add (Fr m)]
    exact word_of_bytesOf hbytes ((hmFr.shift (by omega)).of_kept hk3) ((hpre.oMap.shift (by omega)).of_kept hk4)
      (by omega)
  have hst3 : ∀ j < 25, word st3.data.dmem (Fr m + BitVec.ofNat 64 (8 + 8 * j)) =
      word st2.data.dmem (Fr m + BitVec.ofNat 64 (8 + 8 * j)) :=
    fun j hj => hf3.word fun i hi => by range_omega
  have hlane : ∀ j < 25, word st2.data.dmem (Fr m + BitVec.ofNat 64 (8 + 8 * j)) =
      (lane (keccakF1600 (init0 m)) j).toBitVec := fun j hj => by
    rw [add_ofNat_add]
    exact hout j hj
  have hslot : ∀ o, 208 ≤ o → o + 8 ≤ 248 →
      word st4.data.dmem (Fr m + BitVec.ofNat 64 o) = word st1.data.dmem (Fr m + BitVec.ofNat 64 o) := by
    intro o h1 h2
    rw [hf4.word fun i hi => by range_omega, hf3.word fun i hi => by range_omega,
      hf2.word fun i hi => by range_omega]
  have hsp4' : rspOf st4.data = Fr m + BitVec.ofNat 64 8 := hsp4.trans (by rw [hsp3])
  have hr14_4 : st4.data.regs.get64 .r14 = outOf m :=
    (hsv4.1 .r14 rfl).trans ((hm3.regs .r14 _ h14B).trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)))
  have hr15_4 : st4.data.regs.get64 .r15 = BitVec.ofNat 64 0 :=
    (hsv4.1 .r15 rfl).trans ((hm3.regs .r15 _ h15B).trans hr15_2)
  let EC := Env.ofMachine st4.data [(outOf m, 328), (Fr m, 248)] (fun _ => 0) 0
  have hwf4 : EC.WF := Env.wf_of ⟨⟨hpre.oMap.of_kept hk4, hpre.oNw⟩, ⟨hmFr.of_kept hk4, hnFr⟩, trivial⟩
    (by simp [EC, hoFr])
  have hm4 : Match EC SC st4.data :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hr14_4.trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm,
      hsp4'.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
  have hokC := wC_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hokC
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hspC, hbxC⟩, h14C⟩, h15C⟩, hk3C⟩, hz0C⟩, hz320C⟩, hkeepC⟩, hwwC⟩, hrC⟩ := hokC
  refine walk_then hp wC hwf4 (by walk_ret) hpc4 hm4 ⟨fun st5 ⟨hm5, _, hpc5⟩ => .done _ ?_, trivial⟩
  have hw5 : ∀ o, o + 8 ≤ 328 → word st5.data.dmem (outOf m + BitVec.ofNat 64 o) = (loadSym wC.S0.mem 0 o 8).eval EC :=
    fun o ho => hm5.word hwf4 (r := 0) (by rw [hrC]; rfl) rfl ho
  have hL4 : ∀ o, o + 8 ≤ 328 → (Sym.load 0 o 8).eval EC = word st4.data.dmem (outOf m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq (r := 0) rfl (hpre.oMap.of_kept hk4) ho
  have hL4' : ∀ o, o + 8 ≤ 248 → (Sym.load 1 o 8).eval EC = word st4.data.dmem (Fr m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq (r := 1) rfl (hmFr.of_kept hk4) ho
  have hkeep : ∀ j < 37, loadSym wC.S0.mem 0 (24 + 8 * j) 8 = .load 0 (24 + 8 * j) 8 :=
    fun j hj => beq_iff_eq.mp (List.all_eq_true.mp hkeepC j (List.mem_range.mpr hj))
  have hf5 : SameOutside st4.data.dmem st5.data.dmem (InRange (outOf m + BitVec.ofNat 64 0) (328 - 0)) :=
    hm5.sameOutside_range hwf4 hwwC (r := 0) (sz := 328) (lo := 0) (hi := 328) rfl hpre.oNw (by decide)
  simp only [BitVec.add_zero, Nat.sub_zero] at hf5
  have hret : word st4.data.dmem (Fr m + BitVec.ofNat 64 240) = word m.dmem (rspOf m) := by
    rw [hslot 240 (by omega) (by omega), hw1 240 (by omega), hs240, ← hR]
    exact load_eq (r := 2) rfl hmFr (by decide)
  have hpc5' : st5.pc = Int64.ofBitVec ((Sym.load 1 240 8).eval EC) := hpc5
  refine ⟨by rw [hpc5', hL4' 240 (by decide), hret]; rfl, (hm5.regs .rsp _ hspC).trans ((eval_ptr rfl 248).trans
    (by rw [← hR, ← add_ofNat_add])), fun j hj => ?_, fun j hj => ?_, ?_, ?_, ?_⟩
  · rw [hw5 _ (by omega), hkeep j (by omega), hL4 _ (by omega), hcopy j hj, hst3 j hj, hlane j hj]
  · rcases Nat.lt_or_ge j 12 with h | h
    · have e : 224 + 8 * j = 24 + 8 * (25 + j) := by omega
      have hz := beq_iff_eq.mp (List.all_eq_true.mp hzB j (List.mem_range.mpr h))
      rw [e, hw5 _ (by omega), hkeep (25 + j) (by omega), hL4 _ (by omega), ← e,
        hf4.word fun i hi => by range_omega, hw3 _ (by omega), hz, zS_eval]
    · obtain rfl : j = 12 := by omega
      show word _ (outOf m + BitVec.ofNat 64 320) = 0
      rw [hw5 320 (by decide), hz320C]
      exact hr15_4
  · rw [show outOf m = outOf m + BitVec.ofNat 64 0 from (BitVec.add_zero _).symm, hw5 0 (by decide), hz0C]
    exact hr15_4
  · refine (hf1.trans (hf2.trans (hf3.trans (hf4.trans hf5)))).mono fun p h => ?_
    rcases h with h | (h | h) | (h | h) | (h | h) | h
    · exact .inr ((show InRange (F m + BitVec.ofNat 64 680) 240 p from h).widen (by omega) hn920 (by omega))
    · rw [hFr8] at h
      exact .inr (h.widen (by omega) hn920 (by omega))
    · exact .inr (h.mono (by omega))
    · exact .inl (h.widen (by omega) hpre.oNw (by omega))
    · exact .inr ((show InRange (F m + BitVec.ofNat 64 680) 8 p from h).widen (by omega) hn920 (by omega))
    · exact .inl (h.widen (by omega) hpre.oNw (by omega))
    · exact .inr (h.widen (by omega) hn920 (by omega))
    · exact .inl h
  · refine ⟨fun r hr => ?_, hk4.trans (hm5.kept hwf4), hm5.df.trans (hsv4.2.2.trans (hm3.df.trans
      (hsv2.2.2.trans hm1.df)))⟩
    have hcases : r = .rbx ∨ r = .r14 ∨ r = .r15 ∨ r ∈ kept3 := by cases r <;> simp_all [calleeSaved, kept3]
    rcases hcases with rfl | rfl | rfl | hmem
    · rw [hm5.regs .rbx _ hbxC, hL4' 216 (by decide), hslot 216 (by omega) (by omega), hw1 216 (by omega), hs216]
      rfl
    · rw [hm5.regs .r14 _ h14C, hL4' 224 (by decide), hslot 224 (by omega) (by omega), hw1 224 (by omega), hs224]
      rfl
    · rw [hm5.regs .r15 _ h15C, hL4' 232 (by decide), hslot 232 (by omega) (by omega), hw1 232 (by omega), hs232]
      rfl
    · have hA := beq_iff_eq.mp (List.all_eq_true.mp hk3A r hmem)
      have hB := beq_iff_eq.mp (List.all_eq_true.mp hk3B r hmem)
      have hC := beq_iff_eq.mp (List.all_eq_true.mp hk3C r hmem)
      exact (hm5.regs r _ hC).trans ((hsv4.1 r hr).trans ((hm3.regs r _ hB).trans ((hsv2.1 r hr).trans
        (hm1.regs r _ hA))))

end

end

end X86.Pilot.SpongeNew
