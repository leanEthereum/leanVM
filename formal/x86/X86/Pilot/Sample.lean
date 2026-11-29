module

public import X86.Pilot.Permute
public import X86.Spec.Word
public import X86.Code.F.Sample
public meta import X86.Code.F.Sample
public meta import X86.Sym

/-!
# Pilot: `ProverState::sample`, a call to a proved function

`ProverState::<F128, Pool>::sample` (`crates/fiat_shamir_prover/src/transcript.rs`), `FiatShamirState::sample`
inlined (`crates/fiat_shamir_prover/src/lib.rs`): the held challenge if there is one, taken; else a duplex,
`keccak256::keccak_f` on the state, its first two lanes out, the rate's sixteen lanes and `n_pending` zeroed. `self` at
RDI: the `Option<F>` at 0, the state at 24, `n_pending` at 224. Two walks around the call; `keccak_f`'s contract
(`X86.Pilot.Permute`) applies at it.
-/

namespace X86.Pilot.Sample

open X86.Sym X86.Model.Keccak X86.Code.F.Sample
open X86.Pilot.KeccakF (rcL rcBytes rcBytes_length tbl lanesAt)

@[expose] public section

/-- `self` (region 0); the two pushes and the return address (region 1). -/
def SA : SState := init [232, 24] [(.rdi, .ptr 0 0), (.rsp, .ptr 1 16)]

/-- Back from `keccak_f`: `self` at RBX; the saved RBX and the return address. -/
def SB : SState := init [232, 16] [(.rbx, .ptr 0 0), (.rsp, .ptr 1 0)]

sym_walk wA := run code jumps [] 0 SA
sym_walk wB := run code jumps [] 10 SB

def kfL : Label := "_RNvCs2PBT4gprX9H_9keccak2568keccak_f"

/-- A lane of the zero `vxorps` leaves. -/
def zV (k : Nat) : Sym := .vlane (.un .low .W256 (.bin .xor .W128 (.reg .mm0) (.reg .mm0))) k

/-- The registers both walks keep, RBX aside. -/
def kept5 : List Reg64 := [.rbp, .r12, .r13, .r14, .r15]

theorem wA_ok : (wA.S0.reg .rax == some (.load 0 8 8) && wA.S0.reg .rdx == some (.load 0 16 8) &&
    wA.S0.reg .rsp == some (.ptr 1 24) && csOk wA.S0 && loadSym wA.S0.mem 0 0 8 == .lit 0 &&
    writesWithin wA.S0 [(0, 0, 8)] &&
    wA.S1.reg .rdi == some (.ptr 0 24) && wA.S1.reg .rsp == some (.ptr 1 0) && wA.S1.reg .rbx == some (.ptr 0 0) &&
    kept5.all (fun q => wA.S1.reg q == some (.reg q)) && loadSym wA.S1.mem 0 0 8 == .lit 0 &&
    loadSym wA.S1.mem 1 8 8 == .reg .rbx && loadSym wA.S1.mem 1 16 8 == .load 1 16 8 &&
    (List.range 25).all (fun j => loadSym wA.S1.mem 0 (24 + 8 * j) 8 == .load 0 (24 + 8 * j) 8) &&
    writesWithin wA.S1 [(0, 0, 8), (1, 0, 16)] && wA.S0.regions == [232, 24] && wA.S1.regions == [232, 24]) = true := by
  decide +kernel

theorem wB_ok : (wB.S0.reg .rax == some (.load 0 24 8) && wB.S0.reg .rdx == some (.load 0 32 8) &&
    wB.S0.reg .rsp == some (.ptr 1 16) && wB.S0.reg .rbx == some (.load 1 0 8) &&
    kept5.all (fun q => wB.S0.reg q == some (.reg q)) && loadSym wB.S0.mem 0 0 8 == .load 0 0 8 &&
    (List.range 16).all (fun j => loadSym wB.S0.mem 0 (24 + 8 * j) 8 == zV (j % 4)) &&
    (List.range 9).all (fun j => loadSym wB.S0.mem 0 (152 + 8 * j) 8 == .load 0 (152 + 8 * j) 8) &&
    loadSym wB.S0.mem 0 224 8 == .lit 0 && writesWithin wB.S0 [(0, 0, 232)] && wB.S0.regions == [232, 16]) = true := by
  decide +kernel

theorem zV_eval [Labels] (E : Env) (k : Nat) : (zV k).eval E = 0 := by
  simp only [zV, Sym.eval, VSym.eval, VBin.apply, VUn.apply, BitVec.xor_self, vext, vlow]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.take]

/-- The tag's low bit, as the binary tests it. -/
theorem tag_test : ∀ t < 2 ^ 8, ((low .W8 (BinOp.apply .and .W8 (BitVec.ofNat 64 t) (BitVec.ofNat 64 1)) ==
    low .W8 (BitVec.ofNat 64 0)) = true ↔ t % 2 = 0) := by
  decide +kernel

/-- `self`, the state, the stack the function and `keccak_f` use (304 bytes below the return address). -/
def selfOf (m : MachineData) : BitVec 64 := m.regs.get64 .rdi
def stOf (m : MachineData) : BitVec 64 := selfOf m + BitVec.ofNat 64 24
def F (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 304
/-- The `Option`'s tag byte. -/
def tagOf (m : MachineData) : Nat := ((m.dmem.get? (selfOf m)).getD 0).toNat
/-- The state after the duplex's permutation. -/
def L (m : MachineData) : KeccakState := keccakF1600 (lanesAt m.dmem (stOf m))

/-- The postcondition: the tag cleared; a held challenge returned in RAX:RDX, nothing else written; else the state
permuted, its first two lanes returned, the rate's lanes and `n_pending` zeroed, every other byte as it was but `self`
and the stack; the callee-saved registers kept. -/
def Post (m m' : MachineData) : Prop :=
  word m'.dmem (selfOf m) = 0 ∧
  (tagOf m % 2 = 1 → m'.regs.get64 .rax = word m.dmem (selfOf m + BitVec.ofNat 64 8) ∧
    m'.regs.get64 .rdx = word m.dmem (selfOf m + BitVec.ofNat 64 16) ∧
    SameOutside m.dmem m'.dmem (InRange (selfOf m) 8)) ∧
  (tagOf m % 2 = 0 → m'.regs.get64 .rax = (lane (L m) 0).toBitVec ∧ m'.regs.get64 .rdx = (lane (L m) 1).toBitVec ∧
    (∀ j < 16, word m'.dmem (stOf m + BitVec.ofNat 64 (8 * j)) = 0) ∧
    (∀ j, 16 ≤ j → j < 25 → word m'.dmem (stOf m + BitVec.ofNat 64 (8 * j)) = (lane (L m) j).toBitVec) ∧
    word m'.dmem (selfOf m + BitVec.ofNat 64 224) = 0 ∧
    SameOutside m.dmem m'.dmem (fun p => InRange (selfOf m) 232 p ∨ InRange (F m) 304 p)) ∧
  Saved m m'

section
variable [Host]

/-- The precondition: `self`, the stack and the round constants mapped, apart, none wrapping around. -/
structure Pre (m : MachineData) : Prop where
  sMap : Mapped m.dmem (selfOf m) 232
  sNw : NoWrap (selfOf m) 232
  sp : 304 ≤ (rspOf m).toNat
  fMap : Mapped m.dmem (F m) 312
  fNw : NoWrap (F m) 312
  sF : Apart (selfOf m) 232 (F m) 312
  rcAt : BytesAt m.dmem (tbl rcL) rcBytes
  rcNw : NoWrap (tbl rcL) 192
  rcS : Apart (tbl rcL) 192 (selfOf m) 232
  rcF : Apart (tbl rcL) 192 (F m) 312

/-- The first walk's environment. -/
abbrev EA (k : Nat) (m : MachineData) : Env :=
  Env.ofMachine m [(selfOf m, 232), (F m + BitVec.ofNat 64 288, 24)] (fun _ => 0) (Host.addrOf (k + 10)).toBitVec

/-- The second walk's, from `d` back from the call. -/
abbrev EB (m d : MachineData) : Env :=
  Env.ofMachine d [(selfOf m, 232), (F m + BitVec.ofNat 64 296, 16)] (fun _ => 0) 0

theorem spec {k : Nat} (hp : Placed code k) (hkf : Spec (Labels.label kfL) Permute.Pre Permute.Post) :
    Spec (Host.addrOf k) Pre Post := by
  intro m hpre
  have s0 := hpre.sNw
  have f0 := hpre.fNw
  have r0 := hpre.rcNw
  have sF := hpre.sF
  have rS := hpre.rcS
  have rF := hpre.rcF
  have hsp := hpre.sp
  unfold NoWrap at s0 f0 r0
  unfold Apart at sF rS rF
  have hF : (F m).toNat = (rspOf m).toNat - 304 := by
    unfold F
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp; omega)]
    simp
  have hR : F m + BitVec.ofNat 64 304 = rspOf m := BitVec.sub_add_cancel _ _
  have hsF' : Apart (selfOf m) 232 (F m + BitVec.ofNat 64 288) 24 := by
    unfold Apart; rw [toNat_add_ofNat _ _ (by omega)]; omega
  have hwf : (EA k m).WF := Env.wf_of ⟨⟨hpre.sMap, hpre.sNw⟩, ⟨hpre.fMap.shift (by omega),
    hpre.fNw.shift (by omega) (by omega)⟩, trivial⟩ (by simp [hsF'])
  have hm : Match (EA k m) SA m :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm,
      (hR.symm.trans (by rw [← add_ofNat_add])).trans (eval_ptr rfl 16).symm, trivial⟩ trivial trivial trivial
  have hL : ∀ o, o + 8 ≤ 232 → (Sym.load 0 o 8).eval (EA k m) = word m.dmem (selfOf m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq (r := 0) rfl hpre.sMap ho
  have hb : (Sym.load 0 0 1).eval (EA k m) = BitVec.ofNat 64 (tagOf m) := by
    show BitVec.ofInt 64 (Int.ofBytes ((List.range 1).map fun i =>
      (m.dmem.get? ((EA k m).base 0 + BitVec.ofNat 64 (0 + i))).getD 0)) = _
    rw [Env.base_eq (b := selfOf m) (n := 232) rfl]
    simp only [List.range_one, List.map_cons, List.map_nil, Int.ofBytes, List.foldr_cons, List.foldr_nil,
      Int.zero_mul, Int.zero_add, Nat.add_zero, BitVec.ofInt_natCast, BitVec.add_zero]
    rfl
  have htag : ((SBool.cmp .eq .W8 (.bin .and .W8 (.load 0 0 1) (.lit 1)) (.lit 0)).eval (EA k m) = true) ↔
      tagOf m % 2 = 0 := by
    show (low .W8 (BinOp.apply .and .W8 ((Sym.load 0 0 1).eval (EA k m)) (BitVec.ofNat 64 1)) ==
      low .W8 (BitVec.ofNat 64 0)) = true ↔ _
    rw [hb]
    exact tag_test _ (UInt8.toNat_lt _)
  have hok := wA_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hax0, hdx0⟩, hsp0⟩, hcs0⟩, hz0⟩, hww0⟩, hdi1⟩, hsp1⟩, hbx1⟩, hK5A⟩, hz1⟩, hsv1⟩, hrt1⟩,
    hln1⟩, hww1⟩, hrA0⟩, hrA1⟩ := hok
  have hR16 : F m + BitVec.ofNat 64 288 + BitVec.ofNat 64 16 = rspOf m := by rw [← add_ofNat_add]; exact hR
  have hmF : Mapped m.dmem (F m + BitVec.ofNat 64 288) 24 := hpre.fMap.shift (by omega)
  refine walk_then hp wA hwf (by walk_ret) rfl hm ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ ?_,
    fun st1 ⟨hm1, hc, hpc1⟩ => ?_, trivial⟩
  · -- A challenge held.
    have h1 : (!(SBool.cmp .eq .W8 (.bin .and .W8 (.load 0 0 1) (.lit 1)) (.lit 0)).eval (EA k m)) = true := hc.1
    have hodd : tagOf m % 2 = 1 := by
      rcases Nat.mod_two_eq_zero_or_one (tagOf m) with h | h
      · rw [htag.mpr h] at h1
        exact absurd h1 (by decide)
      · exact h
    have hpc0 : st'.pc = Int64.ofBitVec ((Sym.load 1 16 8).eval (EA k m)) := hpc'
    have hl : (Sym.load 1 16 8).eval (EA k m) = word m.dmem (rspOf m) := by
      rw [← hR16]
      exact load_eq (r := 1) rfl hmF (by decide)
    have hf : SameOutside m.dmem st'.data.dmem (InRange (selfOf m + BitVec.ofNat 64 0) (8 - 0)) :=
      hm'.sameOutside_range hwf hww0 (r := 0) (sz := 232) (lo := 0) (hi := 8) rfl (hpre.sNw.mono (by omega)) (by decide)
    simp only [BitVec.add_zero, Nat.sub_zero] at hf
    refine ⟨by rw [hpc0, hl]; rfl, (hm'.regs .rsp _ hsp0).trans ((eval_ptr rfl 24).trans
      (by rw [← hR, ← add_ofNat_add, ← add_ofNat_add])), ?_, ?_, fun h => absurd h (by omega), ?_⟩
    · rw [show selfOf m = selfOf m + BitVec.ofNat 64 0 from (BitVec.add_zero _).symm,
        hm'.word hwf (r := 0) (by rw [hrA0]; rfl) rfl (by decide), hz0]
      rfl
    · exact fun _ => ⟨(hm'.regs .rax _ hax0).trans (hL 8 (by decide)), (hm'.regs .rdx _ hdx0).trans (hL 16 (by decide)),
        hf⟩
    · exact ⟨fun r hr => hm'.calleeSaved hcs0 r hr, hm'.kept hwf, hm'.df⟩
  · -- The duplex.
    have h1 : (!(SBool.cmp .eq .W8 (.bin .and .W8 (.load 0 0 1) (.lit 1)) (.lit 0)).eval (EA k m)) = false := hc.1
    simp only [Bool.not_eq_false'] at h1
    have heven : tagOf m % 2 = 0 := htag.mp h1
    have hw1 : ∀ o, o + 8 ≤ 232 →
        word st1.data.dmem (selfOf m + BitVec.ofNat 64 o) = (loadSym wA.S1.mem 0 o 8).eval (EA k m) :=
      fun o ho => hm1.word hwf (r := 0) (by rw [hrA1]; rfl) rfl ho
    have hw1' : ∀ o, o + 8 ≤ 24 → word st1.data.dmem (F m + BitVec.ofNat 64 288 + BitVec.ofNat 64 o) =
        (loadSym wA.S1.mem 1 o 8).eval (EA k m) :=
      fun o ho => hm1.word hwf (r := 1) (by rw [hrA1]; rfl) rfl ho
    have hk1 : Kept m.dmem st1.data.dmem := hm1.kept hwf
    have hf1 : SameOutside m.dmem st1.data.dmem (fun q => InRange (selfOf m) 232 q ∨ InRange (F m) 304 q) :=
      (hm1.sameOutside_within hwf hww1).mono fun q ⟨p, hp, b, sz, hbq, h1, h2⟩ => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl
        · simp only [EA, Env.ofMachine_regions, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hbq
          obtain ⟨rfl, rfl⟩ := hbq
          dsimp only at h1 h2
          exact .inl ((inRange_iff (by omega)).mpr ⟨by omega, by omega⟩)
        · simp only [EA, Env.ofMachine_regions, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
            Prod.mk.injEq] at hbq
          obtain ⟨rfl, rfl⟩ := hbq
          dsimp only at h1 h2
          rw [toNat_add_ofNat _ _ (by omega)] at h1 h2
          exact .inr ((inRange_iff (by omega)).mpr ⟨by omega, by omega⟩)
    have hsp1' : rspOf st1.data = F m + BitVec.ofNat 64 288 :=
      (hm1.regs .rsp _ hsp1).trans ((eval_ptr rfl 0).trans (BitVec.add_zero _))
    have ha1 : X86.Pilot.KeccakF.a st1.data = stOf m := (hm1.regs .rdi _ hdi1).trans (eval_ptr rfl 24)
    have hG1 : Permute.G st1.data = F m := by
      unfold Permute.G
      rw [hsp1', BitVec.add_sub_cancel]
    have hpreK : Permute.Pre st1.data := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, hpre.rcNw, ?_, ?_⟩ <;> try simp only [ha1, hG1]
      · exact (hpre.sMap.shift (by omega)).of_kept hk1
      · exact hpre.sNw.shift (by omega) (by omega)
      · rw [hsp1', toNat_add_ofNat _ _ (by omega)]; omega
      · exact (hpre.fMap.mono (by omega)).of_kept hk1
      · exact hpre.fNw.mono (by omega)
      · unfold Apart stOf; rw [toNat_add_ofNat _ _ (by omega)]; omega
      · exact hpre.rcAt.of_sameOutside hf1 fun i hi => by rw [rcBytes_length] at hi; range_omega
      · unfold Apart stOf; rw [toNat_add_ofNat _ _ (by omega)]; omega
      · unfold Apart; omega
    refine call_leaf hpc1 hkf hpreK fun st2 hpc2 hsp2 hQ => ?_
    obtain ⟨hout, hf2, hsv2⟩ := hQ
    simp only [ha1, hG1] at hf2
    simp only [X86.Pilot.KeccakF.A, ha1] at hout
    have hk2 : Kept m.dmem st2.data.dmem := hk1.trans hsv2.2.1
    have hlan : lanesAt st1.data.dmem (stOf m) = lanesAt m.dmem (stOf m) := by
      unfold lanesAt
      congr 1
      funext j
      congr 1
      have h := List.all_eq_true.mp hln1 j.val (List.mem_range.mpr j.isLt)
      rw [beq_iff_eq] at h
      unfold stOf
      rw [← add_ofNat_add, hw1 _ (by omega), h, hL _ (by omega)]
    have hlane : ∀ j < 25, word st2.data.dmem (selfOf m + BitVec.ofNat 64 (24 + 8 * j)) = (lane (L m) j).toBitVec :=
      fun j hj => by
        have h := hout j hj
        rw [hlan] at h
        rw [add_ofNat_add]
        exact h
    have hst : ∀ a : BitVec 64, (∀ i < 8, ¬(InRange (stOf m) 200 (a + BitVec.ofNat 64 i) ∨
        InRange (F m) 288 (a + BitVec.ofNat 64 i))) → word st2.data.dmem a = word st1.data.dmem a :=
      fun a ha => hf2.word ha
    have hsp2' : rspOf st2.data = F m + BitVec.ofNat 64 296 := hsp2.trans (by rw [hsp1', ← add_ofNat_add])
    have hbx2 : st2.data.regs.get64 .rbx = selfOf m :=
      (hsv2.1 .rbx rfl).trans ((hm1.regs .rbx _ hbx1).trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)))
    have hsF2 : Apart (selfOf m) 232 (F m + BitVec.ofNat 64 296) 16 := by
      unfold Apart; rw [toNat_add_ofNat _ _ (by omega)]; omega
    have hwf2 : (EB m st2.data).WF := Env.wf_of ⟨⟨hpre.sMap.of_kept hk2, hpre.sNw⟩,
      ⟨(hpre.fMap.shift (by omega)).of_kept hk2, hpre.fNw.shift (by omega) (by omega)⟩, trivial⟩ (by simp [hsF2])
    have hm2 : Match (EB m st2.data) SB st2.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hbx2.trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm,
        hsp2'.trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm, trivial⟩ trivial trivial trivial
    have hL2 : ∀ o, o + 8 ≤ 232 → (Sym.load 0 o 8).eval (EB m st2.data) =
        word st2.data.dmem (selfOf m + BitVec.ofNat 64 o) :=
      fun o ho => load_eq (r := 0) rfl (hpre.sMap.of_kept hk2) ho
    have hokB := wB_ok
    simp only [Bool.and_eq_true, beq_iff_eq] at hokB
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hax3, hdx3⟩, hsp3⟩, hbx3⟩, hK5B⟩, hz3⟩, hzs3⟩, hrs3⟩, hp3⟩, hww3⟩, hrB⟩ := hokB
    refine walk_then hp wB hwf2 (by walk_ret) hpc2 hm2 ⟨fun st3 ⟨hm3, _, hpc3⟩ => .done _ ?_, trivial⟩
    have hw3 : ∀ o, o + 8 ≤ 232 →
        word st3.data.dmem (selfOf m + BitVec.ofNat 64 o) = (loadSym wB.S0.mem 0 o 8).eval (EB m st2.data) :=
      fun o ho => hm3.word hwf2 (r := 0) (by rw [hrB]; rfl) rfl ho
    have hf3 : SameOutside st2.data.dmem st3.data.dmem (InRange (selfOf m + BitVec.ofNat 64 0) (232 - 0)) :=
      hm3.sameOutside_range hwf2 hww3 (r := 0) (sz := 232) (lo := 0) (hi := 232) rfl hpre.sNw (by decide)
    simp only [BitVec.add_zero, Nat.sub_zero] at hf3
    -- The return address and the saved RBX, through the call.
    have hret : word st2.data.dmem (rspOf m) = word m.dmem (rspOf m) := by
      rw [hst _ fun i hi => by unfold stOf; range_omega, ← hR16, hw1' 16 (by decide), hrt1]
      exact load_eq (r := 1) rfl hmF (by decide)
    have hrbx : word st2.data.dmem (F m + BitVec.ofNat 64 296) = m.regs.get64 .rbx := by
      rw [hst _ fun i hi => by unfold stOf; range_omega, show (296 : Nat) = 288 + 8 from rfl, add_ofNat_add,
        hw1' 8 (by decide), hsv1]
      rfl
    have hpcB : st3.pc = Int64.ofBitVec ((Sym.load 1 8 8).eval (EB m st2.data)) := hpc3
    have hlB : (Sym.load 1 8 8).eval (EB m st2.data) = word st2.data.dmem (rspOf m) := by
      rw [← hR, show (304 : Nat) = 296 + 8 from rfl, add_ofNat_add]
      exact load_eq (r := 1) rfl ((hpre.fMap.shift (by omega)).of_kept hk2) (by decide)
    have hs0 : word st2.data.dmem (selfOf m + BitVec.ofNat 64 0) = 0 := by
      rw [hst _ fun i hi => by unfold stOf; range_omega, hw1 0 (by decide), hz1]
      rfl
    refine ⟨by rw [hpcB, hlB, hret]; rfl, (hm3.regs .rsp _ hsp3).trans ((eval_ptr rfl 16).trans
      (by rw [← hR, ← add_ofNat_add, ← add_ofNat_add])), ?_, fun h => absurd heven (by omega), fun _ => ?_, ?_⟩
    · rw [show selfOf m = selfOf m + BitVec.ofNat 64 0 from (BitVec.add_zero _).symm, hw3 0 (by decide), hz3,
        hL2 0 (by decide), hs0]
    · refine ⟨(hm3.regs .rax _ hax3).trans ((hL2 24 (by decide)).trans (hlane 0 (by decide))),
        (hm3.regs .rdx _ hdx3).trans ((hL2 32 (by decide)).trans (hlane 1 (by decide))), fun j hj => ?_,
        fun j hj1 hj2 => ?_, ?_, ?_⟩
      · have h := List.all_eq_true.mp hzs3 j (List.mem_range.mpr hj)
        rw [beq_iff_eq] at h
        unfold stOf
        rw [← add_ofNat_add, hw3 _ (by omega), h, zV_eval]
      · have h := List.all_eq_true.mp hrs3 (j - 16) (List.mem_range.mpr (by omega))
        rw [beq_iff_eq, show 152 + 8 * (j - 16) = 24 + 8 * j by omega] at h
        unfold stOf
        rw [← add_ofNat_add, hw3 _ (by omega), h, hL2 _ (by omega), hlane j hj2]
      · rw [hw3 224 (by decide), hp3]
        rfl
      · refine (hf1.trans (hf2.trans hf3)).mono fun p h => ?_
        rcases h with h | (h | h) | h
        · exact h
        · exact .inl ((show InRange (selfOf m + BitVec.ofNat 64 24) 200 p from h).widen (by omega) hpre.sNw (by omega))
        · exact .inr (h.mono (by omega))
        · exact .inl h
    · refine ⟨fun r hr => ?_, hk2.trans (hm3.kept hwf2), hm3.df.trans (hsv2.2.2.trans hm1.df)⟩
      by_cases hrb : r = .rbx
      · subst hrb
        rw [hm3.regs .rbx _ hbx3, ← hrbx, ← BitVec.add_zero (F m + BitVec.ofNat 64 296)]
        exact load_eq (r := 1) rfl ((hpre.fMap.shift (by omega)).of_kept hk2) (by decide)
      · have hmem : r ∈ kept5 := by cases r <;> simp_all [calleeSaved, kept5]
        have hA := beq_iff_eq.mp (List.all_eq_true.mp hK5A r hmem)
        have hB := beq_iff_eq.mp (List.all_eq_true.mp hK5B r hmem)
        exact (hm3.regs r _ hB).trans ((hsv2.1 r hr).trans (hm1.regs r _ hA))

end

end

end X86.Pilot.Sample
