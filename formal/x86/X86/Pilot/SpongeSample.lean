module

public import X86.Pilot.Duplex
public import X86.Pilot.Sample
public import X86.Code.F.Sample_527dd245
public meta import X86.Code.F.Sample_527dd245
public meta import X86.Sym

/-!
# Pilot: `verifier::transcript::Sponge::sample`, a call to `duplex`

`Sponge::sample(&mut self)` (`crates/verifier/src/transcript.rs`): the held challenge if there is one, taken; else
`duplex` (`X86.Pilot.Duplex`) and the state's first two lanes. `self` at RDI, as `duplex` reads it; the tag of the
held challenge at 0. Two walks around the call; `duplex`'s input is the caller's (`Duplex.inp_congr`), since the walk
before it writes only the tag.
-/

namespace X86.Pilot.SpongeSample

open X86.Sym X86.Model.Keccak X86.Code.F.Sample_527dd245
open X86.Pilot.KeccakF (rcL rhoL piL rcBytes rhoBytes piBytes rcBytes_length rhoBytes_length piBytes_length tbl)
open X86.Pilot.Duplex (selfOf nOf inp)
open X86.Pilot.Sample (tag_test)

@[expose] public section

def SA : SState := init [328, 24] [(.rdi, .ptr 0 0), (.rsp, .ptr 1 16)]
def SB : SState := init [328, 16] [(.rbx, .ptr 0 0), (.rsp, .ptr 1 0)]

sym_walk wA := run code jumps [] 0 SA
sym_walk wB := run code jumps [] 9 SB

def dupL : Label := "_RNvMNtCsfS5akGJsFWA_8verifier10transcriptNtB2_6Sponge6duplex"

def kept5 : List Reg64 := [.rbp, .r12, .r13, .r14, .r15]

theorem wA_ok : (wA.S0.reg .rax == some (.load 0 8 8) && wA.S0.reg .rdx == some (.load 0 16 8) &&
    wA.S0.reg .rsp == some (.ptr 1 24) && csOk wA.S0 && loadSym wA.S0.mem 0 0 8 == .lit 0 &&
    writesWithin wA.S0 [(0, 0, 8)] && wA.S0.regions == [328, 24] &&
    wA.S1.reg .rdi == some (.ptr 0 0) && wA.S1.reg .rsp == some (.ptr 1 0) && wA.S1.reg .rbx == some (.ptr 0 0) &&
    kept5.all (fun q => wA.S1.reg q == some (.reg q)) && loadSym wA.S1.mem 0 0 8 == .lit 0 &&
    loadSym wA.S1.mem 1 8 8 == .reg .rbx && loadSym wA.S1.mem 1 16 8 == .load 1 16 8 &&
    writesWithin wA.S1 [(0, 0, 8), (1, 0, 16)] && wA.S1.regions == [328, 24]) = true := by decide +kernel

theorem wB_ok : (wB.S0.reg .rax == some (.load 0 24 8) && wB.S0.reg .rdx == some (.load 0 32 8) &&
    wB.S0.reg .rsp == some (.ptr 1 16) && wB.S0.reg .rbx == some (.load 1 0 8) &&
    kept5.all (fun q => wB.S0.reg q == some (.reg q)) && wB.S0.mem == []) = true := by decide +kernel

/-- The stack the function and `duplex` use: 936 bytes below the return address. -/
def F (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 936
def tagOf (m : MachineData) : Nat := ((m.dmem.get? (selfOf m)).getD 0).toNat
/-- The state after the duplex. -/
def L (m : MachineData) : KeccakState := keccakF1600 (inp m)

/-- The postcondition: the tag cleared; a held challenge returned in RAX:RDX, nothing else written; else the duplex
done, its first two lanes returned; the callee-saved registers kept. -/
def Post (m m' : MachineData) : Prop :=
  word m'.dmem (selfOf m) = 0 ∧
  (tagOf m % 2 = 1 → m'.regs.get64 .rax = word m.dmem (selfOf m + BitVec.ofNat 64 8) ∧
    m'.regs.get64 .rdx = word m.dmem (selfOf m + BitVec.ofNat 64 16) ∧
    SameOutside m.dmem m'.dmem (InRange (selfOf m) 8)) ∧
  (tagOf m % 2 = 0 → m'.regs.get64 .rax = (lane (L m) 0).toBitVec ∧ m'.regs.get64 .rdx = (lane (L m) 1).toBitVec ∧
    (∀ j < 25, word m'.dmem (selfOf m + BitVec.ofNat 64 (24 + 8 * j)) = (lane (L m) j).toBitVec) ∧
    word m'.dmem (selfOf m + BitVec.ofNat 64 320) = 0 ∧
    SameOutside m.dmem m'.dmem (fun p => InRange (selfOf m) 328 p ∨ InRange (F m) 936 p)) ∧
  Saved m m'

section
variable [XHostV]

/-- The precondition: `duplex`'s, at its entry: at most four scalars pending; `self` and the stack data memory, apart,
not wrapping; the stack aligned and DF clear, as at a call; `keccak_f`'s tables, apart from the stack and `self`. -/
structure Pre (m : MachineData) : Prop where
  n4 : nOf m ≤ 4
  sMap : Mapped m.dmem (selfOf m) 328
  sNw : NoWrap (selfOf m) 328
  sp : 936 ≤ (rspOf m).toNat
  fMap : Mapped m.dmem (F m) 944
  fNw : NoWrap (F m) 944
  al : (rspOf m).toNat % 16 = 8
  df : m.df = false
  sF : Apart (selfOf m) 328 (F m) 944
  rcAt : BytesAt m.dmem (tbl rcL) rcBytes
  rcNw : NoWrap (tbl rcL) 192
  rcLo : (tbl rcL).toNat < 2 ^ 32
  rcF : Apart (tbl rcL) 192 (F m) 944
  rhoAt : BytesAt m.dmem (tbl rhoL) rhoBytes
  rhoNw : NoWrap (tbl rhoL) 100
  rhoF : Apart (tbl rhoL) 100 (F m) 944
  piAt : BytesAt m.dmem (tbl piL) piBytes
  piNw : NoWrap (tbl piL) 200
  piF : Apart (tbl piL) 200 (F m) 944
  rhoPi : Apart (tbl rhoL) 100 (tbl piL) 200
  rcS : Apart (tbl rcL) 192 (selfOf m) 328
  rhoS : Apart (tbl rhoL) 100 (selfOf m) 328
  piS : Apart (tbl piL) 200 (selfOf m) 328

abbrev EA (k : Nat) (m : MachineData) : Env :=
  Env.ofMachine m [(selfOf m, 328), (F m + BitVec.ofNat 64 920, 24)] (fun _ => 0) (Host.addrOf (k + 9)).toBitVec

abbrev EB (m d : MachineData) : Env :=
  Env.ofMachine d [(selfOf m, 328), (F m + BitVec.ofNat 64 928, 16)] (fun _ => 0) 0

theorem spec {k : Nat} (hp : Placed code k) (hdx : Spec (Labels.label dupL) Duplex.Pre Duplex.Post) :
    Spec (Host.addrOf k) Pre Post := by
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
  have rS := hpre.rcS
  have rhS := hpre.rhoS
  have piS := hpre.piS
  unfold NoWrap at s0 f0 r0 rh0 pi0
  unfold Apart at sF rF rhF piF rS rhS piS
  have hF : (F m).toNat = (rspOf m).toNat - 936 := by
    unfold F
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp; omega)]
    simp
  have hR : F m + BitVec.ofNat 64 936 = rspOf m := BitVec.sub_add_cancel _ _
  have hsF' : Apart (selfOf m) 328 (F m + BitVec.ofNat 64 920) 24 := by
    unfold Apart; rw [toNat_add_ofNat _ _ (by omega)]; omega
  have hwf : (EA k m).WF := Env.wf_of ⟨⟨hpre.sMap, hpre.sNw⟩, ⟨hpre.fMap.shift (by omega),
    hpre.fNw.shift (by omega) (by omega)⟩, trivial⟩ (by simp [hsF'])
  have hm : Match (EA k m) SA m :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm,
      (hR.symm.trans (by rw [← add_ofNat_add])).trans (eval_ptr rfl 16).symm, trivial⟩ trivial trivial trivial
  have hL : ∀ o, o + 8 ≤ 328 → (Sym.load 0 o 8).eval (EA k m) = word m.dmem (selfOf m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq (r := 0) rfl hpre.sMap ho
  have hb : (Sym.load 0 0 1).eval (EA k m) = BitVec.ofNat 64 (tagOf m) := by
    show BitVec.ofInt 64 (Int.ofBytes ((List.range 1).map fun i =>
      (m.dmem.get? ((EA k m).base 0 + BitVec.ofNat 64 (0 + i))).getD 0)) = _
    rw [Env.base_eq (b := selfOf m) (n := 328) rfl]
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
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hax0, hdx0⟩, hsp0⟩, hcs0⟩, hz0⟩, hww0⟩, hrA0⟩, hdi1⟩, hsp1⟩, hbx1⟩, hK5A⟩, hz1⟩, hsv1⟩,
    hrt1⟩, hww1⟩, hrA1⟩ := hok
  have hR16 : F m + BitVec.ofNat 64 920 + BitVec.ofNat 64 16 = rspOf m := by rw [← add_ofNat_add]; exact hR
  have hmF : Mapped m.dmem (F m + BitVec.ofNat 64 920) 24 := hpre.fMap.shift (by omega)
  refine walk_then hp wA hwf (by walk_ret) rfl hm ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ ?_,
    fun st1 ⟨hm1, hc, hpc1⟩ => ?_, trivial⟩
  · have h1 : (!(SBool.cmp .eq .W8 (.bin .and .W8 (.load 0 0 1) (.lit 1)) (.lit 0)).eval (EA k m)) = true := hc.1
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
      hm'.sameOutside_range hwf hww0 (r := 0) (sz := 328) (lo := 0) (hi := 8) rfl (hpre.sNw.mono (by omega)) (by decide)
    simp only [BitVec.add_zero, Nat.sub_zero] at hf
    refine ⟨by rw [hpc0, hl]; rfl, (hm'.regs .rsp _ hsp0).trans ((eval_ptr rfl 24).trans
      (by rw [← hR, ← add_ofNat_add, ← add_ofNat_add])), ?_, ?_, fun h => absurd h (by omega), ?_⟩
    · rw [show selfOf m = selfOf m + BitVec.ofNat 64 0 from (BitVec.add_zero _).symm,
        hm'.word hwf (r := 0) (by rw [hrA0]; rfl) rfl (by decide), hz0]
      rfl
    · exact fun _ => ⟨(hm'.regs .rax _ hax0).trans (hL 8 (by decide)), (hm'.regs .rdx _ hdx0).trans (hL 16 (by decide)),
        hf⟩
    · exact ⟨fun r hr => hm'.calleeSaved hcs0 r hr, hm'.kept hwf, hm'.df⟩
  · have h1 : (!(SBool.cmp .eq .W8 (.bin .and .W8 (.load 0 0 1) (.lit 1)) (.lit 0)).eval (EA k m)) = false := hc.1
    simp only [Bool.not_eq_false'] at h1
    have heven : tagOf m % 2 = 0 := htag.mp h1
    have hw1 : ∀ o, o + 8 ≤ 328 →
        word st1.data.dmem (selfOf m + BitVec.ofNat 64 o) = (loadSym wA.S1.mem 0 o 8).eval (EA k m) :=
      fun o ho => hm1.word hwf (r := 0) (by rw [hrA1]; rfl) rfl ho
    have hw1' : ∀ o, o + 8 ≤ 24 → word st1.data.dmem (F m + BitVec.ofNat 64 920 + BitVec.ofNat 64 o) =
        (loadSym wA.S1.mem 1 o 8).eval (EA k m) :=
      fun o ho => hm1.word hwf (r := 1) (by rw [hrA1]; rfl) rfl ho
    have hk1 : Kept m.dmem st1.data.dmem := hm1.kept hwf
    have hf1 : SameOutside m.dmem st1.data.dmem (fun q => InRange (selfOf m) 8 q ∨ InRange (F m + BitVec.ofNat 64 920) 16 q) :=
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
          exact .inr ((inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega)).mpr
            ⟨by rw [toNat_add_ofNat _ _ (by omega)]; omega, by rw [toNat_add_ofNat _ _ (by omega)]; omega⟩)
    have hsp1' : rspOf st1.data = F m + BitVec.ofNat 64 920 :=
      (hm1.regs .rsp _ hsp1).trans ((eval_ptr rfl 0).trans (BitVec.add_zero _))
    have hs1 : selfOf st1.data = selfOf m := (hm1.regs .rdi _ hdi1).trans ((eval_ptr rfl 0).trans (BitVec.add_zero _))
    have hDF : Duplex.F st1.data = F m := by
      unfold Duplex.F
      rw [hsp1', BitVec.add_sub_cancel]
    have hws : ∀ o, 8 ≤ o → o + 8 ≤ 328 →
        word st1.data.dmem (selfOf m + BitVec.ofNat 64 o) = word m.dmem (selfOf m + BitVec.ofNat 64 o) :=
      fun o h1 h2 => hf1.word fun i hi => by range_omega
    have hpreD : Duplex.Pre st1.data := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hpre.rcNw, hpre.rcLo, ?_, ?_, hpre.rhoNw, ?_, ?_, hpre.piNw, ?_,
        hpre.rhoPi⟩ <;> try simp only [hs1, hDF]
      · unfold nOf; rw [hs1, hws 320 (by decide) (by decide)]; exact hpre.n4
      · exact hpre.sMap.of_kept hk1
      · exact hpre.sNw
      · rw [hsp1', toNat_add_ofNat _ _ (by omega)]; omega
      · exact (hpre.fMap.mono (by omega)).of_kept hk1
      · exact hpre.fNw.mono (by omega)
      · rw [hsp1', toNat_add_ofNat _ _ (by omega)]; omega
      · exact hm1.df.trans hpre.df
      · unfold Apart; omega
      · exact hpre.rcAt.of_sameOutside hf1 fun i hi => by rw [rcBytes_length] at hi; range_omega
      · unfold Apart; omega
      · exact hpre.rhoAt.of_sameOutside hf1 fun i hi => by rw [rhoBytes_length] at hi; range_omega
      · unfold Apart; omega
      · exact hpre.piAt.of_sameOutside hf1 fun i hi => by rw [piBytes_length] at hi; range_omega
      · unfold Apart; omega
    refine call_leaf hpc1 hdx hpreD fun st2 hpc2 hsp2 hQ => ?_
    obtain ⟨hout, h320, hf2, hsv2⟩ := hQ
    simp only [hs1, hDF] at hout h320 hf2
    have hinp : inp st1.data = inp m := Duplex.inp_congr hs1 (fun o h1 h2 => hws o (by omega) h2) hpre.n4
    rw [hinp] at hout
    have hk2 : Kept m.dmem st2.data.dmem := hk1.trans hsv2.2.1
    have hst : ∀ a : BitVec 64, (∀ i < 8, ¬(InRange (selfOf m + BitVec.ofNat 64 24) 200 (a + BitVec.ofNat 64 i) ∨
        InRange (selfOf m + BitVec.ofNat 64 320) 8 (a + BitVec.ofNat 64 i) ∨ InRange (F m) 920 (a + BitVec.ofNat 64 i))) →
        word st2.data.dmem a = word st1.data.dmem a :=
      fun a ha => hf2.word ha
    have hsp2' : rspOf st2.data = F m + BitVec.ofNat 64 928 := hsp2.trans (by rw [hsp1', ← add_ofNat_add])
    have hbx2 : st2.data.regs.get64 .rbx = selfOf m :=
      (hsv2.1 .rbx rfl).trans ((hm1.regs .rbx _ hbx1).trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)))
    have hsF2 : Apart (selfOf m) 328 (F m + BitVec.ofNat 64 928) 16 := by
      unfold Apart; rw [toNat_add_ofNat _ _ (by omega)]; omega
    have hwf2 : (EB m st2.data).WF := Env.wf_of ⟨⟨hpre.sMap.of_kept hk2, hpre.sNw⟩,
      ⟨(hpre.fMap.shift (by omega)).of_kept hk2, hpre.fNw.shift (by omega) (by omega)⟩, trivial⟩ (by simp [hsF2])
    have hm2 : Match (EB m st2.data) SB st2.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hbx2.trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm,
        hsp2'.trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm, trivial⟩ trivial trivial trivial
    have hL2 : ∀ o, o + 8 ≤ 328 → (Sym.load 0 o 8).eval (EB m st2.data) =
        word st2.data.dmem (selfOf m + BitVec.ofNat 64 o) :=
      fun o ho => load_eq (r := 0) rfl (hpre.sMap.of_kept hk2) ho
    have hokB := wB_ok
    simp only [Bool.and_eq_true, beq_iff_eq] at hokB
    obtain ⟨⟨⟨⟨⟨hax3, hdx3⟩, hsp3⟩, hbx3⟩, hK5B⟩, hmem3⟩ := hokB
    refine walk_then hp wB hwf2 (by walk_ret) hpc2 hm2 ⟨fun st3 ⟨hm3, _, hpc3⟩ => .done _ ?_, trivial⟩
    have hd3 : st3.data.dmem = st2.data.dmem := Match.dmem_eq hm3 hwf2 hmem3
    have hret : word st2.data.dmem (rspOf m) = word m.dmem (rspOf m) := by
      rw [hst _ fun i hi => by range_omega, ← hR16, hw1' 16 (by decide), hrt1]
      exact load_eq (r := 1) rfl hmF (by decide)
    have hrbx : word st2.data.dmem (F m + BitVec.ofNat 64 928) = m.regs.get64 .rbx := by
      rw [hst _ fun i hi => by range_omega, show (928 : Nat) = 920 + 8 from rfl, add_ofNat_add,
        hw1' 8 (by decide), hsv1]
      rfl
    have hpcB : st3.pc = Int64.ofBitVec ((Sym.load 1 8 8).eval (EB m st2.data)) := hpc3
    have hlB : (Sym.load 1 8 8).eval (EB m st2.data) = word st2.data.dmem (rspOf m) := by
      rw [← hR, show (936 : Nat) = 928 + 8 from rfl, add_ofNat_add]
      exact load_eq (r := 1) rfl ((hpre.fMap.shift (by omega)).of_kept hk2) (by decide)
    have hlane : ∀ j < 25, word st2.data.dmem (selfOf m + BitVec.ofNat 64 (24 + 8 * j)) = (lane (L m) j).toBitVec :=
      fun j hj => hout j hj
    refine ⟨by rw [hpcB, hlB, hret]; rfl, (hm3.regs .rsp _ hsp3).trans ((eval_ptr rfl 16).trans
      (by rw [← hR, ← add_ofNat_add, ← add_ofNat_add])), ?_, fun h => absurd heven (by omega), fun _ => ?_, ?_⟩
    · rw [hd3, show selfOf m = selfOf m + BitVec.ofNat 64 0 from (BitVec.add_zero _).symm,
        hst _ fun i hi => by range_omega, hw1 0 (by decide), hz1]
      rfl
    · refine ⟨(hm3.regs .rax _ hax3).trans ((hL2 24 (by decide)).trans (hlane 0 (by decide))),
        (hm3.regs .rdx _ hdx3).trans ((hL2 32 (by decide)).trans (hlane 1 (by decide))), fun j hj => ?_,
        by rw [hd3]; exact h320, ?_⟩
      · rw [hd3]
        exact hlane j hj
      · rw [hd3]
        refine (hf1.trans hf2).mono fun p h => ?_
        rcases h with (h | h) | (h | h | h)
        · exact .inl (h.mono (by omega))
        · exact .inr ((show InRange (F m + BitVec.ofNat 64 920) 16 p from h).widen (by omega) (hpre.fNw.mono
            (by omega)) (by omega))
        · exact .inl (h.widen (by omega) hpre.sNw (by omega))
        · exact .inl (h.widen (by omega) hpre.sNw (by omega))
        · exact .inr (h.mono (by omega))
    · refine ⟨fun r hr => ?_, hd3 ▸ hk2, hm3.df.trans (hsv2.2.2.trans hm1.df)⟩
      by_cases hrb : r = .rbx
      · subst hrb
        rw [hm3.regs .rbx _ hbx3, ← hrbx, ← BitVec.add_zero (F m + BitVec.ofNat 64 928)]
        exact load_eq (r := 1) rfl ((hpre.fMap.shift (by omega)).of_kept hk2) (by decide)
      · have hmem : r ∈ kept5 := by cases r <;> simp_all [calleeSaved, kept5]
        have hA := beq_iff_eq.mp (List.all_eq_true.mp hK5A r hmem)
        have hB := beq_iff_eq.mp (List.all_eq_true.mp hK5B r hmem)
        exact (hm3.regs r _ hB).trans ((hsv2.1 r hr).trans (hm1.regs r _ hA))

end

end

end X86.Pilot.SpongeSample
