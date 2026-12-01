module

public import X86.Pilot.Duplex
public import X86.Code.F.Absorb_c562d808
public meta import X86.Code.F.Absorb_c562d808
public meta import X86.Sym

/-!
# Pilot: `verifier::transcript::Sponge::absorb`, a pending scalar recorded

`Sponge::absorb(&mut self, value, tag)` (`crates/verifier/src/transcript.rs`): no challenge held (else `ud2`); with
four scalars pending, `duplex` (`X86.Pilot.Duplex`) first; then `(value, tag)` the next pending entry and the count one
more. `self` at RDI, the value's limbs in RSI and RDX, the tag in RCX. One walk per count up to 4, decided together
(`p_ok`), the tag and the count words the walks know.
-/

namespace X86.Pilot.SpongeAbsorb

open X86.Sym X86.Model.Keccak X86.Code.F.Absorb_c562d808
open X86.Pilot.KeccakF (rcL rhoL piL rcBytes rhoBytes piBytes rcBytes_length rhoBytes_length piBytes_length tbl)
open X86.Pilot.Duplex (selfOf nOf inp)

@[expose] public section

def dupL : Label := "_RNvMNtCsfS5akGJsFWA_8verifier10transcriptNtB2_6Sponge6duplex"

/-- `self` (region 0), the frame from the call's return address up (region 1); the tag and count words known. -/
def SA (n : Nat) : SState :=
  (init [328, 56] [(.rdi, .ptr 0 0), (.rsp, .ptr 1 48)]).withKnownList [⟨0, 0, 8, .lit 0⟩, ⟨0, 320, 8, .lit n⟩]
/-- Back from `duplex`, the count zero. -/
def SB : SState := (init [328, 56] [(.r14, .ptr 0 0), (.rsp, .ptr 1 8)]).withKnownList [⟨0, 320, 8, .lit 0⟩]

def wA (n : Nat) : Option (List Leaf) := run code jumps [] 0 (SA n)
sym_walk wB := run code jumps [] 17 SB

/-- Count `n`'s walk: below four, the entry recorded and the return; at four, the call. -/
def pOk (n : Nat) : Bool :=
  match wA n with
  | some [lf] =>
    if n < 4 then
      lf.stop == .ret (.load 1 48 8) && lf.S.reg .rsp == some (.ptr 1 56) && csOk lf.S &&
        loadSym lf.S.mem 0 (224 + 24 * n) 8 == .reg .rsi && loadSym lf.S.mem 0 (232 + 24 * n) 8 == .reg .rdx &&
        loadSym lf.S.mem 0 (240 + 24 * n) 8 == .reg .rcx && loadSym lf.S.mem 0 320 8 == .lit (n + 1) &&
        writesWithin lf.S [(0, 224 + 24 * n, 248 + 24 * n), (0, 320, 328), (1, 8, 48)] && lf.S.regions == [328, 56]
    else
      lf.stop == .call dupL 17 && lf.S.reg .rdi == some (.ptr 0 0) && lf.S.reg .rsp == some (.ptr 1 0) &&
        lf.S.reg .rbx == some (.reg .rcx) && lf.S.reg .r12 == some (.reg .rsi) && lf.S.reg .r14 == some (.ptr 0 0) &&
        lf.S.reg .r15 == some (.reg .rdx) && lf.S.reg .rbp == some (.reg .rbp) && lf.S.reg .r13 == some (.reg .r13) &&
        loadSym lf.S.mem 1 16 8 == .reg .rbx && loadSym lf.S.mem 1 24 8 == .reg .r12 &&
        loadSym lf.S.mem 1 32 8 == .reg .r14 && loadSym lf.S.mem 1 40 8 == .reg .r15 &&
        loadSym lf.S.mem 1 48 8 == .load 1 48 8 && writesWithin lf.S [(1, 0, 48)] && lf.S.regions == [328, 56]
  | _ => false

theorem p_ok : ∀ n < 5, pOk n = true := by decide +kernel

theorem wB_ok : (wB.S0.reg .rsp == some (.ptr 1 56) && wB.S0.reg .rbx == some (.load 1 16 8) &&
    wB.S0.reg .r12 == some (.load 1 24 8) && wB.S0.reg .r14 == some (.load 1 32 8) &&
    wB.S0.reg .r15 == some (.load 1 40 8) && wB.S0.reg .rbp == some (.reg .rbp) && wB.S0.reg .r13 == some (.reg .r13) &&
    loadSym wB.S0.mem 0 224 8 == .reg .r12 && loadSym wB.S0.mem 0 232 8 == .reg .r15 &&
    loadSym wB.S0.mem 0 240 8 == .reg .rbx && loadSym wB.S0.mem 0 320 8 == .lit 1 &&
    (List.range 25).all (fun j => loadSym wB.S0.mem 0 (24 + 8 * j) 8 == .load 0 (24 + 8 * j) 8) &&
    writesWithin wB.S0 [(0, 224, 248), (0, 320, 328)] && wB.S0.regions == [328, 56]) = true := by decide +kernel

def F (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 968
def c0Of (m : MachineData) : BitVec 64 := m.regs.get64 .rsi
def c1Of (m : MachineData) : BitVec 64 := m.regs.get64 .rdx
def tagOf (m : MachineData) : BitVec 64 := m.regs.get64 .rcx

/-- Lane `j` of `duplex`'s input after `absorb` of `(v0, v1)` with tag `vt` below four pending: the entry at the old
count. -/
def inWAbs (m : MachineData) (v0 v1 vt : BitVec 64) (j : Nat) : BitVec 64 :=
  if j < 16 then
    (if j / 4 < nOf m then [Duplex.pend m (j / 4) 0, Duplex.pend m (j / 4) 8, 0, Duplex.pend m (j / 4) 16].getD (j % 4) 0
    else if j / 4 = nOf m then [v0, v1, 0, vt].getD (j % 4) 0 else 0)
  else word m.dmem (selfOf m + BitVec.ofNat 64 (24 + 8 * j))

def inpAbs (m : MachineData) (v0 v1 vt : BitVec 64) : KeccakState :=
  Vector.ofFn fun j => UInt64.ofBitVec (inWAbs m v0 v1 vt j.val)

/-- After `absorb` below four pending, `duplex`'s input is `inpAbs`. -/
theorem inp_after_lt {m m' : MachineData} (hs : selfOf m' = selfOf m) (hn : nOf m < 4)
    (h0 : word m'.dmem (selfOf m + BitVec.ofNat 64 (224 + 24 * nOf m)) = c0Of m)
    (h1 : word m'.dmem (selfOf m + BitVec.ofNat 64 (232 + 24 * nOf m)) = c1Of m)
    (h2 : word m'.dmem (selfOf m + BitVec.ofNat 64 (240 + 24 * nOf m)) = tagOf m)
    (hc : word m'.dmem (selfOf m + BitVec.ofNat 64 320) = BitVec.ofNat 64 (nOf m + 1))
    (hw : ∀ o, 24 ≤ o → o + 8 ≤ 224 + 24 * nOf m →
      word m'.dmem (selfOf m + BitVec.ofNat 64 o) = word m.dmem (selfOf m + BitVec.ofNat 64 o)) :
    inp m' = inpAbs m (c0Of m) (c1Of m) (tagOf m) := by
  have hn' : nOf m' = nOf m + 1 := by
    unfold nOf
    rw [hs, hc, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rfl
  unfold inp inpAbs
  refine congrArg Vector.ofFn (funext fun j => congrArg UInt64.ofBitVec ?_)
  have hj := j.isLt
  unfold Duplex.inW inWAbs
  rw [hn']
  by_cases h16 : j.val < 16
  · simp only [h16, ↓reduceIte]
    by_cases hlt : j.val / 4 < nOf m
    · simp only [show j.val / 4 < nOf m + 1 by omega, hlt, ↓reduceIte]
      unfold Duplex.pend
      rw [hs, hw _ (by omega) (by omega), hw _ (by omega) (by omega), hw _ (by omega) (by omega)]
    · by_cases heq : j.val / 4 = nOf m
      · rw [heq]
        simp only [Nat.lt_add_one, Nat.lt_irrefl, ↓reduceIte]
        unfold Duplex.pend
        rw [hs, show 224 + 24 * nOf m + 0 = 224 + 24 * nOf m from rfl,
          show 224 + 24 * nOf m + 8 = 232 + 24 * nOf m by omega, show 224 + 24 * nOf m + 16 = 240 + 24 * nOf m by omega,
          h0, h1, h2]
      · simp only [show ¬j.val / 4 < nOf m + 1 by omega, hlt, heq, ↓reduceIte]
  · simp only [h16, ↓reduceIte]
    rw [hs, hw _ (by omega) (by omega)]

/-- Lane `j` of `duplex`'s input after `absorb` of `(v0, v1)` with tag `vt` at four pending: the duplexed state, the
entry first. -/
def inWAbs4 (m : MachineData) (v0 v1 vt : BitVec 64) (j : Nat) : BitVec 64 :=
  if j < 16 then (if j / 4 < 1 then [v0, v1, 0, vt].getD (j % 4) 0 else 0)
  else (lane (keccakF1600 (inp m)) j).toBitVec

def inpAbs4 (m : MachineData) (v0 v1 vt : BitVec 64) : KeccakState :=
  Vector.ofFn fun j => UInt64.ofBitVec (inWAbs4 m v0 v1 vt j.val)

/-- After `absorb` at four pending, `duplex`'s input is `inpAbs4`. -/
theorem inp_after_eq {m m' : MachineData} (hs : selfOf m' = selfOf m)
    (hl : ∀ j < 25, word m'.dmem (selfOf m + BitVec.ofNat 64 (24 + 8 * j)) = (lane (keccakF1600 (inp m)) j).toBitVec)
    (h0 : word m'.dmem (selfOf m + BitVec.ofNat 64 224) = c0Of m)
    (h1 : word m'.dmem (selfOf m + BitVec.ofNat 64 232) = c1Of m)
    (h2 : word m'.dmem (selfOf m + BitVec.ofNat 64 240) = tagOf m)
    (hc : word m'.dmem (selfOf m + BitVec.ofNat 64 320) = 1) :
    inp m' = inpAbs4 m (c0Of m) (c1Of m) (tagOf m) := by
  have hn' : nOf m' = 1 := by
    unfold nOf
    rw [hs, hc]
    rfl
  unfold inp inpAbs4
  refine congrArg Vector.ofFn (funext fun j => congrArg UInt64.ofBitVec ?_)
  have hj := j.isLt
  unfold Duplex.inW inWAbs4
  rw [hn']
  by_cases h16 : j.val < 16
  · simp only [h16, ↓reduceIte]
    by_cases hlt : j.val / 4 < 1
    · have h0' : j.val / 4 = 0 := by omega
      simp only [hlt, ↓reduceIte]
      unfold Duplex.pend
      rw [hs, h0']
      simp only [Nat.mul_zero, Nat.add_zero]
      rw [show 224 + 8 = 232 from rfl, show 224 + 16 = 240 from rfl, h0, h1, h2]
    · simp only [hlt, ↓reduceIte]
  · simp only [h16, ↓reduceIte]
    rw [hs, hl _ hj]

/-- `inpAbs` reads only `self`'s state, pending scalars and count. -/
theorem inpAbs_congr {m m' : MachineData} (hs : selfOf m' = selfOf m)
    (hw : ∀ o, 24 ≤ o → o + 8 ≤ 328 → word m'.dmem (selfOf m + BitVec.ofNat 64 o) = word m.dmem (selfOf m + BitVec.ofNat 64 o))
    (hn : nOf m < 4) (v0 v1 vt : BitVec 64) : inpAbs m' v0 v1 vt = inpAbs m v0 v1 vt := by
  have hn' : nOf m' = nOf m := by unfold nOf; rw [hs, hw 320 (by decide) (by decide)]
  unfold inpAbs
  refine congrArg Vector.ofFn (funext fun j => congrArg UInt64.ofBitVec ?_)
  have hj := j.isLt
  unfold inWAbs
  rw [hn']
  by_cases h1 : j.val < 16
  · by_cases h2 : j.val / 4 < nOf m
    · simp only [h1, h2, ↓reduceIte]
      unfold Duplex.pend
      rw [hs, hw _ (by omega) (by omega), hw _ (by omega) (by omega), hw _ (by omega) (by omega)]
    · simp only [h1, h2, ↓reduceIte]
  · simp only [h1, ↓reduceIte]
    rw [hs, hw _ (by omega) (by omega)]

section
variable [XHostV]

/-- The precondition: no challenge held, at most four scalars pending; `duplex`'s, at its entry. -/
structure Pre (m : MachineData) : Prop where
  ground : word m.dmem (selfOf m) = 0
  n4 : nOf m ≤ 4
  sMap : Mapped m.dmem (selfOf m) 328
  sNw : NoWrap (selfOf m) 328
  sp : 968 ≤ (rspOf m).toNat
  fMap : Mapped m.dmem (F m) 976
  fNw : NoWrap (F m) 976
  al : (rspOf m).toNat % 16 = 8
  df : m.df = false
  sF : Apart (selfOf m) 328 (F m) 976
  rcAt : BytesAt m.dmem (tbl rcL) rcBytes
  rcNw : NoWrap (tbl rcL) 192
  rcLo : (tbl rcL).toNat < 2 ^ 32
  rcF : Apart (tbl rcL) 192 (F m) 976
  rhoAt : BytesAt m.dmem (tbl rhoL) rhoBytes
  rhoNw : NoWrap (tbl rhoL) 100
  rhoF : Apart (tbl rhoL) 100 (F m) 976
  piAt : BytesAt m.dmem (tbl piL) piBytes
  piNw : NoWrap (tbl piL) 200
  piF : Apart (tbl piL) 200 (F m) 976
  rhoPi : Apart (tbl rhoL) 100 (tbl piL) 200

/-- The postcondition: below four pending, `(value, tag)` the next entry and the count one more; at four, the duplex
done and the entry the first; every other byte as it was but `self` and the stack; the callee-saved registers kept. -/
def Post (m m' : MachineData) : Prop :=
  (nOf m < 4 → word m'.dmem (selfOf m + BitVec.ofNat 64 (224 + 24 * nOf m)) = c0Of m ∧
    word m'.dmem (selfOf m + BitVec.ofNat 64 (232 + 24 * nOf m)) = c1Of m ∧
    word m'.dmem (selfOf m + BitVec.ofNat 64 (240 + 24 * nOf m)) = tagOf m ∧
    word m'.dmem (selfOf m + BitVec.ofNat 64 320) = BitVec.ofNat 64 (nOf m + 1) ∧
    SameOutside m.dmem m'.dmem (fun p => InRange (selfOf m + BitVec.ofNat 64 (224 + 24 * nOf m)) 24 p ∨
      InRange (selfOf m + BitVec.ofNat 64 320) 8 p ∨ InRange (F m) 968 p)) ∧
  (nOf m = 4 → (∀ j < 25, word m'.dmem (selfOf m + BitVec.ofNat 64 (24 + 8 * j)) =
      (lane (keccakF1600 (inp m)) j).toBitVec) ∧
    word m'.dmem (selfOf m + BitVec.ofNat 64 224) = c0Of m ∧ word m'.dmem (selfOf m + BitVec.ofNat 64 232) = c1Of m ∧
    word m'.dmem (selfOf m + BitVec.ofNat 64 240) = tagOf m ∧ word m'.dmem (selfOf m + BitVec.ofNat 64 320) = 1 ∧
    SameOutside m.dmem m'.dmem (fun p => InRange (selfOf m + BitVec.ofNat 64 24) 200 p ∨
      InRange (selfOf m + BitVec.ofNat 64 224) 24 p ∨ InRange (selfOf m + BitVec.ofNat 64 320) 8 p ∨
      InRange (F m) 968 p)) ∧
  SameOutside m.dmem m'.dmem (fun p => InRange (selfOf m) 328 p ∨ InRange (F m) 968 p) ∧ Saved m m'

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
  have hn5 := hpre.n4
  unfold NoWrap at s0 f0 r0 rh0 pi0
  unfold Apart at sF rF rhF piF
  have hF : (F m).toNat = (rspOf m).toNat - 968 := by
    unfold F
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp; omega)]
    simp
  have hR : F m + BitVec.ofNat 64 920 + BitVec.ofNat 64 48 = rspOf m := by
    rw [← add_ofNat_add]; exact BitVec.sub_add_cancel _ _
  have hmFr : Mapped m.dmem (F m + BitVec.ofNat 64 920) 56 := hpre.fMap.shift (by omega)
  have hl48 : (Sym.load 1 48 8).eval (Env.ofMachine m [(selfOf m, 328), (F m + BitVec.ofNat 64 920, 56)] (fun _ => 0)
      (Host.addrOf (k + 17)).toBitVec) = word m.dmem (rspOf m) := by
    rw [← hR]; exact load_eq (r := 1) rfl hmFr (by decide)
  have hR8 : F m + BitVec.ofNat 64 920 + BitVec.ofNat 64 56 = rspOf m + 8#64 := by
    rw [← hR, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc]
    exact congrArg _ (by decide)
  have hnFr : NoWrap (F m + BitVec.ofNat 64 920) 56 := hpre.fNw.shift (by omega) (by omega)
  have hsFr : Apart (selfOf m) 328 (F m + BitVec.ofNat 64 920) 56 := by
    unfold Apart; rw [toNat_add_ofNat _ _ (by omega)]; omega
  let EA := Env.ofMachine m [(selfOf m, 328), (F m + BitVec.ofNat 64 920, 56)] (fun _ => 0)
    (Host.addrOf (k + 17)).toBitVec
  have hwf : EA.WF := Env.wf_of ⟨⟨hpre.sMap, hpre.sNw⟩, ⟨hmFr, hnFr⟩, trivial⟩ (by simp [EA, hsFr])
  have hm : Match EA (SA (nOf m)) m := by
    have h0 : Match EA (init [328, 56] [(.rdi, .ptr 0 0), (.rsp, .ptr 1 48)]) m :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm,
        hR.symm.trans (eval_ptr rfl 48).symm, trivial⟩ trivial trivial trivial
    refine h0.withKnownWords fun w hw => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · refine ⟨rfl, selfOf m, 328, rfl, (hpre.sMap.shift (o := 0) (n' := 8) (by omega)), ?_⟩
      show word m.dmem (selfOf m + BitVec.ofNat 64 0) = BitVec.ofNat 64 0
      rw [BitVec.add_zero]
      exact hpre.ground
    · refine ⟨rfl, selfOf m, 328, rfl, (hpre.sMap.shift (o := 320) (n' := 8) (by omega)), ?_⟩
      show word m.dmem (selfOf m + BitVec.ofNat 64 320) = BitVec.ofNat 64 (nOf m)
      apply BitVec.eq_of_toNat_eq
      simp [nOf, selfOf]
  have hok := p_ok (nOf m) (by omega)
  unfold pOk at hok
  split at hok
  next lf hlf =>
    by_cases hn4 : nOf m < 4
    · simp only [hn4, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hok
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨hstop, hspA⟩, hcsA⟩, hp0⟩, hp1⟩, hp2⟩, hpn⟩, hwwA⟩, hrA⟩ := hok
      refine walk_then hp hlf hwf ⟨show Stop.RetOk EA k lf.stop by rw [hstop]; trivial, trivial⟩ rfl hm
        ⟨fun st' ⟨hm', _, hpc'⟩ => .done _ ?_, trivial⟩
      rw [hstop] at hpc'
      have hw : ∀ o, o + 8 ≤ 328 → word st'.data.dmem (selfOf m + BitVec.ofNat 64 o) = (loadSym lf.S.mem 0 o 8).eval EA :=
        fun o ho => hm'.word hwf (r := 0) (by rw [hrA]; rfl) rfl ho
      have hpc0 : st'.pc = Int64.ofBitVec ((Sym.load 1 48 8).eval EA) := hpc'
      have hf' : SameOutside m.dmem st'.data.dmem (fun p => InRange (selfOf m + BitVec.ofNat 64 (224 + 24 * nOf m)) 24 p ∨
          InRange (selfOf m + BitVec.ofNat 64 320) 8 p ∨ InRange (F m) 968 p) :=
        (hm'.sameOutside_within hwf hwwA).mono fun q ⟨p, hp, b, sz, hbq, h1, h2⟩ => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl
          · simp only [EA, Env.ofMachine_regions, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hbq
            obtain ⟨rfl, rfl⟩ := hbq
            dsimp only at h1 h2
            exact .inl ((inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega)).mpr
              ⟨by rw [toNat_add_ofNat _ _ (by omega)]; omega, by rw [toNat_add_ofNat _ _ (by omega)]; omega⟩)
          · simp only [EA, Env.ofMachine_regions, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hbq
            obtain ⟨rfl, rfl⟩ := hbq
            dsimp only at h1 h2
            exact .inr (.inl ((inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega)).mpr
              ⟨by rw [toNat_add_ofNat _ _ (by omega)]; omega, by rw [toNat_add_ofNat _ _ (by omega)]; omega⟩))
          · simp only [EA, Env.ofMachine_regions, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
              Prod.mk.injEq] at hbq
            obtain ⟨rfl, rfl⟩ := hbq
            dsimp only at h1 h2
            rw [toNat_add_ofNat _ _ (by omega)] at h1 h2
            exact .inr (.inr ((inRange_iff (by omega)).mpr ⟨by omega, by omega⟩))
      have hf : SameOutside m.dmem st'.data.dmem (fun p => InRange (selfOf m) 328 p ∨ InRange (F m) 968 p) :=
        hf'.mono fun p h => by
          rcases h with h | h | h
          · exact .inl (h.widen (by omega) hpre.sNw (by omega))
          · exact .inl (h.widen (by omega) hpre.sNw (by omega))
          · exact .inr h
      refine ⟨by rw [hpc0, hl48]; rfl, (hm'.regs .rsp _ hspA).trans ((eval_ptr rfl 56).trans hR8),
        fun _ => ⟨?_, ?_, ?_, ?_, hf'⟩, fun h => absurd h (by omega), hf, hm'.calleeSaved hcsA, hm'.kept hwf, hm'.df⟩
      · rw [hw _ (by omega), hp0]; rfl
      · rw [hw _ (by omega), hp1]; rfl
      · rw [hw _ (by omega), hp2]; rfl
      · rw [hw 320 (by decide), hpn]; rfl
    · have hn : nOf m = 4 := by omega
      simp only [hn4, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hok
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hstop, hdi1⟩, hsp1⟩, hbx1⟩, h121⟩, h141⟩, h151⟩, hbp1⟩, h131⟩, s16⟩, s24⟩, s32⟩, s40⟩,
        s48⟩, hww1⟩, hr1⟩ := hok
      refine walk_then hp hlf hwf ⟨show Stop.RetOk EA k lf.stop by rw [hstop]; rfl, trivial⟩ rfl hm
        ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
      rw [hstop] at hpc1
      have hk1 : Kept m.dmem st1.data.dmem := hm1.kept hwf
      have hw1' : ∀ o, o + 8 ≤ 56 → word st1.data.dmem (F m + BitVec.ofNat 64 920 + BitVec.ofNat 64 o) =
          (loadSym lf.S.mem 1 o 8).eval EA :=
        fun o ho => hm1.word hwf (r := 1) (by rw [hr1]; rfl) rfl ho
      have hf1 : SameOutside m.dmem st1.data.dmem (InRange (F m + BitVec.ofNat 64 920 + BitVec.ofNat 64 0) (48 - 0)) :=
        hm1.sameOutside_range hwf hww1 (r := 1) (sz := 56) (lo := 0) (hi := 48) rfl (hnFr.mono (by omega)) (by decide)
      simp only [BitVec.add_zero, Nat.sub_zero] at hf1
      have hs1 : selfOf st1.data = selfOf m := (hm1.regs .rdi _ hdi1).trans ((eval_ptr rfl 0).trans (BitVec.add_zero _))
      have hsp1' : rspOf st1.data = F m + BitVec.ofNat 64 920 :=
        (hm1.regs .rsp _ hsp1).trans ((eval_ptr rfl 0).trans (BitVec.add_zero _))
      have hDF : Duplex.F st1.data = F m := by
        unfold Duplex.F
        rw [hsp1', BitVec.add_sub_cancel]
      have hws : ∀ o, o + 8 ≤ 328 →
          word st1.data.dmem (selfOf m + BitVec.ofNat 64 o) = word m.dmem (selfOf m + BitVec.ofNat 64 o) :=
        fun o h2 => hf1.word fun i hi => by range_omega
      have hpreD : Duplex.Pre st1.data := by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hpre.rcNw, hpre.rcLo, ?_, ?_, hpre.rhoNw, ?_, ?_, hpre.piNw, ?_,
          hpre.rhoPi⟩ <;> try simp only [hs1, hDF]
        · unfold nOf; rw [hs1, hws 320 (by decide)]; exact hpre.n4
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
      have hinp : inp st1.data = inp m := Duplex.inp_congr hs1 (fun o _ h2 => hws o h2) hpre.n4
      rw [hinp] at hout
      have hk2 : Kept m.dmem st2.data.dmem := hk1.trans hsv2.2.1
      have hsp2' : rspOf st2.data = F m + BitVec.ofNat 64 920 + BitVec.ofNat 64 8 := hsp2.trans (by rw [hsp1'])
      have h142 : st2.data.regs.get64 .r14 = selfOf m :=
        (hsv2.1 .r14 rfl).trans ((hm1.regs .r14 _ h141).trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)))
      let EB := Env.ofMachine st2.data [(selfOf m, 328), (F m + BitVec.ofNat 64 920, 56)] (fun _ => 0) 0
      have hwf2 : EB.WF := Env.wf_of ⟨⟨hpre.sMap.of_kept hk2, hpre.sNw⟩, ⟨hmFr.of_kept hk2, hnFr⟩, trivial⟩
        (by simp [EB, hsFr])
      have hm2 : Match EB SB st2.data := by
        have h0 : Match EB (init [328, 56] [(.r14, .ptr 0 0), (.rsp, .ptr 1 8)]) st2.data :=
          match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨h142.trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm,
            hsp2'.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
        refine h0.withKnownWords fun w hw => ?_
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        subst hw
        exact ⟨rfl, selfOf m, 328, rfl, (hpre.sMap.shift (o := 320) (n' := 8) (by omega)).of_kept hk2, h320⟩
      have hokB := wB_ok
      simp only [Bool.and_eq_true, beq_iff_eq] at hokB
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hspB, hbxB⟩, h12B⟩, h14B⟩, h15B⟩, hbpB⟩, h13B⟩, q0⟩, q1⟩, q2⟩, qn⟩, hlnB⟩, hwwB⟩, hrB⟩ := hokB
      refine walk_then hp wB hwf2 (by walk_ret) hpc2 hm2 ⟨fun st3 ⟨hm3, _, hpc3⟩ => .done _ ?_, trivial⟩
      have hw3 : ∀ o, o + 8 ≤ 328 → word st3.data.dmem (selfOf m + BitVec.ofNat 64 o) = (loadSym wB.S0.mem 0 o 8).eval EB :=
        fun o ho => hm3.word hwf2 (r := 0) (by rw [hrB]; rfl) rfl ho
      have hL2' : ∀ o, o + 8 ≤ 56 → (Sym.load 1 o 8).eval EB = word st2.data.dmem (F m + BitVec.ofNat 64 920 + BitVec.ofNat 64 o) :=
        fun o ho => load_eq (r := 1) rfl (hmFr.of_kept hk2) ho
      have hslot : ∀ o, o + 8 ≤ 56 → word st2.data.dmem (F m + BitVec.ofNat 64 920 + BitVec.ofNat 64 o) =
          (loadSym lf.S.mem 1 o 8).eval EA := fun o ho => by
        rw [hf2.word fun i hi => by range_omega, hw1' o ho]
      have hf3 : SameOutside st2.data.dmem st3.data.dmem (InRange (selfOf m + BitVec.ofNat 64 224) (328 - 224)) :=
        hm3.sameOutside_range hwf2 hwwB (r := 0) (sz := 328) (lo := 224) (hi := 328) rfl hpre.sNw (by decide)
      have hf3' : SameOutside st2.data.dmem st3.data.dmem (fun q => InRange (selfOf m + BitVec.ofNat 64 224) 24 q ∨
          InRange (selfOf m + BitVec.ofNat 64 320) 8 q) :=
        (hm3.sameOutside_within hwf2 hwwB).mono fun q ⟨p, hp, b, sz, hbq, h1, h2⟩ => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl <;>
            simp only [EB, Env.ofMachine_regions, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hbq <;>
            obtain ⟨rfl, rfl⟩ := hbq
          · dsimp only at h1 h2
            exact .inl ((inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega)).mpr
              ⟨by rw [toNat_add_ofNat _ _ (by omega)]; omega, by rw [toNat_add_ofNat _ _ (by omega)]; omega⟩)
          · dsimp only at h1 h2
            exact .inr ((inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega)).mpr
              ⟨by rw [toNat_add_ofNat _ _ (by omega)]; omega, by rw [toNat_add_ofNat _ _ (by omega)]; omega⟩)
      have hpc3' : st3.pc = Int64.ofBitVec ((Sym.load 1 48 8).eval EB) := hpc3
      have hpcR : st3.pc = retOf m := by rw [hpc3', hL2' 48 (by decide), hslot 48 (by decide), s48, hl48]; rfl
      refine ⟨hpcR, (hm3.regs .rsp _ hspB).trans ((eval_ptr rfl 56).trans hR8),
        fun h => absurd hn (by omega), fun _ => ⟨fun j hj => ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
      · rw [hw3 _ (by omega), beq_iff_eq.mp (List.all_eq_true.mp hlnB j (List.mem_range.mpr hj)),
          show (Sym.load 0 (24 + 8 * j) 8).eval EB = word st2.data.dmem (selfOf m + BitVec.ofNat 64 (24 + 8 * j)) from
            load_eq (r := 0) rfl (hpre.sMap.of_kept hk2) (by omega)]
        exact hout j hj
      · rw [hw3 224 (by decide), q0]
        exact (hsv2.1 .r12 rfl).trans (hm1.regs .r12 _ h121)
      · rw [hw3 232 (by decide), q1]
        exact (hsv2.1 .r15 rfl).trans (hm1.regs .r15 _ h151)
      · rw [hw3 240 (by decide), q2]
        exact (hsv2.1 .rbx rfl).trans (hm1.regs .rbx _ hbx1)
      · rw [hw3 320 (by decide), qn]; rfl
      · refine (hf1.trans (hf2.trans hf3')).mono fun p h => ?_
        rcases h with h | (h | h | h) | h | h
        · exact .inr (.inr (.inr ((show InRange (F m + BitVec.ofNat 64 920) 48 p from h).widen (by omega)
            (hpre.fNw.mono (by omega)) (by omega))))
        · exact .inl h
        · exact .inr (.inr (.inl h))
        · exact .inr (.inr (.inr (h.mono (by omega))))
        · exact .inr (.inl h)
        · exact .inr (.inr (.inl h))
      · refine (hf1.trans (hf2.trans hf3)).mono fun p h => ?_
        rcases h with h | (h | h | h) | h
        · exact .inr ((show InRange (F m + BitVec.ofNat 64 920) 48 p from h).widen (by omega) (hpre.fNw.mono
            (by omega)) (by omega))
        · exact .inl (h.widen (by omega) hpre.sNw (by omega))
        · exact .inl (h.widen (by omega) hpre.sNw (by omega))
        · exact .inr (h.mono (by omega))
        · exact .inl (h.widen (by omega) hpre.sNw (by omega))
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
  next => exact absurd hok Bool.false_ne_true

end

end

end X86.Pilot.SpongeAbsorb
