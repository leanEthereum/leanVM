module

public import NativeRustcVmX64.Top.Verify.Exec
public import NativeRustcVmX64.Top.Seed
public import NativeRustcVmX64.Rodata.Keccak
public import NativeRustcVm.Arrays.ReadLemmas
public import Bridge.NativeRustcVmX64.Code.Vm.Verify.Names
public meta import NativeRustcVmX64.Top.Verify.Exec

/-!
# `verify` on x86-64

**`verify_spec`**: rustc's `verify` meets `VerifyPre` and `VerifyPost` using the contracts of
`seed`, `memcpy` and `verify_execution`. The prologue copies the IV and saves the Work address.
After `seed`, `b1` copies the initial lanes into the `TState` and `b2` initializes its remaining
fields. The verifier then runs the walk and returns its success bit only if the proof was consumed.
-/

namespace NativeRustcVmX64.Top.Verify

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.Verify NativeRustcVmX64.Transcript
open NativeRustcVm.Transcript NativeRustcVmX64.Top NativeVm.Model
open NativeRustcVm (wordsOf wordOf)
open NativeRustcVm.Top (workAreaBytes)

@[expose] public section

/-- The frame's base. -/
abbrev fb (m0 : MachineData) : BitVec 64 := stackBelow m0 1056

/-- The `TState`'s address. -/
abbrev tOf (m0 : MachineData) : BitVec 64 := off (fb m0) 56

/-- Temporary lanes of the seeded sponge. -/
abbrev seedOf (m0 : MachineData) : BitVec 64 := off (fb m0) 784

/-- The public input's words at the entry. -/
def pubOf (m0 : MachineData) : Vector UInt64 4 :=
  Vector.ofFn fun i ↦ wordOf m0.dmem (reg m0 .rdx + BitVec.ofNat 64 (8 * i.val))

/-- The program at the entry. -/
abbrev progE (m0 : MachineData) : NativeVm.Model.Program := progOf m0 (reg m0 .rdi) (reg m0 .rsi)

/-- The transcript's first state: the seed's sponge, the proof's bytes, no root. -/
def start (p : NativeVm.Model.Program) (P : Vector UInt64 4) (bytes : List UInt8) : TState :=
  ⟨⟨seed p.iv P, #[], none⟩, bytes, #[]⟩

/-- The stack's bottom: the `18720` bytes below the entry's RSP start here. -/
def sb (m0 : MachineData) : Nat := (stackBelow m0 18720).toNat

end

public section

theorem sb_eq (m0 : MachineData) : (stackBelow m0 18720).toNat = sb m0 := rfl

theorem verifyStack_eq : verifyStack = 18720 := rfl

theorem slots_le : ∀ p ∈ slots, p.1 + 8 ≤ 1056 := by native_decide
theorem slots_ge : ∀ p ∈ slots, 1008 ≤ p.1 := by native_decide
theorem slots_cs : ∀ p ∈ slots, calleeSaved p.2 = true := by native_decide

theorem wordsAt_pubOf {m0 : MachineData} (h : NativeRustcVm.Mapped m0.dmem (reg m0 .rdx) 32) :
    NativeRustcVm.WordsAt m0.dmem (reg m0 .rdx) (pubOf m0).toList := by
  refine NativeRustcVm.wordsAt_iff.mpr fun i hi ↦ ?_
  have hi4 : i < 4 := by simpa using hi
  simp only [pubOf, Vector.toList_ofFn, List.getElem_ofFn]
  exact NativeRustcVm.wordAt_of_mapped (NativeRustcVm.Mapped.sub h (by omega))

theorem pubOf_eq {m0 : MachineData} {P : Vector UInt64 4}
    (h : NativeRustcVm.WordsAt m0.dmem (reg m0 .rdx) P.toList) : P = pubOf m0 := by
  apply Vector.ext
  intro i hi
  have hw := NativeRustcVm.WordsAt.getElem h (i := i) (by simpa using hi)
  simp only [pubOf, Vector.getElem_ofFn]
  rw [NativeRustcVm.wordOf_of_wordAt hw]
  simp

/-- The IV of a program read in place: its first four words. -/
theorem iv_progOf (m : MachineData) (p n : BitVec 64) (hn : 4 ≤ n.toNat) :
    (progOf m p n).iv.toList = wordsOf m.dmem p 4 := by
  have hl : (wordsOf m.dmem p n.toNat).length = n.toNat := by simp [wordsOf]
  have g : ∀ i < 4, (progOf m p n).words.getD i 0 = wordOf m.dmem (p + BitVec.ofNat 64 (8 * i)) :=
    fun i hi ↦ by
      simp only [progOf, Array.getD_eq_getD_getElem?, List.getElem?_toArray]
      rw [List.getElem?_eq_getElem (by omega), Option.getD_some, NativeRustcVm.getElem_wordsOf]
  simp only [Program.iv, Vector.toList_mk, g 0 (by native_decide), g 1 (by native_decide),
    g 2 (by native_decide), g 3 (by native_decide)]
  simp [wordsOf, List.range_succ]

/-- The low byte of the epilogue's RAX: AL `and` the zero test's `bool`. -/
theorem raxSym_ok (x y : BitVec 64) (b e : Bool) (hx : x.toNat % 256 = (okWord b).toNat) :
    (BinOp.apply .merge .W8 x (BinOp.apply .and .W8 x (BinOp.apply .merge .W8 y
      (if e then BitVec.ofNat 64 1 else BitVec.ofNat 64 0)))).toNat % 256 =
      (okWord (b && e)).toNat := by
  have hL : low .W8 x = BitVec.ofNat 8 (okWord b).toNat := by
    apply BitVec.eq_of_toNat_eq
    rw [toNat_low, BitVec.toNat_ofNat, ← hx]
    have : (okWord b).toNat < 256 := by cases b <;> native_decide
    show x.toNat % 256 = x.toNat % 256 % 256
    omega
  have key : ∀ z : BitVec 64, (BinOp.apply .merge .W8 x z).toNat % 256 = (low .W8 z).toNat := by
    intro z
    have h := congrArg BitVec.toNat (low8_replaceLow x (low .W8 z))
    rw [toNat_low] at h
    exact h
  rw [key]
  simp only [BinOp.apply, low_ext, low8_replaceLow, hL]
  cases b <;> cases e <;> native_decide


section
variable [Labels]

/-- The walk's run from the first state. -/
@[expose] def run (m0 : MachineData) (bytes : List UInt8) : Option (Unit × TState) :=
  (verifyExecution (progE m0) (pubOf m0)).run (start (progE m0) (pubOf m0) bytes)

/-- After `seed` or after copying the lanes into the `TState`. -/
structure SA (m0 d : MachineData) (lanes : BitVec 64) : Prop where
  frame : Frame m0 1056 Verify.slots 8 d
  same : NativeRustcVm.SameOutside m0.dmem d.dmem
    (NativeRustcVm.InRange (stackBelow m0 18720) 18720)
  rbx : reg d .rbx = seedOf m0
  rbp : reg d .rbp = reg m0 .r8
  r12 : reg d .r12 = reg m0 .rdi
  r13 : reg d .r13 = reg m0 .rcx
  r14 : reg d .r14 = reg m0 .rdx
  r15 : reg d .r15 = reg m0 .rsi
  seed : NativeRustcVm.WordsAt d.dmem lanes (seed (progE m0).iv (pubOf m0)).toList
  work : NativeRustcVm.WordAt d.dmem (off (fb m0) 16) (UInt64.ofBitVec (reg m0 .r9))

/-- After `verify_execution`: the frame, the memory changed only in the stack and the working
area, the walk's success in AL, its last state in the `TState`. -/
structure SB (a : NativeRustcVm.Region) (bytes : List UInt8) (m0 d : MachineData) : Prop where
  frame : Frame m0 1056 Verify.slots 8 d
  same : NativeRustcVm.SameOutside m0.dmem d.dmem
    (fun q ↦ NativeRustcVm.InRange (stackBelow m0 18720) 18720 q ∨
      NativeRustcVm.InRange (reg m0 .r9) 801568 q)
  ok : OkAl d (run m0 bytes).isSome
  next : NextAt d.dmem (tOf m0) a (run m0 bytes)

end


section
variable [Labels]

/-- Before `verify_execution`: the frame, RSP at offset `0`, the memory changed only in the stack,
its arguments in place, the `TState` representing the first state. -/
structure SB0 (a : NativeRustcVm.Region) (bytes : List UInt8) (m0 d : MachineData) : Prop where
  frame : Frame m0 1056 Verify.slots 0 d
  same : NativeRustcVm.SameOutside m0.dmem d.dmem
    (NativeRustcVm.InRange (stackBelow m0 18720) 18720)
  rdi : reg d .rdi = tOf m0
  rsi : reg d .rsi = reg m0 .rdi
  rdx : reg d .rdx = reg m0 .rsi
  rcx : reg d .rcx = reg m0 .rdx
  r8 : reg d .r8 = reg m0 .r9
  tst : TStateAt d.dmem (tOf m0) a (start (progE m0) (pubOf m0) bytes)

end

/-- A byte of an area apart from the stack is not in it. -/
theorem notin_stack {A N q i n L s : Nat} (hA : s + (18720 + 8) ≤ A ∨ A + N ≤ s) (hlo : A ≤ q)
    (hhi : q + n ≤ A + N) (hi : i < n) (h : s ≤ q + i ∧ q + i < s + L) (hL : L ≤ 18720 := by native_decide) :
    False := by
  omega

variable [Host] {k : Nat}

/-- **The first state**: after `b1`, the `TState` in the frame represents `start`. -/
theorem tstateAt_start {m0 d st : MachineData} {ret : BitVec 64}
    (hm : Match (frameEnv m0 d 1056 [] (fun _ ↦ 0) ret) (after b2 bodyS) st)
    {a : NativeRustcVm.Region} {bytes : List UInt8} {p : NativeVm.Model.Program} {P : Vector UInt64 4}
    (hseed : NativeRustcVm.WordsAt st.dmem (tOf m0) (seed p.iv P).toList)
    (hq : reg d .r13 ≠ 0) (hlen : (reg d .rbp).toNat = bytes.length)
    (hbytes : NativeRustcVm.BytesAt st.dmem (reg d .r13) bytes)
    (hin : InArea a (reg d .r13) bytes.length) (hend : a.addr.toNat + a.size < 2 ^ 64)
    (hf : Footprint st.dmem (tOf m0) a) :
    TStateAt st.dmem (tOf m0) a (start p P bytes) := by
  obtain ⟨-, -, z1, z2, z3, w1, w2, -⟩ := ok_b2
  have e0 : UInt64.ofBitVec ((Sym.lit 0).eval (frameEnv m0 d 1056 [] (fun _ ↦ 0) ret)) = 0 := rfl
  have zw : ∀ o, (∀ i < 8, findWrite 0 (o + i) (after b2 bodyS).mem = some (.lit 0, i)) →
      o + 8 ≤ 1064 → NativeRustcVm.WordAt st.dmem (off (fb m0) o) 0 := fun o h ho ↦ by
    have := wordAt_write (r := 0) (b := fb m0) (sz := 1064) (o := o) hm rfl ho h
    rwa [e0] at this
  have w1' := wordAt_write (r := 0) (b := fb m0) (sz := 1064) (o := 424) hm rfl (by native_decide) w1
  have w2' := wordAt_write (r := 0) (b := fb m0) (sz := 1064) (o := 432) hm rfl (by native_decide) w2
  have er13 : (Sym.reg .r13).eval (frameEnv m0 d 1056 [] (fun _ ↦ 0) ret) = reg d .r13 := rfl
  have erbp : (Sym.reg .rbp).eval (frameEnv m0 d 1056 [] (fun _ ↦ 0) ret) = reg d .rbp := rfl
  rw [er13] at w1'
  rw [erbp] at w2'
  have hl : UInt64.ofBitVec (reg d .rbp) = bytes.length.toUInt64 := by
    apply UInt64.toNat.inj
    rw [UInt64.toNat_ofBitVec, hlen, Nat.toUInt64_eq, UInt64.toNat_ofNat',
      Nat.mod_eq_of_lt (by rw [← hlen]; exact (reg d .rbp).isLt)]
  rw [hl] at w2'
  refine ⟨hf, hend, ⟨hseed, Nat.zero_le _, ?_, fun i h ↦ absurd h (Nat.not_lt_zero _), ?_⟩,
    ⟨reg d .r13, hq, ?_, ?_, hbytes, hin⟩, Nat.zero_le _, ?_,
    fun i h ↦ absurd h (Nat.not_lt_zero _)⟩
  · rw [off_off]; exact zw 384 z1 (by native_decide)
  · show NativeRustcVm.WordAt st.dmem (off (tOf m0) 336) 0
    rw [off_off]; exact zw 392 z2 (by native_decide)
  · rw [off_off]; exact w1'
  · rw [off_off, off_off]; exact w2'
  · rw [off_off]; exact zw 776 z3 (by native_decide)

/-- **`verify` up to `seed`.** -/
theorem stageA (hp : Placed code k)
    (hseed : Spec (Labels.label NativeRustcVmX64.Vm.Seed.entryLabel) SeedPre SeedPost)
    {a : NativeRustcVm.Region} {bytes : List UInt8} {m0 : MachineData}
    (hpre : VerifyPre a bytes m0) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = Host.addrOf (k + NativeRustcVmX64.Vm.Verify.b1Offset) ∧
      SA m0 st.data (seedOf m0)) ⟨m0, Host.addrOf (k + NativeRustcVmX64.Vm.Verify.b0Offset)⟩ := by
  obtain ⟨hst, hrod, hhdr, hn32, hq0, hlen, hbytes, hinA, hend, ⟨haM, haN⟩, ⟨hpM, hpN⟩,
    ⟨hpubM, hpubN⟩, ⟨hwM, hwN⟩, hdis, hdis', hapR, hgot⟩ := hpre
  dsimp only at haM haN hpM hpN hpubM hpubN hwM hwN
  have hS := verifyStack_eq
  have hss : seedStack = 704 := rfl
  have hVE : verifyExecutionStack = 17664 := rfl
  have hhdr' : 5 ≤ (reg m0 .rsi).toNat := hhdr
  have hn : 18720 ≤ (rspOf m0).toNat := by have := hst.1; omega
  have h8 := hst.2.1
  have hR : (rspOf m0).toNat = sb m0 + 18720 := by rw [← sb_eq, stackBelow_toNat hn]; omega
  have hfnw := frame_noWrap (F := 1056) hst (by omega)
  have hBn : (fb m0).toNat = sb m0 + 17664 := by
    rw [stackBelow_toNat (by omega)]; omega
  have hBn' : (stackBelow m0 1056).toNat = sb m0 + 17664 := hBn
  have hoff : ∀ j, j < 1064 → (off (fb m0) j).toNat = sb m0 + 17664 + j := fun j hj ↦ by
    rw [toNat_off (by omega), hBn]
  have hT : (tOf m0).toNat = sb m0 + 17720 := by rw [hoff 56 (by native_decide)]
  have hpN' : (reg m0 .rdi).toNat + 8 * (reg m0 .rsi).toNat ≤ 2 ^ 64 := hpN
  have hpubN' : (reg m0 .rdx).toNat + 32 ≤ 2 ^ 64 := hpubN
  have hwab : workAreaBytes = 801568 := by rw [workAreaBytes, NativeVm.Entry.workWords_val]
  have hwN' : (reg m0 .r9).toNat + 801568 ≤ 2 ^ 64 := hwab ▸ hwN
  have haN' : a.addr.toNat + a.size ≤ 2 ^ 64 := haN
  simp only [NativeRustcVm.disjoint_cons_iff, List.forall_mem_cons, List.mem_nil_iff,
    false_implies, implies_true, NativeRustcVm.disjoint_nil, and_true, NativeRustcVm.Apart, stackR,
    hS, sb_eq] at hdis hdis'
  obtain ⟨⟨hSa, hSpub, hSw⟩, ⟨hapub, haw⟩, hpubw⟩ := hdis
  obtain ⟨⟨-, hSp⟩, hwp⟩ := hdis'
  rw [hwab] at hSw haw hpubw hwp
  have hrc := hrod.rcAt
  have hrcN := hrc.2.1
  have hrcA := hrc.2.2
  unfold NativeRustcVm.Apart at hrcA
  unfold NativeRustcVm.NoWrap at hrcN
  rw [hS, sb_eq] at hrcA
  have hFm : ∀ d : MachineData, Kept m0.dmem d.dmem →
      NativeRustcVm.Mapped d.dmem (fb m0) (1056 + 8) :=
    fun d hk ↦ Mapped.keeps (frame_mapped hst (by omega)) hk
  have hstk : ∀ q, sb m0 ≤ q.toNat → q.toNat < sb m0 + 18720 →
      NativeRustcVm.InRange (stackBelow m0 18720) 18720 q := by
    intro q h1 h2
    rw [inR (by unfold NativeRustcVm.NoWrap; rw [sb_eq]; omega), sb_eq]
    omega
  have hstk' : ∀ q, NativeRustcVm.InRange (stackBelow m0 18720) 18720 q →
      sb m0 ≤ q.toNat ∧ q.toNat < sb m0 + 18720 := by
    intro q h
    rw [inR (by unfold NativeRustcVm.NoWrap; rw [sb_eq]; omega), sb_eq] at h
    exact h
  -- `b0`: the prologue, the IV, `call seed`.
  have hpM32 : NativeRustcVm.Mapped m0.dmem (reg m0 .rdi) 32 := fun i hi ↦ hpM i (by omega)
  have hwf0 : (frameEnv m0 m0 1056 [(reg m0 .rdi, 32)] (fun _ ↦ 0)
      (Host.addrOf (k + NativeRustcVmX64.Vm.Verify.b0Offset + b0.length)).toBitVec).WF :=
    frame_wf ⟨frame_mapped hst (by omega), hfnw⟩
      (fun x hx ↦ by
        rw [List.mem_singleton] at hx
        subst hx
        exact ⟨hpM32, by unfold NativeRustcVm.NoWrap; dsimp only; omega⟩)
      (List.pairwise_pair.mpr (by unfold NativeRustcVm.Apart; dsimp only; rw [hBn']; omega))
  refine exec_then (b0_in_code.trans hp.1 (List.cons_ne_nil _ _)) exit_b0 hwf0 (fun _ _ ↦ rfl)
    (match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨match_rsp, known_ptr (i := 1) rfl rfl, trivial⟩
      trivial trivial trivial) fun st1 hm1 hpc1 ↦ ?_
  obtain ⟨hpro, hw1, hiv1, hrdi1, hrsi1, hrdx1, hrbx1, hwk1, hrbp1, hr121, hr131, hr141, hr151⟩ := ok_b0
  have hf1 : Frame m0 1056 slots 0 st1.data :=
    Frame.of_prologue Frame.entry hwf0 hm1 hpro slots_le slots_cs
  have hs1 : NativeRustcVm.SameOutside m0.dmem st1.data.dmem
      (NativeRustcVm.InRange (fb m0) 1056) :=
    sameOutside_low hwf0 hm1 (r := 0) rfl (by native_decide) hw1
  have hs1' : ∀ q, NativeRustcVm.InRange (fb m0) 1056 q →
      sb m0 + 17664 ≤ q.toNat ∧ q.toNat < sb m0 + 18720 := fun q h ↦ by
    rw [inR (by unfold NativeRustcVm.NoWrap; omega), hBn] at h
    omega
  have hsp1 : rspOf st1.data = fb m0 := by rw [hf1.sp, off_zero]
  have eRdi1 : reg st1.data .rdi = seedOf m0 := (hm1.regs .rdi _ hrdi1).trans (eval_ptr0 784)
  have eRsi1 : reg st1.data .rsi = off (fb m0) 24 := (hm1.regs .rsi _ hrsi1).trans (eval_ptr0 24)
  have eRdx1 : reg st1.data .rdx = reg m0 .rdx := hm1.regs .rdx _ hrdx1
  have hrc1 : ∀ i < 192, st1.data.dmem.get? (rcAddr + BitVec.ofNat 64 i) =
      m0.dmem.get? (rcAddr + BitVec.ofNat 64 i) :=
    rc_keep hs1 fun q hq h ↦ by
      have := hs1' q hq
      rw [inR (by unfold NativeRustcVm.NoWrap; omega)] at h
      omega
  have hiv : NativeRustcVm.WordsAt st1.data.dmem (off (fb m0) 24) (progE m0).iv.toList :=
    Seed.copied hm1 rfl (by native_decide) hiv1 fun q hq ↦ by
      have hw4 := NativeRustcVm.wordsAt_of_mapped (n := 4) hpM32
      rw [← iv_progOf m0 (reg m0 .rdi) (reg m0 .rsi) (by omega)] at hw4
      exact load_ofMachine (r := 1) rfl ((NativeRustcVm.wordsAt_iff.mp hw4) q hq)
  have hpub1 : NativeRustcVm.WordsAt st1.data.dmem (reg m0 .rdx) (pubOf m0).toList := by
    refine (wordsAt_pubOf hpubM).of_sameOutside hs1 fun i hi h ↦ ?_
    rw [NativeRustcVm.length_wordsBytes, Vector.length_toList] at hi
    have := hs1' _ h
    rw [NativeRustcVm.toNat_add_ofNat (by omega)] at this
    omega
  have hsb1 : (stackBelow st1.data 704).toNat = sb m0 + 16960 := by
    rw [stackBelow_callee hsp1 (by omega), stackBelow_toNat (by omega)]
    omega
  have hgk : ∀ {d : MachineData},
      NativeRustcVm.SameOutside m0.dmem d.dmem (NativeRustcVm.InRange (stackBelow m0 18720) 18720) →
      ∀ l ∈ ["memcpy", "memset"], ∀ i < 8,
        d.dmem.get? (gotAddr l + BitVec.ofNat 64 i) =
          m0.dmem.get? (gotAddr l + BitVec.ofNat 64 i) := fun {d} hsame ↦ by
    apply NativeRustcVmX64.GotAt.unchanged_stack hgot hst
    rw [hS]
    exact hsame
  have hsame1 : NativeRustcVm.SameOutside m0.dmem st1.data.dmem
      (NativeRustcVm.InRange (stackBelow m0 18720) 18720) := fun q hq ↦
    hs1 q fun h ↦ hq (by have := hs1' q h; exact hstk q (by omega) (by omega))
  have hpre1 : SeedPre st1.data := by
    unfold SeedPre
    simp only [eRdi1, eRsi1, eRdx1, NativeRustcVm.Region.Ok]
    refine ⟨stackOk_callee hst hf1.kept hsp1 (by omega), RcAt.callee hrc hrc1 hsp1 hn (by omega),
      ⟨mapped_off (hFm _ hf1.kept) (by native_decide), by unfold NativeRustcVm.NoWrap; rw [hoff 24 (by native_decide)]; omega⟩,
      ⟨Mapped.keeps hpubM hf1.kept, hpubN⟩,
      ⟨mapped_off (hFm _ hf1.kept) (by native_decide), by unfold NativeRustcVm.NoWrap; rw [hoff 784 (by native_decide)]; omega⟩,
      List.pairwise_pair.mpr ?_, List.pairwise_pair.mpr ?_, List.pairwise_pair.mpr ?_, ?_⟩
    · show NativeRustcVm.Apart _ _ _ _
      unfold NativeRustcVm.Apart
      simp only [stackR, hss, hsb1, hoff 24 (by native_decide)]
      omega
    · show NativeRustcVm.Apart _ _ _ _
      unfold NativeRustcVm.Apart
      simp only [stackR, hss, hsb1]
      omega
    · show NativeRustcVm.Apart _ _ _ _
      unfold NativeRustcVm.Apart
      simp only [stackR, hss, hsb1, show (seedOf m0).toNat = sb m0 + 17664 + 784 from hoff 784 (by native_decide)]
      omega
    · apply NativeRustcVmX64.GotAt.callee hgot (hgk hsame1)
      · rw [hS, sb_eq, hss, hsb1]
        omega
      · rw [hS, sb_eq, hss, hsb1]
        omega
      · intro p hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl
        · refine ⟨(stackBelow m0 verifyStack, verifyStack + 8), by simp, ?_, ?_⟩ <;>
            simp only [hS, sb_eq, show (seedOf m0).toNat = sb m0 + 17664 + 784 from hoff 784 (by native_decide)] <;> omega
        · refine ⟨(stackBelow m0 verifyStack, verifyStack + 8), by simp, ?_, ?_⟩ <;>
            simp only [hS, sb_eq, hoff 24 (by native_decide)] <;> omega
        · exact ⟨(reg m0 .rdx, 32), by simp, Nat.le_refl _, Nat.le_refl _⟩
        · exact ⟨(rcAddr, 192), by simp [rc_mem_rodataAreas], Nat.le_refl _, Nat.le_refl _⟩
  refine call_then hpc1 hseed hpre1 fun st2 hpc2 hrsp2 hpost2 ↦ ?_
  obtain ⟨hout2, hs2, hsv2⟩ := hpost2
  simp only [eRdi1, eRsi1, eRdx1] at hout2 hs2
  have hR2 : ∀ q, (NativeRustcVm.InRange (seedOf m0) 200 q ∨
      NativeRustcVm.InRange (stackBelow st1.data seedStack) seedStack q) →
      sb m0 + 16960 ≤ q.toNat ∧ q.toNat < sb m0 + 17664 + 984 := by
    rintro q (h | h)
    · rw [inR (by unfold NativeRustcVm.NoWrap; rw [hoff 784 (by native_decide)]; omega), hoff 784 (by native_decide)] at h
      omega
    · rw [hss, inR (by unfold NativeRustcVm.NoWrap; omega), hsb1] at h
      omega
  have hf2 : Frame m0 1056 slots 8 st2.data :=
    Frame.call_low hf1 hsv2 hrsp2 hs2 (fun q h ↦ Or.inl (by
        have := hR2 q h
        rw [hBn']
        omega)) (L := 984)
      (fun p hp ↦ by have := slots_ge p hp; omega) (by native_decide) hfnw slots_le
  have hsame2 : NativeRustcVm.SameOutside m0.dmem st2.data.dmem
      (NativeRustcVm.InRange (stackBelow m0 18720) 18720) := fun q hq ↦ by
    rw [hs2 q fun h ↦ hq (by have := hR2 q h; exact hstk q (by omega) (by omega))]
    exact hsame1 q hq
  have hseed2 := hout2 _ _ hiv hpub1
  have hwk := wordAt_write (r := 0) (b := fb m0) (sz := 1064) (o := 16) hm1 rfl (by native_decide) hwk1
  change NativeRustcVm.WordAt st1.data.dmem (off (fb m0) 16) (UInt64.ofBitVec (reg m0 .r9)) at hwk
  have hwk2 : NativeRustcVm.WordAt st2.data.dmem (off (fb m0) 16) (UInt64.ofBitVec (reg m0 .r9)) := by
    refine hwk.of_sameOutside hs2 fun i hi h ↦ ?_
    rw [NativeRustcVm.length_wordBytes] at hi
    have hni : (off (fb m0) 16 + BitVec.ofNat 64 i).toNat = sb m0 + 17664 + 16 + i := by
      rw [toNat_off (by rw [hoff 16 (by native_decide)]; omega),
        hoff 16 (by native_decide)]
    rcases h with h | h
    · rw [inR (by unfold NativeRustcVm.NoWrap; rw [hoff 784 (by native_decide)]; omega), hoff 784 (by native_decide), hni] at h
      omega
    · rw [hss, inR (by unfold NativeRustcVm.NoWrap; omega), hsb1, hni] at h
      omega
  refine .done _ ⟨hpc2.trans rfl, hf2, hsame2,
    (hsv2.1 .rbx rfl).trans ((hm1.regs .rbx _ hrbx1).trans (eval_ptr0 784)),
    (hsv2.1 .rbp rfl).trans (hm1.regs .rbp _ hrbp1),
    (hsv2.1 .r12 rfl).trans ((hm1.regs .r12 _ hr121).trans (eval_ptr (i := 1) rfl)),
    (hsv2.1 .r13 rfl).trans (hm1.regs .r13 _ hr131), (hsv2.1 .r14 rfl).trans (hm1.regs .r14 _ hr141),
    (hsv2.1 .r15 rfl).trans (hm1.regs .r15 _ hr151), hseed2, hwk2⟩

/-- The compiler copies the first 224 bytes of the sponge initialization from a temporary. -/
private theorem stageCopy (hp : Placed code k)
    (hmemcpy : Spec (Labels.label NativeRustcVmX64.Vm.Memcpy.entryLabel) MemcpyPre MemcpyPost)
    {a : NativeRustcVm.Region} {bytes : List UInt8} {m0 : MachineData}
    (hpre : VerifyPre a bytes m0) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + b1Offset)) (h : SA m0 st.data (seedOf m0)) :
    Eventually (step1 Host.exe) (fun st' ↦
      st'.pc = Host.addrOf (k + b2Offset) ∧ SA m0 st'.data (tOf m0)) st := by
  have hst := hpre.1
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hgot⟩ := hpre
  have hn : 18720 ≤ (rspOf m0).toNat := hst.1
  have h8 := hst.2.1
  have hR : (rspOf m0).toNat = sb m0 + 18720 := by
    rw [← sb_eq, stackBelow_toNat hn]
    omega
  have hF : (fb m0).toNat = sb m0 + 17664 := by
    rw [stackBelow_toNat (by omega)]
    omega
  have hfnw := frame_noWrap (F := 1056) hst (by native_decide)
  have hoff : ∀ j, j < 1064 → (off (fb m0) j).toNat = sb m0 + 17664 + j := fun j hj ↦ by
    rw [toNat_off (by omega), hF]
  have hFm : ∀ d : MachineData, Kept m0.dmem d.dmem →
      NativeRustcVm.Mapped d.dmem (fb m0) 1064 :=
    fun d hk ↦ Mapped.keeps (frame_mapped hst (by native_decide)) hk
  have hstack : ∀ q, sb m0 ≤ q.toNat → q.toNat < sb m0 + 18720 →
      NativeRustcVm.InRange (stackBelow m0 18720) 18720 q := by
    intro q hlo hhi
    rw [inR (by unfold NativeRustcVm.NoWrap; rw [sb_eq]; omega), sb_eq]
    omega
  have hslot : "memcpy" ∈ (["memcpy", "memset"] : List Label) := by simp
  have hap : NativeRustcVm.Apart (gotAddr "memcpy") 8 (fb m0) 1064 := by
    have hs := (hgot.1 "memcpy" hslot).2.2.1
    change NativeRustcVm.Apart (gotAddr "memcpy") 8 (stackBelow m0 18720) 18728 at hs
    unfold NativeRustcVm.Apart at hs ⊢
    rw [sb_eq] at hs
    rw [hF]
    omega
  let e := frameEnv m0 st.data 1056 [(gotAddr "memcpy", 8)] (fun _ ↦ 0)
    (Host.addrOf (k + b1Offset + b1.length)).toBitVec
  have hwf : e.WF := frame_wf ⟨hFm _ h.frame.kept, hfnw⟩
    (by
      intro x hx
      obtain rfl := List.mem_singleton.mp hx
      exact ⟨Mapped.keeps (hgot.mapped hslot) h.frame.kept, (hgot.1 "memcpy" hslot).2.1⟩)
    (List.pairwise_pair.mpr hap.symm)
  have hm : Match e copyS st.data := by
    apply Match.withKnownBytes
    · exact match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨h.frame.rsp_eval, trivial⟩ trivial trivial
        ⟨(BitVec.add_zero _).symm, trivial⟩
    · intro i hi
      have hb := (NativeRustcVmX64.GotAt.unchanged_stack hgot hst h.same "memcpy" hslot i hi).trans
        (hgot.byte hslot hi)
      simpa [e, frameEnv, Env.base, Sym.eval] using hb
  refine exec_at (infix_of b1_in_code (by simp [b1]) hp) exit_b1 hwf (fun _ _ ↦ rfl)
    hpc hm fun st1 hm1 hpc1 ↦ ?_
  obtain ⟨hmid, hmem, hrdi, hrsi, hrdx, hregs⟩ := ok_b1
  have hf1 := Frame.of_block h.frame hwf hm1 hmid slots_le
  have hsp1 : rspOf st1.data = fb m0 := by rw [hf1.sp, off_zero]
  let changed := Touch (fb m0) 1064 (fun j ↦ j < 8 ∨ 984 ≤ j ∧ j < 1008)
  have hs1 : NativeRustcVm.SameOutside st.data.dmem st1.data.dmem changed :=
    sameOutside_W hwf hm1 (r := 0) rfl fun w hw ↦ by
      obtain ⟨hr, hb⟩ := hmem w hw
      exact ⟨hr, by omega, fun j h1 h2 ↦ by omega⟩
  have hs1' : ∀ q, changed q → NativeRustcVm.InRange (stackBelow m0 18720) 18720 q := by
    rintro q ⟨j, hj, hj', rfl⟩
    apply hstack <;> rw [hoff j hj] <;> omega
  have eRdi : reg st1.data .rdi = tOf m0 := (hm1.regs .rdi _ hrdi).trans (eval_ptr0 56)
  have eRsi : reg st1.data .rsi = seedOf m0 := (hm1.regs .rsi _ hrsi).trans h.rbx
  have eRdx : (reg st1.data .rdx).toNat = 224 := by
    rw [show reg st1.data .rdx = _ from hm1.regs .rdx _ hrdx]
    rfl
  have ht : (tOf m0).toNat = sb m0 + 17664 + 56 := hoff 56 (by native_decide)
  have hs : (seedOf m0).toNat = sb m0 + 17664 + 784 := hoff 784 (by native_decide)
  have hcopy : MemcpyPre st1.data := by
    unfold MemcpyPre
    simp only [eRdi, eRsi, eRdx]
    refine ⟨stackOk_callee hst hf1.kept hsp1 (by native_decide), mapped_off (hFm _ hf1.kept) (by native_decide),
      mapped_off (hFm _ hf1.kept) (by native_decide), ?_, ?_, ?_, ?_⟩
    all_goals simp only [NativeRustcX64.NoWrap, NativeRustcX64.Apart]
    all_goals try rw [hsp1]
    all_goals omega
  refine call_then hpc1 hmemcpy hcopy fun st2 hpc2 hrsp2 hpost ↦ ?_
  obtain ⟨-, hcp, hs2, hsv⟩ := hpost
  simp only [eRdi, eRsi, eRdx] at hcp hs2
  have hs2' : NativeRustcVm.SameOutside st1.data.dmem st2.data.dmem
      (NativeRustcVm.InRange (tOf m0) 224) := by
    exact hs2
  have hdest (q : BitVec 64) := inR (q := q) (a := tOf m0) (n := 224) (by unfold NativeRustcVm.NoWrap; omega)
  have hf2 := Frame.call_low (L := 280) hf1 hsv hrsp2 hs2' (fun q hq ↦ Or.inl (by
      have hb := (hdest q).mp hq
      change q.toNat < (fb m0).toNat + 280
      omega)) (fun p hp ↦ by have := slots_ge p hp; omega) (by native_decide) hfnw slots_le
  have hseed : NativeRustcVm.WordsAt st1.data.dmem (seedOf m0) (seed (progE m0).iv (pubOf m0)).toList := by
    refine keep_off h.seed hs1 fun j hj hj' ↦
      not_touch hfnw (by rw [NativeRustcVm.length_wordsBytes, Vector.length_toList] at hj'; omega)
        (by rw [NativeRustcVm.length_wordsBytes, Vector.length_toList] at hj'; omega)
  have hread := NativeRustcX64.Hasher.bytesOf_of_bytesAt hseed
  rw [NativeRustcVm.length_wordsBytes, Vector.length_toList,
    NativeRustcX64.Hasher.bytesOf_take _ _ (show 200 ≤ 224 by native_decide)] at hread
  have hseed' : NativeRustcVm.WordsAt st2.data.dmem (tOf m0) (seed (progE m0).iv (pubOf m0)).toList := by
    have cp := NativeRustcVm.BytesAt.take hcp 200
    rw [hread] at cp
    exact cp
  have keepReg (r : Reg64) (hr : r ∈ [.rbp, .r12, .r13, .r14, .r15])
      (hc : calleeSaved r = true) : reg st2.data r = reg st.data r :=
    (hsv.1 r hc).trans (hm1.regs r _ (hregs r hr))
  have hwork : NativeRustcVm.WordAt st2.data.dmem (off (fb m0) 16) (UInt64.ofBitVec (reg m0 .r9)) := by
    refine (h.work.of_sameOutside hs1 ?_).of_sameOutside hs2' ?_
    · intro i hi
      rw [NativeRustcVm.length_wordBytes] at hi
      change ¬ Touch (fb m0) 1064 _ (off (fb m0) 16 + BitVec.ofNat 64 i)
      rw [off_add]
      exact not_touch hfnw (by omega) (by omega)
    · intro i hi hi'
      rw [NativeRustcVm.length_wordBytes] at hi
      have hiN : (off (fb m0) 16 + BitVec.ofNat 64 i).toNat = sb m0 + 17664 + 16 + i := by
        rw [toNat_off (by rw [hoff 16 (by native_decide)]; omega), hoff 16 (by native_decide)]
      have := (hdest _).mp hi'
      omega
  refine .done _ ⟨hpc2.trans rfl, hf2, ?_, ?_, (keepReg .rbp (by simp) rfl).trans h.rbp,
    (keepReg .r12 (by simp) rfl).trans h.r12, (keepReg .r13 (by simp) rfl).trans h.r13,
    (keepReg .r14 (by simp) rfl).trans h.r14, (keepReg .r15 (by simp) rfl).trans h.r15, hseed', hwork⟩
  · intro q hq
    rw [hs2' q fun hq' ↦ hq (hstack _ (by have := (hdest _).mp hq'; omega) (by have := (hdest _).mp hq'; omega)),
      hs1 q fun hq' ↦ hq (hs1' q hq')]
    exact h.same q hq
  · exact (hsv.1 .rbx rfl).trans ((hm1.regs .rbx (.reg .rbx) (by native_decide)).trans h.rbx)

/-- **`TState::new`**: up to the call of `verify_execution`. -/
theorem stageB1 (hp : Placed code k)
    {a : NativeRustcVm.Region} {bytes : List UInt8} {m0 : MachineData}
    (hpre : VerifyPre a bytes m0) {st2 : MachineState}
    (hpc2 : st2.pc = Host.addrOf (k + NativeRustcVmX64.Vm.Verify.b2Offset)) (hSA : SA m0 st2.data (tOf m0)) :
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = Labels.label NativeRustcVmX64.Vm.VerifyExecution.entryLabel ∧
      retOf st.data = Host.addrOf (k + NativeRustcVmX64.Vm.Verify.b2Offset + b2.length)) ∧
      SB0 a bytes m0 st.data) st2 := by
  obtain ⟨hst, hrod, hhdr, hn32, hq0, hlen, hbytes, hinA, hend, ⟨haM, haN⟩, ⟨hpM, hpN⟩,
    ⟨hpubM, hpubN⟩, ⟨hwM, hwN⟩, hdis, hdis', hapR, hgot⟩ := hpre
  dsimp only at haM haN hpM hpN hpubM hpubN hwM hwN
  have hS := verifyStack_eq
  have hss : seedStack = 704 := rfl
  have hVE : verifyExecutionStack = 17664 := rfl
  have hhdr' : 5 ≤ (reg m0 .rsi).toNat := hhdr
  have hn : 18720 ≤ (rspOf m0).toNat := by have := hst.1; omega
  have h8 := hst.2.1
  have hR : (rspOf m0).toNat = sb m0 + 18720 := by rw [← sb_eq, stackBelow_toNat hn]; omega
  have hfnw := frame_noWrap (F := 1056) hst (by omega)
  have hBn : (fb m0).toNat = sb m0 + 17664 := by
    rw [stackBelow_toNat (by omega)]; omega
  have hBn' : (stackBelow m0 1056).toNat = sb m0 + 17664 := hBn
  have hoff : ∀ j, j < 1064 → (off (fb m0) j).toNat = sb m0 + 17664 + j := fun j hj ↦ by
    rw [toNat_off (by omega), hBn]
  have hT : (tOf m0).toNat = sb m0 + 17720 := by rw [hoff 56 (by native_decide)]
  have hpN' : (reg m0 .rdi).toNat + 8 * (reg m0 .rsi).toNat ≤ 2 ^ 64 := hpN
  have hpubN' : (reg m0 .rdx).toNat + 32 ≤ 2 ^ 64 := hpubN
  have hwab : workAreaBytes = 801568 := by rw [workAreaBytes, NativeVm.Entry.workWords_val]
  have hwN' : (reg m0 .r9).toNat + 801568 ≤ 2 ^ 64 := hwab ▸ hwN
  have haN' : a.addr.toNat + a.size ≤ 2 ^ 64 := haN
  simp only [NativeRustcVm.disjoint_cons_iff, List.forall_mem_cons, List.mem_nil_iff,
    false_implies, implies_true, NativeRustcVm.disjoint_nil, and_true, NativeRustcVm.Apart, stackR,
    hS, sb_eq] at hdis hdis'
  obtain ⟨⟨hSa, hSpub, hSw⟩, ⟨hapub, haw⟩, hpubw⟩ := hdis
  obtain ⟨⟨-, hSp⟩, hwp⟩ := hdis'
  rw [hwab] at hSw haw hpubw hwp
  have hrc := hrod.rcAt
  have hrcN := hrc.2.1
  have hrcA := hrc.2.2
  unfold NativeRustcVm.Apart at hrcA
  unfold NativeRustcVm.NoWrap at hrcN
  rw [hS, sb_eq] at hrcA
  have hFm : ∀ d : MachineData, Kept m0.dmem d.dmem →
      NativeRustcVm.Mapped d.dmem (fb m0) (1056 + 8) :=
    fun d hk ↦ Mapped.keeps (frame_mapped hst (by omega)) hk
  have hstk : ∀ q, sb m0 ≤ q.toNat → q.toNat < sb m0 + 18720 →
      NativeRustcVm.InRange (stackBelow m0 18720) 18720 q := by
    intro q h1 h2
    rw [inR (by unfold NativeRustcVm.NoWrap; rw [sb_eq]; omega), sb_eq]
    omega
  have hstk' : ∀ q, NativeRustcVm.InRange (stackBelow m0 18720) 18720 q →
      sb m0 ≤ q.toNat ∧ q.toNat < sb m0 + 18720 := by
    intro q h
    rw [inR (by unfold NativeRustcVm.NoWrap; rw [sb_eq]; omega), sb_eq] at h
    exact h
  obtain ⟨hf2, hsame2, _, eRbp, eR12, eR13, eR14, eR15, hseed2, hwk2⟩ := hSA
  -- `b2`: `TState::new`, `call verify_execution`.
  have hwf2 := frame_wf (m0 := m0) (d := st2.data) (F := 1056) (rest := []) (vars := fun _ ↦ 0)
    (ret := (Host.addrOf (k + NativeRustcVmX64.Vm.Verify.b2Offset + b2.length)).toBitVec)
    ⟨hFm _ hf2.kept, hfnw⟩ (by simp) (List.pairwise_singleton _ _)
  refine exec_at (b2_in_code.trans hp.1 (List.cons_ne_nil _ _)) exit_b2 hwf2 (fun _ _ ↦ rfl)
    (hpc2.trans rfl)
    (match_ofMachine ⟨rfl, trivial⟩ ⟨hf2.rsp_eval, trivial⟩ trivial trivial trivial)
    fun st3 hm3 hpc3 ↦ ?_
  obtain ⟨hmid3, hw3, -, -, -, -, -, hrdi3, hrsi3, hrdx3, hrcx3, hr83⟩ := ok_b2
  have hf3 : Frame m0 1056 slots 0 st3.data := Frame.of_block hf2 hwf2 hm3 hmid3 slots_le
  have hsp3 : rspOf st3.data = fb m0 := by rw [hf3.sp, off_zero]
  have hs3 : NativeRustcVm.SameOutside st2.data.dmem st3.data.dmem
      (fun q ↦ Touch (fb m0) 1064 (fun j ↦ j < 8 ∨ 280 ≤ j ∧ j < 1008) q) :=
    sameOutside_W hwf2 hm3 (r := 0) rfl fun w hw ↦ by
      obtain ⟨hr, hb⟩ := hw3 w hw
      exact ⟨hr, by omega, fun j h1 h2 ↦ by omega⟩
  have hs3' : ∀ q, Touch (fb m0) 1064 (fun j ↦ j < 8 ∨ 280 ≤ j ∧ j < 1008) q →
      sb m0 + 17664 ≤ q.toNat ∧ q.toNat < sb m0 + 17664 + 1008 := by
    rintro q ⟨j, hj, hW, rfl⟩
    rw [hoff j hj]
    omega
  have hsame3 : NativeRustcVm.SameOutside m0.dmem st3.data.dmem
      (NativeRustcVm.InRange (stackBelow m0 18720) 18720) := fun q hq ↦ by
    rw [hs3 q fun h ↦ hq (hstk q (by have := hs3' q h; omega) (by have := hs3' q h; omega))]
    exact hsame2 q hq
  have eRdi3 : reg st3.data .rdi = tOf m0 := (hm3.regs .rdi _ hrdi3).trans (eval_ptr0 56)
  have eRsi3 : reg st3.data .rsi = reg m0 .rdi := (hm3.regs .rsi _ hrsi3).trans eR12
  have eRdx3 : reg st3.data .rdx = reg m0 .rsi := (hm3.regs .rdx _ hrdx3).trans eR15
  have eRcx3 : reg st3.data .rcx = reg m0 .rdx := (hm3.regs .rcx _ hrcx3).trans eR14
  have eR83 : reg st3.data .r8 = reg m0 .r9 := by
    have e := load_ofMachine (rs := [(fb m0, 1064)]) (vs := fun _ ↦ 0)
      (ret := (Host.addrOf (k + b2Offset + b2.length)).toBitVec) (r := 0) rfl hwk2
    exact (hm3.regs .r8 _ hr83).trans (e.trans (UInt64.toBitVec_ofBitVec _))
  -- the first state
  have notStk : ∀ {b : BitVec 64} {N : Nat}, NativeRustcVm.NoWrap b N →
      (b.toNat + N ≤ sb m0 ∨ sb m0 + 18728 ≤ b.toNat) →
      ∀ q, NativeRustcVm.InRange (stackBelow m0 18720) 18720 q → ¬ NativeRustcVm.InRange b N q :=
    fun {b N} hN hA q hq h ↦ by
      have := hstk' q hq
      rw [inR hN] at h
      omega
  have hseed3 : NativeRustcVm.WordsAt st3.data.dmem (tOf m0)
      (seed (progE m0).iv (pubOf m0)).toList := by
    refine keep_off hseed2 hs3 fun j h1 h2 ↦ not_touch (by unfold NativeRustcVm.NoWrap; omega)
      ?_ ?_
    · rw [NativeRustcVm.length_wordsBytes, Vector.length_toList] at h2; omega
    · rw [NativeRustcVm.length_wordsBytes, Vector.length_toList] at h2; omega
  have hbytes3 : NativeRustcVm.BytesAt st3.data.dmem (reg m0 .rcx) bytes := by
    rcases Nat.eq_zero_or_pos bytes.length with h0 | h0
    · rw [List.length_eq_zero_iff.mp h0]; intro i hi; simp at hi
    · obtain ⟨hlo, hhi⟩ := hinA h0
      refine hbytes.of_sameOutside hsame3 fun i hi h ↦ ?_
      have h1 := hstk' _ h
      have h2 : (reg m0 .rcx + BitVec.ofNat 64 i).toNat = (reg m0 .rcx).toNat + i :=
        NativeRustcVm.toNat_add_ofNat (by omega)
      rw [h2] at h1
      exact notin_stack hSa hlo hhi hi h1
  have hfoot : Footprint st3.data.dmem (tOf m0) a :=
    ⟨⟨mapped_off (hFm _ hf3.kept) (by show 56 + 728 ≤ 1056 + 8; omega), by
      show (tOf m0).toNat + 728 ≤ 2 ^ 64
      omega⟩, ⟨Mapped.keeps haM hf3.kept, haN⟩, by
      show (tOf m0).toNat + 728 ≤ a.addr.toNat ∨ a.addr.toNat + a.size ≤ (tOf m0).toNat
      omega⟩
  have htst : TStateAt st3.data.dmem (tOf m0) a (start (progE m0) (pubOf m0) bytes) :=
    tstateAt_start hm3 hseed3 (by rw [eR13]; exact hq0) (by rw [eRbp]; exact hlen)
      (by rw [eR13]; exact hbytes3) (by rw [eR13]; exact hinA) hend hfoot
  exact .done _ ⟨hpc3, hf3, hsame3, eRdi3, eRsi3, eRdx3, eRcx3, eR83, htst⟩

/-- **`verify_execution`'s precondition** before its call. -/
theorem pre3 {a : NativeRustcVm.Region} {bytes : List UInt8} {m0 d : MachineData}
    (hpre : VerifyPre a bytes m0) (h0 : SB0 a bytes m0 d) :
    VerifyExecutionPre a (start (progE m0) (pubOf m0) bytes) d := by
  obtain ⟨hst, hrod, hhdr, hn32, hq0, hlen, hbytes, hinA, hend, ⟨haM, haN⟩, ⟨hpM, hpN⟩,
    ⟨hpubM, hpubN⟩, ⟨hwM, hwN⟩, hdis, hdis', hapR, hgot⟩ := hpre
  dsimp only at haM haN hpM hpN hpubM hpubN hwM hwN
  have hS := verifyStack_eq
  have hss : seedStack = 704 := rfl
  have hVE : verifyExecutionStack = 17664 := rfl
  have hhdr' : 5 ≤ (reg m0 .rsi).toNat := hhdr
  have hn : 18720 ≤ (rspOf m0).toNat := by have := hst.1; omega
  have h8 := hst.2.1
  have hR : (rspOf m0).toNat = sb m0 + 18720 := by rw [← sb_eq, stackBelow_toNat hn]; omega
  have hfnw := frame_noWrap (F := 1056) hst (by omega)
  have hBn : (fb m0).toNat = sb m0 + 17664 := by
    rw [stackBelow_toNat (by omega)]; omega
  have hBn' : (stackBelow m0 1056).toNat = sb m0 + 17664 := hBn
  have hoff : ∀ j, j < 1064 → (off (fb m0) j).toNat = sb m0 + 17664 + j := fun j hj ↦ by
    rw [toNat_off (by omega), hBn]
  have hT : (tOf m0).toNat = sb m0 + 17720 := by rw [hoff 56 (by native_decide)]
  have hpN' : (reg m0 .rdi).toNat + 8 * (reg m0 .rsi).toNat ≤ 2 ^ 64 := hpN
  have hpubN' : (reg m0 .rdx).toNat + 32 ≤ 2 ^ 64 := hpubN
  have hwab : workAreaBytes = 801568 := by rw [workAreaBytes, NativeVm.Entry.workWords_val]
  have hwN' : (reg m0 .r9).toNat + 801568 ≤ 2 ^ 64 := hwab ▸ hwN
  have haN' : a.addr.toNat + a.size ≤ 2 ^ 64 := haN
  simp only [NativeRustcVm.disjoint_cons_iff, List.forall_mem_cons, List.mem_nil_iff,
    false_implies, implies_true, NativeRustcVm.disjoint_nil, and_true, NativeRustcVm.Apart, stackR,
    hS, sb_eq] at hdis hdis'
  obtain ⟨⟨hSa, hSpub, hSw⟩, ⟨hapub, haw⟩, hpubw⟩ := hdis
  obtain ⟨⟨-, hSp⟩, hwp⟩ := hdis'
  rw [hwab] at hSw haw hpubw hwp
  have hrc := hrod.rcAt
  have hrcN := hrc.2.1
  have hrcA := hrc.2.2
  unfold NativeRustcVm.Apart at hrcA
  unfold NativeRustcVm.NoWrap at hrcN
  rw [hS, sb_eq] at hrcA
  have hFm : ∀ d : MachineData, Kept m0.dmem d.dmem →
      NativeRustcVm.Mapped d.dmem (fb m0) (1056 + 8) :=
    fun d hk ↦ Mapped.keeps (frame_mapped hst (by omega)) hk
  have hstk : ∀ q, sb m0 ≤ q.toNat → q.toNat < sb m0 + 18720 →
      NativeRustcVm.InRange (stackBelow m0 18720) 18720 q := by
    intro q h1 h2
    rw [inR (by unfold NativeRustcVm.NoWrap; rw [sb_eq]; omega), sb_eq]
    omega
  have hstk' : ∀ q, NativeRustcVm.InRange (stackBelow m0 18720) 18720 q →
      sb m0 ≤ q.toNat ∧ q.toNat < sb m0 + 18720 := by
    intro q h
    rw [inR (by unfold NativeRustcVm.NoWrap; rw [sb_eq]; omega), sb_eq] at h
    exact h
  obtain ⟨hf3, hsame3, eRdi3, eRsi3, eRdx3, eRcx3, eR83, htst⟩ := h0
  have hsp3 : rspOf d = fb m0 := by rw [hf3.sp, off_zero]
  have hgk : ∀ {d : MachineData},
      NativeRustcVm.SameOutside m0.dmem d.dmem (NativeRustcVm.InRange (stackBelow m0 18720) 18720) →
      ∀ l ∈ ["memcpy", "memset"], ∀ i < 8,
        d.dmem.get? (gotAddr l + BitVec.ofNat 64 i) =
          m0.dmem.get? (gotAddr l + BitVec.ofNat 64 i) := fun {d} hsame ↦ by
    apply NativeRustcVmX64.GotAt.unchanged_stack hgot hst
    rw [hS]
    exact hsame
  -- `verify_execution`'s precondition
  have hsb3 : stackBelow d 17664 = stackBelow m0 18720 :=
    stackBelow_callee hsp3 (by omega)
  have hstR : (stackBelow d 17664).toNat = sb m0 := by rw [hsb3, sb_eq]
  have hrod3 : RodataAt d 17664 := by
    have hsame3' : NativeRustcVm.SameOutside m0.dmem d.dmem
        (NativeRustcVm.InRange (stackBelow m0 verifyStack) (verifyStack + 8)) :=
      NativeRustcVm.SameOutside.mono hsame3 fun q h ↦ by
        have := hstk' q h
        rw [hS, inR (by unfold NativeRustcVm.NoWrap; rw [sb_eq]; omega), sb_eq]
        omega
    refine RodataAt.mono hrod hsame3' (noWrap_stackBelow hst) ?_ ?_ <;> rw [hsb3, hS, sb_eq]
    omega
  have htR : RodataApart (tOf m0) tstateBytes := by
    unfold RodataApart NativeRustcVm.RodataApart
    intro t
    have h1 := hrod.apart t
    unfold NativeRustcVm.Apart at h1 ⊢
    rw [hS, sb_eq] at h1
    rw [hT]
    unfold tstateBytes
    omega
  have hpre3 : VerifyExecutionPre a (start (progE m0) (pubOf m0) bytes) d := by
    unfold VerifyExecutionPre
    simp only [eRdi3, eRsi3, eRdx3, eRcx3, eR83]
    refine ⟨stackOk_callee hst hf3.kept hsp3 (by omega), hrod3, hhdr, hn32, htst, rfl,
      ⟨Mapped.keeps hpM hf3.kept, hpN⟩, ⟨Mapped.keeps hpubM hf3.kept, hpubN⟩,
      ⟨Mapped.keeps hwM hf3.kept, hwN⟩, ?_, ?_, ?_, ?_⟩
    · simp only [NativeRustcVm.disjoint_cons_iff, List.forall_mem_cons, List.mem_nil_iff,
        false_implies, implies_true, NativeRustcVm.disjoint_nil, and_true, NativeRustcVm.Apart,
        stackR, hVE, hstR, hT, tstateBytes, hwab]
      generalize sb m0 = S at hSa hSpub hSw hSp ⊢
      generalize (reg m0 .rdi).toNat = P at hSp hwp ⊢
      generalize 8 * (reg m0 .rsi).toNat = n at hSp hwp ⊢
      generalize (reg m0 .rdx).toNat = U at hSpub hapub hpubw ⊢
      generalize (reg m0 .r9).toNat = W at hSw haw hpubw hwp ⊢
      generalize a.addr.toNat = A at hSa hapub haw ⊢
      generalize a.size = N at hSa hapub haw ⊢
      refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;> omega
    · simp only [NativeRustcVm.disjoint_cons_iff, List.forall_mem_cons, List.mem_nil_iff,
        false_implies, implies_true, NativeRustcVm.disjoint_nil, and_true, NativeRustcVm.Apart,
        stackR, hVE, hstR, hT, tstateBytes, hwab]
      generalize sb m0 = S at hSw hSp ⊢
      generalize (reg m0 .rdi).toNat = P at hSp hwp ⊢
      generalize 8 * (reg m0 .rsi).toNat = n at hSp hwp ⊢
      generalize (reg m0 .r9).toNat = W at hSw hwp ⊢
      refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;> omega
    · intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl
      · exact htR
      all_goals exact hapR _ (by simp)
    · apply NativeRustcVmX64.GotAt.callee hgot (hgk hsame3)
      · rw [hS, hVE, hsb3]
      · rw [hS, hVE, hsb3]
        omega
      · intro p hp
        rcases List.mem_append.mp hp with hp | hp
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl
          · refine ⟨(stackBelow m0 verifyStack, verifyStack + 8), by simp, ?_, ?_⟩ <;>
              simp only [hS, sb_eq, hT, tstateBytes] <;> omega
          · exact ⟨(a.addr, a.size), by simp, Nat.le_refl _, Nat.le_refl _⟩
          · exact ⟨(reg m0 .rdx, 32), by simp, Nat.le_refl _, Nat.le_refl _⟩
          · exact ⟨(reg m0 .r9, workAreaBytes), by simp, Nat.le_refl _, Nat.le_refl _⟩
          · exact ⟨(reg m0 .rdi, 8 * (reg m0 .rsi).toNat), by simp, Nat.le_refl _,
              Nat.le_refl _⟩
        · exact ⟨p, by simp [hp], Nat.le_refl _, Nat.le_refl _⟩
  exact hpre3

/-- **The walk**: `verify_execution`'s call. -/
theorem stageB2
    (hve : ∀ a s, Spec (Labels.label NativeRustcVmX64.Vm.VerifyExecution.entryLabel)
      (VerifyExecutionPre a s) (VerifyExecutionPost a s))
    {a : NativeRustcVm.Region} {bytes : List UInt8} {m0 : MachineData}
    (hpre : VerifyPre a bytes m0) {st3 : MachineState}
    (hpc3 : st3.pc = Labels.label NativeRustcVmX64.Vm.VerifyExecution.entryLabel ∧
      retOf st3.data = Host.addrOf (k + NativeRustcVmX64.Vm.Verify.b2Offset + b2.length))
    (h0 : SB0 a bytes m0 st3.data) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = Host.addrOf (k + NativeRustcVmX64.Vm.Verify.b3Offset) ∧
      SB a bytes m0 st.data) st3 := by
  have hpre3 := pre3 hpre h0
  obtain ⟨hst, hrod, hhdr, hn32, hq0, hlen, hbytes, hinA, hend, ⟨haM, haN⟩, ⟨hpM, hpN⟩,
    ⟨hpubM, hpubN⟩, ⟨hwM, hwN⟩, hdis, hdis', hapR, hgot⟩ := hpre
  dsimp only at haM haN hpM hpN hpubM hpubN hwM hwN
  have hS := verifyStack_eq
  have hss : seedStack = 704 := rfl
  have hVE : verifyExecutionStack = 17664 := rfl
  have hhdr' : 5 ≤ (reg m0 .rsi).toNat := hhdr
  have hn : 18720 ≤ (rspOf m0).toNat := by have := hst.1; omega
  have h8 := hst.2.1
  have hR : (rspOf m0).toNat = sb m0 + 18720 := by rw [← sb_eq, stackBelow_toNat hn]; omega
  have hfnw := frame_noWrap (F := 1056) hst (by omega)
  have hBn : (fb m0).toNat = sb m0 + 17664 := by
    rw [stackBelow_toNat (by omega)]; omega
  have hBn' : (stackBelow m0 1056).toNat = sb m0 + 17664 := hBn
  have hoff : ∀ j, j < 1064 → (off (fb m0) j).toNat = sb m0 + 17664 + j := fun j hj ↦ by
    rw [toNat_off (by omega), hBn]
  have hT : (tOf m0).toNat = sb m0 + 17720 := by rw [hoff 56 (by native_decide)]
  have hpN' : (reg m0 .rdi).toNat + 8 * (reg m0 .rsi).toNat ≤ 2 ^ 64 := hpN
  have hpubN' : (reg m0 .rdx).toNat + 32 ≤ 2 ^ 64 := hpubN
  have hwab : workAreaBytes = 801568 := by rw [workAreaBytes, NativeVm.Entry.workWords_val]
  have hwN' : (reg m0 .r9).toNat + 801568 ≤ 2 ^ 64 := hwab ▸ hwN
  have haN' : a.addr.toNat + a.size ≤ 2 ^ 64 := haN
  simp only [NativeRustcVm.disjoint_cons_iff, List.forall_mem_cons, List.mem_nil_iff,
    false_implies, implies_true, NativeRustcVm.disjoint_nil, and_true, NativeRustcVm.Apart, stackR,
    hS, sb_eq] at hdis hdis'
  obtain ⟨⟨hSa, hSpub, hSw⟩, ⟨hapub, haw⟩, hpubw⟩ := hdis
  obtain ⟨⟨-, hSp⟩, hwp⟩ := hdis'
  rw [hwab] at hSw haw hpubw hwp
  have hrc := hrod.rcAt
  have hrcN := hrc.2.1
  have hrcA := hrc.2.2
  unfold NativeRustcVm.Apart at hrcA
  unfold NativeRustcVm.NoWrap at hrcN
  rw [hS, sb_eq] at hrcA
  have hFm : ∀ d : MachineData, Kept m0.dmem d.dmem →
      NativeRustcVm.Mapped d.dmem (fb m0) (1056 + 8) :=
    fun d hk ↦ Mapped.keeps (frame_mapped hst (by omega)) hk
  have hstk : ∀ q, sb m0 ≤ q.toNat → q.toNat < sb m0 + 18720 →
      NativeRustcVm.InRange (stackBelow m0 18720) 18720 q := by
    intro q h1 h2
    rw [inR (by unfold NativeRustcVm.NoWrap; rw [sb_eq]; omega), sb_eq]
    omega
  have hstk' : ∀ q, NativeRustcVm.InRange (stackBelow m0 18720) 18720 q →
      sb m0 ≤ q.toNat ∧ q.toNat < sb m0 + 18720 := by
    intro q h
    rw [inR (by unfold NativeRustcVm.NoWrap; rw [sb_eq]; omega), sb_eq] at h
    exact h
  obtain ⟨hf3, hsame3, eRdi3, eRsi3, eRdx3, eRcx3, eR83, htst⟩ := h0
  have hsp3 : rspOf st3.data = fb m0 := by rw [hf3.sp, off_zero]
  have hsb3 : stackBelow st3.data 17664 = stackBelow m0 18720 :=
    stackBelow_callee hsp3 (by omega)
  have hstR : (stackBelow st3.data 17664).toNat = sb m0 := by rw [hsb3, sb_eq]
  refine call_then (env := frameEnv m0 st3.data 1056 [] (fun _ ↦ 0) 0) hpc3 (hve a _) hpre3 fun st4 hpc4 hrsp4 hpost4 ↦ ?_
  obtain ⟨hres4, hs4, hsv4⟩ := hpost4
  simp only [eRdi3, eRsi3, eRdx3, eRcx3, eR83] at hres4 hs4
  have hpub3 : NativeRustcVm.WordsAt st3.data.dmem (reg m0 .rdx) (pubOf m0).toList := by
    refine (wordsAt_pubOf hpubM).of_sameOutside hsame3 fun i hi h ↦ ?_
    rw [NativeRustcVm.length_wordsBytes, Vector.length_toList] at hi
    have := hstk' _ h
    rw [NativeRustcVm.toNat_add_ofNat (by omega)] at this
    omega
  have hprog3 : progOf st3.data (reg m0 .rdi) (reg m0 .rsi) = progE m0 := by
    unfold progOf
    rw [NativeRustcVm.wordsOf_congr (d := m0.dmem) fun i hi ↦ hsame3 _ fun h ↦ by
      have := hstk' _ h
      rw [NativeRustcVm.toNat_add_ofNat (by omega)] at this
      omega]
    rfl
  obtain ⟨hok4, hnext4⟩ := hres4 _ hpub3
  rw [hprog3] at hok4 hnext4
  have hR4 : ∀ q, NativeRustcVm.InAny [⟨tOf m0, tstateBytes⟩, ⟨reg m0 .r9, workAreaBytes⟩,
      frameR st3.data verifyExecutionStack] q →
      (sb m0 ≤ q.toNat ∧ q.toNat < sb m0 + 17664 + 1008) ∨
        NativeRustcVm.InRange (reg m0 .r9) workAreaBytes q := by
    intro q h
    rcases inAny3 h with h | h | h
    · left
      change NativeRustcVm.InRange (tOf m0) 728 q at h
      rw [inR (by unfold NativeRustcVm.NoWrap; omega), hT] at h
      omega
    · exact Or.inr h
    · left
      change NativeRustcVm.InRange (stackBelow st3.data verifyExecutionStack) verifyExecutionStack q
        at h
      rw [hVE, inR (by unfold NativeRustcVm.NoWrap; rw [hstR]; omega), hstR] at h
      omega
  have hf4 : Frame m0 1056 slots 8 st4.data := by
    refine Frame.call_low hf3 hsv4 hrsp4 hs4 (L := 1008) (fun q h ↦ ?_)
      (fun p hp ↦ slots_ge p hp) (by native_decide) hfnw slots_le
    rw [hBn']
    rcases hR4 q h with h | h
    · left; omega
    · rw [hwab, inR (by unfold NativeRustcVm.NoWrap; omega)] at h
      omega
  refine .done _ ⟨hpc4.trans rfl, hf4, fun q hq ↦ ?_, hok4, hnext4⟩
  simp only [not_or] at hq
  rw [hs4 q fun h ↦ by
    rcases hR4 q h with h | h
    · exact hq.1 (hstk q h.1 (by omega))
    · exact hq.2 (hwab ▸ h)]
  exact hsame3 q hq.1

/-- **`verify` meets its contract.** -/
theorem verify_spec (hp : Placed code k)
    (hseed : Spec (Labels.label NativeRustcVmX64.Vm.Seed.entryLabel) SeedPre SeedPost)
    (hmemcpy : Spec (Labels.label NativeRustcVmX64.Vm.Memcpy.entryLabel) MemcpyPre MemcpyPost)
    (hve : ∀ a s, Spec (Labels.label NativeRustcVmX64.Vm.VerifyExecution.entryLabel)
      (VerifyExecutionPre a s) (VerifyExecutionPost a s))
    (a : NativeRustcVm.Region) (bytes : List UInt8) :
    Spec (Labels.label NativeRustcVmX64.Vm.Verify.entryLabel) (VerifyPre a bytes)
      (VerifyPost bytes) := by
  intro m0 hpre
  unfold NativeRustcVmX64.Vm.Verify.entryLabel
  rw [hp.label NativeRustcVmX64.Vm.Verify.entry_at]
  refine Eventually.bind (stageA hp hseed hpre) fun st1 ⟨hpc1, hSA⟩ ↦
    Eventually.bind (stageCopy hp hmemcpy hpre hpc1 hSA) fun st2 ⟨hpc2, hSA⟩ ↦
    Eventually.bind (stageB1 hp hpre hpc2 hSA) fun st3 ⟨hpc3, h0⟩ ↦
      Eventually.bind (stageB2 hve hpre hpc3 h0) fun st4 ⟨hpc4, hSB⟩ ↦ ?_
  obtain ⟨hst, -⟩ := hpre
  obtain ⟨hf4, hsame4, hok4, hnext4⟩ := hSB
  have hS := verifyStack_eq
  have hn : 18720 ≤ (rspOf m0).toNat := by have := hst.1; omega
  have h8 := hst.2.1
  have hfnw := frame_noWrap (F := 1056) hst (by omega)
  have hFm : ∀ d : MachineData, Kept m0.dmem d.dmem →
      NativeRustcVm.Mapped d.dmem (fb m0) (1056 + 8) :=
    fun d hk ↦ Mapped.keeps (frame_mapped hst (by omega)) hk
  have hwab : workAreaBytes = 801568 := by rw [workAreaBytes, NativeVm.Entry.workWords_val]
  -- `b3`: the verdict, the epilogue.
  have hwf4 := frame_wf (m0 := m0) (d := st4.data) (F := 1056) (rest := []) (vars := fun _ ↦ 0)
    (ret := 0) ⟨hFm _ hf4.kept, hfnw⟩ (by simp) (List.pairwise_singleton _ _)
  refine exec_at (b3_in_code.trans hp.1 (List.cons_ne_nil _ _)) exit_b3 hwf4 nofun
    (hpc4.trans rfl)
    (match_ofMachine ⟨rfl, trivial⟩ ⟨hf4.rsp_eval, trivial⟩ trivial trivial trivial)
    fun st5 hm5 hpc5 ↦ ?_
  obtain ⟨hepi, hmem5, hrax5⟩ := ok_b3
  obtain ⟨hsv5, hrsp5⟩ := Frame.epilogue hf4 hwf4 hm5 hepi
  have hd5 : st5.data.dmem = st4.data.dmem := hm5.dmem_eq hwf4 hmem5
  simp only [PcOk] at hpc5
  refine .done _ ⟨by rw [hpc5]; exact hf4.load_ret hst (by native_decide), hrsp5, ?_, ?_, hsv5⟩
  · intro P hP
    rw [pubOf_eq hP]
    have hv : verifyProgram (progE m0) (pubOf m0) bytes =
        match run m0 bytes with
        | some ((), s) => s.proof.isEmpty
        | none => false := rfl
    rw [hv]
    unfold OkAl boolRet
    rw [show reg st5.data .rax = _ from hm5.regs .rax _ hrax5]
    have hev : raxSym.eval (frameEnv m0 st4.data 1056 [] (fun _ ↦ 0) 0) =
        BinOp.apply .merge .W8 (reg st4.data .rax) (BinOp.apply .and .W8 (reg st4.data .rax)
          (BinOp.apply .merge .W8 (reg st4.data .rcx)
            (if CmpOp.apply .eq .W64 ((frameEnv m0 st4.data 1056 [] (fun _ ↦ 0) 0).load 0 432 8)
              (BitVec.ofNat 64 0) then BitVec.ofNat 64 1 else BitVec.ofNat 64 0))) := rfl
    revert hok4 hnext4
    rcases run m0 bytes with
      _ | ⟨⟨⟩, s⟩ <;> intro hok4 hnext4
    · rw [hev]
      exact raxSym_ok _ _ false _ hok4
    · have ht := hnext4 () s rfl
      obtain ⟨-, -, hlenw, -, -⟩ := ht.proof.choose_spec
      have hl : (frameEnv m0 st4.data 1056 [] (fun _ ↦ 0) 0).load 0 432 8 =
          s.proof.length.toUInt64.toBitVec := by
        refine load_ofMachine (r := 0) (b := fb m0) (n := 1064) rfl ?_
        rw [off_off, off_off] at hlenw
        exact hlenw
      have hl64 : s.proof.length < 2 ^ 64 := by
        obtain ⟨q', -, -, -, hb', hin'⟩ := ht.proof
        rcases Nat.eq_zero_or_pos s.proof.length with h0 | h0
        · omega
        · have := hin' h0
          have := ht.proof_end
          omega
      rw [hev, show CmpOp.apply .eq .W64
          ((frameEnv m0 st4.data 1056 [] (fun _ ↦ 0) 0).load 0 432 8) (BitVec.ofNat 64 0) =
          (s.proof.length.toUInt64.toBitVec == 0#64) by
        simp only [CmpOp.apply, low_W64, hl]]
      have := raxSym_ok (reg st4.data .rax) (reg st4.data .rcx) true
        (s.proof.length.toUInt64.toBitVec == 0#64) hok4
      have e : (s.proof.length.toUInt64.toBitVec == 0#64) = s.proof.isEmpty := by
        rw [Bool.eq_iff_iff, beq_iff_eq, List.isEmpty_iff, ← List.length_eq_zero_iff,
          ← BitVec.toNat_inj]
        simp only [UInt64.toNat_toBitVec, Nat.toUInt64_eq, UInt64.toNat_ofNat',
          Nat.mod_eq_of_lt hl64, BitVec.toNat_ofNat, Nat.zero_mod]
      rw [e] at this ⊢
      exact this
  · intro q hq
    simp only [NativeRustcVm.InAny, List.mem_cons, List.not_mem_nil, or_false,
      exists_eq_or_imp, exists_eq_left, not_or] at hq
    obtain ⟨hqw, hqs⟩ := hq
    rw [hd5]
    refine hsame4 q fun h ↦ ?_
    rcases h with h | h
    · exact hqs (by change NativeRustcVm.InRange (stackBelow m0 verifyStack) verifyStack q; rw [hS]; exact h)
    · exact hqw (by rw [hwab]; exact h)

end

end NativeRustcVmX64.Top.Verify
