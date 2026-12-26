module

public import ProverAsm.Runtime.X64.FinishGrow
public import Bridge.ProverAsm.Statement.Runtime.Libc
public import Elf.X64.Sym.Cfg.Acc
public import Elf.X64.Sym.WalkIn

/-!
# Calls into the runtime under any step relation, within given bytes

A proof of the prover's code runs under one step relation, `C.tr`, that takes each step reading only `C.Rd` and
writing only `C.Wr` (`Conf`): the machine's steps with no bound (`Conf.all`), or a segment's (`Conf.seg`).

The contracts of the C library's functions that the prover calls (`Statement/Runtime`), under such a relation:
each contract's precondition also asks that the bytes the call counts are within both sets (`CallIn`): the
stack and the return address, the blocks `B` the call takes (`out` for `posix_memalign`, the freed block for
`free`, none for the others; `__tls_get_addr` reads its argument's 16 bytes), and of the runtime's own bytes
those `C.X` counts. `C.X` is a parameter: all of the runtime's memory and the unmapped memory (`rtBytes`), or
none. The proofs take either.

Under `step1` each contract follows from the one without accesses (`toR`). In a segment `memcpy` is one step
(`memcpyR_seg`). The other functions have no step of `SegStepIn`: a proof takes their contracts as inputs. A
proof that must stop at a call, a segment's end for example, takes the machine at the call's entry with what
its return gives (`CallAt`).

`FgSpecR` is `finish_grow`'s contract (`FinishGrow.FgSpecQ`) in the same form: its blocks are its result's 24
bytes and the old block, and it reads the GOT slots `gs` it calls through.
-/

namespace ProverAsm.Runtime.X64

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Statement.TranscriptTier

set_option Elab.async false

@[expose] public section

/-- **A step relation with its bytes**: `tr` takes each step that reads only `Rd` and writes only `Wr`; `X` are
the runtime's own bytes that a call into the runtime counts. A later state's `X` holds only bytes of an
earlier one's and of what the runtime took back since (`back`). -/
structure Conf [Host] where
  tr : MachineState → (MachineState → Prop) → Prop
  Rd : BitVec 64 → Prop
  Wr : BitVec 64 → Prop
  X : RtState → DataMem → BitVec 64 → Prop
  lift : ∀ s P, step1Acc Rd Wr Host.exe s P → tr s P
  back : ∀ {σ σ' : RtState} {d d' : DataMem} {B : BitVec 64 → Prop}, KeptOff (fun q ↦ σ.own q ∨ B q) d d' →
    (∀ a, σ'.own a → σ.own a ∨ (d.get? a).isNone ∨ B a) → ∀ q, X σ' d' q → X σ d q ∨ B q

/-- The runtime's own bytes: its memory and the unmapped memory. -/
def rtBytes (σ : RtState) (d : DataMem) (q : BitVec 64) : Prop := σ.own q ∨ (d.get? q).isNone

section
variable [Host] (C : Conf)

/-- **The bytes that a call entered at `m` counts**, with the runtime at `σ` and `S` bytes of stack: the
runtime's own that `C.X` counts, the stack and the return address, the blocks `B`. -/
def callMem (σ : RtState) (S : Nat) (B : List Region) (m : MachineData) (q : BitVec 64) : Prop :=
  C.X σ m.dmem q ∨ scratchRet m S q ∨ InRegions B q

/-- **A call's bytes are within `C.Rd` and `C.Wr`**, the GOT slots `gs` it calls through within `C.Rd`. -/
def CallIn (gs : List Label) (σ : RtState) (S : Nat) (B : List Region) (m : MachineData) : Prop :=
  (∀ q, callMem C σ S B m q → C.Rd q ∧ C.Wr q) ∧
    ∀ l ∈ gs, ∀ i < 8, C.Rd (gotAddr l + BitVec.ofNat 64 i)
/-- `PosixMemalignSpec` under `C.tr`, its block `out`'s 8 bytes. -/
def PosixMemalignR (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ, SpecR C.tr (Kraken.label! "posix_memalign")
    (fun m ↦ (let out := reg m .rdi; let a := (reg m .rsi).toNat
      RtPre rt S σ m ∧ (∃ k, 3 ≤ k ∧ a = 2 ^ k) ∧ Mapped m.dmem out 8 ∧ NoWrap out 8 ∧
        (∀ i < 8, ¬ σ.own (out + BitVec.ofNat 64 i) ∧ ¬ scratchRet m S (out + BitVec.ofNat 64 i)) ∧
        GotApart out 8 ∧ 0 < (reg m .rdx).toNat ∧ m.df = false) ∧
      CallIn C [] σ S [(reg m .rdi, 8)] m)
    (fun m m' ↦ let out := reg m .rdi; let a := (reg m .rsi).toNat; let n := (reg m .rdx).toNat
      (∃ σ', (((reg m' .rax).setWidth 32 = 0 ∧ ∃ q : BitVec 64,
          RtPost rt S σ σ' (InRange out 8) m m' ∧ NoGift σ σ' m ∧ WordAt m'.dmem out 8 q.toNat ∧
          Handed S σ σ' (fun _ ↦ False) m m' q n ∧ q.toNat % a = 0 ∧
          σ'.live = (q, n) :: σ.live) ∨
        ((reg m' .rax).setWidth 32 ≠ 0 ∧ RtPost rt S σ σ' (fun _ ↦ False) m m' ∧
          σ'.live = σ.live)) ∧ HoleKept m m') ∧ m'.df = false)

/-- `FreeSpec` under `C.tr`, its block the freed one. -/
def FreeR (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ n, SpecR C.tr (Kraken.label! "free")
    (fun m ↦ (FreePre rt S σ n m ∧ m.df = false) ∧ CallIn C [] σ S [(reg m .rdi, n)] m)
    (fun m m' ↦ FreePost rt S σ n m m' ∧ m'.df = false)

/-- `CxaThreadAtexitSpec` under `C.tr`, with no block. -/
def CxaThreadAtexitR (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ, SpecR C.tr (Kraken.label! "__cxa_thread_atexit_impl")
    (fun m ↦ (RtPre rt S σ m ∧ m.df = false) ∧ CallIn C [] σ S [] m)
    (fun m m' ↦ (∃ σ', RtPost rt S σ σ' (fun _ ↦ False) m m' ∧ σ'.live = σ.live ∧
      HoleKept m m') ∧ m'.df = false)

/-- `TlsGetAddrSpec` under `C.tr`, with no block: it reads its argument's 16 bytes. -/
def TlsGetAddrR (rt : Runtime) (S : Nat) (tb : BitVec 64) : Prop :=
  ∀ σ, SpecR C.tr (Kraken.label! "__tls_get_addr")
    (fun m ↦ (RtPre rt S σ m ∧ Mapped m.dmem (reg m .rdi) 16 ∧ NoWrap (reg m .rdi) 16 ∧ m.df = false) ∧
      CallIn C [] σ S [] m ∧ ∀ q, InRange (reg m .rdi) 16 q → C.Rd q)
    (fun m m' ↦ (∃ σ', RtPost rt S σ σ' (fun _ ↦ False) m m' ∧ σ'.live = σ.live ∧
      reg m' .rax = tb + BitVec.ofNat 64 (wordOf m.dmem (reg m .rdi + 8#64) 8) ∧
      HoleKept m m') ∧ m'.df = false)

/-- `MemcpySpec` under `C.tr`: it reads its source and writes its destination. -/
def MemcpyR (S : Nat) : Prop :=
  SpecR C.tr (Kraken.label! "memcpy")
    (fun m ↦ MemcpyPre m ∧ StackOk m S ∧ m.df = false ∧
      (∀ q, InRange (reg m .rsi) (reg m .rdx).toNat q ∨ scratchRet m S q → C.Rd q) ∧
      ∀ q, InRange (reg m .rdi) (reg m .rdx).toNat q ∨ scratch m S q → C.Wr q)
    (fun m m' ↦ UpToScratch S MemcpyPost m m' ∧ m'.df = false)

/-- `MemsetSpec` under `C.tr`: it writes its destination. -/
def MemsetR (S : Nat) : Prop :=
  SpecR C.tr (Kraken.label! "memset")
    (fun m ↦ MemsetPre m ∧ StackOk m S ∧ m.df = false ∧ (∀ q, scratchRet m S q → C.Rd q) ∧
      ∀ q, InRange (reg m .rdi) (reg m .rdx).toNat q ∨ scratch m S q → C.Wr q)
    (fun m m' ↦ UpToScratch S MemsetPost m m' ∧ m'.df = false)

/-- **`finish_grow`'s contract under `C.tr`** (`FinishGrow.FgSpecQ`), at the copy `sym`, which calls through the
GOT slots `gs`: its blocks are its result's 24 bytes and the old block. -/
def FgSpecR (gs : List Label) (sym : Label) (rt : Runtime) (S size al : Nat) : Prop :=
  ∀ σ, SpecR C.tr (Kraken.label! sym)
    (fun m ↦ FinishGrow.FgPreQ al rt S size σ m ∧
      CallIn C gs σ S ((reg m .rdi, 24) :: FinishGrow.old size m) m)
    (FinishGrow.FgPostQ al rt S size σ)

/-- **The machine is at the entry of a call of `l`**, whose precondition `P` holds, and each return that `Q`
allows reaches `R`. -/
def CallAt (l : Label) (P : MachineData → Prop) (Q : MachineData → MachineData → Prop)
    (R : MachineState → Prop) (st : MachineState) : Prop :=
  st.pc = Kraken.label! l ∧ P st.data ∧ ∀ st', RetOf Q st.data st' → R st'

end

section
variable [Host] {C : Conf} {Rd Wr : BitVec 64 → Prop} {rt : Runtime} {S : Nat}

/-- A call runs by its contract. -/
theorem CallAt.run {l : Label} {P : MachineData → Prop} {Q : MachineData → MachineData → Prop}
    {R : MachineState → Prop} {st : MachineState} (h : CallAt l P Q R st)
    (hl : SpecR C.tr (Kraken.label! l) P Q) : Eventually C.tr R st := by
  obtain ⟨m, pc⟩ := st
  obtain ⟨hpc, hP, k⟩ := h
  simp only at hpc
  subst hpc
  exact (hl m hP).monoR k

/-- A call that may also reach a stop entry runs by its contract. -/
theorem CallAt.runS {l : Label} {P : MachineData → Prop} {Q : MachineData → MachineData → Prop}
    {R Stp : MachineState → Prop} {st : MachineState} (h : CallAt l P Q R st)
    (hl : ∀ m, P m → Eventually C.tr (fun st ↦ (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Q m st.data) ∨
      Stp st) ⟨m, Kraken.label! l⟩) : Eventually C.tr (fun st ↦ R st ∨ Stp st) st := by
  obtain ⟨m, pc⟩ := st
  obtain ⟨hpc, hP, k⟩ := h
  simp only at hpc
  subst hpc
  exact (hl m hP).monoR fun st h ↦ h.imp_left (k st)

/-- **`At2.callR` up to the callee's entry**: the machine is at the call, and each return its contract allows
gives the cut after it. -/
theorem At2.callAt {k : Nat} {m0 : MachineData} {fsz : Nat} {Out : BitVec 64 → Prop}
    {H H' : (Nat → BitVec 64) → BitVec 64 → Prop} {A B : Cut2}
    {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    {S : SState} {rel : Option (BitVec 64 → Prop)} (hA : At2 k m0 fsz Out H A P g st rel) {st1 : MachineState}
    (hm : Match (A.envAt k g st.data) S st1.data) {i : Nat}
    {Qc : MachineData → MachineData → Prop}
    {l : Label} (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call l i)) {Pc : MachineData → Prop}
    (hPc : Pc st1.data)
    (hi : B.i = i) {σ : List (Nat × Sym)}
    {res : List (Reg64 × Nat)} {resM : List (Nat × Nat × Nat)} {p : Nat}
    {lim clim : List (Nat × Nat × Nat)} {cp : List (Nat × Nat × Nat)} {Rc : BitVec 64 → Prop}
    (hok : callOk2 σ res resM A B p S lim clim cp = true)
    (hB : ∀ st2 : MachineState, Qc st1.data st2.data →
      CallEff (A.envAt k g st.data) Out m0 B (gC σ res resM (A.envAt k g st.data) st2.data) p clim
        Rc st1.data st2.data rel ∧
      (∀ c ∈ cp, ∀ j < c.2.2, st2.data.dmem.get?
        ((B.envAt k (gC σ res resM (A.envAt k g st.data) st2.data) st2.data).base c.1 +
          BitVec.ofNat 64 j) =
        st1.data.dmem.get? ((A.envAt k g st.data).base c.2.1 + BitVec.ofNat 64 j)) ∧
      Fresh2 m0 st2.data Out B (gC σ res resM (A.envAt k g st.data) st2.data) p ∧
      (∀ q ∈ B.aliases,
        q.1.eval (B.envAt k (gC σ res resM (A.envAt k g st.data) st2.data) st2.data) =
        (B.envAt k (gC σ res resM (A.envAt k g st.data) st2.data) st2.data).base q.2.1 +
          BitVec.ofInt 64 q.2.2) ∧
      (∀ q ∈ B.bounds,
        (q.1.eval (B.envAt k (gC σ res resM (A.envAt k g st.data) st2.data) st2.data)).toNat <
          q.2) ∧
      (∀ a, InLim (A.envAt k g st.data) (A.dirty ++ lim ++ clim) a ∨ H g a →
        InLim (B.envAt k (gC σ res resM (A.envAt k g st.data) st2.data) st2.data) B.dirty a ∨
          H' (gC σ res resM (A.envAt k g st.data) st2.data) a ∨ Out a ∨ Unm m0 a) ∧
      P' (gC σ res resM (A.envAt k g st.data) st2.data) st2.data) :
    CallAt l Pc Qc (fun st2 => At2 k m0 fsz Out H' B P' (gC σ res resM (A.envAt k g st.data) st2.data) st2 rel)
      st1 :=
  ⟨hpc.1, hPc, fun _ h =>
    At2.call_result hA hm hi hok (h.1.trans hpc.2) h.2.1 h.2.2 hB⟩

/-- `CallAt` with a weaker target. -/
theorem CallAt.imp {l : Label} {P : MachineData → Prop} {Q : MachineData → MachineData → Prop}
    {R R' : MachineState → Prop} {st : MachineState} (h : CallAt l P Q R st) (k : ∀ st, R st → R' st) :
    CallAt l P Q R' st :=
  ⟨h.1, h.2.1, fun st' hr => k st' (h.2.2 st' hr)⟩

/-- **The machine's steps**, with no bound on their accesses. -/
def Conf.all : Conf where
  tr := step1 Host.exe
  Rd _ := True
  Wr _ := True
  X := rtBytes
  lift _ _ h := Kraken.Effects.AllAcc.all h
  back {σ _ d _ B} hk ho q h := by
    rcases h with h | h
    · exact (ho q h).elim (fun h ↦ .inl (.inl h)) fun h ↦ h.imp_left .inr
    · by_cases hr : σ.own q ∨ B q
      · exact hr.imp_left .inl
      refine .inl (.inr ?_)
      cases h0 : d.get? q with
      | none => rfl
      | some _ =>
        have := hk q hr (by rw [h0]; rfl)
        rw [Option.isNone_iff_eq_none.mp h] at this
        cases this

/-- **A segment's steps** within `Rd` and `Wr` (`SegStepIn`), a call counting the runtime's own bytes `X`. -/
def Conf.seg (rt : Runtime) (Rd Wr : BitVec 64 → Prop) (X : RtState → DataMem → BitVec 64 → Prop)
    (back : ∀ {σ σ' : RtState} {d d' : DataMem} {B : BitVec 64 → Prop}, KeptOff (fun q ↦ σ.own q ∨ B q) d d' →
      (∀ a, σ'.own a → σ.own a ∨ (d.get? a).isNone ∨ B a) → ∀ q, X σ' d' q → X σ d q ∨ B q) : Conf where
  tr := SegStepIn Host.exe rt Rd Wr
  Rd := Rd
  Wr := Wr
  X := X
  lift _ _ h := .inl (.inl (step1Acc_iff.mp h))
  back := back

/-- `memcpy` is one step of a segment. -/
theorem memcpyR_seg {X : RtState → DataMem → BitVec 64 → Prop} {back} (hS : rt.budget ≤ S) :
    MemcpyR (Conf.seg rt Rd Wr X back) S :=
  fun _ ⟨h1, h2, h3, h4, h5⟩ ↦ .step _ _
    (.inl (.inr (.inl (.inl ⟨S, hS, rfl, h1, h2, h3, h4, h5, fun _ h ↦ h⟩)))) fun _ h ↦ .done _ h

/-- `memset` is one step of a segment. -/
theorem memsetR_seg {X : RtState → DataMem → BitVec 64 → Prop} {back} (hS : rt.budget ≤ S) :
    MemsetR (Conf.seg rt Rd Wr X back) S :=
  fun _ ⟨h1, h2, h3, h4, h5⟩ ↦ .step _ _
    (.inl (.inr (.inl (.inr (.inr (.inl ⟨S, hS, rfl, h1, h2, h3, h4, h5, fun _ h ↦ h⟩)))))) fun _ h ↦ .done _ h

/-- Each call's bytes are within all bytes. -/
theorem CallIn.all {gs : List Label} {σ : RtState} {B : List Region} {m : MachineData} :
    CallIn Conf.all gs σ S B m :=
  ⟨fun _ _ ↦ ⟨trivial, trivial⟩, fun _ _ _ _ ↦ trivial⟩

theorem _root_.ProverAsm.Runtime.PosixMemalignSpec.toR (h : PosixMemalignSpec rt S) :
    PosixMemalignR Conf.all rt S :=
  fun σ m ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8⟩, _⟩ ↦ h σ m ⟨⟨h1, h2, h3, h4, h5, h6, h7⟩, h8⟩

theorem _root_.ProverAsm.Runtime.FreeSpec.toR (h : FreeSpec rt S) :
    FreeR Conf.all rt S := fun σ n m hm ↦ h σ n m hm.1

theorem _root_.ProverAsm.Runtime.CxaThreadAtexitSpec.toR (h : CxaThreadAtexitSpec rt S) :
    CxaThreadAtexitR Conf.all rt S := fun σ m hm ↦ h σ m hm.1

theorem _root_.ProverAsm.Runtime.TlsGetAddrSpec.toR {tb : BitVec 64} (h : TlsGetAddrSpec rt S tb) :
    TlsGetAddrR Conf.all rt S tb := fun σ m hm ↦ h σ m hm.1

theorem _root_.ProverAsm.Runtime.MemcpySpec.toCallR (h : MemcpySpec S) :
    MemcpyR Conf.all S := fun m hm ↦ h m ⟨hm.1, hm.2.1, hm.2.2.1⟩

theorem _root_.ProverAsm.Runtime.MemsetSpec.toCallR (h : MemsetSpec S) :
    MemsetR Conf.all S := fun m hm ↦ h m ⟨hm.1, hm.2.1, hm.2.2.1⟩

theorem _root_.ProverAsm.Runtime.X64.FinishGrow.FgSpecQ.toR {gs : List Label} {sym : Label} {size al : Nat}
    (h : FinishGrow.FgSpecQ sym rt S size al) : FgSpecR Conf.all gs sym rt S size al :=
  fun σ m hm ↦ h σ m hm.1

end

end

end ProverAsm.Runtime.X64
