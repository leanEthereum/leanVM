module

public import ProverAsm.Runtime.X64.Fmt.WriteStr
public import Bridge.ProverX64V3Clmul.Code.Runtime.FmtPad
public meta import Bridge.ProverX64V3Clmul.Code.Runtime.FmtPad
public import Bridge.ProverX64V3Clmul.Code.Runtime.FmtStrVerifier
public meta import Bridge.ProverX64V3Clmul.Code.Runtime.FmtStrVerifier
public import Bridge.ProverX64V3Clmul.Code.Runtime.FmtStrCore
public meta import Bridge.ProverX64V3Clmul.Code.Runtime.FmtStrCore
public import Bridge.ProverX64V3Clmul.Code.Runtime.FmtString
public meta import Bridge.ProverX64V3Clmul.Code.Runtime.FmtString
public import Bridge.ProverX64V3Clmul.Code.Runtime.FmtWritePrefix
public meta import Bridge.ProverX64V3Clmul.Code.Runtime.FmtWritePrefix
public import Bridge.ProverX64V3Clmul.Code.Runtime.FmtPadIntegral
public meta import Bridge.ProverX64V3Clmul.Code.Runtime.FmtPadIntegral
import ProverAsm.Heavy

/-!
# The strings' `Display::fmt`, `Formatter::pad` and `Formatter::pad_integral`, by their cuts

`core::fmt::write` makes a `Formatter` without options for each argument (`FCtx`: the writer's address, its table, the
options' word `0x60000020`). With no width and no precision, `pad` calls `write_str` on its string, and `pad_integral`
writes no sign and no prefix (`write_prefix`), then calls `write_str` on the digits. Each `Display::fmt` meets
`DispPre`, `WPost`: it appends its argument's text.
-/

namespace ProverAsm.Runtime.X64.Fmt.Disp

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime.X64.Fmt.WStr (WStrPre)
open ProverAsm.Runtime.X64.FinishGrow (cZero cZero_spec)
open ProverAsm.Bus.X64.LayoutTables (rsp_sub)

set_option Elab.async false

@[expose] public section

/-- `Formatter::pad`'s and `Formatter::pad_integral`'s symbols, and its `write_prefix`'s. -/
def padSym : Label := "_RNvMsa_NtCskADBYZwJmSU_4core3fmtNtB5_9Formatter3pad"
@[inherit_doc padSym]
def padIntSym : Label := "_RNvMsa_NtCskADBYZwJmSU_4core3fmtNtB5_9Formatter12pad_integral"
@[inherit_doc padSym]
def prefixSym : Label := "_RNvNvMsa_NtCskADBYZwJmSU_4core3fmtNtB7_9Formatter12pad_integral12write_prefix"

/-- **The `Formatter` at `f`** and what its users read: the writer `a`, `String`'s table, no options; the table's word
of `write_str` and the decimal digits. -/
structure FCtx [Kraken.Labels] [View] (rt : Runtime) (S : Nat) (σ : RtState) (L : List (BitVec 64 × Nat)) (a : BitVec 64)
    (b : SBuf) (f : BitVec 64) (m : MachineData) : Prop where
  w : WPre rt S σ L a b m
  f0 : WordAt m.dmem f 8 a.toNat
  f8 : WordAt m.dmem (f + 8#64) 8 (addrOf strWriteVtLabel).toNat
  f16 : WordAt m.dmem (f + 16#64) 8 1610612768
  frd : RdN S σ a b m f 24
  cst : FmtConstsAt m.dmem
  vrd : RdN S σ a b m (addrOf strWriteVtLabel) 32
  drd : RdN S σ a b m (addrOf fmtDigitsLabel) 200

/-- **A `Display::fmt`'s precondition**: RDI the value of the argument `x`, whose text is `t`, RSI the `Formatter`. -/
structure DispPre [Kraken.Labels] [View] (rt : Runtime) (S : Nat) (σ : RtState) (L : List (BitVec 64 × Nat)) (a : BitVec 64)
    (b : SBuf) (x : FmtArg) (t : List UInt8) (m : MachineData) : Prop where
  c : FCtx rt S σ L a b (reg m .rsi) m
  rdi : reg m .rdi = BitVec.ofNat 64 x.val
  txt : x.TextAt m.dmem t
  rd : ∀ r ∈ x.reads, RdN S σ a b m r.1 r.2

/-- **A writer's contract** at the symbol `l`: from `P`, `bs` appended and `Ok`, or a stop. -/
def WSpec [Host] (tr : Steps) (l : Label) (rt : Runtime) (S : Nat) (σ : RtState) (L : List (BitVec 64 × Nat))
    (a : BitVec 64) (b : SBuf) (bs : List UInt8) (P : MachineData → Prop) : Prop :=
  SpecOr tr (WStop b (b.text.length + bs.length)) (Kraken.label! l) P fun m m' ↦ WPost rt S σ L a b bs m m' ∧ OkRet m'

/-- `pad`'s precondition: RDI the `Formatter`, the `bs` at RSI, RDX of them. -/
structure PadPre [Kraken.Labels] [View] (rt : Runtime) (S : Nat) (σ : RtState) (L : List (BitVec 64 × Nat)) (a : BitVec 64)
    (b : SBuf) (bs : List UInt8) (m : MachineData) : Prop where
  c : FCtx rt S σ L a b (reg m .rdi) m
  len : (reg m .rdx).toNat = bs.length
  bytes : BytesAt m.dmem (reg m .rsi) bs
  rd : RdN S σ a b m (reg m .rsi) bs.length

/-- `write_prefix`'s precondition with no sign (EDX `-1`) and no prefix (RCX `0`). -/
def PrefixPre [Kraken.Labels] [View] (rt : Runtime) (S : Nat) (σ : RtState) (L : List (BitVec 64 × Nat)) (a : BitVec 64)
    (b : SBuf) (m : MachineData) : Prop :=
  WPre rt S σ L a b m ∧ reg m .rdx = 4294967295#64 ∧ reg m .rcx = 0#64

/-- `pad_integral`'s precondition: RDI the `Formatter`, a number that is not negative (RSI `1`), the digits `bs` at R8,
R9 of them. -/
structure PadIntPre [Kraken.Labels] [View] (rt : Runtime) (S : Nat) (σ : RtState) (L : List (BitVec 64 × Nat))
    (a : BitVec 64) (b : SBuf) (bs : List UInt8) (m : MachineData) : Prop where
  c : FCtx rt S σ L a b (reg m .rdi) m
  rsi : reg m .rsi = 1#64
  len : (reg m .r9).toNat = bs.length
  bytes : BytesAt m.dmem (reg m .r8) bs
  rd : RdN S σ a b m (reg m .r8) bs.length

/-! ## The cuts -/

/-- `<&str>::fmt`'s entry, no frame: region 1 the `&str`. -/
def strEnt : Cut2 := Cut2.entry 0 [(5, 16)] [] [] 0 [1]

/-- `<String>::fmt`'s entry, no frame: region 1 the `String`. -/
def stringEnt : Cut2 := Cut2.entry 0 [(5, 24)] [] [] 0 [1]

/-- The `Formatter`'s words, region 1, and the table's, region 2. -/
def fmtWords : List Write :=
  [⟨1, 8, 8, .label strWriteVtLabel⟩, ⟨1, 16, 8, .lit 1610612768⟩, ⟨2, 24, 8, .label writeStrLabel⟩]

/-- `pad`'s entry: the frame of 88 bytes, the `Formatter`, the table. -/
def padEnt : Cut2 := Cut2.entry 88 [(5, 24)] [(strWriteVtLabel, 32)] fmtWords 0 [1, 2]

/-- `write_prefix`'s entry: the frame of 48 bytes. -/
def prefixEnt : Cut2 := Cut2.entry 48 [] [] [] 17 []

/-- `pad_integral`'s entry: the frame of 128 bytes, the `Formatter`, the table; its call of `write_prefix` returns to
51. -/
def padIntEnt : Cut2 := Cut2.entry 128 [(5, 24)] [(strWriteVtLabel, 32)] fmtWords 51 [1, 2]

/-- After `write_prefix`: RAX its result (ghost 30), RBX the writer (ghost 31). -/
def padIntPost : Cut2 where
  i := 51
  rs := [(17, 136), (18, 32)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .ptr 0 120), (.rax, .var 30), (.rbx, .var 31), (.r12, .var 8), (.r13, .var 9),
    (.r14, .label strWriteVtLabel)]
  words := [⟨0, 128, 8, .var 16⟩, ⟨0, 120, 8, .var 7⟩, ⟨0, 112, 8, .var 15⟩, ⟨0, 104, 8, .var 14⟩, ⟨0, 96, 8, .var 13⟩,
    ⟨0, 88, 8, .var 12⟩, ⟨0, 80, 8, .var 1⟩, ⟨1, 24, 8, .label writeStrLabel⟩]
  labels := [(strWriteVtLabel, 1)]
  dirty := [(0, 0, 128)]
  ro := [1]

sym_walk wStrV := run ProverX64V3Clmul.Runtime.FmtStrVerifier.code
  (jumpTable ProverX64V3Clmul.Runtime.FmtStrVerifier.code) [] strEnt.i strEnt.S

sym_walk wStrC := run ProverX64V3Clmul.Runtime.FmtStrCore.code
  (jumpTable ProverX64V3Clmul.Runtime.FmtStrCore.code) [] strEnt.i strEnt.S

sym_walk wString := run ProverX64V3Clmul.Runtime.FmtString.code
  (jumpTable ProverX64V3Clmul.Runtime.FmtString.code) [] stringEnt.i stringEnt.S

sym_walk wPad := run ProverX64V3Clmul.Runtime.FmtPad.code (jumpTable ProverX64V3Clmul.Runtime.FmtPad.code) []
  padEnt.i padEnt.S

sym_walk wPrefix := run ProverX64V3Clmul.Runtime.FmtWritePrefix.code
  (jumpTable ProverX64V3Clmul.Runtime.FmtWritePrefix.code) [] prefixEnt.i prefixEnt.S

sym_walk wPadInt := run ProverX64V3Clmul.Runtime.FmtPadIntegral.code
  (jumpTable ProverX64V3Clmul.Runtime.FmtPadIntegral.code) [] padIntEnt.i padIntEnt.S

sym_walk wPadIntPost := run ProverX64V3Clmul.Runtime.FmtPadIntegral.code
  (jumpTable ProverX64V3Clmul.Runtime.FmtPadIntegral.code) [] padIntPost.i padIntPost.S

end

public section

/-! ## The `Formatter` for a callee -/

section
variable [Kraken.Labels] [View] {rt : Runtime} {S Sf F : Nat} {σ0 σ : RtState} {L : List (BitVec 64 × Nat)}
  {a f : BitVec 64} {b0 b : SBuf} {m0 d1 : MachineData}

/-- Words and bytes that the function reads, where they are as at the entry. -/
theorem word_rd {n o v : Nat} {q : BitVec 64} (hq : RdN S σ0 a b0 m0 q n) (ho : o + 8 ≤ n)
    (hs : ∀ p, Rd S σ0 a b0 m0 p → d1.dmem.get? p = m0.dmem.get? p)
    (h : WordAt m0.dmem (q + BitVec.ofNat 64 o) 8 v) : WordAt d1.dmem (q + BitVec.ofNat 64 o) 8 v :=
  h.of_agree fun i hi ↦ hs _ (by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hq.2 _ (by omega))

/-- Bytes that the function reads, where they are as at the entry. -/
theorem bytes_rd {q : BitVec 64} {bs : List UInt8} (hq : RdN S σ0 a b0 m0 q bs.length)
    (hs : ∀ p, Rd S σ0 a b0 m0 p → d1.dmem.get? p = m0.dmem.get? p) (h : BytesAt m0.dmem q bs) :
    BytesAt d1.dmem q bs := fun i hi ↦ (hs _ (hq.2 i hi)).trans (h i hi)

/-- **The program's constants for a callee.** -/
theorem consts_rd (hv : RdN S σ0 a b0 m0 (addrOf strWriteVtLabel) 32)
    (hd : RdN S σ0 a b0 m0 (addrOf fmtDigitsLabel) 200)
    (hs : ∀ p, Rd S σ0 a b0 m0 p → d1.dmem.get? p = m0.dmem.get? p) (h : FmtConstsAt m0.dmem) :
    FmtConstsAt d1.dmem :=
  ⟨bytes_rd (by rw [fmtDigits_length]; exact hd) hs h.1, word_rd (o := 24) hv (by omega) hs h.2⟩

/-- **The `Formatter` for a callee**, entered `F` bytes below the entry's RSP. -/
theorem FCtx.move (h : FCtx rt S σ0 L a b0 f m0) (hr : Run rt σ0 L a b0 m0 σ b d1) (hSf : Sf + F ≤ S)
    (hd : rspOf d1 = rspOf m0 - BitVec.ofNat 64 F)
    (hs : ∀ p, Rd S σ0 a b0 m0 p → d1.dmem.get? p = m0.dmem.get? p) : FCtx rt Sf σ L a b f d1 where
  w := hr.pre h.w hSf hd
  f0 := by
    have := word_rd (o := 0) h.frd (by omega) hs (by rw [BitVec.add_zero]; exact h.f0)
    rwa [BitVec.add_zero] at this
  f8 := word_rd (o := 8) h.frd (by omega) hs h.f8
  f16 := word_rd (o := 16) h.frd (by omega) hs h.f16
  frd := hr.rdN h.w hSf hd h.frd
  cst := consts_rd h.vrd h.drd hs h.cst
  vrd := hr.rdN h.w hSf hd h.vrd
  drd := hr.rdN h.w hSf hd h.drd

/-- Bytes that the function reads are a region of its own. -/
theorem rd_own (hw : WPre rt S σ0 L a b0 m0) (hF : F ≤ S) {q : BitVec 64} {n : Nat} (hn : 0 < n)
    (h : RdN S σ0 a b0 m0 q n) : OwnV σ0 S F (GX a b0) m0 (q, n) :=
  ⟨⟨hn, h.1, fun i hi ↦ ⟨(h.2 i hi).not_out hw.rt.1 hF, (h.2 i hi).2.2.1⟩⟩, fun i hi ↦ (h.2 i hi).2.2.2.2⟩

omit [Kraken.Labels] [View] in
/-- The entry's RSP, as a callee entered at the same one has it. -/
theorem rsp0 (h : rspOf d1 = rspOf m0) : rspOf d1 = rspOf m0 - BitVec.ofNat 64 0 := by
  rw [h]
  exact (BitVec.sub_zero _).symm

end

/-! ## The entries whose regions are only read -/

section
variable [Host] [View] {k : Nat} {rt : Runtime} {S Sf F : Nat} {σ0 : RtState} {L : List (BitVec 64 × Nat)} {a : BitVec 64}
  {b0 : SBuf} {bs : List UInt8} {m0 : MachineData}

omit [View] in
/-- The object at RDI is region 1 of an entry. -/
theorem rdi_regs (F n : Nat) : (Cut2.entry F [(5, n)] [] [] 0 [1]).regions (entryG m0 F []) =
    (rspOf m0 - BitVec.ofNat 64 F, F + 8) :: [(reg m0 .rdi, n)] :=
  entry_regs (rest := [(5, n)]) (labs := []) (lw := []) (ret := 0) (ro := [1]) fun p hp ↦ by
    rw [List.mem_singleton] at hp
    subst hp
    show 5 < 18
    decide

omit [View] in
@[inherit_doc rdi_regs]
theorem rdi_base (F n : Nat) : ((Cut2.entry F [(5, n)] [] [] 0 [1]).envAt k (entryG m0 F []) m0).base 1 =
    reg m0 .rdi :=
  base_of (r := 0) (rdi_regs F n) (x := (reg m0 .rdi, n)) rfl

/-- The entry of a function that only reads the object at RDI. -/
theorem ent_rdi (hw : WPre rt S σ0 L a b0 m0) (hF : F ≤ S) {n : Nat} (hn : 0 < n)
    (h : RdN S σ0 a b0 m0 (reg m0 .rdi) n) :
    AtF k m0 F (Out σ0 S F (GX a b0) m0) NoH (Cut2.entry F [(5, n)] [] [] 0 [1]) (fun _ d ↦ d.df = false)
      (entryG m0 F []) ⟨m0, Host.addrOf k⟩ (rtRel (Rl σ0 b0.In)) := by
  refine entryV (rest := [(5, n)]) (labs := []) (lw := []) (ret := 0) (ro := [1]) (rs0 := [(reg m0 .rdi, n)])
    hw.rt hF hw.off hw.stk (rdi_regs F n) ?_ ?_ ?_ (fun _ h ↦ by cases h) hw.df
  · intro x hx
    rw [List.mem_singleton] at hx
    subst hx
    exact rd_own hw hF hn h
  · intro r r' x x' _ hne h h'
    have h1 : r < 1 := (List.getElem?_eq_some_iff.mp h).1
    have h2 : r' < 1 := (List.getElem?_eq_some_iff.mp h').1
    omega
  · intro r x hro h
    have h1 : r < 1 := (List.getElem?_eq_some_iff.mp h).1
    rw [List.mem_singleton] at hro
    omega

/-- The entry of a function given a `Formatter` at RDI: its words and the table's. -/
theorem ent_fmt (hc : FCtx rt S σ0 L a b0 (reg m0 .rdi) m0) (hF : F ≤ S) (ret : Nat) :
    AtF k m0 F (Out σ0 S F (GX a b0) m0) NoH
      (Cut2.entry F [(5, 24)] [(strWriteVtLabel, 32)] fmtWords ret [1, 2]) (fun _ d ↦ d.df = false)
      (entryG m0 F [(strWriteVtLabel, 32)]) ⟨m0, Host.addrOf k⟩ (rtRel (Rl σ0 b0.In)) := by
  have hw := hc.w
  have hrs := entry_regs (m0 := m0) (F := F) (rest := [(5, 24)]) (labs := [(strWriteVtLabel, 32)]) (lw := fmtWords)
    (ret := ret) (ro := [1, 2]) (by decide)
  refine entryV (rest := [(5, 24)]) (labs := [(strWriteVtLabel, 32)]) (lw := fmtWords) (ret := ret) (ro := [1, 2])
    (rs0 := [(reg m0 .rdi, 24), (addrOf strWriteVtLabel, 32)]) hw.rt hF hw.off hw.stk hrs ?_ ?_ ?_ ?_ hw.df
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact rd_own hw hF (Nat.succ_pos 23) hc.frd
    · exact rd_own hw hF (Nat.succ_pos 31) hc.vrd
  · intro r r' x x' hro _ h _
    have h1 : r < 2 := (List.getElem?_eq_some_iff.mp h).1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hro
    omega
  · intro r x hro h
    have h1 : r < 2 := (List.getElem?_eq_some_iff.mp h).1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hro
    omega
  · have hb1 : ((Cut2.entry F [(5, 24)] [(strWriteVtLabel, 32)] fmtWords ret [1, 2]).envAt k
        (entryG m0 F [(strWriteVtLabel, 32)]) m0).base 1 = reg m0 .rdi :=
      base_of (r := 0) hrs (x := (reg m0 .rdi, 24)) rfl
    have hb2 : ((Cut2.entry F [(5, 24)] [(strWriteVtLabel, 32)] fmtWords ret [1, 2]).envAt k
        (entryG m0 F [(strWriteVtLabel, 32)]) m0).base 2 = addrOf strWriteVtLabel :=
      base_of (r := 1) hrs (x := (addrOf strWriteVtLabel, 32)) rfl
    intro w hwm i hi
    simp only [fmtWords, List.mem_cons, List.not_mem_nil, or_false] at hwm
    rcases hwm with rfl | rfl | rfl
    · rw [hb1, BitVec.ofNat_add, ← BitVec.add_assoc]
      exact word_byte hc.f8 hi
    · rw [hb1, BitVec.ofNat_add, ← BitVec.add_assoc]
      exact word_byte (x := 1610612768#64) hc.f16 hi
    · rw [hb2, BitVec.ofNat_add, ← BitVec.add_assoc]
      exact word_byte hc.cst.2 hi

/-! ## `pad` -/

/-- **`pad` meets its contract**, given `write_str`'s. -/
theorem pad_spec {tr : Steps} [TakesV tr]
    (hp : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.FmtPad.code k) (hF : 88 ≤ S)
    (hws : ∀ σ b, WSpec tr writeStrLabel rt S σ L a b bs (WStrPre rt S σ L a b bs)) :
    WSpec tr padSym rt S σ0 L a b0 bs (PadPre rt S σ0 L a b0 bs) := by
  intro m0 hpre
  have hc := hpre.c
  have hw := hc.w
  rw [show Kraken.label! padSym = Host.addrOf k from hp.label (j := 0) rfl]
  have hA := ent_fmt (k := k) hc hF 0
  refine walkV hp hA (cuts := []) (jt := jumpTable ProverX64V3Clmul.Runtime.FmtPad.code) wPad ⟨trivial, trivial⟩
    ⟨?_, trivial⟩
  intro st1 ⟨hm, _, hpc⟩
  have hr1 := wleaf hw hF hA rfl hm (by decide +kernel) hw.run
  have hsame := fun p hp ↦ rd_leaf (p := p) hw hF hA rfl rfl hm (by decide +kernel) hp
  have hrsp := (ProverAsm.Commit.X64.Finish.At2.tail_rt hA.toAt2 hm (lim := [(0, 0, 88)]) (by decide +kernel)).1
  have hd := rsp0 hrsp
  have hb1 : (padEnt.envAt k (entryG m0 88 [(strWriteVtLabel, 32)]) m0).base 1 = reg m0 .rdi := base_of (r := 0)
    (entry_regs (m0 := m0) (F := 88) (rest := [(5, 24)]) (labs := [(strWriteVtLabel, 32)])
    (lw := fmtWords) (ret := 0) (ro := [1, 2]) (by decide)) (x := (reg m0 .rdi, 24)) rfl
  have hdi : reg st1.data .rdi = a := BitVec.eq_of_toNat_eq (by
    rw [show reg st1.data .rdi = _ from hm.regs .rdi (.load 1 0 8) rfl]
    refine load_word ?_ a.isLt
    rw [BitVec.add_zero]
    exact hb1 ▸ hc.f0)
  have hsi : reg st1.data .rsi = reg m0 .rsi := (hm.regs .rsi (.var 4) rfl).trans (hA.fixed.regs .rsi)
  have hdx : reg st1.data .rdx = reg m0 .rdx := (hm.regs .rdx (.var 3) rfl).trans (hA.fixed.regs .rdx)
  exact wtail hw hF (Nat.le_refl S) hA rfl hm (by decide +kernel) rfl hw.run hpc (hws σ0 b0)
    { w := hr1.pre hw (F := 0) (by omega) hd
      rdi := hdi
      len := by rw [hdx]; exact hpre.len
      bytes := by rw [hsi]; exact bytes_rd hpre.rd hsame hpre.bytes
      rd := by rw [hsi]; exact hr1.rdN hw (F := 0) (by omega) hd hpre.rd } rfl (Nat.le_max_left _ _)

/-! ## The strings -/

/-- A `Display::fmt` that tail-calls `pad` with no frame of its own: the leaf, whichever of the three. -/
theorem to_pad {tr : Steps} [TakesV tr]
    (hw : WPre rt S σ0 L a b0 m0) {x : FmtArg} (hpre : DispPre rt S σ0 L a b0 x bs m0) {n : Nat}
    (hA : AtF k m0 0 (Out σ0 S 0 (GX a b0) m0) NoH (Cut2.entry 0 [(5, n)] [] [] 0 [1]) (fun _ d ↦ d.df = false)
      (entryG m0 0 []) ⟨m0, Host.addrOf k⟩ (rtRel (Rl σ0 b0.In))) {Sy : SState} {st1 : MachineState}
    (hm : Match ((Cut2.entry 0 [(5, n)] [] [] 0 [1]).envAt k (entryG m0 0 []) m0) Sy st1.data)
    (hpc : st1.pc = Kraken.label! padSym) (hmem : Sy.mem = []) (hdi : Sy.reg .rdi = some (.var 4))
    (hok : ProverAsm.Commit.X64.Finish.tailOk 0 (Cut2.entry 0 [(5, n)] [] [] 0 [1]).toCut Sy [(0, 0, 0)] = true)
    {q : BitVec 64} (hsi : reg st1.data .rsi = q) (hdx : (reg st1.data .rdx).toNat = bs.length)
    (hby : BytesAt m0.dmem q bs) (hrd : RdN S σ0 a b0 m0 q bs.length)
    (hpad : ∀ σ b, WSpec tr padSym rt S σ L a b bs (PadPre rt S σ L a b bs)) :
    Eventually tr (fun st2 ↦ (st2.pc = retOf m0 ∧ rspOf st2.data = rspOf m0 + 8#64 ∧
      WPost rt S σ0 L a b0 bs m0 st2.data ∧ OkRet st2.data) ∨ WStop b0 (b0.text.length + bs.length) st2) st1 := by
  have hwr : writesWithin Sy [(0, 0, 0)] = true := by unfold writesWithin; rw [hmem]; rfl
  have hr1 := wleaf hw (Nat.zero_le S) hA rfl hm hwr hw.run
  have hsame := fun p hp ↦ rd_leaf (p := p) hw (Nat.zero_le S) hA rfl rfl hm hwr hp
  have hd := rsp0 (ProverAsm.Commit.X64.Finish.At2.tail_rt hA.toAt2 hm hok).1
  have hdi' : reg st1.data .rdi = reg m0 .rsi := (hm.regs .rdi (.var 4) hdi).trans (hA.fixed.regs .rsi)
  exact wtail hw (Nat.zero_le S) (Nat.le_refl S) hA rfl hm hok rfl hw.run hpc (hpad σ0 b0)
    { c := by rw [hdi']; exact hpre.c.move hr1 (F := 0) (by omega) hd hsame
      len := hdx
      bytes := by rw [hsi]; exact bytes_rd hrd hsame hby
      rd := by rw [hsi]; exact hr1.rdN hw (F := 0) (by omega) hd hrd } rfl (Nat.le_max_left _ _)

/-- **`<&str as Display>::fmt`**, both copies: the same code, so the same walk. -/
private theorem str_spec {tr : Steps} [TakesV tr]
    {code : List Directive} {l : Label} (hp : NativeRustcX64.Placed code k) (hl : Kraken.label! l = Host.addrOf k)
    (hwalk : run code (jumpTable code) [] strEnt.i strEnt.S = some [⟨[], wStrV.S0, .out padSym⟩])
    (hpad : ∀ σ b, WSpec tr padSym rt S σ L a b bs (PadPre rt S σ L a b bs)) {p q n : Nat} :
    WSpec tr l rt S σ0 L a b0 bs (DispPre rt S σ0 L a b0 (.str p q n) bs) := by
  intro m0 hpre
  have hw := hpre.c.w
  obtain ⟨h0, h8, hn, hby⟩ := hpre.txt
  have hrdi : reg m0 .rdi = BitVec.ofNat 64 p := hpre.rdi
  have r1 : RdN S σ0 a b0 m0 (reg m0 .rdi) 16 := by rw [hrdi]; exact hpre.rd (BitVec.ofNat 64 p, 16) List.mem_cons_self
  have r2 : RdN S σ0 a b0 m0 (BitVec.ofNat 64 q) bs.length := by
    rw [hn]
    exact hpre.rd (BitVec.ofNat 64 q, n) (List.mem_cons_of_mem _ List.mem_cons_self)
  rw [hl]
  have hA := ent_rdi (k := k) hw (Nat.zero_le S) (by decide) r1
  refine walkV hp hA (cuts := []) (jt := jumpTable code) hwalk ⟨trivial, trivial⟩ ⟨?_, trivial⟩
  intro st1 ⟨hm, _, hpc⟩
  have hb1 : (strEnt.envAt k (entryG m0 0 []) m0).base 1 = BitVec.ofNat 64 p :=
    (rdi_base 0 16).trans hrdi
  refine to_pad hw hpre hA hm hpc rfl rfl (by decide +kernel) (q := BitVec.ofNat 64 q) ?_ ?_ hby r2 hpad
  · refine BitVec.eq_of_toNat_eq ?_
    have hv := ProverAsm.Runtime.wordOf_lt_pow m0.dmem (BitVec.ofNat 64 p) 8
    rw [h0.2] at hv
    rw [show reg st1.data .rsi = _ from hm.regs .rsi (.load 1 0 8) rfl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv]
    exact load_word (by rw [BitVec.add_zero]; exact hb1 ▸ h0) hv
  · have hv := ProverAsm.Runtime.wordOf_lt_pow m0.dmem (BitVec.ofNat 64 p + 8#64) 8
    rw [h8.2] at hv
    rw [show reg st1.data .rdx = _ from hm.regs .rdx (.load 1 8 8) rfl, hn]
    exact load_word (hb1 ▸ h8) hv

/-- `<&str as Display>::fmt`, `verifier`'s copy. -/
theorem strVerifier_spec {tr : Steps} [TakesV tr]
    (hp : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.FmtStrVerifier.code k)
    (hpad : ∀ σ b, WSpec tr padSym rt S σ L a b bs (PadPre rt S σ L a b bs)) {p q n : Nat} :
    WSpec tr "_RNvXs1i_NtCskADBYZwJmSU_4core3fmtReNtB6_7Display3fmtCs2L9M1WNSt1a_8verifier" rt S σ0 L a b0 bs
      (DispPre rt S σ0 L a b0 (.str p q n) bs) :=
  str_spec hp (hp.label (j := 0) rfl) (by decide +kernel) hpad

/-- `<&str as Display>::fmt`, `lean_vm_core`'s copy. -/
theorem strCore_spec {tr : Steps} [TakesV tr]
    (hp : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.FmtStrCore.code k)
    (hpad : ∀ σ b, WSpec tr padSym rt S σ L a b bs (PadPre rt S σ L a b bs)) {p q n : Nat} :
    WSpec tr "_RNvXs1i_NtCskADBYZwJmSU_4core3fmtReNtB6_7Display3fmtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul" rt S σ0 L a
      b0 bs (DispPre rt S σ0 L a b0 (.str p q n) bs) :=
  str_spec hp (hp.label (j := 0) rfl) (by decide +kernel) hpad

/-- `<String as Display>::fmt`'s symbol. -/
@[expose] def stringSym : Label :=
  "_RNvXsq_NtCsgFX3jaOk65H_5alloc6stringNtB5_6StringNtNtCskADBYZwJmSU_4core3fmt7Display3fmt.294"

/-- **`<String as Display>::fmt`.** -/
theorem string_spec {tr : Steps} [TakesV tr]
    (hp : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.FmtString.code k)
    (hpad : ∀ σ b, WSpec tr padSym rt S σ L a b bs (PadPre rt S σ L a b bs)) {p q n : Nat} :
    WSpec tr stringSym rt S σ0 L a b0 bs (DispPre rt S σ0 L a b0 (.string p q n) bs) := by
  intro m0 hpre
  have hw := hpre.c.w
  obtain ⟨h0, h8, hn, hby⟩ := hpre.txt
  have hrdi : reg m0 .rdi = BitVec.ofNat 64 p := hpre.rdi
  have r1 : RdN S σ0 a b0 m0 (reg m0 .rdi) 24 := by rw [hrdi]; exact hpre.rd (BitVec.ofNat 64 p, 24) List.mem_cons_self
  have r2 : RdN S σ0 a b0 m0 (BitVec.ofNat 64 q) bs.length := by
    rw [hn]
    exact hpre.rd (BitVec.ofNat 64 q, n) (List.mem_cons_of_mem _ List.mem_cons_self)
  rw [show Kraken.label! stringSym = Host.addrOf k from hp.label (j := 0) rfl]
  have hA := ent_rdi (k := k) hw (Nat.zero_le S) (by decide) r1
  refine walkV hp hA (cuts := []) (jt := jumpTable ProverX64V3Clmul.Runtime.FmtString.code) wString
    ⟨trivial, trivial⟩ ⟨?_, trivial⟩
  intro st1 ⟨hm, _, hpc⟩
  have hb1 : (stringEnt.envAt k (entryG m0 0 []) m0).base 1 = BitVec.ofNat 64 p :=
    (rdi_base 0 24).trans hrdi
  refine to_pad hw hpre hA hm hpc rfl rfl (by decide +kernel) (q := BitVec.ofNat 64 q) ?_ ?_ hby r2 hpad
  · refine BitVec.eq_of_toNat_eq ?_
    have hv := ProverAsm.Runtime.wordOf_lt_pow m0.dmem (BitVec.ofNat 64 p + 8#64) 8
    rw [h0.2] at hv
    rw [show reg st1.data .rsi = _ from hm.regs .rsi (.load 1 8 8) rfl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv]
    exact load_word (hb1 ▸ h0) hv
  · have hv := ProverAsm.Runtime.wordOf_lt_pow m0.dmem (BitVec.ofNat 64 p + 16#64) 8
    rw [h8.2] at hv
    rw [show reg st1.data .rdx = _ from hm.regs .rdx (.load 1 16 8) rfl, hn]
    exact load_word (hb1 ▸ h8) hv

/-! ## `write_prefix` and `pad_integral` -/

/-- **`write_prefix` without a sign and a prefix** writes nothing. -/
theorem prefix_spec {tr : Steps} [TakesV tr]
    (hp : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.FmtWritePrefix.code k) (hF : 48 ≤ S) :
    WSpec tr prefixSym rt S σ0 L a b0 [] (PrefixPre rt S σ0 L a b0) := by
  intro m0 ⟨hw, hdx, hcx⟩
  rw [show Kraken.label! prefixSym = Host.addrOf k from hp.label (j := 0) rfl]
  have hA : AtF k m0 48 (Out σ0 S 48 (GX a b0) m0) NoH prefixEnt (fun _ d ↦ d.df = false) (entryG m0 48 [])
      ⟨m0, Host.addrOf k⟩ (rtRel (Rl σ0 b0.In)) :=
    entryV (rest := []) (labs := []) (lw := []) (ret := 17) (ro := []) (rs0 := []) hw.rt hF hw.off
      hw.stk (entry_regs (by decide)) (fun _ h ↦ by cases h) (fun _ _ _ _ _ _ h ↦ by cases h)
      (fun _ _ _ h ↦ by cases h) (fun _ h ↦ by cases h) hw.df
  have hv3 : (prefixEnt.envAt k (entryG m0 48 []) m0).vars 3 = 4294967295#64 := (hA.fixed.regs .rdx).trans hdx
  have hv2 : (prefixEnt.envAt k (entryG m0 48 []) m0).vars 2 = 0#64 := (hA.fixed.regs .rcx).trans hcx
  have h2 : (cZero (.var 2)).eval (prefixEnt.envAt k (entryG m0 48 []) m0) = true := by
    simp only [cZero, SBool.eval, Sym.eval, hv2]
    decide
  have h3 : (SBool.cmp .eq .W32 (.var 3) (.lit 18446744073709551615)).eval (prefixEnt.envAt k (entryG m0 48 []) m0) =
      true := by
    simp only [SBool.eval, Sym.eval, hv3]
    decide
  refine walkV hp hA (cuts := []) (jt := jumpTable ProverX64V3Clmul.Runtime.FmtWritePrefix.code) wPrefix
    ⟨trivial, trivial, trivial, trivial⟩ ⟨?_, ?_, ?_, trivial⟩
  · intro st1 ⟨hm, _, hpc⟩
    obtain ⟨h1, h2, h3⟩ := wret hw hF hA rfl hm hpc (by decide +kernel) rfl hw.run (bs := [])
      (List.append_nil _).symm (Nat.le_max_left _ _)
    refine .done _ (.inl ⟨h1, h2, h3, ?_⟩)
    show (reg st1.data .rax).setWidth 8 = 0#8
    rw [show reg st1.data .rax = _ from hm.regs .rax (.lit 0) rfl]
    rfl
  · intro st1 ⟨_, hc, _⟩
    exact absurd (h2.symm.trans hc.1) (by decide)
  · intro st1 ⟨_, hc, _⟩
    exact absurd (h3.symm.trans hc.1) (by decide)

omit [View] in
/-- A result whose low byte is `0` passes `test cl, cl`. -/
theorem al_test {env : Env} {j : Nat} (h : (env.vars j).setWidth 8 = 0#8) :
    (SBool.not (.cmp .eq .W8 (.bin .and .W8 (.un .trunc .W32 (.var j)) (.un .trunc .W32 (.var j))) (.lit 0))).eval env =
      false := by
  have e : (((env.vars j).setWidth 32).setWidth 64).setWidth 8 = 0#8 := by
    rw [← h]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth]
    omega
  simp only [SBool.eval, Sym.eval, BinOp.apply, UnOp.apply, CmpOp.apply, low, ext, Width.bits, BitVec.and_self, e]
  decide

/-- **`pad_integral` meets its contract**: the digits, no sign and no prefix. -/
theorem padInt_spec {tr : Steps} [TakesV tr]
    (hp : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.FmtPadIntegral.code k) (hS : Sf + 128 ≤ S)
    (hpx : ∀ σ b, WSpec tr prefixSym rt Sf σ L a b [] (PrefixPre rt Sf σ L a b))
    (hws : ∀ σ b, WSpec tr writeStrLabel rt S σ L a b bs (WStrPre rt S σ L a b bs)) :
    WSpec tr padIntSym rt S σ0 L a b0 bs (PadIntPre rt S σ0 L a b0 bs) := by
  intro m0 hpre
  have hF : 128 ≤ S := by omega
  have hc := hpre.c
  have hw := hc.w
  rw [show Kraken.label! padIntSym = Host.addrOf k from hp.label (j := 0) rfl]
  have hA := ent_fmt (k := k) hc hF 51
  have hv4 : (padIntEnt.envAt k (entryG m0 128 [(strWriteVtLabel, 32)]) m0).vars 4 = 1#64 :=
    (hA.fixed.regs .rsi).trans hpre.rsi
  have h4 : (SBool.cmp .eq .W32 (.bin .and .W32 (.var 4) (.var 4)) (.lit 0)).eval
      (padIntEnt.envAt k (entryG m0 128 [(strWriteVtLabel, 32)]) m0) = false := by
    simp only [SBool.eval, Sym.eval, hv4]
    decide
  have hb1 : (padIntEnt.envAt k (entryG m0 128 [(strWriteVtLabel, 32)]) m0).base 1 = reg m0 .rdi := base_of (r := 0)
    (entry_regs (m0 := m0) (F := 128) (rest := [(5, 24)]) (labs := [(strWriteVtLabel, 32)])
    (lw := fmtWords) (ret := 51) (ro := [1, 2]) (by decide)) (x := (reg m0 .rdi, 24)) rfl
  have ha : (Sym.load 1 0 8).eval (padIntEnt.envAt k (entryG m0 128 [(strWriteVtLabel, 32)]) m0) = a :=
    BitVec.eq_of_toNat_eq (load_word (by rw [BitVec.add_zero]; exact hb1 ▸ hc.f0) a.isLt)
  -- after `write_prefix`
  let P' : (Nat → BitVec 64) → MachineData → Prop := fun g d ↦ ∃ σ b, b.text = b0.text ++ [] ∧
    Run rt σ0 L a b0 m0 σ b d ∧ (g 30).setWidth 8 = 0#8 ∧ g 31 = a ∧ CapLe b0 b (b0.text.length + bs.length)
  suffices h : Eventually tr (fun st2 ↦
      (∃ g', AtF k m0 128 (Out σ0 S 128 (GX a b0) m0) NoH padIntPost P' g' st2 (rtRel (Rl σ0 b0.In))) ∨ WStop b0 (b0.text.length + bs.length) st2)
        ⟨m0, Host.addrOf k⟩ by
    refine Eventually.bindR h fun st h ↦ ?_
    rcases h with ⟨g, hA⟩ | h
    swap
    · exact .done _ (.inr h)
    obtain ⟨σ, b, htx, hr, hal, hg31, hcl⟩ := hA.p
    refine walkV hp hA (cuts := []) (jt := jumpTable ProverX64V3Clmul.Runtime.FmtPadIntegral.code) wPadIntPost
      ⟨trivial, trivial, trivial⟩ ⟨?_, ?_, trivial⟩
    · intro st1 ⟨_, hc, _⟩
      exact absurd (((al_test (env := padIntPost.envAt k g st.data) (j := 30) hal).symm.trans hc.1)) (by decide)
    · intro st1 ⟨hm, _, hpc⟩
      have hr1 := wleaf hw hF hA rfl hm (by decide +kernel) hr
      have hsame := fun p hp ↦ rd_leaf (p := p) hw hF hA rfl rfl hm (by decide +kernel) hp
      have hd := rsp0 (ProverAsm.Commit.X64.Finish.At2.tail_rt hA.toAt2 hm (lim := [(0, 0, 128)]) (by decide +kernel)).1
      have hsi : reg st1.data .rsi = reg m0 .r8 := (hm.regs .rsi (.var 8) rfl).trans (hA.fixed.regs .r8)
      have hdx : reg st1.data .rdx = reg m0 .r9 := (hm.regs .rdx (.var 9) rfl).trans (hA.fixed.regs .r9)
      exact wtail hw hF (Nat.le_refl S) hA rfl hm (by decide +kernel) rfl hr hpc (hws σ b)
        { w := hr1.pre hw (F := 0) (by omega) hd
          rdi := (hm.regs .rdi (.var 31) rfl).trans hg31
          len := by rw [hdx]; exact hpre.len
          bytes := by rw [hsi]; exact bytes_rd hpre.rd hsame hpre.bytes
          rd := by rw [hsi]; exact hr1.rdN hw (F := 0) (by omega) hd hpre.rd } (by rw [htx, List.append_nil]) hcl
  refine walkV hp hA (cuts := []) (jt := jumpTable ProverX64V3Clmul.Runtime.FmtPadIntegral.code) wPadInt
    ⟨rfl, trivial, rfl, trivial, trivial⟩ ⟨?_, ?_, ?_, ?_, trivial⟩
  · intro st1 ⟨_, hc, _⟩
    exact absurd (h4.symm.trans hc.2.1) (by decide)
  · intro st1 ⟨_, hc, _⟩
    exact absurd (h4.symm.trans hc.2.1) (by decide)
  · intro st1 ⟨hm, _, hpc⟩
    have hr1 := wleaf hw hF hA rfl hm (by decide +kernel) hw.run
    have hd := rsp_leaf hA.toAt2 rfl hm rfl
    refine wcall (B := padIntPost) hw hS hA rfl rfl hm (by decide +kernel) rfl hw.run hpc (hpx σ0 b0)
      (n := b0.text.length + bs.length) (Nat.le_add_right _ _) (Nat.le_max_left _ _)
      ⟨hr1.pre hw hS hd, hm.regs .rdx (.lit 4294967295) rfl, hm.regs .rcx (.lit 0) rfl⟩ rfl
      (σs := [(31, .load 1 0 8)]) (res := [(.rax, 30)]) (by decide +kernel) rfl rfl (by decide +kernel)
      fun d2 σ' b' ht hc hr hok ↦ ⟨σ', b', ht, hr, hok, ha, hc⟩
  · intro st1 ⟨_, hc, _⟩
    have h := hc.1
    simp only [SBool.eval, Sym.eval, CmpOp.apply, low, Width.bits, BitVec.setWidth_eq, BitVec.ult,
      BitVec.toNat_ofNat, Nat.zero_mod, Nat.not_lt_zero, decide_false, Bool.not_false] at h
    cases h

end

end

#guard_axioms pad_spec
#guard_axioms strVerifier_spec
#guard_axioms strCore_spec
#guard_axioms string_spec
#guard_axioms padInt_spec

end ProverAsm.Runtime.X64.Fmt.Disp
