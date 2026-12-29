module

public import ProverAsm.Runtime.X64.Fmt.Grow
import ProverAsm.Runtime.Word
public import Bridge.ProverX64V3Clmul.Code.Runtime.ReserveAlloc
public meta import Bridge.ProverX64V3Clmul.Code.Runtime.ReserveAlloc
import ProverAsm.Heavy

/-!
# `do_reserve_and_handle` of `alloc`, by its cuts

`RawVecInner::reserve::do_reserve_and_handle(&mut vec.buf, len, additional)` (RDI, RSI, RDX) of the `alloc` crate, for
bytes, as `String`'s `write_str` calls it: it regrows the buffer to the largest of `len + additional`, twice the
capacity and `8`, with `finish_growB7_`, or stops at `handle_error`. The length and the text stay.

The cuts: the entry (the frame of 64 bytes, the header's first 16 bytes), `ovf` before the first `handle_error`
(`len + additional` overflowed), `post` after `finish_grow`.
-/

namespace ProverAsm.Runtime.X64.Fmt.Rsv

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Runtime.ReserveAlloc
open ProverAsm.Runtime (word_of_wordAt)
open ProverAsm.Runtime.X64.Reserve (wordAt_at sumS dblS m1S cOvf cOvf_carry max_ite ult_eq)
open ProverAsm.Runtime.X64.Fmt.Grow (GrowPre GrowPost Grown growSym old_out)
open ProverAsm.Bus.X64.LayoutTables (rsp_sub rtPre_callee_stack rtPre_callee_scratch)

set_option Elab.async false

@[expose] public section

/-- The entry; the call of `finish_grow` returns to directive 21. -/
def entry : Cut2 := Cut2.entry 64 [(5, 16)] [] [] 21

/-- `len + additional` overflowed: the call of `handle_error` returns to 34. -/
def ovf : Cut2 where
  i := 31
  rs := [(17, 72), (5, 16)]
  regs := [(.rsp, .ptr 0 8)]
  words := [⟨0, 64, 8, .var 16⟩]
  dirty := [(0, 0, 64)]
  ret := 34

/-- After `finish_grow`: R14 the new capacity (ghost 20), the result's tag (ghost 21) and pointer (ghost 22). -/
def post : Cut2 where
  i := 21
  rs := [(17, 72), (5, 16)]
  regs := [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0), (.r14, .var 20), (.rbp, .ptr 0 56), (.r12, .var 12), (.r13, .var 13),
    (.r15, .var 15)]
  words := [⟨0, 64, 8, .var 16⟩, ⟨0, 56, 8, .var 7⟩, ⟨0, 48, 8, .var 14⟩, ⟨0, 40, 8, .var 1⟩, ⟨0, 16, 8, .var 21⟩,
    ⟨0, 24, 8, .var 22⟩]
  dirty := [(0, 0, 64)]
  ret := 38

sym_walk wEntry := run code (jumpTable code) [31] entry.i entry.S

sym_walk wOvf := run code (jumpTable code) [] ovf.i ovf.S

sym_walk wPost := run code (jumpTable code) [] post.i post.S

/-- The new capacity: the larger of `len + additional` and twice the capacity, at least `8`. -/
def ncapS : Sym := .ite (.not (.cmp .ult .W64 m1S (.lit 9))) m1S (.lit 8)

/-- `do_reserve_and_handle`'s symbol in `alloc`. -/
def rsvSym : Label :=
  "_RINvNvMs2_NtCsgFX3jaOk65H_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalEBa_"

/-- The precondition: a writer's, RDI the header, RSI the text's length, RDX the length of the bytes `bs` to come. -/
def RsvPre [Kraken.Labels] [View] (rt : Runtime) (S : Nat) (σ : RtState) (L : List (BitVec 64 × Nat)) (a : BitVec 64)
    (b : SBuf) (bs : List UInt8) (m : MachineData) : Prop :=
  WPre rt S σ L a b m ∧ reg m .rdi = a ∧ (reg m .rsi).toNat = b.text.length ∧ (reg m .rdx).toNat = bs.length

/-- The postcondition: the same text, room for RDX more bytes; the capacity at most twice the bytes and `8` when they
did not fit before. -/
structure RsvPost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (L : List (BitVec 64 × Nat)) (a : BitVec 64)
    (b : SBuf) (m m' : MachineData) : Prop where
  saved : SavedOff (Rl σ b.In) m m'
  same : SameOutside m.dmem m'.dmem fun p ↦ σ.own p ∨ scratch m S p ∨ GX a b p ∨ (m.dmem.get? p).isNone
  run : ∃ σ' b', b'.text = b.text ∧ b.text.length + (reg m .rdx).toNat ≤ b'.cap ∧
    (b.cap ≤ b.text.length + (reg m .rdx).toNat → b'.cap ≤ 2 * (b.text.length + (reg m .rdx).toNat) + 8) ∧
      Run rt σ L a b m σ' b' m'

/-- After `finish_grow`: its error, or the new block of the new capacity. -/
def PostP [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (L : List (BitVec 64 × Nat)) (b : SBuf) (m0 : MachineData)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  d.df = false ∧ (g 20).toNat ≤ max (b.text.length + (reg m0 .rdx).toNat) (max (2 * b.cap) 8) ∧
    (g 21 = 1#64 ∧ ((g 20).toNat < 2 ^ 63 → g 22 = 1#64) ∨ g 21 = 0#64 ∧ HoleKept m0 d ∧ g 22 ≠ 0 ∧ (g 20).toNat < 2 ^ 63 ∧ 0 < (g 20).toNat ∧
    b.text.length + (reg m0 .rdx).toNat ≤ (g 20).toNat ∧
      ∃ σ1, Grown rt σ0 L b m0 (g 22) (g 20).toNat σ1 d.dmem)

end

public section

/-- **The new capacity** is at least `len + additional`, which does not overflow, and `8`. -/
theorem ncap_spec [Kraken.Labels] {env : Env} (hov : cOvf.eval env = false) :
    (env.vars 3).toNat + (env.vars 4).toNat ≤ (ncapS.eval env).toNat ∧ 8 ≤ (ncapS.eval env).toNat := by
  have hs : (sumS.eval env).toNat = (env.vars 3).toNat + (env.vars 4).toNat := by
    simp only [cOvf, SBool.eval, Sym.eval, CmpOp.apply, low, Width.bits, BitVec.setWidth_eq,
      bne_eq_false_iff_eq, BitVec.unsigned] at hov
    simp only [sumS, Sym.eval, BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq]
    have := BitVec.toNat_add (env.vars 3) (env.vars 4)
    omega
  have e1 : m1S.eval env = if (!(sumS.eval env).ult (dblS.eval env) &&
      !(sumS.eval env) == (dblS.eval env)) = true then sumS.eval env else dblS.eval env := by
    simp only [m1S, Sym.eval, SBool.eval, CmpOp.apply, low, Width.bits, BitVec.setWidth_eq]
  have e2 : ncapS.eval env = if (!(m1S.eval env).ult (BitVec.ofNat 64 9)) = true then m1S.eval env
      else BitVec.ofNat 64 8 := by
    simp only [ncapS, Sym.eval, SBool.eval, CmpOp.apply, low, Width.bits, BitVec.setWidth_eq]
  have hm := max_ite (sumS.eval env) (dblS.eval env)
  rw [← e1] at hm
  rw [e2, ult_eq]
  have h9 : (BitVec.ofNat 64 9).toNat = 9 := rfl
  by_cases hc : (m1S.eval env).toNat < 9
  · have h8 : (BitVec.ofNat 64 8).toNat = 8 := rfl
    simp only [h9, hc, decide_true, Bool.not_true, Bool.false_eq_true, ite_false, h8]
    omega
  · simp only [h9, hc, decide_false, Bool.not_false, ite_true]
    omega

/-- **The new capacity** is `len + additional`, twice the capacity or `8` at most. -/
theorem ncap_ub [Kraken.Labels] {env : Env} : (ncapS.eval env).toNat ≤
    max ((env.vars 3).toNat + (env.vars 4).toNat) (max (2 * (env.load 1 0 8).toNat) 8) := by
  have hs : (sumS.eval env).toNat ≤ (env.vars 3).toNat + (env.vars 4).toNat := by
    simp only [sumS, Sym.eval, BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq, BitVec.toNat_add]
    exact Nat.mod_le _ _
  have hd : (dblS.eval env).toNat ≤ 2 * (env.load 1 0 8).toNat := by
    simp only [dblS, Sym.eval, BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq, BitVec.toNat_add]
    exact (Nat.mod_le _ _).trans (by omega)
  have e1 : m1S.eval env = if (!(sumS.eval env).ult (dblS.eval env) &&
      !(sumS.eval env) == (dblS.eval env)) = true then sumS.eval env else dblS.eval env := by
    simp only [m1S, Sym.eval, SBool.eval, CmpOp.apply, low, Width.bits, BitVec.setWidth_eq]
  have e2 : ncapS.eval env = if (!(m1S.eval env).ult (BitVec.ofNat 64 9)) = true then m1S.eval env
      else BitVec.ofNat 64 8 := by
    simp only [ncapS, Sym.eval, SBool.eval, CmpOp.apply, low, Width.bits, BitVec.setWidth_eq]
  have h8 : (BitVec.ofNat 64 8).toNat = 8 := rfl
  have h1 : (m1S.eval env).toNat ≤ max ((env.vars 3).toNat + (env.vars 4).toNat) (2 * (env.load 1 0 8).toNat) := by
    rw [e1]
    split <;> omega
  rw [e2]
  split <;> omega

section
variable [Host] [View] {k : Nat} {rt : Runtime} {S Sf : Nat} {σ0 : RtState} {L : List (BitVec 64 × Nat)} {a : BitVec 64}
  {b : SBuf} {bs : List UInt8} {m0 : MachineData}

/-- A byte of the header is the function's. -/
theorem hdr_own (hw : WPre rt S σ0 L a b m0) {F : Nat} (hF : F ≤ S) {p : BitVec 64} (hp : InRange a 24 p) :
    ¬Out σ0 S F b.In m0 p := by
  rintro (h | h | h | h)
  · exact hw.str.own p hp h
  · rw [below_iff hw.rt.1 hF] at h
    exact hw.off p (.inl hp) ((scratchRet_iff hw.rt.1).mpr (by omega))
  · exact hw.str.sep p hp h
  · obtain ⟨i, hi, rfl⟩ := InRange.offset hp
    have := hw.str.hdr_mapped i hi
    unfold Unm at h
    rw [Option.isNone_iff_eq_none.mp h] at this
    cases this

/-- The header's first `n` bytes, a region. -/
theorem hdr_reg (hw : WPre rt S σ0 L a b m0) {F : Nat} (hF : F ≤ S) {n : Nat} (h0 : 0 < n) (hn : n ≤ 24) :
    OwnV σ0 S F b.In m0 (a, n) := by
  refine ⟨⟨h0, ?_, fun i hi ↦ ?_⟩, fun i hi ↦ View.wr_rd _ (hw.hdr _ (inRange_add (Nat.lt_of_lt_of_le hi hn)))⟩
  · have := hw.str.nw
    unfold NoWrap at this ⊢
    show a.toNat + n ≤ _
    omega
  · have hp : InRange a 24 (a + BitVec.ofNat 64 i) := inRange_add (by omega)
    exact ⟨hdr_own hw hF hp, hw.off _ (.inl hp)⟩

/-- **The entry.** -/
theorem entry_at (hpre : RsvPre rt S σ0 L a b bs m0) (hF : 64 ≤ S) :
    AtF k m0 64 (Out σ0 S 64 b.In m0) NoH entry (fun _ d ↦ d.df = false) (entryG m0 64 []) ⟨m0, Host.addrOf k⟩ (rtRel (Rl σ0 b.In)) := by
  obtain ⟨hw, hrdi, -⟩ := hpre
  refine entryV (rest := [(5, 16)]) (labs := []) (lw := []) (ret := 21) (ro := []) (rs0 := [(reg m0 .rdi, 16)])
    hw.rt hF (fun p hp ↦ hw.off p (.inr hp)) hw.stk (entry_regs (by decide)) ?_ ?_ ?_ (fun _ h ↦ by cases h) hw.df
  · intro x hx
    rw [List.mem_singleton] at hx
    subst hx
    rw [hrdi]
    exact hdr_reg hw hF (by decide) (by decide)
  · intro r r' x x' _ hne h h'
    have h1 : r < 1 := (List.getElem?_eq_some_iff.mp h).1
    have h2 : r' < 1 := (List.getElem?_eq_some_iff.mp h').1
    omega
  · intro r x _ h i hi
    obtain rfl : r = 0 := Nat.lt_one_iff.mp (List.getElem?_eq_some_iff.mp h).1
    obtain rfl : (reg m0 .rdi, 16) = x := Option.some.inj h
    show View.wr (reg m0 .rdi + BitVec.ofNat 64 i)
    rw [hrdi]
    exact hw.hdr _ (inRange_add (Nat.lt_trans hi (show 16 < 24 by decide)))

/-- **The entry's walk**: an overflow, or the call of `finish_grow`. -/
theorem entry_step {tr : Steps} [TakesV tr]
    (hp : NativeRustcX64.Placed code k) (hS : Sf + 64 ≤ S)
    (hfg : ∀ σ b, SpecOr tr Never (Kraken.label! growSym) (GrowPre rt Sf σ L b) (GrowPost rt Sf σ L b))
    (hpre : RsvPre rt S σ0 L a b bs m0) :
    Eventually tr (fun st' ↦
      (∃ g', AtF k m0 64 (Out σ0 S 64 b.In m0) NoH ovf (fun _ _ ↦ 2 ^ 64 ≤ b.text.length + (reg m0 .rdx).toNat) g' st' (rtRel (Rl σ0 b.In))) ∨
      (∃ g', AtF k m0 64 (Out σ0 S 64 b.In m0) NoH post (PostP rt σ0 L b m0) g' st' (rtRel (Rl σ0 b.In))) ∨ Never st')
      ⟨m0, Host.addrOf k⟩ := by
  have hF : 64 ≤ S := by omega
  have hA := entry_at (k := k) hpre hF
  obtain ⟨hw, hrdi, hrsi, -⟩ := hpre
  have hg3 : entryG m0 64 [] 3 = reg m0 .rdx := hA.fixed.regs .rdx
  have hg4 : entryG m0 64 [] 4 = reg m0 .rsi := hA.fixed.regs .rsi
  have hrun := hw.run
  have hb1 : (entry.envAt k (entryG m0 64 []) m0).base 1 = a := by
    rw [Env.base_eq (reg1 hA.toAt2 rfl), hrdi]
  have hl0 : ((entry.envAt k (entryG m0 64 []) m0).load 1 0 8).toNat = b.cap :=
    load_word (by rw [hb1, BitVec.add_zero]; exact hw.str.capW) (by have := hw.str.lt; omega)
  refine walkV hp hA (cuts := [31]) (jt := jumpTable code) wEntry ⟨trivial, rfl, trivial⟩ ⟨?_, ?_, trivial⟩
  · intro st' ⟨hm, hc, hpc⟩
    have hov := cOvf_carry hc.1
    rw [show (entry.envAt k (entryG m0 64 []) m0).vars 3 = reg m0 .rdx from hg3,
      show (entry.envAt k (entryG m0 64 []) m0).vars 4 = reg m0 .rsi from hg4, hrsi, Nat.add_comm] at hov
    exact .done _ (.inl ⟨_, nextV (B := ovf) hA hm hpc (σs := []) (lim := [(0, 0, 64)]) (by decide +kernel) rfl rfl
      (by decide +kernel) hov⟩)
  · intro st1 ⟨hm, hc, hpc⟩
    obtain ⟨hn1, hn8⟩ := ncap_spec hc.1
    rw [show (entry.envAt k (entryG m0 64 []) m0).vars 3 = reg m0 .rdx from hg3,
      show (entry.envAt k (entryG m0 64 []) m0).vars 4 = reg m0 .rsi from hg4, hrsi] at hn1
    have hub := ncap_ub (env := entry.envAt k (entryG m0 64 []) m0)
    rw [show (entry.envAt k (entryG m0 64 []) m0).vars 3 = reg m0 .rdx from hg3,
      show (entry.envAt k (entryG m0 64 []) m0).vars 4 = reg m0 .rsi from hg4, hrsi, hl0, Nat.add_comm] at hub
    generalize hN : ncapS.eval (entry.envAt k (entryG m0 64 []) m0) = N at hn1 hn8 hub
    have hso := hm.sameOutside_within hA.wf (lim := [(0, 0, 64)]) (by decide +kernel)
    have hlim := fun p h ↦ lim_ok hw.rt hF hA.toAt2 rfl rfl (W := []) (fun _ h ↦ by cases h) (lim := [(0, 0, 64)])
      (by decide +kernel) (a := p) h
    have hfrm : ∀ p, InLim (entry.envAt k (entryG m0 64 []) m0) [(0, 0, 64)] p → scratchRet m0 S p := by
      rintro p ⟨q, hq, q0, n, hb, h1, h2⟩
      rw [List.mem_singleton] at hq
      subst hq
      rw [reg0 hA.toAt2 rfl, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      have h5 := hw.rt.1.1
      have h6 := rsp_sub (x := rspOf m0) (n := 64) (by omega)
      dsimp only at h1 h2
      exact (scratchRet_iff hw.rt.1).mpr (by omega)
    have hk1 := hA.kept.trans (hm.kept_ro hA.wf)
    have hr1 : Run rt σ0 L a b m0 σ0 b st1.data := hrun.leaf hw hfrm hso (hm.kept_ro hA.wf) hm.df
    have hd := rsp_leaf hA.toAt2 rfl hm rfl
    have hW1 := hr1.pre hw hS hd
    have hdi : reg st1.data .rdi = rspOf m0 - BitVec.ofNat 64 64 + BitVec.ofNat 64 16 :=
      (hm.regs .rdi (.ptr 0 16) rfl).trans (ptr0 hA.toAt2 rfl 16)
    have hsi : (reg st1.data .rsi).toNat = b.cap := by
      rw [show reg st1.data .rsi = _ from hm.regs .rsi (.load 1 0 8) rfl]
      exact load_word (by rw [hb1, BitVec.add_zero]; exact hw.str.capW) (by have := hw.str.lt; omega)
    have hdx : reg st1.data .rdx = b.ptr := BitVec.eq_of_toNat_eq (by
      rw [show reg st1.data .rdx = _ from hm.regs .rdx (.load 1 8 8) rfl]
      exact load_word (by rw [hb1]; exact hw.str.ptrW) b.ptr.isLt)
    have hcx : reg st1.data .rcx = N := (hm.regs .rcx ncapS rfl).trans hN
    have h5 := hw.rt.1.1
    have h6 := hw.rt.1.2.1
    have hot : (reg st1.data .rdi).toNat = (rspOf m0).toNat - 48 := by
      rw [hdi, frame_toNat hw.rt.1 hF (by decide)]
      omega
    have hout : ∀ p, InRange (reg st1.data .rdi) 24 p → Rd Sf σ0 a b st1.data p := fun p hp ↦ by
      obtain ⟨i, hi, rfl⟩ := InRange.offset hp
      rw [hdi, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hr1.rd_frame hw hS hd (by omega) (by omega)
    have hG : GrowPre rt Sf σ0 L b st1.data :=
      { df := hr1.df
        rt := hW1.rt
        cap := hsi
        ptr := hdx
        le := hw.str.le
        bytes := hr1.str.bytes
        blk := hw.str.live
        off := fun p hp ↦ hW1.off p (.inr hp)
        pos := by rw [hcx]; omega
        len := by rw [hcx]; omega
        nw := by unfold NoWrap; omega
        got := fun l hl i hi hp ↦ hw.rt.2.2.2.2.2 l hl i hi (by
          obtain ⟨j, hj, he⟩ := InRange.offset hp
          rw [← he, hdi, BitVec.add_assoc, ← BitVec.ofNat_add, scratchRet_iff hw.rt.1,
            frame_toNat hw.rt.1 hF (by omega)]
          omega)
        out := fun p hp ↦ ⟨(hout p hp).1, (hout p hp).2.1, (hout p hp).2.2.1, fun h ↦ (hout p hp).2.2.2.1 (.inr h)⟩
        stk := hW1.stk
        wout := fun p hp ↦ by
          obtain ⟨j, hj, rfl⟩ := InRange.offset hp
          refine View.stk_wr _ (hw.stk _ ?_)
          rw [hdi, BitVec.add_assoc, ← BitVec.ofNat_add, scratchRet_iff hw.rt.1, frame_toNat hw.rt.1 hF (by omega)]
          omega
        fr := hW1.fr }
    refine Eventually.monoR (callV (B := post) (fun _ h ↦ h) hA rfl hm hpc (hfg σ0 b) hG rfl (σs := [(20, ncapS)]) (res := [])
      (resM := [(0, 16, 21), (0, 24, 22)]) (lim := [(0, 0, 64)]) (clim := [(0, 16, 40)]) (by decide +kernel) rfl rfl
      (by decide +kernel) (P' := PostP rt σ0 L b m0) (fun d2 hq ↦ ⟨hq.saved.1,
        fun p hp ↦ hq.saved.2 p fun h ↦ hp (old_of_rl h), hq.same.mono fun p h ↦ ?_⟩)
      fun d2 hq ↦ ?_) fun st2 h ↦ .inr (h.imp_left fun h ↦ ⟨_, h⟩)
    · rcases h with h | h | (h | h) | h
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl (rtPre_callee_scratch hw.rt hS hd h).1))
      · refine .inl ⟨(0, 16, 40), List.mem_singleton_self _, _, _, reg0 hA.toAt2 rfl, ?_⟩
        have h7 := rsp_sub (x := rspOf m0) (n := 64) (by omega)
        rw [inRange_iff (by omega)] at h
        dsimp only
        omega
      · exact .inr (.inr (.inr (.inl h)))
      · exact .inr (old_out (old_of_none hk1 h))
    · have hb0 := Env.base_eq (reg0 hA.toAt2 rfl)
      have h20 : gC [(20, ncapS)] [] [(0, 16, 21), (0, 24, 22)] (entry.envAt k (entryG m0 64 []) m0) d2 20 = N := hN
      have h21 : gC [(20, ncapS)] [] [(0, 16, 21), (0, 24, 22)] (entry.envAt k (entryG m0 64 []) m0) d2 21 =
          word d2.dmem (reg st1.data .rdi) := by
        show word _ ((entry.envAt k (entryG m0 64 []) m0).base 0 + BitVec.ofNat 64 16) = _
        rw [hb0, hdi]
      have h22 : gC [(20, ncapS)] [] [(0, 16, 21), (0, 24, 22)] (entry.envAt k (entryG m0 64 []) m0) d2 22 =
          word d2.dmem (reg st1.data .rdi + 8#64) := by
        show word _ ((entry.envAt k (entryG m0 64 []) m0).base 0 + BitVec.ofNat 64 24) = _
        rw [hb0, hdi, BitVec.add_assoc]
        rfl
      refine ⟨hq.df, by rw [h20]; exact hub, ?_⟩
      rw [h20, h21, h22]
      rcases hq.res with ⟨h, h'⟩ | ⟨h0, hh, hn, σ1, q, hqw, hq0, hrt, hby, hlv, hbuf⟩
      · exact .inl ⟨word_of_wordAt h, fun hn ↦ word_of_wordAt (h' (by rw [hcx]; exact hn))⟩
      · rw [hcx] at hn hlv hbuf
        have he : word d2.dmem (reg st1.data .rdi + 8#64) = q := by
          rw [word_of_wordAt hqw, BitVec.ofNat_toNat, BitVec.setWidth_eq]
        rw [he]
        refine .inr ⟨word_of_wordAt h0, hr1.hole.trans hh, hq0, hn, by omega, by omega, σ1,
          ⟨hrt.1, fun p hp ↦ old_step hk1 (hrt.2 p hp)⟩, hby, hlv,
          fun p hp ↦ old_step hk1 (hbuf p hp)⟩

/-- `len + additional` overflowed: `handle_error`. -/
theorem ovf_step {tr : Steps} [TakesV tr]
    (hp : NativeRustcX64.Placed code k) (hpre : RsvPre rt S σ0 L a b bs m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtF k m0 64 (Out σ0 S 64 b.In m0) NoH ovf (fun _ _ ↦ 2 ^ 64 ≤ b.text.length + (reg m0 .rdx).toNat) g st (rtRel (Rl σ0 b.In))) :
    Eventually tr (WStop b (b.text.length + bs.length)) st :=
  walkV hp hA (cuts := []) (jt := jumpTable code) wOvf ⟨rfl, trivial⟩
    ⟨fun _ ⟨_, _, hpc⟩ ↦ .done _ ⟨⟨_, by decide +kernel, hpc.1⟩, fun ⟨_, h2⟩ ↦ by
      have h1 : 2 ^ 64 ≤ b.text.length + (reg m0 .rdx).toNat := hA.p
      rw [hpre.2.2.2] at h1
      omega⟩, trivial⟩

/-- **After `finish_grow`**: its error stops at `handle_error`; else the header takes the new block. -/
theorem post_step {tr : Steps} [TakesV tr]
    (hp : NativeRustcX64.Placed code k) (hF : 64 ≤ S) (hpre : RsvPre rt S σ0 L a b bs m0) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtF k m0 64 (Out σ0 S 64 b.In m0) NoH post (PostP rt σ0 L b m0) g st (rtRel (Rl σ0 b.In))) :
    Eventually tr (fun st' ↦ (st'.pc = retOf m0 ∧ rspOf st'.data = rspOf m0 + 8#64 ∧
      RsvPost rt S σ0 L a b m0 st'.data) ∨ WStop b (b.text.length + bs.length) st') st := by
  obtain ⟨hw, hrdi, -, hrdx⟩ := hpre
  refine walkV hp hA (cuts := []) (jt := jumpTable code) wPost ⟨rfl, trivial, trivial⟩ ⟨?_, ?_, trivial⟩
  · intro st' ⟨hm, hc, hpc⟩
    refine .done _ (.inr ⟨⟨_, by decide +kernel, hpc.1⟩, fun ⟨hs1, hs2⟩ ↦ .inr ⟨hpc.1, ?_⟩⟩)
    obtain ⟨-, hub, htag⟩ := hA.p
    rcases htag with ⟨-, h22⟩ | ⟨h0, -⟩
    · rw [show reg st'.data .rdi = g 22 from hm.regs .rdi (.var 22) (by decide +kernel),
        h22 (by rw [hrdx] at hub; omega)]
      decide
    · have hc1 : (SBool.cmp .eq .W32 (.un (.bytes 0 4) .W64 (.var 21)) (.lit 1)).eval (post.envAt k g st.data) =
        true := hc.1
      have hv : (post.envAt k g st.data).vars 21 = 0#64 := h0
      simp only [SBool.eval, Sym.eval, hv] at hc1
      exact absurd hc1 (by decide)
  · intro st' ⟨hm, hc, hpc⟩
    have h21 : g 21 ≠ 1#64 := fun h1 ↦ by
      have hc1 : (SBool.cmp .eq .W32 (.un (.bytes 0 4) .W64 (.var 21)) (.lit 1)).eval (post.envAt k g st.data) =
        false := hc.1
      have hv : (post.envAt k g st.data).vars 21 = 1#64 := h1
      simp only [SBool.eval, Sym.eval, hv] at hc1
      revert hc1
      decide
    obtain ⟨hdf, hub, htag⟩ := hA.p
    obtain ⟨-, hh, h22, h63, hpos, hle, σ1, hG⟩ := htag.resolve_left fun h ↦ h21 h.1
    have hgot : ∀ r ∈ [1], ∀ q n, (post.regions g)[r]? = some (q, n) → GotApart q n := by
      intro r hr q n hq
      rw [List.mem_singleton] at hr
      subst hr
      have h := (reg1 hA.toAt2 rfl).symm.trans hq
      rw [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rw [hrdi]
      intro l hl i hi hp
      obtain ⟨j, hj, he⟩ := InRange.offset hp
      exact hw.str.got l hl i hi (he ▸ inRange_add (by omega))
    obtain ⟨h1, h2, h3, h4⟩ := exitR hw.rt hF hA.toAt2 rfl rfl hm hpc (lim := [(1, 0, 16)]) (by decide +kernel)
      (by decide +kernel)
    have hlim := fun p h ↦ lim_ok hw.rt hF hA.toAt2 rfl rfl hgot (lim := [(1, 0, 16)]) (by decide +kernel) (a := p) h
    have hso := hm.sameOutside_within hA.wf (lim := [(1, 0, 16)]) (by decide +kernel)
    have hG' := hG.leaf (by omega) (rtIn_leaf hw.rt hF (fun _ h ↦ h) hA.toAt2 rfl rfl hgot hm (lim := [(1, 0, 16)])
      (by decide +kernel) (by decide +kernel) hG.1) hso fun p h ↦ (hlim p h).1
    have w0 := wordAt_at hm (reg1 hA.toAt2 rfl) (off := 0) (v := .var 20) (by decide) (by decide +kernel)
    have w8 := wordAt_at hm (reg1 hA.toAt2 rfl) (off := 8) (v := .var 22) (by decide) (by decide +kernel)
    rw [BitVec.add_zero, hrdi] at w0
    rw [hrdi] at w8 h4
    have hin16 : ∀ p, InRange a 16 p → InRange a 24 p := fun p hp ↦ by
      obtain ⟨i, hi, rfl⟩ := InRange.offset hp
      exact inRange_add (by omega)
    have hx : ∀ p, InRange a 24 p → ¬(σ0.own p ∨ Unm m0 p ∨ b.In p) := fun p hp h ↦
      hdr_own hw hF hp (old_out h)
    have hlen : WordAt st'.data.dmem (a + 16#64) 8 b.text.length := hw.str.lenW.of_agree fun i hi ↦ h4 _ fun hW ↦ by
      have hpi : a + 16#64 + BitVec.ofNat 64 i = a + BitVec.ofNat 64 (16 + i) := by
        rw [BitVec.ofNat_add, ← BitVec.add_assoc]
      rw [hpi] at hW
      have h24 : InRange a 24 (a + BitVec.ofNat 64 (16 + i)) := inRange_add (by omega)
      rcases hW with hW | hW | (hW | hW) | hW
      · exact hx _ h24 (.inl hW)
      · exact hw.off _ (.inl h24) (scratch_ret hw.rt.1 hW)
      · unfold InRange at hW
        rw [ProverAsm.Runtime.X64.FinishGrow.add_ofNat_sub, Nat.mod_eq_of_lt (by omega)] at hW
        omega
      · exact hx _ h24 (.inr (.inr hW))
      · exact hx _ h24 (.inr (.inl hW))
    refine .done _ (.inl ⟨h1, h2, h3, h4.mono fun p h ↦ h.imp_right fun h ↦ h.imp_right fun h ↦ h.imp_left fun h ↦
      h.imp_left (hin16 p), σ1, ⟨(g 20).toNat, g 22, b.text⟩, rfl, hle, fun h ↦ (by
        show (g 20).toNat ≤ _; omega), hm.df.trans hdf, hG'.1, ?_, hG'.2.2.2,
      hA.kept.trans (hm.kept_ro hA.wf), hh.trans (HoleKept.of_sameOutside hso fun p h ↦
        kept_out (fun _ h ↦ h) hA.kept (hlim p h).1)⟩)
    exact
      { capW := w0
        ptrW := w8
        lenW := hlen
        le := by show b.text.length ≤ (g 20).toNat; omega
        lt := h63
        ne := h22
        bytes := hG'.2.1
        live := by
          rw [hG'.2.2.1, SBuf.blk, ite_eq_right (by show (g 20).toNat ≠ 0; omega)]
          rfl
        own := fun p hp ho ↦ hx p hp (hG'.1.2 p ho)
        nw := hw.str.nw
        got := hw.str.got
        sep := fun p hp h ↦ hx p hp (hG'.2.2.2 p h) }

/-- **`do_reserve_and_handle` of `alloc` meets its contract**, given `finish_grow`'s with 64 bytes less of stack. -/
theorem rsv_spec {tr : Steps} [TakesV tr]
    (hp : NativeRustcX64.Placed code k) (hS : Sf + 64 ≤ S)
    (hfg : ∀ σ b, SpecOr tr Never (Kraken.label! growSym) (GrowPre rt Sf σ L b) (GrowPost rt Sf σ L b)) :
    SpecOr tr (WStop b (b.text.length + bs.length)) (Kraken.label! rsvSym) (RsvPre rt S σ0 L a b bs) (RsvPost rt S σ0 L a b) := by
  intro m0 hpre
  rw [show Kraken.label! rsvSym = Host.addrOf k from hp.label (j := 0) rfl]
  refine Eventually.bindR (entry_step hp hS hfg hpre) fun st h ↦ ?_
  rcases h with ⟨g, h⟩ | ⟨g, h⟩ | h
  · exact Eventually.monoR (ovf_step hp hpre h) fun _ ↦ .inr
  · exact post_step hp (by omega) hpre h
  · exact h.elim

end

end

#guard_axioms rsv_spec

end ProverAsm.Runtime.X64.Fmt.Rsv
