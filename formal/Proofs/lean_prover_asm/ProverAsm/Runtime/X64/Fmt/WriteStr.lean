module

public import ProverAsm.Runtime.X64.Fmt.Reserve
public import Bridge.ProverX64V3Clmul.Code.Runtime.StringWriteStr
public meta import Bridge.ProverX64V3Clmul.Code.Runtime.StringWriteStr
import ProverAsm.Heavy

/-!
# `<String as fmt::Write>::write_str`, by its cuts

`write_str(&mut String, src, n)` (RDI, RSI, RDX) appends the `n` bytes at `src`: it grows the buffer when they do not
fit, copies them with `memcpy`, adds `n` to the length, and returns `Ok`.

The cuts: the entry (the frame of 48 bytes, the header, the GOT slot of `memcpy`), `grow` before the call of
`do_reserve_and_handle`, `grown` after it, `copy` before `memcpy`, `fin` after it.
-/

namespace ProverAsm.Runtime.X64.Fmt.WStr

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Runtime.StringWriteStr
open ProverAsm.Runtime.X64.Reserve (wordAt_at)
open ProverAsm.Runtime.X64.Fmt.Rsv (RsvPre RsvPost rsvSym hdr_own hdr_reg)
open ProverAsm.Runtime.X64.FinishGrow (cZero cZero_spec)
open ProverAsm.Bus.X64.LayoutTables (rsp_sub rtPre_callee_stack rtPre_callee_scratch rtPre_callee_stackOk)

set_option Elab.async false

@[expose] public section

/-- The entry. -/
def entry : Cut2 := Cut2.entryGot 48 [(5, 24)] ["memcpy"] 0

/-- A cut inside the function at `i`, its call returning to `ret`: RBX the byte count, R14 the header; the registers
`rs`. -/
def mid (i ret : Nat) (rs : List (Reg64 × Sym)) : Cut2 where
  i := i
  rs := [(17, 56), (5, 24), (18, 8)]
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 3), (.r14, .ptr 1 0), (.rbp, .ptr 0 40), (.r13, .var 13)] ++ rs
  words := [⟨0, 48, 8, .var 16⟩, ⟨0, 40, 8, .var 7⟩, ⟨0, 32, 8, .var 15⟩, ⟨0, 24, 8, .var 14⟩, ⟨0, 16, 8, .var 12⟩,
    ⟨0, 8, 8, .var 1⟩, ⟨2, 0, 8, .label "memcpy"⟩]
  labels := [(gotLabel "memcpy", 2)]
  dirty := [(0, 0, 48), (1, 0, 24)]
  ret := ret
  ro := [2]

/-- The bytes do not fit: R15 the length (ghost 20). -/
def grow : Cut2 := mid 31 37 [(.rsi, .var 4), (.r15, .var 20)]

/-- After `do_reserve_and_handle`. -/
def grown : Cut2 := mid 37 0 [(.r12, .var 4)]

/-- Before `memcpy`: R15 the length (ghost 20). -/
def copy : Cut2 := mid 16 21 [(.rsi, .var 4), (.r15, .var 20)]

/-- After `memcpy`. -/
def fin : Cut2 := mid 21 0 [(.r15, .var 20)]

sym_walk wEntry := run code (jumpTable code) [16, 21, 31] entry.i entry.S

sym_walk wGrow := run code (jumpTable code) [16] grow.i grow.S

sym_walk wGrown := run code (jumpTable code) [16] grown.i grown.S

sym_walk wCopy := run code (jumpTable code) [] copy.i copy.S

sym_walk wFin := run code (jumpTable code) [] fin.i fin.S

/-- `write_str`'s precondition: a writer's, RDI the header, the `bs` at RSI, RDX of them. -/
structure WStrPre [Kraken.Labels] [View] (rt : Runtime) (S : Nat) (σ : RtState) (L : List (BitVec 64 × Nat)) (a : BitVec 64)
    (b : SBuf) (bs : List UInt8) (m : MachineData) : Prop where
  w : WPre rt S σ L a b m
  rdi : reg m .rdi = a
  len : (reg m .rdx).toNat = bs.length
  bytes : BytesAt m.dmem (reg m .rsi) bs
  rd : RdN S σ a b m (reg m .rsi) bs.length

/-- A cut's facts: the `String` `b` holds the text of the entry's, the length in ghost 20 if `len`, room for the bytes
if `room`, else no room; the bytes behind the text if `done`; the capacity's bound. -/
def PP [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (L : List (BitVec 64 × Nat)) (a : BitVec 64) (b0 : SBuf)
    (bs : List UInt8) (m0 : MachineData) (len room pos done : Bool) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ σ b, b.text = b0.text ∧ Run rt σ0 L a b0 m0 σ b d ∧ (len = true → (g 20).toNat = b0.text.length) ∧
    (room = true → b0.text.length + bs.length ≤ b.cap) ∧ (pos = true → 0 < bs.length) ∧
      (done = true → BytesAt d.dmem (b.ptr + BitVec.ofNat 64 b0.text.length) bs) ∧
        CapLe b0 b (b0.text.length + bs.length) ∧ (room = false → b.cap ≤ b0.text.length + bs.length)

end

public section

section
variable [Host] [View] {k : Nat} {rt : Runtime} {S Sf Sm : Nat} {σ0 : RtState} {L : List (BitVec 64 × Nat)} {a : BitVec 64}
  {b0 : SBuf} {bs : List UInt8} {m0 : MachineData}

/-- **The entry.** -/
theorem entry_at (hpre : WStrPre rt S σ0 L a b0 bs m0) (hF : 48 ≤ S) :
    AtF k m0 48 (Out σ0 S 48 b0.In m0) NoH entry (fun _ d ↦ d.df = false) (entryG m0 48 (gotLabs ["memcpy"]))
      ⟨m0, Host.addrOf k⟩ (rtRel (Rl σ0 b0.In)) := by
  have hw := hpre.w
  have hmc : "memcpy" ∈ runtimeSyms := by decide
  refine entryV (rest := [(5, 24)]) (labs := gotLabs ["memcpy"]) (lw := gotWords 1 ["memcpy"]) (ret := 0)
    (ro := gotRo 1 1) (rs0 := [(reg m0 .rdi, 24), (gotAddr "memcpy", 8)])
    hw.rt hF (fun p hp ↦ hw.off p (.inr hp)) hw.stk (entry_regs (by decide)) ?_ ?_ ?_
    (entryGot_words (rest := [(5, 24)]) (syms := ["memcpy"]) (ret := 0) (k := k) fun l hl i hi ↦ ?_) hw.df
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · rw [hpre.rdi]
      exact hdr_reg hw hF (by decide) (by decide)
    · exact own_gotV hw.rt hF (fun p hp ↦ (hw.str.buf_ok ⟨hw.rt.2.1, hw.rt.2.2.1, hw.rt.2.2.2.2.1⟩ hp).2.2) hmc
  · intro r r' x x' hro hne h h'
    obtain rfl : r = 0 := by
      have hlt : r < 2 := (List.getElem?_eq_some_iff.mp h).1
      have : r + 1 ∉ [2] := hro
      simp only [List.mem_cons, List.not_mem_nil, or_false] at this
      omega
    obtain rfl : (reg m0 .rdi, 24) = x := Option.some.inj h
    rcases r' with _ | _ | r'
    · exact absurd rfl hne
    · obtain rfl : (gotAddr "memcpy", 8) = x' := Option.some.inj h'
      exact got_apart (Nat.succ_pos 23) (by show GotApart (reg m0 .rdi) 24; rw [hpre.rdi]; exact hw.str.got) hmc
    · cases h'
  · intro r x hro h i hi
    obtain rfl : r = 0 := by
      have hlt : r < 2 := (List.getElem?_eq_some_iff.mp h).1
      have : r + 1 ∉ [2] := hro
      simp only [List.mem_cons, List.not_mem_nil, or_false] at this
      omega
    obtain rfl : (reg m0 .rdi, 24) = x := Option.some.inj h
    exact hw.hdr _ (hpre.rdi ▸ inRange_add hi)
  · refine ProverAsm.Bus.X64.LayoutTables.GotSlots.byte hw.rt.2.2.2.2.1 ?_ hi
    rw [List.mem_singleton] at hl
    rw [hl]
    exact hmc

/-- A walk's writes on the frame keep the `String`. -/
theorem run_leaf (hw : WPre rt S σ0 L a b0 m0) (hF : 48 ≤ S) {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st1 : MachineState} {Sy : SState}
    (hA : AtF k m0 48 (Out σ0 S 48 b0.In m0) NoH A P g st (rtRel (Rl σ0 b0.In))) (h0 : A.rs[0]? = some (17, 56))
    (hm : Match (A.envAt k g st.data) Sy st1.data) (hwr : writesWithin Sy [(0, 0, 48)] = true) {σ : RtState}
    {b : SBuf} (hr : Run rt σ0 L a b0 m0 σ b st.data) : Run rt σ0 L a b0 m0 σ b st1.data := by
  refine hr.leaf hw (fun p hp ↦ ?_) (hm.sameOutside_within hA.wf hwr) (hm.kept_ro hA.wf) hm.df
  obtain ⟨q, hq, q0, n, hb, h1, h2⟩ := hp
  rw [List.mem_singleton] at hq
  subst hq
  rw [reg0 hA.toAt2 h0, Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, rfl⟩ := hb
  have h5 := hw.rt.1.1
  have h6 := rsp_sub (x := rspOf m0) (n := 48) (by omega)
  dsimp only at h1 h2
  exact (scratchRet_iff hw.rt.1).mpr (by omega)

/-- The header's words, as a walk loads them. -/
theorem load_hdr {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hrdi : reg m0 .rdi = a) (hA : AtF k m0 48 (Out σ0 S 48 b0.In m0) NoH A P g st (rtRel (Rl σ0 b0.In))) (h1 : A.rs[1]? = some (5, 24))
    {σ : RtState} {b : SBuf} (hr : Run rt σ0 L a b0 m0 σ b st.data) :
    ((A.envAt k g st.data).load 1 0 8).toNat = b.cap ∧ (A.envAt k g st.data).load 1 8 8 = b.ptr ∧
      ((A.envAt k g st.data).load 1 16 8).toNat = b.text.length := by
  have hb : (A.envAt k g st.data).base 1 = a := by rw [Env.base_eq (reg1 hA.toAt2 h1), hrdi]
  have h63 := hr.str.lt
  have hle := hr.str.le
  exact ⟨load_word (by rw [hb, BitVec.add_zero]; exact hr.str.capW) (by omega),
    BitVec.eq_of_toNat_eq (load_word (by rw [hb]; exact hr.str.ptrW) b.ptr.isLt),
    load_word (by rw [hb]; exact hr.str.lenW) (by omega)⟩

omit [Host] [View] in
/-- `ja` after `cap - len` against the byte count. -/
theorem ja_spec [Kraken.Labels] {env : Env} {c l n : Nat} (hc : (env.load 1 0 8).toNat = c)
    (hl : (env.load 1 16 8).toNat = l) (hn : (env.vars 3).toNat = n) (hle : l ≤ c) {v : Bool}
    (h : (SBool.and (.not (.cmp .ult .W64 (.var 3) (.bin .sub .W64 (.load 1 0 8) (.load 1 16 8))))
      (.not (.cmp .eq .W64 (.var 3) (.bin .sub .W64 (.load 1 0 8) (.load 1 16 8))))).eval env = v) :
    v = decide (c < l + n) := by
  have hs : (env.load 1 0 8 - env.load 1 16 8).toNat = c - l := by
    rw [BitVec.toNat_sub, hc, hl]
    have := (env.load 1 0 8).isLt
    have := (env.load 1 16 8).isLt
    omega
  subst h
  simp only [SBool.eval, Sym.eval, BinOp.apply, CmpOp.apply, low, ext, Width.bits, BitVec.setWidth_eq]
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, BitVec.ult, decide_eq_false_iff_not,
    beq_eq_false_iff_ne, ne_eq, ← BitVec.toNat_inj, hs, hn]
  omega

/-- **The entry's walk.** -/
theorem entry_step {tr : Steps} [TakesV tr]
    (hp : NativeRustcX64.Placed code k) (hF : 48 ≤ S) (hpre : WStrPre rt S σ0 L a b0 bs m0) :
    Eventually tr (fun st' ↦
      (∃ g', AtF k m0 48 (Out σ0 S 48 b0.In m0) NoH grow (PP rt σ0 L a b0 bs m0 true false true false) g' st' (rtRel (Rl σ0 b0.In))) ∨
      (∃ g', AtF k m0 48 (Out σ0 S 48 b0.In m0) NoH fin (PP rt σ0 L a b0 bs m0 true true false true) g' st' (rtRel (Rl σ0 b0.In))) ∨
      ∃ g', AtF k m0 48 (Out σ0 S 48 b0.In m0) NoH copy (PP rt σ0 L a b0 bs m0 true true true false) g' st' (rtRel (Rl σ0 b0.In)))
      ⟨m0, Host.addrOf k⟩ := by
  have hw := hpre.w
  have hA := entry_at (k := k) hpre hF
  have hg3 : entryG m0 48 (gotLabs ["memcpy"]) 3 = reg m0 .rdx := hA.fixed.regs .rdx
  obtain ⟨l0, -, l16⟩ := load_hdr hpre.rdi hA rfl hw.run
  have hn3 : ((entry.envAt k (entryG m0 48 (gotLabs ["memcpy"])) m0).vars 3).toNat = bs.length := by
    rw [show (entry.envAt k (entryG m0 48 (gotLabs ["memcpy"])) m0).vars 3 = _ from hg3, hpre.len]
  have hle := hw.str.le
  refine walkV hp hA (cuts := [16, 21, 31]) (jt := jumpTable code) wEntry ⟨trivial, trivial, trivial, trivial⟩
    ⟨?_, ?_, ?_, trivial⟩
  · intro st' ⟨hm, hc, hpc⟩
    have h := of_decide_eq_true (ja_spec l0 l16 hn3 hle hc.1).symm
    refine .done _ (.inl ⟨_, nextV (B := grow) hA hm hpc (σs := [(20, .load 1 16 8)]) (lim := [(0, 0, 48)])
      (by decide +kernel) rfl rfl (by decide +kernel) ⟨σ0, b0, rfl, run_leaf hw hF hA rfl hm (by decide +kernel) hw.run,
        fun _ ↦ l16, fun h ↦ (by cases h), fun _ ↦ by omega, fun h ↦ (by cases h), Nat.le_max_left _ _, fun _ ↦ by omega⟩⟩)
  · intro st' ⟨hm, hc, hpc⟩
    have h := of_decide_eq_false (ja_spec l0 l16 hn3 hle hc.2.1).symm
    have hz : (Sym.var 3).eval (entry.envAt k (entryG m0 48 (gotLabs ["memcpy"])) m0) = 0#64 :=
      of_decide_eq_true (cZero_spec hc.1).symm
    have hnil : bs.length = 0 := by rw [← hn3]; exact congrArg BitVec.toNat hz
    refine .done _ (.inr (.inl ⟨_, nextV (B := fin) hA hm hpc (σs := [(20, .load 1 16 8)]) (lim := [(0, 0, 48)])
      (by decide +kernel) rfl rfl (by decide +kernel) ⟨σ0, b0, rfl, run_leaf hw hF hA rfl hm (by decide +kernel) hw.run,
        fun _ ↦ l16, fun _ ↦ by omega, fun h ↦ (by cases h), fun _ i hi ↦ by omega, Nat.le_max_left _ _,
        fun h ↦ (by cases h)⟩⟩))
  · intro st' ⟨hm, hc, hpc⟩
    have h := of_decide_eq_false (ja_spec l0 l16 hn3 hle hc.2.1).symm
    have hz : (Sym.var 3).eval (entry.envAt k (entryG m0 48 (gotLabs ["memcpy"])) m0) ≠ 0#64 :=
      of_decide_eq_false (cZero_spec hc.1).symm
    have hpos : 0 < bs.length := by
      rw [← hn3]
      exact Nat.pos_of_ne_zero fun h0 ↦ hz (BitVec.eq_of_toNat_eq h0)
    refine .done _ (.inr (.inr ⟨_, nextV (B := copy) hA hm hpc (σs := [(20, .load 1 16 8)]) (lim := [(0, 0, 48)])
      (by decide +kernel) rfl rfl (by decide +kernel) ⟨σ0, b0, rfl, run_leaf hw hF hA rfl hm (by decide +kernel) hw.run,
        fun _ ↦ l16, fun _ ↦ by omega, fun _ ↦ hpos, fun h ↦ (by cases h), Nat.le_max_left _ _,
        fun h ↦ (by cases h)⟩⟩))

/-- **The buffer grows**: `do_reserve_and_handle`. -/
theorem grow_step {tr : Steps} [TakesV tr]
    (hp : NativeRustcX64.Placed code k) (hS : Sf + 48 ≤ S)
    (hrsv : ∀ σ b, SpecOr tr (WStop b (b.text.length + bs.length)) (Kraken.label! rsvSym) (RsvPre rt Sf σ L a b bs)
      (RsvPost rt Sf σ L a b))
    (hpre : WStrPre rt S σ0 L a b0 bs m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtF k m0 48 (Out σ0 S 48 b0.In m0) NoH grow (PP rt σ0 L a b0 bs m0 true false true false) g st (rtRel (Rl σ0 b0.In))) :
    Eventually tr (fun st' ↦
      (∃ g', AtF k m0 48 (Out σ0 S 48 b0.In m0) NoH grown (PP rt σ0 L a b0 bs m0 false true true false) g' st' (rtRel (Rl σ0 b0.In))) ∨
        WStop b0 (b0.text.length + bs.length) st') st := by
  have hF : 48 ≤ S := by omega
  have hw := hpre.w
  obtain ⟨σ, b, htx, hr, hlen, -, hpos, -, hcl, hrf⟩ := hA.p
  have hg3 : g 3 = reg m0 .rdx := hA.fixed.regs .rdx
  refine walkV hp hA (cuts := [16]) (jt := jumpTable code) wGrow ⟨rfl, trivial⟩ ⟨?_, trivial⟩
  intro st1 ⟨hm, _, hpc⟩
  have hr1 := run_leaf hw hF hA rfl hm (by decide +kernel) hr
  have hd := rsp_leaf hA.toAt2 rfl hm rfl
  have hdi : reg st1.data .rdi = a := by
    rw [show reg st1.data .rdi = _ from hm.regs .rdi (.ptr 1 0) rfl]
    show (grow.envAt k g st.data).base 1 + BitVec.ofInt 64 0 = a
    rw [Env.base_eq (reg1 hA.toAt2 rfl), hpre.rdi]
    exact BitVec.add_zero _
  have hdx : (reg st1.data .rdx).toNat = bs.length := by
    rw [show reg st1.data .rdx = _ from hm.regs .rdx (.var 3) rfl, ← hpre.len, ← hg3]
    rfl
  have hsi : (reg st1.data .rsi).toNat = b.text.length := by
    rw [show reg st1.data .rsi = _ from hm.regs .rsi (.var 20) rfl, htx]
    exact hlen rfl
  have hb1 := reg1 hA.toAt2 rfl
  rw [hpre.rdi] at hb1
  have hnw := hw.str.nw
  refine Eventually.monoR (callV (B := grown) (fun _ h ↦ h) hA rfl hm hpc (hrsv σ b) ⟨hr1.pre hw hS hd, hdi, hsi, hdx⟩ rfl (σs := [])
    (res := []) (resM := []) (lim := [(0, 0, 48)]) (clim := [(1, 0, 24)]) (by decide +kernel) rfl rfl
    (by decide +kernel) (P' := PP rt σ0 L a b0 bs m0 false true true false)
    (fun d2 hq ↦ ⟨hq.saved.1, fun p hp ↦ hq.saved.2 p fun h ↦ hp (h.elim (hr1.rt.2 p) (hr1.buf p)), hq.same.mono fun p h ↦ ?_⟩) fun d2 hq ↦ ?_) fun st2 h ↦ h.imp (fun h ↦ ⟨_, h⟩) fun h ↦
      h.up (by rw [htx]) hcl
  · have hold : σ0.own p ∨ Unm m0 p ∨ b0.In p → Out σ0 S 48 b0.In m0 p := Grow.old_out
    rcases h with h | h | (h | h) | h
    · exact .inr (hold (hr1.rt.2 p h))
    · exact .inr (.inr (.inl (rtPre_callee_scratch hw.rt hS hd h).1))
    · refine .inl ⟨(1, 0, 24), List.mem_singleton_self _, _, _, hb1, ?_⟩
      rw [inRange_iff hnw] at h
      dsimp only
      omega
    · exact .inr (hold (hr1.buf p h))
    · exact .inr (hold (old_of_none hr1.kept h))
  · obtain ⟨σ', b', ht', hcap, hcb, hr2⟩ := hq.run
    rw [hdx, htx] at hcb
    exact ⟨σ', b', ht'.trans htx, hr1.trans hr2, fun h ↦ (by cases h),
      fun _ ↦ by rw [← htx, ← hdx]; exact hcap, hpos, fun h ↦ (by cases h),
      (hcb (hrf rfl)).trans (Nat.le_max_right _ _), fun h ↦ (by cases h)⟩

/-- **After the growth.** -/
theorem grown_step {tr : Steps} [TakesV tr]
    (hp : NativeRustcX64.Placed code k) (hF : 48 ≤ S) (hpre : WStrPre rt S σ0 L a b0 bs m0) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : AtF k m0 48 (Out σ0 S 48 b0.In m0) NoH grown (PP rt σ0 L a b0 bs m0 false true true false) g st (rtRel (Rl σ0 b0.In))) :
    Eventually tr (fun st' ↦
      ∃ g', AtF k m0 48 (Out σ0 S 48 b0.In m0) NoH copy (PP rt σ0 L a b0 bs m0 true true true false) g' st' (rtRel (Rl σ0 b0.In))) st := by
  obtain ⟨σ, b, htx, hr, -, hroom, hpos, -, hcl, -⟩ := hA.p
  obtain ⟨-, -, l16⟩ := load_hdr hpre.rdi hA rfl hr
  refine walkV hp hA (cuts := [16]) (jt := jumpTable code) wGrown ⟨trivial, trivial⟩ ⟨?_, trivial⟩
  intro st' ⟨hm, _, hpc⟩
  exact .done _ ⟨_, nextV (B := copy) hA hm hpc (σs := [(20, .load 1 16 8)]) (lim := [(0, 0, 48)]) (by decide +kernel)
    rfl rfl (by decide +kernel) ⟨σ, b, htx, run_leaf hpre.w hF hA rfl hm (by decide +kernel) hr,
      fun _ ↦ l16.trans (by rw [htx]), hroom, hpos, fun h ↦ (by cases h), hcl, fun h ↦ (by cases h)⟩⟩

/-- **The copy**: `memcpy`. -/
theorem copy_step {tr : Steps} [TakesV tr]
    (hp : NativeRustcX64.Placed code k) (hS : Sm + 48 ≤ S) (hlib : LibV tr rt Sm L)
    (hpre : WStrPre rt S σ0 L a b0 bs m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtF k m0 48 (Out σ0 S 48 b0.In m0) NoH copy (PP rt σ0 L a b0 bs m0 true true true false) g st (rtRel (Rl σ0 b0.In))) :
    Eventually tr (fun st' ↦
      (∃ g', AtF k m0 48 (Out σ0 S 48 b0.In m0) NoH fin (PP rt σ0 L a b0 bs m0 true true false true) g' st' (rtRel (Rl σ0 b0.In))) ∨
        WStop b0 (b0.text.length + bs.length) st') st := by
  have hF : 48 ≤ S := by omega
  have hw := hpre.w
  obtain ⟨σ, b, htx, hr, hlen, hroom, hpos, -, hcl, -⟩ := hA.p
  have hg3 : g 3 = reg m0 .rdx := hA.fixed.regs .rdx
  have hg4 : g 4 = reg m0 .rsi := hA.fixed.regs .rsi
  obtain ⟨-, l8, -⟩ := load_hdr hpre.rdi hA rfl hr
  have hl20 := hlen rfl
  have hrm := hroom rfl
  have hn := hpos rfl
  refine walkV hp hA (cuts := []) (jt := jumpTable code) wCopy ⟨rfl, trivial⟩ ⟨?_, trivial⟩
  intro st1 ⟨hm, _, hpc⟩
  have hr1 := run_leaf hw hF hA rfl hm (by decide +kernel) hr
  have hd := rsp_leaf hA.toAt2 rfl hm rfl
  have hdi : reg st1.data .rdi = b.ptr + BitVec.ofNat 64 b0.text.length := by
    rw [show reg st1.data .rdi = _ from hm.regs .rdi (.bin .add .W64 (.var 20) (.load 1 8 8)) rfl]
    simp only [Sym.eval, BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq]
    rw [l8, BitVec.add_comm, ← hl20, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rfl
  have hsi : reg st1.data .rsi = reg m0 .rsi := (hm.regs .rsi (.var 4) rfl).trans hg4
  have hdx : (reg st1.data .rdx).toNat = bs.length := by
    rw [show reg st1.data .rdx = _ from hm.regs .rdx (.var 3) rfl, ← hpre.len, ← hg3]
    rfl
  have hrd := hr1.rdN hw hS hd hpre.rd
  have hWp := hr1.pre hw hS hd
  -- the destination: the buffer behind the text
  have hdst : ∀ i < bs.length, b.In (b.ptr + BitVec.ofNat 64 b0.text.length + BitVec.ofNat 64 i) := fun i hi ↦ by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact inRange_add (by omega)
  have hlive := (hr1.str.in_live (hdst 0 hn)).1
  obtain ⟨-, hbnw, -, -, -, -⟩ := hr1.rt.1.1.2.1.2.2 _ hlive
  have h63 := hr1.str.lt
  have hbt : (b.ptr + BitVec.ofNat 64 b0.text.length).toNat = b.ptr.toNat + b0.text.length := by
    unfold NoWrap at hbnw
    exact toNat_add_ofNat _ _ (by dsimp only at hbnw; omega)
  have hdnw : NoWrap (b.ptr + BitVec.ofNat 64 b0.text.length) bs.length := by
    unfold NoWrap at hbnw ⊢
    dsimp only at hbnw
    omega
  have hret : ∀ j < 8, scratchRet st1.data Sm (rspOf st1.data + BitVec.ofNat 64 j) := fun j hj ↦ by
    have h1 := hWp.rt.1.2.1
    rw [scratchRet_iff hWp.rt.1, toNat_add_ofNat _ _ (by omega)]
    omega
  have hP : MemcpyPre st1.data ∧ StackOk st1.data Sm ∧ st1.data.df = false := by
    refine ⟨?_, hWp.rt.1, hr1.df⟩
    unfold MemcpyPre
    simp only [hdi, hsi, hdx]
    refine ⟨StackOk.down hWp.rt.1 (Nat.zero_le _), fun i hi ↦ (hr1.str.buf_ok hr1.rt.1.1 (hdst i hi)).1,
      fun i hi ↦ (hrd.2 i hi).1, hdnw, hrd.1, ?_, ?_⟩
    · exact ProverAsm.Bus.X64.LayoutTables.apart_of_pt hn hn fun i hi j hj he ↦
        (hrd.2 j hj).2.2.2.1 (.inr (he ▸ hdst i hi))
    · exact ProverAsm.Bus.X64.LayoutTables.apart_of_pt hn (by decide) fun i hi j hj he ↦
        hWp.off _ (.inr (hdst i hi)) (he ▸ hret j hj)
  have hsrc : ∀ p, InRange (reg st1.data .rsi) (reg st1.data .rdx).toNat p → View.rd p := fun p hp ↦ by
    rw [hsi, hdx] at hp
    obtain ⟨i, hi, rfl⟩ := InRange.offset hp
    exact (hrd.2 i hi).2.2.2.2
  have hdr : ∀ p, InRange (reg st1.data .rdi) (reg st1.data .rdx).toNat p → InRange b.ptr b.cap p := fun p hp ↦ by
    rw [hdi, hdx] at hp
    obtain ⟨i, hi, rfl⟩ := InRange.offset hp
    exact hdst i hi
  have hlv : σ.live = (b.ptr, b.cap) :: L := by
    rw [hr1.str.live, SBuf.blk, ite_eq_right (by omega)]
    rfl
  -- what `memcpy` changed
  have hsm : ∀ d2 : MachineData, UpToScratch Sm MemcpyPost st1.data d2 →
      SameOutside st1.data.dmem d2.dmem (fun p ↦
        InRange (b.ptr + BitVec.ofNat 64 b0.text.length) bs.length p ∨ scratch st1.data Sm p) ∧
      BytesAt d2.dmem (b.ptr + BitVec.ofNat 64 b0.text.length) bs ∧ Saved st1.data d2 := by
    intro d2 ⟨⟨d, hq, hsc⟩, hk⟩
    unfold MemcpyPost at hq
    simp only [hdi, hsi, hdx] at hq
    obtain ⟨-, hby, hso, hsv⟩ := hq
    refine ⟨fun p hp ↦ (hsc p fun h ↦ hp (.inr h)).trans (hso p fun h ↦ hp (.inl h)), fun i hi ↦ ?_, hsv.1, hk⟩
    have hi' : i < (NativeRustcX64.bytesOf st1.data.dmem (reg m0 .rsi) bs.length).length := by
      simpa [NativeRustcX64.bytesOf] using hi
    rw [hsc _ fun h ↦ hWp.off _ (.inr (hdst i hi)) (scratch_ret hWp.rt.1 h), hby i hi']
    simp only [NativeRustcX64.bytesOf, List.getElem_map, List.getElem_range]
    have hs : st1.data.dmem.get? (reg m0 .rsi + BitVec.ofNat 64 i) =
        m0.dmem.get? (reg m0 .rsi + BitVec.ofNat 64 i) := by
      have hno : ¬Out σ0 S 48 b0.In m0 (reg m0 .rsi + BitVec.ofNat 64 i) := fun h ↦
        (hpre.rd.2 i hi).not_out hw.rt.1 hF (h.imp_right fun h ↦ h.imp_right fun h ↦ h.imp_left .inr)
      have hst := (hpre.rd.2 i hi).2.2.1
      have hfr : ∀ {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {s : MachineState},
          AtF k m0 48 (Out σ0 S 48 b0.In m0) NoH A P g s (rtRel (Rl σ0 b0.In)) → A.rs[0]? = some (17, 56) → A.rs[1]? = some (5, 24) →
          ∀ lim, (∀ q ∈ lim, (q : Nat × Nat × Nat) = (0, 0, 48) ∨ q = (1, 0, 24)) →
            ¬InLim (A.envAt k g s.data) lim (reg m0 .rsi + BitVec.ofNat 64 i) := by
        rintro A P g s hA h0 h1 lim hl ⟨q, hq, q0, n, hb, hlo, hhi⟩
        rcases hl q hq with rfl | rfl
        · rw [reg0 hA.toAt2 h0, Option.some.injEq, Prod.mk.injEq] at hb
          obtain ⟨rfl, rfl⟩ := hb
          have h5 := hw.rt.1.1
          have h6 := rsp_sub (x := rspOf m0) (n := 48) (by omega)
          dsimp only at hlo hhi
          exact hst ((scratchRet_iff hw.rt.1).mpr (by omega))
        · rw [reg1 hA.toAt2 h1, hpre.rdi, Option.some.injEq, Prod.mk.injEq] at hb
          obtain ⟨rfl, rfl⟩ := hb
          exact (hpre.rd.2 i hi).2.2.2.1 (.inl ((inRange_iff hw.str.nw).mpr (by dsimp only at hlo hhi; omega)))
      rw [hm.sameOutside_within hA.wf (lim := [(0, 0, 48)]) (by decide +kernel) _
        (hfr hA rfl rfl _ fun q hq ↦ .inl (List.mem_singleton.mp hq))]
      refine hA.frame _ fun h ↦ ?_
      rcases h with h | h | h | h
      · refine hfr hA rfl rfl copy.dirty (fun q hq ↦ ?_) h
        simpa [copy, mid] using hq
      · exact h
      · exact hno h
      · exact hno (.inr (.inr (.inr h)))
    rw [hs, hpre.bytes i hi, Option.getD_some]
  refine Eventually.monoR (callV (B := fin) (fun _ h ↦ h) hA rfl hm hpc (.of hlib.memcpy) ⟨hP, hWp.stk, hsrc, σ, b.ptr, b.cap, hr1.rt.1.1.1, hr1.rt.1.1.2.1, hlv,
    fun p hp ↦ hWp.fr p (.inl hp), fun p hp ↦ hWp.fr p (.inr (.inr hp)), hdr⟩ rfl (σs := [])
    (res := []) (resM := []) (lim := [(0, 0, 48)]) (clim := []) (by decide +kernel) rfl rfl
    (by decide +kernel) (P' := PP rt σ0 L a b0 bs m0 true true false true)
    (fun d2 hq ↦ ⟨(hsm d2 hq.1).2.2.1, fun p _ ↦ (hsm d2 hq.1).2.2.2 p, (hsm d2 hq.1).1.mono fun p h ↦ .inr ?_⟩) fun d2 hq ↦ ?_)
    fun st2 h ↦ h.imp_left fun h ↦ ⟨_, h⟩
  · rcases h with h | h
    · obtain ⟨i, hi, rfl⟩ := InRange.offset h
      exact Grow.old_out (hr1.buf _ (hdst i hi))
    · exact .inr (.inl (rtPre_callee_scratch hw.rt hS hd h).1)
  · obtain ⟨h1, h2, h3⟩ := hsm d2 hq.1
    have hW : ∀ p, InRange (b.ptr + BitVec.ofNat 64 b0.text.length) bs.length p ∨ scratch st1.data Sm p →
        scratchRet m0 S p ∨ GX a b p := fun p h ↦ by
      rcases h with h | h
      · obtain ⟨i, hi, rfl⟩ := InRange.offset h
        exact .inr (.inr (hdst i hi))
      · exact .inl (rtPre_callee_scratch hw.rt hS hd h).2.1
    have hhd : ∀ p, InRange a 24 p → d2.dmem.get? p = st1.data.dmem.get? p := fun p hp ↦ h1 p fun h ↦ by
      rcases h with h | h
      · obtain ⟨i, hi, rfl⟩ := InRange.offset h
        exact hr1.str.sep _ hp (hdst i hi)
      · exact hw.off p (.inl hp) (rtPre_callee_scratch hw.rt hS hd h).2.1
    have hwd : ∀ o, o + 8 ≤ 24 → ∀ i < 8, d2.dmem.get? (a + BitVec.ofNat 64 o + BitVec.ofNat 64 i) =
        st1.data.dmem.get? (a + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := fun o ho i hi ↦ hhd _ (by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact inRange_add (by omega))
    refine ⟨σ, ⟨b.cap, b.ptr, b.text⟩, htx, hr1.set hw hW h1 h3.2 hq.2
      (hr1.str.capW.of_agree fun i hi ↦ hhd _ (inRange_add (by omega))) (hr1.str.ptrW.of_agree (hwd 8 (by omega)))
      (hr1.str.lenW.of_agree (hwd 16 (by omega))) hr1.str.le (fun i hi ↦ ?_), hlen, hroom, fun h ↦ (by cases h),
      fun _ ↦ h2, hcl, fun h ↦ (by cases h)⟩
    refine (h1 _ fun h ↦ ?_).trans (hr1.str.bytes i hi)
    have hib : b.ptr.toNat + i < 2 ^ 64 := by
      have := hr1.str.le
      unfold NoWrap at hbnw
      dsimp only at hbnw
      omega
    rcases h with h | h
    · rw [inRange_iff hdnw, hbt, toNat_add_ofNat _ _ hib, ← htx] at h
      omega
    · exact hWp.off _ (.inr (inRange_add (Nat.lt_of_lt_of_le hi hr1.str.le))) (scratch_ret hWp.rt.1 h)

/-- **The end**: the new length. -/
theorem fin_step {tr : Steps} [TakesV tr]
    (hp : NativeRustcX64.Placed code k) (hF : 48 ≤ S) (hpre : WStrPre rt S σ0 L a b0 bs m0) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : AtF k m0 48 (Out σ0 S 48 b0.In m0) NoH fin (PP rt σ0 L a b0 bs m0 true true false true) g st (rtRel (Rl σ0 b0.In))) :
    Eventually tr (fun st' ↦ st'.pc = retOf m0 ∧ rspOf st'.data = rspOf m0 + 8#64 ∧
      WPost rt S σ0 L a b0 bs m0 st'.data ∧ OkRet st'.data) st := by
  have hw := hpre.w
  obtain ⟨σ, b, htx, hr, hlen, hroom, -, hdone, hcl, -⟩ := hA.p
  have hg3 : g 3 = reg m0 .rdx := hA.fixed.regs .rdx
  have hrm := hroom rfl
  have h63 := hr.str.lt
  have hnw := hw.str.nw
  refine walkV hp hA (cuts := []) (jt := jumpTable code) wFin ⟨trivial, trivial⟩ ⟨?_, trivial⟩
  intro st' ⟨hm, _, hpc⟩
  obtain ⟨h1, h2, h3, h4⟩ := exitR hw.rt hF hA.toAt2 rfl rfl hm hpc (lim := [(1, 16, 24)]) (by decide +kernel)
    (by decide +kernel)
  rw [hpre.rdi] at h4
  have hso := hm.sameOutside_within hA.wf (lim := [(1, 16, 24)]) (by decide +kernel)
  have hW : ∀ p, InLim (fin.envAt k g st.data) [(1, 16, 24)] p → a.toNat + 16 ≤ p.toNat ∧ p.toNat < a.toNat + 24 := by
    rintro p ⟨q, hq, q0, n, hb, hlo, hhi⟩
    rw [List.mem_singleton] at hq
    subst hq
    rw [reg1 hA.toAt2 rfl, hpre.rdi, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    exact ⟨hlo, hhi⟩
  have hWh : ∀ p, InLim (fin.envAt k g st.data) [(1, 16, 24)] p → InRange a 24 p := fun p hp ↦
    (inRange_iff hnw).mpr (by have := hW p hp; omega)
  have w16 := wordAt_at hm (reg1 hA.toAt2 rfl) (off := 16) (v := .bin .add .W64 (.var 3) (.var 20)) (by decide)
    (by decide +kernel)
  have hv : ((Sym.bin .add .W64 (.var 3) (.var 20)).eval (fin.envAt k g st.data)).toNat =
      (b0.text ++ bs).length := by
    have e3 : ((fin.envAt k g st.data).vars 3).toNat = bs.length := by rw [← hpre.len, ← hg3]; rfl
    have e20 : ((fin.envAt k g st.data).vars 20).toNat = b0.text.length := hlen rfl
    simp only [Sym.eval, BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq]
    rw [BitVec.toNat_add, e3, e20, List.length_append]
    omega
  rw [hpre.rdi, hv] at w16
  have hwd : ∀ o, o + 8 ≤ 16 → ∀ i < 8, st'.data.dmem.get? (a + BitVec.ofNat 64 o + BitVec.ofNat 64 i) =
      st.data.dmem.get? (a + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := fun o ho i hi ↦ hso _ fun h ↦ by
    have h' := hW _ h
    unfold NoWrap at hnw
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega)] at h'
    omega
  have hcw : WordAt st'.data.dmem a 8 b.cap := hr.str.capW.of_agree fun i hi ↦ by
    have := hwd 0 (by omega) i hi
    rwa [BitVec.add_zero] at this
  have hrun := hr.set hw (W := InLim (fin.envAt k g st.data) [(1, 16, 24)]) (fun p h ↦ .inr (.inl (hWh p h))) hso
    (hm.kept_ro hA.wf) (hm.df.trans hr.df) (t := b0.text ++ bs) hcw (hr.str.ptrW.of_agree (hwd 8 (by omega))) w16
    (by rw [List.length_append]; exact hrm) (fun i hi ↦ by
      have hib : i < b.cap := by rw [List.length_append] at hi; omega
      refine (hso _ fun h ↦ hr.str.sep _ (hWh _ h) (inRange_add hib)).trans ?_
      show st.data.dmem.get? _ = _
      rcases Nat.lt_or_ge i b0.text.length with hlt | hge
      · have hi' : i < b.text.length := by rw [htx]; exact hlt
        rw [hr.str.bytes i hi', List.getElem_append_left hlt]
        simp only [htx]
      · have := hdone rfl (i - b0.text.length) (by rw [List.length_append] at hi; omega)
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, show b0.text.length + (i - b0.text.length) = i by omega] at this
        rw [this, List.getElem_append_right hge])
  exact .done _ ⟨h1, h2, ⟨h3, h4, σ, ⟨b.cap, b.ptr, b0.text ++ bs⟩, rfl, hcl, hrun⟩, by
    show (reg st'.data .rax).setWidth 8 = 0#8
    rw [show reg st'.data .rax = _ from hm.regs .rax (.lit 0) rfl]
    rfl⟩

/-- **`write_str` meets its contract**, given `do_reserve_and_handle`'s and `memcpy`'s with 48 bytes less of stack. -/
theorem wstr_spec_of {tr : Steps} [TakesV tr]
    (hp : NativeRustcX64.Placed code k) (hSf : Sf + 48 ≤ S) (hSm : Sm + 48 ≤ S)
    (hrsv : ∀ σ b, SpecOr tr (WStop b (b.text.length + bs.length)) (Kraken.label! rsvSym) (RsvPre rt Sf σ L a b bs)
      (RsvPost rt Sf σ L a b))
    (hlib : LibV tr rt Sm L) : SpecOr tr (WStop b0 (b0.text.length + bs.length)) (Kraken.label! writeStrLabel) (WStrPre rt S σ0 L a b0 bs)
      fun m m' ↦ WPost rt S σ0 L a b0 bs m m' ∧ OkRet m' := by
  intro m0 hpre
  have hF : 48 ≤ S := by omega
  rw [show Kraken.label! writeStrLabel = Host.addrOf k from hp.label (j := 0) rfl]
  have hfin : ∀ {g st}, AtF k m0 48 (Out σ0 S 48 b0.In m0) NoH fin (PP rt σ0 L a b0 bs m0 true true false true) g st (rtRel (Rl σ0 b0.In)) →
      Eventually tr (fun st' ↦ (st'.pc = retOf m0 ∧ rspOf st'.data = rspOf m0 + 8#64 ∧
        WPost rt S σ0 L a b0 bs m0 st'.data ∧ OkRet st'.data) ∨ WStop b0 (b0.text.length + bs.length) st') st := fun h ↦
    Eventually.monoR (fin_step hp hF hpre h) fun _ ↦ .inl
  have hcopy : ∀ {g st}, AtF k m0 48 (Out σ0 S 48 b0.In m0) NoH copy (PP rt σ0 L a b0 bs m0 true true true false) g st (rtRel (Rl σ0 b0.In)) →
      Eventually tr (fun st' ↦ (st'.pc = retOf m0 ∧ rspOf st'.data = rspOf m0 + 8#64 ∧
        WPost rt S σ0 L a b0 bs m0 st'.data ∧ OkRet st'.data) ∨ WStop b0 (b0.text.length + bs.length) st') st := fun h ↦
    Eventually.bindR (copy_step hp hSm hlib hpre h) fun _ h ↦ h.elim (fun ⟨_, h⟩ ↦ hfin h) fun h ↦ .done _ (.inr h)
  refine Eventually.bindR (entry_step hp hF hpre) fun st h ↦ ?_
  rcases h with ⟨g, h⟩ | ⟨g, h⟩ | ⟨g, h⟩
  · refine Eventually.bindR (grow_step hp hSf hrsv hpre h) fun _ h ↦ ?_
    rcases h with ⟨g, h⟩ | h
    · exact Eventually.bindR (grown_step hp hF hpre h) fun _ ⟨_, h⟩ ↦ hcopy h
    · exact .done _ (.inr h)
  · exact hfin h
  · exact hcopy h

end

end

#guard_axioms wstr_spec_of

end ProverAsm.Runtime.X64.Fmt.WStr
