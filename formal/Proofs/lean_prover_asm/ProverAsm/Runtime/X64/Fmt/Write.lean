module

public import ProverAsm.Runtime.X64.Fmt.WriteCode
public meta import ProverAsm.Runtime.X64.Fmt.WriteCode
public meta import Bridge.ProverX64V3Clmul.Code.Runtime.FmtWrite
import ProverAsm.Heavy

/-!
# `core::fmt::write` writes the template's text

The proof of `WriteCode`'s cuts, by induction on the template's pieces: `write_spec`, given `write_str`'s contract and
that of each argument's `Display::fmt`.
-/

namespace ProverAsm.Runtime.X64.Fmt.Write

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Runtime.FmtWrite
open ProverAsm.Runtime.X64.Fmt.Disp
open ProverAsm.Runtime.X64.Fmt.WStr (WStrPre)
open ProverAsm.Runtime.X64.Reserve (wordAt_at wordAt_of_bytes load_wordAt)

set_option Elab.async false

/-! ## The walks from the cuts -/

sym_walk wE := run code (jumpTable code) [30, 145] cE.i cE.S

sym_walk wT := run code (jumpTable code) [30, 145] cT.i cT.S

sym_walk wL := run code (jumpTable code) [65, 113] cL.i cL.S

sym_walk wW := run code (jumpTable code) [25, 148] cW.i cW.S

sym_walk wG := run code (jumpTable code) [] cG.i cG.S

sym_walk wR := run code (jumpTable code) [25, 148] cR.i cR.S

sym_walk wD := run code (jumpTable code) [] cD.i cD.S

public section

/-! ## The tests -/

section
variable [Kraken.Labels] {env : Env} {x : Sym} {c : Nat}

/-- `test cl, cl` of a byte: `je`. -/
theorem tst0 (h : (x.eval env).toNat = c) (hc : c < 256) :
    (SBool.cmp .eq .W8 (.bin .and .W8 x x) (.lit 0)).eval env = decide (c = 0) := by
  show ((((x.eval env).setWidth 8 &&& (x.eval env).setWidth 8).setWidth 64).setWidth 8 ==
    (BitVec.ofNat 64 0).setWidth 8) = _
  rw [BitVec.and_self, Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, ← BitVec.toNat_inj]
  simp only [BitVec.toNat_setWidth, h, BitVec.toNat_ofNat]
  omega

/-- `test cl, cl` of a byte: `js`. -/
theorem tst8 (h : (x.eval env).toNat = c) (hc : c < 256) :
    (SBool.msb .W8 (.bin .and .W8 x x)).eval env = decide (128 ≤ c) := by
  show ((((x.eval env).setWidth 8 &&& (x.eval env).setWidth 8).setWidth 64).setWidth 8).msb = _
  rw [BitVec.and_self, BitVec.msb_eq_decide, Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
  simp only [BitVec.toNat_setWidth, h]
  omega

/-- `cmp cl, -128`. -/
theorem cmp80 (h : (x.eval env).toNat = c) (hc : c < 256) :
    (SBool.cmp .eq .W8 x (.lit 18446744073709551488)).eval env = decide (c = 128) := by
  show ((x.eval env).setWidth 8 == (BitVec.ofNat 64 18446744073709551488).setWidth 8) = _
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, ← BitVec.toNat_inj]
  simp only [BitVec.toNat_setWidth, h, BitVec.toNat_ofNat]
  omega

/-- A byte zero-extended. -/
theorem zb (h : (x.eval env).toNat = c) (hc : c < 256) :
    ((Sym.un (.zext .W8) .W32 x).eval env).toNat = c := by
  show ((((x.eval env).setWidth 8).setWidth 32).setWidth 64).toNat = _
  simp only [BitVec.toNat_setWidth, h]
  omega

/-- `cmp ecx, 192`. -/
theorem cmpC0 (h : (x.eval env).toNat = c) (hc : c < 256) :
    (SBool.not (.cmp .eq .W32 (.un (.zext .W8) .W32 x) (.lit 192))).eval env = decide (c ≠ 192) := by
  have hz := zb h hc
  show (!(((Sym.un (.zext .W8) .W32 x).eval env).setWidth 32 == (BitVec.ofNat 64 192).setWidth 32)) = _
  rw [Bool.eq_iff_iff, Bool.not_eq_true', beq_eq_false_iff_ne, decide_eq_true_eq, ne_eq, ← BitVec.toNat_inj]
  simp only [BitVec.toNat_setWidth, hz, BitVec.toNat_ofNat]
  omega

/-- `Ok` passes the test after a call. -/
theorem okTst (h : (x.eval env).setWidth 8 = 0#8) :
    (SBool.not (.cmp .eq .W8 (.bin .and .W8 x x) (.lit 0))).eval env = false := by
  show (!((((x.eval env).setWidth 8 &&& (x.eval env).setWidth 8).setWidth 64).setWidth 8 ==
    (BitVec.ofNat 64 0).setWidth 8)) = _
  rw [h]
  decide

/-- An even number's lowest bit. -/
theorem evenTst (h : (x.eval env).toNat % 2 = 0) :
    (SBool.not (.cmp .eq .W8 (.bin .and .W8 x (.lit 1)) (.lit 0))).eval env = false := by
  show (!((((x.eval env).setWidth 8 &&& (BitVec.ofNat 64 1).setWidth 8).setWidth 64).setWidth 8 ==
    (BitVec.ofNat 64 0).setWidth 8)) = _
  have e : (x.eval env).setWidth 8 &&& (BitVec.ofNat 64 1).setWidth 8 = 0#8 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show ((BitVec.ofNat 64 1).setWidth 8).toNat = 2 ^ 1 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_setWidth]
    show _ = 0
    omega
  rw [e]
  decide

theorem add64 (x y : Sym) : (Sym.bin .add .W64 x y).eval env = x.eval env + y.eval env := by
  show ((x.eval env).setWidth 64 + (y.eval env).setWidth 64).setWidth 64 = _
  rw [BitVec.setWidth_eq, BitVec.setWidth_eq, BitVec.setWidth_eq]

/-- An argument's offset, 16 bytes each. -/
theorem off_eval {i : Nat} (h : env.vars 22 = BitVec.ofNat 64 i) : offS.eval env = BitVec.ofNat 64 (16 * i) := by
  show ((env.vars 22).setWidth 64 <<< shiftCount .W64 (BitVec.ofNat 64 4)).setWidth 64 = _
  rw [show shiftCount .W64 (BitVec.ofNat 64 4) = 4 by decide, h]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.setWidth_eq, BitVec.setWidth_eq, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat]
  omega

omit [Kraken.Labels] in
/-- A loaded byte. -/
theorem load_byte {r : Nat} {b : UInt8} (h : env.mem0.get? (env.base r) = some b) :
    (env.load r 0 1).toNat = b.toNat := by
  unfold Env.load
  rw [show (List.range 1).map (fun j ↦ (env.mem0.get? (env.base r + BitVec.ofNat 64 (0 + j))).getD 0) = [b] by
    show [(env.mem0.get? (env.base r + BitVec.ofNat 64 0)).getD 0] = _
    rw [BitVec.add_zero, h]
    rfl]
  rw [ofBytes_natCast, BitVec.ofInt_natCast, BitVec.toNat_ofNat]
  show (0 * 256 + b.toNat) % 2 ^ 64 = _
  have := b.toNat_lt
  omega

theorem byte_eval {b : UInt8} (h : env.mem0.get? (env.base 1) = some b) : (byteS.eval env).toNat = b.toNat :=
  zb (x := .load 1 0 1) (load_byte h) b.toNat_lt

end

/-! ## Texts and templates -/

/-- The first byte of a template. -/
@[expose] def fst : List FmtPiece → UInt8
  | [] => 0
  | .lit bs :: _ => UInt8.ofNat bs.length
  | .arg :: _ => 0xc0

theorem fst_eq (ps : List FmtPiece) : ∃ l, fmtTemplate ps = fst ps :: l := by
  rcases ps with _ | ⟨_ | _, ps⟩
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

theorem fst_zero {ps : List FmtPiece} (h : ∀ p ∈ ps, p.ok = true) : (fst ps).toNat = 0 ↔ ps = [] := by
  rcases ps with _ | ⟨bs | _, ps⟩
  · exact ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
  · have hb := of_decide_eq_true (h (.lit bs) List.mem_cons_self)
    refine ⟨fun h0 ↦ ?_, fun h0 ↦ by cases h0⟩
    have : (UInt8.ofNat bs.length).toNat = 0 := h0
    rw [UInt8.toNat_ofNat'] at this
    omega
  · exact ⟨fun h0 ↦ absurd (show 192 = 0 from h0) (by decide), fun h0 ↦ by cases h0⟩

theorem bytes_drop {d : DataMem} {q : BitVec 64} {xs ys : List UInt8} (h : BytesAt d q (xs ++ ys)) :
    BytesAt d (q + BitVec.ofNat 64 xs.length) ys := fun i hi ↦ by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, h (xs.length + i) (by rw [List.length_append]; omega),
    List.getElem_append_right (Nat.le_add_right _ _)]
  simp only [Nat.add_sub_cancel_left]

/-- The template past an argument's byte. -/
theorem bytes_arg {d : DataMem} {q : BitVec 64} {ps : List FmtPiece} (h : BytesAt d q (fmtTemplate (.arg :: ps))) :
    BytesAt d (q + BitVec.ofNat 64 1) (fmtTemplate ps) := by
  rw [fmtTemplate, ← List.singleton_append] at h
  have h' := bytes_drop h
  rwa [List.length_singleton] at h'

theorem bytes_take {d : DataMem} {q : BitVec 64} {xs ys : List UInt8} (h : BytesAt d q (xs ++ ys)) :
    BytesAt d q xs := fun i hi ↦ by
  rw [h i (by rw [List.length_append]; omega), List.getElem_append_left hi]

section
variable [Kraken.Labels] [View] {rt : Runtime} {S : Nat} {σ0 : RtState} {L : List (BitVec 64 × Nat)} {a : BitVec 64}
  {b0 : SBuf} {m0 d1 : MachineData}

/-- Part of the bytes read. -/
theorem rdN_sub {q : BitVec 64} {n o j : Nat} (h : RdN S σ0 a b0 m0 q n) (ho : o + j ≤ n) :
    RdN S σ0 a b0 m0 (q + BitVec.ofNat 64 o) j := by
  refine ⟨?_, fun i hi ↦ ?_⟩
  · have h1 := h.1
    unfold NoWrap at h1 ⊢
    rcases Nat.eq_zero_or_pos j with h0 | h0
    · rw [h0]
      exact Nat.le_of_lt (BitVec.isLt _)
    · rw [toNat_add_ofNat _ _ (by omega)]
      omega
  · rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact h.2 _ (by omega)

/-- An argument's text where its bytes are as at the entry. -/
theorem text_rd {x : FmtArg} {t : List UInt8} (hr : ∀ r ∈ x.reads, RdN S σ0 a b0 m0 r.1 r.2)
    (hs : ∀ p, Rd S σ0 a b0 m0 p → d1.dmem.get? p = m0.dmem.get? p) (h : x.TextAt m0.dmem t) :
    x.TextAt d1.dmem t := by
  cases x with
  | str p q n =>
    obtain ⟨h0, h8, hn, hb⟩ := h
    have r1 : RdN S σ0 a b0 m0 (BitVec.ofNat 64 p) 16 := hr (BitVec.ofNat 64 p, 16) List.mem_cons_self
    have r2 : RdN S σ0 a b0 m0 (BitVec.ofNat 64 q) t.length := by
      rw [hn]
      exact hr (BitVec.ofNat 64 q, n) (List.mem_cons_of_mem _ List.mem_cons_self)
    exact ⟨h0.of_agree fun i hi ↦ hs _ (r1.2 i (by omega)), word_rd (o := 8) r1 (by omega) hs h8, hn,
      bytes_rd r2 hs hb⟩
  | string p q n =>
    obtain ⟨h0, h8, hn, hb⟩ := h
    have r1 : RdN S σ0 a b0 m0 (BitVec.ofNat 64 p) 24 := hr (BitVec.ofNat 64 p, 24) List.mem_cons_self
    have r2 : RdN S σ0 a b0 m0 (BitVec.ofNat 64 q) t.length := by
      rw [hn]
      exact hr (BitVec.ofNat 64 q, n) (List.mem_cons_of_mem _ List.mem_cons_self)
    exact ⟨word_rd (o := 8) r1 (by omega) hs h0, word_rd (o := 16) r1 (by omega) hs h8, hn, bytes_rd r2 hs hb⟩
  | u32 p =>
    obtain ⟨v, h0, ht⟩ := h
    have r1 : RdN S σ0 a b0 m0 (BitVec.ofNat 64 p) 4 := hr (BitVec.ofNat 64 p, 4) List.mem_cons_self
    exact ⟨v, h0.of_agree fun i hi ↦ hs _ (r1.2 i hi), ht⟩
  | usize p =>
    obtain ⟨v, h0, ht⟩ := h
    have r1 : RdN S σ0 a b0 m0 (BitVec.ofNat 64 p) 8 := hr (BitVec.ofNat 64 p, 8) List.mem_cons_self
    exact ⟨v, h0.of_agree fun i hi ↦ hs _ (r1.2 i hi), ht⟩

/-! ## The contract and the cuts' facts -/

/-- **`write`'s precondition**: RDI the writer, RSI its table, RDX the template `ps`, RCX the arguments `xs` of texts
`ts`; all that is read off the stack and not the writer's. -/
structure WritePre (rt : Runtime) (S : Nat) (σ : RtState) (L : List (BitVec 64 × Nat)) (a : BitVec 64) (b : SBuf)
    (ps : List FmtPiece) (xs : List FmtArg) (ts : List (List UInt8)) (m : MachineData) : Prop where
  w : WPre rt S σ L a b m
  rdi : reg m .rdi = a
  rsi : reg m .rsi = addrOf strWriteVtLabel
  even : (reg m .rcx).toNat % 2 = 0
  ok : ∀ p ∈ ps, p.ok = true
  cnt : fmtArgCount ps = xs.length
  tm : BytesAt m.dmem (reg m .rdx) (fmtTemplate ps)
  trd : RdN S σ a b m (reg m .rdx) (fmtTemplate ps).length
  ar : FmtArgsAt m.dmem (reg m .rcx) xs ts
  ard : RdN S σ a b m (reg m .rcx) (16 * xs.length)
  rds : ∀ r ∈ xs.flatMap FmtArg.reads, RdN S σ a b m r.1 r.2
  cst : FmtConstsAt m.dmem
  vrd : RdN S σ a b m (addrOf strWriteVtLabel) 32
  drd : RdN S σ a b m (addrOf fmtDigitsLabel) 200

/-- **What a cut knows**: the text written and what is still to be written, of the pieces `ps`, make `tot`; the pieces
`tps` at `q`; the arguments left at the counter `c`; the table `v`. -/
structure WP (rt : Runtime) (S : Nat) (σ0 : RtState) (L : List (BitVec 64 × Nat)) (a : BitVec 64) (b0 : SBuf)
    (m0 : MachineData) (tot : List UInt8) (tps ps : List FmtPiece) (xs : List FmtArg) (ts : List (List UInt8))
    (q c v : BitVec 64) (d : MachineData) : Prop where
  run : ∃ σ b, Run rt σ0 L a b0 m0 σ b d ∧ ∃ dn, b.text = b0.text ++ dn ∧ dn ++ fmtText ps ts = tot ∧
    CapLe b0 b (b0.text.length + tot.length)
  vt : v = addrOf strWriteVtLabel
  ok : ∀ p ∈ ps, p.ok = true
  cnt : fmtArgCount ps = xs.length
  tm : BytesAt m0.dmem q (fmtTemplate tps)
  trd : RdN S σ0 a b0 m0 q (fmtTemplate tps).length
  rds : ∀ r ∈ xs.flatMap FmtArg.reads, RdN S σ0 a b0 m0 r.1 r.2
  ar : ∃ i, c = BitVec.ofNat 64 i ∧ FmtArgsAt m0.dmem (reg m0 .rcx + BitVec.ofNat 64 (16 * i)) xs ts ∧
    RdN S σ0 a b0 m0 (reg m0 .rcx + BitVec.ofNat 64 (16 * i)) (16 * xs.length)

end

/-! ## The walks -/

section
variable [Host] [View] {k S Sf : Nat} {rt : Runtime} {σ0 : RtState} {L : List (BitVec 64 × Nat)} {a : BitVec 64}
  {b0 : SBuf} {m0 : MachineData} {g : Nat → BitVec 64} {st : MachineState} {tot : List UInt8} {ps : List FmtPiece}
  {xs : List FmtArg} {ts : List (List UInt8)}

/-- A cut of the function reached, `P` there. -/
private abbrev AtW (k : Nat) (m0 : MachineData) (σ0 : RtState) (S : Nat) (a : BitVec 64) (b0 : SBuf) (A : Cut2)
    (P : (Nat → BitVec 64) → MachineData → Prop) (g : Nat → BitVec 64) (st : MachineState) : Prop :=
  AtF k m0 112 (Out σ0 S 112 (GX a b0) m0) NoH A P g st (rtRel (Rl σ0 b0.In))

/-- The facts after a walk that wrote on the frame. -/
private theorem WP.leaf (hw : WPre rt S σ0 L a b0 m0) (hF : 112 ≤ S) {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {tps : List FmtPiece} {q c v : BitVec 64} {Sy : SState}
    {st1 : MachineState} (hA : AtW k m0 σ0 S a b0 A P g st) (h0 : A.rs[0]? = some (17, 120))
    (hm : Match (A.envAt k g st.data) Sy st1.data) (hwr : writesWithin Sy [(0, 0, 112)] = true)
    (h : WP rt S σ0 L a b0 m0 tot tps ps xs ts q c v st.data) :
    WP rt S σ0 L a b0 m0 tot tps ps xs ts q c v st1.data := by
  obtain ⟨σ, b, hr, h'⟩ := h.run
  exact { h with run := ⟨σ, b, wleaf hw hF hA h0 hm hwr hr, h'⟩ }

/-- The byte at the template's pointer, region 1. -/
private theorem first_byte (hw : WPre rt S σ0 L a b0 m0) (hF : 112 ≤ S) {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {q : BitVec 64} (hA : AtW k m0 σ0 S a b0 A P g st)
    (h0 : A.rs[0]? = some (17, 120)) (hd : A.dirty.all (fun q ↦ q.1 == 0 && decide (q.2.2 ≤ 112)) = true)
    (hb : (A.envAt k g st.data).base 1 = q) (hm : BytesAt m0.dmem q (fmtTemplate ps))
    (hr : RdN S σ0 a b0 m0 q (fmtTemplate ps).length) :
    (byteS.eval (A.envAt k g st.data)).toNat = (fst ps).toNat := by
  obtain ⟨l, hl⟩ := fst_eq ps
  rw [hl] at hm hr
  have h1 := hm 0 (Nat.succ_pos _)
  have h2 := hr.2 0 (Nat.succ_pos _)
  rw [BitVec.add_zero] at h1 h2
  refine byte_eval ?_
  rw [hb]
  exact (rd_leaf hw hF hA h0 hd hA.m rfl h2).trans h1

/-- **Before a piece**: the end, or its first byte. -/
private theorem stepT {tr : Steps} [TakesV tr]
    (hp : NativeRustcX64.Placed code k) (hw : WPre rt S σ0 L a b0 m0) (hF : 112 ≤ S)
    (hA : AtW k m0 σ0 S a b0 cT (fun g d ↦ WP rt S σ0 L a b0 m0 tot ps ps xs ts (g 21) (g 22) (g 23) d) g st) :
    Eventually tr (fun st' ↦
      (ps = [] ∧ ∃ g', AtW k m0 σ0 S a b0 cD (fun g d ↦ WP rt S σ0 L a b0 m0 tot ps ps xs ts (g 21) (g 22) (g 23) d)
        g' st') ∨
      ps ≠ [] ∧ ∃ g', AtW k m0 σ0 S a b0 cL (fun g d ↦ (g 20).toNat = (fst ps).toNat ∧
        WP rt S σ0 L a b0 m0 tot ps ps xs ts (g 21) (g 22) (g 23) d) g' st') st := by
  have hP := hA.p
  have hb := first_byte hw hF hA rfl rfl (q := g 21) (Env.base_eq (n := 1) rfl) hP.tm hP.trd
  have ht := tst0 hb (fst ps).toNat_lt
  have hq : (Sym.ptr 1 0).eval (cT.envAt k g st.data) = g 21 := by
    show (cT.envAt k g st.data).base 1 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq (env := cT.envAt k g st.data) (r := 1) (b := g 21) (n := 1) rfl]
    exact BitVec.add_zero _
  refine walkV hp hA (cuts := [30, 145]) (jt := jumpTable code) wT ⟨trivial, trivial, trivial⟩ ⟨?_, ?_, trivial⟩
  · intro st1 ⟨hm, hc, hpc⟩
    exact .done _ (.inl ⟨(fst_zero hP.ok).mp (of_decide_eq_true (ht.symm.trans hc.1)), _, nextV (B := cD) hA hm hpc
      (σs := []) (lim := [(0, 0, 112)]) (by decide +kernel) rfl rfl (by decide +kernel)
      (hP.leaf hw hF hA rfl hm (by decide +kernel))⟩)
  · intro st1 ⟨hm, hc, hpc⟩
    refine .done _ (.inr ⟨fun h ↦ of_decide_eq_false (ht.symm.trans hc.1) ((fst_zero hP.ok).mpr h), _,
      nextV (B := cL) hA hm hpc (σs := sT) (lim := [(0, 0, 112)]) (by decide +kernel) rfl rfl (by decide +kernel)
      ⟨hb, ?_⟩⟩)
    show WP rt S σ0 L a b0 m0 tot ps ps xs ts ((Sym.ptr 1 0).eval (cT.envAt k g st.data)) (g 22) (g 23) st1.data
    rw [hq]
    exact hP.leaf hw hF hA rfl hm (by decide +kernel)

/-- **The return.** -/
private theorem stepD {tr : Steps} [TakesV tr]
    (hp : NativeRustcX64.Placed code k) (hw : WPre rt S σ0 L a b0 m0) (hF : 112 ≤ S)
    (hA : AtW k m0 σ0 S a b0 cD (fun g d ↦ WP rt S σ0 L a b0 m0 tot [] [] xs ts (g 21) (g 22) (g 23) d) g st) :
    Eventually tr (fun st' ↦ st'.pc = retOf m0 ∧ rspOf st'.data = rspOf m0 + 8#64 ∧
      WPost rt S σ0 L a b0 tot m0 st'.data ∧ OkRet st'.data) st := by
  obtain ⟨σ, b, hr, dn, htx, hdn, hcl⟩ := hA.p.run
  have hdn' : dn = tot := (List.append_nil dn).symm.trans hdn
  subst hdn'
  refine walkV hp hA (cuts := []) (jt := jumpTable code) wD ⟨trivial, trivial⟩ ⟨?_, trivial⟩
  intro st1 ⟨hm, _, hpc⟩
  obtain ⟨h1, h2, h3⟩ := wret hw hF hA rfl hm hpc (by decide +kernel) rfl hr htx hcl
  refine .done _ ⟨h1, h2, h3, ?_⟩
  show (reg st1.data .rax).setWidth 8 = 0#8
  rw [show reg st1.data .rax = _ from hm.regs .rax (.lit 0) (by decide +kernel)]
  rfl

/-- The next piece's cut: its first byte is a new region. -/
private theorem toT (hw : WPre rt S σ0 L a b0 m0) (hF : 112 ≤ S) {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} (hA : AtW k m0 σ0 S a b0 A P g st)
    (h0 : A.rs[0]? = some (17, 120)) {σs : List (Nat × Sym)} {Sy : SState} {st1 : MachineState}
    (hm : Match (A.envAt k g st.data) Sy st1.data) (hpc : st1.pc = Host.addrOf (k + cT.i))
    (hok : edgeOk2 σs A cT 1 Sy [(0, 0, 112)] = true)
    (hcov : (A.dirty ++ [(0, 0, 112)]).all (covered σs [] A cT) = true)
    (hwr : writesWithin Sy [(0, 0, 112)] = true) {q c v : BitVec 64}
    (h21 : gOf σs (A.envAt k g st.data) 21 = q) (h22 : gOf σs (A.envAt k g st.data) 22 = c)
    (h23 : gOf σs (A.envAt k g st.data) 23 = v) (h : WP rt S σ0 L a b0 m0 tot ps ps xs ts q c v st.data) :
    ∃ g', AtW k m0 σ0 S a b0 cT (fun g d ↦ WP rt S σ0 L a b0 m0 tot ps ps xs ts (g 21) (g 22) (g 23) d) g' st1 := by
  refine ⟨_, nextRdV (B := cT) hw.rt hF (fun _ ↦ .inr) hA hm hpc (p := 1) (Nat.le_refl 1) hok rfl rfl rfl (fun _ h ↦ by cases h)
    (fun _ h ↦ by cases h) hcov (fun r hr x hx ↦ ?_) ?_⟩
  · rcases r with _ | _ | r
    · omega
    · obtain rfl : (gOf σs (A.envAt k g st.data) 21, 1) = x := Option.some.inj hx
      rw [h21]
      obtain ⟨l, hl⟩ := fst_eq ps
      have hr := h.trd
      rw [hl] at hr
      have h1 := rdN_sub (o := 0) (j := 1) hr (by rw [List.length_cons]; omega)
      rw [BitVec.add_zero] at h1
      exact rd_own hw hF (by decide) h1
    · cases hx
  · show WP rt S σ0 L a b0 m0 tot ps ps xs ts _ _ _ st1.data
    rw [h21, h22, h23]
    exact h.leaf hw hF hA h0 hm hwr

/-- **A literal**: `write_str` on its bytes. -/
private theorem stepLit {tr : Steps} [TakesV tr]
    (hp : NativeRustcX64.Placed code k) (hS : Sf + 112 ≤ S) (hpre : WPre rt S σ0 L a b0 m0)
    (hdi : reg m0 .rdi = a) (hws : ∀ σ b bs, WSpec tr writeStrLabel rt Sf σ L a b bs (WStrPre rt Sf σ L a b bs))
    {bs : List UInt8}
    (hA : AtW k m0 σ0 S a b0 cL (fun g d ↦ (g 20).toNat = (fst (.lit bs :: ps)).toNat ∧
      WP rt S σ0 L a b0 m0 tot (.lit bs :: ps) (.lit bs :: ps) xs ts (g 21) (g 22) (g 23) d) g st) :
    Eventually tr (fun st' ↦
      (∃ g', AtW k m0 σ0 S a b0 cT (fun g d ↦ WP rt S σ0 L a b0 m0 tot ps ps xs ts (g 21) (g 22) (g 23) d) g' st') ∨
        WStop b0 (b0.text.length + tot.length) st') st := by
  have hF : 112 ≤ S := by omega
  obtain ⟨h20, hP⟩ := hA.p
  have hbs := of_decide_eq_true (hP.ok (.lit bs) List.mem_cons_self)
  have hn : ((Sym.var 20).eval (cL.envAt k g st.data)).toNat = bs.length := by
    refine h20.trans ?_
    show (UInt8.ofNat bs.length).toNat = _
    rw [UInt8.toNat_ofNat']
    omega
  have h8 := tst8 hn (by omega)
  have hz := zb hn (by omega)
  have htm : BytesAt m0.dmem (g 21) ([UInt8.ofNat bs.length] ++ (bs ++ fmtTemplate ps)) := hP.tm
  have hlen : (fmtTemplate (.lit bs :: ps)).length = 1 + (bs.length + (fmtTemplate ps).length) := by
    show (UInt8.ofNat bs.length :: (bs ++ fmtTemplate ps)).length = _
    rw [List.length_cons, List.length_append]
    omega
  have hrd := hP.trd
  rw [hlen] at hrd
  have ht1 := bytes_drop htm
  have ht2 : BytesAt m0.dmem (g 21 + BitVec.ofNat 64 (1 + bs.length)) (fmtTemplate ps) := by
    have := bytes_drop ht1
    rwa [BitVec.add_assoc, ← BitVec.ofNat_add] at this
  obtain ⟨σ, b, hr, dn, htx, hdn, hcl⟩ := hP.run
  have hln : b.text.length + bs.length ≤ b0.text.length + tot.length := by
    have h : dn ++ (bs ++ fmtText ps ts) = tot := hdn
    rw [htx, ← h]
    simp only [List.length_append]
    omega
  -- after the call, the next piece
  suffices h : Eventually tr (fun st2 ↦ (∃ g', AtW k m0 σ0 S a b0 cW (fun g d ↦ (g 30).setWidth 8 = 0#8 ∧
      WP rt S σ0 L a b0 m0 tot ps ps xs ts (g 26 + g 24) (g 22) (g 23) d) g' st2) ∨ WStop b0 (b0.text.length + tot.length) st2) st by
    refine Eventually.bindR h fun st h ↦ ?_
    rcases h with ⟨g, hA⟩ | h
    swap
    · exact .done _ (.inr h)
    obtain ⟨hal, hP⟩ := hA.p
    refine walkV hp hA (cuts := [25, 148]) (jt := jumpTable code) wW ⟨trivial, trivial, trivial⟩
      ⟨?_, ?_, trivial⟩
    · intro st1 ⟨_, hc, _⟩
      exact absurd ((okTst (env := cW.envAt k g st.data) (x := .var 30) hal).symm.trans hc.1) (by decide)
    · intro st1 ⟨hm, _, hpc⟩
      exact .done _ (.inl (toT hpre hF hA rfl (σs := sWT) hm hpc (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (add64 (.var 26) (.var 24)) rfl rfl hP))
  refine walkV hp hA (cuts := [65, 113]) (jt := jumpTable code) wL ⟨trivial, trivial, trivial, rfl, trivial⟩
    ⟨?_, ?_, ?_, ?_, trivial⟩
  · intro st1 ⟨_, hc, _⟩
    have := of_decide_eq_true (h8.symm.trans hc.2.1)
    omega
  · intro st1 ⟨_, hc, _⟩
    have := of_decide_eq_true (h8.symm.trans hc.2.2.1)
    omega
  · intro st1 ⟨_, hc, _⟩
    have := of_decide_eq_true (h8.symm.trans hc.2.2.1)
    omega
  · intro st1 ⟨hm, _, hpc⟩
    have hr1 := wleaf hpre hF hA rfl hm (by decide +kernel) hr
    have hsame := fun p hp ↦ rd_leaf (p := p) hpre hF hA rfl rfl hm (by decide +kernel) hp
    have hd := rsp_leaf hA.toAt2 rfl hm (by decide +kernel)
    have hsi : reg st1.data .rsi = g 21 + BitVec.ofNat 64 1 :=
      (hm.regs .rsi (.bin .add .W64 (.var 21) (.lit 1)) (by decide +kernel)).trans (add64 _ _)
    have hbr : RdN S σ0 a b0 m0 (g 21 + BitVec.ofNat 64 1) bs.length := rdN_sub hrd (by omega)
    refine wcall (B := cW) hpre hS hA rfl rfl hm (by decide +kernel) (by decide +kernel) hr hpc (hws σ b bs) hln hcl
      { w := hr1.pre hpre hS hd
        rdi := (hm.regs .rdi (.var 5) (by decide +kernel)).trans ((hA.fixed.regs .rdi).trans hdi)
        len := by
          rw [show reg st1.data .rdx = _ from hm.regs .rdx (.un (.zext .W8) .W32 (.var 20)) (by decide +kernel)]
          exact hz
        bytes := by rw [hsi]; exact bytes_rd hbr hsame (bytes_take ht1)
        rd := by rw [hsi]; exact hr1.rdN hpre hS hd hbr } rfl
      (σs := sW) (res := [(.rax, 30)]) (by decide +kernel) rfl rfl (by decide +kernel) fun d2 σ' b' ht hc hr2 hok ↦
        ⟨hok, ?_⟩
    have hq : (Sym.un (.zext .W8) .W32 (.var 20)).eval (cL.envAt k g st.data) +
        (Sym.bin .add .W64 (.var 21) (.lit 1)).eval (cL.envAt k g st.data) =
          g 21 + BitVec.ofNat 64 (1 + bs.length) := by
      rw [BitVec.eq_of_toNat_eq (y := BitVec.ofNat 64 bs.length) (hz.trans (by rw [BitVec.toNat_ofNat]; omega)),
        add64, BitVec.ofNat_add]
      show BitVec.ofNat 64 bs.length + (g 21 + BitVec.ofNat 64 1) = _
      rw [BitVec.add_comm, BitVec.add_assoc]
    show WP rt S σ0 L a b0 m0 tot ps ps xs ts ((Sym.un (.zext .W8) .W32 (.var 20)).eval (cL.envAt k g st.data) +
      (Sym.bin .add .W64 (.var 21) (.lit 1)).eval (cL.envAt k g st.data)) (g 22) (g 23) d2
    rw [hq]
    exact
      { run := ⟨σ', b', hr2, dn ++ bs, by rw [ht, htx, List.append_assoc], by rw [List.append_assoc]; exact hdn, hc⟩
        vt := hP.vt
        ok := fun p h ↦ hP.ok p (List.mem_cons_of_mem _ h)
        cnt := hP.cnt
        tm := ht2
        trd := rdN_sub hrd (by omega)
        rds := hP.rds
        ar := hP.ar }

/-- The loop's facts past an argument's byte. -/
private theorem WP.argByte {q i v : BitVec 64} {d : MachineData}
    (hP : WP rt S σ0 L a b0 m0 tot (.arg :: ps) (.arg :: ps) xs ts q i v d) :
    WP rt S σ0 L a b0 m0 tot ps (.arg :: ps) xs ts (q + BitVec.ofNat 64 1) i v d :=
  have hrd : RdN S σ0 a b0 m0 q (1 + (fmtTemplate ps).length) := by
    rw [Nat.add_comm]
    exact hP.trd
  { hP with
    tm := bytes_arg hP.tm
    trd := rdN_sub hrd (Nat.le_refl _) }

/-- An argument's tests passed: at its call's cut, the argument's 16 bytes the new region. -/
private theorem argCut (hF : 112 ≤ S) (hpre : WPre rt S σ0 L a b0 m0) {x : FmtArg} {t : List UInt8}
    (hA : AtW k m0 σ0 S a b0 cL (fun g d ↦ (g 20).toNat = (fst (.arg :: ps)).toNat ∧
      WP rt S σ0 L a b0 m0 tot (.arg :: ps) (.arg :: ps) (x :: xs) (t :: ts) (g 21) (g 22) (g 23) d) g st) {st1 : MachineState}
    (hm : Match (cL.envAt k g st.data) wL.S2 st1.data) (hpc : st1.pc = Host.addrOf (k + cG.i)) :
    ∃ g', AtW k m0 σ0 S a b0 cG (fun g d ↦
      (∃ i, g 22 = BitVec.ofNat 64 i ∧ g 25 = reg m0 .rcx + BitVec.ofNat 64 (16 * i)) ∧
        WP rt S σ0 L a b0 m0 tot ps (.arg :: ps) (x :: xs) (t :: ts) (g 21) (g 22) (g 23) d) g' st1 := by
  obtain ⟨-, hP⟩ := hA.p
  obtain ⟨i, h22, har, hard⟩ := hP.ar
  have ho : offS.eval (cL.envAt k g st.data) = BitVec.ofNat 64 (16 * i) := off_eval h22
  have h25 : (Sym.bin .add .W64 (.var 2) offS).eval (cL.envAt k g st.data) =
      reg m0 .rcx + BitVec.ofNat 64 (16 * i) := by
    rw [add64, ho]
    exact congrArg (· + BitVec.ofNat 64 (16 * i)) (hA.fixed.regs .rcx)
  have hq : (Sym.bin .add .W64 (.var 21) (.lit 1)).eval (cL.envAt k g st.data) = g 21 + BitVec.ofNat 64 1 :=
    add64 _ _
  have hR := hP.argByte.leaf hpre hF hA rfl hm (by decide +kernel)
  rw [← hq] at hR
  refine ⟨_, nextRdV (B := cG) hpre.rt hF (fun _ ↦ .inr) hA hm hpc (p := 1) (Nat.le_refl 1) (σs := sG)
    (lim := [(0, 0, 112)]) (by decide +kernel) rfl rfl rfl (fun q hq ↦ ?_) (fun _ h ↦ by cases h) (by decide +kernel) (fun r hr x hx ↦ ?_)
    ⟨⟨i, h22, h25⟩, hR⟩⟩
  · obtain rfl : q = (.bin .add .W64 (.var 2) (.var 24), 1, 0) := List.mem_singleton.mp hq
    rw [Env.base_eq (env := cG.envAt k (gOf sG (cL.envAt k g st.data)) st1.data) (r := 1)
      (b := gOf sG (cL.envAt k g st.data) 25) (n := 16) rfl]
    exact (BitVec.add_zero _).symm
  · rcases r with _ | _ | r
    · omega
    · obtain rfl : ((Sym.bin .add .W64 (.var 2) offS).eval (cL.envAt k g st.data), 16) = x := Option.some.inj hx
      rw [h25]
      have h1 := rdN_sub (o := 0) (j := 16) hard (by rw [List.length_cons]; omega)
      rw [BitVec.add_zero] at h1
      exact rd_own hpre hF (by decide) h1
    · cases hx
/-- **An argument**: its first byte's tests lead to its call's cut. -/
private theorem stepArg {tr : Steps} [TakesV tr]
    (hp : NativeRustcX64.Placed code k) (hF : 112 ≤ S) (hpre : WPre rt S σ0 L a b0 m0) {x : FmtArg}
    {t : List UInt8}
    (hA : AtW k m0 σ0 S a b0 cL (fun g d ↦ (g 20).toNat = (fst (.arg :: ps)).toNat ∧
      WP rt S σ0 L a b0 m0 tot (.arg :: ps) (.arg :: ps) (x :: xs) (t :: ts) (g 21) (g 22) (g 23) d) g st) :
    Eventually tr (fun st' ↦ ∃ g', AtW k m0 σ0 S a b0 cG (fun g d ↦
      (∃ i, g 22 = BitVec.ofNat 64 i ∧ g 25 = reg m0 .rcx + BitVec.ofNat 64 (16 * i)) ∧
        WP rt S σ0 L a b0 m0 tot ps (.arg :: ps) (x :: xs) (t :: ts) (g 21) (g 22) (g 23) d) g' st') st := by
  obtain ⟨h20, hP⟩ := hA.p
  have hn : ((Sym.var 20).eval (cL.envAt k g st.data)).toNat = 192 := h20
  have h8 := tst8 hn (by omega)
  have h1 := cmp80 hn (by omega)
  have h2 := cmpC0 hn (by omega)
  refine walkV hp hA (cuts := [65, 113]) (jt := jumpTable code) wL ⟨trivial, trivial, trivial, rfl, trivial⟩
    ⟨?_, ?_, ?_, ?_, trivial⟩
  · intro st1 ⟨_, hc, _⟩
    exact absurd (h1.symm.trans hc.1) (by decide)
  · intro st1 ⟨_, hc, _⟩
    exact absurd (h2.symm.trans hc.1) (by decide)
  · intro st1 ⟨hm, _, hpc⟩
    refine .done _ (argCut hF hpre hA hm hpc)
  · intro st1 ⟨_, hc, _⟩
    exact absurd (h8.symm.trans hc.1) (by decide)

/-- **An argument's call**: its `Display::fmt` on a `Formatter` on the frame. -/
private theorem stepCall {tr : Steps} [TakesV tr]
    (hp : NativeRustcX64.Placed code k) (hS : Sf + 112 ≤ S) (hW : WPre rt S σ0 L a b0 m0)
    (hdi : reg m0 .rdi = a) (hcst : FmtConstsAt m0.dmem) (hv : RdN S σ0 a b0 m0 (addrOf strWriteVtLabel) 32)
    (hdr : RdN S σ0 a b0 m0 (addrOf fmtDigitsLabel) 200)
    (hds : ∀ σ b x t, ∀ l ∈ FmtArg.fmts x, WSpec tr l rt Sf σ L a b t (DispPre rt Sf σ L a b x t)) {x : FmtArg}
    {t : List UInt8}
    (hA : AtW k m0 σ0 S a b0 cG (fun g d ↦
      (∃ i, g 22 = BitVec.ofNat 64 i ∧ g 25 = reg m0 .rcx + BitVec.ofNat 64 (16 * i)) ∧
        WP rt S σ0 L a b0 m0 tot ps (.arg :: ps) (x :: xs) (t :: ts) (g 21) (g 22) (g 23) d) g st) :
    Eventually tr (fun st' ↦
      (∃ g', AtW k m0 σ0 S a b0 cT (fun g d ↦ WP rt S σ0 L a b0 m0 tot ps ps xs ts (g 21) (g 22) (g 23) d) g' st') ∨
        WStop b0 (b0.text.length + tot.length) st') st := by
  have hF : 112 ≤ S := by omega
  obtain ⟨-, hP⟩ := hA.p
  obtain ⟨i, h22, har, hard⟩ := hP.ar
  obtain ⟨σ, b, hr, dn, htx, hdn, hcl⟩ := hP.run
  have hln : b.text.length + t.length ≤ b0.text.length + tot.length := by
    have h : dn ++ (t ++ fmtText ps ts) = tot := hdn
    rw [htx, ← h]
    simp only [List.length_append]
    omega
  -- after the call, the next piece
  suffices h : Eventually tr (fun st2 ↦ (∃ g', AtW k m0 σ0 S a b0 cR (fun g d ↦ (g 30).setWidth 8 = 0#8 ∧
      WP rt S σ0 L a b0 m0 tot ps ps xs ts (g 21) (g 22 + 1#64) (g 23) d) g' st2) ∨ WStop b0 (b0.text.length + tot.length) st2) st by
    refine Eventually.bindR h fun st h ↦ ?_
    rcases h with ⟨g, hA⟩ | h
    swap
    · exact .done _ (.inr h)
    obtain ⟨hal, hP⟩ := hA.p
    refine walkV hp hA (cuts := [25, 148]) (jt := jumpTable code) wR ⟨trivial, trivial, trivial⟩ ⟨?_, ?_, trivial⟩
    · intro st1 ⟨_, hc, _⟩
      exact absurd ((okTst (env := cR.envAt k g st.data) (x := .var 30) hal).symm.trans hc.1) (by decide)
    · intro st1 ⟨hm, _, hpc⟩
      exact .done _ (.inl (toT hW hF hA rfl (σs := sR) hm hpc (by decide +kernel) (by decide +kernel)
        (by decide +kernel) rfl (add64 (.var 22) (.lit 1)) rfl hP))
  -- the argument
  have hbase : (cG.envAt k g st.data).base 1 = reg m0 .rcx + BitVec.ofNat 64 (16 * i) := by
    obtain ⟨j, hj, h25⟩ := hA.p.1
    have e : (cG.envAt k g st.data).base 1 = g 25 := Env.base_eq (n := 16) rfl
    have hij : BitVec.ofNat 64 (16 * j) = BitVec.ofNat 64 (16 * i) := by
      have h := congrArg BitVec.toNat (hj.symm.trans h22)
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at h ⊢
      omega
    rw [e, h25, hij]
  obtain ⟨hval, ⟨l, hl, hfn⟩, htext, har'⟩ := har
  have hsame0 := fun p hp ↦ rd_leaf (p := p) hW hF hA rfl rfl hA.m rfl hp
  have hrd16 : RdN S σ0 a b0 m0 (reg m0 .rcx + BitVec.ofNat 64 (16 * i)) 16 := by
    have h1 := rdN_sub (o := 0) (j := 16) hard (by rw [List.length_cons]; omega)
    rwa [BitVec.add_zero] at h1
  have l0 : (cG.envAt k g st.data).load 1 0 8 = BitVec.ofNat 64 x.val := load_wordAt (by
    rw [hbase, BitVec.add_zero]
    exact hval.of_agree fun j hj ↦ hsame0 _ (hrd16.2 j (by omega)))
  have l8 : (cG.envAt k g st.data).load 1 8 8 = addrOf l := by
    rw [load_wordAt (v := (addrOf l).toNat) (by rw [hbase]; exact word_rd (o := 8) hrd16 (by omega) hsame0 hfn),
      BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hrx : ∀ r ∈ x.reads, RdN S σ0 a b0 m0 r.1 r.2 := fun r hr ↦
    hP.rds r (List.mem_flatMap.mpr ⟨x, List.mem_cons_self, hr⟩)
  refine walkV hp hA (cuts := []) (jt := jumpTable code) wG ⟨rfl, trivial⟩ ⟨?_, trivial⟩
  intro st1 ⟨hm, _, hpc⟩
  have hr1 := wleaf hW hF hA rfl hm (by decide +kernel) hr
  have hsame := fun p hp ↦ rd_leaf (p := p) hW hF hA rfl rfl hm (by decide +kernel) hp
  have hd := rsp_leaf hA.toAt2 rfl hm (by decide +kernel)
  have hpc' : Stop.Ok (cG.envAt k g st.data) k st1 (.call l 120) := by
    refine ⟨hpc.1.trans ?_, hpc.2⟩
    show Int64.ofBitVec ((cG.envAt k g st.data).load 1 8 8) = _
    rw [l8]
    rfl
  -- the `Formatter`
  have hb0 : (cG.envAt k g st.data).regions[0]? = some (rspOf m0 - BitVec.ofNat 64 112, 120) := reg0 hA.toAt2 rfl
  have hsi : reg st1.data .rsi = rspOf m0 - BitVec.ofNat 64 112 + BitVec.ofNat 64 24 :=
    (hm.regs .rsi (.ptr 0 24) (by decide +kernel)).trans (ptr0 hA.toAt2 rfl 24)
  have w24 := wordAt_at hm hb0 (off := 24) (v := .var 5) (by decide) (by decide +kernel)
  have w32 := wordAt_at hm hb0 (off := 32) (v := .var 23) (by decide) (by decide +kernel)
  have w40 : WordAt st1.data.dmem (rspOf m0 - BitVec.ofNat 64 112 + BitVec.ofNat 64 40) 8 1610612768 := by
    refine wordAt_of_bytes (x := 1610612768#64) fun j hj ↦ ?_
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, hm.mem 0 _ _ hb0 (40 + j) (by omega)]
    have hnw : findWrite 0 (40 + j) wG.S0.mem = none := by
      revert j
      decide +kernel
    unfold memByte
    rw [hnw]
    have hk := hA.m.known ⟨0, 40, 8, .lit 1610612768⟩ (by decide +kernel) j hj
    rw [Env.base_eq hb0] at hk
    exact hk
  have hfr : RdN Sf σ a b st1.data (rspOf m0 - BitVec.ofNat 64 112 + BitVec.ofNat 64 24) 24 := by
    refine ⟨?_, fun j hj ↦ ?_⟩
    · have h1 := frame_toNat hW.rt.1 hF (i := 24) (by omega)
      have h2 := hW.rt.1.1
      have h3 := hW.rt.1.2.1
      unfold NoWrap
      rw [h1]
      omega
    · rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hr1.rd_frame hW hS hd (by omega) (by omega)
  have hF1 : FCtx rt Sf σ L a b (reg st1.data .rsi) st1.data :=
    { w := hr1.pre hW hS hd
      f0 := by
        rw [hsi]
        have h : (Sym.var 5).eval (cG.envAt k g st.data) = a := (hA.fixed.regs .rdi).trans hdi
        rw [h] at w24
        exact w24
      f8 := by
        rw [hsi, BitVec.add_assoc]
        have h : (Sym.var 23).eval (cG.envAt k g st.data) = addrOf strWriteVtLabel := hP.vt
        rw [h] at w32
        exact w32
      f16 := by
        rw [hsi, BitVec.add_assoc]
        exact w40
      frd := by rw [hsi]; exact hfr
      cst := consts_rd hv hdr hsame hcst
      vrd := hr1.rdN hW hS hd hv
      drd := hr1.rdN hW hS hd hdr }
  refine wcall (B := cR) hW hS hA rfl rfl hm (by decide +kernel) (by decide +kernel) hr hpc' (hds σ b x t l hl) hln hcl
    { c := hF1
      rdi := (hm.regs .rdi (.load 1 0 8) (by decide +kernel)).trans l0
      txt := text_rd hrx hsame htext
      rd := fun r h ↦ hr1.rdN hW hS hd (hrx r h) } rfl
    (σs := []) (res := [(.rax, 30)]) (by decide +kernel) rfl rfl (by decide +kernel) fun d2 σ' b' ht hc hr2 hok ↦
      ⟨hok, ?_⟩
  exact
    { run := ⟨σ', b', hr2, dn ++ t, by rw [ht, htx, List.append_assoc], by rw [List.append_assoc]; exact hdn, hc⟩
      vt := hP.vt
      ok := fun p h ↦ hP.ok p (List.mem_cons_of_mem _ h)
      cnt := by
        have h : fmtArgCount ps + 1 = (x :: xs).length := hP.cnt
        rw [List.length_cons] at h
        omega
      tm := hP.tm
      trd := hP.trd
      rds := fun r h ↦ hP.rds r (by rw [List.flatMap_cons]; exact List.mem_append_right _ h)
      ar := by
        have e : reg m0 .rcx + BitVec.ofNat 64 (16 * (i + 1)) =
            reg m0 .rcx + BitVec.ofNat 64 (16 * i) + BitVec.ofNat 64 16 := by
          rw [Nat.mul_add, BitVec.ofNat_add, BitVec.add_assoc]
        refine ⟨i + 1, ?_, ?_, ?_⟩
        · show g 22 + 1#64 = _
          rw [h22, BitVec.ofNat_add]
        · rw [e]
          exact har'
        · rw [e]
          exact rdN_sub hard (by rw [List.length_cons]; omega) }

/-- **From a piece's first byte to the next piece.** -/
private theorem stepL {tr : Steps} [TakesV tr]
    (hp : NativeRustcX64.Placed code k) (hS : Sf + 112 ≤ S) (hW : WPre rt S σ0 L a b0 m0)
    (hdi : reg m0 .rdi = a) (hcst : FmtConstsAt m0.dmem) (hv : RdN S σ0 a b0 m0 (addrOf strWriteVtLabel) 32)
    (hdr : RdN S σ0 a b0 m0 (addrOf fmtDigitsLabel) 200)
    (hws : ∀ σ b bs, WSpec tr writeStrLabel rt Sf σ L a b bs (WStrPre rt Sf σ L a b bs))
    (hds : ∀ σ b x t, ∀ l ∈ FmtArg.fmts x, WSpec tr l rt Sf σ L a b t (DispPre rt Sf σ L a b x t)) {p : FmtPiece}
    (hA : AtW k m0 σ0 S a b0 cL (fun g d ↦ (g 20).toNat = (fst (p :: ps)).toNat ∧
      WP rt S σ0 L a b0 m0 tot (p :: ps) (p :: ps) xs ts (g 21) (g 22) (g 23) d) g st) :
    Eventually tr (fun st' ↦
      (∃ xs ts g', AtW k m0 σ0 S a b0 cT (fun g d ↦ WP rt S σ0 L a b0 m0 tot ps ps xs ts (g 21) (g 22) (g 23) d) g'
        st') ∨ WStop b0 (b0.text.length + tot.length) st') st := by
  cases p with
  | lit bs =>
    exact Eventually.monoR (stepLit hp hS hW hdi hws hA) fun _ h ↦ h.imp_left fun h ↦ ⟨_, _, h⟩
  | arg =>
    obtain ⟨-, hP⟩ := hA.p
    obtain ⟨i, -, har, -⟩ := hP.ar
    rcases xs with _ | ⟨x, xs⟩
    · exact absurd hP.cnt (Nat.succ_ne_zero _)
    rcases ts with _ | ⟨t, ts⟩
    · exact har.elim
    exact Eventually.bindR (stepArg hp (by omega) hW hA) fun _ ⟨_, h⟩ ↦
      Eventually.monoR (stepCall hp hS hW hdi hcst hv hdr hds h) fun _ h ↦ h.imp_left fun h ↦ ⟨_, _, h⟩

/-- **From a piece to the return**, by induction on the pieces. -/
private theorem fromT {tr : Steps} [TakesV tr]
    (hp : NativeRustcX64.Placed code k) (hS : Sf + 112 ≤ S) (hW : WPre rt S σ0 L a b0 m0)
    (hdi : reg m0 .rdi = a) (hcst : FmtConstsAt m0.dmem) (hv : RdN S σ0 a b0 m0 (addrOf strWriteVtLabel) 32)
    (hdr : RdN S σ0 a b0 m0 (addrOf fmtDigitsLabel) 200)
    (hws : ∀ σ b bs, WSpec tr writeStrLabel rt Sf σ L a b bs (WStrPre rt Sf σ L a b bs))
    (hds : ∀ σ b x t, ∀ l ∈ FmtArg.fmts x, WSpec tr l rt Sf σ L a b t (DispPre rt Sf σ L a b x t))
    (ps : List FmtPiece) :
    ∀ {xs : List FmtArg} {ts : List (List UInt8)} {g : Nat → BitVec 64} {st : MachineState},
      AtW k m0 σ0 S a b0 cT (fun g d ↦ WP rt S σ0 L a b0 m0 tot ps ps xs ts (g 21) (g 22) (g 23) d) g st →
      Eventually tr (fun st' ↦ (st'.pc = retOf m0 ∧ rspOf st'.data = rspOf m0 + 8#64 ∧
        WPost rt S σ0 L a b0 tot m0 st'.data ∧ OkRet st'.data) ∨ WStop b0 (b0.text.length + tot.length) st') st := by
  induction ps with
  | nil =>
    intro xs ts g st hA
    refine Eventually.bindR (stepT hp hW (by omega) hA) fun _ h ↦ ?_
    rcases h with ⟨-, _, h⟩ | ⟨h, -⟩
    · exact Eventually.monoR (stepD hp hW (by omega) h) fun _ ↦ .inl
    · exact absurd rfl h
  | cons p ps ih =>
    intro xs ts g st hA
    refine Eventually.bindR (stepT hp hW (by omega) hA) fun _ h ↦ ?_
    rcases h with ⟨h, -⟩ | ⟨-, _, h⟩
    · cases h
    · refine Eventually.bindR (stepL hp hS hW hdi hcst hv hdr hws hds h) fun _ h ↦ ?_
      rcases h with ⟨_, _, _, h⟩ | h
      · exact ih h
      · exact .done _ (.inr h)

/-- **`core::fmt::write` meets its contract**, given `write_str`'s and the arguments' `Display::fmt`s'. -/
theorem write_spec {tr : Steps} [TakesV tr]
    (hp : NativeRustcX64.Placed code k) (hS : Sf + 112 ≤ S)
    (hws : ∀ σ b bs, WSpec tr writeStrLabel rt Sf σ L a b bs (WStrPre rt Sf σ L a b bs))
    (hds : ∀ σ b x t, ∀ l ∈ FmtArg.fmts x, WSpec tr l rt Sf σ L a b t (DispPre rt Sf σ L a b x t)) :
    WSpec tr writeSym rt S σ0 L a b0 (fmtText ps ts) (WritePre rt S σ0 L a b0 ps xs ts) := by
  intro m0 hpre
  have hF : 112 ≤ S := by omega
  have hW := hpre.w
  rw [show Kraken.label! writeSym = Host.addrOf k from hp.label (j := 0) rfl]
  have hrs := entry_regs (m0 := m0) (F := 112) (rest := [(3, 1), (4, 32)]) (labs := [])
    (lw := [⟨2, 24, 8, .label writeStrLabel⟩]) (ret := 0) (ro := [1, 2]) (by decide)
  have hb1 : (cE.envAt k (entryG m0 112 []) m0).base 1 = reg m0 .rdx := base_of (r := 0) hrs (x := (reg m0 .rdx, 1)) rfl
  have hb2 : (cE.envAt k (entryG m0 112 []) m0).base 2 = reg m0 .rsi :=
    base_of (r := 1) hrs (x := (reg m0 .rsi, 32)) rfl
  have hA : AtW k m0 σ0 S a b0 cE (fun _ d ↦ d.df = false) (entryG m0 112 []) ⟨m0, Host.addrOf k⟩ := by
    refine entryV (rest := [(3, 1), (4, 32)]) (labs := []) (lw := [⟨2, 24, 8, .label writeStrLabel⟩]) (ret := 0)
      (ro := [1, 2]) (rs0 := [(reg m0 .rdx, 1), (reg m0 .rsi, 32)]) hW.rt hF hW.off hW.stk hrs ?_ ?_ ?_ ?_ hW.df
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · obtain ⟨l, hl⟩ := fst_eq ps
        have hr := hpre.trd
        rw [hl] at hr
        have h1 := rdN_sub (o := 0) (j := 1) hr (by rw [List.length_cons]; omega)
        rw [BitVec.add_zero] at h1
        exact rd_own hW hF (by decide) h1
      · rw [hpre.rsi]
        exact rd_own hW hF (by decide) hpre.vrd
    · intro r r' x x' hro _ h _
      have h1 : r < 2 := (List.getElem?_eq_some_iff.mp h).1
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hro
      omega
    · intro r x hro h
      have h1 : r < 2 := (List.getElem?_eq_some_iff.mp h).1
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hro
      omega
    · intro w hwm i hi
      rw [List.mem_singleton] at hwm
      subst hwm
      show m0.dmem.get? ((cE.envAt k (entryG m0 112 []) m0).base 2 + BitVec.ofNat 64 (24 + i)) = _
      rw [hb2, hpre.rsi, BitVec.ofNat_add, ← BitVec.add_assoc]
      exact word_byte hpre.cst.2 hi
  have hb := first_byte hW hF hA rfl rfl hb1 hpre.tm hpre.trd
  have ht := tst0 hb (fst ps).toNat_lt
  have hP : ∀ {d : MachineData}, Run rt σ0 L a b0 m0 σ0 b0 d → WP rt S σ0 L a b0 m0 (fmtText ps ts) ps ps xs ts
      (reg m0 .rdx) 0#64 (addrOf strWriteVtLabel) d := fun hr ↦
    { run := ⟨σ0, b0, hr, [], (List.append_nil _).symm, rfl, Nat.le_max_left _ _⟩
      vt := rfl
      ok := hpre.ok
      cnt := hpre.cnt
      tm := hpre.tm
      trd := hpre.trd
      rds := hpre.rds
      ar := ⟨0, rfl, by rw [Nat.mul_zero, BitVec.add_zero]; exact hpre.ar,
        by rw [Nat.mul_zero, BitVec.add_zero]; exact hpre.ard⟩ }
  have e1 : (Sym.ptr 1 0).eval (cE.envAt k (entryG m0 112 []) m0) = reg m0 .rdx := by
    show (cE.envAt k (entryG m0 112 []) m0).base 1 + BitVec.ofInt 64 0 = _
    rw [hb1]
    exact BitVec.add_zero _
  have e2 : (Sym.ptr 2 0).eval (cE.envAt k (entryG m0 112 []) m0) = addrOf strWriteVtLabel := by
    show (cE.envAt k (entryG m0 112 []) m0).base 2 + BitVec.ofInt 64 0 = _
    rw [hb2, hpre.rsi]
    exact BitVec.add_zero _
  refine walkV hp hA (cuts := [30, 145]) (jt := jumpTable code) wE ⟨trivial, trivial, trivial, trivial⟩
    ⟨?_, ?_, ?_, trivial⟩
  · -- an odd RCX: one string, not a list of arguments
    intro st1 ⟨_, hc, _⟩
    have hx : ((Sym.var 2).eval (cE.envAt k (entryG m0 112 []) m0)).toNat % 2 = 0 := by
      rw [show (Sym.var 2).eval (cE.envAt k (entryG m0 112 []) m0) = reg m0 .rcx from hA.fixed.regs .rcx]
      exact hpre.even
    exact absurd ((evenTst hx).symm.trans hc.1) (by decide)
  · intro st1 ⟨hm, hc, hpc⟩
    have hnil := (fst_zero hpre.ok).mp (of_decide_eq_true (ht.symm.trans hc.1))
    subst hnil
    refine Eventually.monoR (stepD hp hW hF (xs := xs) (ts := ts) (tot := fmtText [] ts) (g := _)
      (nextV (B := cD) hA hm hpc (σs := sE) (lim := [(0, 0, 112)]) (by decide +kernel) rfl rfl (by decide +kernel) ?_))
      fun _ ↦ .inl
    show WP rt S σ0 L a b0 m0 (fmtText [] ts) [] [] xs ts ((Sym.ptr 1 0).eval (cE.envAt k (entryG m0 112 []) m0)) 0#64
      ((Sym.ptr 2 0).eval (cE.envAt k (entryG m0 112 []) m0)) st1.data
    rw [e1, e2]
    exact hP (wleaf hW hF hA rfl hm (by decide +kernel) hW.run)
  · intro st1 ⟨hm, hc, hpc⟩
    have hne : ps ≠ [] := fun h ↦ of_decide_eq_false (ht.symm.trans hc.1) ((fst_zero hpre.ok).mpr h)
    obtain ⟨p, ps', rfl⟩ := List.exists_cons_of_ne_nil hne
    refine Eventually.bindR (stepL hp hS hW hpre.rdi hpre.cst hpre.vrd hpre.drd hws hds (p := p) (ps := ps') (xs := xs)
      (ts := ts) (tot := fmtText (p :: ps') ts) (g := _) (nextV (B := cL) hA hm hpc (σs := sE) (lim := [(0, 0, 112)])
        (by decide +kernel) rfl rfl (by decide +kernel) ⟨hb, ?_⟩)) fun _ h ↦ ?_
    · show WP rt S σ0 L a b0 m0 (fmtText (p :: ps') ts) (p :: ps') (p :: ps') xs ts
        ((Sym.ptr 1 0).eval (cE.envAt k (entryG m0 112 []) m0)) 0#64
        ((Sym.ptr 2 0).eval (cE.envAt k (entryG m0 112 []) m0)) st1.data
      rw [e1, e2]
      exact hP (wleaf hW hF hA rfl hm (by decide +kernel) hW.run)
    · rcases h with ⟨_, _, _, h⟩ | h
      · exact fromT hp hS hW hpre.rdi hpre.cst hpre.vrd hpre.drd hws hds ps' h
      · exact .done _ (.inr h)

end

end

#guard_axioms write_spec

end ProverAsm.Runtime.X64.Fmt.Write
