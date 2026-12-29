module

public import ProverAsm.Runtime.X64.Fmt.InnerCode
public meta import ProverAsm.Runtime.X64.Fmt.InnerCode
public meta import Bridge.ProverX64V3Clmul.Code.Runtime.FormatInner
public import ProverAsm.Runtime.X64.Fmt.Write
import ProverAsm.Runtime.Word
import ProverAsm.Heavy
import Elf.X64.Sym.Cfg.RtPost

/-!
# `alloc::fmt::format::format_inner` returns a new `String` of the template's text

The proof of `InnerCode`'s cuts: `inner_spec`, given `core::fmt::write`'s contract and `malloc`'s. The scan of the
template only reads; its sum becomes the capacity, whatever it is. The `String` that `write` fills is on the frame, its
buffer `malloc`'s block or none.
-/

namespace ProverAsm.Runtime.X64.Fmt.Inner

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Runtime.FormatInner
open ProverAsm.Runtime (word_of_wordAt)
open ProverAsm.Runtime.X64.Reserve (wordAt_at)
open ProverAsm.Runtime.X64.FinishGrow (cZero cZero_spec)
open ProverAsm.Runtime.X64.Fmt.Disp
open ProverAsm.Runtime.X64.Fmt.Write
open ProverAsm.Bus.X64.LayoutTables (rsp_sub rtPre_callee_stack rtPre_callee_scratch)

set_option Elab.async false

@[expose] public section

/-! ## The walks from the cuts -/

sym_walk wE := run code (jumpTable code) [33, 78, 88] cE.i cE.S

sym_walk wN := run code (jumpTable code) [33, 68] cN.i cN.S

sym_walk wB := run code (jumpTable code) [29, 45] cB.i cB.S

sym_walk wO := run code (jumpTable code) [29] cO.i cO.S

sym_walk wZ := run code (jumpTable code) [78] cZ.i cZ.S

sym_walk wM := run code (jumpTable code) [88] cM.i cM.S

sym_walk wA := run code (jumpTable code) [91] cA.i cA.S

sym_walk wK := run code (jumpTable code) [91] cK.i cK.S

sym_walk wW := run code (jumpTable code) [] cW.i cW.S

sym_walk wC := run code (jumpTable code) [113] cC.i cC.S

/-! ## The edges' ghosts -/

/-- A register of a walk's state. -/
def rg (S : SState) (r : Reg64) : Sym := (S.reg r).getD (.lit 0)

def sE : List (Nat × Sym) :=
  [(20, .lit 0), (21, .ptr 2 0), (22, .lit 0), (23, .un (.zext .W8) .W32 (.load 2 0 1)), (29, .ptr 2 0)]
def sNZ : List (Nat × Sym) := [(21, .ptr 3 0)]
def sNB : List (Nat × Sym) := [(21, .ptr 3 0), (23, .un (.zext .W8) .W32 (.load 3 0 1))]
def sB : List (Nat × Sym) := [(20, rg wB.S0 .rax), (21, rg wB.S0 .rcx), (22, rg wB.S0 .r12)]
def sO : List (Nat × Sym) := [(20, rg wO.S0 .rax), (21, rg wO.S0 .rcx), (22, rg wO.S0 .r12)]
def sBO : List (Nat × Sym) := [(21, .bin .add .W64 (.var 21) (.lit 1))]
def sZ : List (Nat × Sym) := [(22, .bin .add .W64 (.var 22) (.var 22))]
def s0 : List (Nat × Sym) := [(22, .lit 0)]
def sK : List (Nat × Sym) := [(22, .lit 0), (24, .lit 1)]

/-- A condition on the ghost `j` alone, and its value. -/
def onlyB (j : Nat) : SBool → Bool
  | .not b => onlyB j b
  | .cmp _ _ a b => only j a && only j b
  | _ => false

@[inherit_doc onlyB]
def evB (v : BitVec 64) : SBool → Bool
  | .not b => !evB v b
  | .cmp op w a b => op.apply w (ev v a) (ev v b)
  | _ => false

/-- No buffer. -/
def e0 : SBuf := ⟨0, 0, []⟩

/-- **The scan's facts**: the runtime as at the entry, the template in ghost 29. -/
structure Sc [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (g : Nat → BitVec 64)
    (d : MachineData) : Prop where
  df : d.df = false
  rt : RtIn rt σ0 m0 (fun _ ↦ False) σ0 d.dmem
  hole : HoleKept m0 d
  tpl : g 29 = reg m0 .rsi

/-- The pieces `ps` of the template at `q`, `v` the sum of the literals before them: no sum's double is negative as a
signed number (`M`, the template's length). -/
structure Tl [Kraken.Labels] [View] (S : Nat) (σ0 : RtState) (m0 : MachineData) (M : Nat) (ps : List FmtPiece) (q v : BitVec 64) : Prop where
  ok : ∀ p ∈ ps, p.ok = true
  tm : BytesAt m0.dmem q (fmtTemplate ps)
  rd : RdN S σ0 (reg m0 .rdi) e0 m0 q (fmtTemplate ps).length
  sum : v.toNat + (fmtTemplate ps).length ≤ M
  lim : M < 2 ^ 62

/-- **What `format_inner` may use** at its entry `m0`: its stack, the result, what the runtime owns or takes, and the
bytes `rs` that it reads, in the view. -/
structure FmtUse [Kraken.Labels] [View] (S : Nat) (σ0 : RtState) (m0 : MachineData) (rs : List (BitVec 64 × Nat)) :
    Prop where
  stk : ∀ p, scratchRet m0 S p → View.stk p
  out : ∀ p, InRange (reg m0 .rdi) 24 p → View.wr p
  fr : ∀ p, σ0.own p ∨ Unm m0 p → View.fr p
  rd : ∀ r ∈ rs, ∀ i < r.2, View.rd (r.1 + BitVec.ofNat 64 i)

/-- **The buffer `b`** in `d`, the runtime at `σ`: its text, its block the only new live one, of the runtime's memory at
the entry or of what was not data memory then. -/
structure Bf [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (σ : RtState) (b : SBuf)
    (d : MachineData) : Prop where
  df : d.df = false
  rt : RtIn rt σ0 m0 (fun _ ↦ False) σ d.dmem
  hole : HoleKept m0 d
  live : σ.live = b.blk ++ σ0.live
  buf : ∀ p, b.In p → σ0.own p ∨ Unm m0 p
  le : b.text.length ≤ b.cap
  lt : b.cap < 2 ^ 63
  ne : b.ptr ≠ 0
  bytes : BytesAt d.dmem b.ptr b.text

end

section
variable [Kraken.Labels] {env : Env} {j : Nat} {v : BitVec 64}

private theorem ev_eq (hv : env.vars j = v) : ∀ {s : Sym}, only j s = true → s.eval env = ev v s
  | .lit _, _ => rfl
  | .var i, h => by
    have h' : i = j := by simpa [only] using h
    subst h'
    exact hv
  | .bin op w a b, h => by
    simp only [only, Bool.and_eq_true] at h
    show op.apply w (a.eval env) (b.eval env) = op.apply w (ev v a) (ev v b)
    rw [ev_eq hv h.1, ev_eq hv h.2]
  | .un op w a, h => by
    show op.apply w (a.eval env) = op.apply w (ev v a)
    rw [ev_eq hv (s := a) h]
  | .reg _, h => by cases h
  | .label _, h => by cases h
  | .ptr _ _, h => by cases h
  | .load _ _ _, h => by cases h
  | .loadx _ _ _ _, h => by cases h
  | .retAddr, h => by cases h
  | .tern _ _ _ _ _, h => by cases h
  | .ite _ _ _, h => by cases h
  | .vreg _ _, h => by cases h

private theorem evB_eq (hv : env.vars j = v) : ∀ {c : SBool}, onlyB j c = true → c.eval env = evB v c
  | .not b, h => by
    show (!b.eval env) = !evB v b
    rw [evB_eq hv (c := b) h]
  | .cmp op w a b, h => by
    simp only [onlyB, Bool.and_eq_true] at h
    show op.apply w (a.eval env) (b.eval env) = op.apply w (ev v a) (ev v b)
    rw [ev_eq hv h.1, ev_eq hv h.2]
  | .lit _, h => by cases h
  | .and _ _, h => by cases h
  | .or _ _, h => by cases h
  | .beq _ _, h => by cases h
  | .ite _ _ _, h => by cases h
  | .msb _ _, h => by cases h
  | .flagCF, h => by cases h
  | .flagZF, h => by cases h
  | .flagSF, h => by cases h
  | .flagOF, h => by cases h

private theorem sumOf_eq {i : Nat} (hv : env.vars j = v) : ∀ {s : Sym} {n : BitVec 64}, sumOf i j v s = some n →
    s.eval env = env.vars i + n := by
  intro s
  fun_induction sumOf i j v s with
  | case1 =>
    intro n h
    obtain rfl := Option.some.inj h
    exact (BitVec.add_zero _).symm
  | case2 =>
    intro n h
    cases h
  | case3 a b ha ih =>
    intro n h
    obtain ⟨n', h', rfl⟩ := Option.map_eq_some_iff.mp h
    rw [add64, ih h', ev_eq hv ha, BitVec.add_comm, BitVec.add_assoc]
  | case4 a b _ hb ih =>
    intro n h
    obtain ⟨n', h', rfl⟩ := Option.map_eq_some_iff.mp h
    rw [add64, ih h', ev_eq hv hb, BitVec.add_assoc]
  | case5 =>
    intro n h
    cases h
  | case6 =>
    intro n h
    cases h

end

/-! ## The bytes read -/

section
variable [Kraken.Labels] [View] {rt : Runtime} {S Sf : Nat} {σ0 σ : RtState} {m0 d1 : MachineData} {b : SBuf}
  {a : BitVec 64}

/-- A byte read is none that a callee may change. -/
private theorem rd_out (hs : StackOk m0 S) (hF : 80 ≤ S) {p : BitVec 64} (hp : Rd S σ0 (reg m0 .rdi) e0 m0 p) :
    ¬Out σ0 S 80 (fun _ ↦ False) m0 p := fun h ↦
  hp.not_out hs hF (h.imp_right fun h ↦ h.imp_right fun h ↦ h.imp_left False.elim)

/-- A byte read is one that `write` may read. -/
private theorem rd_to (hpre : RtPre rt S σ0 m0) (hSf : Sf + 80 ≤ S) (hd : rspOf d1 = rspOf m0 - BitVec.ofNat 64 80)
    (hk : KeptRel (rtRel (Rl σ0 fun _ ↦ False)) m0.dmem d1.dmem) (hown : ∀ p, σ.own p → σ0.own p ∨ Unm m0 p ∨ False)
    (hbuf : ∀ p, b.In p → σ0.own p ∨ Unm m0 p) (hhd : ∀ p, InRange a 24 p → scratchRet m0 S p) {p : BitVec 64}
    (hp : Rd S σ0 (reg m0 .rdi) e0 m0 p) : Rd Sf σ a b d1 p := by
  obtain ⟨h1, h2, h3, -, h5⟩ := hp
  have hold : ¬(σ0.own p ∨ Unm m0 p) := fun h ↦ by
    rcases h with h | h
    · exact h2 h
    · unfold Unm at h
      rw [Option.isNone_iff_eq_none.mp h] at h1
      cases h1
  exact ⟨hk.getRt (fun h ↦ hold (.inl (h.resolve_right id))) h1, fun h ↦ hold ((hown p h).imp_right fun h ↦ h.resolve_right not_false),
    fun h ↦ h3 (rtPre_callee_stack hpre hSf hd h).1, fun h ↦ h.elim (fun h ↦ h3 (hhd p h)) fun h ↦ hold (hbuf p h), h5⟩

/-- The arguments where the bytes read are as at the entry. -/
private theorem args_rd {b0 : SBuf} (hs : ∀ p, Rd S σ0 a b0 m0 p → d1.dmem.get? p = m0.dmem.get? p) :
    ∀ {xs : List FmtArg} {ts : List (List UInt8)} {q : BitVec 64}, RdN S σ0 a b0 m0 q (16 * xs.length) →
      (∀ r ∈ xs.flatMap FmtArg.reads, RdN S σ0 a b0 m0 r.1 r.2) → FmtArgsAt m0.dmem q xs ts →
        FmtArgsAt d1.dmem q xs ts
  | [], [], _, _, _, _ => trivial
  | [], _ :: _, _, _, _, h => h.elim
  | _ :: _, [], _, _, _, h => h.elim
  | x :: xs, t :: ts, q, hq, hr, ⟨h0, ⟨l, hl, h8⟩, ht, h⟩ => by
    rw [List.length_cons] at hq
    refine ⟨h0.of_agree fun i hi ↦ hs _ (hq.2 i (by omega)), ⟨l, hl, word_rd (o := 8) hq (by omega) hs h8⟩,
      text_rd (fun r h ↦ hr r (by rw [List.flatMap_cons]; exact List.mem_append_left _ h)) hs ht,
      args_rd hs (rdN_sub (o := 16) hq (by omega))
        (fun r h ↦ hr r (by rw [List.flatMap_cons]; exact List.mem_append_right _ h)) h⟩

end

/-! ## The walks -/

section
variable [Host] [View] {k S Sf : Nat} {rt : Runtime} {σ0 : RtState} {m0 : MachineData} {g : Nat → BitVec 64}
  {st st1 : MachineState} {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {Sy : SState}
  {ps : List FmtPiece} {xs : List FmtArg} {ts : List (List UInt8)} {M n : Nat}

/-- A cut of the function reached, `P` there. -/
private abbrev AtI (k : Nat) (m0 : MachineData) (σ0 : RtState) (S : Nat) (A : Cut2)
    (P : (Nat → BitVec 64) → MachineData → Prop) (g : Nat → BitVec 64) (st : MachineState) : Prop :=
  AtF k m0 80 (Out σ0 S 80 (fun _ ↦ False) m0) NoH A P g st (rtRel (Rl σ0 (fun _ ↦ False)))

/-- A byte read is as at the entry, after a walk that wrote on the frame. -/
private theorem same1 (hrt : RtPre rt S σ0 m0) (hF : 80 ≤ S) (hA : AtI k m0 σ0 S A P g st)
    (h0 : A.rs[0]? = some (17, 88)) (hd : A.dirty.all (fun q ↦ q.1 == 0 && decide (q.2.2 ≤ 80)) = true)
    (hm : Match (A.envAt k g st.data) Sy st1.data) (hw : writesWithin Sy [(0, 0, 80)] = true) {p : BitVec 64}
    (hp : Rd S σ0 (reg m0 .rdi) e0 m0 p) : st1.data.dmem.get? p = m0.dmem.get? p := by
  have hfr : ∀ lim : List (Nat × Nat × Nat), (∀ q ∈ lim, q.1 = 0 ∧ q.2.2 ≤ 80) →
      ¬InLim (A.envAt k g st.data) lim p := by
    rintro lim hl ⟨q, hq, q0, n, hb, hlo, hhi⟩
    obtain ⟨hz, hle⟩ := hl q hq
    rw [hz, reg0 hA.toAt2 h0, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    have h5 := hrt.1.1
    have h6 := rsp_sub (x := rspOf m0) (n := 80) (by omega)
    exact hp.2.2.1 ((scratchRet_iff hrt.1).mpr (by omega))
  rw [hm.sameOutside_within hA.wf hw p (hfr _ fun q hq ↦ by
    rw [List.mem_singleton] at hq
    subst hq
    exact ⟨rfl, Nat.le_refl _⟩)]
  refine hA.frame p fun hf ↦ ?_
  rcases hf with hf | hf | hf | hf
  · exact hfr _ (fun q hq ↦ by simpa using List.all_eq_true.mp hd q hq) hf
  · exact hf
  · exact rd_out hrt.1 hF hp hf
  · exact rd_out hrt.1 hF hp (.inr (.inr (.inr hf)))

/-- The scan's facts after a walk. -/
private theorem Sc.leaf (hrt : RtPre rt S σ0 m0) (hF : 80 ≤ S) (hA : AtI k m0 σ0 S A P g st)
    (h0 : A.rs[0]? = some (17, 88)) (hb : A.born = []) (hm : Match (A.envAt k g st.data) Sy st1.data)
    (hw : writesWithin Sy [(0, 0, 80)] = true) (hl : limOk [] A [(0, 0, 80)] = true)
    {g0 g' : Nat → BitVec 64} (h : Sc rt σ0 m0 g0 st.data) (hg : g' 29 = reg m0 .rsi) : Sc rt σ0 m0 g' st1.data where
  df := hm.df.trans h.df
  rt := rtIn_leaf hrt hF (fun _ h ↦ h) hA.toAt2 h0 hb (W := []) (fun _ h ↦ by cases h) hm hw hl h.rt
  hole := h.hole.trans (HoleKept.of_sameOutside (hm.sameOutside_within hA.wf hw) fun _ hp ↦
    kept_out (fun _ h ↦ h) hA.kept (lim_ok hrt hF hA.toAt2 h0 hb (W := []) (fun _ h ↦ by cases h) hl hp).1)
  tpl := hg

/-- The buffer after a walk. -/
private theorem Bf.leaf (hrt : RtPre rt S σ0 m0) (hF : 80 ≤ S) (hA : AtI k m0 σ0 S A P g st)
    (h0 : A.rs[0]? = some (17, 88)) (hb : A.born = []) (hm : Match (A.envAt k g st.data) Sy st1.data) {W : List Nat}
    (hW : ∀ r ∈ W, ∀ q n, (A.regions g)[r]? = some (q, n) → GotApart q n) {lim : List (Nat × Nat × Nat)}
    (hw : writesWithin Sy lim = true) (hl : limOk W A lim = true) {σ : RtState} {b : SBuf}
    (h : Bf rt σ0 m0 σ b st.data) : Bf rt σ0 m0 σ b st1.data := by
  have hlim := fun p (hp : InLim (A.envAt k g st.data) lim p) ↦ lim_ok hrt hF hA.toAt2 h0 hb hW hl hp
  have hso := hm.sameOutside_within hA.wf hw
  exact
    { df := hm.df.trans h.df
      rt := rtIn_leaf hrt hF (fun _ h ↦ h) hA.toAt2 h0 hb hW hm hw hl h.rt
      hole := h.hole.trans (HoleKept.of_sameOutside hso fun p hp ↦ kept_out (fun _ h ↦ h) hA.kept (hlim p hp).1)
      live := h.live
      buf := h.buf
      le := h.le
      lt := h.lt
      ne := h.ne
      bytes := fun i hi ↦ (hso _ fun hp ↦ (hlim _ hp).1 ((h.buf _ (inRange_add (Nat.lt_of_lt_of_le hi h.le))).elim
        .inl fun h ↦ .inr (.inr (.inr h)))).trans (h.bytes i hi) }

/-- The next piece's cut: its first byte is a new region. -/
private theorem toN (hrt : RtPre rt S σ0 m0) (hF : 80 ≤ S) (hA : AtI k m0 σ0 S A P g st)
    (h0 : A.rs[0]? = some (17, 88)) (hb : A.born = []) (hm : Match (A.envAt k g st.data) Sy st1.data)
    (hpc : st1.pc = Host.addrOf (k + cN.i)) {σs : List (Nat × Sym)} (hok : edgeOk2 σs A cN 3 Sy [(0, 0, 80)] = true)
    (hcov : (A.dirty ++ [(0, 0, 80)]).all (covered σs [] A cN) = true)
    (hw : writesWithin Sy [(0, 0, 80)] = true) (hl : limOk [] A [(0, 0, 80)] = true) (h : Sc rt σ0 m0 g st.data)
    (h29 : gOf σs (A.envAt k g st.data) 29 = g 29)
    (ht : Tl S σ0 m0 M ps (gOf σs (A.envAt k g st.data) 21) (gOf σs (A.envAt k g st.data) 22)) :
    ∃ g', AtI k m0 σ0 S cN (fun g d ↦ Sc rt σ0 m0 g d ∧ Tl S σ0 m0 M ps (g 21) (g 22)) g' st1 := by
  have hkm := hA.kept.trans (hm.kept_ro hA.wf)
  have hfx : ∀ i < 18, gOf σs (A.envAt k g st.data) i = g i := fun i hi ↦ by
    simp only [edgeOk2, Bool.and_eq_true] at hok
    simp only [gOf, fixed_sv hok.1.1.1.1.1.1.1.1 hi]
    rfl
  obtain ⟨l, hl'⟩ := fst_eq ps
  have hr := ht.rd.2 0 (by rw [hl']; exact Nat.succ_pos _)
  rw [BitVec.add_zero] at hr
  have hok' := hok
  simp only [edgeOk2, Bool.and_eq_true] at hok'
  have hrg := hA.regs (B := cN) (g' := gOf σs (A.envAt k g st.data)) (fun _ _ ↦ rfl) hok'.1.1.1.1.2 hok'.1.1.1.2
    fun r hr3 q n hq i hi ↦ by
      obtain rfl : r = 3 := by
        have : r < 4 := regions_lt hq
        omega
      obtain ⟨rfl, rfl⟩ : gOf σs (A.envAt k g st.data) 21 = q ∧ 1 = n := by
        have h : some (gOf σs (A.envAt k g st.data) 21, 1) = some (q, n) := hq
        rw [Option.some.injEq, Prod.mk.injEq] at h
        exact h
      obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
      exact ⟨by rw [BitVec.add_zero]; exact hr.2.2.2.2, fun h ↦ absurd (by decide) h⟩
  refine ⟨_, ⟨hA.toAt2.next (B := cN) hm hpc hok (fun r hr3 q n hq ↦ ?_) (fun _ h ↦ by cases h) (fun _ h ↦ by cases h)
    (fun _ h ↦ .inl (covered_all (ex := []) (fun _ _ ↦ rfl) hcov (h.elim id False.elim)))
    ⟨h.leaf hrt hF hA h0 hb hm hw hl (h29.trans h.tpl), ht⟩, hrg.1, hrg.2⟩⟩
  obtain rfl : r = 3 := by
    have : r < 4 := regions_lt hq
    omega
  obtain ⟨rfl, rfl⟩ : gOf σs (A.envAt k g st.data) 21 = q ∧ 1 = n := by
    have h : some (gOf σs (A.envAt k g st.data) 21, 1) = some (q, n) := hq
    rw [Option.some.injEq, Prod.mk.injEq] at h
    exact h
  have hone : ∀ i < 1, gOf σs (A.envAt k g st.data) 21 + BitVec.ofNat 64 i = gOf σs (A.envAt k g st.data) 21 :=
    fun i hi ↦ by
      obtain rfl : i = 0 := by omega
      exact BitVec.add_zero _
  refine ⟨fun i hi ↦ by rw [hone i hi]; exact hkm.getRt (fun h ↦ hr.2.1 (h.resolve_right id)) hr.1, by unfold NoWrap; omega, fun r2 b2 n2 hne hq2 hdis ↦ ?_,
    fun _ i hi ↦ by rw [hone i hi]; exact rd_out hrt.1 hF hr, fun h ↦ by cases h⟩
  have h2 : r2 = 0 ∨ r2 = 1 := by
    have h4 : r2 < 4 := regions_lt hq2
    have h2 : r2 ≠ 2 := fun h ↦ by
      subst h
      exact hdis.elim (fun h ↦ h (by decide)) fun h ↦ h (by decide)
    omega
  refine ProverAsm.Bus.X64.LayoutTables.apart_of_pt (by decide) ?_ fun i hi j hj he ↦ ?_
  · rcases h2 with rfl | rfl
    · obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hq2)
      decide
    · obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hq2)
      decide
  · rw [hone i hi] at he
    rcases h2 with rfl | rfl
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hq2)
      rw [hfx 17 (by decide), show g 17 = rspOf m0 - BitVec.ofNat 64 80 by
        rw [← hA.fixed.base, BitVec.add_sub_cancel]] at he
      have h5 := hrt.1.1
      have h7 := frame_toNat hrt.1 hF (i := j) hj
      exact hr.2.2.1 (he ▸ (scratchRet_iff hrt.1).mpr (by omega))
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hq2)
      rw [hfx 5 (by decide), show g 5 = reg m0 .rdi from hA.fixed.regs .rdi] at he
      exact hr.2.2.2.1 (.inl (he ▸ inRange_add hj))

/-- A template's first byte, where a cut has it as region 3. -/
private theorem byteN (hrt : RtPre rt S σ0 m0) (hF : 80 ≤ S) (hA : AtI k m0 σ0 S cN P g st)
    (ht : Tl S σ0 m0 M ps (g 21) (g 22)) :
    ((Sym.un (.zext .W8) .W32 (.load 3 0 1)).eval (cN.envAt k g st.data)).toNat = (fst ps).toNat := by
  obtain ⟨l, hl⟩ := fst_eq ps
  have hm := ht.tm
  have hr := ht.rd.2 0 (by rw [hl]; exact Nat.succ_pos _)
  rw [hl] at hm
  have h1 := hm 0 (Nat.succ_pos _)
  rw [BitVec.add_zero] at h1 hr
  refine zb (x := .load 3 0 1) (load_byte ?_) (fst ps).toNat_lt
  rw [Env.base_eq (env := cN.envAt k g st.data) (r := 3) (b := g 21) (n := 1) rfl]
  exact (same1 hrt hF hA rfl rfl hA.m rfl hr).trans h1

/-- **Before a piece**: the scan's end, or its first byte. -/
private theorem stepN {tr : Steps} [TakesV tr]
    (hp : NativeRustcX64.Placed code k) (hrt : RtPre rt S σ0 m0) (hF : 80 ≤ S)
    (hA : AtI k m0 σ0 S cN (fun g d ↦ Sc rt σ0 m0 g d ∧ Tl S σ0 m0 M ps (g 21) (g 22)) g st) :
    Eventually tr (fun st' ↦
      (∃ g', AtI k m0 σ0 S cZ (fun g d ↦ Sc rt σ0 m0 g d ∧ ((g 22).toNat ≤ M ∧ M < 2 ^ 62)) g' st') ∨
      ps ≠ [] ∧ ∃ g', AtI k m0 σ0 S cB (fun g d ↦ Sc rt σ0 m0 g d ∧ Tl S σ0 m0 M ps (g 21) (g 22) ∧
        (g 23).toNat = (fst ps).toNat) g' st') st := by
  obtain ⟨hs, ht⟩ := hA.p
  have hb := byteN hrt hF hA ht
  have hz := tst0 hb (fst ps).toNat_lt
  have hq : (Sym.ptr 3 0).eval (cN.envAt k g st.data) = g 21 := by
    show (cN.envAt k g st.data).base 3 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq (env := cN.envAt k g st.data) (r := 3) (b := g 21) (n := 1) rfl]
    exact BitVec.add_zero _
  refine walkV hp hA (cuts := [33, 68]) (jt := jumpTable code) wN ⟨trivial, trivial, trivial⟩ ⟨?_, ?_, trivial⟩
  · intro st1 ⟨hm, _, hpc⟩
    exact .done _ (.inl ⟨_, nextV (B := cZ) hA hm hpc (σs := sNZ) (lim := [(0, 0, 80)]) (by decide +kernel) rfl rfl
      (by decide +kernel) ⟨hs.leaf hrt hF hA rfl rfl hm (by decide +kernel) rfl hs.tpl,
        (Nat.le_add_right _ _).trans ht.sum, ht.lim⟩⟩)
  · intro st1 ⟨hm, hc, hpc⟩
    refine .done _ (.inr ⟨fun h ↦ of_decide_eq_false (hz.symm.trans hc.1) ((fst_zero ht.ok).mpr h), _,
      nextV (B := cB) hA hm hpc (σs := sNB) (lim := [(0, 0, 80)]) (by decide +kernel) rfl rfl (by decide +kernel)
      ⟨hs.leaf hrt hF hA rfl rfl hm (by decide +kernel) rfl hs.tpl, ?_, hb⟩⟩)
    show Tl S σ0 m0 M ps ((Sym.ptr 3 0).eval (cN.envAt k g st.data)) (g 22)
    rw [hq]
    exact ht

/-- **A literal**: the pointer moves over its bytes. -/
private theorem stepBL {tr : Steps} [TakesV tr]
    (hp : NativeRustcX64.Placed code k) (hrt : RtPre rt S σ0 m0) (hF : 80 ≤ S) {bs : List UInt8}
    (hA : AtI k m0 σ0 S cB (fun g d ↦ Sc rt σ0 m0 g d ∧ Tl S σ0 m0 M (.lit bs :: ps) (g 21) (g 22) ∧
      (g 23).toNat = (fst (.lit bs :: ps)).toNat) g st) :
    Eventually tr (fun st' ↦
      ∃ g', AtI k m0 σ0 S cN (fun g d ↦ Sc rt σ0 m0 g d ∧ Tl S σ0 m0 M ps (g 21) (g 22)) g' st') st := by
  obtain ⟨hs, ht, h23⟩ := hA.p
  have hrd := ht.rd
  have hv : ((Sym.var 23).eval (cB.envAt k g st.data)).toNat = (fst (.lit bs :: ps)).toNat := h23
  have h8 := tst8 hv (fst (.lit bs :: ps)).toNat_lt
  have hok : ∀ q ∈ ps, q.ok = true := fun q h ↦ ht.ok q (List.mem_cons_of_mem _ h)
  have hbs := of_decide_eq_true (ht.ok (.lit bs) List.mem_cons_self)
  have hn : (fst (.lit bs :: ps)).toNat = bs.length := by
    show (UInt8.ofNat bs.length).toNat = _
    rw [UInt8.toNat_ofNat']
    omega
  rw [hn] at h8 hv
  have htm : BytesAt m0.dmem (g 21) ([UInt8.ofNat bs.length] ++ (bs ++ fmtTemplate ps)) := ht.tm
  have hlen : (fmtTemplate (.lit bs :: ps)).length = 1 + bs.length + (fmtTemplate ps).length := by
    show (UInt8.ofNat bs.length :: (bs ++ fmtTemplate ps)).length = _
    rw [List.length_cons, List.length_append]
    omega
  rw [hlen] at hrd
  have ht2 : BytesAt m0.dmem (g 21 + BitVec.ofNat 64 (1 + bs.length)) (fmtTemplate ps) := by
    have := bytes_drop (bytes_drop htm)
    rwa [BitVec.add_assoc, ← BitVec.ofNat_add] at this
  have hrcx : rg wB.S0 .rcx =
      .bin .add .W64 (.un (.zext .W8) .W32 (.var 23)) (.bin .add .W64 (.var 21) (.lit 1)) := by decide +kernel
  have hq : (rg wB.S0 .rcx).eval (cB.envAt k g st.data) = g 21 + BitVec.ofNat 64 (1 + bs.length) := by
    rw [hrcx, add64, add64, BitVec.eq_of_toNat_eq (y := BitVec.ofNat 64 bs.length)
      ((zb hv (by omega)).trans (by rw [BitVec.toNat_ofNat]; omega)), BitVec.ofNat_add]
    show BitVec.ofNat 64 bs.length + (g 21 + BitVec.ofNat 64 1) = _
    rw [BitVec.add_comm, BitVec.add_assoc]
  have hr12 : rg wB.S0 .r12 = .bin .add .W64 (.un (.zext .W8) .W32 (.var 23)) (.var 22) := by decide +kernel
  have hsum : (rg wB.S0 .r12).eval (cB.envAt k g st.data) = BitVec.ofNat 64 bs.length + g 22 := by
    rw [hr12, add64, BitVec.eq_of_toNat_eq (y := BitVec.ofNat 64 bs.length)
      ((zb hv (by omega)).trans (by rw [BitVec.toNat_ofNat]; omega))]
    rfl
  refine walkV hp hA (cuts := [29, 45]) (jt := jumpTable code) wB ⟨trivial, trivial, trivial, trivial⟩
    ⟨?_, ?_, ?_, trivial⟩
  · intro st1 ⟨hm, _, hpc⟩
    refine .done _ (toN hrt hF hA rfl rfl (σs := sB) hm hpc (by decide +kernel) (by decide +kernel)
      (by decide +kernel) rfl hs rfl ?_)
    show Tl S σ0 m0 M ps ((rg wB.S0 .rcx).eval (cB.envAt k g st.data)) ((rg wB.S0 .r12).eval (cB.envAt k g st.data))
    rw [hq, hsum]
    refine ⟨hok, ht2, rdN_sub hrd (Nat.le_refl _), ?_, ht.lim⟩
    have h22 := ht.sum
    have hM := ht.lim
    rw [hlen] at h22
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  · intro st1 ⟨_, hc, _⟩
    have hc2 : (!(SBool.msb .W8 (.bin .and .W8 (.var 23) (.var 23))).eval (cB.envAt k g st.data)) = false := hc.2.1
    rw [h8, decide_eq_false (by omega)] at hc2
    cases hc2
  · intro st1 ⟨_, hc, _⟩
    have hc2 : (!(SBool.msb .W8 (.bin .and .W8 (.var 23) (.var 23))).eval (cB.envAt k g st.data)) = false := hc.2.1
    rw [h8, decide_eq_false (by omega)] at hc2
    cases hc2

/-- **An argument's options**: their arithmetic adds nothing to the pointer. -/
private theorem stepBO {tr : Steps} [TakesV tr]
    (hp : NativeRustcX64.Placed code k) (hrt : RtPre rt S σ0 m0) (hF : 80 ≤ S)
    (hA : AtI k m0 σ0 S cO (fun g d ↦ Sc rt σ0 m0 g d ∧ Tl S σ0 m0 M ps (g 21) (g 22) ∧ g 23 = 192#64) g st) :
    Eventually tr (fun st' ↦
      ∃ g', AtI k m0 σ0 S cN (fun g d ↦ Sc rt σ0 m0 g d ∧ Tl S σ0 m0 M ps (g 21) (g 22)) g' st') st := by
  obtain ⟨hs, ht, h192⟩ := hA.p
  have h0 : sumOf 21 23 192#64 (rg wO.S0 .rcx) = some 0#64 := by decide +kernel
  have hq : (rg wO.S0 .rcx).eval (cO.envAt k g st.data) = g 21 :=
    (sumOf_eq (env := cO.envAt k g st.data) h192 h0).trans (BitVec.add_zero _)
  refine walkV hp hA (cuts := [29]) (jt := jumpTable code) wO ⟨trivial, trivial⟩ ⟨?_, trivial⟩
  intro st1 ⟨hm, _, hpc⟩
  refine .done _ (toN hrt hF hA rfl rfl (σs := sO) hm hpc (by decide +kernel) (by decide +kernel)
    (by decide +kernel) rfl hs rfl ?_)
  show Tl S σ0 m0 M ps ((rg wO.S0 .rcx).eval (cO.envAt k g st.data)) ((rg wO.S0 .r12).eval (cO.envAt k g st.data))
  rw [hq, show rg wO.S0 .r12 = .var 22 by decide +kernel]
  exact ht

/-- An argument's byte is `0xc0`: at the options' cut, the pointer one further. -/
private theorem argCut (hrt : RtPre rt S σ0 m0) (hF : 80 ≤ S)
    (hA : AtI k m0 σ0 S cB (fun g d ↦ Sc rt σ0 m0 g d ∧ Tl S σ0 m0 M (.arg :: ps) (g 21) (g 22) ∧
      (g 23).toNat = (fst (.arg :: ps)).toNat) g st)
    (hm : Match (cB.envAt k g st.data) wB.S1 st1.data) (hpc : st1.pc = Host.addrOf (k + cO.i)) :
    ∃ g', AtI k m0 σ0 S cO (fun g d ↦ Sc rt σ0 m0 g d ∧ Tl S σ0 m0 M ps (g 21) (g 22) ∧ g 23 = 192#64) g' st1 := by
  obtain ⟨hs, ht, h23⟩ := hA.p
  have hrd : RdN S σ0 (reg m0 .rdi) e0 m0 (g 21) (1 + (fmtTemplate ps).length) := by
    rw [Nat.add_comm]
    exact ht.rd
  have e21 : gOf sBO (cB.envAt k g st.data) 21 = g 21 + BitVec.ofNat 64 1 :=
    (show gOf sBO (cB.envAt k g st.data) 21 = (Sym.bin .add .W64 (.var 21) (.lit 1)).eval (cB.envAt k g st.data)
      from rfl).trans (add64 _ _)
  have e22 : gOf sBO (cB.envAt k g st.data) 22 = g 22 := rfl
  have e23 : gOf sBO (cB.envAt k g st.data) 23 = g 23 := rfl
  have hT : Tl S σ0 m0 M ps (g 21 + BitVec.ofNat 64 1) (g 22) :=
    ⟨fun q h ↦ ht.ok q (List.mem_cons_of_mem _ h), bytes_arg ht.tm, rdN_sub hrd (Nat.le_refl _),
      Nat.le_of_succ_le ht.sum, ht.lim⟩
  have hs' : Sc rt σ0 m0 (gOf sBO (cB.envAt k g st.data)) st1.data := hs.leaf hrt hF hA rfl rfl hm (by decide +kernel) rfl hs.tpl
  refine ⟨_, nextV (B := cO) hA hm hpc (σs := sBO) (lim := [(0, 0, 80)]) (by decide +kernel) rfl rfl
    (by decide +kernel) ⟨hs', ?_, ?_⟩⟩
  · rw [e21, e22]
    exact hT
  · rw [e23]
    exact BitVec.eq_of_toNat_eq h23

/-- **An argument**: the pointer moves over its byte. -/
private theorem stepBA {tr : Steps} [TakesV tr]
    (hp : NativeRustcX64.Placed code k) (hrt : RtPre rt S σ0 m0) (hF : 80 ≤ S)
    (hA : AtI k m0 σ0 S cB (fun g d ↦ Sc rt σ0 m0 g d ∧ Tl S σ0 m0 M (.arg :: ps) (g 21) (g 22) ∧
      (g 23).toNat = (fst (.arg :: ps)).toNat) g st) :
    Eventually tr (fun st' ↦
      ∃ g', AtI k m0 σ0 S cN (fun g d ↦ Sc rt σ0 m0 g d ∧ Tl S σ0 m0 M ps (g 21) (g 22)) g' st') st := by
  have h23 := hA.p.2.2
  have h8 : (SBool.msb .W8 (.bin .and .W8 (.var 23) (.var 23))).eval (cB.envAt k g st.data) = decide (128 ≤ 192) :=
    tst8 h23 (fst (.arg :: ps)).toNat_lt
  have h192 : g 23 = 192#64 := BitVec.eq_of_toNat_eq h23
  refine walkV hp hA (cuts := [29, 45]) (jt := jumpTable code) wB ⟨trivial, trivial, trivial, trivial⟩
    ⟨?_, ?_, ?_, trivial⟩
  · intro st1 ⟨_, hc, _⟩
    have hc2 : (!(SBool.msb .W8 (.bin .and .W8 (.var 23) (.var 23))).eval (cB.envAt k g st.data)) = true := hc.1
    rw [h8] at hc2
    exact absurd (show (!decide (128 ≤ 192)) = true from hc2) (by decide)
  · intro st1 ⟨hm, _, hpc⟩
    obtain ⟨_, h⟩ := argCut hrt hF hA hm hpc
    exact stepBO hp hrt hF h
  · intro st1 ⟨_, hc, _⟩
    exact absurd ((evB_eq (env := cB.envAt k g st.data) (j := 23) h192 (by decide)).symm.trans hc.1)
      (by decide +kernel)

/-- **A piece**: the pointer moves to the next one. -/
private theorem stepB {tr : Steps} [TakesV tr]
    (hp : NativeRustcX64.Placed code k) (hrt : RtPre rt S σ0 m0) (hF : 80 ≤ S) {p : FmtPiece}
    (hA : AtI k m0 σ0 S cB (fun g d ↦ Sc rt σ0 m0 g d ∧ Tl S σ0 m0 M (p :: ps) (g 21) (g 22) ∧
      (g 23).toNat = (fst (p :: ps)).toNat) g st) :
    Eventually tr (fun st' ↦
      ∃ g', AtI k m0 σ0 S cN (fun g d ↦ Sc rt σ0 m0 g d ∧ Tl S σ0 m0 M ps (g 21) (g 22)) g' st') st := by
  cases p with
  | lit bs => exact stepBL hp hrt hF hA
  | arg => exact stepBA hp hrt hF hA

/-- **The scan**, by induction on the pieces. -/
private theorem scan {tr : Steps} [TakesV tr]
    (hp : NativeRustcX64.Placed code k) (hrt : RtPre rt S σ0 m0) (hF : 80 ≤ S) (ps : List FmtPiece) :
    ∀ {g : Nat → BitVec 64} {st : MachineState},
      AtI k m0 σ0 S cN (fun g d ↦ Sc rt σ0 m0 g d ∧ Tl S σ0 m0 M ps (g 21) (g 22)) g st →
      Eventually tr (fun st' ↦ ∃ g', AtI k m0 σ0 S cZ (fun g d ↦ Sc rt σ0 m0 g d ∧ ((g 22).toNat ≤ M ∧ M < 2 ^ 62)) g' st') st := by
  induction ps with
  | nil =>
    intro g st hA
    refine Eventually.monoR (stepN hp hrt hF hA) fun _ h ↦ ?_
    rcases h with h | ⟨h, -⟩
    · exact h
    · exact absurd rfl h
  | cons p ps ih =>
    intro g st hA
    refine Eventually.bindR (stepN hp hrt hF hA) fun _ h ↦ ?_
    rcases h with h | ⟨-, _, h⟩
    · exact .done _ h
    · exact Eventually.bindR (stepB hp hrt hF h) fun _ ⟨_, h⟩ ↦ ih h

/-- **The capacity**: twice the sum, or none; the sum's double never has its sign bit set, so `capacity_overflow` is not
reached. -/
private theorem stepZ {tr : Steps} [TakesV tr]
    (hp : NativeRustcX64.Placed code k) (hrt : RtPre rt S σ0 m0) (hF : 80 ≤ S)
    (hA : AtI k m0 σ0 S cZ (fun g d ↦ Sc rt σ0 m0 g d ∧ ((g 22).toNat ≤ M ∧ M < 2 ^ 62)) g st) :
    Eventually tr (fun st' ↦ ∃ g', AtI k m0 σ0 S cM (fun g d ↦ Sc rt σ0 m0 g d ∧ ((g 22).toNat ≤ 2 * M ∧ M < 2 ^ 62)) g' st') st := by
  obtain ⟨hs, hv, hM⟩ := hA.p
  have hdbl : ((Sym.bin .add .W64 (.var 22) (.var 22)).eval (cZ.envAt k g st.data)).toNat ≤ 2 * M := by
    rw [add64]
    show (g 22 + g 22).toNat ≤ _
    rw [BitVec.toNat_add]
    omega
  have h63 : 2 * M < 2 ^ 63 := by omega
  refine walkV hp hA (cuts := [78]) (jt := jumpTable code) wZ ⟨rfl, trivial, trivial, trivial⟩
    ⟨?_, ?_, ?_, trivial⟩
  · intro st1 ⟨_, hc, _⟩
    have h : (((Sym.bin .add .W64 (.var 22) (.var 22)).eval (cZ.envAt k g st.data)).setWidth 64).msb = true := hc.1
    rw [BitVec.setWidth_eq, BitVec.msb_eq_decide] at h
    exact absurd (of_decide_eq_true h) (Nat.not_le.mpr (Nat.lt_of_le_of_lt hdbl h63))
  · intro st1 ⟨hm, _, hpc⟩
    exact .done _ (⟨_, nextV (B := cM) hA hm hpc (σs := sZ) (lim := [(0, 0, 80)]) (by decide +kernel) rfl rfl
      (by decide +kernel) ⟨hs.leaf hrt hF hA rfl rfl hm (by decide +kernel) rfl hs.tpl, hdbl, hM⟩⟩)
  · intro st1 ⟨hm, _, hpc⟩
    exact .done _ (⟨_, nextV (B := cM) hA hm hpc (σs := s0) (lim := [(0, 0, 80)]) (by decide +kernel) rfl rfl
      (by decide +kernel) ⟨hs.leaf hrt hF hA rfl rfl hm (by decide +kernel) rfl hs.tpl, by
        show (BitVec.ofNat 64 0).toNat ≤ 2 * M
        exact Nat.zero_le _, hM⟩⟩)

/-- What `cW` knows: an empty buffer of the capacity in ghost 22 at ghost 24. -/
private def WQ (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (M : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  g 29 = reg m0 .rsi ∧ (g 22).toNat ≤ 2 * M ∧ ∃ σ, Bf rt σ0 m0 σ ⟨(g 22).toNat, g 24, []⟩ d

/-- No buffer: capacity `0`, the pointer `1`. -/
private theorem stepK {tr : Steps} [TakesV tr]
    (hp : NativeRustcX64.Placed code k) (hrt : RtPre rt S σ0 m0) (hF : 80 ≤ S)
    (hA : AtI k m0 σ0 S cK (Sc rt σ0 m0) g st) :
    Eventually tr (fun st' ↦ ∃ g', AtI k m0 σ0 S cW (WQ rt σ0 m0 M) g' st') st := by
  have hs := hA.p
  refine walkV hp hA (cuts := [91]) (jt := jumpTable code) wK ⟨trivial, trivial⟩ ⟨?_, trivial⟩
  intro st1 ⟨hm, _, hpc⟩
  have hs1 := hs.leaf hrt hF hA rfl rfl hm (by decide +kernel) rfl (g' := g) hs.tpl
  refine .done _ ⟨_, nextV (B := cW) hA hm hpc (σs := sK) (lim := [(0, 0, 80)]) (by decide +kernel) rfl rfl
    (by decide +kernel) ⟨hs.tpl, by
      show (BitVec.ofNat 64 0).toNat ≤ 2 * M
      exact Nat.zero_le _, σ0, ?_⟩⟩
  exact
    { df := hs1.df
      rt := hs1.rt
      hole := hs1.hole
      live := rfl
      buf := fun p h ↦ by
        obtain ⟨i, hi, -⟩ := InRange.offset h
        exact absurd hi (Nat.not_lt_zero i)
      le := Nat.le_refl 0
      lt := by show (BitVec.ofNat 64 0).toNat < 2 ^ 63; decide
      ne := by show BitVec.ofNat 64 1 ≠ 0#64; decide
      bytes := fun i hi ↦ absurd hi (Nat.not_lt_zero i) }

/-- **The buffer**: `malloc`, unless the capacity is `0`. -/
private theorem stepM {tr : Steps} [TakesV tr]
    (hp : NativeRustcX64.Placed code k) (hrt : RtPre rt S σ0 m0) (hS : Sf + 80 ≤ S) (hlib : LibV tr rt Sf σ0.live)
    {rs : List (BitVec 64 × Nat)} (hu : FmtUse S σ0 m0 rs)
    (hA : AtI k m0 σ0 S cM (fun g d ↦ Sc rt σ0 m0 g d ∧ ((g 22).toNat ≤ 2 * M ∧ M < 2 ^ 62)) g st) :
    Eventually tr (fun st' ↦ (∃ g', AtI k m0 σ0 S cW (WQ rt σ0 m0 M) g' st') ∨ FStop M n st') st := by
  have hF : 80 ≤ S := by omega
  obtain ⟨hs, hle, hM⟩ := hA.p
  have hlt : (g 22).toNat < 2 ^ 63 := by omega
  refine walkV hp hA (cuts := [88]) (jt := jumpTable code) wM ⟨trivial, rfl, trivial⟩ ⟨?_, ?_, trivial⟩
  · intro st1 ⟨hm, _, hpc⟩
    exact Eventually.monoR (stepK hp hrt hF (nextV (B := cK) hA hm hpc (σs := []) (lim := [(0, 0, 80)])
      (by decide +kernel) rfl rfl (by decide +kernel) (hs.leaf hrt hF hA rfl rfl hm (by decide +kernel) rfl hs.tpl)))
      fun _ ↦ .inl
  · intro st1 ⟨hm, hc, hpc⟩
    have hnz : g 22 ≠ 0#64 := of_decide_eq_false (cZero_spec (x := .var 22) hc.1).symm
    have hpos : 0 < (g 22).toNat := Nat.pos_of_ne_zero fun h ↦ hnz (BitVec.eq_of_toNat_eq h)
    have hs1 := hs.leaf hrt hF hA rfl rfl hm (by decide +kernel) rfl (g' := g) hs.tpl
    have hk1 := hA.kept.trans (hm.kept_ro hA.wf)
    have hd := rsp_leaf hA.toAt2 rfl hm (by decide +kernel)
    have hrdi : reg st1.data .rdi = g 22 := hm.regs .rdi (.var 22) (by decide +kernel)
    -- after `malloc`: a null pointer stops
    suffices h : Eventually tr (fun st2 ↦ (∃ g', AtI k m0 σ0 S cA (fun g d ↦ g 24 ≠ 0 →
        WQ rt σ0 m0 M g d) g' st2) ∨ FStop M n st2) st1 by
      refine Eventually.bindR h fun st h ↦ ?_
      rcases h with ⟨g, hA⟩ | h
      swap
      · exact .done _ (.inr h)
      refine walkV hp hA (cuts := [91]) (jt := jumpTable code) wA ⟨trivial, rfl, trivial⟩ ⟨?_, ?_, trivial⟩
      · intro st1 ⟨hm, hc, hpc⟩
        have hc' : (!(cZero (.var 24)).eval (cA.envAt k g st.data)) = true := hc.1
        have h0 : g 24 ≠ 0#64 :=
          of_decide_eq_false (cZero_spec (x := .var 24) ((Bool.not_eq_true' _).mp hc')).symm
        obtain ⟨h29, h22, σ, hb⟩ := hA.p h0
        exact .done _ (.inl ⟨_, nextV (B := cW) hA hm hpc (σs := []) (lim := [(0, 0, 80)]) (by decide +kernel) rfl rfl
          (by decide +kernel) ⟨h29, h22, σ, hb.leaf hrt hF hA rfl rfl hm (W := []) (fun _ h ↦ by cases h)
            (lim := [(0, 0, 80)]) (by decide +kernel) rfl⟩⟩)
      · intro st1 ⟨hm, _, hpc⟩
        refine .done _ (.inr ⟨⟨_, by decide +kernel, hpc.1⟩, fun _ ↦ .inr ⟨hpc.1, ?_⟩⟩)
        rw [show reg st1.data .rdi = _ from hm.regs .rdi (.lit 1) (by decide +kernel)]
        show BitVec.ofNat 64 1 ≠ 0#64
        decide
    refine Eventually.monoR (callV (B := cA) (fun _ h ↦ h) hA rfl hm hpc (.of (hlib.malloc σ0))
      ⟨⟨rtPre_callee hrt hS (Y := fun _ ↦ False) (fun _ h ↦ h.elim) hd hk1 hs1.rt, by rw [hrdi]; exact hpos, hs1.df⟩,
        rfl, fun p hs ↦ hu.stk p (rtPre_callee_stack hrt hS hd hs).1, fun p hp ↦ hu.fr p (.inl hp)⟩ rfl (σs := [])
      (res := [(.rax, 24)]) (resM := []) (lim := [(0, 0, 80)]) (clim := []) (by decide +kernel) rfl rfl
      (by decide +kernel) (P' := fun g d ↦ g 24 ≠ 0 → WQ rt σ0 m0 M g d) (fun d2 hq ↦ ?_) fun d2 hq ↦ ?_)
      fun st2 h ↦ h.imp_left fun h ↦ ⟨_, h⟩
    · obtain ⟨⟨σ1, hpost, -⟩, -⟩ := hq
      refine ⟨hpost.1.1, fun p hp ↦ hpost.1.2 p fun h ↦ hp (.inl (h.resolve_right id)),
        hpost.2.2.2.1.mono fun p h ↦ .inr ?_⟩
      rcases h with h | h | h | h
      · exact .inl h
      · exact .inr (.inl (rtPre_callee_scratch hrt hS hd h).1)
      · exact h.elim
      · exact out_of_old (fun _ h ↦ h) (old_of_none hk1 h)
    · obtain ⟨⟨σ1, hpost, hcase, hhk⟩, hdf2⟩ := hq
      intro h0
      have h0' : reg d2 .rax ≠ 0 := h0
      rcases hcase with ⟨h, -⟩ | ⟨-, hH, -, hlv⟩
      · exact absurd h h0'
      rw [hrdi] at hH hlv
      refine ⟨hs.tpl, hle, σ1, ?_⟩
      show Bf rt σ0 m0 σ1 ⟨(g 22).toNat, reg d2 .rax, []⟩ d2
      exact
        { df := hdf2
          rt := ⟨⟨hpost.rtAt, hpost.threads⟩, fun p hp ↦ old_step hk1 (hpost.2.2.2.2.1 p hp)⟩
          hole := hs1.hole.trans hhk
          live := by
            rw [hlv, SBuf.blk, ite_eq_right (Nat.pos_iff_ne_zero.mp hpos)]
            rfl
          buf := fun p h ↦ by
            obtain ⟨i, hi, rfl⟩ := InRange.offset h
            rcases (hH.2.2 i hi).1 with h | h | h
            · exact .inl h
            · exact (old_of_none hk1 h).imp_right fun h ↦ h.resolve_right id
            · exact h.elim
          le := Nat.zero_le _
          lt := hlt
          ne := h0'
          bytes := fun i hi ↦ absurd hi (Nat.not_lt_zero i) }

/-- What the call of `write` needs of the entry: the arguments and the constants, that it reads. -/
private structure Rds [Kraken.Labels] [View] (S : Nat) (σ0 : RtState) (m0 : MachineData) (M : Nat) (ps : List FmtPiece) (xs : List FmtArg)
    (ts : List (List UInt8)) : Prop where
  even : (reg m0 .rdx).toNat % 2 = 0
  cnt : fmtArgCount ps = xs.length
  tl : Tl S σ0 m0 M ps (reg m0 .rsi) 0#64
  ar : FmtArgsAt m0.dmem (reg m0 .rdx) xs ts
  ard : RdN S σ0 (reg m0 .rdi) e0 m0 (reg m0 .rdx) (16 * xs.length)
  rds : ∀ r ∈ xs.flatMap FmtArg.reads, RdN S σ0 (reg m0 .rdi) e0 m0 r.1 r.2
  cst : FmtConstsAt m0.dmem
  vrd : RdN S σ0 (reg m0 .rdi) e0 m0 (addrOf strWriteVtLabel) 32
  drd : RdN S σ0 (reg m0 .rdi) e0 m0 (addrOf fmtDigitsLabel) 200

/-- **The call of `write`** on the `String` on the frame. -/
private theorem stepW {tr : Steps} [TakesV tr]
    (hp : NativeRustcX64.Placed code k) (hrt : RtPre rt S σ0 m0) (hS : Sf + 80 ≤ S) (hr : Rds S σ0 m0 M ps xs ts)
    {rs : List (BitVec 64 × Nat)} (hu : FmtUse S σ0 m0 rs) (hwr : ∀ σ a b, WSpec tr writeSym rt Sf σ σ0.live a b
      (fmtText ps ts) (WritePre rt Sf σ σ0.live a b ps xs ts))
    (hA : AtI k m0 σ0 S cW (WQ rt σ0 m0 M) g st) :
    Eventually tr (fun st' ↦ (∃ g', AtI k m0 σ0 S cC (fun g d ↦ (g 25).setWidth 8 = 0#8 ∧
      ∃ σ b, b.text = fmtText ps ts ∧ Bf rt σ0 m0 σ b d ∧ g 26 = BitVec.ofNat 64 b.cap ∧ g 27 = b.ptr ∧
        g 28 = BitVec.ofNat 64 b.text.length) g' st') ∨ FStop M (fmtText ps ts).length st') st := by
  have hF : 80 ≤ S := by omega
  obtain ⟨h29, h22, σ, hb⟩ := hA.p
  refine walkV hp hA (cuts := []) (jt := jumpTable code) wW ⟨rfl, trivial⟩ ⟨?_, trivial⟩
  intro st1 ⟨hm, _, hpc⟩
  have hb1 := hb.leaf hrt hF hA rfl rfl hm (W := []) (fun _ h ↦ by cases h) (lim := [(0, 0, 80)])
    (by decide +kernel) rfl
  have hk1 := hA.kept.trans (hm.kept_ro hA.wf)
  have hd := rsp_leaf hA.toAt2 rfl hm (by decide +kernel)
  have hsame := fun p hp ↦ same1 (p := p) hrt hF hA rfl rfl hm (by decide +kernel) hp
  have hr0 : (cW.envAt k g st.data).regions[0]? = some (rspOf m0 - BitVec.ofNat 64 80, 88) := reg0 hA.toAt2 rfl
  have h5 := hrt.1.1
  have h6 := hrt.1.2.1
  -- the header
  generalize ha : rspOf m0 - BitVec.ofNat 64 80 + BitVec.ofNat 64 8 = a
  have hat : a.toNat = (rspOf m0).toNat - 80 + 8 := by rw [← ha]; exact frame_toNat hrt.1 hF (by decide)
  have hanw : NoWrap a 24 := by unfold NoWrap; omega
  have hhd : ∀ p, InRange a 24 p → scratchRet m0 S p := fun p h ↦ by
    rw [inRange_iff hanw] at h
    exact (scratchRet_iff hrt.1).mpr (by omega)
  have hoff : ∀ p, σ0.own p ∨ Unm m0 p ∨ False → ¬scratchRet m0 S p := fun p h ↦
    own_off hrt (Y := fun _ ↦ False) (fun _ h ↦ h.elim) h
  have hbuf : ∀ p, SBuf.In ⟨(g 22).toNat, g 24, []⟩ p → ¬scratchRet m0 S p := fun p h ↦
    hoff p ((hb1.buf p h).imp_right .inl)
  have w8 := wordAt_at hm hr0 (off := 8) (v := .var 22) (by decide) (by decide +kernel)
  have w16 := wordAt_at hm hr0 (off := 16) (v := .var 24) (by decide) (by decide +kernel)
  have w24 := wordAt_at hm hr0 (off := 24) (v := .lit 0) (by decide) (by decide +kernel)
  rw [ha] at w8
  have hW : WPre rt Sf σ σ0.live a ⟨(g 22).toNat, g 24, []⟩ st1.data :=
    { df := hb1.df
      rt := rtPre_callee hrt hS (Y := fun _ ↦ False) (fun _ h ↦ h.elim) hd hk1 hb1.rt
      str :=
        { capW := w8
          ptrW := by rw [← ha, BitVec.add_assoc]; exact w16
          lenW := by rw [← ha, BitVec.add_assoc]; exact w24
          le := hb1.le
          lt := hb1.lt
          ne := hb1.ne
          bytes := hb1.bytes
          live := hb1.live
          own := fun p h ho ↦ hoff p (hb1.rt.2 p ho) (hhd p h)
          nw := hanw
          got := fun l hl i hi h ↦ hrt.2.2.2.2.2 l hl i hi (hhd _ h)
          sep := fun p h hin ↦ hbuf p hin (hhd p h) }
      off := fun p h hs ↦ by
        rcases h with h | h
        · have h1 := (rtPre_callee_stack hrt hS hd hs).2
          rw [inRange_iff hanw] at h
          omega
        · exact hbuf p h (rtPre_callee_stack hrt hS hd hs).1
      stk := fun p hs ↦ hu.stk p (rtPre_callee_stack hrt hS hd hs).1
      hdr := fun p h ↦ View.stk_wr _ (hu.stk p (hhd p h))
      fr := fun p h ↦ hu.fr p (h.elim (fun h ↦ (hb1.rt.2 p h).imp_right fun h ↦ h.resolve_right not_false) fun h ↦
        h.elim (fun h ↦ (old_of_none hk1 h).imp_right fun h ↦ h.resolve_right not_false) (hb1.buf p)) }
  have hto : ∀ {q : BitVec 64} {n : Nat}, RdN S σ0 (reg m0 .rdi) e0 m0 q n →
      RdN Sf σ a ⟨(g 22).toNat, g 24, []⟩ st1.data q n := fun h ↦
    ⟨h.1, fun i hi ↦ rd_to hrt hS hd hk1 hb1.rt.2 hb1.buf hhd (h.2 i hi)⟩
  have hdi : reg st1.data .rdi = a := (hm.regs .rdi (.ptr 0 8) (by decide +kernel)).trans ((ptr0 hA.toAt2 rfl 8).trans ha)
  have hdx : reg st1.data .rdx = reg m0 .rsi := (hm.regs .rdx (.var 29) (by decide +kernel)).trans h29
  have hcx : reg st1.data .rcx = reg m0 .rdx := (hm.regs .rcx (.var 3) (by decide +kernel)).trans (hA.fixed.regs .rdx)
  refine Eventually.monoR (callV (B := cC) (fun _ h ↦ h) hA rfl hm hpc (hwr σ a ⟨(g 22).toNat, g 24, []⟩)
    { w := hW
      rdi := hdi
      rsi := hm.regs .rsi (.label strWriteVtLabel) (by decide +kernel)
      even := by rw [hcx]; exact hr.even
      ok := hr.tl.ok
      cnt := hr.cnt
      tm := by rw [hdx]; exact bytes_rd hr.tl.rd hsame hr.tl.tm
      trd := by rw [hdx]; exact hto hr.tl.rd
      ar := by rw [hcx]; exact args_rd hsame hr.ard hr.rds hr.ar
      ard := by rw [hcx]; exact hto hr.ard
      rds := fun r h ↦ hto (hr.rds r h)
      cst := consts_rd hr.vrd hr.drd hsame hr.cst
      vrd := hto hr.vrd
      drd := hto hr.drd } rfl (σs := []) (res := [(.rax, 25)]) (resM := [(0, 8, 26), (0, 16, 27), (0, 24, 28)])
      (lim := [(0, 0, 80)]) (clim := [(0, 8, 32)]) (by decide +kernel) rfl rfl (by decide +kernel)
      (P' := fun g d ↦ (g 25).setWidth 8 = 0#8 ∧ ∃ σ b, b.text = fmtText ps ts ∧ Bf rt σ0 m0 σ b d ∧
        g 26 = BitVec.ofNat 64 b.cap ∧ g 27 = b.ptr ∧ g 28 = BitVec.ofNat 64 b.text.length)
      (fun d2 hq ↦ ⟨hq.1.saved.1, fun p hp ↦ hq.1.saved.2 p fun h ↦
          hp (h.elim (hb1.rt.2 p) fun h ↦ (hb1.buf p h).imp_right .inl), hq.1.same.mono fun p h ↦ ?_⟩) fun d2 hq ↦ ⟨hq.2, ?_⟩)
    fun st2 h ↦ h.imp (fun h ↦ ⟨_, h⟩) fun h ↦ ⟨h.1, fun ⟨h1, h2⟩ ↦ h.2 ⟨by
      show (g 22).toNat < _
      omega, by
      show 0 + (fmtText ps ts).length ≤ _
      omega⟩⟩
  · have hold : σ0.own p ∨ Unm m0 p ∨ False → Out σ0 S 80 (fun _ ↦ False) m0 p := fun h ↦
      h.elim .inl fun h ↦ h.elim (fun h ↦ .inr (.inr (.inr h))) False.elim
    rcases h with h | h | (h | h) | h
    · exact .inr (hold (hb1.rt.2 p h))
    · exact .inr (.inr (.inl (rtPre_callee_scratch hrt hS hd h).1))
    · refine .inl ⟨(0, 8, 32), List.mem_singleton_self _, _, _, hr0, ?_⟩
      have h7 := rsp_sub (x := rspOf m0) (n := 80) (by omega)
      rw [inRange_iff hanw] at h
      dsimp only
      omega
    · exact .inr (hold ((hb1.buf p h).imp_right .inl))
    · exact .inr (hold (old_of_none hk1 h))
  · obtain ⟨σ2, b2, htx, -, hrun⟩ := hq.1.run
    have hback : ∀ p, σ.own p ∨ Unm st1.data p ∨ SBuf.In ⟨(g 22).toNat, g 24, []⟩ p → σ0.own p ∨ Unm m0 p ∨ False :=
      fun p h ↦ by
        rcases h with h | h | h
        · exact hb1.rt.2 p h
        · exact old_of_none hk1 h
        · exact (hb1.buf p h).imp_right .inl
    have hbase := Env.base_eq hr0
    have g26 : gC [] [(Reg64.rax, 25)] [(0, 8, 26), (0, 16, 27), (0, 24, 28)] (cW.envAt k g st.data) d2 26 =
        word d2.dmem a := by
      show word _ ((cW.envAt k g st.data).base 0 + BitVec.ofNat 64 8) = _
      rw [hbase, ha]
    have g27 : gC [] [(Reg64.rax, 25)] [(0, 8, 26), (0, 16, 27), (0, 24, 28)] (cW.envAt k g st.data) d2 27 =
        word d2.dmem (a + 8#64) := by
      show word _ ((cW.envAt k g st.data).base 0 + BitVec.ofNat 64 16) = _
      rw [hbase, ← ha, BitVec.add_assoc]
      rfl
    have g28 : gC [] [(Reg64.rax, 25)] [(0, 8, 26), (0, 16, 27), (0, 24, 28)] (cW.envAt k g st.data) d2 28 =
        word d2.dmem (a + 16#64) := by
      show word _ ((cW.envAt k g st.data).base 0 + BitVec.ofNat 64 24) = _
      rw [hbase, ← ha, BitVec.add_assoc]
      rfl
    refine ⟨σ2, b2, htx, ?_, ?_, ?_, ?_⟩
    · exact
        { df := hrun.df
          rt := ⟨⟨hrun.rt.1.1, hb1.rt.1.2.trans hrun.rt.1.2⟩, fun p h ↦ hback p (hrun.rt.2 p h)⟩
          hole := hb1.hole.trans hrun.hole
          live := hrun.str.live
          buf := fun p h ↦ (hback p (hrun.buf p h)).imp_right fun h ↦ h.resolve_right not_false
          le := hrun.str.le
          lt := hrun.str.lt
          ne := hrun.str.ne
          bytes := hrun.str.bytes }
    · rw [g26, word_of_wordAt hrun.str.capW]
    · rw [g27, word_of_wordAt hrun.str.ptrW, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    · rw [g28, word_of_wordAt hrun.str.lenW]

/-- **The return**: the `String` moves to the result. -/
private theorem stepC {tr : Steps} [TakesV tr]
    (hp : NativeRustcX64.Placed code k) (hrt : RtPre rt S σ0 m0) (hF : 80 ≤ S) (hgot : GotApart (reg m0 .rdi) 24)
    (hres : ∀ p, InRange (reg m0 .rdi) 24 p → (m0.dmem.get? p).isSome ∧ ¬σ0.own p) {tx : List UInt8}
    (hA : AtI k m0 σ0 S cC (fun g d ↦ (g 25).setWidth 8 = 0#8 ∧
      ∃ σ b, b.text = tx ∧ Bf rt σ0 m0 σ b d ∧ g 26 = BitVec.ofNat 64 b.cap ∧ g 27 = b.ptr ∧
        g 28 = BitVec.ofNat 64 b.text.length) g st) :
    Eventually tr (fun st' ↦ st'.pc = retOf m0 ∧ rspOf st'.data = rspOf m0 + 8#64 ∧
      FormatInnerPost rt S σ0 tx m0 st'.data) st := by
  obtain ⟨hal, σ, b, rfl, hb, h26, h27, h28⟩ := hA.p
  refine walkV hp hA (cuts := [113]) (jt := jumpTable code) wC ⟨trivial, trivial, trivial⟩ ⟨?_, ?_, trivial⟩
  · intro st1 ⟨_, hc, _⟩
    exact absurd ((okTst (env := cC.envAt k g st.data) (x := .var 25) hal).symm.trans hc.1) (by decide)
  · intro st1 ⟨hm, _, hpc⟩
    obtain ⟨h1, h2, h3, h4⟩ := exitR hrt hF hA.toAt2 rfl rfl hm hpc (lim := [(0, 0, 80), (1, 0, 24)]) (by decide +kernel)
      (by decide +kernel)
    have hW : ∀ r ∈ [1], ∀ q n, (cC.regions g)[r]? = some (q, n) → GotApart q n := by
      intro r hr q n hq
      rw [List.mem_singleton] at hr
      subst hr
      have h := (reg1 hA.toAt2 rfl).symm.trans hq
      rw [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact hgot
    have hb1 := hb.leaf hrt hF hA rfl rfl hm hW (lim := [(0, 0, 80), (1, 0, 24)]) (by decide +kernel) rfl
    have w0 := wordAt_at hm (reg1 hA.toAt2 rfl) (off := 0) (v := .var 26) (by decide) (by decide +kernel)
    have w8 := wordAt_at hm (reg1 hA.toAt2 rfl) (off := 8) (v := .var 27) (by decide) (by decide +kernel)
    have w16 := wordAt_at hm (reg1 hA.toAt2 rfl) (off := 16) (v := .var 28) (by decide) (by decide +kernel)
    rw [show (Sym.var 26).eval (cC.envAt k g st.data) = _ from h26, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by have := hb.lt; omega), BitVec.add_zero] at w0
    rw [show (Sym.var 27).eval (cC.envAt k g st.data) = _ from h27] at w8
    rw [show (Sym.var 28).eval (cC.envAt k g st.data) = _ from h28, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by have := hb.lt; have := hb.le; omega)] at w16
    refine .done _ ⟨h1, h2, hb1.df, σ, b.blk, b.cap, b.ptr, ⟨h3, hb1.rt.1.1.1, hb1.rt.1.1.2.1, ?_, ?_, hb1.rt.1.1.2.2, hb1.rt.1.2⟩, ?_,
      ⟨w0, w8, w16, hb1.le, hb1.lt, hb1.ne, hb1.bytes⟩, ?_, hb1.live, ?_, hb1.hole⟩
    · exact h4.mono fun p h ↦ h.imp_right fun h ↦ h.imp_right fun h ↦ h.imp_left fun h ↦ h.resolve_right not_false
    · exact fun p h ↦ (hb1.rt.2 p h).imp_right fun h ↦ h.imp_right False.elim
    · intro p h ho
      obtain ⟨hmp, hno⟩ := hres p h
      rcases hb1.rt.2 p ho with h | h | h
      · exact hno h
      · unfold Unm at h
        rw [Option.isNone_iff_eq_none.mp h] at hmp
        cases hmp
      · exact h
    · by_cases h0 : b.cap = 0
      · exact .inl ⟨h0, ite_eq_left h0⟩
      · exact .inr ⟨h0, ite_eq_right h0⟩
    · intro x hx
      have hc0 : b.cap ≠ 0 := fun h0 ↦ by
        rw [SBuf.blk, ite_eq_left h0] at hx
        cases hx
      rw [SBuf.blk, ite_eq_right hc0, List.mem_singleton] at hx
      subst hx
      have hl : (b.ptr, b.cap) ∈ σ.live := by
        rw [hb1.live, SBuf.blk, ite_eq_right hc0]
        exact List.mem_cons_self
      obtain ⟨hm1, hm2, -⟩ := hb1.rt.1.1.2.1.2.2 _ hl
      refine ⟨hm1, hm2, fun i hi ↦ ⟨?_, hb1.rt.1.1.2.1.1 _ hl i hi, ?_⟩⟩
      · exact (hb1.buf _ (inRange_add hi)).imp_right .inl
      · exact own_off hrt (Y := fun _ ↦ False) (fun _ h ↦ h.elim) ((hb1.buf _ (inRange_add hi)).imp_right .inl)

/-- **`format_inner` meets its contract**, given `write`'s and `malloc`'s with 80 bytes less of stack, where
what it uses is in the view. -/
public theorem inner_spec {tr : Steps} [TakesV tr]
    {Sm : Nat} (hp : NativeRustcX64.Placed code k) (hS : Sf + 80 ≤ S) (hSm : Sm + 80 ≤ S) (hlib : LibV tr rt Sm σ0.live)
    (hwr : ∀ σ a b, WSpec tr writeSym rt Sf σ σ0.live a b (fmtText ps ts) (WritePre rt Sf σ σ0.live a b ps xs ts)) :
    SpecOr tr (FStop (fmtTemplate ps).length (fmtText ps ts).length) (Kraken.label! fmtInnerLabel)
      (fun m ↦ FormatInnerPre rt S σ0 ps xs ts m ∧ FmtUse S σ0 m (fmtRegs ps xs m)) (FormatInnerPost rt S σ0 (fmtText ps ts)) := by
  intro m0 ⟨hpre, hu⟩
  obtain ⟨hrt, hdf, hev, hok, hlt, hn, htm, har, hc, ⟨o1, o2, o3, o4, o5⟩, hr⟩ := hpre
  have hF : 80 ≤ S := by omega
  have h5 := hrt.1.1
  have h6 := hrt.1.2.1
  rw [show Kraken.label! fmtInnerLabel = Host.addrOf k from hp.label (j := 0) rfl]
  -- what the call reads
  have hrd : ∀ r ∈ (reg m0 .rsi, (fmtTemplate ps).length) :: (reg m0 .rdx, 16 * xs.length) ::
      (xs.flatMap FmtArg.reads ++ fmtConstRegions), RdN S σ0 (reg m0 .rdi) e0 m0 r.1 r.2 := fun r h ↦ by
    obtain ⟨r1, r2, r3⟩ := hr r h
    refine ⟨r2, fun i hi ↦ ⟨r1 i hi, (r3 i hi).1, (r3 i hi).2.1, fun h ↦ ?_, hu.rd r h i hi⟩⟩
    rcases h with h | h
    · exact (r3 i hi).2.2 h
    · obtain ⟨j, hj, -⟩ := InRange.offset h
      exact absurd hj (Nat.not_lt_zero j)
  have hR : Rds S σ0 m0 (fmtTemplate ps).length ps xs ts :=
    { even := hev
      cnt := hn
      tl := ⟨hok, htm, hrd _ List.mem_cons_self, Nat.le_of_eq (Nat.zero_add _), hlt⟩
      ar := har
      ard := hrd (reg m0 .rdx, 16 * xs.length) (List.mem_cons_of_mem _ List.mem_cons_self)
      rds := fun r h ↦ hrd r (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ h)))
      cst := hc
      vrd := hrd (addrOf strWriteVtLabel, 32) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self))))
      drd := hrd (addrOf fmtDigitsLabel, 200) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_append_right _ List.mem_cons_self))) }
  -- the result
  have hres : ∀ p, InRange (reg m0 .rdi) 24 p → (m0.dmem.get? p).isSome ∧ ¬σ0.own p ∧ ¬scratchRet m0 S p := by
    intro p h
    refine ⟨?_, o3 p h, fun hs ↦ ?_⟩
    · obtain ⟨i, hi, rfl⟩ := InRange.offset h
      exact o1 i hi
    · rw [inRange_iff o2] at h
      rw [scratchRet_iff hrt.1] at hs
      unfold Apart at o5
      rw [rsp_sub h5] at o5
      omega
  have hmc : "malloc" ∈ runtimeSyms := by decide
  have hrs := entry_regs (m0 := m0) (F := 80) (rest := [(5, 24), (4, 1)]) (labs := [(gotLabel "malloc", 8)])
    (lw := [⟨3, 0, 8, .label "malloc"⟩]) (ret := 0) (ro := [2, 3]) (by decide)
  have hb2 : (cE.envAt k (entryG m0 80 [(gotLabel "malloc", 8)]) m0).base 2 = reg m0 .rsi :=
    base_of (r := 1) hrs (x := (reg m0 .rsi, 1)) rfl
  have hb3 : (cE.envAt k (entryG m0 80 [(gotLabel "malloc", 8)]) m0).base 3 = gotAddr "malloc" :=
    base_of (r := 2) hrs (x := (gotAddr "malloc", 8)) rfl
  obtain ⟨l, hl⟩ := fst_eq ps
  have hrd0 := hR.tl.rd.2 0 (by rw [hl]; exact Nat.succ_pos _)
  rw [BitVec.add_zero] at hrd0
  have hA : AtI k m0 σ0 S cE (fun _ d ↦ d.df = false) (entryG m0 80 [(gotLabel "malloc", 8)]) ⟨m0, Host.addrOf k⟩ := by
    refine entryV (rest := [(5, 24), (4, 1)]) (labs := [(gotLabel "malloc", 8)]) (lw := [⟨3, 0, 8, .label "malloc"⟩])
      (ret := 0) (ro := [2, 3]) (rs0 := [(reg m0 .rdi, 24), (reg m0 .rsi, 1), (gotAddr "malloc", 8)]) hrt hF
      (fun _ h ↦ h.elim) hu.stk hrs ?_ ?_ ?_ ?_ hdf
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · refine ⟨⟨Nat.succ_pos 23, o2, fun i hi ↦ ?_⟩, fun i hi ↦ View.wr_rd _ (hu.out _ (inRange_add hi))⟩
        have hp : InRange (reg m0 .rdi) 24 (reg m0 .rdi + BitVec.ofNat 64 i) := inRange_add hi
        obtain ⟨r1, r2, r3⟩ := hres _ hp
        show ¬Out σ0 S 80 _ m0 (reg m0 .rdi + BitVec.ofNat 64 i) ∧ _
        refine ⟨fun h ↦ ?_, r3⟩
        rcases h with h | h | h | h
        · exact r2 h
        · rw [below_iff hrt.1 hF] at h
          exact r3 ((scratchRet_iff hrt.1).mpr (by omega))
        · exact h
        · unfold Unm at h
          rw [Option.isNone_iff_eq_none.mp h] at r1
          cases r1
      · refine ⟨⟨Nat.succ_pos 0, by show (reg m0 .rsi).toNat + 1 ≤ 2 ^ 64; omega, fun i hi ↦ ?_⟩, fun i hi ↦ by
          obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
          rw [BitVec.add_zero]
          exact hrd0.2.2.2.2⟩
        obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
        rw [BitVec.add_zero]
        exact ⟨rd_out hrt.1 hF hrd0, hrd0.2.2.1⟩
      · exact own_gotV hrt hF (fun _ h ↦ h.elim) hmc
    · intro r r' x x' hro hne h h'
      obtain rfl : r = 0 := by
        have hlt : r < 3 := (List.getElem?_eq_some_iff.mp h).1
        have : r + 1 ∉ [2, 3] := hro
        simp only [List.mem_cons, List.not_mem_nil, or_false] at this
        omega
      obtain rfl : (reg m0 .rdi, 24) = x := Option.some.inj h
      rcases r' with _ | _ | _ | r'
      · exact absurd rfl hne
      · obtain rfl : (reg m0 .rsi, 1) = x' := Option.some.inj h'
        refine ProverAsm.Bus.X64.LayoutTables.apart_of_pt (Nat.succ_pos 23) (Nat.succ_pos 0) fun i hi j hj he ↦ ?_
        obtain rfl : j = 0 := Nat.lt_one_iff.mp hj
        have he' : reg m0 .rdi + BitVec.ofNat 64 i = reg m0 .rsi := he.trans (BitVec.add_zero _)
        exact hrd0.2.2.2.1 (.inl (he' ▸ inRange_add hi))
      · obtain rfl : (gotAddr "malloc", 8) = x' := Option.some.inj h'
        exact got_apart (Nat.succ_pos 23) o4 hmc
      · cases h'
    · intro r x hro h i hi
      obtain rfl : r = 0 := by
        have hlt : r < 3 := (List.getElem?_eq_some_iff.mp h).1
        have : r + 1 ∉ [2, 3] := hro
        simp only [List.mem_cons, List.not_mem_nil, or_false] at this
        omega
      obtain rfl : (reg m0 .rdi, 24) = x := Option.some.inj h
      exact hu.out _ (inRange_add hi)
    · intro w hwm i hi
      rw [List.mem_singleton] at hwm
      subst hwm
      show m0.dmem.get? ((cE.envAt k (entryG m0 80 [(gotLabel "malloc", 8)]) m0).base 3 + BitVec.ofNat 64 (0 + i)) = _
      rw [hb3, Nat.zero_add]
      exact ProverAsm.Bus.X64.LayoutTables.GotSlots.byte hrt.2.2.2.2.1 hmc hi
  have hs0 : ∀ g : Nat → BitVec 64, g 29 = reg m0 .rsi → Sc rt σ0 m0 g m0 := fun g h ↦
    ⟨hdf, ⟨⟨⟨hrt.2.1, hrt.2.2.1, hrt.2.2.2.2.1⟩, rfl, rfl⟩, fun _ h ↦ .inl h⟩, HoleKept.refl m0, h⟩
  have hq : (Sym.ptr 2 0).eval (cE.envAt k (entryG m0 80 [(gotLabel "malloc", 8)]) m0) = reg m0 .rsi := by
    show (cE.envAt k (entryG m0 80 [(gotLabel "malloc", 8)]) m0).base 2 + BitVec.ofInt 64 0 = _
    rw [hb2]
    exact BitVec.add_zero _
  have hs1 : ∀ {Sy : SState} {st1 : MachineState} {g' : Nat → BitVec 64},
      Match (cE.envAt k (entryG m0 80 [(gotLabel "malloc", 8)]) m0) Sy st1.data →
      writesWithin Sy [(0, 0, 80)] = true → g' 29 = reg m0 .rsi → Sc rt σ0 m0 g' st1.data := fun hm hw hg ↦
    (hs0 (fun _ ↦ reg m0 .rsi) rfl).leaf hrt hF (P := fun _ d ↦ d.df = false)
      (g := entryG m0 80 [(gotLabel "malloc", 8)]) (st := ⟨m0, Host.addrOf k⟩) hA rfl rfl hm hw rfl hg
  have hb : ((Sym.un (.zext .W8) .W32 (.load 2 0 1)).eval
      (cE.envAt k (entryG m0 80 [(gotLabel "malloc", 8)]) m0)).toNat = (fst ps).toNat := by
    refine zb (x := .load 2 0 1) (load_byte ?_) (fst ps).toNat_lt
    rw [hb2]
    have h := htm
    rw [hl] at h
    have h1 := h 0 (Nat.succ_pos _)
    rw [BitVec.add_zero] at h1
    exact h1
  have hz := tst0 hb (fst ps).toNat_lt
  -- from the buffer on
  have fin : ∀ {g : Nat → BitVec 64} {st : MachineState}, AtI k m0 σ0 S cW (WQ rt σ0 m0 (fmtTemplate ps).length) g st →
      Eventually tr (fun st' ↦ (st'.pc = retOf m0 ∧ rspOf st'.data = rspOf m0 + 8#64 ∧
        FormatInnerPost rt S σ0 (fmtText ps ts) m0 st'.data) ∨ FStop (fmtTemplate ps).length (fmtText ps ts).length st') st := fun h ↦
    Eventually.bindR (stepW hp hrt hS hR hu hwr h) fun _ h ↦ by
      rcases h with ⟨_, h⟩ | h
      · exact Eventually.monoR (stepC hp hrt hF o4 (fun p h ↦ ⟨(hres p h).1, (hres p h).2.1⟩) h) fun _ ↦ .inl
      · exact .done _ (.inr h)
  refine walkV hp hA (cuts := [33, 78, 88]) (jt := jumpTable code) wE ⟨trivial, trivial, trivial, trivial⟩
    ⟨?_, ?_, ?_, trivial⟩
  · intro st1 ⟨hm, _, hpc⟩
    exact Eventually.bindR (stepK hp hrt hF (nextV (B := cK) hA hm hpc (σs := sE) (lim := [(0, 0, 80)])
      (by decide +kernel) rfl rfl (by decide +kernel) (hs1 hm (by decide +kernel) hq))) fun _ ⟨_, h⟩ ↦ fin h
  · intro st1 ⟨hm, hc, hpc⟩
    have hne : ps ≠ [] := fun h ↦ of_decide_eq_false (hz.symm.trans hc.1) ((fst_zero hok).mpr h)
    obtain ⟨p, ps', rfl⟩ := List.exists_cons_of_ne_nil hne
    refine Eventually.bindR (stepB hp hrt hF (p := p) (ps := ps') (M := (fmtTemplate (p :: ps')).length)
      (nextV (B := cB) hA hm hpc (σs := sE) (lim := [(0, 0, 80)]) (by decide +kernel) rfl rfl (by decide +kernel) ⟨hs1 hm (by decide +kernel) hq, ?_, hb⟩))
      fun _ ⟨_, h⟩ ↦ Eventually.bindR (scan hp hrt hF ps' h) fun _ ⟨_, h⟩ ↦
        Eventually.bindR (stepZ hp hrt hF h) fun _ ⟨_, h⟩ ↦ ?_
    · show Tl S σ0 m0 _ (p :: ps') ((Sym.ptr 2 0).eval (cE.envAt k (entryG m0 80 [(gotLabel "malloc", 8)]) m0)) 0#64
      rw [hq]
      exact hR.tl
    · refine Eventually.bindR (stepM (n := (fmtText (p :: ps') ts).length) hp hrt hSm hlib hu h) fun _ h ↦ ?_
      rcases h with ⟨_, h⟩ | h
      · exact fin h
      · exact .done _ (.inr h)
  · -- an odd RDX: one string, not a list of arguments
    intro st1 ⟨_, hc, _⟩
    have hx : ((Sym.var 3).eval (cE.envAt k (entryG m0 80 [(gotLabel "malloc", 8)]) m0)).toNat % 2 = 0 := by
      rw [show (Sym.var 3).eval (cE.envAt k (entryG m0 80 [(gotLabel "malloc", 8)]) m0) = reg m0 .rdx from
        hA.fixed.regs .rdx]
      exact hev
    have hc' : (!(SBool.cmp .eq .W8 (.bin .and .W8 (.var 3) (.lit 1)) (.lit 0)).eval
        (cE.envAt k (entryG m0 80 [(gotLabel "malloc", 8)]) m0)) = true := (Bool.not_eq_true' _).mpr hc.1
    exact absurd ((evenTst hx).symm.trans hc') (by decide)

end

#guard_axioms inner_spec

end ProverAsm.Runtime.X64.Fmt.Inner
