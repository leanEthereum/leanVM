module

public import ProverX64V3Clmul.Shim.StartK.FromUtf8
public import ProverX64V3Clmul.Shim.Start.Callees.FromUtf8.Conds
public import ProverX64V3Clmul.Shim.Start.Callees.FromUtf8.Model
public import Elf.X64.Sym.Cfg.EdgeFast

/-!
# `from_utf8`'s loop: the cuts' facts and what a cut's environment reads

The facts at the cuts (`ghost 19` the index `i`, `n` the bytes' count):

- `LP`: the direction flag clear, `i ≤ n`, **the invariant `Inv (ba bs) i`** (`Model.lean`), RCX
  (ghost `20`) `n - 15`;
- `WinP w`: also `i + w ≤ n` and the window's base (ghost `22`) `ptr + i`;
- `ByteP k`: `WinP k` with `k = min (n - i) 4`; `EndP v`: core's `validateUTF8` is `v`.

What a cut reads: `byte_kept` (the bytes at `ptr` and the width table are the entry's, as the
frame is the only memory the loop writes), `load_win` (a byte of the window is `bs[i + o]`),
`load_tab` (the table's byte `w` is `widthN w`), `word_ascii` (the word test `(a ||| b) &&&
0x8080808080808080 = 0` makes each of their sixteen bytes ASCII).
-/

namespace ProverX64V3Clmul.Shim.Start.FromUtf8

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Statement
open ProverX64V3Clmul.Shim.Start (out)

@[expose] public section

/-- No outer memory. -/
abbrev NoOut : BitVec 64 → Prop := fun _ ↦ False

/-- No heap part of the frame. -/
abbrev NoH : (Nat → BitVec 64) → BitVec 64 → Prop := fun _ _ ↦ False

/-- Memory changed since the entry `m0` only in the frame, the 24 bytes below the entry's RSP. -/
def Fr (m0 d : MachineData) : Prop :=
  SameOutside m0.dmem d.dmem (fun a ↦ InRange (rspOf m0 - BitVec.ofNat 64 24) 24 a)

/-- **The loop's facts**: memory changed only in the frame, ghost 19 the index `i`, at most `n`,
the invariant, RCX `n - 15`. -/
def LP (bs : List UInt8) (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  d.df = false ∧ Fr m0 d ∧ (g 19).toNat ≤ bs.length ∧ Inv (ba bs) (g 19).toNat ∧
    g 20 = BitVec.ofNat 64 (bs.length - 15)

/-- A window of `w` bytes at `ptr + i` (ghost 22), inside the bytes. -/
def WinP (w : Nat) (bs : List UInt8) (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) :
    Prop :=
  LP bs m0 g d ∧ (g 19).toNat + w ≤ bs.length ∧ g 22 = g Reg64.rsi.idx + g 19

/-- `.LBB86_4`'s window: `min (n - i) 4` bytes. -/
def ByteP (k : Nat) (bs : List UInt8) (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) :
    Prop :=
  WinP k bs m0 g d ∧ 0 < k ∧ k ≤ 4 ∧ (k = 4 ∨ (g 19).toNat + k = bs.length)

/-- At an end: memory changed only in the frame, core's `validateUTF8` is `v`. -/
def EndP (v : Bool) (bs : List UInt8) (m0 : MachineData) (_g : Nat → BitVec 64) (d : MachineData) :
    Prop :=
  d.df = false ∧ Fr m0 d ∧ (ba bs).validateUTF8 = v

theorem size_ba (bs : List UInt8) : (ba bs).size = bs.length := by
  show bs.toArray.size = _
  simp

theorem getElem_ba (bs : List UInt8) (j : Nat) (h : j < (ba bs).size) :
    (ba bs)[j] = bs[j]'(by rwa [size_ba] at h) := by
  show bs.toArray[j] = _
  simp

/-! ## Bytes -/

theorem load1 (env : Env) (r off : Nat) :
    env.load r off 1 =
      BitVec.ofNat 64 ((env.mem0.get? (env.base r + BitVec.ofNat 64 off)).getD 0).toNat := by
  have h := natOfBytes_append_single [] ((env.mem0.get? (env.base r + BitVec.ofNat 64 off)).getD 0)
  simp only [List.nil_append, List.length_nil, Nat.pow_zero, Nat.one_mul] at h
  unfold Env.load
  simp only [List.range_one, List.map_cons, List.map_nil, Nat.add_zero, ofBytes_natCast, h,
    BitVec.ofInt_natCast]
  simp [Nat.ofBytes]

section
variable [Host] {k S : Nat} {bs : List UInt8} {m0 : MachineData} {c : Cut2}
  {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}

/-- **A byte off the frame and data memory at the entry is the entry's** at a loop cut. -/
theorem kept_at (hpre : StartK.FromUtf8Pre S bs m0) (hA : At2 k m0 24 NoOut NoH c P g st)
    (hd : c.dirty = [(0, 0, 24)]) (h0 : c.rs[0]? = some (17, 32)) {a : BitVec 64}
    (hap : a.toNat < (rspOf m0).toNat - S ∨ (rspOf m0).toNat + 8 ≤ a.toNat)
    (hmap : (m0.dmem.get? a).isSome) : st.data.dmem.get? a = m0.dmem.get? a := by
  obtain ⟨-, ⟨hS0, hS1, -⟩, hS, -⟩ := hpre
  refine hA.frame _ fun hq ↦ ?_
  rcases hq with hq | hq | hq | hq
  · obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := hq
    rw [hd, List.mem_singleton] at hq
    subst hq
    have hb' : b = g 17 := by
      have := hb
      simp only [Cut.envAt, Cut.env, Env.ofMachine] at this
      rw [Cut.regions_get, h0] at this
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at this
      exact this.1.symm
    rw [hb', hA.fixed.base_eq] at h1 h2
    have e : (rspOf m0 - BitVec.ofNat 64 24).toNat = (rspOf m0).toNat - 24 := by
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    simp only at h1 h2
    rw [e] at h1 h2
    omega
  · exact hq
  · exact hq
  · unfold Unm at hq
    rw [Option.isNone_iff_eq_none.mp hq] at hmap
    cases hmap

/-- **The bytes at a loop cut** are the entry's. -/
theorem byte_kept (hpre : StartK.FromUtf8Pre S bs m0) (hA : At2 k m0 24 NoOut NoH c P g st)
    (hd : c.dirty = [(0, 0, 24)]) (h0 : c.rs[0]? = some (17, 32)) {j : Nat} (hj : j < bs.length) :
    st.data.dmem.get? (reg m0 .rsi + BitVec.ofNat 64 j) = some bs[j] := by
  have hpre' := hpre
  obtain ⟨-, ⟨hS0, -, -⟩, hS, -, -, -, hb, -, -, hnw, hap, -⟩ := hpre'
  rw [kept_at hpre hA hd h0 ?_ (by rw [hb j hj]; rfl), hb j hj]
  have hne : bs ≠ [] := fun h ↦ by simp [h] at hj
  have ha := hap hne
  unfold NoWrap at hnw
  unfold Apart at ha
  have e1 : (reg m0 .rsi + BitVec.ofNat 64 j).toNat = (reg m0 .rsi).toNat + j := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have e2 : (rspOf m0 - BitVec.ofNat 64 S).toNat = (rspOf m0).toNat - S := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  rw [e1]
  rw [e2] at ha
  omega

/-- **The width table at a loop cut** is the entry's. -/
theorem tab_kept (hpre : StartK.FromUtf8Pre S bs m0) (hA : At2 k m0 24 NoOut NoH c P g st)
    (hd : c.dirty = [(0, 0, 24)]) (h0 : c.rs[0]? = some (17, 32)) {j : Nat}
    (hj : j < utf8WidthBytes.length) :
    st.data.dmem.get? ((Kraken.label! utf8WidthLabel).toBitVec + BitVec.ofNat 64 j) =
      some utf8WidthBytes[j] := by
  have hpre' := hpre
  obtain ⟨-, ⟨hS0, -, -⟩, hS, -, -, -, -, -, -, -, -, ht⟩ := hpre'
  obtain ⟨⟨hb, -⟩, -, hnw, ha⟩ := ht _ (List.mem_singleton_self _)
  rw [kept_at hpre hA hd h0 ?_ (by rw [hb j hj]; rfl), hb j hj]
  dsimp only at hnw ha
  unfold NoWrap at hnw
  unfold Apart stackOf at ha
  have e1 : ((Kraken.label! utf8WidthLabel).toBitVec + BitVec.ofNat 64 j).toNat =
      (Kraken.label! utf8WidthLabel).toBitVec.toNat + j := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have e2 : (rspOf m0 - BitVec.ofNat 64 S).toNat = (rspOf m0).toNat - S := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  rw [e1]
  rw [e2] at ha
  omega

/-- **A byte of the window** is the bytes' `i + o`. -/
theorem load_win (hpre : StartK.FromUtf8Pre S bs m0) (hA : At2 k m0 24 NoOut NoH c P g st)
    (hd : c.dirty = [(0, 0, 24)]) (h0 : c.rs[0]? = some (17, 32)) {w : Nat}
    (h2 : c.rs[2]? = some (22, w)) (h22 : g 22 = g Reg64.rsi.idx + g 19) {o : Nat}
    (hio : (g 19).toNat + o < bs.length) :
    (c.envAt k g st.data).load 2 o 1 = BitVec.ofNat 64 (bs[(g 19).toNat + o]).toNat := by
  have hb : (c.envAt k g st.data).base 2 = g 22 := by
    refine Env.base_eq (n := w) ?_
    show (c.regions g)[2]? = _
    rw [Cut.regions_get, h2]; rfl
  rw [load1, hb, h22, hA.fixed.regs .rsi]
  have e : reg m0 .rsi + g 19 + BitVec.ofNat 64 o =
      reg m0 .rsi + BitVec.ofNat 64 ((g 19).toNat + o) := by
    rw [BitVec.add_assoc, BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  show BitVec.ofNat 64 ((st.data.dmem.get? _).getD 0).toNat = _
  rw [e, byte_kept hpre hA hd h0 hio]
  rfl

/-- **A byte of the width table** is `widthN`'s. -/
theorem load_tab (hpre : StartK.FromUtf8Pre S bs m0) (hA : At2 k m0 24 NoOut NoH c P g st)
    (hd : c.dirty = [(0, 0, 24)]) (h0 : c.rs[0]? = some (17, 32))
    (hl : c.labels = [(utf8WidthLabel, 1)]) {w : Nat}
    (hw : w < 256) :
    (c.envAt k g st.data).load 1 w 1 = BitVec.ofNat 64 (widthN w) := by
  have hb : (c.envAt k g st.data).base 1 = (Kraken.label! utf8WidthLabel).toBitVec :=
    hA.m.labels utf8WidthLabel 1 (by simp [Cut2.S, init, hl])
  have hwl : w < utf8WidthBytes.length := by rw [width_len]; exact hw
  rw [load1, hb]
  show BitVec.ofNat 64 ((st.data.dmem.get? _).getD 0).toNat = _
  rw [tab_kept hpre hA hd h0 hwl]
  have := width_table w hw
  rw [List.getElem?_eq_getElem hwl] at this
  simp only [Option.map_some, Option.some.injEq] at this
  simp [this]

end


/-! ## Edges -/

theorem dirty1 {c : Cut2} (h : c.dirty = [(0, 0, 24)]) : ∀ q ∈ c.dirty, q = (0, 0, 24) := by
  rw [h]; intro q hq; exact List.eq_of_mem_singleton hq

theorem dirty0 {c : Cut2} (h : c.dirty = []) : ∀ q ∈ c.dirty, q = (0, 0, 24) := by
  rw [h]; intro q hq; cases hq

theorem lookup_ne {α : Type} {l : List (Nat × α)} {j : Nat} (h : ∀ q ∈ l, q.1 ≠ j) :
    l.lookup j = none := by
  induction l with
  | nil => rfl
  | cons q l ih =>
    obtain ⟨a, v⟩ := q
    have ha : (j == a) = false := by
      have := h (a, v) List.mem_cons_self
      simp only [beq_eq_false_iff_ne, ne_eq]
      exact fun e ↦ this e.symm
    simp only [List.lookup, ha]
    exact ih fun q hq ↦ h q (List.mem_cons_of_mem _ hq)

theorem sv_low (S : SState) {j : Nat} (h : j < 19 ∨ 22 < j) : sv (σOf S) j = .var j := by
  unfold sv
  rw [lookup_ne]
  · rfl
  · intro q hq
    simp only [σOf, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> (dsimp only; omega)

theorem g_low [Kraken.Labels] (S : SState) (env : Env) {j : Nat} (h : j < 19 ∨ 22 < j) :
    gOf (σOf S) env j = env.vars j := by
  simp only [gOf, sv_low S h]; rfl

theorem g19 [Kraken.Labels] (S : SState) (env : Env) :
    gOf (σOf S) env 19 = ((S.reg .rax).getD (.lit 0)).eval env := rfl

theorem g20 [Kraken.Labels] (S : SState) (env : Env) :
    gOf (σOf S) env 20 = ((S.reg .rcx).getD (.lit 0)).eval env := rfl

theorem g22 [Kraken.Labels] (S : SState) (env : Env) :
    gOf (σOf S) env 22 = env.vars 4 + gOf (σOf S) env 19 := by
  show BinOp.apply .add .W64 _ _ = _
  simp only [BinOp.apply, low_W64, ext_W64]; rfl

theorem add_lit (a b : BitVec 64) (c : Nat) :
    a + (b + BitVec.ofNat 64 c) = a + b + BitVec.ofInt 64 (c : Int) := by
  rw [BitVec.ofInt_natCast, BitVec.add_assoc]

theorem zext8_lt (x : BitVec 64) : (UnOp.apply (.zext .W8) .W32 x).toNat < 256 := by
  simp only [UnOp.apply, ext, low, BitVec.toNat_setWidth, Width.bits]
  refine Nat.lt_of_le_of_lt (Nat.mod_le _ _) (Nat.lt_of_le_of_lt (Nat.mod_le _ _) ?_)
  exact Nat.mod_lt _ (by decide)

/-- A window cut's bound. -/
theorem bd_win [Kraken.Labels] {env : Env} : ∀ q ∈ [(byte0, 256)], (q.1.eval env).toNat < q.2 := by
  intro q hq
  rw [List.mem_singleton] at hq
  subst hq
  exact zext8_lt _

/-- A window cut's aliases. -/
theorem al_win [Kraken.Labels] {env : Env} (hb : env.base 2 = env.vars 22)
    (h22 : env.vars 22 = env.vars 4 + env.vars 19) :
    ∀ q ∈ winAl, q.1.eval env = env.base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  intro q hq
  simp only [winAl, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;>
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, hb, h22]
  · exact (BitVec.add_zero _).symm
  · exact add_lit _ _ 1
  · exact add_lit _ _ 2
  · exact add_lit _ _ 3

theorem toNat_add_le {b : BitVec 64} {i n : Nat} (hnw : b.toNat + n ≤ 2 ^ 64) (hi : i < n) :
    (b + BitVec.ofNat 64 i).toNat = b.toNat + i :=
  toNat_add_ofNat b i (by generalize (2 : Nat) ^ 64 = M at *; omega)

section
variable [Host] {k S : Nat} {bs : List UInt8} {m0 : MachineData} {A B : Cut2}
  {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
  {L : SState}

/-- The frame's bytes at a leaf are in its target's frame. -/
theorem cov (hAd : ∀ q ∈ A.dirty, q = (0, 0, 24)) (hA0 : A.rs[0]? = some (17, 32))
    (hBd : B.dirty = [(0, 0, 24)]) (hB0 : B.rs[0]? = some (17, 32)) (a : BitVec 64)
    (h : InLim (A.envAt k g st.data) (A.dirty ++ lim) a ∨ NoH g a) :
    InLim (B.envAt k (gOf (σOf L) (A.envAt k g st.data)) st'.data) B.dirty a ∨
      NoH (gOf (σOf L) (A.envAt k g st.data)) a := by
  rcases h with ⟨q, hq, b, sz, hb, h1, h2⟩ | h
  · have hq' : q = (0, 0, 24) := by
      rcases List.mem_append.mp hq with hq | hq
      · exact hAd q hq
      · simpa [lim, fsz] using hq
    subst hq'
    have hb' : (A.regions g)[0]? = some (b, sz) := hb
    rw [Cut.regions_get, hA0] at hb'
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb'
    obtain ⟨rfl, rfl⟩ := hb'
    refine .inl ⟨(0, 0, 24), by rw [hBd]; exact List.mem_singleton_self _, g 17, 32, ?_, h1, h2⟩
    show (B.regions _)[0]? = _
    rw [Cut.regions_get, hB0]
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, and_true]
    exact g_low L _ (by decide)
  · exact h.elim

/-- **A leaf's edge** to the cut `B` at its stop, its ghosts `σOf`. -/
theorem edge (hA : At2 k m0 24 NoOut NoH A P g st) (hAd : ∀ q ∈ A.dirty, q = (0, 0, 24))
    (hA0 : A.rs[0]? = some (17, 32)) (hm : Match (A.envAt k g st.data) L st'.data)
    (hpc : st'.pc = Host.addrOf (k + B.i)) (hBd : B.dirty = [(0, 0, 24)])
    (hB0 : B.rs[0]? = some (17, 32)) {p : Nat} (hok : edgeOk2 (σOf L) A B p L lim = true)
    (hfr : Fresh2 m0 st'.data NoOut B (gOf (σOf L) (A.envAt k g st.data)) p)
    (hal : ∀ q ∈ B.aliases, q.1.eval (B.envAt k (gOf (σOf L) (A.envAt k g st.data)) st'.data) =
      (B.envAt k (gOf (σOf L) (A.envAt k g st.data)) st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hbd : ∀ q ∈ B.bounds,
      (q.1.eval (B.envAt k (gOf (σOf L) (A.envAt k g st.data)) st'.data)).toNat < q.2)
    (hP : P' (gOf (σOf L) (A.envAt k g st.data)) st'.data) :
    At2 k m0 24 NoOut NoH B P' (gOf (σOf L) (A.envAt k g st.data)) st' :=
  hA.next hm hpc hok hfr hal hbd (cov hAd hA0 hBd hB0) hP

/-- **A window's region is new** at an edge: the bytes `[i, i + w)`. -/
theorem fresh_win (hpre : StartK.FromUtf8Pre S bs m0) {d : MachineData} (hk : Kept m0.dmem d.dmem)
    {g' : Nat → BitVec 64} {c w i : Nat} (hw : 0 < w) (hiw : i + w ≤ bs.length)
    (h22 : g' 22 = reg m0 .rsi + BitVec.ofNat 64 i) (h17 : g' 17 = rspOf m0 - BitVec.ofNat 64 24) :
    Fresh2 m0 d NoOut (mk c w) g' 2 := by
  have hpre' := hpre
  obtain ⟨-, ⟨hS0, hS1, -⟩, hS, -, -, -, hb, hlen, -, hnw, hap, -⟩ := hpre'
  have hne : bs ≠ [] := fun h ↦ by simp [h] at hiw; omega
  have ha := hap hne
  unfold NoWrap at hnw
  unfold Apart at ha
  have hw0 : w ≠ 0 := Nat.pos_iff_ne_zero.mp hw
  have hrs : (mk c w).rs = [(17, 32), (18, 256), (22, w)] := by simp [mk, hw0]
  have hro : (mk c w).ro = [1, 2] := by simp [mk, hw0]
  have hS64 : (BitVec.ofNat 64 S).toNat = S := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hS0 (rspOf m0).isLt)
  have hsub : (rspOf m0 - BitVec.ofNat 64 S).toNat = (rspOf m0).toNat - S := by
    rw [toNat_sub_of_le (rspOf m0) (BitVec.ofNat 64 S) (by rw [hS64]; exact hS0), hS64]
  have hsub24 : (rspOf m0 - BitVec.ofNat 64 24).toNat = (rspOf m0).toNat - 24 :=
    toNat_sub_of_le (rspOf m0) (BitVec.ofNat 64 24) (by rw [BitVec.toNat_ofNat]; exact Nat.le_trans (Nat.mod_le _ _) (by omega))
  have hbase : (reg m0 .rsi + BitVec.ofNat 64 i).toNat = (reg m0 .rsi).toNat + i :=
    toNat_add_le hnw (by omega)
  intro r hr b n hrb
  rw [Cut.regions_get, hrs] at hrb
  match r, hr, hrb with
  | 2, _, hrb =>
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
      Option.some.injEq, Prod.mk.injEq] at hrb
    obtain ⟨rfl, rfl⟩ := hrb
    rw [h22]
    refine ⟨fun j hj ↦ ?_, ?_, fun r2 b2 n2 hr2 hb2 hro2 ↦ ?_, fun _ _ _ h ↦ h, fun h ↦ ?_⟩
    · rw [addr_add]
      exact hk _ (by rw [hb (i + j) (by omega)]; rfl)
    · unfold NoWrap
      rw [hbase]
      generalize (2 : Nat) ^ 64 = M at *
      omega
    · rw [Cut.regions_get, hrs] at hb2
      match r2, hb2 with
      | 0, hb2 =>
        simp only [List.getElem?_cons_zero, Option.map_some, Option.some.injEq,
          Prod.mk.injEq] at hb2
        obtain ⟨rfl, rfl⟩ := hb2
        unfold Apart
        rw [hbase, h17, hsub24]
        rw [hsub] at ha
        omega
      | 1, _ =>
        rw [hro] at hro2
        exact absurd hro2 (by decide)
      | 2, _ => exact absurd rfl hr2
      | j + 3, hb2 => simp at hb2
    · simp [mk, hw0] at h
  | j + 3, _, hrb => simp at hrb

/-- **`out`'s region is new** at an edge to an end. -/
theorem fresh_out (hpre : StartK.FromUtf8Pre S bs m0) {d : MachineData} (hk : Kept m0.dmem d.dmem)
    {g' : Nat → BitVec 64} {c : Nat} (h5 : g' 5 = out m0)
    (h17 : g' 17 = rspOf m0 - BitVec.ofNat 64 24) :
    Fresh2 m0 d NoOut (fin c) g' 1 := by
  have hpre' := hpre
  obtain ⟨-, ⟨hS0, hS1, -⟩, hS, hom, honw, hoap, -⟩ := hpre'
  unfold NoWrap at honw
  unfold Apart at hoap
  have hS64 : (BitVec.ofNat 64 S).toNat = S := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hS0 (rspOf m0).isLt)
  have hsub : (rspOf m0 - BitVec.ofNat 64 S).toNat = (rspOf m0).toNat - S := by
    rw [toNat_sub_of_le (rspOf m0) (BitVec.ofNat 64 S) (by rw [hS64]; exact hS0), hS64]
  have hsub24 : (rspOf m0 - BitVec.ofNat 64 24).toNat = (rspOf m0).toNat - 24 :=
    toNat_sub_of_le (rspOf m0) (BitVec.ofNat 64 24) (by rw [BitVec.toNat_ofNat]; exact Nat.le_trans (Nat.mod_le _ _) (by omega))
  intro r hr b n hrb
  rw [Cut.regions_get] at hrb
  match r, hr, hrb with
  | 1, _, hrb =>
    simp only [fin, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
      Option.some.injEq, Prod.mk.injEq] at hrb
    obtain ⟨rfl, rfl⟩ := hrb
    have h5' : g' Reg64.rdi.idx = out m0 := h5
    rw [h5']
    refine ⟨fun j hj ↦ hk _ (hom j hj), honw, fun r2 b2 n2 hr2 hb2 _ ↦ ?_, fun _ _ _ h ↦ h,
      fun h ↦ by simp [fin] at h⟩
    rw [Cut.regions_get] at hb2
    match r2, hb2 with
    | 0, hb2 =>
      simp only [fin, fsz, List.getElem?_cons_zero, Option.map_some, Option.some.injEq,
        Prod.mk.injEq] at hb2
      obtain ⟨rfl, rfl⟩ := hb2
      unfold Apart
      rw [h17, hsub24]
      rw [hsub] at hoap
      omega
    | 1, _ => exact absurd rfl hr2
    | j + 2, hb2 => simp [fin] at hb2
  | j + 2, _, hrb => simp [fin] at hrb

end

/-! ## The word test -/

theorem highs_bit : ∀ t < 8, (BitVec.ofNat 64 highs).getLsbD (8 * t + 7) = true := by
  decide +kernel

theorem lt128_of_bit7 : ∀ z < 256, z.testBit 7 = false → z < 128 := by decide +kernel

/-- **The word test**: no high bit in `a ||| b` makes each byte of `a` and `b` ASCII. -/
theorem word_ascii {a b : BitVec 64} (h : (a ||| b) &&& BitVec.ofNat 64 highs = 0#64) {t : Nat}
    (ht : t < 8) : (byteOf a t).toNat < 128 ∧ (byteOf b t).toNat < 128 := by
  have hbit := congrArg (fun x : BitVec 64 ↦ x.getLsbD (8 * t + 7)) h
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, highs_bit t ht, Bool.and_true,
    BitVec.getLsbD_zero, Bool.or_eq_false_iff] at hbit
  have one : ∀ x : BitVec 64, x.getLsbD (8 * t + 7) = false → (byteOf x t).toNat < 128 := by
    intro x hx
    unfold byteOf
    rw [UInt8.toNat_ofNat']
    refine lt128_of_bit7 _ (Nat.mod_lt _ (by decide)) ?_
    rw [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
    simp only [show 7 < 8 from by decide, decide_true, Bool.true_and]
    rw [show 7 + 8 * t = 8 * t + 7 by omega, BitVec.testBit_toNat]
    exact hx
  exact ⟨one a hbit.1, one b hbit.2⟩

end

end ProverX64V3Clmul.Shim.Start.FromUtf8
