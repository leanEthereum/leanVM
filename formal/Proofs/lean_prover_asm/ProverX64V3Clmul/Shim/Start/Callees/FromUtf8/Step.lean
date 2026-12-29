module

public import ProverX64V3Clmul.Shim.Start.Callees.FromUtf8.Loop

/-!
# `from_utf8`'s loop: its nodes, its measure, and a character's step

The loop's cuts as nodes (`Nd`), each with its facts (`fact`) and a measure (`μ`) that each step
lowers: `8 (n - i)` plus a rank, the head's and `.LBB86_4`'s rank by whether byte `i` is ASCII (a
non-ASCII byte at the head goes on to a character's check, an ASCII one to the word loop; the ASCII
loop back to the head only at a non-ASCII byte). `Q`: an end, `ok` with `validateUTF8` true or
`err` with it false.

`byte_step`: from `.LBB86_4` with a window of `K` bytes, given its walk's edges (`Walks.lean`)
and each leaf's outcome (`Outc`, the walk's conditions read as the bytes' values): a character
core rejects to `err`; one it accepts, of width `c`, to the head at `i + c`; an ASCII byte to the
head at `i + 1` or to the word loop at `i`.
-/

namespace ProverX64V3Clmul.Shim.Start.FromUtf8

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Statement
open ProverX64V3Clmul.Shim.Start (out)
open ProverX64V3Clmul.Isa.ConvertsFromUtf8 (code)

@[expose] public section

/-- The loop's nodes. -/
inductive Nd
  | head
  | byte (k : Nat)
  | blk
  | blkRd
  | asc

/-- A node's cut. -/
def node : Nd → Cut2
  | .head => head
  | .byte k => byte k
  | .blk => blk
  | .blkRd => blkRd
  | .asc => asc

/-- A node's facts. -/
def fact (bs : List UInt8) (m0 : MachineData) : Nd → (Nat → BitVec 64) → MachineData → Prop
  | .head => LP bs m0
  | .byte k => ByteP k bs m0
  | .blk => LP bs m0
  | .blkRd => fun g d ↦ WinP 16 bs m0 g d ∧ (g 19).toNat + 15 < bs.length
  | .asc => WinP 1 bs m0

/-- Byte `i`'s value, `0` past the end. -/
abbrev bAt (bs : List UInt8) (i : Nat) : Nat := bt (ba bs) i

/-- **The measure**: `8 (n - i)` plus the node's rank. -/
def μ (bs : List UInt8) : Nd → (Nat → BitVec 64) → Nat
  | .head, g => if bs.length ≤ (g 19).toNat then 0
      else 8 * (bs.length - (g 19).toNat) + if 0x80 ≤ bAt bs (g 19).toNat then 1 else 7
  | .byte _, g => 8 * (bs.length - (g 19).toNat) + if 0x80 ≤ bAt bs (g 19).toNat then 0 else 6
  | .blk, g => 8 * (bs.length - (g 19).toNat) + 5
  | .blkRd, g => 8 * (bs.length - (g 19).toNat) + 4
  | .asc, g => 8 * (bs.length - (g 19).toNat) + 3

section
variable [Host]

/-- **An end**: `ok` with core's `validateUTF8` true, `err` with it false. -/
def Q (k : Nat) (bs : List UInt8) (m0 : MachineData) (st : MachineState) : Prop :=
  (∃ g, At2 k m0 24 NoOut NoH ok (EndP true bs m0) g st) ∨
    ∃ g, At2 k m0 24 NoOut NoH err (EndP false bs m0) g st

/-- A step's end: `Q`, or a node below the measure `b`. -/
def Next (k : Nat) (bs : List UInt8) (m0 : MachineData) (b : Nat) (st : MachineState) : Prop :=
  Q k bs m0 st ∨ ∃ j g, At2 k m0 24 NoOut NoH (node j) (fact bs m0 j) g st ∧ μ bs j g < b

end

/-! ## Leaves -/

theorem retOk_of [Host] {env : Env} {k : Nat} {A : Cut2} {lf : Leaf} (h : edgeChk A lf = true) :
    lf.stop.RetOk env k := by
  obtain ⟨cs, S, stop⟩ := lf
  cases stop <;> trivial

theorem wr_of_edge {σ : List (Nat × Sym)} {A B : Cut2} {p : Nat} {L : SState}
    (h : edgeOk2 σ A B p L lim = true) : writesWithin L lim = true := by
  simp only [edgeOk2, Bool.and_eq_true] at h
  exact h.1.1.2

theorem regions0 [Kraken.Labels] {c : Cut2} (h0 : c.rs[0]? = some (17, 32)) {g : Nat → BitVec 64}
    {d : MachineData} {k : Nat} [Host] :
    (c.envAt k g d).regions[0]? = some (g 17, 32) := by
  show (c.regions g)[0]? = _
  rw [Cut.regions_get, h0]; rfl

section
variable [Host] {k S : Nat} {bs : List UInt8} {m0 : MachineData} {A : Cut2}
  {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
  {L : SState}

/-- **The frame across a walk**: memory still changed only in the frame. -/
theorem fr_next (hpre : StartK.FromUtf8Pre S bs m0) (hA : At2 k m0 24 NoOut NoH A P g st)
    (hA0 : A.rs[0]? = some (17, 32)) (hfr : Fr m0 st.data)
    (hm : Match (A.envAt k g st.data) L st'.data) (hw : writesWithin L lim = true) :
    Fr m0 st'.data := by
  have h := hm.sameOutside_within hA.wf hw
  have hS0 := hpre.2.1.1
  have hS := hpre.2.2.1
  have hb17 := hA.fixed.base_eq
  have hsub24 : (rspOf m0 - BitVec.ofNat 64 24).toNat = (rspOf m0).toNat - 24 :=
    toNat_sub_of_le (rspOf m0) (BitVec.ofNat 64 24)
      (by rw [BitVec.toNat_ofNat]; exact Nat.le_trans (Nat.mod_le _ _) (by omega))
  intro a ha
  rw [← hfr a ha]
  refine h a fun ⟨q, hq, b, sz, hb, h1, h2⟩ ↦ ha ?_
  simp only [lim, fsz, List.mem_singleton] at hq
  subst hq
  rw [regions0 hA0] at hb
  simp only [Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, rfl⟩ := hb
  rw [hb17, hsub24] at h1 h2
  simp only at h1 h2
  unfold InRange
  rw [toNat_sub_of_le _ _ (by rw [hsub24]; omega), hsub24]
  omega

/-- `n` and `i` at a cut: RDX the bytes' count, ghost 19 the index. -/
theorem g3_eq (hpre : StartK.FromUtf8Pre S bs m0) (hA : At2 k m0 24 NoOut NoH A P g st) :
    g 3 = BitVec.ofNat 64 bs.length := by
  have h := hA.fixed.regs .rdx
  rw [show Reg64.rdx.idx = 3 from rfl] at h
  rw [h, hpre.2.2.2.2.2.2.2.1]
  exact (BitVec.ofNat_toNat _ _).trans (BitVec.setWidth_eq _) |>.symm

end

theorem g_ofNat (x : BitVec 64) : x = BitVec.ofNat 64 x.toNat :=
  ((BitVec.ofNat_toNat _ _).trans (BitVec.setWidth_eq _)).symm


/-! ## Edges to the loop's cuts and to the ends -/

theorem adv_eval [Kraken.Labels] {S : SState} {c : Nat} (h : advOf S = some c) (env : Env) :
    ((S.reg .rax).getD (.lit 0)).eval env = env.vars 19 + BitVec.ofNat 64 c := by
  unfold advOf at h
  split at h <;> simp_all [Sym.eval, BinOp.apply, BitVec.add_comm]

/-- RAX at a leaf that moved the index by `c`, below `n < 2 ^ 63`. -/
theorem adv_toNat [Kraken.Labels] {L : SState} {c : Nat} (h : advOf L = some c) {env : Env}
    {g : Nat → BitVec 64} (hv : env.vars 19 = g 19) {n : Nat} (hc : (g 19).toNat + c ≤ n)
    (hn : n < 2 ^ 63) : (((L.reg .rax).getD (.lit 0)).eval env).toNat = (g 19).toNat + c := by
  rw [adv_eval h, hv]
  exact toNat_add_ofNat _ _ (Nat.lt_of_le_of_lt hc (Nat.lt_trans hn (by decide)))

theorem geq_eval [Kraken.Labels] {env : Env} {j1 j2 a b : Nat}
    (h1 : env.vars j1 = BitVec.ofNat 64 a) (h2 : env.vars j2 = BitVec.ofNat 64 b) (ha : a < 2 ^ 64)
    (hb : b < 2 ^ 64) : (SBool.not (.cmp .ult .W64 (.var j1) (.var j2))).eval env = decide (b ≤ a) := by
  simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64, h1, h2]
  rw [BitVec.ult, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  simp only [← Nat.not_lt, decide_not]

theorem neq1_eval [Kraken.Labels] {env : Env} {i n : Nat} (h19 : env.vars 19 = BitVec.ofNat 64 i)
    (h3 : env.vars 3 = BitVec.ofNat 64 n) (hn : n < 2 ^ 63) (hi : i < n) :
    (SBool.not (.cmp .eq .W64 (.var 3) (.bin .add .W64 (.var 19) (.lit 1)))).eval env =
      decide (n ≠ i + 1) := by
  have hn' : n < 2 ^ 64 := Nat.lt_trans hn (by decide)
  have hi' : i + 1 < 2 ^ 64 := Nat.lt_of_le_of_lt hi hn'
  simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64, h3, h19]
  rw [← BitVec.ofNat_add]
  have e : (BitVec.ofNat 64 n == BitVec.ofNat 64 (i + 1)) = decide (n = i + 1) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
    constructor
    · intro h
      have := congrArg BitVec.toNat h
      rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn', Nat.mod_eq_of_lt hi'] at this
    · rintro rfl; rfl
  rw [e, decide_not]

theorem ascHigh_eval [Kraken.Labels] {env : Env} {n : Nat} (hx : env.load 2 0 1 = BitVec.ofNat 64 n)
    (hn : n < 256) : (SBool.msb .W8 (.bin .sub .W8 (.load 2 0 1) (.lit 0))).eval env = decide (128 ≤ n) := by
  simp only [SBool.eval, Sym.eval, hx]
  clear hx
  revert n
  decide +kernel

theorem word_eval [Kraken.Labels] {env : Env} :
    (SBool.cmp .eq .W64 (.bin .and .W64 (.bin .or .W64 (.load 2 8 8) (.load 2 0 8)) (.lit highs))
      (.lit 0)).eval env =
      ((env.load 2 8 8 ||| env.load 2 0 8) &&& BitVec.ofNat 64 highs == 0#64) := by
  simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64]

section
variable [Host] {k S : Nat} {bs : List UInt8} {m0 : MachineData} {A : Cut2}
  {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
  {L : SState}

/-- **A leaf's edge to a loop cut** `mk i w`, its index `i + c`: the new ghosts' index, window
and the ghosts kept, for the cut's facts `F`. -/
theorem to_loop (hpre : StartK.FromUtf8Pre S bs m0) (hA : At2 k m0 24 NoOut NoH A P g st)
    (hAd : ∀ q ∈ A.dirty, q = (0, 0, 24)) (hA0 : A.rs[0]? = some (17, 32))
    (hm : Match (A.envAt k g st.data) L st'.data) {i w c : Nat}
    (hpc : st'.pc = Host.addrOf (k + (mk i w).i))
    (he : edgeOk2 (σOf L) A (mk i w) 2 L lim = true)
    (hrax : (((L.reg .rax).getD (.lit 0)).eval (A.envAt k g st.data)).toNat = (g 19).toNat + c)
    (hwn : 0 < w → (g 19).toNat + c + w ≤ bs.length)
    {F : (Nat → BitVec 64) → MachineData → Prop}
    (hF : ∀ g' : Nat → BitVec 64, (g' 19).toNat = (g 19).toNat + c →
      g' 22 = g' Reg64.rsi.idx + g' 19 →
      g' 20 = ((L.reg .rcx).getD (.lit 0)).eval (A.envAt k g st.data) → F g' st'.data) :
    ∃ g', At2 k m0 24 NoOut NoH (mk i w) F g' st' ∧ (g' 19).toNat = (g 19).toNat + c := by
  have hlt := hpre.2.2.2.2.2.2.2.2.1
  have h19 : (gOf (σOf L) (A.envAt k g st.data) 19).toNat = (g 19).toNat + c := by
    rw [g19]; exact hrax
  have h4 : gOf (σOf L) (A.envAt k g st.data) Reg64.rsi.idx = g Reg64.rsi.idx :=
    g_low L _ (by decide)
  have h22 : gOf (σOf L) (A.envAt k g st.data) 22 =
      gOf (σOf L) (A.envAt k g st.data) Reg64.rsi.idx + gOf (σOf L) (A.envAt k g st.data) 19 := by
    rw [g22, h4]; rfl
  have h17 : gOf (σOf L) (A.envAt k g st.data) 17 = rspOf m0 - BitVec.ofNat 64 24 :=
    (g_low L _ (by decide)).trans hA.fixed.base_eq
  have hk := hA.kept.trans (hm.kept_ro hA.wf)
  refine ⟨_, edge hA hAd hA0 hm hpc rfl rfl he ?_ ?_ ?_ (hF _ h19 h22 rfl), h19⟩
  · by_cases hw : w = 0
    · subst hw
      exact fresh2_none (by simp [mk])
    · refine fresh_win hpre hk (Nat.pos_of_ne_zero hw) (hwn (Nat.pos_of_ne_zero hw)) ?_ h17
      rw [h22, h4, hA.fixed.regs .rsi, g_ofNat (gOf _ _ 19), h19]
  · by_cases hw : w = 0
    · subst hw
      intro q hq
      simp [mk] at hq
    · have hb : ((mk i w).envAt k (gOf (σOf L) (A.envAt k g st.data)) st'.data).base 2 =
          gOf (σOf L) (A.envAt k g st.data) 22 := by
        refine Env.base_eq (n := w) ?_
        show ((mk i w).regions _)[2]? = _
        rw [Cut.regions_get]
        simp [mk, hw]
      intro q hq
      have hq' : q ∈ winAl := by simpa [mk, hw] using hq
      exact al_win hb h22 q hq'
  · by_cases hw : w = 0
    · subst hw
      intro q hq
      simp [mk] at hq
    · intro q hq
      have hq' : q ∈ [(byte0, 256)] := by simpa [mk, hw] using hq
      exact bd_win q hq'

/-- **A leaf's edge to an end** `fin i`, core's `validateUTF8` `v`. -/
theorem to_fin (hpre : StartK.FromUtf8Pre S bs m0) (hA : At2 k m0 24 NoOut NoH A P g st)
    (hAd : ∀ q ∈ A.dirty, q = (0, 0, 24)) (hA0 : A.rs[0]? = some (17, 32))
    (hm : Match (A.envAt k g st.data) L st'.data) {i : Nat}
    (hpc : st'.pc = Host.addrOf (k + (fin i).i))
    (he : edgeOk2 (σOf L) A (fin i) 1 L lim = true) (hdf : st.data.df = false)
    (hfr : Fr m0 st.data) {v : Bool} (hv : (ba bs).validateUTF8 = v) :
    ∃ g', At2 k m0 24 NoOut NoH (fin i) (EndP v bs m0) g' st' := by
  have h17 : gOf (σOf L) (A.envAt k g st.data) 17 = rspOf m0 - BitVec.ofNat 64 24 :=
    (g_low L _ (by decide)).trans hA.fixed.base_eq
  have hk := hA.kept.trans (hm.kept_ro hA.wf)
  exact ⟨_, edge hA hAd hA0 hm hpc rfl rfl he
    (fresh_out hpre hk ((g_low L _ (by decide)).trans (hA.fixed.regs .rdi)) h17)
    (fun q hq ↦ by cases hq) (fun q hq ↦ by cases hq)
    ⟨hm.df.trans hdf, fr_next hpre hA hA0 hfr hm (wr_of_edge he), hv⟩⟩

end

/-! ## A character's leaves -/

theorem mem_chunk {α : Type} {a : α} {l : List α} (n : Nat) (h : a ∈ l) :
    a ∈ l.take n ∨ a ∈ l.drop n := by
  rw [← List.take_append_drop n l] at h
  exact List.mem_append.mp h


/-- **A leaf's outcome** at `.LBB86_4`, by the bytes' values (`n` the count, `i` the index, `w` to
`z` bytes `i` to `i + 3`): `err` where Rust rejects the character; the head at `i + c` where it
accepts one of width `c`, or at `i + 1` past an ASCII byte; the word loop at an ASCII byte. -/
def Outc (n i w x y z : Nat) (lf : Leaf) : Prop :=
  (lf.stop = .at 155 → 0x80 ≤ w ∧ rustW n i w x y z = none) ∧
  (lf.stop = .at 37 → w < 0x80 ∧ lf.S.reg .rax = some (.var 19) ∧
    lf.S.reg .rcx = some (.var 20)) ∧
  (lf.stop = .at 21 → lf.S.reg .rcx = some (.var 20) ∧
    ∃ c, lf.S.reg .rax = some (.bin .add .W64 (.var 19) (.lit c)) ∧
      ((0x80 ≤ w ∧ rustW n i w x y z = some c) ∨ (w < 0x80 ∧ c = 1))) ∧
  (lf.stop = .at 155 ∨ lf.stop = .at 37 ∨ lf.stop = .at 21)

/-- What a window of `K` bytes at `.LBB86_4` gives a leaf: the count `n` (RDX, ghost 3), the index
`i` (ghost 19), the window's bytes, the table's byte at the first. -/
def OutcHyp [Kraken.Labels] (K : Nat) (env : Env) (n i : Nat) (v : Nat → Nat) : Prop :=
  env.vars 3 = BitVec.ofNat 64 n ∧ env.vars 19 = BitVec.ofNat 64 i ∧ i < n ∧ n < 2 ^ 63 ∧
    (K = 4 ∨ i + K = n) ∧ (∀ o < K, env.load 2 o 1 = BitVec.ofNat 64 (v o)) ∧
    (∀ o, v o < 256) ∧ env.load 1 (v 0) 1 = BitVec.ofNat 64 (widthN (v 0))

theorem rustW_some {n i w x y z c : Nat} (h : rustW n i w x y z = some c) :
    1 ≤ c ∧ i + c ≤ n := by
  unfold rustW at h
  repeat' split at h
  all_goals first | (cases h; omega) | cases h

theorem toNat_addc {x : BitVec 64} {c n : Nat} (h : x.toNat + c ≤ n) (hn : n < 2 ^ 63) :
    (BinOp.apply .add .W64 x (BitVec.ofNat 64 c)).toNat = x.toNat + c := by
  simp only [BinOp.apply, low_W64, ext_W64]
  exact toNat_add_ofNat x c (Nat.lt_of_le_of_lt h (Nat.lt_trans hn (by decide)))

section
variable [Host] {k S : Nat} {bs : List UInt8} {m0 : MachineData} {g : Nat → BitVec 64}
  {st : MachineState}

/-- **`.LBB86_4` with a window of `K` bytes**, given its walk's edges and leaves' outcomes. -/
theorem byte_step {K : Nat} (hK0 : 0 < K) (hK4 : K ≤ 4) {lv : List Leaf}
    (hwalk : run code (jumpTable code) cuts (byte K).i (byte K).S = some lv)
    (hedge : lv.all (edgeChk (byte K)) = true)
    (houtc : ∀ lf ∈ lv, ∀ env n i v, OutcHyp K env n i v → CondsOk env lf.conds →
      Outc n i (v 0) (v 1) (v 2) (v 3) lf)
    (hp : Placed code k) (hpre : StartK.FromUtf8Pre S bs m0)
    (hA : At2 k m0 24 NoOut NoH (byte K) (ByteP K bs m0) g st) :
    Eventually (step1 Host.exe) (Next k bs m0 (μ bs (.byte K) g)) st := by
  obtain ⟨⟨⟨hdf, hfr, hile, hinv, h20⟩, hiw, h22⟩, -, -, hkk⟩ := hA.p
  have hlt := hpre.2.2.2.2.2.2.2.2.1
  have hK0' : K ≠ 0 := Nat.pos_iff_ne_zero.mp hK0
  have hrs2 : (byte K).rs[2]? = some (22, K) := by simp [mk, hK0']
  have hin : (g 19).toNat < bs.length := by omega
  have hsz : (ba bs).size = bs.length := size_ba bs
  let v : Nat → Nat := fun o ↦ bAt bs ((g 19).toNat + o)
  have hv : ∀ o, v o < 256 := fun o ↦ bt_lt _ _
  have hvo : ∀ o (ho : (g 19).toNat + o < bs.length), v o = (bs[(g 19).toNat + o]'ho).toNat := by
    intro o ho
    show bt (ba bs) _ = _
    rw [bt_of (by rw [hsz]; exact ho), getElem_ba]
  have hhyp : OutcHyp K ((byte K).envAt k g st.data) bs.length (g 19).toNat v := by
    refine ⟨g3_eq hpre hA, g_ofNat _, hin, hlt, hkk, fun o ho ↦ ?_, hv, ?_⟩
    · rw [hvo o (by omega)]
      exact load_win hpre hA rfl rfl hrs2 h22 (by omega)
    · exact load_tab hpre hA rfl rfl rfl (hv 0)
  refine At2.walk hp hA hwalk (allOf_of_forall fun lf hlf ↦ retOk_of (List.all_eq_true.mp hedge lf hlf))
    (allOf_of_forall fun lf hlf st' hh ↦ ?_)
  obtain ⟨hm, hc, hpc⟩ := hh
  have he := List.all_eq_true.mp hedge lf hlf
  obtain ⟨h155, h37, h21, hcase⟩ := houtc lf hlf _ _ _ v hhyp hc
  have hw0 : v 0 = (bs[(g 19).toNat]'hin).toNat := by rw [hvo 0 (by omega)]; rfl
  have hwb : ((ba bs)[(g 19).toNat]'(by rw [hsz]; exact hin)).toNat = v 0 := by
    rw [hw0, getElem_ba]
  have hrust : rustAt (ba bs) (g 19).toNat = rustW bs.length (g 19).toNat (v 0) (v 1) (v 2) (v 3) := by
    simp only [rustAt, hsz]; rfl
  have hk := hA.kept.trans (hm.kept_ro hA.wf)
  have h17 : gOf (σOf lf.S) ((byte K).envAt k g st.data) 17 = rspOf m0 - BitVec.ofNat 64 24 :=
    (g_low lf.S _ (by decide)).trans hA.fixed.base_eq
  rcases hcase with hs | hs | hs
  · -- A character core rejects: `err`.
    rw [hs] at hpc
    have he : edgeOk2 (σOf lf.S) (byte K) err 1 lf.S lim = true := by rw [edgeChk, hs] at he; exact he
    obtain ⟨hwh, hnone⟩ := h155 hs
    have hval : (ba bs).validateUTF8At (g 19).toNat = false := by
      rw [(char_at (by rw [hsz]; exact hin) (by rw [hwb]; exact hwh)).1, hrust, hnone]; rfl
    refine .done _ (.inl (.inr ⟨_, edge hA (dirty1 rfl) rfl hm hpc rfl rfl he
      (fresh_out hpre hk ((g_low lf.S _ (by decide)).trans (hA.fixed.regs .rdi)) h17)
      (fun q hq ↦ by cases hq) (fun q hq ↦ by cases hq)
      ⟨hm.df.trans hdf, fr_next hpre hA rfl hfr hm (wr_of_edge he),
        inv_err hinv (by rw [hsz]; exact hin) hval⟩⟩))
  · -- An ASCII byte, aligned: the word loop at `i`.
    rw [hs] at hpc
    have he : edgeOk2 (σOf lf.S) (byte K) blk 2 lf.S lim = true := by rw [edgeChk, hs] at he; exact he
    obtain ⟨hwa, hrax, hrcx⟩ := h37 hs
    have g19' : gOf (σOf lf.S) ((byte K).envAt k g st.data) 19 = g 19 := by
      rw [g19, hrax]; rfl
    have g20' : gOf (σOf lf.S) ((byte K).envAt k g st.data) 20 = g 20 := by
      rw [g20, hrcx]; rfl
    refine .done _ (.inr ⟨.blk, _, edge hA (dirty1 rfl) rfl hm hpc rfl rfl he
      (fresh2_none (by decide)) (fun q hq ↦ by cases hq) (fun q hq ↦ by cases hq)
      ⟨hm.df.trans hdf, fr_next hpre hA rfl hfr hm (wr_of_edge he), by rw [g19']; exact hile,
        by rw [g19']; exact hinv, by rw [g20']; exact h20⟩, ?_⟩)
    simp only [μ, g19']
    have : ¬ 0x80 ≤ bAt bs (g 19).toNat := by show ¬ 0x80 ≤ v 0; omega
    split <;> omega
  · -- A character core accepts, or an ASCII byte: the head at `i + c`.
    rw [hs] at hpc
    have he : edgeOk2 (σOf lf.S) (byte K) head 2 lf.S lim = true := by rw [edgeChk, hs] at he; exact he
    obtain ⟨hrcx, c, hrax, hcase⟩ := h21 hs
    have hc : 1 ≤ c ∧ (g 19).toNat + c ≤ bs.length := by
      rcases hcase with ⟨-, h⟩ | ⟨-, rfl⟩
      · exact rustW_some h
      · omega
    have g19' : (gOf (σOf lf.S) ((byte K).envAt k g st.data) 19).toNat = (g 19).toNat + c := by
      rw [g19, hrax]
      exact toNat_addc hc.2 hlt
    have g20' : gOf (σOf lf.S) ((byte K).envAt k g st.data) 20 = g 20 := by
      rw [g20, hrcx]; rfl
    have hinv' : Inv (ba bs) ((g 19).toNat + c) := by
      rcases hcase with ⟨hwh, hsome⟩ | ⟨hwa, rfl⟩
      · have hca := char_at (b := ba bs) (by rw [hsz]; exact hin) (by rw [hwb]; exact hwh)
        refine inv_step hinv (by rw [hsz]; exact hin) ?_ (hca.2 c (by rw [hrust]; exact hsome))
          (by rw [hsz]; exact hc.2)
        rw [hca.1, hrust, hsome]; rfl
      · exact ascii_run hinv 1 (by rw [hsz]; omega) fun j hj h1 h2 ↦ by
          obtain rfl : j = (g 19).toNat := by omega
          rw [hwb]; exact hwa
    refine .done _ (.inr ⟨.head, _, edge hA (dirty1 rfl) rfl hm hpc rfl rfl he
      (fresh2_none (by decide)) (fun q hq ↦ by cases hq) (fun q hq ↦ by cases hq)
      ⟨hm.df.trans hdf, fr_next hpre hA rfl hfr hm (wr_of_edge he), by rw [g19']; exact hc.2,
        by rw [g19']; exact hinv', by rw [g20']; exact h20⟩, ?_⟩)
    have hv0 : v 0 = bAt bs (g 19).toNat := rfl
    have hasc : 0x80 ≤ v 0 ∨ (v 0 < 0x80 ∧ c = 1) := by
      rcases hcase with ⟨h, -⟩ | h
      · exact .inl h
      · exact .inr h
    simp only [μ, g19']
    repeat' split
    all_goals omega

end

end

end ProverX64V3Clmul.Shim.Start.FromUtf8
