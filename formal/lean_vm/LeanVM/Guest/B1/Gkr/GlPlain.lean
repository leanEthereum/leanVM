/-
  LeanVM.Guest.B1.Gkr.GlPlain

  The radix-four layers' dispatch reads, but by its token loads, only the stream's words and `verify_bus_gkr`'s
  buffers off their token cells.
-/

module

public import LeanVM.Guest.B1.Gkr.GlKS
public import LeanVM.Guest.B1.Gkr.GlsEvery
public import LeanVM.Guest.B1.Gkr.VbgAccs
public import LeanVM.Guest.B1.Gkr.VbgLay
public import LeanVM.Guest.B1.Common.PlainKid
import LeanVM.Guest.B1.Gkr.VbgHp
import LeanVM.Guest.B1.Tables.VtLoopKSpec
import LeanVM.Guest.Bridge.Pair
import LeanVM.Guest.B1.Common.Find
import LeanVM.Guest.Value.FieldBits
import Mathlib.Tactic.Ring

/-!
# The layers' plain reads

`verify_bus_gkr`'s buffers from `b` hold its token cells at the offsets `gkOffs` (multiples of `6` in `layers`, of
`3` past `rounds`' base, `gkOffs_cells`); `GkOwn d x`: an offset of its buffers off them; `GkReg d b ec n`: the stream's
`n` words from `ec` or such a cell.

* `plainLdOk`, `node_plain_of_chk`: a function whose body's atoms are token loads or loads a test passes, with no
  heap hint or `frameAddr`, reads but by its token loads only through the loads the test passes, at every valuation;
* `gl_vals`, `gl_node_reads`: a layer reads its slot and the next one off their tokens, the stream at its cursors, its
  point rows and its first and last records off their tokens; `glLoop_node_reads`: an iteration of its loop, its two
  records off their tokens, the stream at its cursor and its rows (`gl_plain_chk`, by the kernel);
* `glLoop_everyP`, `gl_everyP`, `glcLs_readsIn`: so do every node of a layer's tree and of the dispatch's re-chosen
  tree (`gls_every`), the dispatch's callees placing nothing and reading nothing (`gls_plain_chk`).
-/

namespace LeanVM.Guest.B1.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.EndExec

@[expose] public section

/-! ## The token cells -/

theorem vbg_offs (d : ℕ) : vbgES d 0 = 6 * (d + 2) ∧ vbgER d 0 = 6 * (d + 2) + 66 ∧
    vbgEP d 0 = 6 * (d + 2) + 66 + 3 * gkRecCount d ∧ vbgEV d 0 = vbgEP d 0 + (d / 2 + 2) * 40 + 99 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [vbgEV, vbgEM, vbgEB, vbgEO, vbgEP, vbgER, vbgES] <;> omega

theorem vbgEP_eq (d b : ℕ) : vbgEP d b = b + vbgEP d 0 := by
  simp only [vbgEP, vbgER, vbgES]; omega

theorem vbgEV_eq (d b : ℕ) : vbgEV d b = b + vbgEV d 0 := by
  simp only [vbgEV, vbgEM, vbgEB, vbgEO, vbgEP, vbgER, vbgES]; omega

/-- The token cells' offsets: multiples of `6` in `layers`, of `3` past `rounds`' base. -/
theorem gkOffs_cells : ∀ d < 33, 1 ≤ d → ∀ o ∈ gkOffs d, (o < 6 * (d + 2) ∧ o % 6 = 0) ∨
    (vbgER d 0 ≤ o ∧ o < vbgEP d 0 ∧ (o - vbgER d 0) % 3 = 0) := by
  decide +kernel

/-- **An offset past `layers` of `verify_bus_gkr`'s buffers off its token cells**: a `layers` word off a slot's token,
a `gkr_sizes` word, a round record's word off its token, a point row's or a later buffer's word. -/
def GkOwn (d x : ℕ) : Prop :=
  (x < vbgES d 0 ∧ x % 6 ≠ 0) ∨ (vbgES d 0 ≤ x ∧ x < vbgER d 0) ∨
    (vbgER d 0 ≤ x ∧ x < vbgEP d 0 ∧ (x - vbgER d 0) % 3 ≠ 0) ∨ (vbgEP d 0 ≤ x ∧ x < vbgEV d 0 + 3)

/-- **Where `verify_bus_gkr`'s callees read**: the stream's `n` words from `ec`, or a cell of its buffers from `b`
off their token cells. -/
def GkReg (d b ec n i : ℕ) : Prop := (ec ≤ i ∧ i < ec + n) ∨ ∃ x, GkOwn d x ∧ i = b + x

/-- An offset off the token cells is none of them, within the buffers. -/
theorem gkOwn_off {d x : ℕ} (hd1 : 1 ≤ d) (hd : d ≤ 32) (h : GkOwn d x) : x ∉ gkOffs d ∧ x < vbgEV d 0 + 3 := by
  obtain ⟨e1, e2, e3, e4⟩ := vbg_offs d
  refine ⟨fun hx => ?_, by rcases h with h | h | h | h <;> omega⟩
  rcases gkOffs_cells d (by omega) hd1 x hx with ⟨a1, a2⟩ | ⟨a1, a2, a3⟩ <;> rcases h with h | h | h | h <;> omega

/-! ## Reads through checked loads -/

/-- A hint writes no heap word. -/
def hintNoHeap : Hint → Bool
  | .witness _ (.heap ..) | .bits _ _ _ (.heap ..) | .bitsExp _ _ (.heap ..)
  | .digitsExp _ _ _ _ _ _ (.heap ..) | .windowsExp _ _ _ _ (.heap ..) | .log2Ceil (.heap ..) _ _ _ => false
  | _ => true

theorem heapAddrs_of_noHeap {h : Hint} (hh : hintNoHeap h = true) (σ : Val) : h.heapAddrs σ = [] := by
  cases h with
  | witness _ d => cases d <;> simp_all [hintNoHeap, Hint.heapAddrs, Dest.heapAddrs]
  | bits _ _ _ d => cases d <;> simp_all [hintNoHeap, Hint.heapAddrs, Dest.heapAddrs]
  | bitsExp _ _ d => cases d <;> simp_all [hintNoHeap, Hint.heapAddrs, Dest.heapAddrs]
  | digitsExp _ _ _ _ _ _ d => cases d <;> simp_all [hintNoHeap, Hint.heapAddrs, Dest.heapAddrs]
  | windowsExp _ _ _ _ d => cases d <;> simp_all [hintNoHeap, Hint.heapAddrs, Dest.heapAddrs]
  | log2Ceil d _ _ _ => cases d <;> simp_all [hintNoHeap, Hint.heapAddrs, Dest.heapAddrs]
  | _ => rfl

/-- An atom is a token load, a load `ok` passes, a hint writing no heap word, or no load, hint or `frameAddr`. -/
def plainLdOk (tkf : V → Bool) (ok : V → ℕ → Bool) : Atom → Bool
  | .load d q off => tkf d || ok q off
  | .hint h => hintNoHeap h
  | .frameAddr .. => false
  | _ => true

/-- A plain read of an atom `plainLdOk` passes is through a load `ok` passes. -/
theorem plainAddrs_of_ok {tkf : V → Bool} {ok : V → ℕ → Bool} {σ : Val} {a : Atom} (h : plainLdOk tkf ok a = true)
    {A : K} (hA : A ∈ (Ev.atom a).plainAddrs tkf σ) :
    ∃ q off, ok q off = true ∧ A = (σ q).limb 0 * addressOfIndex off := by
  cases a with
  | load d q off =>
    cases hd : tkf d
    · simp only [plainLdOk, hd, Bool.false_or] at h
      simp only [Ev.plainAddrs, hd, Bool.false_eq_true, ↓reduceIte, List.mem_singleton, ldAddr] at hA
      exact ⟨q, off, h, hA⟩
    · simp [Ev.plainAddrs, hd] at hA
  | hint hh => simp [Ev.plainAddrs, heapAddrs_of_noHeap (by simpa [plainLdOk] using h) σ] at hA
  | frameAddr => simp [plainLdOk] at h
  | _ => simp [Ev.plainAddrs, atomEqns] at hA

/-- **A node reads but by its token loads only through the loads `ok` passes**, at every valuation, its body's atoms
those `plainLdOk` passes. -/
theorem node_plain_of_chk {f : FnId} {fn : Fn} (hf : coreProgram.find? f = some fn) {ok : V → ℕ → Bool}
    (h : (B2C.lAtoms fn.body).all (plainLdOk (guestTk f) ok) = true) (σ : Val) :
    ∀ e ∈ (Memory.Tree.node f σ [] []).events coreProgram, ∀ A ∈ e.plainAddrs (guestTk f) σ,
      ∃ q off, ok q off = true ∧ A = (σ q).limb 0 * addressOfIndex off := by
  intro e he A hA
  simp only [Tree.events, Memory.Tree.name, Memory.Tree.val, hf] at he
  split at he
  · rename_i es vs hw
    cases e with
    | atom a => exact plainAddrs_of_ok (path_atoms_all hw h a he) hA
    | _ => simp [Ev.plainAddrs] at hA
  · simp at he

/-! ## The bodies, by the kernel -/

/-- Layer member `p`'s tail point row `tpt = t1 · x_m^8`, `t1 = .n 35 · g^(2p)` through the constant `kt`, and the
constant `kq` of its loop's first row `qr = .n 35 · g^(2p)` (`t1 = qr = .n 35` at `p = 0`). -/
def glTptL : List (ℕ × ℕ × ℕ × ℕ) := [(52, 35, 0, 0), (116, 115, 114, 104), (174, 173, 172, 162), (232, 231, 230, 220)]

/-- `glTptL` at `p`. -/
def glTpt (p : ℕ) : ℕ × ℕ × ℕ × ℕ := glTptL.getD p (0, 0, 0, 0)

/-- The atoms giving `tpt` and `qr`. -/
noncomputable def glTChk (p o : ℕ) : Bool :=
  let t := glTpt p
  let w := glVars p
  (glSp p o).contains (.mul (.n t.1) (.n t.2.1) (.n w.e)) &&
    bif p == 0 then t.2.1 == 35 && w.qr == 35 else
      [Atom.const (.n t.2.2.1) (word (2 ^ (2 * p)) 0), .mul (.n t.2.1) (.n 35) (.n t.2.2.1),
        .const (.n t.2.2.2) (word (2 ^ (2 * p)) 0), .mul (.n w.qr) (.n 35) (.n t.2.2.2)].all (glSp p o).contains

/-- A layer member's plain loads: its slot (`.n 14`) at `1 ..= 5` and the next at `13 ..= 17`, the stream at its
cursor (`.n 16`) below `8p`, its point row (`.n 35`) below `2p` and the next from `40` below `42 + 2p`, its first and
last records (`.n 36`, `lp`) at `1, 2`, the stream at the last record's cursor (`tc`) below `4 (2 - o) + 12`, the tail
point row (`tpt`) below `2 - o` and the tail challenges' (`tr`) below `2`. -/
def glLdOk (p o : ℕ) (q : V) (off : ℕ) : Bool :=
  (q == .n 14 && ((Nat.ble 1 off && Nat.ble off 5) || (Nat.ble 13 off && Nat.ble off 17))) ||
    (q == .n 16 && Nat.blt off (8 * p)) ||
    (q == .n 35 && (Nat.blt off (2 * p) || (Nat.ble 40 off && Nat.blt off (42 + 2 * p)))) ||
    ((q == .n 36 || q == .n (glVars p).lp) && (off == 1 || off == 2)) ||
    (q == .n (glVars p).tc && Nat.blt off (4 * (2 - o) + 12)) ||
    (q == .n (glTpt p).1 && Nat.blt off (2 - o)) ||
    (q == .n (glVars p).tr && Nat.blt off 2)

/-- An iteration's plain loads: its record (`.n 8`) at `1, 2` and the next at `4, 5`, the stream at its cursor
(`.n 15`) below `32`, its rows (`.n 12`, `.n 13`) below `8`. -/
def glLoopLdOk (q : V) (off : ℕ) : Bool :=
  (q == .n 8 && (off == 1 || off == 2 || off == 4 || off == 5)) || (q == .n 15 && Nat.blt off 32) ||
    ((q == .n 12 || q == .n 13) && Nat.blt off 8)

/-- **The layers' plain loads**: a member's (`glLdOk`) and its loop's (`glLoopLdOk`, its row `.n 12 = qr·y^8`). -/
noncomputable def glPlainChk (p o : ℕ) : Bool :=
  glTChk p o && (B2C.lAtoms (glMemFn (p + 4 * o)).body).all (plainLdOk (guestTk (glLayerName p o)) (glLdOk p o)) &&
    (glLSp p o).contains (.mul (.n 12) (.n 3) (.n 11)) &&
    (B2C.lAtoms (glLoopMemFn (p + 4 * o)).body).all (plainLdOk (guestTk (glLoopName p o)) glLoopLdOk)

theorem gl_plain_chk : ∀ p < 4, ∀ o < 2, glPlainChk p o = true := by decide +kernel

/-- The dispatch, its loop and the last layers read no memory word but by token loads. -/
theorem gls_plain_chk : ∀ o < 2,
    (B2C.lAtoms (glcLsBody o)).all (plainLdOk (guestTk (glcLsN o)) fun _ _ => false) = true ∧
    (B2C.lAtoms (glcLsLBody o)).all (plainLdOk (guestTk (glcLsLN o)) fun _ _ => false) = true ∧
    ∀ r < 4, (B2C.lAtoms (glcLastBody r o)).all (plainLdOk (guestTk (glcLastN r o)) fun _ _ => false) = true := by
  decide +kernel

/-! ## A layer's node and an iteration's -/

/-- **Reads in `GkReg` at a node**, for every event of its path. -/
def GkPlainAt (d b ec n : ℕ) (f : FnId) (σ : Val) : Prop :=
  ∀ e ∈ (Memory.Tree.node f σ [] []).events coreProgram, ∀ A ∈ e.plainAddrs (guestTk f) σ,
    ∃ i, A = addressOfIndex i ∧ GkReg d b ec n i

/-- `tpt`'s factor and `qr` are `.n 35 · g^(2p)`, `tpt` its factor times `e`. -/
theorem glT_vals {p o : ℕ} (hp4 : p < 4) (ho : o < 2) {rd : Reader} {σ : Val}
    (SA : ∀ a ∈ glSp p o, a.Holds rd σ) :
    σ (.n (glTpt p).2.1) = σ (.n 35) * gen ^ (2 * p) ∧ σ (.n (glVars p).qr) = σ (.n 35) * gen ^ (2 * p) ∧
      σ (.n (glTpt p).1) = σ (.n (glTpt p).2.1) * σ (.n (glVars p).e) := by
  have h := gl_plain_chk p hp4 o ho
  simp only [glPlainChk, glTChk, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨htp, hb⟩, -⟩, -⟩, -⟩ := h
  refine ⟨?_, ?_, SA _ (List.contains_iff_mem.mp htp)⟩ <;> by_cases hp0 : p = 0
  · subst hp0
    simp only [beq_self_eq_true, Bool.cond_true, Bool.and_eq_true, beq_iff_eq] at hb
    rw [hb.1, mul_zero, pow_zero, mul_one]
  · have hne : (p == 0) = false := by simpa using hp0
    rw [hne, Bool.cond_false, List.all_eq_true] at hb
    have c1 : σ (.n (glTpt p).2.2.1) = word (2 ^ (2 * p)) 0 := SA _ (List.contains_iff_mem.mp (hb _ List.mem_cons_self))
    have m1 : σ (.n (glTpt p).2.1) = σ (.n 35) * σ (.n (glTpt p).2.2.1) :=
      SA _ (List.contains_iff_mem.mp (hb _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    rw [m1, c1, B1.word_two_pow (by omega)]
  · subst hp0
    simp only [beq_self_eq_true, Bool.cond_true, Bool.and_eq_true, beq_iff_eq] at hb
    rw [hb.2, mul_zero, pow_zero, mul_one]
  · have hne : (p == 0) = false := by simpa using hp0
    rw [hne, Bool.cond_false, List.all_eq_true] at hb
    have c2 : σ (.n (glTpt p).2.2.2) = word (2 ^ (2 * p)) 0 :=
      SA _ (List.contains_iff_mem.mp (hb _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
    have m2 : σ (.n (glVars p).qr) = σ (.n 35) * σ (.n (glTpt p).2.2.2) :=
      SA _ (List.contains_iff_mem.mp
        (hb _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
    rw [m2, c2, B1.word_two_pow (by omega)]

/-- **A layer's pointers**: its slot, its cursor, its point row, its first and last records, the last record's
cursor, its tail challenges' and point rows, its loop's rows. -/
theorem gl_vals {p o m j : ℕ} (hp4 : p < 4) (ho : o < 2) (hjp : j = 4 * m + p) {rd : Reader} {σ : Val}
    {es : List Memory.Ev} {vs : List V} (hw : walk σ (glMemFn (p + 4 * o)).body = .ret es vs)
    (hes : ∀ e ∈ es, e.Holds rd σ) {layers rounds pts cur gmu tabs stream : E}
    (hpar : (glMemFn (p + 4 * o)).params.map σ =
      [layers, rounds, pts, gen ^ m, gen ^ j, gen ^ (2 - o), gmu, tabs, stream])
    {s : Fs} {st : GkrState} {D : GkStepD} {P : ℕ} {tl tr : ℕ → E}
    (hM : GlM rd o j layers rounds pts cur s st D P tl tr) :
    σ (.n 14) = layers * gen ^ (6 * (2 * j + 2 - o)) ∧ σ (.n 16) = cur ∧
      σ (.n 35) = pts * gen ^ (40 * (j + 1)) ∧ σ (.n 36) = rounds * gen ^ (3 * P) ∧
      σ (.n (glVars p).lp) = rounds * gen ^ (3 * (P + m)) ∧
      σ (.n (glVars p).tc) = cur * gen ^ (4 * (2 * p + 8 * m)) ∧
      σ (.n (glVars p).tr) = pts * gen ^ (40 * (j + 1)) * gen ^ (42 + 2 * p + 8 * m) ∧
      σ (.n (glTpt p).1) = pts * gen ^ (40 * (j + 1)) * gen ^ (2 * p + 8 * m) ∧
      σ (.n (glVars p).qr) = pts * gen ^ (40 * (j + 1)) * gen ^ (2 * p) ∧
      σ (.n (glVars p).nq) = pts * gen ^ (40 * (j + 1)) * gen ^ (42 + 2 * p) := by
  have ok := glOk hp4 ho
  have SA : ∀ a ∈ glSp p o, a.Holds rd σ := fun a ha => spine_holds hw hes a ha
  have A2 : ∀ a ∈ (glVars p).atoms p, a.Holds rd σ := fun a ha =>
    SA a (ok.atoms a (List.mem_append_right _ ha))
  obtain ⟨h14, h16, h35, h36⟩ := gl_ptrs hp4 ho hw hes hpar hM.vlen hM.slot
  have hpar' := hpar
  rw [ok.params] at hpar'
  simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil,
    List.cons_append, List.cons.injEq, and_true] at hpar'
  obtain ⟨-, -, -, p3, -, -, -, -, -⟩ := hpar'
  have mul2 : ∀ d a b : ℕ, Atom.mul (.n d) (.n a) (.n b) ∈ (glVars p).atoms p →
      σ (.n d) = σ (.n a) * σ (.n b) := fun d a b h => A2 _ h
  have ma := mul2 (glVars p).a 3 3 (by simp [GlVars.atoms])
  have mb := mul2 (glVars p).b (glVars p).a 3 (by simp [GlVars.atoms])
  have mlp := mul2 (glVars p).lp 36 (glVars p).b (by simp [GlVars.atoms])
  have mc := mul2 (glVars p).c 3 3 (by simp [GlVars.atoms])
  have md := mul2 (glVars p).d (glVars p).c (glVars p).c (by simp [GlVars.atoms])
  have me := mul2 (glVars p).e (glVars p).d (glVars p).d (by simp [GlVars.atoms])
  have ckv : σ (.n (glVars p).kv) = word (2 ^ (42 + 2 * p)) 0 :=
    A2 (.const (.n (glVars p).kv) (word (2 ^ (42 + 2 * p)) 0)) (by simp [GlVars.atoms])
  have mf := mul2 (glVars p).f 35 (glVars p).kv (by simp [GlVars.atoms])
  have mtr := mul2 (glVars p).tr (glVars p).f (glVars p).e (by simp [GlVars.atoms])
  have ckn : σ (.n (glVars p).kn) = word (2 ^ (42 + 2 * p)) 0 :=
    A2 (.const (.n (glVars p).kn) (word (2 ^ (42 + 2 * p)) 0)) (by simp [GlVars.atoms])
  have mnq := mul2 (glVars p).nq 35 (glVars p).kn (by simp [GlVars.atoms])
  have ltc : LoadHolds rd (σ (.n (glVars p).lp)) 1 (σ (.n (glVars p).tc)) :=
    A2 (.load (.n (glVars p).tc) (.n (glVars p).lp) 1) (by simp [GlVars.atoms])
  have he : σ (.n (glVars p).e) = gen ^ (8 * m) := by rw [me, md, mc, p3]; ring
  have hlp : σ (.n (glVars p).lp) = rounds * gen ^ (3 * (P + m)) := by
    rw [mlp, mb, ma, h36, p3]
    ring
  have hrm := hM.recs m (by omega)
  rw [show j % 4 = p by omega] at hrm
  rw [hlp] at ltc
  have htc : σ (.n (glVars p).tc) = cur * gen ^ (4 * (2 * p + 8 * m)) :=
    loadHolds_unique ltc (by simpa using hrm 1 (by simp))
  obtain ⟨ht1, hqr, htp⟩ := glT_vals hp4 ho SA
  refine ⟨h14, h16, h35, h36, hlp, htc, ?_, ?_, by rw [hqr, h35], ?_⟩
  · rw [mtr, mf, he, ckv, B1.word_two_pow (by omega), h35]
    ring
  · rw [htp, ht1, he, h35]
    ring
  · rw [mnq, ckn, B1.word_two_pow (by omega), h35]

/-- **A layer reads, but by its token loads, in `GkReg`**: its slot and the next one off their tokens, the stream at
its cursors, its point rows, its first and last records off their tokens. -/
theorem gl_node_reads {p o m j : ℕ} (hp4 : p < 4) (ho : o < 2) (hjp : j = 4 * m + p) {d b ec a n : ℕ}
    (hd : d ≤ 32) (hjd : j < (d - 1) / 2) {rd : Reader} {σ : Val} {es : List Memory.Ev} {vs : List V}
    (hw : walk σ (glMemFn (p + 4 * o)).body = .ret es vs) (hes : ∀ e ∈ es, e.Holds rd σ) {gmu tabs stream : E}
    (hpar : (glMemFn (p + 4 * o)).params.map σ = [ofK (addressOfIndex b), ofK (addressOfIndex (vbgER d b)),
      ofK (addressOfIndex (vbgEP d b)), gen ^ m, gen ^ j, gen ^ (2 - o), gmu, tabs, stream])
    {s : Fs} {st : GkrState} {D : GkStepD} {P : ℕ} {tl tr : ℕ → E}
    (hM : GlM rd o j (ofK (addressOfIndex b)) (ofK (addressOfIndex (vbgER d b)))
      (ofK (addressOfIndex (vbgEP d b))) (ofK (addressOfIndex (ec + a))) s st D P tl tr)
    (hP : P + m < gkRecCount d) (hxa : a + D.xs.length ≤ n) : GkPlainAt d b ec n (glLayerName p o) σ := by
  obtain ⟨h14, h16, h35, h36, hlp, htc, htr, htp, -, -⟩ := gl_vals hp4 ho hjp hw hes hpar hM
  have hxl : D.xs.length = 4 * (2 * p + 8 * m + 2 - o) + 12 := by
    rw [gkXs_length hM.ok, hM.ok.1, hM.plen]; omega
  obtain ⟨e1, e2, e3, e4⟩ := vbg_offs d
  rw [vbgER_eq] at h36 hlp
  rw [vbgEP_eq] at h35 htr htp
  simp only [ofK_addr_mul_gen_pow] at h14 h35 h36 hlp htc htr htp
  have hchk := gl_plain_chk p hp4 o ho
  simp only [glPlainChk, Bool.and_eq_true] at hchk
  intro e he A hA
  obtain ⟨q, off, hok, rfl⟩ := node_plain_of_chk (glKS_find hp4 ho) hchk.1.1.2 σ e he A hA
  simp only [glLdOk, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Nat.ble_eq, Nat.blt_eq, or_assoc] at hok
  rcases hok with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl | rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
  · rw [h14, Main.addr_ofK]
    exact ⟨_, rfl, Or.inr ⟨6 * (2 * j + 2 - o) + off, Or.inl ⟨by omega, by omega⟩, by ring⟩⟩
  · rw [h16, Main.addr_ofK]
    exact ⟨_, rfl, Or.inl ⟨by omega, by omega⟩⟩
  · rw [h35, Main.addr_ofK]
    exact ⟨_, rfl, Or.inr ⟨vbgEP d 0 + 40 * (j + 1) + off, Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩)), by ring⟩⟩
  · rw [h36, Main.addr_ofK]
    exact ⟨_, rfl, Or.inr ⟨vbgER d 0 + 3 * P + off, Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)),
      by ring⟩⟩
  · rw [hlp, Main.addr_ofK]
    exact ⟨_, rfl, Or.inr ⟨vbgER d 0 + 3 * (P + m) + off,
      Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)), by ring⟩⟩
  · rw [htc, Main.addr_ofK]
    exact ⟨_, rfl, Or.inl ⟨by omega, by omega⟩⟩
  · rw [htp, Main.addr_ofK]
    exact ⟨_, rfl, Or.inr ⟨vbgEP d 0 + 40 * (j + 1) + (2 * p + 8 * m) + off,
      Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩)), by ring⟩⟩
  · rw [htr, Main.addr_ofK]
    exact ⟨_, rfl, Or.inr ⟨vbgEP d 0 + 40 * (j + 1) + (42 + 2 * p + 8 * m) + off,
      Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩)), by ring⟩⟩

/-- **An iteration's pointers**: at the counter `g^y`, its record, its cursor and its two rows. -/
theorem glLoop_vals {p o m j y : ℕ} (hp4 : p < 4) (ho : o < 2) (hjp : j = 4 * m + p) (hy : y < m) {rd : Reader}
    {σ : Val} {es : List Memory.Ev} {vs : List V} (hw : walk σ (glLoopMemFn (p + 4 * o)).body = .ret es vs)
    (hes : ∀ e ∈ es, e.Holds rd σ) {layers rounds pts cur qrow nqrow tabs : E}
    {s : Fs} {st : GkrState} {D : GkStepD} {P : ℕ} {tl tr : ℕ → E}
    (hpar : (glLoopMemFn (p + 4 * o)).params.map σ =
      [gen ^ y, gen ^ m, rounds * gen ^ (3 * P), qrow, nqrow, tabs])
    (hM : GlM rd o j layers rounds pts cur s st D P tl tr) :
    σ (.n 8) = rounds * gen ^ (3 * (P + y)) ∧ σ (.n 15) = cur * gen ^ (4 * (2 * p + 8 * y)) ∧
      σ (.n 12) = qrow * gen ^ (8 * y) ∧ σ (.n 13) = nqrow * gen ^ (8 * y) := by
  have ok := glLoopOk hp4 ho
  have SA : ∀ a ∈ glLSp p o, a.Holds rd σ := fun a ha => spine_holds hw hes a ha
  have A : ∀ a ∈ glLoopAtoms, a.Holds rd σ := fun a ha => SA a (ok.atoms a ha)
  rw [ok.params] at hpar
  simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil,
    List.cons_append, List.cons.injEq, and_true] at hpar
  obtain ⟨p0, -, p2, p3, p4, -⟩ := hpar
  have mul : ∀ d a b : ℕ, Atom.mul (.n d) (.n a) (.n b) ∈ glLoopAtoms → σ (.n d) = σ (.n a) * σ (.n b) :=
    fun d a b h => A _ h
  have m6 := mul 6 0 0 (by simp [glLoopAtoms])
  have m7 := mul 7 6 0 (by simp [glLoopAtoms])
  have m8 := mul 8 2 7 (by simp [glLoopAtoms])
  have m9 := mul 9 0 0 (by simp [glLoopAtoms])
  have m10 := mul 10 9 9 (by simp [glLoopAtoms])
  have m11 := mul 11 10 10 (by simp [glLoopAtoms])
  have m13 := mul 13 4 11 (by simp [glLoopAtoms])
  have hchk := gl_plain_chk p hp4 o ho
  simp only [glPlainChk, Bool.and_eq_true] at hchk
  have m12 : σ (.n 12) = σ (.n 3) * σ (.n 11) := SA _ (List.contains_iff_mem.mp hchk.1.2)
  have l15 : LoadHolds rd (σ (.n 8)) 1 (σ (.n 15)) := A (.load (.n 15) (.n 8) 1) (by simp [glLoopAtoms])
  have h11 : σ (.n 11) = gen ^ (8 * y) := by rw [m11, m10, m9, p0]; ring
  have h8 : σ (.n 8) = rounds * gen ^ (3 * (P + y)) := by rw [m8, m7, m6, p2, p0]; ring
  have hry := hM.recs y (by omega)
  rw [show j % 4 = p by omega] at hry
  rw [h8] at l15
  exact ⟨h8, loadHolds_unique l15 (by simpa using hry 1 (by simp)), by rw [m12, p3, h11],
    by rw [m13, p4, h11]⟩

/-- **An iteration reads, but by its token loads, in `GkReg`**: its two records off their tokens, the stream at its
cursor, its rows. -/
theorem glLoop_node_reads {p o m j y : ℕ} (hp4 : p < 4) (ho : o < 2) (hjp : j = 4 * m + p) (hy : y < m)
    {d b ec a n : ℕ} (hd : d ≤ 32) (hjd : j < (d - 1) / 2) {rd : Reader} {σ : Val} {es : List Memory.Ev}
    {vs : List V} (hw : walk σ (glLoopMemFn (p + 4 * o)).body = .ret es vs) (hes : ∀ e ∈ es, e.Holds rd σ)
    {tabs : E} {s : Fs} {st : GkrState} {D : GkStepD} {P : ℕ} {tl tr : ℕ → E}
    (hpar : (glLoopMemFn (p + 4 * o)).params.map σ = [gen ^ y, gen ^ m,
      ofK (addressOfIndex (vbgER d b)) * gen ^ (3 * P),
      ofK (addressOfIndex (vbgEP d b)) * gen ^ (40 * (j + 1)) * gen ^ (2 * p),
      ofK (addressOfIndex (vbgEP d b)) * gen ^ (40 * (j + 1)) * gen ^ (42 + 2 * p), tabs])
    (hM : GlM rd o j (ofK (addressOfIndex b)) (ofK (addressOfIndex (vbgER d b)))
      (ofK (addressOfIndex (vbgEP d b))) (ofK (addressOfIndex (ec + a))) s st D P tl tr)
    (hP : P + m < gkRecCount d) (hxa : a + D.xs.length ≤ n) : GkPlainAt d b ec n (glLoopName p o) σ := by
  obtain ⟨h8, h15, h12, h13⟩ := glLoop_vals hp4 ho hjp hy hw hes hpar hM
  have hxl : D.xs.length = 4 * (2 * p + 8 * m + 2 - o) + 12 := by
    rw [gkXs_length hM.ok, hM.ok.1, hM.plen]; omega
  obtain ⟨e1, e2, e3, e4⟩ := vbg_offs d
  rw [vbgER_eq] at h8
  rw [vbgEP_eq] at h12 h13
  simp only [ofK_addr_mul_gen_pow] at h8 h15 h12 h13
  have hchk := gl_plain_chk p hp4 o ho
  simp only [glPlainChk, Bool.and_eq_true] at hchk
  intro e he A hA
  obtain ⟨q, off, hok, rfl⟩ := node_plain_of_chk (glKSLoop_find hp4 ho) hchk.2 σ e he A hA
  simp only [glLoopLdOk, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Nat.blt_eq, or_assoc] at hok
  rcases hok with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl | rfl, h⟩
  · rw [h8, Main.addr_ofK]
    exact ⟨_, rfl, Or.inr ⟨vbgER d 0 + 3 * (P + y) + off,
      Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)), by ring⟩⟩
  · rw [h15, Main.addr_ofK]
    exact ⟨_, rfl, Or.inl ⟨by omega, by omega⟩⟩
  · rw [h12, Main.addr_ofK]
    exact ⟨_, rfl, Or.inr ⟨vbgEP d 0 + 40 * (j + 1) + 2 * p + 8 * y + off,
      Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩)), by ring⟩⟩
  · rw [h13, Main.addr_ofK]
    exact ⟨_, rfl, Or.inr ⟨vbgEP d 0 + 40 * (j + 1) + (42 + 2 * p) + 8 * y + off,
      Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩)), by ring⟩⟩


/-! ## The trees -/

/-- **Every iteration of a layer's loop from `y` on reads in `GkReg`**, `k + 1` iterations left. -/
theorem glLoop_everyP {p o m j : ℕ} (hp4 : p < 4) (ho : o < 2) (hjp : j = 4 * m + p) {d b ec a n : ℕ}
    (hd : d ≤ 32) (hjd : j < (d - 1) / 2) {rd : Reader} {s : Fs} {st : GkrState} {D : GkStepD} {P : ℕ}
    {tl tr : ℕ → E}
    (hM : GlM rd o j (ofK (addressOfIndex b)) (ofK (addressOfIndex (vbgER d b)))
      (ofK (addressOfIndex (vbgEP d b))) (ofK (addressOfIndex (ec + a))) s st D P tl tr)
    (hP : P + m < gkRecCount d) (hxa : a + D.xs.length ≤ n) {tabs : E} :
    ∀ (k y : ℕ) (t : Memory.Tree) {rets : List E}, y + k + 1 = m → t.name = glLoopName p o →
      t.Valid coreProgram rd [gen ^ y, gen ^ m, ofK (addressOfIndex (vbgER d b)) * gen ^ (3 * P),
        ofK (addressOfIndex (vbgEP d b)) * gen ^ (40 * (j + 1)) * gen ^ (2 * p),
        ofK (addressOfIndex (vbgEP d b)) * gen ^ (40 * (j + 1)) * gen ^ (42 + 2 * p), tabs] rets →
      t.Every (GkPlainAt d b ec n) := by
  have ok := glLoopOk hp4 ho
  intro k
  induction k with
  | zero => ?_
  | succ k ih => ?_
  all_goals
    intro y t rets hyk hn hv
    cases t with
    | phantom => exact hv.elim
    | node f σ bufs kids => ?_
    simp only [Memory.Tree.name] at hn
    subst hn
    obtain ⟨fn, hf, hpar, es, vs, hw, -, hes, hk⟩ := hv
    rw [glKSLoop_find hp4 ho, Option.some.injEq] at hf
    subst hf
    rw [Memory.Tree.every_node]
    refine ⟨glLoop_node_reads hp4 ho hjp (by omega) hd hjd hw hes hpar hM hP hxa, ?_⟩
    have A : ∀ a ∈ glLoopAtoms, a.Holds rd σ := fun a ha => spine_holds hw hes a (ok.atoms a ha)
    rw [ok.params] at hpar
    simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil,
      List.cons_append, List.cons.injEq, and_true] at hpar
    obtain ⟨p0, p1, p2, p3, p4, p5⟩ := hpar
    have c254 : σ (.n 254) = word 2 0 := A (.const (.n 254) (word 2 0)) (by simp [glLoopAtoms])
    have m255 : σ (.n 255) = σ (.n 0) * σ (.n 254) := A (.mul (.n 255) (.n 0) (.n 254)) (by simp [glLoopAtoms])
    have a256 : σ (.n 256) = σ (.n 255) + σ (.n 1) := A (.add (.n 256) (.n 255) (.n 1)) (by simp [glLoopAtoms])
    have c257 : σ (.n 257) = word 2 0 := A (.const (.n 257) (word 2 0)) (by simp [glLoopAtoms])
    have m258 : σ (.n 258) = σ (.n 0) * σ (.n 257) := A (.mul (.n 258) (.n 0) (.n 257)) (by simp [glLoopAtoms])
    have e258 : σ (.n 258) = gen ^ (y + 1) := by rw [m258, c257, B1.word_gen, p0, pow_succ]
    have e256 : σ (.n 256) = gen ^ (y + 1) + gen ^ m := by rw [a256, m255, c254, B1.word_gen, p0, p1, pow_succ]
    rw [calls_of_walk_flat (glKSLoop_find hp4 ho) ok.body ok.flat
      (fun s hs => dispOk_of_noDisp (List.all_eq_true.mp ok.noDisp s hs)) _ es vs (glKSLoop_find hp4 ho) hw,
      flatCalls, filterMap_callSF ok.noDisp, ok.calls] at hk
    simp only [List.map_cons, List.map_nil, mkCall] at hk
    obtain _ | ⟨k', _ | ⟨k'', ks⟩⟩ := kids
    · exact hk.elim
    · obtain ⟨hkn, hkv, -⟩ := hk
      rw [Memory.Tree.EveryKids, Memory.Tree.EveryKids]
      refine ⟨?_, trivial⟩
      by_cases h256 : σ (.n 256) = 0
      · simp only [h256, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte] at hkv
        obtain ⟨⟨g, σk, rfl⟩, -⟩ := hkv
        exact Memory.Tree.every_phantom
      · simp only [h256, ne_eq, not_false_eq_true, decide_true, ↓reduceIte, List.map_cons, List.map_nil] at hkv
        rw [e258, p1, p2, p3, p4, p5] at hkv
        first
          | exact ih (y + 1) k' (by omega) hkn hkv
          | exact absurd (by rw [e256, show y + 1 = m by omega]; exact e_add_eq_zero_iff.mpr rfl) h256
    · exact hk.2.2.elim

/-- **Every node of a radix-four layer's tree reads in `GkReg`**: layer `j` at the parity `o`, its memory `GlM` from
the buffers at `b`, its cursor `ec + a` with its words among the stream's `n`. -/
theorem gl_everyP {o j : ℕ} (ho : o < 2) {d b ec a n : ℕ} (hd : d ≤ 32) (hjd : j < (d - 1) / 2) {rd : Reader}
    {s : Fs} {st : GkrState} {D : GkStepD} {P : ℕ} {tl tr : ℕ → E}
    (hM : GlM rd o j (ofK (addressOfIndex b)) (ofK (addressOfIndex (vbgER d b)))
      (ofK (addressOfIndex (vbgEP d b))) (ofK (addressOfIndex (ec + a))) s st D P tl tr)
    (hP : P + j / 4 < gkRecCount d) (hxa : a + D.xs.length ≤ n) {gmu tabs stream : E} {t : Memory.Tree}
    {rets : List E} (hn : t.name = glLayerName (j % 4) o)
    (hv : t.Valid coreProgram rd [ofK (addressOfIndex b), ofK (addressOfIndex (vbgER d b)),
      ofK (addressOfIndex (vbgEP d b)), gen ^ (j / 4), gen ^ j, gen ^ (2 - o), gmu, tabs, stream] rets) :
    t.Every (GkPlainAt d b ec n) := by
  obtain ⟨m, p, hp4, hjp⟩ : ∃ m p, p < 4 ∧ j = 4 * m + p :=
    ⟨j / 4, j % 4, Nat.mod_lt _ (by norm_num), by omega⟩
  have hjp4 : j % 4 = p := by omega
  have hjm : j / 4 = m := by omega
  rw [hjp4] at hn
  rw [hjm] at hv hP
  have ok := glOk hp4 ho
  cases t with
  | phantom => exact hv.elim
  | node f σ bufs kids =>
    simp only [Memory.Tree.name] at hn
    subst hn
    rw [Memory.Tree.every_node]
    obtain ⟨fn, hf, hpar, es, vs, hw, -, hes, hk⟩ := hv
    rw [glKS_find hp4 ho, Option.some.injEq] at hf
    subst hf
    refine ⟨gl_node_reads hp4 ho hjp hd hjd hw hes hpar hM hP hxa, ?_⟩
    obtain ⟨-, -, -, h36, -, -, -, -, hqr, hnq⟩ := gl_vals hp4 ho hjp hw hes hpar hM
    have A2 : ∀ a ∈ (glVars p).atoms p, a.Holds rd σ := fun a ha =>
      spine_holds hw hes a (ok.atoms a (List.mem_append_right _ ha))
    rw [ok.params] at hpar
    simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil,
      List.cons_append, List.cons.injEq, and_true] at hpar
    obtain ⟨-, -, -, p3, -, -, -, p7, -⟩ := hpar
    have cone : σ (.n (glVars p).one) = word 1 0 :=
      A2 (.const (.n (glVars p).one) (word 1 0)) (by simp [GlVars.atoms])
    have acond : σ (.n (glVars p).cond) = σ (.n (glVars p).one) + σ (.n 3) :=
      A2 (.add (.n (glVars p).cond) (.n (glVars p).one) (.n 3)) (by simp [GlVars.atoms])
    have ca0 : σ (.n (glVars p).a0) = word 1 0 := A2 (.const (.n (glVars p).a0) (word 1 0)) (by simp [GlVars.atoms])
    have ea0 : σ (.n (glVars p).a0) = gen ^ 0 := by rw [ca0, B1.word_one, pow_zero]
    have econd : σ (.n (glVars p).cond) = gen ^ 0 + gen ^ m := by rw [acond, cone, B1.word_one, p3, pow_zero]
    rw [calls_of_walk_flat (glKS_find hp4 ho) ok.body ok.flat
      (fun s hs => dispOk_of_noDisp (List.all_eq_true.mp ok.noDisp s hs)) _ es vs (glKS_find hp4 ho) hw,
      flatCalls, filterMap_callSF ok.noDisp, ok.calls] at hk
    simp only [List.map_cons, List.map_nil, mkCall] at hk
    obtain _ | ⟨k, _ | ⟨k', ks⟩⟩ := kids
    · exact hk.elim
    · obtain ⟨hkn, hkv, -⟩ := hk
      rw [Memory.Tree.EveryKids, Memory.Tree.EveryKids]
      refine ⟨?_, trivial⟩
      by_cases hc : σ (.n (glVars p).cond) = 0
      · simp only [hc, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte] at hkv
        obtain ⟨⟨g, σk, rfl⟩, -⟩ := hkv
        exact Memory.Tree.every_phantom
      · simp only [hc, ne_eq, not_false_eq_true, decide_true, ↓reduceIte, List.map_cons, List.map_nil] at hkv
        rw [ea0, p3, h36, hqr, hnq, p7] at hkv
        have hm0 : 0 < m := by
          rcases Nat.eq_zero_or_pos m with h0 | h0
          · exact absurd (by rw [econd, h0, e_add_self]) hc
          · exact h0
        exact glLoop_everyP hp4 ho hjp hd hjd hM (by omega) hxa (m - 1) 0 k (by omega) hkn hkv
    · exact hk.2.2.elim

/-- The dispatch, its loop and the last layers read in any region: through no load. -/
theorem gls_plainAt (d b ec n : ℕ) {o : ℕ} (ho : o < 2) (σ : Val) :
    GkPlainAt d b ec n (glcLsN o) σ ∧ GkPlainAt d b ec n (glcLsLN o) σ ∧
      ∀ r < 4, GkPlainAt d b ec n (glcLastN r o) σ := by
  have h := gls_plain_chk o ho
  have hc := glc_layers_check o ho
  have none : ∀ {f : FnId} {bd : List Stmt}, glcFnCheck f bd = true →
      (B2C.lAtoms bd).all (plainLdOk (guestTk f) fun _ _ => false) = true → GkPlainAt d b ec n f σ :=
    fun {f bd} hf hb e he A hA => by
      obtain ⟨fn, hfn, -, hbd⟩ := glcFnCheck_sound hf
      obtain ⟨q, off, hq, -⟩ := node_plain_of_chk hfn (hbd ▸ hb) σ e he A hA
      exact absurd hq (by simp)
  exact ⟨none hc.1 h.1, none hc.2.1 h.2.1, fun r hr => none (hc.2.2 r hr) (h.2.2 r hr)⟩

/-- **The radix-four layers' dispatch, re-chosen, reads but by its token loads in `GkReg`**: from `verify_bus_gkr`'s
buffers at `b` holding their words (`vbgLay`), the stream's words `xs` at `ec`. -/
theorem glcLs_readsIn {rd : Reader} (hfree : rd.free = true) {d : ℕ} (hd1 : 1 ≤ d) (hd : d ≤ 32)
    {S : KeccakState} {xs : List E} {r : E × List E × List E} {sF : Fs}
    (hrun : RunsTo (gkrPhase d) ⟨S, []⟩ xs r sF) {ec b : ℕ} {tl tr : ℕ → E}
    (hx : ReadsAt rd (ofK (addressOfIndex ec)) xs)
    (hm : MemLay rd (vbgLay d S xs (ofK (addressOfIndex ec)) tl tr b (vbgER d b) (vbgEP d b) (vbgEO d b)
      (vbgEB d b) (vbgEM d b) (vbgEV d b) (vbgES d b)))
    {tabs stream : E} {Q : FnId → Val → Prop} {ν : FnId → Val → V → E} {t : Memory.Tree} {rets : List E}
    (hn : t.name = glcLsN (d % 2))
    (hv : t.Valid coreProgram rd [ofK (addressOfIndex b), ofK (addressOfIndex (vbgER d b)),
      ofK (addressOfIndex (vbgEP d b)), gen ^ ((d - 1) / 8), gen ^ ((d - 1) / 2 % 4), gen ^ (2 - d % 2), gen ^ d,
      tabs, stream] rets)
    (hQ : t.Every Q) :
    ∀ A ∈ (t.reout gkU ν).plainAddrs coreProgram guestTk, ∃ i, A = addressOfIndex i ∧ GkReg d b ec xs.length i := by
  have ho : d % 2 < 2 := Nat.mod_lt _ (by norm_num)
  obtain ⟨-, -, -, hsteps, -, -, -, -⟩ := gk_walk hrun
  refine readsIn_of_every _ (gls_every (U := gkU) (ν := ν) (Φ := GkPlainAt d b ec xs.length) ho
    (by omega : (d - 1) / 2 % 4 < 4) (gls_plainAt d b ec xs.length ho) (fun j hj t' rets' htn htv _ => ?_) hn hv hQ)
  have hj' : j < (d - 1) / 2 := by omega
  have hk2 : j + 1 - d % 2 < d / 2 := by omega
  have hM := vbgLay_glM hrun hx hm hj'
  rw [ofK_addr_mul_gen_pow] at hM
  have hst := (hsteps _ hk2).2
  have hxa : (gkSl S xs (d % 2) (j + 1 - d % 2)).2.2 + (gkD S xs (d % 2) (j + 1 - d % 2)).xs.length ≤
      xs.length := by
    have hl := congrArg List.length hst
    rw [List.length_drop, List.length_append, List.length_drop] at hl
    have h12 : 12 ≤ (gkD S xs (d % 2) (j + 1 - d % 2)).xs.length := by
      rw [gkXs_length hM.ok]; omega
    omega
  have hP : gkPos (d % 2) (j + 1 - d % 2) + j / 4 < gkRecCount d := by
    rw [gkPos_cnt ho]; exact recPos_lt hd ⟨hj', le_rfl⟩
  exact gl_everyP ho hd hj' hM hP hxa (by rw [name_reout]; exact htn)
    (valid_reout gkU_outOnly hfree t' htv)

end
end LeanVM.Guest.B1.Tables
