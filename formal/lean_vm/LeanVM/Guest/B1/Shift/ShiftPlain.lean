/-
  LeanVM.Guest.B1.Shift.ShiftPlain

  `verify_shift`'s honest tree, re-chosen, reads but by its token loads only in its caller's words or in its own
  buffers off its round records' token cells (`Tree.PlainIn`).
-/

module

public import LeanVM.Guest.B1.Shift.ShiftAccs
public import LeanVM.Guest.B1.Common.PlainKid
public import LeanVM.Guest.Memory.RetokPlainOwner
import LeanVM.Guest.B1.Shift.ShiftKSpecL
import LeanVM.Guest.B1.Shift.Layout
import LeanVM.Guest.B1.Tables.VtLoopKSpec
import LeanVM.Guest.B1.Fs.TailRoundKNode
import LeanVM.Guest.B1.Common.KNodeStraight
import LeanVM.Guest.B1.Common.Find
import LeanVM.Guest.B1.Tables.FlatAt
import LeanVM.Guest.Memory.LowDef
import LeanVM.Guest.Memory.RetokWin
import LeanVM.Parameters.Generator
import LeanVM.Guest.Value.FieldBits
import LeanVM.Guest.Bridge.Pair
import Mathlib.Tactic.Ring

/-!
# `verify_shift`'s plain reads

`verify_shift` owns its round records, six words each, word `0` the round's token (`vsh_accs`). Its plain reads, by
the kernel on each body (`vsh_plainLoads`, `vl_plainLoads`, `sr_plainLoads`, `otr_plainLoads`), and none by a heap
hint or a `frameAddr` (`plainLoadOnly`):
* `verify_shift`: `r_w`, the records' first and last at words `1 ..< 6`, the claims' words, the weights and the
  stream's word at the last record's cursor;
* round `j`'s loop iteration: the point's word `j`; its `shift_round`: records `j`, `j + 1` at words but their first,
  the run's point's word `j`; its `opening_tail_round`: the stream's two words at record `j`'s cursor (`vshLoopReg`,
  `vsh_loop_readsIn`).

`vsh_tree_plainIn`: by `plainIn_owner`, the re-chosen tree reads only in the caller's words or in its buffers off its
records' first words.
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.Value
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.EndExec
open LeanVM.Guest.B1.Main (Layout MemL RegionL)
open LeanVM.Guest.B1.Tables (recCell path_atoms_all MemLay)

@[expose] public section

/-! ## Reads by loads only -/

/-- An atom reading the memory, if at all, by a load: no heap hint, no `frameAddr`. -/
def plainLoadOnly : Atom → Bool
  | .hint h => ((hintDest? h).bind destHeap?).isNone
  | .frameAddr .. => false
  | _ => true

/-- **A path reading by loads only reads where its plain loads do.** -/
theorem reads_of_loads {tkf : V → Bool} {σ : Val} {es : List Memory.Ev} {X : K → Prop}
    (hsh : ∀ e ∈ es, e.PlainShaped tkf σ) (hA : ∀ a, Memory.Ev.atom a ∈ es → plainLoadOnly a = true)
    (hld : ∀ d p off, Memory.Ev.atom (.load d p off) ∈ es → tkf d = false → X (ldAddr σ p off)) :
    ∀ e ∈ es, ∀ A ∈ e.plainAddrs tkf σ, X A := by
  intro e he A hA'
  rcases hsh e he A hA' with hl | hh | ⟨p, r, rs, hr, -⟩
  · cases e with
    | atom a =>
      cases a with
      | load d p off =>
        have hd : tkf d = false := by
          cases hd' : tkf d
          · rfl
          · simp [Ev.plainAddrs, hd'] at hA'
        simp only [Ev.loadAddr?, Option.toList_some, List.mem_singleton] at hl
        subst hl
        exact hld d p off he hd
      | _ => simp [Ev.loadAddr?] at hl
    | _ => simp [Ev.loadAddr?] at hl
  · cases e with
    | atom a =>
      cases a with
      | hint h =>
        have := hA _ he
        simp only [plainLoadOnly, Option.isNone_iff_eq_none] at this
        simp [Ev.hintAddrs, this] at hh
      | _ => simp [Ev.hintAddrs] at hh
    | _ => simp [Ev.hintAddrs] at hh
  · simp only [List.mem_singleton] at hr
    exact absurd (hA _ (by rw [hr]; exact he)) (by simp [plainLoadOnly])

/-! ## The bodies, by the kernel -/

/-- The loop's loads: the point's word at `chi·x` (`10`). -/
theorem vl_plainLoads : (B2C.lAtoms (fn% «verify_shift_loop0»).body).all (fun a => plainLoadOnly a && match a with
    | .load _ p off => p == .n 10 && off == 0
    | _ => true) = true := by decide +kernel

/-- `shift_round`'s loads but its token loads: its record (`0`) at words `< 12` but the records' first, the run's
point at `rho·xk` (`33`). -/
theorem sr_plainLoads : (B2C.lAtoms (fn% «shift_round»).body).all (fun a => plainLoadOnly a && match a with
    | .load d p off => guestTk fn_idx% «shift_round» d ||
        (p == .n 0 && Nat.blt off 12 && off % 6 != 0) || (p == .n 33 && off == 0)
    | _ => true) = true := by decide +kernel

/-- `opening_tail_round`'s loads: the stream's two words at its cursor (`1`). -/
theorem otr_plainLoads : (B2C.lAtoms (fn% «opening_tail_round»).body).all (fun a => plainLoadOnly a && match a with
    | .load _ p off => p == .n 1 && Nat.blt off 2
    | _ => true) = true := by decide +kernel

/-- `verify_shift`'s loads but its token loads: `r_w` (`8`), the claims' words (`4`), the weights (`6`), the stream's
word at the last record's cursor (`451`), the first and last records (`440`, `450`) at words `1 ..< 6`. -/
theorem vsh_plainLoads : (B2C.lAtoms (fn% «verify_shift»).body).all (fun a => plainLoadOnly a && match a with
    | .load d p off => guestTk fn_idx% «verify_shift» d || (p == .n 8 && Nat.blt off 7) ||
        (p == .n 4 && Nat.blt off 103) || (p == .n 6 && Nat.blt off 74) || (p == .n 451 && off == 0) ||
        ((p == .n 440 || p == .n 450) && Nat.blt 0 off && Nat.blt off 6)
    | _ => true) = true := by decide +kernel

/-- The atoms giving the loop's and `verify_shift`'s other pointers are on their spines. -/
theorem vl_ptr_spine : Atom.mul (.n 10) (.n 3) (.n 0) ∈ Bridge.spine (fn% «verify_shift_loop0»).body := by
  decide +kernel

theorem vsh_ptr_spine : Atom.load (.n 451) (.n 450) 1 ∈ Bridge.spine (fn% «verify_shift»).body := by
  decide +kernel

/-! ## The rounds' loop -/

/-- **A node of the rounds' loop**, round `j < τ`, records at `R`, the point at `chi`, the run's point at `rho`, the
stream at `cur`: an iteration at the point's word `j`, a `shift_round` on record `j` and the run's point's word `j`, a
tail round at record `j`'s cursor. -/
def VshLV (τ : ℕ) (R chi rho cur : E) (g : FnId) (σ : Val) : Prop :=
  (g = fn_idx% «verify_shift_loop0» ∧ ∃ j < τ, σ (.n 10) = chi * gen ^ j) ∨
    (g = fn_idx% «shift_round» ∧ ∃ j < τ, σ (.n 0) = R * gen ^ (6 * j) ∧ σ (.n 33) = rho * gen ^ j) ∨
    (g = fn_idx% «opening_tail_round» ∧ ∃ j < τ, σ (.n 1) = cur * gen ^ (2 * j))

section Loop

variable {rd : Reader} {τ : ℕ} {R chi rho cur : E}

/-- Round `j`'s tail round is at record `j`'s cursor. -/
theorem otr_every {j : ℕ} (hj : j < τ) {k : Memory.Tree} {a r : List E}
    (hn : k.name = fn_idx% «opening_tail_round») (hk : k.Valid coreProgram rd a r)
    (ha : a.getD 1 0 = cur * gen ^ (2 * j)) : k.Every (VshLV τ R chi rho cur) := by
  cases k with
  | phantom => exact hk.elim
  | node f σ bufs kids =>
    simp only [Memory.Tree.name] at hn
    subst hn
    obtain ⟨fn, hf, hp, es, vs, hw, -, -, hkv⟩ := hk
    rw [find_opening_tail_round, Option.some.injEq] at hf
    subst hf
    rw [otr_walk σ, Memory.Out.ret.injEq] at hw
    obtain ⟨rfl, rfl⟩ := hw
    rw [calls_atoms otrList] at hkv
    obtain rfl : kids = [] := by cases kids with | nil => rfl | cons _ _ => exact hkv.elim
    rw [otr_params] at hp
    have hx : σ (.n 1) = cur * gen ^ (2 * j) := by rw [← ha, ← hp]; rfl
    rw [Memory.Tree.every_node, Memory.Tree.EveryKids]
    exact ⟨Or.inr (Or.inr ⟨rfl, j, hj, hx⟩), trivial⟩

/-- Round `j`'s `shift_round` on record `j`, its cursor `cur·g^(2j)`. -/
theorem sr_every {j : ℕ} (hj : j < τ) (hcur : LoadHolds rd (R * gen ^ (6 * j)) 1 (cur * gen ^ (2 * j)))
    {k : Memory.Tree} {c tabs : E} {rets : List E} (hn : k.name = fn_idx% «shift_round»)
    (hk : k.Valid coreProgram rd [R * gen ^ (6 * j), c, rho, gen ^ j, tabs] rets) :
    k.Every (VshLV τ R chi rho cur) := by
  cases k with
  | phantom => exact hk.elim
  | node f σ bufs kids =>
    simp only [Memory.Tree.name] at hn
    subst hn
    obtain ⟨fn, hf, hp, es, vs, hw, -, hes, hkv⟩ := hk
    rw [find_sr, Option.some.injEq] at hf
    subst hf
    rw [sr_params] at hp
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hp
    obtain ⟨p0, -, p2, p3, -⟩ := hp
    have hdo : ∀ s ∈ srPre, DispOk σ s := fun s hs => Tables.dispOk_of_noDisp (List.all_eq_true.mp sr_noDisp s hs)
    have hcs : calls es = [⟨fn_idx% «opening_tail_round», [.n 5, .n 6, .n 7, .n 4], [.n 8, .n 9, .n 10, .n 11],
        true⟩] := by
      rw [calls_of_walk_flat find_sr sr_body sr_flat hdo _ es vs find_sr hw, flatCalls,
        Tables.filterMap_callSF sr_noDisp, sr_calls]
      rfl
    have A : ∀ a ∈ srAtoms, a.Holds rd σ := fun a ha => hes (.atom a) (Bridge.spine_on_path _ hw a (sr_spine a ha))
    have l6 : LoadHolds rd (σ (.n 0)) 1 (σ (.n 6)) := A (.load (.n 6) (.n 0) 1) (by simp [srAtoms])
    have m33 : σ (.n 33) = σ (.n 2) * σ (.n 3) := A (.mul (.n 33) (.n 2) (.n 3)) (by simp [srAtoms])
    rw [p0] at l6
    have v6 : σ (.n 6) = cur * gen ^ (2 * j) := loadHolds_unique l6 hcur
    rw [hcs] at hkv
    rw [Memory.Tree.every_node]
    refine ⟨Or.inr (Or.inl ⟨rfl, j, hj, p0, by rw [m33, p2, p3]⟩), ?_⟩
    obtain _ | ⟨k0, _ | ⟨k1, ks⟩⟩ := kids
    · exact hkv.elim
    · obtain ⟨hkn, hkv0, -⟩ := hkv
      simp only [↓reduceIte] at hkv0
      rw [Memory.Tree.EveryKids, Memory.Tree.EveryKids]
      exact ⟨otr_every hj hkn hkv0 (by simpa using v6), trivial⟩
    · exact hkv.2.2.elim

/-- **The rounds' loop from round `j` on**, `d + 1` rounds left, record `i`'s cursor `cur·g^(2i)`. -/
theorem vl_every
    (hcur : ∀ i < τ, LoadHolds rd (R * gen ^ (6 * i)) 1 (cur * gen ^ (2 * i))) {tabs : E} :
    ∀ (d j : ℕ) (t : Memory.Tree) {rets : List E}, j + d + 1 = τ → t.name = fn_idx% «verify_shift_loop0» →
      t.Valid coreProgram rd [gen ^ j, gen ^ τ, R, chi, rho, tabs] rets → t.Every (VshLV τ R chi rho cur) := by
  intro d
  induction d with
  | zero => ?_
  | succ d ih => ?_
  all_goals
    intro j t rets hjd hn' hv
    cases t with
    | phantom => exact hv.elim
    | node f σ bufs kids => ?_
    simp only [Memory.Tree.name] at hn'
    subst hn'
    obtain ⟨fn, hf, hp, es, vs, hw, -, hes, hkv⟩ := hv
    rw [find_vl, Option.some.injEq] at hf
    subst hf
    rw [vl_params] at hp
    simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil,
      List.cons_append, List.cons.injEq, and_true] at hp
    obtain ⟨p0, p1, p2, p3, p4, p5⟩ := hp
    have hdo : ∀ s ∈ vlPre, DispOk σ s := fun s hs => Tables.dispOk_of_noDisp (List.all_eq_true.mp vl_noDisp s hs)
    have hcs : calls es = [⟨fn_idx% «shift_round», [.n 9, .n 11, .n 4, .n 0, .n 5], [], true⟩,
        ⟨fn_idx% «verify_shift_loop0», [.n 16, .n 1, .n 2, .n 3, .n 4, .n 5], [], decide (σ (.n 14) ≠ 0)⟩] := by
      rw [calls_of_walk_flat find_vl vl_body vl_flat hdo _ es vs find_vl hw, flatCalls,
        Tables.filterMap_callSF vl_noDisp, vl_calls]
      rfl
    have A : ∀ a ∈ vlAtoms, a.Holds rd σ := fun a ha => hes (.atom a) (Bridge.spine_on_path _ hw a (vl_spine a ha))
    have m6 : σ (.n 6) = σ (.n 0) * σ (.n 0) := A (.mul (.n 6) (.n 0) (.n 0)) (by simp [vlAtoms])
    have m7 : σ (.n 7) = σ (.n 6) * σ (.n 0) := A (.mul (.n 7) (.n 6) (.n 0)) (by simp [vlAtoms])
    have m8 : σ (.n 8) = σ (.n 7) * σ (.n 7) := A (.mul (.n 8) (.n 7) (.n 7)) (by simp [vlAtoms])
    have m9 : σ (.n 9) = σ (.n 2) * σ (.n 8) := A (.mul (.n 9) (.n 2) (.n 8)) (by simp [vlAtoms])
    have c12 : σ (.n 12) = word 2 0 := A (.const (.n 12) (word 2 0)) (by simp [vlAtoms])
    have m13 : σ (.n 13) = σ (.n 0) * σ (.n 12) := A (.mul (.n 13) (.n 0) (.n 12)) (by simp [vlAtoms])
    have a14 : σ (.n 14) = σ (.n 13) + σ (.n 1) := A (.add (.n 14) (.n 13) (.n 1)) (by simp [vlAtoms])
    have c15 : σ (.n 15) = word 2 0 := A (.const (.n 15) (word 2 0)) (by simp [vlAtoms])
    have m16 : σ (.n 16) = σ (.n 0) * σ (.n 15) := A (.mul (.n 16) (.n 0) (.n 15)) (by simp [vlAtoms])
    have m10 : σ (.n 10) = σ (.n 3) * σ (.n 0) :=
      hes (.atom (.mul (.n 10) (.n 3) (.n 0))) (Bridge.spine_on_path _ hw _ vl_ptr_spine)
    have e9 : σ (.n 9) = R * gen ^ (6 * j) := by rw [m9, m8, m7, m6, p2, p0]; ring
    have e16 : σ (.n 16) = gen ^ (j + 1) := by rw [m16, c15, B1.word_gen, p0, pow_succ]
    have e14 : σ (.n 14) = gen ^ (j + 1) + gen ^ τ := by rw [a14, m13, c12, B1.word_gen, p0, p1, pow_succ]
    rw [hcs] at hkv
    rw [Memory.Tree.every_node]
    refine ⟨Or.inl ⟨rfl, j, by omega, by rw [m10, p3, p0]⟩, ?_⟩
    obtain _ | ⟨k0, _ | ⟨k1, _ | ⟨k2, ks⟩⟩⟩ := kids
    · exact hkv.elim
    · exact hkv.2.2.elim
    · obtain ⟨hkn0, hkv0, hkn1, hkv1, -⟩ := hkv
      simp only [↓reduceIte, List.map_cons, List.map_nil, e9, p4, p0, p5] at hkv0
      rw [Memory.Tree.EveryKids, Memory.Tree.EveryKids, Memory.Tree.EveryKids]
      refine ⟨sr_every (by omega) (hcur j (by omega)) hkn0 hkv0, ?_, trivial⟩
      by_cases ht : σ (.n 14) = 0
      · simp only [ht, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte] at hkv1
        obtain ⟨⟨g, σk, rfl⟩, -⟩ := hkv1
        exact Memory.Tree.every_phantom
      · simp only [ht, ne_eq, not_false_eq_true, decide_true, ↓reduceIte, List.map_cons, List.map_nil, e16, p1,
          p2, p3, p4, p5] at hkv1
        first
          | exact ih (j + 1) k1 (by omega) hkn1 hkv1
          | exact absurd (by rw [e14, show j + 1 = τ by omega]; exact e_add_eq_zero_iff.mpr rfl) ht
    · exact hkv.2.2.2.2.elim

end Loop

/-- **The loop's reads**: rounds `j < τ`, the point's word `j` at `chiE`, the run's point's word `j` at `rhoE`, the
stream's words `2j`, `2j + 1` at `curE`, records `j`, `j + 1`'s words but their first from `eR`. -/
def vshLoopReg (τ eR chiE rhoE curE : ℕ) (i : ℕ) : Prop :=
  ∃ j < τ, i = chiE + j ∨ i = rhoE + j ∨ (∃ off < 2, i = curE + 2 * j + off) ∨
    ∃ off < 12, off % 6 ≠ 0 ∧ i = eR + 6 * j + off

/-- **A node of the loop reads in `vshLoopReg`**, its events by kind. -/
theorem vshLV_reads {τ eR chiE rhoE curE : ℕ} {f : FnId} {σ : Val}
    (hq : VshLV τ (ofK (addressOfIndex eR)) (ofK (addressOfIndex chiE)) (ofK (addressOfIndex rhoE))
      (ofK (addressOfIndex curE)) f σ)
    (hsh : ∀ e ∈ (Memory.Tree.node f σ [] []).events coreProgram, e.PlainShaped (guestTk f) σ) :
    ∀ e ∈ (Memory.Tree.node f σ [] []).events coreProgram, ∀ A ∈ e.plainAddrs (guestTk f) σ,
      ∃ i, A = addressOfIndex i ∧ vshLoopReg τ eR chiE rhoE curE i := by
  rcases hq with ⟨rfl, j, hj, h10⟩ | ⟨rfl, j, hj, h0, h33⟩ | ⟨rfl, j, hj, h1⟩
  · have hw := walk_flat σ [] vlPre vl_flat
      (fun s hs => Tables.dispOk_of_noDisp (List.all_eq_true.mp vl_noDisp s hs))
    rw [← vl_body] at hw
    have hat := path_atoms_all hw vl_plainLoads
    rw [Memory.events_node find_vl hw] at hsh ⊢
    refine reads_of_loads hsh (fun a ha => (Bool.and_eq_true _ _).mp (hat a ha) |>.1) fun d p off hm _ => ?_
    have h := ((Bool.and_eq_true _ _).mp (hat _ hm)).2
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [ldAddr, h10, ofK_addr_mul_gen_pow, Main.addr_ofK]
    exact ⟨_, rfl, j, hj, Or.inl rfl⟩
  · have hw := walk_flat σ [] srPre sr_flat
      (fun s hs => Tables.dispOk_of_noDisp (List.all_eq_true.mp sr_noDisp s hs))
    rw [← sr_body] at hw
    have hat := path_atoms_all hw sr_plainLoads
    rw [Memory.events_node find_sr hw] at hsh ⊢
    refine reads_of_loads hsh (fun a ha => (Bool.and_eq_true _ _).mp (hat a ha) |>.1) fun d p off hm hd => ?_
    have h := ((Bool.and_eq_true _ _).mp (hat _ hm)).2
    simp only [hd, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Nat.blt_eq, bne_iff_ne] at h
    rcases h with ⟨⟨rfl, ho⟩, hm6⟩ | ⟨rfl, rfl⟩
    · rw [ldAddr, h0, ofK_addr_mul_gen_pow, Main.addr_ofK]
      exact ⟨_, rfl, j, hj, Or.inr (Or.inr (Or.inr ⟨off, ho, hm6, by ring⟩))⟩
    · rw [ldAddr, h33, ofK_addr_mul_gen_pow, Main.addr_ofK]
      exact ⟨_, rfl, j, hj, Or.inr (Or.inl rfl)⟩
  · have hw := otr_walk σ
    have hat := path_atoms_all hw otr_plainLoads
    rw [Memory.events_node find_opening_tail_round hw] at hsh ⊢
    refine reads_of_loads hsh (fun a ha => (Bool.and_eq_true _ _).mp (hat a ha) |>.1) fun d p off hm _ => ?_
    have h := ((Bool.and_eq_true _ _).mp (hat _ hm)).2
    simp only [Bool.and_eq_true, beq_iff_eq, Nat.blt_eq] at h
    obtain ⟨rfl, ho⟩ := h
    rw [ldAddr, h1, ofK_addr_mul_gen_pow, Main.addr_ofK]
    exact ⟨_, rfl, j, hj, Or.inr (Or.inr (Or.inl ⟨off, ho, by ring⟩))⟩

/-- **The loop's re-chosen tree reads in `vshLoopReg`**, entered at round `0` on records at `g^eR` whose cursors step
two words a round from `g^curE`. -/
theorem vsh_loop_readsIn {rd : Reader} {ν : FnId → Val → V → E} (hfree : rd.free = true) {τ eR chiE rhoE curE : ℕ}
    (h0 : 0 < τ)
    (hcur : ∀ i < τ, LoadHolds rd (ofK (addressOfIndex eR) * gen ^ (6 * i)) 1
      (ofK (addressOfIndex curE) * gen ^ (2 * i)))
    {tabs : E} {t : Memory.Tree} {rets : List E} (hname : t.name = fn_idx% «verify_shift_loop0»)
    (hv : t.Valid coreProgram rd [gen ^ 0, gen ^ τ, ofK (addressOfIndex eR), ofK (addressOfIndex chiE),
      ofK (addressOfIndex rhoE), tabs] rets) :
    ∀ A ∈ (t.reout vshU ν).plainAddrs coreProgram guestTk, ∃ i, A = addressOfIndex i ∧
      vshLoopReg τ eR chiE rhoE curE i := by
  have hE := vl_every (chi := ofK (addressOfIndex chiE)) (rho := ofK (addressOfIndex rhoE)) hcur (τ - 1) 0 t
    (by omega) hname hv
  have hE' : (t.reout vshU ν).Every (VshLV τ (ofK (addressOfIndex eR)) (ofK (addressOfIndex chiE))
      (ofK (addressOfIndex rhoE)) (ofK (addressOfIndex curE))) :=
    every_reout t hE fun g σ hq => by
      have hk : ∀ v ∈ [V.n 0, .n 1, .n 10, .n 33], reoutVal vshU ν g σ v = σ v := fun v hv => by
        refine reoutVal_eq ?_
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        unfold vshU
        split_ifs <;> rcases hv with rfl | rfl | rfl | rfl <;> decide
      rcases hq with ⟨hg, j, hj, h10⟩ | ⟨hg, j, hj, h0, h33⟩ | ⟨hg, j, hj, h1⟩
      · exact Or.inl ⟨hg, j, hj, by rw [hk _ (by simp), h10]⟩
      · exact Or.inr (Or.inl ⟨hg, j, hj, by rw [hk _ (by simp), h0], by rw [hk _ (by simp), h33]⟩)
      · exact Or.inr (Or.inr ⟨hg, j, hj, by rw [hk _ (by simp), h1]⟩)
  have hv' := valid_reout (ν := ν) vshU_outOnly hfree t hv
  exact readsIn_of_every _ ((hE'.and (plainShapedAll guestTk rd _ _ _ hv')).mono fun f _ h =>
    vshLV_reads h.1 h.2)

/-! ## `verify_shift` -/

/-- **`verify_shift`'s token cells**: round record `j`'s first word, `j ≤ τ`, its records from `eW + 7`. -/
def vshTok (τ eW : ℕ) (A : K) : Prop := ∃ j ≤ τ, A = addressOfIndex (eW + 7 + 6 * j)

/-- **A cell of `verify_shift`'s buffers but a record's first word** is no token cell. -/
theorem vsh_not_tok {τ eW k : ℕ} (h28 : τ ≤ 28) (hk : k < 7 + 6 * (τ + 1)) (hoff : 7 ≤ k → (k - 7) % 6 ≠ 0) :
    ¬ vshTok τ eW (addressOfIndex (eW + k)) := by
  rintro ⟨j, hj, e⟩
  have := gpow_eq_win (a := eW) e ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  omega

-- The linter puts each named binder's type in weak head normal form: here `verify_shift`'s body.
set_option linter.constructorNameAsVariable false in
/-- **`verify_shift`'s honest tree, re-chosen, reads but by its token loads only in its caller's words or in its
buffers off its round records' first words**: `r_w` at `g^eW`, the records at `g^(eW + 7)` holding `vshLay`'s
words. -/
theorem vsh_tree_plainIn {rd : Reader} (hfree : rd.free = true) {τ : ℕ} (h0 : 0 < τ) (h28 : τ ≤ 28)
    {S : KeccakState} {chis out input prev xs point : List E} {oc ic : List E × E} {s' : Fs}
    (hrun : RunsTo (verifyShift (chis.take τ) out input prev) ⟨S, []⟩ xs (point, oc, ic) s')
    (hchl : τ ≤ chis.length) (hol : out.length = keccakOutputWords) (hil : input.length = keccakInputWords)
    (hpl : prev.length = keccakPrevWords.length) {curE chiE wdE rhoE owE tbE eW : ℕ} {tr : ℕ → E}
    (hm : MemLay rd (vshLay S xs chis out input prev τ (ofK (addressOfIndex curE)) tr eW (eW + 7)))
    {σ : Val} {ks : List Memory.Tree} {tok : E} {rets : List E}
    (hv : (Memory.Tree.node fn_idx% «verify_shift» σ (vshSizes τ) ks).Valid coreProgram rd
      [tok, ofK (addressOfIndex curE), gen ^ τ, ofK (addressOfIndex chiE), ofK (addressOfIndex wdE),
        ofK (addressOfIndex rhoE), ofK (addressOfIndex owE), ofK (addressOfIndex tbE)] rets)
    (h8 : σ (.n 8) = ofK (addressOfIndex eW)) (h440 : σ (.n 440) = ofK (addressOfIndex (eW + 7)))
    (ν : FnId → Val → V → E) :
    ((Memory.Tree.node fn_idx% «verify_shift» σ (vshSizes τ) ks).reout vshU ν).PlainIn coreProgram guestTk
      (RegionL (vshLin xs chis out input prev point (vshWts S (chis.take τ) point) curE chiE wdE rhoE owE)) := by
  obtain ⟨hxl, hptl⟩ := vsh_lengths hrun hchl
  have hopl : (out ++ prev ++ input).length = 103 := by
    rw [List.length_append, List.length_append, hol, hpl, hil]; rfl
  have hwl : (vshWts S (chis.take τ) point).length = 74 := vshWts_length _ _ _
  have hacc := vsh_accs (ν := ν) h0 h28 hv h440
  have hv' := valid_reout (ν := ν) vshU_outOnly hfree _ hv
  -- the caller's words
  have hlin : ∀ q ∈ vshLin xs chis out input prev point (vshWts S (chis.take τ) point) curE chiE wdE rhoE owE,
      ∀ i, q.1 ≤ i → i < q.1 + q.2.length →
        RegionL (vshLin xs chis out input prev point (vshWts S (chis.take τ) point) curE chiE wdE rhoE owE) i :=
    fun q hq i h1 h2 => ⟨q, hq, h1, h2⟩
  -- the node's valuation
  obtain ⟨fn, hf, hp, es, vs, hw, -, hes, hkv⟩ := hv
  rw [vsh_find, Option.some.injEq] at hf
  subst hf
  rw [vsh_params'] at hp
  simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil,
    List.cons_append, List.cons.injEq, and_true] at hp
  obtain ⟨-, -, p2, p3, p4, p5, p6, p7⟩ := hp
  have A : ∀ a ∈ vshAtoms, a.Holds rd σ := fun a ha => hes (.atom a) (Bridge.spine_on_path _ hw a (vsh_spine a ha))
  have c444 : σ (.n 444) = word 1 0 := A (.const (.n 444) (word 1 0)) (by simp [vshAtoms])
  have a445 : σ (.n 445) = σ (.n 444) + σ (.n 2) := A (.add (.n 445) (.n 444) (.n 2)) (by simp [vshAtoms])
  have c446 : σ (.n 446) = word 1 0 := A (.const (.n 446) (word 1 0)) (by simp [vshAtoms])
  have m447 : σ (.n 447) = σ (.n 2) * σ (.n 2) := A (.mul (.n 447) (.n 2) (.n 2)) (by simp [vshAtoms])
  have m448 : σ (.n 448) = σ (.n 447) * σ (.n 2) := A (.mul (.n 448) (.n 447) (.n 2)) (by simp [vshAtoms])
  have m449 : σ (.n 449) = σ (.n 448) * σ (.n 448) := A (.mul (.n 449) (.n 448) (.n 448)) (by simp [vshAtoms])
  have m450 : σ (.n 450) = σ (.n 440) * σ (.n 449) := A (.mul (.n 450) (.n 440) (.n 449)) (by simp [vshAtoms])
  have e450 : σ (.n 450) = ofK (addressOfIndex (eW + 7 + 6 * τ)) := by
    rw [m450, m449, m448, m447, p2, h440, ← ofK_addr_mul_gen_pow (eW + 7) (6 * τ)]; ring
  have l451 : LoadHolds rd (σ (.n 450)) 1 (σ (.n 451)) :=
    hes (.atom (.load (.n 451) (.n 450) 1)) (Bridge.spine_on_path _ hw _ vsh_ptr_spine)
  have hrec : ∀ j ≤ τ, LoadHolds rd (ofK (addressOfIndex (eW + 7)) * gen ^ (6 * j)) 1
      (ofK (addressOfIndex curE) * gen ^ (2 * j)) := fun j hj => by
    simpa [vshRecW] using vshLay_rec hm (j := j) hj 1 (by simp [vshRecW])
  have e451 : σ (.n 451) = ofK (addressOfIndex (curE + 2 * τ)) := by
    rw [e450, ← ofK_addr_mul_gen_pow (eW + 7) (6 * τ)] at l451
    rw [← ofK_addr_mul_gen_pow curE (2 * τ)]
    exact loadHolds_unique l451 (hrec τ le_rfl)
  have e445 : σ (.n 445) ≠ 0 := by
    rw [a445, c444, word_one, p2]
    intro h
    have := gen_pow_inj (a := 0) (b := τ) (by omega) (by omega) (by rw [pow_zero]; exact e_add_eq_zero_iff.mp h)
    omega
  -- the re-chosen valuation keeps the pointers
  have keep : ∀ v, v ∉ vshD → reoutVal vshU ν fn_idx% «verify_shift» σ v = σ v :=
    fun v hv => reoutVal_eq (by simpa [vshU] using hv)
  have k8 := keep (.n 8) (by simp [vshD])
  have k440 := keep (.n 440) (by simp [vshD])
  have k450 := keep (.n 450) (by simp [vshD])
  have k451 := keep (.n 451) (by simp [vshD])
  have k4 := keep (.n 4) (by simp [vshD])
  have k6 := keep (.n 6) (by simp [vshD])
  have hwf' := walk_flat (reoutVal vshU ν fn_idx% «verify_shift» σ) [.n 592, .n 595, .n 596, .n 599] vshPre vsh_flat
    (vsh_dispOk _)
  rw [← vsh_body'] at hwf'
  have hev : ∀ (bs : List ℕ) (ks' : List Memory.Tree),
      (Memory.Tree.node fn_idx% «verify_shift» (reoutVal vshU ν fn_idx% «verify_shift» σ) bs ks').events
        coreProgram = vshPre.flatMap (flEvs (reoutVal vshU ν fn_idx% «verify_shift» σ)) :=
    fun _ _ => Memory.events_node vsh_find hwf'
  -- its buffers' cells are its data cells
  have hdata : ∀ ks' k, k < 7 + 6 * (τ + 1) →
      (Memory.Tree.node fn_idx% «verify_shift» (reoutVal vshU ν fn_idx% «verify_shift» σ) (vshSizes τ) ks').DataAddrs
        coreProgram (addressOfIndex (eW + k)) := by
    intro ks' k hk
    refine Or.inl (bufAddrs_node.mpr (Or.inl ?_))
    have hal : (allocDsts ((Memory.Tree.node fn_idx% «verify_shift» (reoutVal vshU ν fn_idx% «verify_shift» σ)
        (vshSizes τ) ks').events coreProgram)).zip (vshSizes τ) = [(.n 8, 7), (.n 440, 6 * (τ + 1))] := by
      rw [hev, allocDsts_flat vsh_sFlat, vsh_sAllocs]; rfl
    rw [ownBufAddrs, hal]
    by_cases hk7 : k < 7
    · exact ⟨(.n 8, 7), List.mem_cons_self .., k, hk7, by rw [k8, h8, Main.addr_ofK]⟩
    · exact ⟨(.n 440, 6 * (τ + 1)), List.mem_cons_of_mem _ (List.mem_singleton_self _), k - 7, by omega, by
        rw [k440, h440, Main.addr_ofK, show eW + 7 + (k - 7) = eW + k by omega]⟩
  rw [reout_node'] at hacc hv' ⊢
  refine plainIn_owner (vshTok τ eW) (fun A hA => ?_) ?_ ?_
  · -- its token stores: its records' first words
    rw [hacc] at hA
    obtain ⟨i, hi, e⟩ := chainAccs_addr hA
    simp only at e
    exact ⟨i, hi, by rw [e, recCell, Main.addr_ofK]⟩
  · -- its own reads
    rw [hev]
    have hsh : ∀ e ∈ vshPre.flatMap (flEvs (reoutVal vshU ν fn_idx% «verify_shift» σ)),
        e.PlainShaped (guestTk fn_idx% «verify_shift») (reoutVal vshU ν fn_idx% «verify_shift» σ) := fun e he =>
      (Memory.Tree.every_node.mp (plainShapedAll guestTk rd _ _ rets hv')).1 e (by rw [hev]; exact he)
    have hat := path_atoms_all hwf' vsh_plainLoads
    refine reads_of_loads hsh (fun a ha => ((Bool.and_eq_true _ _).mp (hat a ha)).1) fun d p off hm hd => ?_
    have h := ((Bool.and_eq_true _ _).mp (hat _ hm)).2
    simp only [hd, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Nat.blt_eq] at h
    rcases h with ((((⟨rfl, ho⟩ | ⟨rfl, ho⟩) | ⟨rfl, ho⟩) | ⟨rfl, rfl⟩) | ⟨⟨rfl | rfl, ho0⟩, ho⟩)
    · rw [ldAddr, k8, h8, Main.addr_ofK]
      exact Or.inr ⟨hdata _ off (by omega), vsh_not_tok h28 (by omega) fun h => by omega⟩
    · rw [ldAddr, k4, p4, Main.addr_ofK]
      exact Or.inl ⟨_, rfl, hlin (wdE, out ++ prev ++ input) (by simp [vshLin]) _ (by simp only; omega)
        (by simp only; omega)⟩
    · rw [ldAddr, k6, p6, Main.addr_ofK]
      exact Or.inl ⟨_, rfl, hlin (owE, vshWts S (chis.take τ) point) (by simp [vshLin]) _ (by simp only; omega)
        (by simp only; omega)⟩
    · rw [ldAddr, k451, e451, Main.addr_ofK]
      exact Or.inl ⟨_, rfl, hlin (curE, xs) (by simp [vshLin]) _ (by simp only; omega) (by simp only; omega)⟩
    · rw [ldAddr, k440, h440, Main.addr_ofK, Nat.add_assoc]
      exact Or.inr ⟨hdata _ (7 + off) (by omega), vsh_not_tok h28 (by omega) fun _ => by omega⟩
    · rw [ldAddr, k450, e450, Main.addr_ofK, Nat.add_assoc, Nat.add_assoc]
      exact Or.inr ⟨hdata _ (7 + (6 * τ + off)) (by omega), vsh_not_tok h28 (by omega) fun _ => by omega⟩
  · -- its loop
    intro k' hk'
    rw [reoutKids_eq_map] at hk'
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hk'
    have hcs : calls es = [⟨fn_idx% «verify_shift_loop0», [.n 446, .n 2, .n 440, .n 3, .n 5, .n 7], [],
        decide (σ (.n 445) ≠ 0)⟩] := by
      rw [calls_of_walk_flat vsh_find vsh_body' vsh_flat (vsh_dispOk σ) _ es vs vsh_find hw, flatCalls,
        Tables.filterMap_callSF vsh_noDisp, vsh_calls]
      rfl
    rw [hcs] at hkv
    obtain _ | ⟨k0, _ | ⟨k1, ks⟩⟩ := ks
    · exact (List.not_mem_nil hk).elim
    · obtain rfl := List.mem_singleton.mp hk
      obtain ⟨hkn, hkv0, -⟩ := hkv
      simp only [e445, ne_eq, not_false_eq_true, decide_true, ↓reduceIte, List.map_cons, List.map_nil] at hkv0
      rw [c446, word_one, p2, h440, p3, p5, p7, ← pow_zero gen] at hkv0
      have hread := vsh_loop_readsIn (ν := ν) hfree h0 (fun i hi => hrec i (by omega)) hkn hkv0
      refine ⟨vshLoopReg τ (eW + 7) chiE rhoE curE, fun A hA => Or.inl (hread A hA), fun i hi => ?_⟩
      obtain ⟨j, hj, h | h | ⟨off, ho, h⟩ | ⟨off, ho, hm6, h⟩⟩ := hi <;> subst h
      · exact Or.inl ⟨_, rfl, hlin (chiE, chis) (by simp [vshLin]) _ (by simp only; omega) (by simp only; omega)⟩
      · exact Or.inl ⟨_, rfl, hlin (rhoE, point) (by simp [vshLin]) _ (by simp only; omega) (by simp only; omega)⟩
      · exact Or.inl ⟨_, rfl, hlin (curE, xs) (by simp [vshLin]) _ (by simp only; omega) (by simp only; omega)⟩
      · rw [show eW + 7 + 6 * j + off = eW + (7 + 6 * j + off) by omega]
        exact Or.inr ⟨hdata _ _ (by omega), vsh_not_tok h28 (by omega) fun _ => by omega⟩
    · exact hkv.2.2.elim

end

end LeanVM.Guest.B1
