/-
  LeanVM.Guest.B1.VsC.KRoundsA

  `layer_rounds__L{n}` completes placed, storing its challenges into its caller's `point`.
-/

module

public import LeanVM.Guest.B1.VsC.RsRowsAllA
public import LeanVM.Guest.B1.KeccakGkr.LayerRounds
public import LeanVM.Guest.B1.KeccakGkr.PackChain
public import LeanVM.Guest.B1.Bits.GrindFwd
public import LeanVM.Guest.B1.Bits.GrindWin
public import LeanVM.Guest.B1.Bits.GrindRc
import LeanVM.Guest.CoreRef

/-!
# `layer_rounds`, placed

`layer_rounds__L{n}(fs0..fs4, cursor, run, prev_point, point, tabs)`, `n ≤ 16` (the guest stream's
template `lrBody n`, `KeccakGkr/LayerRounds.lean`), has no words of its own: it reads the `n`
coordinates at `prev_point`, the `3n` words at the cursor (each round's `g₁`, `g₂` and nonce) and the
window table `tabs` (its inlined `grind_check`s), and stores round `q`'s challenge at `point[q]`, in
its caller's buffer. On every memory holding these and the honest challenges (`packRunF`'s) at
`point`, defined below `2^11` (the windows' range checks), the forward evaluation of the body on the
oracle `lrW` (the grinds' honest windows) holds every atom (`callAtA_fwdH`): the atoms outside the
grinds by their equations and the memory (`lrNG`, `lrOkA`); the rounds chain by `eqRound`, their
grinds passing on the honest nonces (`lrRound_factsC`, `lr_chainC`), so the stored words are
`packRunF`'s and each grind's word is the honest one, at which its inlined `grind_check` holds and is
exact (`gcInline_holds_of_good`, `gcInline_exact_of_vals`), its loads reading the window table
(`gcPtrs_of_good`). The template's shape facts are one kernel decision per specialization
(`lrOkA`).
-/

namespace LeanVM.Guest.B1.VsC

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.B1
open LeanVM.Guest.Complete LeanVM.Guest.B1.Fwd LeanVM.Guest.Value LeanVM.Guest
open LeanVM.Guest.B1.VerifySub
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

variable {fs : String → ℕ} {al : String → Bool} {cert : String → V → ℕ}

/-! ## A straight leaf whose every atom holds -/

/-- **A straight leaf completes placed** on its forward evaluation, every atom holding and exact on
each memory: `callAtA_fwd` with the atoms' relations given whole (an inlined `grind_check`'s range
checks hold by its honest values rather than by a side condition). -/
theorem callAtA_fwdH {k : ℕ} {f : String} {fn : Fn} {args rets : List E} {R D : ℕ → Prop}
    {Out Pre : Reader → Prop} {fp c : ℕ} (w : ℕ → E) (bufs : List ℕ) (W : Words)
    (hfind : coreProgram.find? f = some fn) (hlp : coreProgram.loop f = false)
    (hparams : fn.params = (List.range args.length).map V.n) (hck : leafChecks args.length fn.body = true)
    (hW : WordsInA W (fp + 2) (fp + fs f) c (c + bufs.sum)) (hO : ∀ rd, HoldsWords rd W → Out rd)
    (hD : ∀ i, D i → c ≤ i ∧ i < c + bufs.sum)
    (h : ∀ rd, LowDef k rd → HoldsWords rd W → Pre rd → ∀ σ, σ = fwdVal rd w args fn.body →
      (∀ a, Stmt.atom a ∈ fn.body → a.Holds rd σ) ∧
      (∀ a, Stmt.atom a ∈ fn.body → a.Exact rd σ) ∧
      (∀ vs, retOf fn.body = some vs → vs.map σ = rets) ∧
      allocs σ ((atomsOf fn.body).map Ev.atom) = bufs ∧
      (allocDsts ((atomsOf fn.body).map Ev.atom)).map σ = (bases c bufs).map (fun b => ofK (addressOfIndex b)) ∧
      ∀ A ∈ loadAddrs σ ((atomsOf fn.body).map Ev.atom), ∃ i, A = addressOfIndex i ∧
        ((c ≤ i ∧ i < c + bufs.sum) ∨ R i)) :
    CallAtA fs al cert k f args rets R D Out Pre PostQuiet (fs f) fp c (c + bufs.sum) := by
  simp only [leafChecks, Bool.and_eq_true] at hck
  obtain ⟨⟨hc, hr⟩, hok⟩ := hck
  obtain ⟨c', hc⟩ := Option.isSome_iff_exists.mp hc
  obtain ⟨vs, hr⟩ := Option.isSome_iff_exists.mp hr
  obtain ⟨ss, hbody, hss⟩ := retOf_spec hr
  have hat : atomsOf fn.body = atomsOf ss := by rw [hbody, atomsOf_append_ret]
  have hok' : ∀ a ∈ atomsOf ss, leafAtomOk a = true := fun a ha => List.all_eq_true.mp hok a (hat ▸ ha)
  have hq : (atomsOf ss).all atomQuiet = true := List.all_eq_true.mpr fun a ha => by
    have := hok' a ha; simp only [leafAtomOk, Bool.and_eq_true] at this; exact this.1.1
  have hb' : fn.body = (atomsOf ss).map Stmt.atom ++ [.ret vs] := by rw [hbody, ← eq_map_atomsOf hss]
  refine callAtA_leaf bufs W hlp hW hO hD fun rd hl hw hp => ?_
  set σ := fwdVal rd w args fn.body with hσ
  obtain ⟨hA, hex, hret, hal, hdst, hlo⟩ := h rd hl hw hp σ rfl
  have hw' : walk σ fn.body = .ret ((atomsOf ss).map Ev.atom) vs := by rw [hb']; exact walk_atoms _ _ vs
  have hmem : ∀ a ∈ atomsOf ss, Stmt.atom a ∈ fn.body := fun a ha => by
    rw [hbody]; exact List.mem_append_left _ (mem_of_mem_atomsOf ha)
  have hframe : ((atomsOf ss).all fun a => match a with | .frameAddr .. => false | _ => true) = true :=
    List.all_eq_true.mpr fun a ha => by
      have := hok' a ha; simp only [leafAtomOk, Bool.and_eq_true] at this; exact this.1.2
  have hheap : ((atomsOf ss).all fun a => (atomHeapDest? a).isNone) = true :=
    List.all_eq_true.mpr fun a ha => by
      have := hok' a ha; simp only [leafAtomOk, Bool.and_eq_true] at this; exact this.2
  rw [hat] at hal hdst hlo
  refine ⟨σ, fn, (atomsOf ss).map Ev.atom, vs, hfind, by rw [hparams]; exact fwd_params hc, hw', hret vs hr,
    calls_atoms _, hal, ⟨hdst, by rw [addrs_atoms _ hframe]; simp⟩,
    holds_atoms fun a h' => hA a (hmem a h'), hlo, by rw [heapHintAddrs_atoms _ hheap]; simp, ?_, ?_⟩
  · rw [Tree.pops_node (P := coreProgram) hfind hw']; exact splice_quiet _ hq _
  · rw [Tree.every_node]
    refine ⟨fun e he => ?_, by rw [Tree.EveryKids]; trivial⟩
    rw [Complete.events_node hfind hw'] at he
    obtain ⟨a, ha', rfl⟩ := List.mem_map.mp he
    exact hex a (hmem a ha')

theorem loadOkB3 {a b c n1 n2 n3 : ℕ} {d q : V} {off : ℕ}
    (h : loadOkB [(a, n1), (b, n2), (c, n3)] (.load d q off) = true) :
    (q = .n a ∧ off < n1) ∨ (q = .n b ∧ off < n2) ∨ (q = .n c ∧ off < n3) := by
  simpa [loadOkB, or_assoc] using h

/-- An atom with its equations, and its side condition where it needs one, holds. -/
theorem atom_holds_ng {rd : Reader} {S : List Atom} {w : ℕ → E} {σ : Val} {a : Atom}
    (hg : Good rd S w σ a) (hs : needsSide a = true → Side rd S σ a) : a.Holds rd σ :=
  atoms_holds (atoms := [a]) (fun b hb => by rw [List.mem_singleton.mp hb]; exact hg)
    (fun b hb hn => by rw [List.mem_singleton.mp hb] at hn ⊢; exact Or.inr (hs hn)) a
    List.mem_cons_self

/-- A word `p·g^m` read at `t` is `p` read at `m + t`. -/
theorem addr_genK (p : E) (m t : ℕ) :
    (p * gen ^ m).limb 0 * addressOfIndex t = p.limb 0 * addressOfIndex (m + t) := by
  rw [gen_pow_eq_ofK, limb0_mul_ofK, mul_assoc]
  congr 1
  simp only [Parameters.addressOfIndex, pow_add]

/-! ## Grinds -/

section Grind

variable {rd : Reader} {σ : Val}

/-- **A grind's permutation as an atom, its proof of work passing**: `grind_atom` from `GrindOk`;
the permutation's output `1` is the nonce's permutation's cell `1`. -/
theorem grind_atom_ok {ins : List V} {o bits : ℕ} {s : Fs} {n : E} (hb : bits ≠ 0)
    (hlen : s.pend.length ≠ rateScalars)
    (hk : (Atom.keccak ins ((List.range 13).map fun k ↦ .n (o + k)) false false).Holds rd σ)
    (hin : ins.map σ = rateOf (s.pend ++ [(n, dsPowNonce)]) ++ s.cap) (hok : s.GrindOk bits n) :
    σ (.n (o + 1)) = cellsOfState (s.nonceState n) false ⟨1, by omega⟩ ∧
      s.grindSqueeze bits n = (σ (.n o),
        ⟨[σ (.n (o + 8)), σ (.n (o + 9)), σ (.n (o + 10)), σ (.n (o + 11)), σ (.n (o + 12))], []⟩) := by
  obtain ⟨-, -, hout⟩ := keccak_outs hk
  have hst : s.nonceState n = permOf (ins.map σ) := by
    rw [Fs.nonceState, hin]
    simp only [Fs.absorb, hlen, ↓reduceIte]
    rfl
  have h1 : σ (.n (o + 1)) = cellsOfState (s.nonceState n) false ⟨1, by omega⟩ := by
    rw [hst]
    have := hout 1 (by omega)
    simpa [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range] using this
  have hpow : ((σ (.n (o + 1))).limb 0).lane.toNat % 2 ^ bits = 0 := by
    rw [h1]; exact (grindOk_iff hb n).mp hok
  exact ⟨h1, (grind_atom hb hlen hk hin hpow).2⟩

/-- A grind's proof of work, as the low bits of its permutation's cell `1`. -/
theorem grind_low {s : Fs} {n : E} {bits : ℕ} (hb : bits ≠ 0) (hok : s.GrindOk bits n) :
    ((cellsOfState (s.nonceState n) false ⟨1, by omega⟩).limb 0).lane.toNat % 2 ^ bits = 0 :=
  (grindOk_iff hb n).mp hok

/-- The grinds of a prefix of rounds pass. -/
theorem grindsOk_prefix {bits : ℕ} : ∀ (l1 l2 : List (List E × E)) (s : Fs),
    GrindsOk bits (l1 ++ l2) s → GrindsOk bits l1 s
  | [], _, _, _ => trivial
  | (_, _) :: l1, l2, _, ⟨h0, h⟩ => ⟨h0, grindsOk_prefix l1 l2 _ h⟩

/-- **The pack rounds' grinds, split**: those of a prefix of rounds, and those of the rest from the
sponge after the prefix. -/
theorem grindsOk_packRunF_append : ∀ (A : List E) (MA MB : List (E × E × E)) (v : E) (s : Fs),
    MA.length = A.length → GrindsOk grindBits3 (grinds2 (MA ++ MB)) s →
    GrindsOk grindBits3 (grinds2 MA) s ∧ GrindsOk grindBits3 (grinds2 MB) (packRunF A MA v s).2
  | [], [], _, _, _, _, h => ⟨trivial, h⟩
  | r :: A, (g1, g2, n) :: MA, MB, v, s, hl, ⟨h0, h⟩ => by
    have ih := grindsOk_packRunF_append A MA MB
      (polyEval [v + r * sumE [g1, g2], g1, g2]
        ((s.absorbAll [g1, g2] dsObserve).grindSqueeze grindBits3 n).1)
      ((s.absorbAll [g1, g2] dsObserve).grindSqueeze grindBits3 n).2 (by simpa using hl) h
    exact ⟨⟨h0, ih.1⟩, by simpa only [packRunF] using ih.2⟩
  | [], _ :: _, _, _, _, hl, _ | _ :: _, [], _, _, _, hl, _ => by simp at hl

/-- An inlined `grind_check`'s atoms hold, at a deployed `b`, on the caller's evaluated valuation
(`gcInline_holds_of_good`). -/
theorem gcAtoms_holds {S : List Atom} {wo : ℕ → E} {b o : ℕ} (hb : b ∈ grindBitsDeployed)
    (hb' : b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 6) {w tabs : V}
    (hwo : w.idx < o) (hto : tabs.idx < o)
    (hg : ∀ s ∈ gcInlineT b o w tabs, GoodS rd S wo σ s)
    (hS : ∀ a ∈ S, loadInto o (o + (gcLen b - 2)) a = false)
    (hrc : ∀ v ≤ 11, ∀ e < 2 ^ v, ∃ y t1 t2 : E, LoadHolds rd (gen ^ e) 0 t1 ∧
      wBound v = gen ^ e * y ∧ LoadHolds rd y 0 t2)
    (ht : WinTabs rd (σ tabs))
    (hwin : ∀ j ≤ gcW b, wo (o + j) = gcWin b (σ w) j)
    (hlow : ((σ w).limb 0).lane.toNat % 2 ^ b = 0) :
    ∀ a, Stmt.atom a ∈ gcInlineT b o w tabs → a.Holds rd σ :=
  ((holdsList_atoms (C := fun _ _ _ ↦ True) (gcInlineT_atoms' hb' o w tabs) True (fun _ ↦ True)).1
    (gcInline_holds_of_good hb hwo hto hg hS hrc ht hwin hlow trivial)).1

/-- The raw table reads' pointers of `grind_check`'s expansion. -/
def gcPtrsRaw (b : ℕ) : List V :=
  .n (gcW b + 7) :: (List.range (gcW b)).map fun i => .n (gcW b + 9 * (i + 1) + 6)

/-- What the kernel checks of `grind_check`'s expansion: its loads read at offset `0` through
`gcPtrsRaw`. -/
def gcLoadsB (b : ℕ) : Bool :=
  (gcPre b).all fun s => match s with
    | .atom (.load _ p off) => (gcPtrsRaw b).contains p && off == 0
    | _ => true

theorem gcLoadsB_1 : gcLoadsB 1 = true := by decide +kernel

theorem gcLoadsB_2 : gcLoadsB 2 = true := by decide +kernel

/-- **An inlined `grind_check`'s loads** read through `gcPtrs` at offset `0`. -/
theorem gc_load_ptr {b o : ℕ} (hb : gcLoadsB b = true) {w tabs d p : V} {off : ℕ}
    (h : Stmt.atom (.load d p off) ∈ gcInlineT b o w tabs) : p ∈ gcPtrs b o ∧ off = 0 := by
  obtain ⟨s0, hs0, e0⟩ := renameList_mem_inv h
  have hc := List.all_eq_true.mp hb s0 hs0
  cases s0 with
  | atom a0 =>
    cases a0 with
    | load d0 p0 off0 =>
      simp only [Stmt.rename, Atom.rename, Stmt.atom.injEq, Atom.load.injEq] at e0
      obtain ⟨-, rfl, rfl⟩ := e0
      simp only [Bool.and_eq_true, List.contains_iff_mem, beq_iff_eq] at hc
      obtain ⟨hp, rfl⟩ := hc
      refine ⟨?_, rfl⟩
      simp only [gcPtrsRaw, List.mem_cons, List.mem_map, List.mem_range] at hp
      simp only [gcPtrs, List.mem_cons, List.mem_map, List.mem_range]
      have key : ∀ k, 2 ≤ k → ∀ m, o + k - 2 = m → gcRen o w tabs (.n k) = .n m :=
        fun k hk m hm ↦ by rw [gcRen_own o w tabs hk, hm]
      rcases hp with rfl | ⟨i, hi, rfl⟩
      · exact Or.inl (key _ (by omega) _ (by omega))
      · exact Or.inr ⟨i, hi, (key _ (by omega) _ (by omega)).symm⟩
    | _ => simp [Stmt.rename, Atom.rename] at e0
  | _ => simp [Stmt.rename] at e0

end Grind

/-! ## The template's parts -/

/-- Round `q`'s statements before its grind's `grind_check`. -/
def lrPreK (q : ℕ) : List Stmt :=
  [.atom (.load (.n (lrB q)) (.n 7) q)] ++ fsNextT (.n 5) (3 * q) (lrB q + 1) ++
    fsNextT (.n 5) (3 * q + 1) (lrB q + 4) ++ fsNonceT (.n 5) (3 * q + 2) (lrB q + 7) ++
  [.atom (.const (.n (lrB q + 10)) (word 0 0)), .atom (.const (.n (lrB q + 11)) (word 0 0)),
    keccakA ([.n (lrB q + 2), .n (lrB q + 3), .n (lrB q + 5), .n (lrB q + 6), .n (lrB q + 8),
      .n (lrB q + 9), .n (lrB q + 10), .n (lrB q + 11)] ++ lrCap q)
      ((List.range 13).map fun k ↦ .n (lrC q + k))]

/-- Round `q`'s inlined `grind_check`. -/
def lrGc (q : ℕ) : List Stmt := gcInlineT 2 (lrC q + 13) (.n (lrC q + 1)) (.n 9)

/-- Round `q`'s statements after it: the store, the claim. -/
def lrPost (q : ℕ) : List Stmt :=
  [.atom (.load (.n (lrC q)) (.n 8) q), .atom (.add (.n (lrC q + 77)) (.n (lrB q)) (.n (lrC q))),
    .atom (.mul (.n (lrC q + 78)) (.n (lrC q + 77)) (.n (lrB q + 1))),
    .atom (.add (.n (lrC q + 79)) (lrCl q) (.n (lrC q + 78))),
    .atom (.mul (.n (lrC q + 80)) (.n (lrC q)) (.n (lrC q))),
    .atom (.add (.n (lrC q + 81)) (.n (lrB q)) (.n (lrC q + 80))),
    .atom (.mul (.n (lrC q + 82)) (.n (lrC q + 81)) (.n (lrB q + 4))),
    .atom (.add (.n (lrC q + 83)) (.n (lrC q + 79)) (.n (lrC q + 82)))]

theorem lrRound_split (q : ℕ) : lrRound q = lrPreK q ++ lrGc q ++ lrPost q := rfl

/-- The statements outside the grinds. -/
def lrNG (n : ℕ) : List Stmt :=
  lrHead ++ ((List.range n).map fun q ↦ lrPreK q ++ lrPost q).flatten ++ lrTail n

/-- Round `q`'s store: its challenge at `point[q]`. -/
def lrStore (q : ℕ) : Atom := .load (.n (lrC q)) (.n 8) q

/-- The stores of `lrBody n`. -/
def lrStores (n : ℕ) : List Atom := (List.range n).map lrStore

/-- What the kernel checks of `layer_rounds__L{n}`'s template: a straight leaf; outside the grinds
its loads through `prev_point`, the cursor and `point`, and no hint; no allocation; its stores the
challenges'; its returns `lrRets n`. -/
def lrOkA (n : ℕ) : Bool :=
  leafChecks 10 (lrBody n) &&
    (atomsOf (lrNG n)).all (loadOkB [(7, n), (5, 3 * n), (8, n)]) &&
    (atomsOf (lrBody n)).all (fun a => !atomAllocB a) &&
    storesOf 10 (lrBody n) == lrStores n && retOf (lrBody n) == some (lrRets n)

theorem mem_lrBody {n : ℕ} {a : Atom} (h : Stmt.atom a ∈ lrBody n) :
    Stmt.atom a ∈ lrNG n ∨ ∃ q < n, Stmt.atom a ∈ lrGc q := by
  simp only [lrBody, lrPreBody, lrNG, List.mem_append, List.mem_flatten, List.mem_map,
    List.mem_range, List.mem_singleton, reduceCtorEq, or_false] at h ⊢
  rcases h with (h | ⟨l, ⟨q, hq, rfl⟩, h⟩) | h
  · exact Or.inl (Or.inl (Or.inl h))
  · rw [lrRound_split, List.mem_append, List.mem_append] at h
    rcases h with (h | h) | h
    · exact Or.inl (Or.inl (Or.inr ⟨_, ⟨q, hq, rfl⟩, List.mem_append_left _ h⟩))
    · exact Or.inr ⟨q, hq, h⟩
    · exact Or.inl (Or.inl (Or.inr ⟨_, ⟨q, hq, rfl⟩, List.mem_append_right _ h⟩))
  · exact Or.inl (Or.inr h)

theorem mem_lrBody_gc {n q : ℕ} (hq : q < n) {s : Stmt} (h : s ∈ lrGc q) : s ∈ lrBody n := by
  simp only [lrBody, lrPreBody, List.mem_append, List.mem_flatten, List.mem_map, List.mem_range]
  exact Or.inl (Or.inl (Or.inr ⟨_, ⟨q, hq, rfl⟩, by rw [lrRound_split]; simp [h]⟩))

theorem mem_lrBody_ng {n : ℕ} {s : Stmt} (h : s ∈ lrNG n) : s ∈ lrBody n := by
  simp only [lrBody, lrPreBody, lrNG, List.mem_append, List.mem_flatten, List.mem_map,
    List.mem_range] at h ⊢
  rcases h with (h | ⟨l, ⟨q, hq, rfl⟩, h⟩) | h
  · exact Or.inl (Or.inl (Or.inl h))
  · refine Or.inl (Or.inl (Or.inr ⟨_, ⟨q, hq, rfl⟩, ?_⟩))
    rw [lrRound_split]
    simp only [List.mem_append] at h ⊢
    tauto
  · exact Or.inl (Or.inr h)

theorem mem_lrNG_round {n q : ℕ} (hq : q < n) {s : Stmt} (h : s ∈ lrPreK q ∨ s ∈ lrPost q) :
    s ∈ lrNG n := by
  simp only [lrNG, List.mem_append, List.mem_flatten, List.mem_map, List.mem_range]
  exact Or.inl (Or.inr ⟨_, ⟨q, hq, rfl⟩, by simpa only [List.mem_append] using h⟩)

theorem mem_lrNG_head {n : ℕ} {s : Stmt} (h : s ∈ lrHead) : s ∈ lrNG n := by
  simp only [lrNG, List.mem_append]
  exact Or.inl (Or.inl h)

theorem mem_lrNG_tail {n : ℕ} {s : Stmt} (h : s ∈ lrTail n) : s ∈ lrNG n := by
  simp only [lrNG, List.mem_append]
  exact Or.inr h

/-! ## A round, completely -/

section Round

variable {rd : Reader} {σ : Val}

theorem lrPre_fsNext {q off b : ℕ} (hm : ∀ s ∈ fsNextT (.n 5) off b, s ∈ lrPreK q)
    (H : ∀ a, Stmt.atom a ∈ lrPreK q → (∀ d o, a ≠ .load d (.n 8) o) → a.Holds rd σ) :
    LoadHolds rd (σ (.n 5)) off (σ (.n b)) ∧ FsPackOk σ (.n b) (b + 1) dsObserve :=
  fsNextT_facts fun a ha ↦ H a (hm _ ha) fun d o he ↦ by
    subst he; simp [fsNextT, fsPackT] at ha

/-- **Round `q`'s reads**, from its atoms before the grind. -/
theorem lrRound_loads {q : ℕ}
    (H : ∀ a, Stmt.atom a ∈ lrPreK q → (∀ d o, a ≠ .load d (.n 8) o) → a.Holds rd σ) :
    LoadHolds rd (σ (.n 7)) q (σ (.n (lrB q))) ∧
      LoadHolds rd (σ (.n 5)) (3 * q) (σ (.n (lrB q + 1))) ∧
      LoadHolds rd (σ (.n 5)) (3 * q + 1) (σ (.n (lrB q + 4))) ∧
      LoadHolds rd (σ (.n 5)) (3 * q + 2) (σ (.n (lrB q + 7))) := by
  have l0 : LoadHolds rd (σ (.n 7)) q (σ (.n (lrB q))) :=
    H (.load (.n (lrB q)) (.n 7) q) (by simp [lrPreK]) (by simp)
  have l1 := (lrPre_fsNext (q := q) (off := 3 * q) (b := lrB q + 1)
    (fun s hs ↦ by simp [lrPreK, hs]) H).1
  have l2 := (lrPre_fsNext (q := q) (off := 3 * q + 1) (b := lrB q + 4)
    (fun s hs ↦ by simp [lrPreK, hs]) H).1
  have ln : LoadHolds rd (σ (.n 5)) (3 * q + 2) (σ (.n (lrB q + 7))) :=
    H (.load (.n (lrB q + 7)) (.n 5) (3 * q + 2)) (by simp [lrPreK, fsNonceT]) (by simp)
  exact ⟨l0, l1, l2, ln⟩

/-- **Round `q`, completely**: from its atoms but its grind's and its store, its grind passing,
the grind's word is the nonce's permutation's cell `1` and `eqRound` of the round's words gives
the challenge, the claim and the capacity after. -/
theorem lrRound_factsC {q : ℕ}
    (H : ∀ a, (Stmt.atom a ∈ lrPreK q ∨ Stmt.atom a ∈ lrPost q) → (∀ d o, a ≠ .load d (.n 8) o) →
      a.Holds rd σ)
    (hok : ((⟨(lrCap q).map σ, []⟩ : Fs).absorbAll [σ (.n (lrB q + 1)), σ (.n (lrB q + 4))]
      dsObserve).GrindOk grindBits3 (σ (.n (lrB q + 7)))) :
    σ (.n (lrC q + 1)) = cellsOfState (((⟨(lrCap q).map σ, []⟩ : Fs).absorbAll
        [σ (.n (lrB q + 1)), σ (.n (lrB q + 4))] dsObserve).nonceState (σ (.n (lrB q + 7)))) false
        ⟨1, by omega⟩ ∧
      eqRound ⟨(lrCap q).map σ, []⟩ (σ (.n (lrB q + 1))) (σ (.n (lrB q + 4))) (σ (.n (lrB q)))
        (σ (lrCl q)) (σ (.n (lrB q + 7))) =
        (σ (.n (lrC q)), σ (.n (lrC q + 83)), ⟨(cap5 (lrC q + 8)).map σ, []⟩) := by
  have Hp : ∀ a, Stmt.atom a ∈ lrPreK q → (∀ d o, a ≠ .load d (.n 8) o) → a.Holds rd σ :=
    fun a ha hn ↦ H a (Or.inl ha) hn
  have Hq : ∀ a, Stmt.atom a ∈ lrPost q → (∀ d o, a ≠ .load d (.n 8) o) → a.Holds rd σ :=
    fun a ha hn ↦ H a (Or.inr ha) hn
  obtain ⟨-, p1⟩ := lrPre_fsNext (q := q) (off := 3 * q) (b := lrB q + 1)
    (fun s hs ↦ by simp [lrPreK, hs]) Hp
  obtain ⟨-, p2⟩ := lrPre_fsNext (q := q) (off := 3 * q + 1) (b := lrB q + 4)
    (fun s hs ↦ by simp [lrPreK, hs]) Hp
  have pn : FsPackOk σ (.n (lrB q + 7)) (lrB q + 7 + 1) dsPowNonce :=
    ⟨Hp (.copy (.n (lrB q + 7 + 1)) (.n (lrB q + 7))) (by simp [lrPreK, fsNonceT, fsPackT])
      (by simp), Hp (.const (.n (lrB q + 7 + 1 + 1)) (word 0 dsPowNonce))
      (by simp [lrPreK, fsNonceT, fsPackT]) (by simp)⟩
  have hk : (Atom.keccak ([V.n (lrB q + 2), .n (lrB q + 3), .n (lrB q + 5), .n (lrB q + 6),
      .n (lrB q + 8), .n (lrB q + 9), .n (lrB q + 10), .n (lrB q + 11)] ++ lrCap q)
      ((List.range 13).map fun k ↦ .n (lrC q + k)) false false).Holds rd σ :=
    Hp _ (by simp [lrPreK, keccakA]) (by simp)
  have z0 : σ (.n (lrB q + 10)) = 0 := by
    have := Hp (.const (.n (lrB q + 10)) (word 0 0)) (by simp [lrPreK]) (by simp)
    simpa [Atom.Holds, word_zero] using this
  have z1 : σ (.n (lrB q + 11)) = 0 := by
    have := Hp (.const (.n (lrB q + 11)) (word 0 0)) (by simp [lrPreK]) (by simp)
    simpa [Atom.Holds, word_zero] using this
  have s1 := fsNext_scalar p1
  have s2 := fsNext_scalar p2
  have sn := fsNonce_scalar pn
  have habs : (⟨(lrCap q).map σ, []⟩ : Fs).absorbAll [σ (.n (lrB q + 1)), σ (.n (lrB q + 4))]
      dsObserve = ⟨(lrCap q).map σ, [(σ (.n (lrB q + 1)), dsObserve),
        (σ (.n (lrB q + 4)), dsObserve)]⟩ := rfl
  rw [habs] at hok
  have q0 := grind_atom_ok (s := ⟨(lrCap q).map σ, [(σ (.n (lrB q + 1)), dsObserve),
      (σ (.n (lrB q + 4)), dsObserve)]⟩) (n := σ (.n (lrB q + 7))) (bits := grindBits3)
    (by rw [grindBits3_eq]; decide) (by simp [rateScalars]) hk (by
      dsimp only [List.cons_append, List.nil_append]
      rw [rateOf_three, ← s1, ← s2, ← sn]
      simp only [List.map_cons, z0, z1]
      rfl) hok
  rw [← habs] at q0
  have e77 : σ (.n (lrC q + 77)) = σ (.n (lrB q)) + σ (.n (lrC q)) :=
    Hq (.add (.n (lrC q + 77)) (.n (lrB q)) (.n (lrC q))) (by simp [lrPost]) (by simp)
  have e78 : σ (.n (lrC q + 78)) = σ (.n (lrC q + 77)) * σ (.n (lrB q + 1)) :=
    Hq (.mul (.n (lrC q + 78)) (.n (lrC q + 77)) (.n (lrB q + 1))) (by simp [lrPost]) (by simp)
  have e79 : σ (.n (lrC q + 79)) = σ (lrCl q) + σ (.n (lrC q + 78)) :=
    Hq (.add (.n (lrC q + 79)) (lrCl q) (.n (lrC q + 78))) (by simp [lrPost]) (by simp)
  have e80 : σ (.n (lrC q + 80)) = σ (.n (lrC q)) * σ (.n (lrC q)) :=
    Hq (.mul (.n (lrC q + 80)) (.n (lrC q)) (.n (lrC q))) (by simp [lrPost]) (by simp)
  have e81 : σ (.n (lrC q + 81)) = σ (.n (lrB q)) + σ (.n (lrC q + 80)) :=
    Hq (.add (.n (lrC q + 81)) (.n (lrB q)) (.n (lrC q + 80))) (by simp [lrPost]) (by simp)
  have e82 : σ (.n (lrC q + 82)) = σ (.n (lrC q + 81)) * σ (.n (lrB q + 4)) :=
    Hq (.mul (.n (lrC q + 82)) (.n (lrC q + 81)) (.n (lrB q + 4))) (by simp [lrPost]) (by simp)
  have e83 : σ (.n (lrC q + 83)) = σ (.n (lrC q + 79)) + σ (.n (lrC q + 82)) :=
    Hq (.add (.n (lrC q + 83)) (.n (lrC q + 79)) (.n (lrC q + 82))) (by simp [lrPost]) (by simp)
  refine ⟨q0.1, ?_⟩
  simp only [eqRound]
  rw [q0.2]
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · simp only
    rw [e83, e82, e81, e80, e79, e78, e77]
  · simp [cap5, Nat.add_assoc]

/-- The words round `q` reads. -/
def lrMsg (σ : Val) (q : ℕ) : E × E × E :=
  (σ (.n (lrB q + 1)), σ (.n (lrB q + 4)), σ (.n (lrB q + 7)))

theorem grinds2_cons (m : E × E × E) (ms : List (E × E × E)) :
    grinds2 (m :: ms) = ([m.1, m.2.1], m.2.2) :: grinds2 ms := rfl

/-- **The rounds chained**, their grinds passing: rounds `k ..< k + m` chain by `eqRound` from
round `k`'s claim and capacity, each grind's word the nonce's permutation's cell `1`. -/
theorem lr_chainC {N : ℕ}
    (H : ∀ q < N, ∀ a, (Stmt.atom a ∈ lrPreK q ∨ Stmt.atom a ∈ lrPost q) →
      (∀ d o, a ≠ .load d (.n 8) o) → a.Holds rd σ) :
    ∀ m k : ℕ, k + m ≤ N →
    GrindsOk grindBits3 (grinds2 ((List.range' k m).map (lrMsg σ))) ⟨(lrCap k).map σ, []⟩ →
    EqChain ((List.range' k m).map fun q ↦ σ (.n (lrB q))) ((List.range' k m).map (lrMsg σ))
      (σ (lrCl k)) ((lrCap k).map σ) ((List.range' k m).map fun q ↦ σ (.n (lrC q)))
      (σ (lrCl (k + m))) ((lrCap (k + m)).map σ) ∧
    ∀ q, k ≤ q → q < k + m →
      σ (.n (lrC q + 1)) = cellsOfState (((⟨(lrCap q).map σ, []⟩ : Fs).absorbAll
        [σ (.n (lrB q + 1)), σ (.n (lrB q + 4))] dsObserve).nonceState (σ (.n (lrB q + 7)))) false
        ⟨1, by omega⟩ ∧
      ((⟨(lrCap q).map σ, []⟩ : Fs).absorbAll [σ (.n (lrB q + 1)), σ (.n (lrB q + 4))]
        dsObserve).GrindOk grindBits3 (σ (.n (lrB q + 7)))
  | 0, k, _, _ => ⟨⟨rfl, rfl, rfl⟩, fun q h1 h2 ↦ absurd h2 (by omega)⟩
  | m + 1, k, hle, hg => by
    rw [List.range'_succ, List.map_cons, grinds2_cons] at hg
    obtain ⟨hok, hg'⟩ := hg
    have hf := lrRound_factsC (H k (by omega)) hok
    have hsq : ((⟨(lrCap k).map σ, []⟩ : Fs).absorbAll [σ (.n (lrB k + 1)), σ (.n (lrB k + 4))]
        dsObserve).grindSqueeze grindBits3 (σ (.n (lrB k + 7))) =
        (σ (.n (lrC k)), ⟨(lrCap (k + 1)).map σ, []⟩) := by
      have := congrArg (fun x : E × E × Fs ↦ (x.1, x.2.2)) hf.2
      rw [lrCap_succ]
      simpa [eqRound] using this
    simp only [lrMsg] at hg'
    rw [hsq] at hg'
    obtain ⟨ih, ihq⟩ := lr_chainC H m (k + 1) (by omega) hg'
    rw [lrCap_succ, lrCl_succ, show k + 1 + m = k + (m + 1) by omega] at ih
    refine ⟨?_, fun q h1 h2 ↦ ?_⟩
    · simp only [List.range'_succ, List.map_cons, lrMsg]
      exact ⟨hok, _, _, _, _, hf.2, rfl, ih⟩
    · rcases Nat.eq_or_lt_of_le h1 with rfl | h1
      · exact ⟨hf.1, hok⟩
      · exact ihq q (by omega) (by omega)

end Round

/-! ## Lists of triples -/

theorem flatMap_triples_inj : ∀ (l1 l2 : List (E × E × E)),
    (l1.flatMap fun m ↦ [m.1, m.2.1, m.2.2]) = (l2.flatMap fun m ↦ [m.1, m.2.1, m.2.2]) → l1 = l2
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | a :: l1, b :: l2, h => by
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.cons.injEq] at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    rw [Prod.ext h1 (Prod.ext h2 h3), flatMap_triples_inj l1 l2 h4]

theorem take_map_range {α : Type} (g : ℕ → α) {q n : ℕ} (h : q ≤ n) :
    ((List.range n).map g).take q = (List.range q).map g := by
  rw [← List.map_take, List.take_range, Nat.min_eq_left h]

/-! ## Placed -/

/-- A function whose body returns some values last is no loop helper. -/
theorem loop_false_of_ret {name : String} {fn : Fn} {hfind : coreProgram.find? name = some fn} {ss : List Stmt}
    {vs : List V} (hb : fn.body = ss ++ [.ret vs]) (hv : vs ≠ []) : coreProgram.loop name = false := by
  rw [Program.loop_of_find? hfind, Fn.loop, hb, List.reverse_append]
  cases vs with
  | nil => exact absurd rfl hv
  | cons v vs' => rfl

/-- `layer_rounds`' returns on the honest run: the capacity, the cursor past the `3n` words and the
claim. -/
noncomputable def lrRetsW (rs : List E) (ms : List (E × E × E)) (v cur : E) (f : List E) (n : ℕ) :
    List E :=
  (packRunF rs ms v ⟨f, []⟩).2.cap ++ [cur * gen ^ (3 * n), (packRunF rs ms v ⟨f, []⟩).1.1]

/-- What `layer_rounds` needs of the memory: the window table, the coordinates, the messages and
the honest challenges at `point`. -/
def KrPre (pp cur pt tabs v : E) (f rs : List E) (ms : List (E × E × E)) (rd : Reader) : Prop :=
  WinTabs rd tabs ∧ ReadsAt rd pp rs ∧ ReadsAt rd cur (ms.flatMap fun m ↦ [m.1, m.2.1, m.2.2]) ∧
    ReadsAt rd pt (packRunF rs ms v ⟨f, []⟩).1.2

/-- The words `layer_rounds` reads and writes lie in the region `R`: the coordinates, the messages,
the challenges and the window table. -/
def KrRegion (pp cur pt tabs : E) (n : ℕ) (R : ℕ → Prop) : Prop :=
  (∀ t < n, ∃ m, pp.limb 0 * addressOfIndex t = addressOfIndex m ∧ R m) ∧
    (∀ t < 3 * n, ∃ m, cur.limb 0 * addressOfIndex t = addressOfIndex m ∧ R m) ∧
    (∀ t < n, ∃ m, pt.limb 0 * addressOfIndex t = addressOfIndex m ∧ R m) ∧
    ∀ t < 2 ^ winTabBits, ∃ m, tabs.limb 0 * addressOfIndex t = addressOfIndex m ∧ R m

/-- The sponge before round `q`'s words, on the honest run. -/
noncomputable def lrSt (rs : List E) (ms : List (E × E × E)) (v : E) (f : List E) (q : ℕ) : Fs :=
  (packRunF (rs.take q) (ms.take q) v ⟨f, []⟩).2

/-- Round `q`'s grind's word on the honest run: its nonce's permutation's cell `1`. -/
noncomputable def lrGw (rs : List E) (ms : List (E × E × E)) (v : E) (f : List E) (q : ℕ) : E :=
  cellsOfState (((lrSt rs ms v f q).absorbAll [(ms.getD q default).1, (ms.getD q default).2.1]
    dsObserve).nonceState (ms.getD q default).2.2) false ⟨1, by omega⟩

/-- **The oracle**: round `q`'s `grind_check`'s honest windows at its window values
`lrC q + 13 + j` (`48 + 96q + j`). -/
noncomputable def lrW (rs : List E) (ms : List (E × E × E)) (v : E) (f : List E) (i : ℕ) : E :=
  gcWin 2 (lrGw rs ms v f ((i - 48) / 96)) ((i - 48) % 96)

set_option maxHeartbeats 2000000 in
/-- **`layer_rounds__L{n}` completes placed**, from its template: on its coordinates, messages
(their grinds passing on the honest nonces) and honest challenges, the window table, its words in
the region `R`. -/
theorem lr_placed {k : ℕ} (hk : 11 ≤ k) {name : String} {fn : Fn} {n : ℕ} (hn : n ≤ 16)
    (hfind : coreProgram.find? name = some fn) (hparams : fn.params = lrParams)
    (hbody : fn.body = lrBody n) (hok : lrOkA n = true) {f0 f1 f2 f3 f4 cur v pp pt tabs : E}
    {rs : List E} {ms : List (E × E × E)} (hrs : rs.length = n) (hms : ms.length = n)
    (hgr : GrindsOk grindBits3 (grinds2 ms) ⟨[f0, f1, f2, f3, f4], []⟩) {R : ℕ → Prop}
    (hR : KrRegion pp cur pt tabs n R) (fp c0 : ℕ) :
    CallAtA fs al cert k name [f0, f1, f2, f3, f4, cur, v, pp, pt, tabs]
      (lrRetsW rs ms v cur [f0, f1, f2, f3, f4] n) R (fun _ => False) (fun _ => True)
      (KrPre pp cur pt tabs v [f0, f1, f2, f3, f4] rs ms) PostQuiet (fs name) fp c0 c0 := by
  simp only [lrOkA, Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨hck, hng⟩, hna⟩, hSeq⟩, hret⟩ := hok
  have hlp : coreProgram.loop name = false :=
    loop_false_of_ret (hfind := hfind) (by rw [hbody, lrBody]) (by unfold lrRets; split <;> simp)
  set f : List E := [f0, f1, f2, f3, f4] with hf
  set args : List E := [f0, f1, f2, f3, f4, cur, v, pp, pt, tabs] with hargs
  have hck' : leafChecks args.length fn.body = true := by rw [hbody]; exact hck
  obtain ⟨c', hc'⟩ := Option.isSome_iff_exists.mp (by
    simp only [leafChecks, Bool.and_eq_true] at hck'; exact hck'.1.1)
  have e := callAtA_fwdH (fs := fs) (al := al) (cert := cert) (k := k) (R := R) (D := fun _ => False)
    (Out := fun _ => True) (fp := fp) (c := c0) (rets := lrRetsW rs ms v cur f n)
    (lrW rs ms v f) [] [] hfind hlp (by rw [hparams]; rfl) hck'
    ⟨by simp, List.Pairwise.nil⟩ (fun _ _ => trivial) (fun _ h => h.elim)
    (Pre := KrPre pp cur pt tabs v f rs ms)
    fun rd hlow _ ⟨htab, hpp, hcur, hpt⟩ σ hσ => ?_
  · simpa using e
  set S := storesOf args.length fn.body with hS
  have hSr : S = lrStores n := by rw [hS, hbody]; exact hSeq
  have hG : ∀ a, Stmt.atom a ∈ fn.body → Good rd S (lrW rs ms v f) σ a :=
    fun a ha => hσ ▸ fwd_good hc' a ha
  have hσp : ∀ i (hi : i < 10), σ (.n i) = args.getD i 0 := fun i hi => by
    rw [hσ]; exact fwd_param hc' (by simpa [hargs] using hi)
  have hσ5 : σ (.n 5) = cur := hσp 5 (by omega)
  have hσ7 : σ (.n 7) = pp := hσp 7 (by omega)
  have hσ8 : σ (.n 8) = pt := hσp 8 (by omega)
  have hσ9 : σ (.n 9) = tabs := hσp 9 (by omega)
  have hrc := gcRc_of_lowDef hk hlow
  have hchl : (packRunF rs ms v ⟨f, []⟩).1.2.length = n := by
    rw [packRunF_chs_length _ _ _ _ (by rw [hrs, hms]), hrs]
  have hcl3 : (ms.flatMap fun m ↦ [m.1, m.2.1, m.2.2]).length = 3 * n := by
    rw [length_flatMap_triples, hms]
  -- The atoms outside the grinds, but the stores, hold.
  have hNG : ∀ a, Stmt.atom a ∈ lrNG n → a ∉ S → a.Holds rd σ := fun a ha haS => by
    have hok' := List.all_eq_true.mp hng a (mem_atomsOf' ha)
    refine atom_holds_ng (hG a (hbody ▸ mem_lrBody_ng ha)) fun hn => ?_
    cases a with
    | load d q off =>
      simp only [Side, haS, ↓reduceIte]
      rcases loadOkB3 hok' with ⟨rfl, ho⟩ | ⟨rfl, ho⟩ | ⟨rfl, ho⟩
      · rw [hσ7]; exact ⟨(hpp off (by omega)).1, by rw [(hpp off (by omega)).2]; rfl⟩
      · rw [hσ5]; exact ⟨(hcur off (by omega)).1, by rw [(hcur off (by omega)).2]; rfl⟩
      · rw [hσ8]; exact ⟨(hpt off (by omega)).1, by rw [(hpt off (by omega)).2]; rfl⟩
    | hint => simp [loadOkB] at hok'
    | _ => simp only [loadOkB, hn, Bool.not_true, Bool.false_eq_true] at hok'
  have notS : ∀ a : Atom, (∀ d o, a ≠ .load d (.n 8) o) → a ∉ S := fun a h hm => by
    rw [hSr] at hm
    obtain ⟨q, -, rfl⟩ := List.mem_map.mp hm
    exact h _ _ rfl
  have Hr : ∀ q < n, ∀ a, (Stmt.atom a ∈ lrPreK q ∨ Stmt.atom a ∈ lrPost q) →
      (∀ d o, a ≠ .load d (.n 8) o) → a.Holds rd σ := fun q hq a ha hn =>
    hNG a (mem_lrNG_round hq ha) (notS a hn)
  -- The words read are `rs` and `ms`.
  have hld0 := fun q (hq : q < n) ↦ lrRound_loads (fun a ha hn ↦ Hr q hq a (Or.inl ha) hn)
  have hrsσ : (List.range n).map (fun q ↦ σ (.n (lrB q))) = rs :=
    readsAt_eq (p := pp) (rd := rd) (by rw [← hσ7]; exact readsAt_map_range fun q hq ↦ (hld0 q hq).1)
      hpp (by simp [hrs])
  have hmsσ : (List.range n).map (lrMsg σ) = ms :=
    flatMap_triples_inj _ _ (readsAt_eq (p := cur) (rd := rd)
      (by rw [← hσ5]; exact readsAt_triples n fun q hq ↦
        ⟨(hld0 q hq).2.1, (hld0 q hq).2.2.1, (hld0 q hq).2.2.2⟩) hcur
      (by rw [length_flatMap_triples, length_flatMap_triples, hms]; simp))
  have hcopy : ∀ j < 5, σ (.n (18 + j)) = σ (.n j) := fun j hj ↦
    hNG (.copy (.n (18 + j)) (.n j)) (mem_lrNG_head (by
      simp only [lrHead, List.mem_append, List.mem_map, List.mem_range]
      exact Or.inr ⟨j, hj, rfl⟩)) (notS _ (by simp))
  have hcap0 : (lrCap 0).map σ = f := by
    simp only [lrCap, ↓reduceIte, cap5, List.map_cons, List.map_nil]
    rw [hcopy 0 (by omega), hcopy 1 (by omega), hcopy 2 (by omega), hcopy 3 (by omega),
      hcopy 4 (by omega), hσp 0 (by omega), hσp 1 (by omega), hσp 2 (by omega), hσp 3 (by omega),
      hσp 4 (by omega)]
    rfl
  have hcl0 : σ (lrCl 0) = v := by rw [show lrCl 0 = .n 6 by simp [lrCl]]; exact hσp 6 (by omega)
  -- The rounds chain, their grinds passing.
  have hgrσ : ∀ q ≤ n, GrindsOk grindBits3 (grinds2 ((List.range' 0 q).map (lrMsg σ)))
      ⟨(lrCap 0).map σ, []⟩ := fun q hq ↦ by
    rw [hcap0]
    refine grindsOk_prefix _ (grinds2 ((List.range' q (n - q)).map (lrMsg σ))) _ ?_
    have hr : List.range' 0 q ++ List.range' q (n - q) = List.range n := by
      rw [List.range_eq_range']
      simpa [Nat.add_sub_cancel' hq] using List.range'_append (s := 0) (m := q) (n := n - q) (step := 1)
    have e : grinds2 ((List.range' 0 q).map (lrMsg σ)) ++
        grinds2 ((List.range' q (n - q)).map (lrMsg σ)) = grinds2 ms := by
      rw [← hmsσ, ← hr]
      simp only [grinds2, List.map_append]
    rw [e]
    exact hgr
  have hch := lr_chainC Hr n 0 (by omega) (hgrσ n le_rfl)
  obtain ⟨hrun, -⟩ := packRunF_of_chain _ _ _ _ _ _ _ hch.1
  rw [Nat.zero_add, hcl0, hcap0, ← List.range_eq_range', hrsσ, hmsσ] at hrun
  -- Each grind's word is the oracle's.
  have hgw : ∀ q < n, lrGw rs ms v f q = σ (.n (lrC q + 1)) := fun q hq ↦ by
    have hpre := lr_chainC Hr q 0 (by omega) (hgrσ q hq.le)
    obtain ⟨hrq, -⟩ := packRunF_of_chain _ _ _ _ _ _ _ hpre.1
    rw [Nat.zero_add, hcl0, hcap0, ← List.range_eq_range'] at hrq
    have e1 : rs.take q = (List.range q).map fun q ↦ σ (.n (lrB q)) := by
      rw [← hrsσ, take_map_range _ hq.le]
    have e2 : ms.take q = (List.range q).map (lrMsg σ) := by rw [← hmsσ, take_map_range _ hq.le]
    have e3 : ms.getD q default = lrMsg σ q := by
      rw [← hmsσ, List.getD_eq_getElem _ _ (by simpa using hq)]
      simp
    rw [lrGw, lrSt, e1, e2, hrq, e3, (hch.2 q (by omega) (by omega)).1]
    rfl
  -- The grinds hold.
  have hgc : ∀ q < n, ∀ a, Stmt.atom a ∈ lrGc q → a.Holds rd σ ∧ a.Exact rd σ ∧
      (∀ d p off, a = .load d p off → ∃ e < 2 ^ 11, σ p = tabs * gen ^ e) := by
    intro q hq
    have hgs : ∀ s ∈ gcInlineT 2 (lrC q + 13) (.n (lrC q + 1)) (.n 9),
        GoodS rd S (lrW rs ms v f) σ s := fun s hs ↦ by
      obtain ⟨a, rfl⟩ := gcInlineT_atoms' (by omega) _ _ _ s hs
      exact hG a (hbody ▸ mem_lrBody_gc hq hs)
    have hSg : ∀ a ∈ S, loadInto (lrC q + 13) (lrC q + 13 + (gcLen 2 - 2)) a = false := by
      intro a ha
      rw [hSr] at ha
      obtain ⟨q', -, rfl⟩ := List.mem_map.mp ha
      simp only [lrStore, loadInto, decide_eq_false_iff_not, show gcLen 2 = 66 by decide]
      show ¬ (lrC q + 13 ≤ lrC q' ∧ lrC q' < lrC q + 13 + (66 - 2))
      unfold lrC
      omega
    have ht : WinTabs rd (σ (.n 9)) := by rw [hσ9]; exact htab
    have hwin : ∀ j ≤ gcW 2, lrW rs ms v f (lrC q + 13 + j) = gcWin 2 (σ (.n (lrC q + 1))) j := by
      intro j hj
      have hj5 : j ≤ 5 := lt_of_le_of_lt hj (by decide) |> Nat.le_of_lt_succ
      rw [lrW, show (lrC q + 13 + j - 48) / 96 = q by unfold lrC; omega,
        show (lrC q + 13 + j - 48) % 96 = j by unfold lrC; omega, hgw q hq]
    have hlow' : ((σ (.n (lrC q + 1))).limb 0).lane.toNat % 2 ^ 2 = 0 := by
      obtain ⟨h1, hok⟩ := hch.2 q (by omega) (by omega)
      rw [h1]
      have := grind_low (by rw [grindBits3_eq]; decide) hok
      rwa [grindBits3_eq] at this
    have hH := gcAtoms_holds (by decide) (by omega) (by simp) (by simp) hgs hSg hrc ht hwin hlow'
    have hV := gcInline_vals_of_good (by decide) (by simp) (by simp) hgs hSg hrc ht hwin
    have hP := gcPtrs_of_good (by decide) (by simp) (by simp) hgs hSg hrc ht hwin
    intro a ha
    refine ⟨hH a ha, ?_, fun d p off he ↦ ?_⟩
    · obtain ⟨a', e', hx⟩ := gcInline_exact_of_vals (rd0 := rd) (by decide) hV _ ha
      cases e'
      exact hx rd
    · subst he
      rw [← hσ9]
      exact hP p (gc_load_ptr gcLoadsB_2 ha).1
  -- The stores.
  have hstore : ∀ q < n, (lrStore q).Holds rd σ := fun q hq ↦ by
    have := hpt q (by rw [hchl]; exact hq)
    show LoadHolds rd (σ (.n 8)) q (σ (.n (lrC q)))
    rw [hσ8]
    simp only [hrun, List.getElem_map, List.getElem_range] at this
    exact this
  have hall : ∀ a, Stmt.atom a ∈ fn.body → a.Holds rd σ := fun a ha => by
    rcases mem_lrBody (hbody ▸ ha) with h | ⟨q, hq, h⟩
    · by_cases haS : a ∈ S
      · rw [hSr] at haS
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp haS
        exact hstore q (List.mem_range.mp hq)
      · exact hNG a h haS
    · exact (hgc q hq a h).1
  refine ⟨hall, fun a ha => ?_, fun vs hvs => ?_, ?_, ?_, fun A hA => ?_⟩
  · rcases mem_lrBody (hbody ▸ ha) with h | ⟨q, hq, h⟩
    · have := List.all_eq_true.mp hng a (mem_atomsOf' h)
      cases a with
      | hint hh => simp [loadOkB] at this
      | _ => trivial
    · exact (hgc q hq a h).2.1
  · -- the returns
    rw [hbody, hret, Option.some.injEq] at hvs
    subst hvs
    have Htail : ∀ a, Stmt.atom a ∈ lrTail n → a.Holds rd σ := fun a ha ↦
      hall a (hbody ▸ mem_lrBody_ng (mem_lrNG_tail ha))
    simp only [lrRetsW]
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · obtain rfl : rs = [] := List.eq_nil_of_length_eq_zero hrs
      obtain rfl : ms = [] := List.eq_nil_of_length_eq_zero hms
      simp only [lrTail, ↓reduceIte, List.mem_append, List.mem_map, List.mem_range,
        List.mem_cons, List.not_mem_nil, or_false] at Htail
      have t : ∀ j < 5, σ (.n (23 + j)) = σ (.n (18 + j)) := fun j hj ↦
        Htail (.copy (.n (23 + j)) (.n (18 + j))) (Or.inl ⟨j, hj, rfl⟩)
      have t5 : σ (.n 28) = σ (.n 5) := Htail (.copy (.n 28) (.n 5)) (Or.inr (Or.inl rfl))
      have t6 : σ (.n 29) = σ (.n 6) := Htail (.copy (.n 29) (.n 6)) (Or.inr (Or.inr rfl))
      have e : ∀ j < 5, σ (.n (23 + j)) = σ (.n j) := fun j hj ↦ (t j hj).trans (hcopy j hj)
      have e0 := e 0 (by omega)
      have e1 := e 1 (by omega)
      have e2 := e 2 (by omega)
      have e3 := e 3 (by omega)
      have e4 := e 4 (by omega)
      simp only [Nat.reduceAdd] at e0 e1 e2 e3 e4
      simp only [lrRets, ↓reduceIte, List.map_cons, List.map_nil, packRunF, mul_zero, pow_zero,
        mul_one]
      rw [e0, e1, e2, e3, e4, t5, t6, hσp 0 (by omega), hσp 1 (by omega), hσp 2 (by omega),
        hσp 3 (by omega), hσp 4 (by omega), hσ5, hσp 6 (by omega)]
      rfl
    · rw [hrun]
      obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      simp only [lrTail, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, List.mem_append,
        List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at Htail
      have t : ∀ j < 5, σ (.n (lrT (n' + 1) + j)) = σ (.n (lrC n' + 8 + j)) := fun j hj ↦
        Htail (.copy (.n (lrT (n' + 1) + j)) (.n (lrC n' + 8 + j))) (Or.inl ⟨j, hj, rfl⟩)
      have c5 : σ (.n (lrT (n' + 1) + 5)) = word (2 ^ (3 * (n' + 1))) 0 :=
        Htail (.const (.n (lrT (n' + 1) + 5)) (word (2 ^ (3 * (n' + 1))) 0)) (Or.inr (Or.inl rfl))
      have m6 : σ (.n (lrT (n' + 1) + 6)) = σ (.n 5) * σ (.n (lrT (n' + 1) + 5)) :=
        Htail (.mul (.n (lrT (n' + 1) + 6)) (.n 5) (.n (lrT (n' + 1) + 5)))
          (Or.inr (Or.inr (Or.inl rfl)))
      have c7 : σ (.n (lrT (n' + 1) + 7)) = σ (.n (lrT (n' + 1) + 6)) :=
        Htail (.copy (.n (lrT (n' + 1) + 7)) (.n (lrT (n' + 1) + 6)))
          (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      have c8 : σ (.n (lrT (n' + 1) + 8)) = σ (.n (lrC n' + 83)) :=
        Htail (.copy (.n (lrT (n' + 1) + 8)) (.n (lrC n' + 83)))
          (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
      simp only [lrRets, Nat.add_one_ne_zero, ↓reduceIte, lrCap_succ, lrCl_succ,
        cap5, List.map_cons, List.map_nil, List.range_succ,
        List.range_zero, List.nil_append, List.cons_append]
      rw [c8, c7, m6, c5, gen_pow_three_mul_word hn, t 0 (by omega), t 1 (by omega),
        t 2 (by omega), t 3 (by omega), t 4 (by omega), hσ5]
  · rw [hbody]; exact allocs_atoms _ hna
  · rw [hbody, allocDsts_atoms hna]; rfl
  · obtain ⟨d, q, off, hm, rfl⟩ := mem_loadAddrs hA
    have hm' : Stmt.atom (.load d q off) ∈ fn.body := mem_of_mem_atomsOf hm
    rcases mem_lrBody (hbody ▸ hm') with hng' | ⟨q'', hq'', hgc'⟩
    · rcases loadOkB3 (List.all_eq_true.mp hng _ (mem_atomsOf' hng')) with
        ⟨rfl, ho⟩ | ⟨rfl, ho⟩ | ⟨rfl, ho⟩
      · obtain ⟨m, he, hRm⟩ := hR.1 off ho; exact ⟨m, by rw [hσ7, he], Or.inr hRm⟩
      · obtain ⟨m, he, hRm⟩ := hR.2.1 off ho; exact ⟨m, by rw [hσ5, he], Or.inr hRm⟩
      · obtain ⟨m, he, hRm⟩ := hR.2.2.1 off ho; exact ⟨m, by rw [hσ8, he], Or.inr hRm⟩
    · obtain ⟨e, he, hpe⟩ := (hgc q'' hq'' _ hgc').2.2 d q off rfl
      have hoff := (gc_load_ptr gcLoadsB_2 hgc').2
      subst hoff
      obtain ⟨m, hm2, hRm⟩ := hR.2.2.2 (e + 0)
        (show e + 0 < 2 ^ winTabBits by norm_num [winTabBits]; omega)
      exact ⟨m, by rw [hpe, addr_genK, hm2], Or.inr hRm⟩

end
end LeanVM.Guest.B1.VsC
