/-
  LeanVM.Compiler.Kernel.Moded

  The modedness check (`modedB`) in a form the kernel evaluates in time near linear in the
  function: the hints read from a trie, and the walk over a placed body by runs of top-level
  statements with the state between runs given.
-/

module

public import LeanVM.Compiler.Moded
public import LeanVM.Compiler.Kernel.Hoist
public import LeanVM.Compiler.Kernel.Hints

/-!
# The modedness check for the kernel

`modedB` reads each instruction's hints from an array (`MCx.hints`, `hintsAt`), which the kernel
evaluates as a list: a read at position `pos` walks `pos` cells, so the walk over a function of
`n` instructions costs about `n²`. Here:

* `chkSK`, `chkLK`, `chkArmsK`, `chkStagesK`: the walk (`chkS`, `chkL`, `chkArms`, `chkStages`)
  with the hints a function `hk` gives; `chkLK_eq`: at `hk = hintsAt cx` it is the walk;
* `hintsTrie`: a function's hints in a trie keyed by position (empty lists left out), `hintsOf`
  its reads; `hintsOf_trie`: they are `hintsAt`'s;
* `modedBK`: `modedB` with the hints read from the trie, `modedBK_eq : modedBK = modedB`;
* `runK`: the walk over a run of top-level statements, no end check; `chkLK_append`: the walk of
  a body is that of a run of its first statements, then the rest from the run's state, so a body
  can be checked by runs, the state after each written out (`modedB_of_runs`).
-/

namespace LeanVM.Compiler

open LeanVM.Core LeanVM.Core.Memory

@[expose] public section

/-! ## The walk, hints given -/

/-- No hint at the `n` instructions from `pos`, the hints `hk` gives. -/
def noHintsK (hk : Nat → List LHint) (pos n : Nat) : Bool :=
  (List.range n).all fun i => (hk (pos + i)).isEmpty

mutual
/-- `chkS` with the hints `hk` gives. -/
def chkSK (cx : MCx) (hk : Nat → List LHint) : PStmt → Nat → Bool → List Stmt → MSt →
    Option (MSt × List Stmt)
  | .op _ o, pos, exit, cs, st =>
      if exit then
        if !(hk pos).isEmpty then none else
        match drain cx st cs with
        | some (st, []) => (opIn cx none st o).map (·, [])
        | _ => none
      else stepOp cx st (hk pos) o cs
  | .ite _ c bdest sfp zero hasElse edest one nonzero, pos, _, cs, st =>
      if !(noHintsK hk (pos + 1) 1 && (!hasElse || noHintsK hk (pos + 2 + blockSize zero) 2)) then none
      else
      match drain cx st cs with
      | some (st, .ite cv z n :: rest) =>
          match fireH cx st (hk pos) with
          | some st =>
              if !(st.has c && st.has sfp && cellsIn cx st [cv]) then none else
              let st0 := st.add bdest
              match chkLK cx hk zero (pos + 2) 0 z st0.fresh with
              | some stZ =>
                  if hasElse then
                    if !(stZ.has one && stZ.has sfp) then none else
                    let stZ := stZ.add edest
                    match chkLK cx hk nonzero (pos + 2 + blockSize zero + 2) 0 n st0.fresh with
                    | some stN =>
                        if !(sameBufs cx st0 stZ && sameBufs cx st0 stN) then none else
                        some (joinAll st0 [stZ, stN], rest)
                    | none => none
                  else if !n.isEmpty then none
                  else if !(sameBufs cx st0 stZ) then none
                  else
                    some (joinAll st0 [stZ, st0.fresh], rest)
              | none => none
          | none => none
      | _ => none
  | .chain _ join x entry one sfp firsts stages, pos, _, cs, st =>
      if !noHintsK hk (pos + 1) 2 then none else
      match drain cx st cs with
      | some (st, cs@(.match_ xv _ :: _)) =>
          match fireH cx st (hk pos) with
          | some st =>
              if !(st.has x && st.has one && st.has sfp && isCell cx xv x &&
                  chainTied cx firsts stages cs) then none else
              chkStagesK cx hk stages (pos + 3) cs ((st.add join).add entry)
          | none => none
      | _ => none
  | .call _ c, pos, _, cs, st =>
      let n := c.args.length
      if !noHintsK hk (pos + 2) (n + (if c.loop.isSome then 1 else 0) + 3 + c.rets.length - 1) then none
      else
      match callStoreHints (hk (pos + 1)) c with
      | none => none
      | some moved =>
      match drain cx st cs with
      | some (st, s :: rest) =>
          if c.tail then none else
          match fireH cx st (hk pos) with
          | some st =>
              let ok := match s with
                | .call f args rets => f == c.callee && cellsIn cx st args &&
                    args.length == c.args.length && rets.length == c.rets.length &&
                    (rets.zip c.rets).all fun q => isCell cx q.1 q.2
                | .callIf cv f args => f == c.callee && cellsIn cx st (cv :: args) &&
                    args.length == c.args.length && c.rets.isEmpty && c.loop.isSome
                | _ => false
              if !ok then none else
              match fireH cx (st.add c.entry) moved with
              | none => none
              | some st =>
              let st0 := match c.loop with
                | some (.bound cell _) => need (st.has cell) ({ st with res := true }.add c.nfp)
                | _ => some ({ st with res := true }.add c.nfp)
              match st0.bind (storeArgs · c.nfp c.args) with
              | some st =>
                  let st := if c.loop.isSome then st.addH c.nfp (2 + n) else st
                  if c.tail && !(st.has 0 && st.has 1 && bufsDone cx st) then none else
                  let st := (st.addH c.nfp 1).addH c.nfp 0
                  if !st.has c.oc then none else
                  some (readRets st c.nfp n c.rets, rest)
              | none => none
          | none => none
      | _ => none
  | .loopNext _ callee nfp entry oc one args consts, pos, _, cs, st =>
      if !noHintsK hk (pos + 1) (args.length + 4) then none else
      match drain cx st cs with
      | some (st, .callIf cv f as :: rest) =>
          if !retNext rest then none else
          match fireH cx st (hk pos) with
          | some st =>
              if !(f == callee && cellsIn cx st (cv :: as) && as.length == args.length) then none else
              let st := st.add entry
              let argsOk := args.zipIdx.all fun (a, k) =>
                (consts.lookup k).isSome || (st.has a && st.has one)
              if !(argsOk && st.has nfp && st.has one && st.has 0 && st.has 1 && st.has oc &&
                  bufsDone cx st) then none
              else some (st, rest)
          | none => none
      | _ => none
  | .dispatch _ callees nfp joinCell x entry one _ args rets, pos, _, cs, st =>
      if !(noHintsK hk (pos + 1) (args.length + 4 + rets.length) &&
          (hk pos).getLast? == some (.allocFrameSel nfp x callees)) then none else
      match drain cx st cs with
      | some (st, .dispatch xv fs as rs :: rest) =>
          match fireHD cx st (hk pos) nfp x with
          | some st =>
              if !(fs == callees && isCell cx xv x && cellsIn cx st as && as.length == args.length &&
                  rs.length == rets.length && (rs.zip rets).all fun q => isCell cx q.1 q.2) then none else
              match storeArgs st nfp args with
              | some st =>
                  let st := ((st.addH nfp 1).add joinCell).addH nfp 0
                  if !(st.has x && st.has one) then none else
                  let st := st.add entry
                  some (readRets st nfp args.length rets, rest)
              | none => none
          | none => none
      | _ => none
  | .ret _ one, pos, _, cs, st =>
      match drain cx st cs with
      | some (st, .ret vs :: rest) =>
          match fireH cx st (hk pos) with
          | some st =>
              if !(st.has one && st.has 0 && st.has 1 && cellsIn cx st vs && bufsDone cx st) then none
              else some (st, rest)
          | none => none
      | _ => none
  | .halt _ one dest, pos, _, cs, st =>
      if !noHintsK hk (pos + 1) 1 then none else
      match drain cx st cs with
      | some (st, .ret vs :: rest) =>
          match fireH cx st (hk pos) with
          | some st =>
              if !(st.has one && cellsIn cx st vs && bufsDone cx st) then none
              else some (st.add dest, rest)
          | none => none
      | _ => none

/-- `chkL` with the hints `hk` gives. -/
def chkLK (cx : MCx) (hk : Nat → List LHint) : List PStmt → Nat → Nat → List Stmt → MSt → Option MSt
  | [], _, _, cs, st =>
      match drain cx st cs with
      | some (st, []) => if st.hq.isEmpty then some st else none
      | _ => none
  | s :: ps, pos, ex, cs, st =>
      match chkSK cx hk s pos (shorter ps ex) cs st with
      | some (st, cs) => chkLK cx hk ps (pos + stmtSize s) ex cs st
      | none => none

/-- `chkArms` with the hints `hk` gives. -/
def chkArmsK (cx : MCx) (hk : Nat → List LHint) : List (List PStmt) → List (List Stmt) → Nat → Nat →
    Nat → Bool → MSt → Option (List MSt)
  | [], [], _, _, _, _, _ => some []
  | pa :: pas, a :: as, pos, j, n, more, base =>
      let ex := if more then 2 else if j + 1 != n then 1 else 0
      match chkLK cx hk pa pos ex a base.fresh with
      | some w =>
          match chkArmsK cx hk pas as (pos + blockSize pa) (j + 1) n more base with
          | some ws => some (w :: ws)
          | none => none
      | none => none
  | _, _, _, _, _, _, _ => none

/-- `chkStages` with the hints `hk` gives. -/
def chkStagesK (cx : MCx) (hk : Nat → List LHint) : List (List (List PStmt)) → Nat → List Stmt → MSt →
    Option (MSt × List Stmt)
  | [], _, cs, st => some (st, cs)
  | pas :: sts, pos, .match_ _ arms :: cs, st =>
      if pas.length != arms.length then none else
      match chkArmsK cx hk pas arms pos 0 arms.length (!sts.isEmpty) st with
      | some ws =>
          if !(ws.all (sameBufs cx st)) then none else
          chkStagesK cx hk sts (pos + armsSize pas) cs (joinAll st ws)
      | none => none
  | _, _, _, _ => none
end

theorem noHintsK_eq (cx : MCx) : noHintsK (hintsAt cx) = noHints cx := rfl

mutual
theorem chkSK_eq (cx : MCx) : ∀ (s : PStmt) (pos : Nat) (ex : Bool) (cs : List Stmt) (st : MSt),
    chkSK cx (hintsAt cx) s pos ex cs st = chkS cx s pos ex cs st
  | .op _ o, pos, exit, cs, st => by simp only [chkSK, chkS]; rfl
  | .ite _ c bdest sfp zero hasElse edest one nonzero, pos, _, cs, st => by
      simp only [chkSK, chkS, noHintsK_eq, chkLK_eq cx zero, chkLK_eq cx nonzero]; rfl
  | .chain _ join x entry one sfp firsts stages, pos, _, cs, st => by
      simp only [chkSK, chkS, noHintsK_eq, chkStagesK_eq cx stages]; rfl
  | .call _ c, pos, _, cs, st => by simp only [chkSK, chkS, noHintsK_eq]; rfl
  | .loopNext _ callee nfp entry oc one args consts, pos, _, cs, st => by
      simp only [chkSK, chkS, noHintsK_eq]; rfl
  | .dispatch _ callees nfp joinCell x entry one _ args rets, pos, _, cs, st => by
      simp only [chkSK, chkS, noHintsK_eq]; rfl
  | .ret _ one, pos, _, cs, st => by simp only [chkSK, chkS]; rfl
  | .halt _ one dest, pos, _, cs, st => by simp only [chkSK, chkS, noHintsK_eq]; rfl

theorem chkLK_eq (cx : MCx) : ∀ (ps : List PStmt) (pos ex : Nat) (cs : List Stmt) (st : MSt),
    chkLK cx (hintsAt cx) ps pos ex cs st = chkL cx ps pos ex cs st
  | [], _, _, cs, st => by simp only [chkLK, chkL]; rfl
  | s :: ps, pos, ex, cs, st => by
      simp only [chkLK, chkL, chkSK_eq cx s, chkLK_eq cx ps]; rfl

theorem chkArmsK_eq (cx : MCx) : ∀ (pas : List (List PStmt)) (as : List (List Stmt)) (pos j n : Nat)
    (more : Bool) (base : MSt),
    chkArmsK cx (hintsAt cx) pas as pos j n more base = chkArms cx pas as pos j n more base
  | [], [], _, _, _, _, _ => by simp only [chkArmsK, chkArms]
  | pa :: pas, a :: as, pos, j, n, more, base => by
      simp only [chkArmsK, chkArms, chkLK_eq cx pa, chkArmsK_eq cx pas]; rfl
  | [], _ :: _, _, _, _, _, _ => by simp only [chkArmsK, chkArms]
  | _ :: _, [], _, _, _, _, _ => by simp only [chkArmsK, chkArms]

theorem chkStagesK_eq (cx : MCx) : ∀ (sts : List (List (List PStmt))) (pos : Nat) (cs : List Stmt)
    (st : MSt), chkStagesK cx (hintsAt cx) sts pos cs st = chkStages cx sts pos cs st
  | [], _, cs, st => by simp only [chkStagesK, chkStages]
  | pas :: sts, pos, [], st => by simp only [chkStagesK, chkStages]
  | pas :: sts, pos, c :: cs, st => by
      cases c with
      | match_ xv arms =>
        simp only [chkStagesK, chkStages, chkArmsK_eq cx pas, chkStagesK_eq cx sts]; rfl
      | _ => simp only [chkStagesK, chkStages]
end

/-! ## The hints in a trie -/

/-- The hint lists `hs` from position `i` on, added to `m`: each nonempty list at its position. -/
def hintsTrieFrom : Nat → NMap (List LHint) → List (List LHint) → NMap (List LHint)
  | _, m, [] => m
  | i, m, x :: xs => hintsTrieFrom (i + 1) (if x.isEmpty then m else m.insert i x) xs

/-- **A function's hints in a trie**, keyed by position. -/
def hintsTrie (hs : List (List LHint)) : NMap (List LHint) := hintsTrieFrom 0 {} hs

/-- The trie of hints given by position (`hintsSparse`). -/
def hintsTrieS (hs : List (Nat × List LHint)) : NMap (List LHint) :=
  hs.foldl (fun m x => m.insert x.1 x.2) {}

theorem hintsTrieFrom_sparse : ∀ (xs : List (List LHint)) (i : Nat) (m : NMap (List LHint)),
    hintsTrieFrom i m xs = (hintsSparse i xs).foldl (fun m x => m.insert x.1 x.2) m
  | [], _, _ => rfl
  | x :: xs, i, m => by
      rw [hintsTrieFrom, hintsSparse, hintsTrieFrom_sparse xs]
      split <;> rfl

theorem hintsTrie_sparse (hs : List (List LHint)) : hintsTrie hs = hintsTrieS (hintsSparse 0 hs) :=
  hintsTrieFrom_sparse hs 0 {}

/-- The hints at position `pos` the trie gives. -/
def hintsOf (m : NMap (List LHint)) (pos : Nat) : List LHint := (m.get? pos).getD []

theorem hintsOf_from : ∀ (xs : List (List LHint)) (i : Nat) (m : NMap (List LHint)),
    (∀ q, i ≤ q → m.get? q = none) → ∀ p,
    hintsOf (hintsTrieFrom i m xs) p = if p < i then hintsOf m p else xs.getD (p - i) []
  | [], i, m, hm, p => by
      simp only [hintsTrieFrom, List.getD_nil]
      by_cases h : p < i
      · simp only [h, ↓reduceIte]
      · simp only [h, ↓reduceIte, hintsOf, hm p (by omega), Option.getD_none]
  | x :: xs, i, m, hm, p => by
      have hm' : ∀ q, i + 1 ≤ q →
          (if x.isEmpty then m else m.insert i x).get? q = none := by
        intro q hq
        split
        · exact hm q (by omega)
        · simp only [NMap.get?_insert, show q ≠ i by omega, ↓reduceIte, hm q (by omega)]
      rw [hintsTrieFrom, hintsOf_from xs (i + 1) _ hm' p]
      rcases Nat.lt_trichotomy p i with h1 | h2 | h3
      · have h4 : p < i + 1 := by omega
        simp only [h4, h1, ↓reduceIte, hintsOf]
        split
        · rfl
        · simp only [NMap.get?_insert, show p ≠ i by omega, ↓reduceIte]
      · subst h2
        have h4 : p < p + 1 := Nat.lt_succ_self p
        simp only [h4, Nat.lt_irrefl, ↓reduceIte, Nat.sub_self, List.getD_cons_zero, hintsOf]
        split
        · next he => simp [hm p (Nat.le_refl _), List.isEmpty_iff.mp he]
        · simp [NMap.get?_insert]
      · have h4 : ¬ p < i + 1 := by omega
        have h5 : ¬ p < i := by omega
        simp only [h4, h5, ↓reduceIte]
        obtain ⟨k, hk⟩ : ∃ k, p - i = k + 1 := ⟨p - i - 1, by omega⟩
        rw [hk, show p - (i + 1) = k by omega]
        simp

theorem hintsOf_trie (code : Array LInstr) (pos : Nat) :
    hintsOf (hintsTrie (code.toList.map (·.hints))) pos = (code.map (·.hints)).getD pos [] := by
  rw [hintsTrie, hintsOf_from _ 0 {} (fun _ _ => rfl) pos]
  simp only [Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero]
  rw [← Array.toList_map]
  generalize code.map (·.hints) = a
  simp [List.getD_eq_getElem?_getD, Array.getD_eq_getD_getElem?]

/-! ## The check -/

/-- **`modedB` with the hoisting `hoist`** and the hints read from a trie (`hintsTrie`), the
hoisted code's, its size its list's length. -/
def modedBWith (hoist : Nat → PFn → Except String Lowered) (tf : TracedFn) (pf : Placed) : Bool :=
  ptrsB tf pf &&
  match hoist (sigOf tf).1 pf.fn with
  | .ok l =>
      let cells := blockCells pf.locs ({}, {}) tf.core.body
      l.code.toList.length == blockSize pf.fn.body &&
        (chkLK ⟨pf.locs, cells.1, cells.2, l.code.map (·.hints), constPow tf.core.body⟩
          (hintsOf (hintsTrie (l.code.toList.map (·.hints)))) pf.fn.body 0 0 tf.core.body (entryS tf)).isSome
  | .error _ => false

theorem modedBWith_hoistFn : modedBWith hoistFn = modedB := by
  funext tf pf
  unfold modedBWith modedB
  cases hh : hoistFn (sigOf tf).1 pf.fn with
  | error e => rfl
  | ok l =>
    have hk : hintsOf (hintsTrie (l.code.toList.map (·.hints))) =
        hintsAt ⟨pf.locs, (blockCells pf.locs ({}, {}) tf.core.body).1,
          (blockCells pf.locs ({}, {}) tf.core.body).2, l.code.map (·.hints),
          constPow tf.core.body⟩ := by
      funext pos
      exact hintsOf_trie l.code pos
    simp only [hk, chkLK_eq, Array.length_toList]

/-- **The modedness check for the kernel**: `modedBWith` on the kernel's hoisting (`hoistFnK`). -/
def modedBK : TracedFn → Placed → Bool := modedBWith hoistFnK

theorem modedBK_eq : modedBK = modedB := by
  rw [← modedBWith_hoistFn]
  unfold modedBK
  congr 1
  funext n pf
  exact hoistFnK_eq n pf

/-- The kernel's hoisting of a function no reservation follows late: its emitted code. -/
theorem hoistFnK_of_lateFree {n : Nat} {pf : PFn} (h : lateFreeK pf = true) :
    hoistFnK n pf = .ok (emitFn pf).1 := by
  simp only [hoistFnK, h, ↓reduceIte]

/-- `lateFreeK` with the emitted code's hints read from the placed statements (`blockHints`). -/
def lateFreeH (pf : PFn) : Bool :=
  let s := shapeOfK pf
  (lateSitesK (pathAt (pathsK s)) s.rets.toList (sitesOfL (blockHints pf.body))).isEmpty

theorem lateFreeK_eq_H (pf : PFn) : lateFreeK pf = lateFreeH pf := by
  simp only [lateFreeK, lateFreeH, emitFn_hints]

/-- **What the checks read of hoisted code**: its size and its hints by position. -/
def hoistedHints (l : Lowered) : Nat × List (Nat × List LHint) :=
  (l.code.size, hintsSparse 0 (l.code.toList.map (·.hints)))

/-- The hoisted code of `pf`, if hoisting succeeds. -/
def lowOf (hoist : Nat → PFn → Except String Lowered) (n : Nat) (pf : PFn) : Lowered :=
  match hoist n pf with
  | .ok l => l
  | .error _ => default

/-- **The hoisted hints of a function no reservation follows late**, from its placed statements:
no evaluation of `emitFn`. -/
theorem hoistedHints_of_lateFree {n S : Nat} {pf : PFn} {HS : List (Nat × List LHint)}
    (h : lateFreeH pf = true) (hS : blockSize pf.body = S)
    (hH : hintsSparse 0 (blockHints pf.body) = HS) :
    (hoistFnK n pf).map hoistedHints = .ok (S, HS) := by
  rw [hoistFnK_of_lateFree ((lateFreeK_eq_H pf).trans h)]
  simp only [Except.map, hoistedHints, emitFn_size, emitFn_hints, hS, hH]

/-! ## The jump tables' slots -/

/-- A slot holds what a table entry asks: `some f` the entry of `f`. -/
def tableSlotOk (s : Option KVal) : Option String → Bool
  | some f => s == some (.entry f)
  | none => true

/-- The slots from `r` on hold the entries `es`: as many slots, each as `tableSlotOk` asks. -/
def tableSlotsFrom : List KVal → List (Option String) → Bool
  | _, [] => true
  | [], _ :: _ => false
  | s :: rs, e :: es => tableSlotOk (some s) e && tableSlotsFrom rs es

theorem tableSlotsFrom_iff : ∀ (r : List KVal) (es : List (Option String)), es.length ≤ r.length →
    (tableSlotsFrom r es = true ↔ ∀ i (h : i < es.length), tableSlotOk r[i]? es[i] = true)
  | _, [], _ => by simp [tableSlotsFrom]
  | [], _ :: _, h => by simp at h
  | s :: rs, e :: es, h => by
      simp only [tableSlotsFrom, Bool.and_eq_true, tableSlotsFrom_iff rs es (by simpa using h)]
      constructor
      · rintro ⟨h0, hr⟩ i hi
        cases i with
        | zero => simpa using h0
        | succ i => simpa using hr i (by simpa using hi)
      · intro hall
        exact ⟨hall 0 (by simp), fun i hi => hall (i + 1) (by simpa using hi)⟩

/-- **`tablesB` for the kernel**: the slots as a list, their number `n`, each table's entries read
walking the slots from its first. -/
def tablesBK (slots : List KVal) (n : Nat) (body : List PStmt) : Bool :=
  (tablesOf body).all fun t => decide (t.1 + t.2.length ≤ n) && tableSlotsFrom (slots.drop t.1) t.2

theorem tablesBK_eq (slots : Array KVal) (body : List PStmt) :
    tablesBK slots.toList slots.size body = tablesB slots body := by
  unfold tablesBK tablesB
  congr 1
  funext t
  by_cases hn : t.1 + t.2.length ≤ slots.size
  · simp only [hn, decide_true, Bool.true_and]
    rw [Bool.eq_iff_iff, tableSlotsFrom_iff _ _ (by simp; omega), List.all_eq_true]
    have hq : ∀ q : Option String × Nat, (match q.1 with
        | some f => slots[t.1 + q.2]? == some (KVal.entry f)
        | none => true) = tableSlotOk (slots.toList.drop t.1)[q.2]? q.1 := by
      intro q
      rw [List.getElem?_drop, Array.getElem?_toList]
      cases q.1 <;> rfl
    constructor
    · intro h q hm
      rw [List.mem_zipIdx_iff_getElem?] at hm
      obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp hm
      refine (hq q).trans ?_
      rw [← he]
      exact h q.2 hi
    · intro h i hi
      exact (hq (t.2[i], i)).symm.trans
        (h (t.2[i], i) (List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hi)))
  · simp [hn]

/-- The context of the walk of `tf` placed as `pf`, its hoisted code `l`, the cells of its loads
and products `LC`, `MC`. -/
def mcxOf (tf : TracedFn) (pf : Placed) (l : Lowered) (LC MC : NMap Unit) : MCx :=
  ⟨pf.locs, LC, MC, l.code.map (·.hints), constPow tf.core.body⟩

/-- **`modedBWith` from its parts**: the argument count `n`, what the checks read of the hoisted
code (its size `S`, its hints by position `HS`), the cells written out, the hints' trie written out,
the walk's end, the walk's context naming the hoisted code by `lowOf` (the walk reads no hint
through it). -/
theorem modedBWith_of {hoist : Nat → PFn → Except String Lowered} {tf : TracedFn} {pf : Placed}
    {n S : Nat} {HS : List (Nat × List LHint)} {LC MC : NMap Unit} {HT : NMap (List LHint)} {st : MSt}
    (hn : (sigOf tf).1 = n) (hp : ptrsB tf pf = true)
    (hh : (hoist n pf.fn).map hoistedHints = .ok (S, HS)) (hS : S = blockSize pf.fn.body)
    (hc : blockCells pf.locs ({}, {}) tf.core.body = (LC, MC)) (ht : hintsTrieS HS = HT)
    (hw : chkLK (mcxOf tf pf (lowOf hoist n pf.fn) LC MC) (hintsOf HT) pf.fn.body 0 0 tf.core.body
      (entryS tf) = some st) :
    modedBWith hoist tf pf = true := by
  unfold modedBWith
  rw [hp, hn]
  cases hl : hoist n pf.fn with
  | error e =>
    rw [hl] at hh
    simp [Except.map] at hh
  | ok l =>
    rw [hl] at hh
    simp only [Except.map, hoistedHints, Except.ok.injEq, Prod.mk.injEq] at hh
    obtain ⟨h1, h2⟩ := hh
    have hlow : lowOf hoist n pf.fn = l := by
      unfold lowOf
      rw [hl]
    rw [hlow] at hw
    unfold mcxOf at hw
    simp only [hc, hintsTrie_sparse, h2, ht, Array.length_toList, h1, hS, beq_self_eq_true,
      Bool.true_and, hw, Option.isSome_some]

/-! ## The cells of loads and products, by parts -/

theorem blockCells_append (locs : VMap Loc) : ∀ (a b : List Stmt) (acc : NMap Unit × NMap Unit),
    blockCells locs acc (a ++ b) = blockCells locs (blockCells locs acc a) b
  | [], _, _ => rfl
  | s :: a, b, acc => by
      rw [List.cons_append, blockCells, blockCells, blockCells_append locs a b]

theorem drop_drop_add {α : Type} : ∀ (l : List α) (a m : Nat), (l.drop a).drop m = l.drop (a + m)
  | l, 0, m => by simp
  | [], _ + 1, m => by simp
  | _ :: l, a + 1, m => by
      rw [List.drop_succ_cons, drop_drop_add l a m, Nat.add_right_comm, List.drop_succ_cons]

/-- The cells of a body from statement `a`, by the run of `m` statements there. -/
theorem cells_part {locs : VMap Loc} {body : List Stmt} {a m : Nat} {C C' : NMap Unit × NMap Unit}
    (h : blockCells locs C ((body.drop a).take m) = C') :
    blockCells locs C (body.drop a) = blockCells locs C' (body.drop (a + m)) := by
  rw [← List.take_append_drop m (body.drop a), blockCells_append, h, drop_drop_add]

theorem cells_end {locs : VMap Loc} {body : List Stmt} {k : Nat} (hk : body.length ≤ k)
    (C : NMap Unit × NMap Unit) : blockCells locs C (body.drop k) = C := by
  rw [List.drop_eq_nil_of_le hk]
  rfl

/-! ## The heap pointers kept shifted, by parts -/

/-- An atom's pointer, if its placement keeps it shifted, has its frame address first. -/
def ptrOk (tf : TracedFn) (pf : Placed) (a : Atom) : Bool :=
  match ptrOf a with
  | some p =>
      match pf.locs[p]? with
      | some (.shifted _ _) => faL p false tf.core.body
      | _ => true
  | none => true

theorem ptrsB_eq (tf : TracedFn) (pf : Placed) : ptrsB tf pf = (atomsOfL tf.core.body).all (ptrOk tf pf) :=
  rfl

theorem atomsOfL_append : ∀ (a b : List Stmt), atomsOfL (a ++ b) = atomsOfL a ++ atomsOfL b
  | [], _ => rfl
  | s :: a, b => by rw [List.cons_append, atomsOfL, atomsOfL, atomsOfL_append a b, List.append_assoc]

/-- The pointers of a body from statement `a`, by the run of `m` statements there. -/
theorem ptrs_part {p : Atom → Bool} {body : List Stmt} {a m : Nat}
    (h : (atomsOfL ((body.drop a).take m)).all p = true) :
    (atomsOfL (body.drop a)).all p = (atomsOfL (body.drop (a + m))).all p := by
  rw [← List.take_append_drop m (body.drop a), atomsOfL_append, List.all_append, h, drop_drop_add]
  rfl

theorem ptrs_end {p : Atom → Bool} {body : List Stmt} {k : Nat} (hk : body.length ≤ k) :
    (atomsOfL (body.drop k)).all p = true := by
  rw [List.drop_eq_nil_of_le hk]
  rfl

/-! ## The hints by position, by parts -/

/-- The hints by position of a body from statement `a`, by the run of `m` statements there. -/
theorem sparse_part {body : List PStmt} {a m k k' : Nat} {P : List (Nat × List LHint)}
    (h : hintsSparse k (blockHints ((body.drop a).take m)) = P)
    (hk : k + blockSize ((body.drop a).take m) = k') :
    hintsSparse k (blockHints (body.drop a)) = P ++ hintsSparse k' (blockHints (body.drop (a + m))) := by
  rw [← List.take_append_drop m (body.drop a), blockHints_append, hintsSparse_append, h,
    blockHints_length, hk, drop_drop_add]

theorem sparse_end {body : List PStmt} {k a : Nat} (h : body.length ≤ a) :
    hintsSparse k (blockHints (body.drop a)) = [] := by
  rw [List.drop_eq_nil_of_le h]
  rfl

/-- The hints by position of a chain's stages from stage `i`, by stage `i`. -/
theorem sparse_stage {sts : List (List (List PStmt))} {i k k' : Nat} {P : List (Nat × List LHint)}
    (hi : i < sts.length) (h : hintsSparse k (armsHints (sts.getD i [])) = P)
    (hk : k + armsSize (sts.getD i []) = k') :
    hintsSparse k (stagesHints (sts.drop i)) = P ++ hintsSparse k' (stagesHints (sts.drop (i + 1))) := by
  rw [List.drop_eq_getElem_cons hi, stagesHints, hintsSparse_append, armsHints_length]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at h hk
  rw [h, hk]

theorem sparse_stages_end {sts : List (List (List PStmt))} {k i : Nat} (h : sts.length ≤ i) :
    hintsSparse k (stagesHints (sts.drop i)) = [] := by
  rw [List.drop_eq_nil_of_le h]
  rfl

/-- The hints by position of a stage's arms from arm `a`, by the run of `m` arms there. -/
theorem sparse_arms {pas : List (List PStmt)} {a m k k' : Nat} {P : List (Nat × List LHint)}
    (h : hintsSparse k (armsHints ((pas.drop a).take m)) = P)
    (hk : k + armsSize ((pas.drop a).take m) = k') :
    hintsSparse k (armsHints (pas.drop a)) = P ++ hintsSparse k' (armsHints (pas.drop (a + m))) := by
  rw [← List.take_append_drop m (pas.drop a), armsHints_append, hintsSparse_append, h,
    armsHints_length, hk, drop_drop_add]

theorem sparse_arms_end {pas : List (List PStmt)} {k a : Nat} (h : pas.length ≤ a) :
    hintsSparse k (armsHints (pas.drop a)) = [] := by
  rw [List.drop_eq_nil_of_le h]
  rfl

/-- A chain's hints: its head's, two bare instructions', its stages'. -/
theorem stmtHints_chain (hs : List LHint) (join x entry one sfp : Cell) (firsts : List Nat)
    (stages : List (List (List PStmt))) :
    stmtHints (.chain hs join x entry one sfp firsts stages) = [hs, [], []] ++ stagesHints stages := rfl

/-! ## Runs of top-level statements -/

/-- **The walk over a run of top-level statements** from instruction `pos`, the core statements
from here `cs`: the state after it, the core statements after it and the instruction after it
(no end check). -/
def runK (cx : MCx) (hk : Nat → List LHint) : List PStmt → Nat → List Stmt → MSt →
    Option (MSt × List Stmt × Nat)
  | [], pos, cs, st => some (st, cs, pos)
  | s :: ps, pos, cs, st =>
      match chkSK cx hk s pos false cs st with
      | some (st, cs) => runK cx hk ps (pos + stmtSize s) cs st
      | none => none

theorem shorter_zero {α : Type} (l : List α) : shorter l 0 = false := by
  cases l <;> rfl

/-- **The walk of a body by a run of its first statements**: from the state after the run. -/
theorem chkLK_append (cx : MCx) (hk : Nat → List LHint) :
    ∀ (ps rest : List PStmt) (pos : Nat) (cs : List Stmt) (st : MSt) (st' : MSt) (cs' : List Stmt)
      (pos' : Nat), runK cx hk ps pos cs st = some (st', cs', pos') →
    chkLK cx hk (ps ++ rest) pos 0 cs st = chkLK cx hk rest pos' 0 cs' st'
  | [], rest, pos, cs, st, st', cs', pos', h => by
      simp only [runK, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      rfl
  | s :: ps, rest, pos, cs, st, st', cs', pos', h => by
      simp only [runK] at h
      simp only [List.cons_append, chkLK, shorter_zero]
      split at h
      · next st1 cs1 _ =>
        rw [chkLK_append cx hk ps rest (pos + stmtSize s) cs1 st1 st' cs' pos' h]
      · exact absurd h (by simp)

/-- The walk of a body from statement `a`, by the run of `m` statements there. -/
theorem run_part {cx : MCx} {hk : Nat → List LHint} {body : List PStmt} {a m pos pos' : Nat}
    {cs cs' : List Stmt} {st st' : MSt}
    (h : runK cx hk ((body.drop a).take m) pos cs st = some (st', cs', pos')) :
    chkLK cx hk (body.drop a) pos 0 cs st = chkLK cx hk (body.drop (a + m)) pos' 0 cs' st' := by
  rw [← List.take_append_drop m (body.drop a), chkLK_append cx hk _ _ pos cs st st' cs' pos' h,
    drop_drop_add]

/-- A run of one statement. -/
theorem runK_one {cx : MCx} {hk : Nat → List LHint} {s : PStmt} {pos : Nat} {cs cs' : List Stmt}
    {st st' : MSt} (h : chkSK cx hk s pos false cs st = some (st', cs')) :
    runK cx hk [s] pos cs st = some (st', cs', pos + stmtSize s) := by
  simp only [runK, h]

theorem getD_eq_get {α : Type} {l : List α} {a : Nat} {d : α} (h : a < l.length) : l.getD a d = l[a] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

/-- The statement `body.getD a default` is the run of one statement from `a`. -/
theorem take_one {α : Type} [Inhabited α] {l : List α} {a : Nat} (h : a < l.length) :
    (l.drop a).take 1 = [l.getD a default] := by
  rw [getD_eq_get h, List.drop_eq_getElem_cons h]
  rfl

/-! ## A chain of `match`es -/

/-- What a chain's head checks, before its stages: the state its stages start from and the core
statements from its first `match` on. -/
def chainHeadK (cx : MCx) (hk : Nat → List LHint) (join x entry one sfp : Cell) (firsts : List Nat)
    (stages : List (List (List PStmt))) (pos : Nat) (cs : List Stmt) (st : MSt) :
    Option (MSt × List Stmt) :=
  if !noHintsK hk (pos + 1) 2 then none else
  match drain cx st cs with
  | some (st, cs@(.match_ xv _ :: _)) =>
      match fireH cx st (hk pos) with
      | some st =>
          if !(st.has x && st.has one && st.has sfp && isCell cx xv x &&
              chainTied cx firsts stages cs) then none else
          some ((st.add join).add entry, cs)
      | none => none
  | _ => none

/-- A placed chain's head, or none for another statement. -/
def chainHeadOf (cx : MCx) (hk : Nat → List LHint) : PStmt → Nat → List Stmt → MSt →
    Option (MSt × List Stmt)
  | .chain _ join x entry one sfp firsts stages, pos, cs, st =>
      chainHeadK cx hk join x entry one sfp firsts stages pos cs st
  | _, _, _, _ => none

/-- A placed chain's stages. -/
def stagesOfP : PStmt → List (List (List PStmt))
  | .chain _ _ _ _ _ _ _ stages => stages
  | _ => []

theorem chkSK_chain_eq (cx : MCx) (hk : Nat → List LHint) (hs : List LHint) (join x entry one sfp : Cell)
    (firsts : List Nat) (stages : List (List (List PStmt))) (pos : Nat) (ex : Bool) (cs : List Stmt)
    (st : MSt) :
    chkSK cx hk (.chain hs join x entry one sfp firsts stages) pos ex cs st =
      (chainHeadK cx hk join x entry one sfp firsts stages pos cs st).bind
        (fun q => chkStagesK cx hk stages (pos + 3) q.2 q.1) := by
  simp only [chkSK, chainHeadK]
  by_cases hn : (!noHintsK hk (pos + 1) 2) = true
  · simp only [hn, ↓reduceIte]
    rfl
  · simp only [hn, Bool.false_eq_true, ↓reduceIte]
    rcases drain cx st cs with _ | ⟨st1, _ | ⟨s, rest⟩⟩
    · rfl
    · rfl
    · cases s
      case match_ xv as =>
        dsimp only
        rcases fireH cx st1 (hk pos) with _ | st2
        · rfl
        · dsimp only
          split <;> rfl
      all_goals rfl

theorem chkSK_chain {cx : MCx} {hk : Nat → List LHint} {s : PStmt} {pos : Nat} {ex : Bool}
    {cs cs' : List Stmt} {st st' : MSt} (h : chainHeadOf cx hk s pos cs st = some (st', cs')) :
    chkSK cx hk s pos ex cs st = chkStagesK cx hk (stagesOfP s) (pos + 3) cs' st' := by
  cases s with
  | chain hs join x entry one sfp firsts stages =>
    simp only [chainHeadOf] at h
    rw [chkSK_chain_eq, h]
    rfl
  | _ => simp [chainHeadOf] at h

/-! ## A stage's arms, by runs -/

/-- What a stage's join reads of its arms' end states, folded over the arms: the cells, slots
and cells of `1` the first arm gained that every arm so far has, whether some arm reserved a
frame, whether every arm left the `HeapBuf` queues as the stage found them. -/
structure JAcc where
  first : Bool := true
  sA : List Cell := []
  hA : List (Cell × Nat) := []
  oA : List Cell := []
  res : Bool := false
  ok : Bool := true

/-- The fold's step at an arm ending in `w`, the stage starting from `base`. -/
def JAcc.step (cx : MCx) (base : MSt) (a : JAcc) (w : MSt) : JAcc :=
  let s := if a.first then w.aS else a.sA
  let h := if a.first then w.aH else a.hA
  let o := if a.first then w.aO else a.oA
  ⟨false, s.filter (fun c => w.has c), h.filter (fun x => w.hasH x.1 x.2),
    o.filter (fun c => w.ones.contains c), a.res || w.res, a.ok && sameBufs cx base w⟩

/-- The state at the join, from the fold. -/
def joinAcc (base : MSt) (a : JAcc) : MSt :=
  if a.first then base else
  { base with
    S := a.sA.foldl (fun m c => m.insert c ()) base.S,
    H := a.hA.foldl (fun m x => m.insert x ()) base.H,
    ones := a.oA.foldl (fun m c => m.insert c ()) base.ones,
    res := base.res || a.res,
    aS := a.sA ++ base.aS, aH := a.hA ++ base.aH, aO := a.oA ++ base.aO }

theorem foldl_step (cx : MCx) (base : MSt) : ∀ (ws : List MSt) (a : JAcc), a.first = false →
    ws.foldl (JAcc.step cx base) a =
      { first := false, sA := a.sA.filter (fun c => ws.all (·.has c)),
        hA := a.hA.filter (fun x => ws.all (·.hasH x.1 x.2)),
        oA := a.oA.filter (fun c => ws.all (·.ones.contains c)),
        res := a.res || ws.any (·.res), ok := a.ok && ws.all (sameBufs cx base) }
  | [], a, ha => by
      cases a
      simp only at ha
      subst ha
      simp
  | w :: ws, a, ha => by
      rw [List.foldl_cons, foldl_step cx base ws _ rfl]
      simp only [JAcc.step, ha, Bool.false_eq_true, ↓reduceIte, List.filter_filter, List.all_cons,
        List.any_cons, Bool.or_assoc, Bool.and_comm, Bool.and_left_comm]

theorem joinAcc_fold (cx : MCx) (base : MSt) (ws : List MSt) :
    joinAcc base (ws.foldl (JAcc.step cx base) {}) = joinAll base ws ∧
      (ws.foldl (JAcc.step cx base) {}).ok = ws.all (sameBufs cx base) := by
  cases ws with
  | nil => exact ⟨rfl, rfl⟩
  | cons w ws =>
    rw [List.foldl_cons, foldl_step cx base ws _ rfl]
    simp only [JAcc.step, ↓reduceIte, joinAcc, Bool.false_eq_true, joinAll, List.filter_filter,
      List.all_cons, List.any_cons, Bool.false_or, Bool.true_and, Bool.and_comm, and_true]

/-- **A stage's arms, walked and folded** from arm `j` of `n`, from instruction `pos`, each from
`base`: the fold, the instruction after them and the arm after them. -/
def armsAccK (cx : MCx) (hk : Nat → List LHint) (base : MSt) : List (List PStmt) → List (List Stmt) →
    Nat → Nat → Nat → Bool → JAcc → Option (JAcc × Nat × Nat)
  | [], [], pos, j, _, _, a => some (a, pos, j)
  | pa :: pas, ar :: as, pos, j, n, more, a =>
      let ex := if more then 2 else if j + 1 != n then 1 else 0
      match chkLK cx hk pa pos ex ar base.fresh with
      | some w => armsAccK cx hk base pas as (pos + blockSize pa) (j + 1) n more (a.step cx base w)
      | none => none
  | _, _, _, _, _, _, _ => none

theorem armsAccK_eq (cx : MCx) (hk : Nat → List LHint) (base : MSt) :
    ∀ (pas : List (List PStmt)) (as : List (List Stmt)) (pos j n : Nat) (more : Bool) (a : JAcc),
    (armsAccK cx hk base pas as pos j n more a).map (·.1) =
      (chkArmsK cx hk pas as pos j n more base).map (fun ws => ws.foldl (JAcc.step cx base) a)
  | [], [], _, _, _, _, _ => rfl
  | pa :: pas, ar :: as, pos, j, n, more, a => by
      simp only [armsAccK, chkArmsK]
      split
      · next w _ =>
        rw [armsAccK_eq cx hk base pas as]
        cases chkArmsK cx hk pas as (pos + blockSize pa) (j + 1) n more base <;> rfl
      · rfl
  | [], _ :: _, _, _, _, _, _ => rfl
  | _ :: _, [], _, _, _, _, _ => rfl

theorem armsAccK_pos (cx : MCx) (hk : Nat → List LHint) (base : MSt) :
    ∀ (pas : List (List PStmt)) (as : List (List Stmt)) (pos j n : Nat) (more : Bool) (a a' : JAcc)
      (pos' j' : Nat), armsAccK cx hk base pas as pos j n more a = some (a', pos', j') →
      pos' = pos + armsSize pas ∧ pas.length = as.length
  | [], [], _, _, _, _, _, _, _, _, h => by
      simp only [armsAccK, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl, -⟩ := h
      exact ⟨rfl, rfl⟩
  | pa :: pas, ar :: as, pos, j, n, more, a, a', pos', j', h => by
      simp only [armsAccK] at h
      split at h
      · obtain ⟨h1, h2⟩ := armsAccK_pos cx hk base pas as _ _ _ _ _ _ _ _ h
        refine ⟨?_, by simp [h2]⟩
        rw [h1, armsSize, Nat.add_assoc]
      · exact absurd h (by simp)
  | [], _ :: _, _, _, _, _, _, _, _, _, h => by simp [armsAccK] at h
  | _ :: _, [], _, _, _, _, _, _, _, _, h => by simp [armsAccK] at h

theorem armsAccK_append (cx : MCx) (hk : Nat → List LHint) (base : MSt) :
    ∀ (p1 p2 : List (List PStmt)) (a1 a2 : List (List Stmt)) (pos j n : Nat) (more : Bool)
      (a a' : JAcc) (pos' j' : Nat), armsAccK cx hk base p1 a1 pos j n more a = some (a', pos', j') →
      armsAccK cx hk base (p1 ++ p2) (a1 ++ a2) pos j n more a = armsAccK cx hk base p2 a2 pos' j' n more a'
  | [], p2, [], a2, pos, j, n, more, a, a', pos', j', h => by
      simp only [armsAccK, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      rfl
  | pa :: p1, p2, ar :: a1, a2, pos, j, n, more, a, a', pos', j', h => by
      simp only [armsAccK] at h
      simp only [List.cons_append, armsAccK]
      split at h
      · next w _ =>
        exact armsAccK_append cx hk base p1 p2 a1 a2 _ _ _ _ _ _ _ _ h
      · exact absurd h (by simp)
  | [], _, _ :: _, _, _, _, _, _, _, _, _, _, h => by simp [armsAccK] at h
  | _ :: _, _, [], _, _, _, _, _, _, _, _, _, h => by simp [armsAccK] at h

/-- A stage's arms from arm `a`, by the run of `m` arms there. -/
theorem accArms_part {cx : MCx} {hk : Nat → List LHint} {base : MSt} {pas : List (List PStmt)}
    {as : List (List Stmt)} {a m pos j n pos' j' : Nat} {more : Bool} {acc acc' : JAcc}
    (h : armsAccK cx hk base ((pas.drop a).take m) ((as.drop a).take m) pos j n more acc =
      some (acc', pos', j')) :
    armsAccK cx hk base (pas.drop a) (as.drop a) pos j n more acc =
      armsAccK cx hk base (pas.drop (a + m)) (as.drop (a + m)) pos' j' n more acc' := by
  rw [← List.take_append_drop m (pas.drop a), ← List.take_append_drop m (as.drop a),
    armsAccK_append cx hk base _ _ _ _ _ _ _ _ _ _ _ _ h, drop_drop_add, drop_drop_add]

theorem accArms_end {cx : MCx} {hk : Nat → List LHint} {base : MSt} {pas : List (List PStmt)}
    {as : List (List Stmt)} {k pos j n : Nat} {more : Bool} {acc : JAcc}
    (h1 : pas.length ≤ k) (h2 : as.length ≤ k) :
    armsAccK cx hk base (pas.drop k) (as.drop k) pos j n more acc = some (acc, pos, j) := by
  rw [List.drop_eq_nil_of_le h1, List.drop_eq_nil_of_le h2]
  rfl

/-- The arms of a core `match`, none of another statement. -/
def coreArmsK : Stmt → List (List Stmt)
  | .match_ _ arms => arms
  | _ => []

/-- Whether a core statement is a `match`. -/
def isMatch : Stmt → Bool
  | .match_ .. => true
  | _ => false

/-- **A stage of a chain, from its arms' fold**: the stages from `k` on, the core statements from
`c` on, by stage `k` (its arms folded to `acc`, every arm leaving the `HeapBuf` queues as they
were) and the stages after it from the join. -/
theorem stage_part {cx : MCx} {hk : Nat → List LHint} {sts : List (List (List PStmt))} {body : List Stmt}
    {k c pos pos' j' : Nat} {st : MSt} {acc : JAcc}
    (hs : k < sts.length) (hm : isMatch (body.getD c default) = true) (hc : c < body.length)
    (h : armsAccK cx hk st (sts.getD k []) (coreArmsK (body.getD c default)) pos 0
      (coreArmsK (body.getD c default)).length (k + 1 < sts.length) {} = some (acc, pos', j'))
    (hok : acc.ok = true) :
    chkStagesK cx hk (sts.drop k) pos (body.drop c) st =
      chkStagesK cx hk (sts.drop (k + 1)) pos' (body.drop (c + 1)) (joinAcc st acc) := by
  rw [List.drop_eq_getElem_cons hs, List.drop_eq_getElem_cons hc]
  rw [getD_eq_get hs, getD_eq_get hc] at h
  rw [getD_eq_get hc] at hm
  generalize body[c] = s at h hm ⊢
  cases s with
  | match_ xv arms =>
    simp only [coreArmsK] at h
    obtain ⟨hp, hl⟩ := armsAccK_pos cx hk st _ _ _ _ _ _ _ _ _ _ h
    have hmore : (!(sts.drop (k + 1)).isEmpty) = decide (k + 1 < sts.length) := by
      cases e : sts.drop (k + 1) with
      | nil =>
        have := congrArg List.length e
        simp only [List.length_drop, List.length_nil] at this
        simp only [List.isEmpty_nil, Bool.not_true, Bool.false_eq, decide_eq_false_iff_not]
        omega
      | cons _ _ =>
        have := congrArg List.length e
        simp only [List.length_drop, List.length_cons] at this
        simp only [List.isEmpty_cons, Bool.not_false, Bool.true_eq, decide_eq_true_eq]
        omega
    have hA := armsAccK_eq cx hk st sts[k] arms pos 0 arms.length (k + 1 < sts.length) {}
    rw [h] at hA
    simp only [chkStagesK, hl, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hmore]
    cases hw : chkArmsK cx hk sts[k] arms pos 0 arms.length (decide (k + 1 < sts.length)) st with
    | none => rw [hw] at hA; exact absurd hA (by simp)
    | some ws =>
      rw [hw] at hA
      simp only [Option.map_some, Option.some.injEq] at hA
      obtain ⟨hj, hb⟩ := joinAcc_fold cx st ws
      rw [← hA] at hj hb
      rw [hok] at hb
      simp only [← hb, Bool.not_true, Bool.false_eq_true, ↓reduceIte, ← hj, hp]
  | _ => simp [isMatch] at hm

theorem stages_end {cx : MCx} {hk : Nat → List LHint} {sts : List (List (List PStmt))} {k pos : Nat}
    {cs : List Stmt} {st : MSt} (h : sts.length ≤ k) :
    chkStagesK cx hk (sts.drop k) pos cs st = some (st, cs) := by
  rw [List.drop_eq_nil_of_le h]
  rfl

end
end LeanVM.Compiler
