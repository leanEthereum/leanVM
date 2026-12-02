module

public import LeanCircuitFormal.Structure
public import LeanCircuit.Compile

/-!
# The compiler preserves the circuits' meaning

`LeanCircuit.Compile.compileCleanTable` turns a Clean row body into a table. On every row:

* `exprEval_compileExpr`: a compiled expression evaluates as Clean evaluates the expression;
* `compileCleanTable_constraints`: the table's constraints vanishing makes Clean's constraints
  hold on the body's operations;
* `compileCleanTable_flushes`: the table flushes, in order, the tuples of the body's
  interactions whose multiplicity is `1`, each led by its channel's identifier;
* `tbRun_ok`: a table `TB.run` returns is the compiled table of the builder's final state;
* the structure columns' combinators evaluate to the functions of the row index they name.
-/

@[expose] public section

namespace LeanCircuitFormal

open LeanCircuit LeanCircuit.Ir LeanCircuit.Compile

/-- The tuple a flat operation flushes in direction `dir` under `env`, if it does: an
interaction in that direction whose multiplicity is `1`, its channel's identifier first unless
the channel is `"dynamic"`. -/
def flatTuple (cmap : ChannelMap) (dir : Direction) (env : Environment K) :
    FlatOperation K → Option Tuple
  | .interact i =>
    if compileDirection i.direction = dir ∧ env i.mult = 1 then
      some (tupleOf ((if i.channel.name = "dynamic" then []
          else (lookupChannel cmap i.channel.name).toOption.toList.map word) ++
        i.msg.toList.map fun e ↦ env e))
    else none
  | _ => none

theorem flatTuple_interact (cmap : ChannelMap) (dir : Direction) (env : Environment K)
    (i : AbstractInteraction K) : flatTuple cmap dir env (.interact i) =
      if compileDirection i.direction = dir ∧ env i.mult = 1 then
        some (tupleOf ((if i.channel.name = "dynamic" then []
            else (lookupChannel cmap i.channel.name).toOption.toList.map word) ++
          i.msg.toList.map fun e ↦ env e))
      else none := rfl

@[simp] theorem flatTuple_assert (cmap : ChannelMap) (dir : Direction) (env : Environment K)
    (e : Expression K) : flatTuple cmap dir env (.assert e) = none := rfl

@[simp] theorem flatTuple_witness (cmap : ChannelMap) (dir : Direction) (env : Environment K)
    (m : Nat) (c : WitgenIR K m) : flatTuple cmap dir env (.witness m c) = none := rfl

/-! ## Compiled expressions and interactions -/

theorem bind_eq_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β} :
    x >>= f = .ok b ↔ ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x <;> simp [bind, Except.bind]

theorem word_toUInt64 (c : K) : word (K.toUInt64 c) = c := rfl

theorem exprEval_compileExpr {e : Expression K} {ie : Ir.Expr} (h : compileExpr e = .ok ie)
    (row : Row) (data : ProverData K) : exprEval ie row = Expression.eval ⟨row, data⟩ e := by
  induction e generalizing ie with
  | var v =>
    cases h
    simp [Expression.eval]
  | const c =>
    cases h
    simp [Expression.eval, word_toUInt64]
  | add a b iha ihb =>
    obtain ⟨ea, ha, h⟩ := bind_eq_ok.mp h
    obtain ⟨eb, hb, h⟩ := bind_eq_ok.mp h
    cases h
    simp [Expression.eval, iha ha, ihb hb]
  | mul a b iha ihb =>
    obtain ⟨ea, ha, h⟩ := bind_eq_ok.mp h
    obtain ⟨eb, hb, h⟩ := bind_eq_ok.mp h
    simp [Expression.eval, exprEval_mul h, iha ha, ihb hb]

theorem mapM_compileExpr (row : Row) (data : ProverData K) :
    ∀ (l : List (Expression K)) (ms : List Ir.Expr), l.mapM compileExpr = .ok ms →
      ms.map (fun e ↦ exprEval e row) = l.map (Expression.eval ⟨row, data⟩) := by
  intro l
  induction l with
  | nil => intro ms h; cases h; rfl
  | cons e l ih =>
    intro ms h
    rw [List.mapM_cons] at h
    obtain ⟨c, hc, h⟩ := bind_eq_ok.mp h
    obtain ⟨cs, hcs, h⟩ := bind_eq_ok.mp h
    cases h
    simp [exprEval_compileExpr hc row data, ih cs hcs]

theorem extractGate_all {m : Expression K} {g : Option Nat} (h : extractGate m = .ok g) (row : Row)
    (data : ProverData K) :
    (g.all fun g ↦ row g = 1) = decide (Expression.eval ⟨row, data⟩ m = 1) := by
  cases m with
  | var v =>
    cases h
    exact decide_eq_decide.mpr Iff.rfl
  | const c =>
    by_cases hc : c.toUInt64 = 1
    · simp only [extractGate, hc, beq_self_eq_true, ite_true] at h
      cases h
      have : c = 1 := by rw [← word_toUInt64 c, hc, word_one]
      simp [Expression.eval, this]
    · simp [extractGate, hc] at h
  | add a b => cases h
  | mul a b => cases h

/-- The tuple a compiled flush flushes in direction `dir` on a row, if it does. -/
def flushTuple (dir : Direction) (row : Row) (f : Flush) : Option Tuple :=
  if f.direction = dir then
    if f.gate.all (fun g ↦ row g = 1) then some (tupleOf (f.coords.toList.map fun e ↦ exprEval e row))
    else none
  else none

theorem rowFlushes_eq (dir : Direction) (t : Table) (row : Row) :
    rowFlushes dir t row = t.flushes.toList.filterMap (flushTuple dir row) := by
  unfold rowFlushes
  rw [List.filterMap_filter]
  congr 1
  funext f
  by_cases hd : f.direction = dir <;> simp [hd, flushTuple]

theorem flushTuple_compileInteraction {cmap : ChannelMap} {i : AbstractInteraction K} {fl : Flush}
    (h : compileInteraction cmap i = .ok fl) (dir : Direction) (row : Row) (data : ProverData K) :
    flushTuple dir row fl = flatTuple cmap dir ⟨row, data⟩ (.interact i) := by
  unfold compileInteraction at h
  obtain ⟨gate, hg, h⟩ := bind_eq_ok.mp h
  dsimp only at h
  split at h
  · rename_i hname
    obtain ⟨cid, hcid, h⟩ := bind_eq_ok.mp h
    obtain ⟨chan, hchan, h⟩ := bind_eq_ok.mp h
    obtain ⟨msg, hmsg, h⟩ := bind_eq_ok.mp h
    cases hchan
    cases h
    have hname : ¬i.channel.name = "dynamic" := by simpa using hname
    have hm := mapM_compileExpr row data _ _ hmsg
    simp only [flushTuple, flatTuple, extractGate_all hg row data, hcid, hname, ite_false,
      Except.toOption, Option.toList_some, List.map_cons, List.map_nil,
      List.cons_append, List.nil_append, List.map_cons, exprEval_const, hm]
    by_cases hd : compileDirection i.direction = dir <;>
      by_cases hmult : Expression.eval ⟨row, data⟩ i.mult = 1 <;> simp [hd, hmult]
  · rename_i hname
    obtain ⟨chan, hchan, h⟩ := bind_eq_ok.mp h
    obtain ⟨msg, hmsg, h⟩ := bind_eq_ok.mp h
    cases hchan
    cases h
    have hname : i.channel.name = "dynamic" := by simpa using hname
    have hm := mapM_compileExpr row data _ _ hmsg
    simp only [flushTuple, flatTuple, extractGate_all hg row data, hname, ite_true,
      List.nil_append, hm]
    by_cases hd : compileDirection i.direction = dir <;>
      by_cases hmult : Expression.eval ⟨row, data⟩ i.mult = 1 <;> simp [hd, hmult]

/-! ## Compiled tables -/

theorem foldlM_compileFlatOp {cmap : ChannelMap} (row : Row) (data : ProverData K) :
    ∀ (ops : List (FlatOperation K)) (acc res : Array Ir.Expr × Array Flush),
      ops.foldlM (compileFlatOp cmap) acc = .ok res →
      acc.1.toList <+: res.1.toList ∧
      ((∀ c ∈ res.1, exprEval c row = 0) →
        FlatOperation.ConstraintsHoldFlat ⟨row, data⟩ ops) ∧
      ∀ dir, res.2.toList.filterMap (flushTuple dir row) =
        acc.2.toList.filterMap (flushTuple dir row) ++ ops.filterMap (flatTuple cmap dir ⟨row, data⟩) := by
  intro ops
  induction ops with
  | nil =>
    intro acc res h
    cases h
    exact ⟨List.prefix_refl _, fun _ ↦ trivial, fun _ ↦ by simp⟩
  | cons op ops ih =>
    intro acc res h
    rw [List.foldlM_cons] at h
    obtain ⟨acc', hop, h⟩ := bind_eq_ok.mp h
    obtain ⟨hpre, hcons, hfl⟩ := ih acc' res h
    cases op with
    | assert e =>
      obtain ⟨ce, hce, hop⟩ := bind_eq_ok.mp hop
      cases hop
      refine ⟨?_, fun hc ↦ ⟨?_, hcons hc⟩, fun dir ↦ by simp [hfl, List.filterMap_cons]⟩
      · refine List.IsPrefix.trans ?_ hpre
        split
        · exact List.prefix_refl _
        · simp
      · show Expression.eval _ e = 0
        rw [← exprEval_compileExpr hce row data]
        by_cases he : ce.terms.isEmpty
        · exact exprEval_of_terms_isEmpty he row
        · apply hc
          have : ce ∈ res.1.toList := hpre.subset (by simp [he])
          simpa using this
    | interact i =>
      obtain ⟨fl, hfl', hop⟩ := bind_eq_ok.mp hop
      cases hop
      refine ⟨hpre, hcons, fun dir ↦ ?_⟩
      rw [hfl, Array.toList_push, List.filterMap_append, List.filterMap_cons, List.filterMap_nil,
        flushTuple_compileInteraction hfl' dir row data, List.filterMap_cons (a := FlatOperation.interact i)]
      rcases flatTuple cmap dir ⟨row, data⟩ (.interact i) with _ | t <;> simp
    | witness m c =>
      cases hop
      exact ⟨hpre, hcons, fun dir ↦ by simp [hfl, List.filterMap_cons]⟩
    | lookup l => cases hop

theorem foldlM_prefix {α : Type} (step : Array Ir.Expr → α → Except String (Array Ir.Expr))
    (hstep : ∀ cs a cs', step cs a = .ok cs' → cs.toList <+: cs'.toList) :
    ∀ (l : List α) (cs cs' : Array Ir.Expr), l.foldlM step cs = .ok cs' → cs.toList <+: cs'.toList := by
  intro l
  induction l with
  | nil => intro cs cs' h; cases h; exact List.prefix_refl _
  | cons a l ih =>
    intro cs cs' h
    rw [List.foldlM_cons] at h
    obtain ⟨cs'', h1, h2⟩ := bind_eq_ok.mp h
    exact (hstep _ _ _ h1).trans (ih _ _ h2)

theorem compileCleanTable_ok {name : String} {rows : UInt64} {lh : Nat} {cols : Array Column}
    {cmap : ChannelMap} {body : Circuit K Unit} {tbl : Table}
    (h : compileCleanTable name rows lh cols cmap body = .ok tbl) :
    ∃ res, (Operations.toFlat (body cols.size).2).foldlM (compileFlatOp cmap) (#[], #[]) = .ok res ∧
      tbl.rows = rows ∧ tbl.logHeight = lh ∧ cols.toList <+: tbl.columns.toList ∧
      res.1.toList <+: tbl.constraints.toList ∧ tbl.flushes = res.2 := by
  unfold compileCleanTable at h
  obtain ⟨res, hres, h⟩ := bind_eq_ok.mp h
  refine ⟨res, hres, ?_⟩
  obtain ⟨gates, -, h⟩ := bind_eq_ok.mp h
  dsimp only at h
  split at h
  · rename_i hpad
    obtain ⟨cs, hcs, h⟩ := bind_eq_ok.mp h
    cases h
    refine ⟨rfl, rfl, by simp, ?_, rfl⟩
    rw [← Array.foldlM_toList] at hcs
    refine foldlM_prefix _ (fun cs g cs' hstep ↦ ?_) _ _ _ hcs
    obtain ⟨prod, -, hstep⟩ := bind_eq_ok.mp hstep
    cases hstep
    split
    · exact List.prefix_refl _
    · simp
  · rename_i hpad
    cases h
    exact ⟨rfl, rfl, by simp, List.prefix_refl _, rfl⟩

theorem compileCleanTable_shape {name : String} {rows : UInt64} {lh : Nat} {cols : Array Column}
    {cmap : ChannelMap} {body : Circuit K Unit} {tbl : Table}
    (h : compileCleanTable name rows lh cols cmap body = .ok tbl) :
    tbl.rows = rows ∧ tbl.logHeight = lh ∧ cols.toList <+: tbl.columns.toList := by
  obtain ⟨_, _, h1, h2, h3, _⟩ := compileCleanTable_ok h
  exact ⟨h1, h2, h3⟩

theorem compileCleanTable_constraints {name : String} {rows : UInt64} {lh : Nat}
    {cols : Array Column} {cmap : ChannelMap} {body : Circuit K Unit} {tbl : Table}
    (h : compileCleanTable name rows lh cols cmap body = .ok tbl) (row : Row) (data : ProverData K)
    (hc : ∀ e ∈ tbl.constraints, exprEval e row = 0) :
    FlatOperation.ConstraintsHoldFlat ⟨row, data⟩ (Operations.toFlat (body cols.size).2) := by
  obtain ⟨res, hres, -, -, -, hpre, -⟩ := compileCleanTable_ok h
  refine (foldlM_compileFlatOp row data _ _ _ hres).2.1 fun c hcm ↦ hc c ?_
  have : c ∈ tbl.constraints.toList := hpre.subset (by simpa using hcm)
  simpa using this

theorem compileCleanTable_flushes {name : String} {rows : UInt64} {lh : Nat}
    {cols : Array Column} {cmap : ChannelMap} {body : Circuit K Unit} {tbl : Table}
    (h : compileCleanTable name rows lh cols cmap body = .ok tbl) (dir : Direction) (row : Row)
    (data : ProverData K) :
    rowFlushes dir tbl row =
      (Operations.toFlat (body cols.size).2).filterMap (flatTuple cmap dir ⟨row, data⟩) := by
  obtain ⟨res, hres, -, -, -, -, hfl⟩ := compileCleanTable_ok h
  rw [rowFlushes_eq, hfl, (foldlM_compileFlatOp row data _ _ _ hres).2.2 dir]
  simp

theorem tbRun_ok {α : Type} {name : String} {rows : UInt64} {cmap : ChannelMap} {m : TB α}
    {lh? : Option Nat} {a : α} {tbl : Table} (h : TB.run name rows cmap m lh? = .ok (a, tbl)) :
    ∃ st : CleanTB, StateT.run m { name := name, rows := rows, logHeight := lh?.getD (log2Ceil rows) }
        = (a, st) ∧
      compileCleanTable st.name st.rows st.logHeight st.columns cmap st.body = .ok tbl := by
  unfold TB.run at h
  rcases hm : StateT.run m { name := name, rows := rows, logHeight := lh?.getD (log2Ceil rows) }
    with ⟨a', st⟩
  dsimp only at h
  rw [hm] at h
  obtain ⟨tbl', h1, h2⟩ := bind_eq_ok.mp h
  cases h2
  exact ⟨st, rfl, h1⟩

/-! ## The table builder -/

@[simp] theorem TB.committed_run (name : String) (pad : UInt64) (s : CleanTB) :
    StateT.run (TB.committed name pad) s = (colVar s.columns.size,
      { s with columns := s.columns.push { name := name, kind := .committed pad } }) := rfl

@[simp] theorem TB.structureCol_run (name : String) (st : Ir.Structure) (s : CleanTB) :
    StateT.run (TB.structureCol name st) s = (colVar s.columns.size,
      { s with columns := s.columns.push { name := name, kind := .structure st } }) := rfl

theorem committedArray_loop (prefixName : String) :
    ∀ (m a : Nat) (out : Array (Expression K)) (s : CleanTB),
      StateT.run (forIn (m := StateM CleanTB) (List.range' a m) out fun i r ↦ do
          let c ← TB.committed s!"{prefixName}_{i}"
          pure (ForInStep.yield (r.push c))) s =
        (out ++ ((List.range m).map fun j ↦ colVar (s.columns.size + j)).toArray,
          { s with columns := s.columns ++ ((List.range m).map fun j ↦
            ({ name := s!"{prefixName}_{a + j}", kind := .committed 0 } : Column)).toArray }) := by
  intro m
  induction m with
  | zero => intro a out s; rfl
  | succ m ih =>
    intro a out s
    rw [List.range'_succ, List.forIn_cons]
    refine (ih (a + 1) (out.push (colVar s.columns.size))
      { s with columns := s.columns.push ⟨s!"{prefixName}_{a}", .committed 0⟩ }).trans ?_
    simp [List.range_succ_eq_map, Nat.add_assoc, Nat.add_comm 1, Function.comp_def]

@[simp] theorem TB.committedArray_run (prefixName : String) (n : Nat) (s : CleanTB) :
    StateT.run (TB.committedArray prefixName n) s =
      ((Array.range n).map fun i ↦ colVar (s.columns.size + i),
        { s with columns := s.columns ++ (Array.range n).map fun i ↦
          { name := s!"{prefixName}_{i}", kind := .committed 0 } }) := by
  unfold TB.committedArray
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', bind_pure]
  have hsize : ([:n] : Std.Legacy.Range).size = n := by simp [Std.Legacy.Range.size]
  rw [hsize, committedArray_loop]
  have hr : ∀ {β : Type} (f : Nat → β), ((List.range n).map f).toArray = (Array.range n).map f := by
    intro β f; apply Array.ext'; simp
  simp [Array.mkEmpty, hr]

@[simp] theorem TB.emit_run (c : Circuit K Unit) (s : CleanTB) :
    StateT.run (TB.emit c) s = ((), { s with body := do s.body; c }) := rfl

@[simp] theorem TB.constrain_run (e : Expression K) (s : CleanTB) :
    StateT.run (TB.constrain e) s = ((), { s with body := do s.body; assertZero e }) := rfl

@[simp] theorem TB.boolean_run (name : String) (s : CleanTB) :
    StateT.run (TB.boolean name) s = (colVar s.columns.size,
      { s with columns := s.columns.push { name := name, kind := .committed 0 },
               body := do s.body; assertZero (colVar s.columns.size * colVar s.columns.size +
                 colVar s.columns.size) }) := rfl

@[simp] theorem TB.flush_run (dir : Direction) (coords : Array (Expression K))
    (gate : Option (Expression K)) (s : CleanTB) :
    StateT.run (TB.flush dir coords gate) s =
      ((), { s with body := do s.body; flushDynamic dir coords gate }) := rfl

@[simp] theorem TB.push_run (coords : Array (Expression K)) (s : CleanTB) :
    StateT.run (TB.push coords) s =
      ((), { s with body := do s.body; flushDynamic .push coords none }) := rfl

@[simp] theorem TB.pull_run (coords : Array (Expression K)) (s : CleanTB) :
    StateT.run (TB.pull coords) s =
      ((), { s with body := do s.body; flushDynamic .pull coords none }) := rfl

/-! ## A body's flat operations -/

theorem toFlat_append (a b : Operations K) :
    Operations.toFlat (a ++ b) = Operations.toFlat a ++ Operations.toFlat b := by
  induction a with
  | nil => rfl
  | cons op a ih => cases op <;> simp [Operations.toFlat, ih]

theorem toFlat_seq (b c : Circuit K Unit) (n : Nat) :
    Operations.toFlat ((do b; c) n).2 =
      Operations.toFlat (b n).2 ++ Operations.toFlat (c (n + Operations.localLength (b n).2)).2 :=
  toFlat_append _ _

theorem toFlat_seq_of_localLength {b c : Circuit K Unit} {n : Nat}
    (h : Operations.localLength (b n).2 = 0) :
    Operations.toFlat ((do b; c) n).2 = Operations.toFlat (b n).2 ++ Operations.toFlat (c n).2 := by
  rw [toFlat_seq, h, Nat.add_zero]

@[simp] theorem toFlat_pure (n : Nat) : Operations.toFlat ((pure () : Circuit K Unit) n).2 = [] := rfl

@[simp] theorem toFlat_assertZero (e : Expression K) (n : Nat) :
    Operations.toFlat ((assertZero e : Circuit K Unit) n).2 = [.assert e] := rfl

@[simp] theorem localLength_pure (n : Nat) :
    Operations.localLength ((pure () : Circuit K Unit) n).2 = 0 := rfl

@[simp] theorem localLength_assertZero (e : Expression K) (n : Nat) :
    Operations.localLength ((assertZero e : Circuit K Unit) n).2 = 0 := rfl

@[simp] theorem localLength_flushChan {k : Nat} (d : Direction) (ch : Channel K (fields k))
    (msg : Vector (Expression K) k) (gate : Option (Expression K)) (n : Nat) :
    Operations.localLength ((flushChan d ch msg gate) n).2 = 0 := by
  cases d <;> cases gate <;> rfl

@[simp] theorem localLength_flushDynamic (d : Direction) (coords : Array (Expression K))
    (gate : Option (Expression K)) (n : Nat) :
    Operations.localLength ((flushDynamic d coords gate) n).2 = 0 :=
  localLength_flushChan _ _ _ _ _

@[simp] theorem localLength_keccakInputs (req : Expression K) (input : Array (Expression K))
    (gate : Option (Expression K)) (n : Nat) :
    Operations.localLength ((keccakInputs req input gate) n).2 = 0 := by
  cases gate <;> rfl

@[simp] theorem localLength_keccakOutputs (req : Expression K) (out : CallOut)
    (gate : Option (Expression K)) (n : Nat) :
    Operations.localLength ((keccakOutputs req out gate) n).2 = 0 := by
  cases out <;> cases gate <;> rfl

@[simp] theorem localLength_keccakOutputPart (req : Expression K) (part : Nat) (lanes : Array (Expression K))
    (gate : Option (Expression K)) (n : Nat) :
    Operations.localLength ((keccakOutputPart req part lanes gate) n).2 = 0 := by
  unfold keccakOutputPart
  split <;> exact localLength_flushChan _ _ _ _ _

theorem toFlat_seq_flushChan {k k' : Nat} (d d' : Direction) (ch : Channel K (fields k))
    (ch' : Channel K (fields k')) (msg : Vector (Expression K) k) (msg' : Vector (Expression K) k')
    (gate : Option (Expression K)) (n : Nat) :
    Operations.toFlat ((do flushChan d ch msg gate; flushChan d' ch' msg' gate) n).2 =
      Operations.toFlat ((flushChan d ch msg gate) n).2 ++
        Operations.toFlat ((flushChan d' ch' msg' gate) n).2 := by
  rw [toFlat_seq, localLength_flushChan, Nat.add_zero]

theorem toFlat_keccakCall (req : Expression K) (input : Array (Expression K)) (out : CallOut)
    (gate : Option (Expression K)) (n : Nat) :
    Operations.toFlat ((keccakCall req input out gate) n).2 =
      Operations.toFlat ((keccakInputs req input gate) n).2 ++
        Operations.toFlat ((keccakOutputs req out gate) n).2 :=
  toFlat_seq_of_localLength (localLength_keccakInputs _ _ _ _)

theorem constraintsHoldFlat_append (env : Environment K) (a b : List (FlatOperation K)) :
    FlatOperation.ConstraintsHoldFlat env (a ++ b) ↔
      FlatOperation.ConstraintsHoldFlat env a ∧ FlatOperation.ConstraintsHoldFlat env b := by
  induction a with
  | nil => simp [FlatOperation.ConstraintsHoldFlat]
  | cons op a ih => cases op <;> simp [FlatOperation.ConstraintsHoldFlat, ih, and_assoc]

@[simp] theorem constraintsHoldFlat_assertZero (env : Environment K) (e : Expression K) (n : Nat) :
    FlatOperation.ConstraintsHoldFlat env (Operations.toFlat ((assertZero e : Circuit K Unit) n).2)
      ↔ env e = 0 := by
  simp [toFlat_assertZero, FlatOperation.ConstraintsHoldFlat]

@[simp] theorem constraintsHoldFlat_flushChan (env : Environment K) {k : Nat} (d : Direction)
    (ch : Channel K (fields k)) (msg : Vector (Expression K) k) (gate : Option (Expression K))
    (n : Nat) :
    FlatOperation.ConstraintsHoldFlat env (Operations.toFlat ((flushChan d ch msg gate) n).2) := by
  cases d <;> cases gate <;> trivial

@[simp] theorem constraintsHoldFlat_flushDynamic (env : Environment K) (d : Direction)
    (coords : Array (Expression K)) (gate : Option (Expression K)) (n : Nat) :
    FlatOperation.ConstraintsHoldFlat env
      (Operations.toFlat ((flushDynamic d coords gate) n).2) :=
  constraintsHoldFlat_flushChan _ _ _ _ _ _

@[simp] theorem constraintsHoldFlat_keccakOutputPart (env : Environment K) (req : Expression K)
    (part : Nat) (lanes : Array (Expression K)) (gate : Option (Expression K)) (n : Nat) :
    FlatOperation.ConstraintsHoldFlat env
      (Operations.toFlat ((keccakOutputPart req part lanes gate) n).2) := by
  unfold keccakOutputPart
  split <;> exact constraintsHoldFlat_flushChan _ _ _ _ _ _

@[simp] theorem constraintsHoldFlat_keccakInputs (env : Environment K) (req : Expression K)
    (input : Array (Expression K)) (gate : Option (Expression K)) (n : Nat) :
    FlatOperation.ConstraintsHoldFlat env
      (Operations.toFlat ((keccakInputs req input gate) n).2) := by
  rw [keccakInputs, toFlat_seq_flushChan, constraintsHoldFlat_append]
  exact ⟨constraintsHoldFlat_flushChan _ _ _ _ _ _, constraintsHoldFlat_flushChan _ _ _ _ _ _⟩

@[simp] theorem constraintsHoldFlat_keccakOutputs (env : Environment K) (req : Expression K)
    (out : CallOut) (gate : Option (Expression K)) (n : Nat) :
    FlatOperation.ConstraintsHoldFlat env
      (Operations.toFlat ((keccakOutputs req out gate) n).2) := by
  cases out <;> simp only [keccakOutputs, toFlat_seq_of_localLength (localLength_keccakOutputPart _ _ _ _ _),
    constraintsHoldFlat_append, constraintsHoldFlat_keccakOutputPart, and_self]

/-! ## The tuples a body's helpers flush -/

@[simp] theorem eval_one (env : Environment K) : Expression.eval env (1 : Expression K) = 1 := rfl

@[simp] theorem toElements_fields {k : Nat} (msg : Vector (Expression K) k) :
    toElements (M := fields k) msg = msg := rfl

theorem flatTuples_flushChan {k : Nat} (d : Direction) (ch : Channel K (fields k))
    (msg : Vector (Expression K) k) (gate : Option (Expression K)) (n : Nat) (cmap : ChannelMap)
    (dir : Direction) (env : Environment K) :
    (Operations.toFlat ((flushChan d ch msg gate) n).2).filterMap (flatTuple cmap dir env) =
      if d = dir ∧ (gate.map fun g ↦ env g).getD 1 = 1 then
        [tupleOf ((if ch.name = "dynamic" then []
          else (lookupChannel cmap ch.name).toOption.toList.map word) ++
          msg.toList.map fun e ↦ env e)]
      else [] := by
  cases d <;> cases gate <;> simp [flushChan, Channel.push, Channel.pull, Channel.pushIf,
    Channel.pullIf, Operations.toFlat, flatTuple_interact, compileDirection, ChannelInteraction.toRaw,
    Channel.toRaw, pushed, pulled, pushedIf, pulledIf, Channel.pushed, Channel.pulled,
    Channel.pushedIf, Channel.pulledIf, List.filterMap_cons] <;> split <;> simp_all

theorem flatTuples_flushDynamic (d : Direction) (coords : Array (Expression K))
    (gate : Option (Expression K)) (n : Nat) (cmap : ChannelMap) (dir : Direction)
    (env : Environment K) :
    (Operations.toFlat ((flushDynamic d coords gate) n).2).filterMap (flatTuple cmap dir env) =
      if d = dir ∧ (gate.map fun g ↦ env g).getD 1 = 1 then
        [tupleOf (coords.toList.map fun e ↦ env e)]
      else [] := by
  rw [flushDynamic, flatTuples_flushChan]
  rfl

theorem toList_ofFn_head {α : Type} {k : Nat} (r : α) (f : Nat → α) :
    (Vector.ofFn (n := k + 1) fun i ↦ if i.val = 0 then r else f (i.val - 1)).toList =
      r :: (List.range k).map f := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  cases i <;> simp

theorem getElem!_extract (ls : Array (Expression K)) {a b j : Nat} (h : j < b - a) :
    (ls.extract a b)[j]! = ls[a + j]! := by
  by_cases hj : a + j < ls.size
  · rw [getElem!_pos (ls.extract a b) j (by simp; omega), getElem!_pos ls (a + j) hj,
      Array.getElem_extract]
  · rw [getElem!_neg (ls.extract a b) j (by simp; omega), getElem!_neg ls (a + j) hj]

theorem lookup_word {cmap : ChannelMap} {name : String} {c : UInt64}
    (h : lookupChannel cmap name = .ok c) :
    (lookupChannel cmap name).toOption.toList.map word = [word c] := by
  rw [h]; rfl

theorem map_extract (F : Expression K → K) (ls : Array (Expression K)) {a b k : Nat} (hk : k ≤ b - a) :
    (List.range k).map (fun j ↦ F (ls.extract a b)[j]!) = (List.range k).map fun j ↦ F ls[a + j]! :=
  List.map_congr_left fun j hj ↦ by rw [getElem!_extract ls (by simp at hj; omega)]

theorem flatTuples_keccakInputs {cmap : ChannelMap} {c0 c1 : UInt64}
    (h0 : lookupChannel cmap "keccak_in_0" = .ok c0)
    (h1 : lookupChannel cmap "keccak_in_1" = .ok c1)
    (req : Expression K) (input : Array (Expression K)) (gate : Option (Expression K)) (n : Nat)
    (dir : Direction) (env : Environment K) :
    (Operations.toFlat ((keccakInputs req input gate) n).2).filterMap (flatTuple cmap dir env) =
      if Direction.pull = dir ∧ (gate.map fun g ↦ env g).getD 1 = 1 then
        [tupleOf (word c0 :: env req :: (List.range 14).map fun i ↦ env input[i]!),
          tupleOf (word c1 :: env req :: (List.range 11).map fun i ↦ env input[14 + i]!)]
      else [] := by
  rw [keccakInputs, toFlat_seq_flushChan, List.filterMap_append, flatTuples_flushChan,
    flatTuples_flushChan]
  simp only [keccakIn0Chan, keccakIn1Chan, vecChannel, lookup_word h0, lookup_word h1,
    toList_ofFn_head (k := 14) req (fun j ↦ input[j]!),
    toList_ofFn_head (k := 11) req (fun j ↦ input[14 + j]!)]
  split <;> simp [Function.comp_def]

theorem flatTuples_keccakOutputPart {cmap : ChannelMap} {part : Nat} {name : String}
    {arity : Nat} {o : UInt64} (hpart : part ≤ 2)
    (hname : name = if part = 0 then "keccak_out_0" else if part = 1 then "keccak_out_1"
      else "keccak_out_2")
    (harity : arity = if part = 0 then 2 else if part = 1 then 14 else 9)
    (h : lookupChannel cmap name = .ok o)
    (req : Expression K) (lanes : Array (Expression K)) (gate : Option (Expression K)) (n : Nat)
    (dir : Direction) (env : Environment K) :
    (Operations.toFlat ((keccakOutputPart req part lanes gate) n).2).filterMap
        (flatTuple cmap dir env) =
      if Direction.pull = dir ∧ (gate.map fun g ↦ env g).getD 1 = 1 then
        [tupleOf (word o :: env req :: (List.range arity).map fun i ↦ env lanes[i]!)]
      else [] := by
  rcases (by omega : part = 0 ∨ part = 1 ∨ part = 2) with rfl | rfl | rfl <;>
    simp only [↓reduceIte, Nat.reduceEqDiff] at hname harity <;>
    subst hname harity <;>
    simp only [keccakOutputPart, flatTuples_flushChan, keccakOut0Chan, keccakOut1Chan,
      keccakOut2Chan, vecChannel, lookup_word h] <;>
    (first
      | rw [toList_ofFn_head (k := 2) req (fun j ↦ lanes[j]!)]
      | rw [toList_ofFn_head (k := 14) req (fun j ↦ lanes[j]!)]
      | rw [toList_ofFn_head (k := 9) req (fun j ↦ lanes[j]!)]) <;>
    split <;> simp [Function.comp_def]

theorem flatTuples_keccakOutputs_digest16 {cmap : ChannelMap} {o0 : UInt64}
    (h0 : lookupChannel cmap "keccak_out_0" = .ok o0)
    (req : Expression K) (ls : Array (Expression K)) (gate : Option (Expression K)) (n : Nat)
    (dir : Direction) (env : Environment K) :
    (Operations.toFlat ((keccakOutputs req (.digest16 ls) gate) n).2).filterMap
        (flatTuple cmap dir env) =
      if Direction.pull = dir ∧ (gate.map fun g ↦ env g).getD 1 = 1 then
        [tupleOf (word o0 :: env req :: (List.range 2).map fun i ↦ env ls[i]!)]
      else [] :=
  flatTuples_keccakOutputPart (by omega) rfl rfl h0 req ls gate n dir env

theorem flatTuples_keccakOutputs_wide {cmap : ChannelMap} {o0 o1 : UInt64}
    (h0 : lookupChannel cmap "keccak_out_0" = .ok o0)
    (h1 : lookupChannel cmap "keccak_out_1" = .ok o1)
    (req : Expression K) (ls : Array (Expression K)) (gate : Option (Expression K)) (n : Nat)
    (dir : Direction) (env : Environment K) :
    (Operations.toFlat ((keccakOutputs req (.wide ls) gate) n).2).filterMap
        (flatTuple cmap dir env) =
      if Direction.pull = dir ∧ (gate.map fun g ↦ env g).getD 1 = 1 then
        [tupleOf (word o0 :: env req :: (List.range 2).map fun i ↦ env ls[i]!),
          tupleOf (word o1 :: env req :: (List.range 14).map fun i ↦ env ls[2 + i]!)]
      else [] := by
  rw [keccakOutputs, toFlat_seq_of_localLength (localLength_keccakOutputPart _ _ _ _ _),
    List.filterMap_append, flatTuples_keccakOutputPart (arity := 2) (by omega) rfl rfl h0,
    flatTuples_keccakOutputPart (arity := 14) (by omega) rfl rfl h1,
    map_extract (fun e ↦ env e) ls (by omega : 2 ≤ 2 - 0),
    map_extract (fun e ↦ env e) ls (by omega : 14 ≤ 16 - 2)]
  split <;> simp

theorem flatTuples_keccakOutputs_full {cmap : ChannelMap} {o0 o1 o2 : UInt64}
    (h0 : lookupChannel cmap "keccak_out_0" = .ok o0)
    (h1 : lookupChannel cmap "keccak_out_1" = .ok o1)
    (h2 : lookupChannel cmap "keccak_out_2" = .ok o2)
    (req : Expression K) (ls : Array (Expression K)) (gate : Option (Expression K)) (n : Nat)
    (dir : Direction) (env : Environment K) :
    (Operations.toFlat ((keccakOutputs req (.full ls) gate) n).2).filterMap
        (flatTuple cmap dir env) =
      if Direction.pull = dir ∧ (gate.map fun g ↦ env g).getD 1 = 1 then
        [tupleOf (word o0 :: env req :: (List.range 2).map fun i ↦ env ls[i]!),
          tupleOf (word o1 :: env req :: (List.range 14).map fun i ↦ env ls[2 + i]!),
          tupleOf (word o2 :: env req :: (List.range 9).map fun i ↦ env ls[16 + i]!)]
      else [] := by
  rw [keccakOutputs, toFlat_seq_of_localLength (localLength_keccakOutputPart _ _ _ _ _),
    toFlat_seq_of_localLength (localLength_keccakOutputPart _ _ _ _ _),
    List.filterMap_append, List.filterMap_append, flatTuples_keccakOutputPart (arity := 2) (by omega) rfl rfl h0,
    flatTuples_keccakOutputPart (arity := 14) (by omega) rfl rfl h1,
    flatTuples_keccakOutputPart (arity := 9) (by omega) rfl rfl h2,
    map_extract (fun e ↦ env e) ls (by omega : 2 ≤ 2 - 0),
    map_extract (fun e ↦ env e) ls (by omega : 14 ≤ 16 - 2),
    map_extract (fun e ↦ env e) ls (by omega : 9 ≤ 25 - 16)]
  split <;> simp

@[simp] theorem lookupChannel_standardChannelMap (p : UInt64) (kc : KeccakChannels) :
    lookupChannel (standardChannelMap p kc) "public" = .ok p ∧
      lookupChannel (standardChannelMap p kc) "keccak_in_0" = .ok kc.in0 ∧
      lookupChannel (standardChannelMap p kc) "keccak_in_1" = .ok kc.in1 ∧
      lookupChannel (standardChannelMap p kc) "keccak_out_0" = .ok kc.out0 ∧
      lookupChannel (standardChannelMap p kc) "keccak_out_1" = .ok kc.out1 ∧
      lookupChannel (standardChannelMap p kc) "keccak_out_2" = .ok kc.out2 := by
  simp [lookupChannel, standardChannelMap]

end LeanCircuitFormal

end
