import LeanVM.Cli.Placed.Print
import LeanVM.Compiler.Check.Sound.Pieces

/-!
# The soundness checks `guest-placed` writes

`soundChunks` gives the declarations that end in `sound{j} : SoundFn ...` for function `j`: one kernel check a piece of
its body (`Check/Sound/PiecesSound.lean`), each on the windows of the table it reads. What a check is told,
the live cells and the facts kept at a cut, is found by running the check natively.
-/

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Compiler LeanVM.Guest.Compiled.GuestInput LeanVM.Cli
open LeanVM.Compiler.CheckS LeanVM.Compiler.CheckT

namespace GuestPlaced

mutual
partial def valsS : Stmt → List V
  | .atom a => match a with
    | .const d _ => [d] | .add d a b => [d, a, b] | .mul d a b => [d, a, b] | .copy d a => [d, a]
    | .load d p _ => [d, p] | .assertEq a b => [a, b] | .assertNe x i p => [x, i, p]
    | .rangeCheck a b c d e => [a, b, c, d, e] | .assertInK a b => [a, b]
    | .keccak a b _ => a ++ b | .frameAddr p r => p :: r | .hint _ => [] | .touch a b => [a, b]
  | .ite c a b => c :: (valsB a ++ valsB b)
  | .match_ x arms => x :: arms.flatMap valsB
  | .call _ a b => a ++ b
  | .callIf c _ a => c :: a
  | .dispatch x _ a b => x :: (a ++ b)
  | .ret vs => vs
partial def valsB (ss : List Stmt) : List V := ss.flatMap valsS
end
partial def dispsB (ps : List PStmt) : List (List FnId × Nat) := ps.flatMap fun
  | .dispatch _ cs _ _ _ _ _ f _ _ => [(cs, f)]
  | .ite _ _ _ _ z _ _ _ n => dispsB z ++ dispsB n
  | .chain _ _ _ _ _ _ _ st => st.flatMap (·.flatMap dispsB)
  | _ => []

partial def drops (ok : Nat → Bool) (W a n : Nat) : Nat :=
  let m := (2 ^ n - 1) <<< a
  if W &&& m == 0 then W else
  let W' := W ^^^ (W &&& m)
  if ok W' then W' else if n ≤ 1 then W else
  let h := n / 2
  drops ok (drops ok W a h) (a + h) (n - h)
partial def minL {α} (ok : List α → Bool) (pre l post : List α) : List α :=
  if l.isEmpty || ok (pre ++ post) then [] else if l.length ≤ 1 then l else
  let h := l.length / 2
  let a := minL ok pre (l.take h) (l.drop h ++ post)
  a ++ minL ok (pre ++ a) (l.drop h) post

abbrev Ent := (Nat × Fact) ⊕ (Nat × Nat × Nat)
def known (l : List Ent) : CheckT.Known := ⟨l.filterMap Sum.getLeft?, l.filterMap Sum.getRight?⟩
/-- The elements of `l` that `ok` accepts, where a list is accepted when each of its elements is. -/
partial def goodL {α} (ok : List α → Bool) (l : List α) : List α :=
  if l.isEmpty || ok l then l else if l.length ≤ 1 then [] else
  let h := l.length / 2
  goodL ok (l.take h) ++ goodL ok (l.drop h)
/-- The facts a piece can leave: a cell loaded at offset 0 of a cell that stores its frame's address holds that
address. -/
def cands (ps : List PStmt) : List Ent :=
  let selfs : Std.HashSet Nat := ps.foldl (fun h s => match s with | .op _ (.deref p 0 _ .fp) => h.insert p | _ => h) {}
  ps.flatMap fun
  | .op _ o => match o with
    | .set o (.const a b c) => [.inl (o, .const a b c)]
    | .set o .frameSize => [.inl (o, .frame)]
    | .xor a b c => [.inl (c, .xor a b)]
    | .mul a b c => [.inl (c, .mul a b)]
    | .deref p off o .cell => if off == 0 && selfs.contains p then [.inl (o, .self)] else [.inr (p, off, o)]
    | .deref p 0 _ .fp => [.inl (p, .atSelf)]
    | _ => []
  | _ => []
def pFact : Fact → String
  | .const a b c => s!"(.const {a} {b} {c})" | .xor a b => s!"(.xor {a} {b})" | .mul a b => s!"(.mul {a} {b})"
  | .self => ".self" | .atSelf => ".atSelf" | .frame => ".frame"
def pKnown (k : CheckT.Known) : String :=
  s!"⟨{pList (k.defs.map fun (a, x) => s!"({a}, {pFact x})")}, \
    {pList (k.loads.map fun (a, b, c) => s!"({a}, {b}, {c})")}⟩"


/-- A run of statements, or a chain of its own. -/
inductive BPart where
  | block (b : List PStmt)
  | chain (s : PStmt)

def BPart.ofPart : Part → BPart
  | .block p => match p.slice with
    | .block b => .block b
    | _ => .block []
  | .chain _ s _ _ => .chain s

/-! ## The checks -/

/-- Declarations in order: a function's first chunk has its context, the last the glue, those between a check each.
 `size` instructions checked in them; `fn` the function they are of. -/
structure Chunk where
  fn : Nat
  size : Nat
  text : String
  /-- Whether it is the function's last. -/
  last : Bool

/-- A value of the core, by its number. -/
def pV (v : V) : String := s!"⟨[], {v.tag}, {v.idx}⟩"

/-- The windows a check of the values `vs` reads: the table's leaves they are in, near ones together. -/
def winsOf (locs : VMap Loc) (vs : List V) : List Win := Id.run do
  let m := (vs.map (·.idx / 64)).foldl max 0
  let mut used : Array Bool := Array.replicate (m + 1) false
  for v in vs do used := used.set! (v.idx / 64) true
  let mut ws : Array (Nat × Nat) := #[]
  for i in List.range (m + 1) do
    if used[i]! then
      match ws.back? with
      | some (a, b) =>
        if i < b + 5 && i - a < 100 then ws := ws.set! (ws.size - 1) (a, i + 1) else ws := ws.push (i, i + 1)
      | none => ws := ws.push (i, i + 1)
  return ws.toList.map fun (a, b) => Id.run do
    let mut t := 0
    for k in (List.range (64 * (b - a))).reverse do
      t := t * 2 ^ 40 + packLoc locs[V.mk [] 0 (64 * a + k)]?
    return ⟨64 * a, b - a, t⟩

/-- The windows' declarations: theirs, the lookup written out, and that they are the table's. The last window first. -/
def pWins (n : String) (j : Nat) (ws : List Win) : String :=
  let wn (i : Nat) := s!"w{n}_{i}"
  let k := ws.length
  let defs := String.join (ws.zipIdx.map fun (w, i) =>
    s!"def {wn i}t : Nat := {nhex w.t}\n\ndef {wn i} : Win := ⟨{w.lo}, {w.n}, {wn i}t⟩\n\n")
  let nest := ws.zipIdx.foldl (fun r (w, i) =>
    s!"(Bool.rec (motive := fun _ => Nat) {r}\n    \
      (Nat.land (Nat.shiftRight {wn i}t (Nat.mul 40 (Nat.sub k {w.lo}))) 1099511627775) (Nat.ble {w.lo} k))") "0"
  defs ++ s!"abbrev W{n} : List Win := {pList ((List.range k).reverse.map wn)}\n\n" ++
  s!"noncomputable def R{n} : V → Nat := fun v =>\n  \
    V.rec (motive := fun _ => Nat) (fun p t k => List.rec (motive := fun _ => Nat) (Nat.rec (motive := fun _ => \
    Nat)\n    {nest}\n    (fun _ _ => 0) t) (fun _ _ _ => 0) p) v\n\n" ++
  s!"theorem R{n}_eq : R{n} = rRec W{n} := by kernel_rfl\n\n" ++
  s!"kernel_rfl W{n}_ok : W{n}.all (winOk tab{j}) = true\n\n"

/-- The checks of function `f`, for soundness. -/
def soundChunks (loops : Loops) (sigs : FMap (Nat × Nat)) (shd : List (List FnId × Nat)) (f : FnData) :
    Except String (List Chunk) := do
  let j := f.j
  let tf := f.tf
  let pf := f.pf
  let body := tf.core.body
  let pb := pf.fn.body
  let nr := (sigOf tf).2
  let ctx := ctxT loops sigs tf.core.id tf.core.params.length nr
  let ds := dispsB pb
  let sh := shd.filter fun (cs, f) => ds.any fun (a, b) => a == cs && b == f
  let fr := pf.fn.frameSize
  let all := 2 ^ fr - 1
  let P : CheckS.Places := (pf.locs[·]?)
  -- what `rRec` gives on the windows of a check
  let rN (v : V) : Nat := packLoc (P v)
  let parts := f.parts.map BPart.ofPart
  -- the big chains: core index, statements, part
  let mut cuts : Array (Nat × Nat × Nat × PStmt) := #[]
  let mut chs := pb.filterMap fun s => match s with
    | .chain _ _ _ _ _ _ _ st => some (s, st.length)
    | _ => none
  let mut bigs := parts.zipIdx.filterMap fun (p, i) => match p with
    | .chain s => some (i, s)
    | _ => none
  let mut skip := 0
  for (s, i) in body.zipIdx do
    if skip > 0 then skip := skip - 1 else
    match s with
    | .match_ .. => match chs with
      | (c, n) :: r =>
        if maxSlice < stmtSize c && !parts.isEmpty then
          match bigs with
          | (q, _) :: b => cuts := cuts.push (i, n, q, c); bigs := b
          | [] => throw "chains"
        chs := r; skip := n - 1
      | [] => throw "chains"
    | _ => pure ()
  -- the pieces between the chains, cut again where a part ends: core statements, placed ones, the parts
  let mut pieces : Array (List Stmt × List PStmt × Nat × Nat × List Nat) := #[]
  let blkOf (is : List Nat) : List PStmt := is.flatMap fun q =>
    match parts.getD q (.block []) with | .block b => b | _ => []
  let okP (ss : List Stmt) (b : List PStmt) (f : Facts) (k : Cont) : Bool := chkBT ctx sh rN P all ss none b f k
  -- the facts at each cut: all that hold, then the fewest, the last cut first; a cut without a chain has no stage
  let mut ks : Array (List Ent) := #[]
  let mut f0 := initFacts ctx
  let mut prev : List Ent := [.inl (2 + ctx.argCells, .self)]
  let mut links : Array (Nat × Nat × Nat × PStmt) := #[]
  let mut a := 0; let mut q0 := 0
  for (c, n, p, ch) in cuts.toList ++ [(body.length, 0, parts.length, .ret [] 0)] do
    let mut is : List Nat := []
    for q in List.range' q0 (p - q0) do
      is := is ++ [q]
      if q + 1 < p then
        let b := blkOf is
        let rest := (body.drop a).take (c - a)
        -- the longest run of statements the part holds
        let mut lo := 0; let mut hi := rest.length
        while lo < hi do
          let m := (lo + hi + 1) / 2
          if okP (rest.take m) b f0 (fun _ _ => true) then lo := m else hi := m - 1
        let ss := rest.take lo
        if lo > 0 && okP ss b f0 (pieceEnd all ⟨[], []⟩) then
          let good := goodL (fun l => okP ss b f0 (pieceEnd all (known l))) (prev ++ cands b)
          pieces := pieces.push (ss, b, a, lo, is); links := links.push (a + lo, 0, 0, .ret [] 0)
          ks := ks.push good; prev := good; f0 := (known good).facts
          a := a + lo; is := []
    let b := if parts.isEmpty then pb else blkOf is
    let ss := (body.drop a).take (c - a)
    pieces := pieces.push (ss, b, a, c - a, is)
    if !okP ss b f0 (pieceEnd all ⟨[], []⟩) then throw s!"piece {pieces.size - 1}"
    if n > 0 then
      let good := goodL (fun l => okP ss b f0 (pieceEnd all (known l))) (prev ++ cands b)
      links := links.push (c, n, p, ch)
      ks := ks.push good; prev := good; f0 := (known good).facts
    a := c + n; q0 := p + 1
  cuts := links
  let pieceOk (i : Nat) (f : Facts) (k : CheckT.Known) (w : Nat) : Bool :=
    let (ss, b, _) := pieces[i]!
    chkBT ctx sh rN P w ss none b f (pieceEnd w k)
  let stageOf (i s : Nat) : Option (List (List Stmt) × List (List PStmt) × Exit × Exit × Nat × V) :=
    let (c, n, _, ch) := cuts[i]!
    match ch with
    | .chain _ join _ _ one sfp firsts sts =>
      let sel (i : Nat) : V := match body.getD (c + i) default with | .match_ x _ => x | _ => default
      let ar := match body.getD (c + s) default with | .match_ _ a => a | _ => []
      let nlx := match P (sel (s + 1)) with | some (.cell n) => n | _ => 0
      let ex : Exit := if s + 1 == n then .join join one sfp else .next nlx (firsts.getD (s + 1) 0) one sfp
      some (ar, sts.getD s [], ex, if s + 1 == n then .last else ex, nlx, sel s)
    | _ => none
  for i in (List.range cuts.size).reverse do
    let (_, n, _, _) := cuts[i]!
    let ok (l : List Ent) : Bool :=
      let f := (known l).facts
      (n == 0 || match cuts[i]!.2.2.2 with
        | .chain _ _ lx _ one sfp _ _ => headOk ctx P f ((stageOf i 0).map (·.2.2.2.2.2) |>.getD default) lx one sfp
        | _ => false) &&
      pieceOk (i + 1) f (known (ks.getD (i + 1) [])) all &&
      ((List.range n).map fun s => Task.spawn fun _ => match stageOf i s with
        | some (ar, bs, ex, exL, _) => chkArmsT ctx sh rN P all ar bs f ex exL
        | none => false).all Task.get
    if !ok ks[i]! then throw s!"chain {i}"
    ks := ks.set! i (minL ok [] ks[i]! [])
  -- the declarations
  let mut out : Array Chunk := #[]
  let cx := s!"cx{j}"; let sd := s!"sd{j}"
  let mut o := s!"/-! ## Function {j}, `{tf.name}` -/\n\nnoncomputable abbrev fn{j} : LeanVM.Core.Fn := tf{j}.core\n\n"
  o := o ++ s!"noncomputable abbrev {cx} : Ctx := ctxT loopsG sigsG {tf.core.id} {tf.core.params.length} {nr}\n\n"
  o := o ++ s!"abbrev {sd} : List (List FnId × Nat) := {pList (sh.map fun (a, b) => s!"({pNats a}, {b})")}\n\n"
  for (l, i) in ks.toList.zipIdx do o := o ++ s!"def k{j}_{i} : CheckT.Known := {pKnown (known l)}\n\n"
  out := out.push ⟨j, 0, o, false⟩
  let hP := s!"(fun _ _ h => PlaceTable.locs_of_places h)"
  let hR (n : String) := s!"(R{n}_eq ▸ rRec_ok W{n}_ok)"
  let mut fin := ""
  let mut stg := ""
  for (cut, i) in cuts.toList.zipIdx do
    let (c, n, q, ch) := cut
    if n == 0 then continue
    let .chain _ _ _ _ _ _ _ _ := ch | throw "chain"
    let f := (known ks[i]!).facts
    let mut term := ""
    let mut sels : List String := []
    let pEx : Exit → String
      | .last => ".last" | .join a b c => s!"(.join {a} {b} {c})" | .next a b c d => s!"(.next {a} {b} {c} {d})"
    for s in (List.range n).reverse do
      let some (ar, bs, ex, exL, _, x) := stageOf i s | throw "stage"
      let aT := s!"(armsT (fn{j}.body.getD {c + s} default))"
      sels := s!".match_ {pV x} {aT}" :: sels
      let rs := packBy maxSlice blockSize bs
      let mut at0 := 0
      let mut gl := ""
      let mut post : Array (String × Nat × Nat) := #[]
      let mut us : Array Chunk := #[]
      for (b, r) in rs.zipIdx do
        let last := r + 1 == rs.length
        let m := b.length
        let aa := (ar.drop at0).take m
        let n := s!"{j}_{q}_{s}_{r}"
        let xL := if last then exL else ex
        let ws := winsOf pf.locs (valsB aa.flatten)
        let ok (w : Nat) := chkArmsT ctx sh rN P w aa b f ex xL
        if !ok all then throw s!"slice {n}"
        let w := drops ok all 0 fr
        let dr := s!"({aT}.drop {at0})"
        us := us.push ⟨j, armsSize b, pWins n j ws ++
          s!"kernel_rfl t{n} : chkArmsT.kc {cx} {sd} R{n} tab{j}.places {hex w}\n    \
          {if last then dr else s!"({dr}.take {m})"} b{n} k{j}_{i}.facts {pEx ex} {pEx xL} = true\n\n", false⟩
        post := post.push (n, at0, m)
        at0 := at0 + m
      for (n, a1, m) in post.toList.reverse do
        let ofk := s!"(ArmsSeg.of_kc (F := tab{j}.places) {hP} {hR n} t{n})"
        gl := if gl.isEmpty then s!"(ArmsSeg.oneR {ofk})"
          else s!"(ArmsSeg.glueR {m} {ofk} (by decide +kernel : (({aT}).drop ({a1} + {m})).isEmpty = false) {gl})"
      let t := s!"theorem a{j}_{q}_{s} : ArmsSeg {cx} {sd} tab{j}.locs k{j}_{i}.facts {pEx ex} {pEx exL} {aT} \
        g{j}_{q}_{s} :=\n  {gl}\n\n"
      stg := stg ++ t
      out := out ++ us
      term := if s + 1 == n then s!"(ChainSeg.last a{j}_{q}_{s})"
        else s!"(ChainSeg.cons {hP} (by decide +kernel) a{j}_{q}_{s} {term})"
    let cs := s!"((fn{j}.body.drop {c}).take {n})"
    fin := fin ++ s!"theorem c{j}_{q}_eq : {cs} = {pList sels} := by kernel_rfl\n\n"
    fin := fin ++ s!"theorem c{j}_{q}_ok : Seg {cx} {sd} tab{j}.locs k{j}_{i}.facts k{j}_{i}.facts {cs} c{j}_{q} := \
      by\n  rw [c{j}_{q}_eq]\n  exact Seg.of_chain {hP} (by decide +kernel) {term}\n\n"
  let m := pieces.size
  let mut args : Array (String × String × Nat) := #[]  -- placed term, proof, statements
  for (pc, i) in pieces.toList.zipIdx do
    let (ss, b, a1, n, is) := pc
    let f := if i == 0 then initFacts ctx else (known ks[i - 1]!).facts
    let last := i + 1 == m
    let k := if last then (⟨[], []⟩ : CheckT.Known) else known ks[i]!
    if !pieceOk i f k all then throw s!"piece {i} with fewer facts"
    let w := drops (pieceOk i f k) all 0 fr
    let nm := s!"{j}_p{i}"
    let core := if last then s!"(fn{j}.body.drop {a1})" else s!"((fn{j}.body.drop {a1}).take {n})"
    let pT := if parts.isEmpty then s!"body{j}" else match is with
      | [] => "([] : List PStmt)"
      | [q] => s!"b{j}_{q}"
      | _ => s!"(flatR ({pList (is.map fun q => s!"b{j}_{q}")} : List (List PStmt)))"
    let fS := if i == 0 then s!"(initFacts {cx})" else s!"k{j}_{i - 1}.facts"
    let kS := if last then "⟨[], []⟩" else s!"k{j}_{i}"
    out := out.push ⟨j, blockSize b, pWins nm j (winsOf pf.locs (valsB ss)) ++
      s!"kernel_rfl t{nm} : chkBT.kc {cx} {sd} R{nm} tab{j}.places {hex w} {core} none {pT} {fS}\n    \
      (pieceEnd.kc {hex w} {kS}) = true\n\n", false⟩
    args := args.push (pT, s!"(Seg.of_kc (F := tab{j}.places) {hP} {hR nm} t{nm})", n)
  let mut bT := [args[m - 1]!.1]
  let mut g := s!"(Seg.oneR {args[m - 1]!.2.1})"
  for i in (List.range (m - 1)).reverse do
    let (_, cn, q, _) := cuts[i]!
    let (pT, pf, n) := args[i]!
    if cn == 0 then
      bT := pT :: bT
      g := s!"(Seg.glueR {n} {pf} {g})"
    else
      bT := pT :: s!"c{j}_{q}" :: bT
      g := s!"(Seg.glueR {n} {pf} (Seg.glueR {cn} c{j}_{q}_ok {g}))"
  -- the body as the glue gives it; a function of one literal is its only piece
  let bd := if parts.isEmpty then s!"body{j}" else s!"(flatR {pList bT})"
  let gl := if parts.isEmpty then args[m - 1]!.2.1 else g
  fin := fin ++ s!"theorem body{j}_eq : pf{j}.fn.body = {bd} := by kernel_rfl\n\n"
  fin := fin ++ s!"/-- **Function {j} is placed soundly.** -/\ntheorem soundFn{j} : SoundFn loopsG sigsG {sd} \
    tab{j}.locs fn{j} {nr} {bd} :=\n  SoundFn.of_seg (F := tab{j}.places) {hP} (by decide +kernel) {gl}\n\n"
  if !sh.isEmpty then
    fin := fin ++ s!"theorem sd{j}_mem : ∀ p ∈ {sd}, p ∈ (tablesEnd outsG).shared := by decide +kernel\n\n"
  let mem := if sh.isEmpty then "(fun _ h => nomatch h)" else s!"sd{j}_mem"
  fin := fin ++ s!"/-- **Entry {j}'s placement is sound.** -/\ntheorem sound{j} : SoundE ⟨{j}, tf{j}, pf{j}⟩ :=\n  \
    SoundE.of (shared := {sd}) {mem} (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) body{j}_eq soundFn{j}\n\n"
  out := out.push ⟨j, 0, stg ++ fin, true⟩
  return out.toList

end GuestPlaced
