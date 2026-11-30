module

public import X86.Pilot.RVKcModel
public import X86.Pilot.WdcModel
public import X86.Pilot.WsqModel

/-!
# `whir::replay_whir`: the model

`replay_whir(transcript, log_n, log_inv_rate)` (`crates/verifier/src/whir.rs`) on the transcript's observable state
(`WS`: the sponge, the stream offset, the opening offset), over the stream (`RVKc.Strm`) and the proof's Merkle
openings it reads. `derive_config`'s `Ok` is `WdcModel`'s closed form: `rounds + 1` levels, level `l` folding
`foldAt l` variables (6, then 4) at rate `rateAt r l`, so `mu = log_n - 6 - 4 l`; the query counts are the table's
slice (`qc`). Each call is the model of its callee: `skip_scalars`, `grind_check`, `skip_samples`, `next_scalar`,
`Sponge::sample`, `replay_sumcheck` lifted from `RVKcModel` (they keep the opening offset), `sample_queries` as
`WsqModel.queries`, `merkle_paths` as its checks of the opening at the offset (`merk`), which advances it. The run is
the chain of its calls, each piece the rest of a level from one call on, a level's rest `Kn`.
-/

namespace X86.Pilot.RV2

open X86 X86.Model.Keccak X86.Model.Sponge

@[expose] public section

/-- The transcript's observable state: the sponge, the stream offset, the opening offset. -/
abbrev WS := Sponge × Nat × Nat

/-- The error word, or the state. -/
abbrev Res := Except (BitVec 64) WS

/-- `Result<(), VerifierError>`'s RAX: `-1` for `Ok`. -/
def resWord : Res → BitVec 64
  | .ok _ => 18446744073709551615#64
  | .error e => e

/-- A step of `replay_keccak`'s model on the sponge and the stream offset, the opening offset kept. -/
def lift (f : RVKc.TS → RVKc.Res) (x : WS) : Res :=
  match f (x.1, x.2.1) with
  | .ok y => .ok (y.1, y.2, x.2.2)
  | .error e => .error e

/-- What the proof fixes: the stream, the proof record's pointer (its openings at 32 and 40), `log_n`, the rate, the
query counts' slice (pointer and length) as `derive_config` returns it. -/
structure WP where
  z : RVKc.Strm
  pr : BitVec 64
  n : Nat
  r : Nat
  qp : BitVec 64
  ql : Nat

/-- The levels less one. -/
def WP.R (P : WP) : Nat := WdcModel.rounds P.n
/-- Level `l`'s query count. -/
def WP.qc (P : WP) (l : Nat) : Nat := (word P.z.d (P.qp + BitVec.ofNat 64 (8 * l))).toNat
/-- `mu` after level `l`'s folds. -/
def WP.mu (P : WP) (l : Nat) : Nat := P.n - (6 + 4 * l)
/-- `log2(block_length)` at level `l`: `mu + level_rate`. -/
def WP.k (P : WP) (l : Nat) : Nat := P.mu l + WdcModel.rateAt P.r l
/-- `block_length = 1 << (mu + level_rate)`. -/
def WP.bl (P : WP) (l : Nat) : Nat := 2 ^ P.k l
/-- A leaf's words: `1 << fold_count` at level 0, `2 << fold_count` after. -/
def lw (l : Nat) : Nat := if l = 0 then 2 ^ WdcModel.foldAt l else 2 * 2 ^ WdcModel.foldAt l

/-! ## The Merkle openings -/

/-- The openings' pointer and count. -/
def WP.ob (P : WP) : BitVec 64 := word P.z.d (P.pr + BitVec.ofNat 64 32)
def WP.oc (P : WP) : Nat := (word P.z.d (P.pr + BitVec.ofNat 64 40)).toNat
/-- Opening `o`'s header, its paths and their count. -/
def WP.hd (P : WP) (o : Nat) : BitVec 64 := P.ob + BitVec.ofNat 64 (24 * o)
def WP.pp (P : WP) (o : Nat) : BitVec 64 := word P.z.d (P.hd o + BitVec.ofNat 64 8)
def WP.pl (P : WP) (o : Nat) : Nat := (word P.z.d (P.hd o + BitVec.ofNat 64 16)).toNat
/-- Path `j` of opening `o`: its leaf's and siblings' lengths, its leaf index. -/
def WP.shapeAt (P : WP) (o : Nat) (lwv h : BitVec 64) (j : Nat) : Bool :=
  word P.z.d (P.pp o + BitVec.ofNat 64 (56 * j + 16)) == lwv && word P.z.d (P.pp o + BitVec.ofNat 64 (56 * j + 40)) == h
def WP.posAt (P : WP) (o : Nat) (qs : List (BitVec 64)) (j : Nat) : Bool :=
  word P.z.d (P.pp o + BitVec.ofNat 64 (56 * j + 48)) == qs.getD j 0

/-- `Transcript::merkle_paths(block_length, queries, leaf_words)` at level `l` for a power of two: the opening at the
offset must exist (`MerkleOpeningMissing`, 4), its paths have `leaf_words` words and `log2(block_length)` siblings
(`MerkleOpeningShape`, 5) and sit at the queries (`MerkleOpeningPosition`, 6); the offset advances. -/
def merk (P : WP) (l : Nat) (qs : List (BitVec 64)) (x : WS) : Res :=
  if ¬x.2.2 < P.oc then .error 4
  else if !((List.range (P.pl x.2.2)).all (P.shapeAt x.2.2 (BitVec.ofNat 64 (lw l)) (BitVec.ofNat 64 (P.k l)))) then
    .error 5
  else if !(P.pl x.2.2 == qs.length && (List.range (P.pl x.2.2)).all (P.posAt x.2.2 qs)) then .error 6
  else .ok (x.1, x.2.1, x.2.2 + 1)

/-! ## The callees -/

def skS (P : WP) (c : Nat) : WS → Res := lift (RVKc.skipScalars P.z c)
def gr (P : WP) (b : Nat) : WS → Res := lift (RVKc.grindCheck P.z b)
def ns (P : WP) : WS → Res := lift (RVKc.nextScalar P.z)
def rs (P : WP) (c t : Nat) : WS → Res := lift (RVKc.replaySumcheck P.z c t)
/-- `skip_samples(c)`. -/
def sks (c : Nat) (x : WS) : WS := (skip c x.1, x.2)
/-- `Sponge::sample`, its value dropped. -/
def smp (x : WS) : WS := ((sample x.1).1, x.2)
/-- `sample_queries(transcript, block_length, queries[l])`: the queries and the state. -/
def sq (P : WP) (l : Nat) (x : WS) : List (BitVec 64) × WS :=
  ((WsqModel.queries (P.bl l) (P.k l) (P.qc l) x.1).1, ((WsqModel.queries (P.bl l) (P.k l) (P.qc l) x.1).2, x.2))

/-! ## A level, its pieces -/

/-- `j` fold rounds left at level `l`, then `Kn`: `skip_scalars(4)`, then `fr2`: `grind_check(FOLD_GRINDING_BITS)`,
`skip_samples(2)`. -/
def folds (P : WP) (Kn : WS → Res) : Nat → WS → Res
  | 0, x => Kn x
  | j + 1, x => (skS P 4 x).bind fun y => (gr P 7 y).bind fun y => folds P Kn j (sks 2 y)

def fr2 (P : WP) (Kn : WS → Res) (j : Nat) (y : WS) : Res := (gr P 7 y).bind fun y => folds P Kn j (sks 2 y)

/-- A level below the last after its folds: `skip_scalars(2 + fold_count)`, then `md2`:
`grind_check(OOD_GRINDING_BITS)`, then `md3`: `skip_samples(mu)`, `next_scalar`, then `md4`:
`grind_check(QUERY_GRINDING_BITS)`, then `md5`: `sample_queries`, `sample`, `merkle_paths`, then the next level `Kn`. -/
def md5 (P : WP) (l : Nat) (Kn : WS → Res) (y : WS) : Res := (merk P l (sq P l y).1 (smp (sq P l y).2)).bind Kn
def md4 (P : WP) (l : Nat) (Kn : WS → Res) (y : WS) : Res := (gr P 17 y).bind (md5 P l Kn)
def md3 (P : WP) (l : Nat) (Kn : WS → Res) (y : WS) : Res := (ns P (sks (P.mu l) y)).bind (md4 P l Kn)
def md2 (P : WP) (l : Nat) (Kn : WS → Res) (y : WS) : Res := (gr P 15 y).bind (md3 P l Kn)
def mid (P : WP) (l : Nat) (Kn : WS → Res) (x : WS) : Res :=
  (skS P (2 + WdcModel.foldAt l) x).bind (md2 P l Kn)

/-- The last level after its folds: `skip_scalars((1 << mu) + fold_count)`, then `fn2`:
`grind_check(QUERY_GRINDING_BITS)`, then `fn3`: `sample_queries`, `merkle_paths`, then `fn4`:
`replay_sumcheck(3, mu)`. -/
def fn4 (P : WP) (l : Nat) (y : WS) : Res := rs P 3 (P.mu l) y
def fn3 (P : WP) (l : Nat) (y : WS) : Res := (merk P l (sq P l y).1 (sq P l y).2).bind (fn4 P l)
def fn2 (P : WP) (l : Nat) (y : WS) : Res := (gr P 17 y).bind (fn3 P l)
def fin (P : WP) (l : Nat) (x : WS) : Res := (skS P (2 ^ P.mu l + WdcModel.foldAt l) x).bind (fn2 P l)

/-- What follows level `l`'s folds, `t` levels after it. -/
def aft (P : WP) (lv : Nat → WS → Res) (l : Nat) : WS → Res :=
  if l = P.R then fin P l else mid P l (lv (l + 1))

/-- Levels `l`, ..., with fuel `t`. -/
def levels (P : WP) : Nat → Nat → WS → Res
  | 0, _, x => .ok x
  | t + 1, l, x => folds P (aft P (levels P t) l) (WdcModel.foldAt l) x

/-- **`replay_whir(transcript, log_n, log_inv_rate)`**:
```
let config = derive_config(log_n, log_inv_rate)?;
let mut folded = 0;
for (level, (&fold_count, &level_rate)) in config.folds.iter().zip(&config.log_inv_rates).enumerate() {
    for _ in 0..fold_count { /- skip_scalars(4), grind_check(7), skip_samples(2) -/ }
    folded += fold_count;
    let mu = log_n - folded;
    let block_length = 1 << (mu + level_rate);
    let leaf_words = if level == 0 { 1 << fold_count } else { 2 << fold_count };
    if level == config.folds.len() - 1 { /- fin -/ break; }
    /- mid -/
}
Ok(())
```
`derive_config`'s errors: `WhirShape` (16) outside its shapes, `QueryCountLadder` (17) unless `queries.len()` is the
level count. -/
def replayWhir (P : WP) (x : WS) : Res :=
  if ¬(1 ≤ P.r ∧ P.r ≤ 4 ∧ 16 ≤ P.n ∧ P.n ≤ 30) then .error 16
  else if P.ql ≠ P.R + 1 then .error 17
  else levels P (P.R + 1) 0 x

theorem bind_ok {a : WS} {f : WS → Res} : (Except.ok a : Res).bind f = f a := rfl
theorem bind_err {e : BitVec 64} {f : WS → Res} : (Except.error e : Res).bind f = .error e := rfl

theorem bind_assoc {a : Res} {f g : WS → Res} : (a.bind f).bind g = a.bind fun x => (f x).bind g := by
  cases a <;> rfl

end

end X86.Pilot.RV2
