module

public import LeanSphincs.Proof.Checkers.Covers

@[expose] public section

/-! Checkers with the digest size `D` in bits and the bound `v` on the WOTS+C chains as parameters: `D` sets
the unit `2^D` of a budget, the precision `D + 63` bits of the cover tables and the slack term. No proof is
imported. The parameter `b` is `r = subtreeHeight`. -/

set_option exponentiation.threshold 512

namespace leanSphincs.Security.H0

/-- The exponent of the slack term at digests of `D` bits. -/
def slackOf (D : ℕ) : ℕ := min (D + 72) 254

end leanSphincs.Security.H0

/-! ### The option of the split by big indices -/

namespace leanSphincs.Security.H0

open leanSphincs.Base.H0

/-- The numerator over `2^(D + 63)` of the class-law bound of `E[(y - c1)^+ | n]`. -/
def lawGND (D H k a n T : ℕ) (c1 : ℚ) : ℕ :=
  cdiv (2 ^ (D + 63) * lawSumN k a n T (fun Y => Y * c1.den - c1.num.toNat * 2 ^ (H + a * k)))
    ((2 ^ a) ^ (n * k) * (2 ^ (H + a * k) * c1.den))

/-- The numerator over `2^(D + 63)` of `ḡ(n)`. -/
def gEntryJD (D H k a : ℕ) (o : OptJ) (n : ℕ) : ℤ :=
  if n ^ k * o.c1.den ≤ o.c1.num.toNat * 2 ^ (H + a * k) then 0
  else if n ∈ o.nx then (lawGND D H k a n o.T o.c1 : ℤ)
  else min (cdivZ (((p1N a n ^ k : ℕ) : ℤ) * 2 ^ (D + 63)) (p2 (H + 128 * k)))
    (cdivZ (((p2N a n ^ k * o.c1.den : ℕ) : ℤ) * 2 ^ (D + 63)) (p2 (2 * H + 128 * k) * 4 * o.c1.num))

def gkJD (D H k a : ℕ) (t : PoisT) (o : OptJ) : List ℤ := tabJ t.n1 (gEntryJD D H k a o)

def gtJD (D H k a : ℕ) (t : PoisT) (o : OptJ) : List ℚ := overP (D + 63) (gkJD D H k a t o)

def JgJD (D H k a : ℕ) (t : PoisT) (o : OptJ) : ℚ := leafJ t.n1 (gtJD D H k a t o) (κQ H)

def EgJD (D H b k a : ℕ) (t : PoisT) (o : OptJ) : ℚ :=
  rup (meanZ t (D + 63) (gkJD D H k a t o) (JgJD D H k a t o)) (D + 63 + 2 * b)

def BJD (D H b k a : ℕ) (t : PoisT) (o : OptJ) : ℚ :=
  rup (2 ^ b * EgJD D H b k a t o + ((List.range (o.m + 1)).map (termJ H b k a t o)).sum) (D + 63)

def okJD (D H b k a : ℕ) (t : PoisT) (o : OptJ) : Bool :=
  decide (0 < o.c1) && decide (1 ≤ o.ths.length) &&
    decide (∀ j < o.m + 1, 0 < o.θ j ∧ o.θ j * o.c1 < 2 ^ o.s) &&
    decide (0 ≤ o.cthr) && decide (1 ≤ o.nb) &&
    decide (o.nb ^ k * o.c1.den ≤ o.c1.num.toNat * 2 ^ (H + a * k)) &&
    decide (o.T ≤ k) && decide (∀ n ∈ o.nx, 2 ≤ n) && decide (1 ≤ t.n1) && decide (t.n1 ≤ 255) &&
    decide (0 ≤ (gtJD D H k a t o).getD 0 0) &&
    decide (∀ j < o.m + 1, 0 ≤ (atJ H k a t o j).getD 0 0 ∧ 0 ≤ (htJ H k a t o j).getD 0 0) &&
    decide (0 ≤ EgJD D H b k a t o) && decide (∀ j < o.m + 1, 0 ≤ EaJ H b k a t o j ∧ 0 ≤ EhJ H b k a t o j)

/-- The check of an option of the split by big indices: its scalars and tables (`okJD`) and `BJD ≤ o.B`. -/
def checkOptJD (D H b k a : ℕ) (t : PoisT) (o : OptJ) : Bool :=
  okJD D H b k a t o && decide (BJD D H b k a t o ≤ o.B)

/-- The check of an option of either kind. -/
def checkOptD (D H b k a : ℕ) (t : PoisT) : Opt → Bool
  | .F o => checkOptF H b k a t o
  | .J o => checkOptJD D H b k a t o

end leanSphincs.Security.H0

/-! ### The covers of the large route

A cover is checked at levels: a level is a number of paid hash calls, the adversary's own and those of the final
verification. The argument `K` is a cushion added to the level; the certificates are checked at `K = 1`. -/

namespace leanSphincs.Security.ForsPotential

open leanSphincs.Base.H0 leanSphincs.Security.H0

/-- The weighted baseline at budget `qb`, as a rational. -/
def betaWQD (D qb : ℕ) : ℚ := (2 * ((2 : ℚ) ^ D - qb) + 1) / 2 ^ (2 * D)

end leanSphincs.Security.ForsPotential

namespace leanSphincs.Security.H0

open leanSphincs.Base.H0

/-- The identity mass of a group, times `2^D`, at heights `H`, `b` and budget `q`. -/
def denBD (D H b q : ℕ) : ℕ := 2 ^ D - (q + 2 ^ 32 + (scanMb H b - 1) * lmaxB H b q)

/-- The scan coin is fair up to `qtop` and the table rate covers the scan signer at every budget `q ≤ qtop`. -/
def checkRateD (D H b N qtop : ℕ) (t : PoisT) : Bool :=
  decide (qtop + 2 ^ 32 + (scanMb H b - 1) * lmaxB H b qtop + (2 * scanMb H b - 1) ≤ 2 ^ D) &&
    decide ((N : ℚ) / 2 ^ b + ((2 * scanMb H b - 1 : ℕ) : ℚ) * qtop / (scanMb H b * denBD D H b qtop * 2 ^ b) ≤ t.mu)

/-- The check of one entry, with the cushion `K`. -/
def checkEntryFD (D K N : ℕ) (opts : List Opt) (e : EntryF) : Bool :=
  match opts[e.2.2]? with
  | none => false
  | some o =>
      decide (2 * e.2.1 ≤ 2 ^ D) && decide (o.cthr ≤ ForsPotential.betaWQD D e.2.1) &&
        decide ((e.2.1 : ℚ) * o.B + ((e.2.1 : ℚ) + K + N) / 2 ^ slackOf D ≤
          ((e.1 : ℚ) / 2 ^ D) ^ 2 + (K : ℚ) / 2 ^ (D - 1))

/-- Consecutive entries cover `[last, qtop]`. -/
def chainFD (D K N qtop : ℕ) (opts : List Opt) : ℕ → List EntryF → Bool
  | last, [] => decide (qtop < last)
  | last, e :: rest =>
      decide (e.1 ≤ last) && checkEntryFD D K N opts e && chainFD D K N qtop opts (e.2.1 + 1) rest

/-- A cover of every budget `qstart ≤ q ≤ qtop`. -/
def checkCoverWD (D H b k a K N qstart : ℕ) (c : CoverW) : Bool :=
  checkRateD D H b N c.qtop c.tab && checkPT c.tab && c.opts.all (checkOptD D H b k a c.tab) &&
    chainFD D K N c.qtop c.opts qstart c.entries

/-- The identity mass of a group under the heavy coin, times `2^D`. -/
def denHBD (D H b q : ℕ) : ℕ := 2 ^ D - (q / 2 + (scanMb H b - 1) * lmaxB H b q)

/-- `checkRateD` for the heavy coin and `N + 1` signatures. -/
def checkRateHD (D H b N qtop : ℕ) (t : PoisT) : Bool :=
  decide (qtop / 2 + (scanMb H b - 1) * lmaxB H b qtop + (2 * scanMb H b - 1) ≤ 2 ^ D) &&
    decide (((N : ℚ) + 1) / 2 ^ b +
      ((2 * scanMb H b - 1 : ℕ) : ℚ) * qtop / (scanMb H b * denHBD D H b qtop * 2 ^ b) ≤ t.mu)

/-- A heavy cover of every budget `qstart ≤ q ≤ qtop`. -/
def checkCoverHD (D H b k a K N qstart : ℕ) (c : CoverW) : Bool :=
  checkRateHD D H b N c.qtop c.tab && checkPT c.tab && c.opts.all (checkOptD D H b k a c.tab) &&
    chainFD D K N c.qtop c.opts qstart c.entries

end leanSphincs.Security.H0

namespace leanSphincs.Security.ForsPotential

open leanSphincs.Base.H0 leanSphincs.Security.H0

/-- A chain of heavy covers, up to every level `q'` with `q' + K < 2^(D - 1)`. -/
def checkCoversHeavyD (D H b k a K N : ℕ) : ℕ → List H0.CoverW → Bool
  | qstart, [] => decide (2 ^ (D - 1) ≤ qstart + K)
  | qstart, c :: heavy =>
      H0.checkCoverHD D H b k a K N qstart c && checkCoversHeavyD D H b k a K N (c.qtop + 1) heavy

/-- A chain of covers of the large budgets: light covers first, then heavy covers. -/
def checkCoversHD (D H b k a K N : ℕ) : ℕ → List H0.CoverW → List H0.CoverW → Bool
  | qstart, [], heavy => checkCoversHeavyD D H b k a K N qstart heavy
  | qstart, c :: light, heavy =>
      H0.checkCoverWD D H b k a K N qstart c && checkCoversHD D H b k a K N (c.qtop + 1) light heavy

end leanSphincs.Security.ForsPotential
