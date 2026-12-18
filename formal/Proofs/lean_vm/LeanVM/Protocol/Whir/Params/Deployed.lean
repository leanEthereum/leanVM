/-
  LeanVM.Protocol.Whir.Params.Deployed

  The codes of every admissible WHIR ladder of the deployed opening, from a table of Johnson
  certificates, with the check, by kernel evaluation, that every group escapes with probability at
  most `2^-securityBits`; what the round-by-round analysis takes of them.
-/

module

public import LeanVM.Protocol.Whir.Params.Cert
public import LeanVM.Protocol.Compile.SpecRules.Grind
public import LeanVM.Protocol.Whir.Sound.Spec
import LeanVM.Protocol.Whir.Sound.Descent

/-!
# The deployed WHIR parameters

In order:

* the levels' certificates (`certTable`) and the check of a shape (`shapeOK`), passed by every
  admissible shape (`shapeOK_all`);
* the codes of the levels (`codesOf`) and what the round-by-round analysis takes of them.

## The certificates and the check

For each admissible pair `(μ, R)` (`LeanVM.Parameters.Whir.Admissible`, stacks of `2^16` to
`2^30`), `certTable` gives one `Cert` per level of the ladder `Whir.ladder μ R`: the level's `κ`
(the variables left after its folds) and rate exponent, its Johnson slack `η = e / 2^22` and the
bracket `s / 2^40 ≤ √ρ₋ ≤ (s + 1) / 2^40`. The table is untrusted data, written by
`scripts/whir-params/gen.py`: from level 1 on the slack balances the fold group against the query
group; level 0 takes the largest slack at which its groups pass, which shortens its list. Level `i`
is the code `RS[E, D_{κ,R}, 2^κ]` analysed at the threshold `A = thrHi` (`codesOf μ R i`), every
round of the level at that one threshold and the degree `d = 2^κ − 1`. `shapeOK μ R` checks, in
natural numbers:

* each certificate (`Cert.OK`) and the ladder's arithmetic: `κ_i + ℓ_i = κ_(i−1)` with
  `κ_(−1) = μ`, the rates, `κ + R ≤ 64`, at least one fold;
* the list each level's rounds face, at most `jl n A d`, defined (`n d < A²`);
* each level's fold group, `(2 jl + 2^(ℓ−1) excHi) / |E| ≤ 2^-securityBits`, `excHi` a bound on
  ArkLib's exceptional challenges of one lane's line (`Cert.lineExact`), `2^(ℓ−1)` the lanes a
  round folds to at most;
* each level's queries, `((A − 1)/n)^t ≤ 2^-(securityBits − q)`, `q = Whir.queryGrindingBits`;
* each level with a next one: its query message with the next level's batching `λ`,
  `((A − 1)/n)^t + (t + 1) L'/|E| ≤ 2^-(securityBits − q)`, and the next level's out-of-domain
  point, `C(L', 2) κ / |E| ≤ 2^-securityBits`, with `1 ≤ κ`;
* level 0: its rate is the shape's, it folds the `2^6` lanes, its list is at most `2^12`, and the
  stacked opening's batching with the ring's map, `(maxStackedClaims + 1) L₀ ≤ 2^64`, so
  `2^-securityBits` over `|E| = 2^192`.

`shapeOK_all`: every admissible shape passes, by kernel evaluation.
-/

namespace LeanVM.Protocol.Whir.Params

@[expose] public section

section

open LeanVM.Parameters

/-- The certificates `(κ, R, e, s)` of the levels, indexed by `R − 1`, then `μ − 16`, then the
level (`scripts/whir-params/gen.py`). -/
def certTable : List (List (List (ℕ × ℕ × ℕ × ℕ))) :=
  [
    -- rate exponent 1, stack sizes 16 to 30
    [
      [(10, 1, 7275, 777092410204), (6, 4, 19, 272721968504), (2, 7, 7, 84163826697)],
      [(11, 1, 5527, 777282292286), (7, 4, 21, 273802059735), (3, 7, 10, 90907322834)],
      [(12, 1, 5165, 777377215934), (8, 4, 25, 274340510717), (4, 7, 19, 94098018870)],
      [(13, 1, 4984, 777424673412), (9, 4, 31, 274609340287), (5, 7, 20, 95653463400)],
      [(14, 1, 4765, 777448401065), (10, 4, 39, 274743656431), (6, 7, 23, 96421776654),
        (2, 10, 21, 29756406294)],
      [(15, 1, 4720, 777460264620), (11, 4, 49, 274810789885), (7, 7, 27, 96803646571),
        (3, 10, 15, 32140592218)],
      [(16, 1, 9241, 777466196329), (12, 4, 61, 274844350463), (8, 7, 34, 96994017741),
        (4, 10, 46, 33268673619)],
      [(17, 1, 9214, 777469162167), (13, 4, 76, 274861129215), (9, 7, 42, 97089063347),
        (5, 10, 51, 33818606307)],
      [(18, 1, 9200, 777470645082), (14, 4, 96, 274869518207), (10, 7, 52, 97136551275),
        (6, 10, 60, 34090246063), (2, 13, 25, 10520478337)],
      [(19, 1, 9198, 777471386538), (15, 4, 121, 274873712607), (11, 7, 65, 97160286535),
        (7, 10, 74, 34225257466), (3, 13, 21, 11363415354)],
      [(20, 1, 9194, 777471757266), (16, 4, 152, 274875809783), (12, 7, 82, 97172151991),
        (8, 10, 91, 34292563839), (4, 13, 95, 11762252358)],
      [(21, 1, 13737, 777471942630), (17, 4, 191, 274876858365), (13, 7, 103, 97178084176),
        (9, 10, 114, 34326167535), (5, 13, 109, 11956682925)],
      [(22, 1, 13737, 777472035311), (18, 4, 240, 274877382655), (14, 7, 129, 97181050133),
        (10, 10, 142, 34342957053), (6, 13, 130, 12052722081), (2, 16, 42, 3719550786)],
      [(23, 1, 13737, 777472081652), (19, 4, 303, 274877644799), (15, 7, 163, 97182533077),
        (11, 10, 179, 34351348735), (7, 13, 161, 12100455821), (3, 16, 38, 4017574027)],
      [(24, 1, 18248, 777472104823), (20, 4, 380, 274877775871), (16, 7, 204, 97183274541),
        (12, 10, 224, 34355543807), (8, 13, 198, 12124252217), (4, 16, 41, 4158584202)]],
    -- rate exponent 2, stack sizes 16 to 30
    [
      [(10, 2, 14336, 549487312863), (6, 5, 22, 192843553308), (2, 8, 14, 59512812588)],
      [(11, 2, 13824, 549621579771), (7, 5, 25, 193607293142), (3, 8, 22, 64281184436)],
      [(12, 2, 13312, 549688700927), (8, 5, 31, 193988035482), (4, 8, 20, 66537347239)],
      [(13, 2, 13184, 549722258431), (9, 5, 38, 194178126694), (5, 8, 22, 67637212614)],
      [(14, 2, 13120, 549739036415), (10, 5, 48, 194273102551), (6, 8, 25, 68180492126),
        (2, 11, 21, 21040956674)],
      [(15, 2, 13056, 549747425215), (11, 5, 60, 194320573071), (7, 8, 30, 68450514933),
        (3, 11, 16, 22726830708)],
      [(16, 2, 13040, 549751619567), (12, 5, 75, 194344303983), (8, 8, 37, 68585127679),
        (4, 11, 56, 23524504717)],
      [(17, 2, 13032, 549753716731), (13, 5, 94, 194356168353), (9, 8, 46, 68652335071),
        (5, 11, 63, 23913365850)],
      [(18, 2, 13024, 549754765310), (14, 5, 118, 194362100266), (10, 8, 58, 68685914107),
        (6, 11, 75, 24105444163), (2, 14, 37, 7439101573)],
      [(19, 2, 13022, 549755289599), (15, 5, 149, 194365066155), (11, 8, 72, 68702697471),
        (7, 11, 92, 24200911642), (3, 14, 32, 8035148054)],
      [(20, 2, 13021, 549755551743), (16, 5, 187, 194366549082), (12, 8, 91, 68711087615),
        (8, 11, 114, 24248504435), (4, 14, 33, 8317168404)],
      [(21, 2, 13020, 549755682815), (17, 5, 236, 194367290541), (13, 8, 114, 68715282303),
        (9, 11, 142, 24272265836), (5, 14, 39, 8454651576)],
      [(22, 2, 13019, 549755748351), (18, 5, 296, 194367661270), (14, 8, 144, 68717379551),
        (10, 11, 178, 24284137818), (6, 14, 47, 8522561515), (2, 17, 32, 2630119584)],
      [(23, 2, 25886, 549755781119), (19, 5, 373, 194367846634), (15, 8, 181, 68718428151),
        (11, 11, 223, 24290071633), (7, 14, 57, 8556314366), (3, 17, 201, 2840853838)],
      [(24, 2, 25886, 549755797503), (20, 5, 469, 194367939316), (16, 8, 227, 68718952445),
        (12, 11, 280, 24293037997), (8, 14, 348, 8573140959), (4, 17, 216, 2940563089)]],
    -- rate exponent 3, stack sizes 16 to 30
    [
      [(10, 3, 21557, 388546205102), (6, 6, 16, 136360984252), (2, 9, 13, 42081913348)],
      [(11, 3, 21195, 388641146143), (7, 6, 20, 136901029867), (3, 9, 25, 45453661417)],
      [(12, 3, 20886, 388688607967), (8, 6, 48, 137170255358), (4, 9, 24, 47049009435)],
      [(13, 3, 20796, 388712336706), (9, 6, 59, 137304670143), (5, 9, 26, 47826731700)],
      [(14, 3, 20750, 388724200532), (10, 6, 74, 137371828215), (6, 9, 31, 48210888327),
        (2, 12, 13, 14878203147)],
      [(15, 3, 20728, 388730132310), (11, 6, 93, 137405394942), (7, 9, 37, 48401823285),
        (3, 12, 42, 16070296109)],
      [(16, 3, 20716, 388733098164), (12, 6, 117, 137422175231), (8, 9, 46, 48497008870),
        (4, 12, 43, 16634336809)],
      [(17, 3, 20707, 388734581083), (13, 6, 147, 137430564607), (9, 9, 58, 48544531673),
        (5, 12, 49, 16909303153)],
      [(18, 3, 20704, 388735322541), (14, 6, 184, 137434759103), (10, 9, 72, 48568275637),
        (6, 12, 59, 17045123031), (2, 15, 44, 5260239168)],
      [(19, 3, 20703, 388735693269), (15, 6, 232, 137436856303), (11, 9, 90, 48580143267),
        (7, 12, 73, 17112628733), (3, 15, 39, 5681707677)],
      [(20, 3, 20701, 388735878633), (16, 6, 292, 137437904891), (12, 9, 114, 48586075995),
        (8, 12, 90, 17146281919), (4, 15, 41, 5881126179)],
      [(21, 3, 20701, 388735971315), (17, 6, 367, 137438429182), (13, 9, 143, 48589042088),
        (9, 12, 113, 17163083767), (5, 15, 48, 5978341462)],
      [(22, 3, 20700, 388736017655), (18, 6, 461, 137438691327), (14, 9, 179, 48590525066),
        (10, 12, 141, 17171478526), (6, 15, 58, 6026361040), (2, 18, 148, 1859775393)],
      [(23, 3, 20700, 388736040826), (19, 6, 579, 137438822399), (15, 9, 225, 48591266538),
        (11, 12, 177, 17175674367), (7, 15, 72, 6050227910), (3, 18, 138, 2008787013)],
      [(24, 3, 20700, 388736052411), (20, 6, 729, 137438887935), (16, 9, 283, 48591637270),
        (12, 12, 222, 17177771903), (8, 15, 467, 6062126108), (4, 18, 153, 2079292101)]],
    -- rate exponent 4, stack sizes 16 to 30
    [
      [(10, 4, 13824, 274743656431), (6, 7, 23, 96421776654), (2, 10, 21, 29756406294)],
      [(11, 4, 13440, 274810789885), (7, 7, 27, 96803646571), (3, 10, 15, 32140592218)],
      [(12, 4, 13248, 274844350463), (8, 7, 34, 96994017741), (4, 10, 46, 33268673619)],
      [(13, 4, 13152, 274861129215), (9, 7, 42, 97089063347), (5, 10, 51, 33818606307)],
      [(14, 4, 13104, 274869518207), (10, 7, 52, 97136551275), (6, 10, 60, 34090246063),
        (2, 13, 25, 10520478337)],
      [(15, 4, 13080, 274873712607), (11, 7, 65, 97160286535), (7, 10, 74, 34225257466),
        (3, 13, 21, 11363415354)],
      [(16, 4, 13068, 274875809783), (12, 7, 82, 97172151991), (8, 10, 91, 34292563839),
        (4, 13, 95, 11762252358)],
      [(17, 4, 13064, 274876858365), (13, 7, 103, 97178084176), (9, 10, 114, 34326167535),
        (5, 13, 109, 11956682925)],
      [(18, 4, 13062, 274877382655), (14, 7, 129, 97181050133), (10, 10, 142, 34342957053),
        (6, 13, 130, 12052722081), (2, 16, 42, 3719550786)],
      [(19, 4, 13061, 274877644799), (15, 7, 163, 97182533077), (11, 10, 179, 34351348735),
        (7, 13, 161, 12100455821), (3, 16, 38, 4017574027)],
      [(20, 4, 13060, 274877775871), (16, 7, 204, 97183274541), (12, 10, 224, 34355543807),
        (8, 13, 198, 12124252217), (4, 16, 41, 4158584202)],
      [(21, 4, 13059, 274877841407), (17, 7, 257, 97183645270), (13, 10, 282, 34357641151),
        (9, 13, 247, 12136132918), (5, 16, 288, 4227325788)],
      [(22, 4, 13059, 274877874175), (18, 7, 323, 97183830635), (14, 10, 353, 34358689775),
        (10, 13, 309, 12142068909), (6, 16, 339, 4261280757), (2, 19, 81, 1315059792)],
      [(23, 4, 38959, 274877890559), (19, 7, 406, 97183923317), (15, 10, 443, 34359214075),
        (11, 13, 387, 12145035816), (7, 16, 422, 4278157183), (3, 19, 78, 1420426919)],
      [(24, 4, 38959, 274877898751), (20, 7, 1124, 97183969658), (16, 10, 556, 34359476222),
        (12, 13, 483, 12146518998), (8, 16, 511, 4286570479), (4, 19, 85, 1470281544)]]]

/-- The fallback certificate, never read at an admissible shape. -/
def junkCert : Cert := ⟨1, 1, 2 ^ 20, 2 ^ 39⟩

/-- The certificates of the levels of the shape `(μ, R)`. -/
def certsOf (μ R : ℕ) : List Cert :=
  ((certTable.getD (R - 1) []).getD (μ - 16) []).map fun c ↦ ⟨c.1, c.2.1, c.2.2.1, c.2.2.2⟩

/-- The certificate of level `i` of the shape `(μ, R)`. -/
def certOf (μ R i : ℕ) : Cert := (certsOf μ R).getD i junkCert

/-- The folds of level `i` of the shape `(μ, R)` (`0` off its ladder). -/
def foldOf (μ R i : ℕ) : ℕ := (((Whir.ladder μ R).getD []).map (·.fold)).getD i 0

/-- A level's list bound, `jl n A d` at the threshold `A = thrHi` and the degree `d = 2^κ − 1`. -/
def listOf (c : Cert) : ℕ := jl c.n c.thrHi c.D

/-- One level's checks against its ladder level, `κprev` the variables before its folds. -/
def levelChecks (κprev : ℕ) (c : Cert) (cfg : Whir.Level) : Bool :=
  decide c.OK && decide (c.κ + cfg.fold = κprev) && decide (cfg.logInvRate = c.R) &&
    decide (c.κ + c.R ≤ 64) && decide (1 ≤ cfg.fold) && decide (c.n * c.D < c.thrHi * c.thrHi) &&
    decide ((2 * listOf c + 2 ^ (cfg.fold - 1) * c.excHi) * 2 ^ Compile.securityBits ≤ 2 ^ 192) &&
    decide ((c.thrHi - 1) ^ cfg.queries * 2 ^ (Compile.securityBits - Whir.queryGrindingBits) ≤
      c.n ^ cfg.queries)

/-- The levels' checks, and between consecutive levels the query message with the next batching
and the out-of-domain rows. -/
def chainChecks : ℕ → List Cert → List Whir.Level → Bool
  | κprev, [c], [cfg] => levelChecks κprev c cfg
  | κprev, c :: c' :: rest, cfg :: cfg' :: crest =>
    levelChecks κprev c cfg &&
      decide (((c.thrHi - 1) ^ cfg.queries * 2 ^ 192 + (cfg.queries + 1) * listOf c' *
          c.n ^ cfg.queries) * 2 ^ (Compile.securityBits - Whir.queryGrindingBits) ≤
        c.n ^ cfg.queries * 2 ^ 192) &&
      decide ((listOf c').choose 2 * c.κ * 2 ^ Compile.securityBits ≤ 2 ^ 192) &&
      decide (1 ≤ c.κ) && chainChecks c.κ (c' :: rest) (cfg' :: crest)
  | _, _, _ => false

/-- **The check of a shape.** -/
def shapeOK (μ R : ℕ) : Bool :=
  match Whir.ladder μ R, certsOf μ R with
  | some cfg, c :: rest =>
    chainChecks μ (c :: rest) cfg && decide (c.R = R) &&
      decide (cfg.head?.map (·.fold) = some EndToEnd.laneBits) && decide (listOf c ≤ 2 ^ 12) &&
      decide ((Verifier.maxStackedClaims + 1) * listOf c ≤ 2 ^ 64)
  | _, _ => false

/-- **Every admissible shape passes.** -/
theorem shapeOK_all : ∀ μ < Whir.maxLogStack + 1, ∀ R < 5, Whir.Admissible μ R →
    shapeOK μ R = true := by
  decide +kernel

end

/-!
## The deployed WHIR parameters

Level `i` of a shape is the code `mkCode (certOf μ R i) (foldOf μ R i)` (`codesOf μ R i`). From
`shapeOK μ R = true` (`shapeOK_all`, every admissible shape):

* `deployedBounds`: each level's fold rounds, from its certificate's exact line agreement
  (`Cert.lineExact`), the fold group within `εmsg = 2^-securityBits`;
* `ladderOK_of_chain`: the ladder's groups (`MidOK`, `FinalOK`) within `εmsg`;
* `listMax₀ μ R`, level 0's list bound, at most `2^12`, with the batching row `lambda_row` and
  the candidates' count `card_candidates_le`;
* **`deployedStackedSpec`**: `verifyStackedOpening μ R claims` from `StackedPre` at level 0's
  threshold `thr0Of μ R`, with lead `eBatch J (listMax₀ μ R)`.
-/

section

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.Whir
  LeanVM.Protocol.Whir.Sound LeanVM.Protocol.EndToEnd

/-! ### The error arithmetic -/

/-- `N · 2^-b ≤ 2^-k` from `N · 2^k ≤ 2^b`. -/
theorem natMul_inv_pow_le {N b k : ℕ} (h : N * 2 ^ k ≤ 2 ^ b) :
    (N : ENNReal) * 2⁻¹ ^ b ≤ 2⁻¹ ^ k := by
  rcases le_or_gt k b with hkb | hkb
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hkb
    have h' : 2 ^ k * N ≤ 2 ^ k * 2 ^ m := by rw [← pow_add]; linarith
    have hN : N ≤ 2 ^ m := Nat.le_of_mul_le_mul_left h' (by positivity)
    have h1 : (N : ENNReal) * 2⁻¹ ^ m ≤ 1 :=
      calc (N : ENNReal) * 2⁻¹ ^ m ≤ 2 ^ m * 2⁻¹ ^ m := by gcongr; exact_mod_cast hN
        _ = 1 := by rw [← mul_pow, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_pow]
    calc (N : ENNReal) * 2⁻¹ ^ (k + m) = 2⁻¹ ^ k * ((N : ENNReal) * 2⁻¹ ^ m) := by ring
      _ ≤ 2⁻¹ ^ k * 1 := by gcongr
      _ = _ := mul_one _
  · have hN : N = 0 := by
      by_contra h0
      have h1 := Nat.pow_lt_pow_right (by norm_num : 1 < 2) hkb
      have h2 : 2 ^ k ≤ N * 2 ^ k := Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero h0)
      omega
    simp [hN]

theorem div_card (N : ℕ) : (N : ENNReal) / Fintype.card E = N * 2⁻¹ ^ 192 := by
  rw [card_E, Nat.cast_pow, Nat.cast_ofNat, div_eq_mul_inv, ENNReal.inv_pow]

/-- A count `N` with `N · 2^b ≤ |E|`: `N/|E|` is within `2^-b`. -/
theorem div_card_le_pow {N b : ℕ} (h : N * 2 ^ b ≤ 2 ^ 192) :
    (N : ENNReal) / Fintype.card E ≤ 2⁻¹ ^ b := by
  rw [div_card]
  exact natMul_inv_pow_le h

/-- A count `N` with `N · 2^b ≤ |E|`, `1 ≤ b`: `N/|E|` is below `1`. -/
theorem div_card_lt_one_pow {N b : ℕ} (hb : 1 ≤ b) (h : N * 2 ^ b ≤ 2 ^ 192) :
    (N : ENNReal) / Fintype.card E < 1 := by
  refine lt_of_le_of_lt (div_card_le_pow h) ?_
  exact pow_lt_one₀ (by positivity) (ENNReal.inv_lt_one.mpr (by norm_num)) (by omega)

/-- A count `N` with `N · 2^securityBits ≤ |E|`: `N/|E|` is within `εmsg`. -/
theorem div_card_le {N : ℕ} (h : N * 2 ^ securityBits ≤ 2 ^ 192) :
    (N : ENNReal) / Fintype.card E ≤ εmsg :=
  div_card_le_pow h

/-- A count `N` with `N · 2^securityBits ≤ |E|`: `N/|E|` is below `1`. -/
theorem div_card_lt_one {N : ℕ} (h : N * 2 ^ securityBits ≤ 2 ^ 192) :
    (N : ENNReal) / Fintype.card E < 1 :=
  div_card_lt_one_pow (by decide) h

/-- The tail's escape is within `2^-b` for `b ≤ 191`. -/
theorem eTail_le_pow {b : ℕ} (hb : b ≤ 191) : eTail ≤ 2⁻¹ ^ b := by
  rw [eTail, show (2 : ENNReal) = ((2 : ℕ) : ENNReal) by norm_num]
  refine div_card_le_pow ?_
  calc 2 * 2 ^ b = 2 ^ (b + 1) := by ring
    _ ≤ 2 ^ 192 := Nat.pow_le_pow_right (by norm_num) (by omega)

theorem eTail_le : eTail ≤ εmsg := eTail_le_pow (by decide)

theorem eQuery_eq (P : LevelCode) (t : ℕ) :
    eQuery P t = (((P.A - 1) ^ t : ℕ) : ENNReal) * 2⁻¹ ^ ((P.κ + P.R) * t) := by
  rw [eQuery, Nat.cast_pow (P.A - 1), pow_mul, ← mul_pow, ← ENNReal.inv_pow, ← div_eq_mul_inv]
  norm_cast

/-- The query group within `2^-b` after its grind. -/
theorem eQ_le_pow {P : LevelCode} {t b : ℕ} (hq : Whir.queryGrindingBits ≤ b)
    (h : (P.A - 1) ^ t * 2 ^ (b - Whir.queryGrindingBits) ≤ (2 ^ (P.κ + P.R)) ^ t) :
    (2 : ENNReal)⁻¹ ^ Whir.queryGrindingBits * eQuery P t ≤ 2⁻¹ ^ b := by
  rw [eQuery_eq]
  calc (2 : ENNReal)⁻¹ ^ Whir.queryGrindingBits *
        ((((P.A - 1) ^ t : ℕ) : ENNReal) * 2⁻¹ ^ ((P.κ + P.R) * t)) =
      (((P.A - 1) ^ t : ℕ) : ENNReal) * 2⁻¹ ^ (Whir.queryGrindingBits + (P.κ + P.R) * t) := by
        rw [pow_add]; ring
    _ ≤ _ := natMul_inv_pow_le (by
      rw [pow_add, pow_mul]
      calc (P.A - 1) ^ t * 2 ^ b =
            (P.A - 1) ^ t * 2 ^ (b - Whir.queryGrindingBits) *
              2 ^ Whir.queryGrindingBits := by
            rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hq]
        _ ≤ (2 ^ (P.κ + P.R)) ^ t * 2 ^ Whir.queryGrindingBits := Nat.mul_le_mul_right _ h
        _ = _ := by ring)

/-- The query group within `2^-securityBits` after its grind. -/
theorem eQ_le {P : LevelCode} {t : ℕ}
    (h : (P.A - 1) ^ t * 2 ^ (securityBits - Whir.queryGrindingBits) ≤ (2 ^ (P.κ + P.R)) ^ t) :
    (2 : ENNReal)⁻¹ ^ Whir.queryGrindingBits * eQuery P t ≤ εmsg :=
  eQ_le_pow (by decide) h

theorem eQuery_lt_one_pow {P : LevelCode} {t b : ℕ} (hq : Whir.queryGrindingBits < b)
    (h : (P.A - 1) ^ t * 2 ^ (b - Whir.queryGrindingBits) ≤ (2 ^ (P.κ + P.R)) ^ t) :
    eQuery P t < 1 := by
  rw [eQuery_eq]
  refine lt_of_le_of_lt (natMul_inv_pow_le (k := 1) ?_)
    (by rw [pow_one, ENNReal.inv_lt_one]; norm_num)
  rw [pow_mul]
  calc (P.A - 1) ^ t * 2 ^ 1 ≤ (P.A - 1) ^ t * 2 ^ (b - Whir.queryGrindingBits) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega))
    _ ≤ _ := h

theorem eQuery_lt_one {P : LevelCode} {t : ℕ}
    (h : (P.A - 1) ^ t * 2 ^ (securityBits - Whir.queryGrindingBits) ≤ (2 ^ (P.κ + P.R)) ^ t) :
    eQuery P t < 1 :=
  eQuery_lt_one_pow (by decide) h

/-- The out-of-domain point's escape is `C(L', 2) κ / |E|`. -/
theorem eOod_eq {P P' : LevelCode} (hκ : 1 ≤ P.κ) :
    eOod P P' = ((P'.listMax.choose 2 * P.κ : ℕ) : ENNReal) / Fintype.card E := by
  obtain ⟨m, hm⟩ : ∃ m, P.κ = m + 1 := ⟨P.κ - 1, by omega⟩
  have hq1 : (Fintype.card E : ENNReal)⁻¹ * Fintype.card E = 1 :=
    ENNReal.inv_mul_cancel (by simp [Fintype.card_ne_zero]) (by simp)
  rw [eOod, hm, Nat.add_sub_cancel, ENNReal.div_eq_inv_mul, Nat.cast_mul, Nat.cast_mul,
    Nat.cast_mul, Nat.cast_pow]
  generalize (Fintype.card E : ENNReal) = q at hq1 ⊢
  generalize ((P'.listMax.choose 2 : ℕ) : ENNReal) = C
  generalize ((m + 1 : ℕ) : ENNReal) = k
  calc q⁻¹ ^ (m + 1) * (C * (k * q ^ m)) = q⁻¹ * (C * k) * (q⁻¹ * q) ^ m := by ring
    _ = q⁻¹ * (C * k) := by rw [hq1, one_pow, mul_one]

/-- A non-final level's query message and the next level's batching `λ`, within `2^-bits` after
its query grind. -/
theorem eQL_le_pow {P P' : LevelCode} {t bits : ℕ} (hq : Whir.queryGrindingBits ≤ bits)
    (h : ((P.A - 1) ^ t * 2 ^ 192 + (t + 1) * P'.listMax * (2 ^ (P.κ + P.R)) ^ t) *
      2 ^ (bits - Whir.queryGrindingBits) ≤ (2 ^ (P.κ + P.R)) ^ t * 2 ^ 192) :
    (2 : ENNReal)⁻¹ ^ Whir.queryGrindingBits * (eQuery P t + eLam P' t) ≤ 2⁻¹ ^ bits := by
  rw [eQuery_eq, eLam, div_card]
  rw [← pow_mul] at h
  generalize ha : (P.A - 1) ^ t = a at h ⊢
  generalize hb : (t + 1) * P'.listMax = b at h ⊢
  generalize hK : (P.κ + P.R) * t = K at h ⊢
  have hinv (m : ℕ) : (2 : ENNReal) ^ m * 2⁻¹ ^ m = 1 := by
    rw [← mul_pow, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_pow]
  have hsum : (a : ENNReal) * 2⁻¹ ^ K + (b : ENNReal) * 2⁻¹ ^ 192 =
      ((a * 2 ^ 192 + b * 2 ^ K : ℕ) : ENNReal) * 2⁻¹ ^ (K + 192) := by
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
    calc (a : ENNReal) * 2⁻¹ ^ K + (b : ENNReal) * 2⁻¹ ^ 192 =
        (a : ENNReal) * 2⁻¹ ^ K * (2 ^ 192 * 2⁻¹ ^ 192) + (b : ENNReal) * 2⁻¹ ^ 192 *
          (2 ^ K * 2⁻¹ ^ K) := by rw [hinv, hinv, mul_one, mul_one]
      _ = _ := by ring
  rw [hsum]
  calc (2 : ENNReal)⁻¹ ^ Whir.queryGrindingBits *
        (((a * 2 ^ 192 + b * 2 ^ K : ℕ) : ENNReal) * 2⁻¹ ^ (K + 192)) =
      ((a * 2 ^ 192 + b * 2 ^ K : ℕ) : ENNReal) *
        2⁻¹ ^ (Whir.queryGrindingBits + (K + 192)) := by
        rw [pow_add (2⁻¹ : ENNReal) Whir.queryGrindingBits]; ring
    _ ≤ _ := natMul_inv_pow_le (by
      calc (a * 2 ^ 192 + b * 2 ^ K) * 2 ^ bits =
            (a * 2 ^ 192 + b * 2 ^ K) * 2 ^ (bits - Whir.queryGrindingBits) *
              2 ^ Whir.queryGrindingBits := by
            rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hq]
        _ ≤ 2 ^ K * 2 ^ 192 * 2 ^ Whir.queryGrindingBits := Nat.mul_le_mul_right _ h
        _ = 2 ^ (Whir.queryGrindingBits + (K + 192)) := by
          rw [Nat.add_comm Whir.queryGrindingBits, pow_add, pow_add])

/-- A non-final level's query message, its positions and the next level's batching `λ`, within
`2^-securityBits` after its grind of `q` bits. -/
theorem eQL_le {P P' : LevelCode} {t : ℕ}
    (h : ((P.A - 1) ^ t * 2 ^ 192 + (t + 1) * P'.listMax * (2 ^ (P.κ + P.R)) ^ t) *
      2 ^ (securityBits - Whir.queryGrindingBits) ≤ (2 ^ (P.κ + P.R)) ^ t * 2 ^ 192) :
    (2 : ENNReal)⁻¹ ^ Whir.queryGrindingBits * (eQuery P t + eLam P' t) ≤ εmsg :=
  eQL_le_pow (by decide) h

/-! ### The codes -/

/-- A level's code from its certificate and its folds: threshold `thrHi`. -/
def mkCode (c : Cert) (ℓ : ℕ) : LevelCode :=
  if h : c.κ + c.R ≤ 64 ∧ 1 ≤ c.R then ⟨c.κ, c.R, ℓ, c.thrHi, h.1, h.2⟩
  else ⟨0, 1, ℓ, 1, by omega, le_rfl⟩

theorem mkCode_eq {c : Cert} {ℓ : ℕ} (h : c.κ + c.R ≤ 64 ∧ 1 ≤ c.R) :
    mkCode c ℓ = ⟨c.κ, c.R, ℓ, c.thrHi, h.1, h.2⟩ := by
  rw [mkCode]
  split_ifs
  rfl

/-- The codes of a shape's levels. -/
def codesOf (μ R : ℕ) (i : ℕ) : LevelCode := mkCode (certOf μ R i) (foldOf μ R i)

/-- Level 0's threshold of a shape. -/
def thr0Of (μ R : ℕ) : ℕ := (codesOf μ R 0).A

/-- Level 0's list bound. -/
def listMax₀ (μ R : ℕ) : ℕ := (codesOf μ R 0).listMax

theorem codesOf_fold (μ R i : ℕ) : (codesOf μ R i).ℓ = foldOf μ R i := by
  unfold codesOf mkCode
  split_ifs <;> rfl

/-- A checked level's code reads its certificate. -/
theorem code_facts {c : Cert} {ℓ : ℕ} (h : c.κ + c.R ≤ 64 ∧ 1 ≤ c.R) :
    (mkCode c ℓ).κ = c.κ ∧ (mkCode c ℓ).R = c.R ∧ (mkCode c ℓ).A = c.thrHi ∧
      (mkCode c ℓ).n = c.n ∧ (mkCode c ℓ).deg = c.D ∧ (mkCode c ℓ).listMax = listOf c := by
  rw [mkCode_eq h]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ### The levels -/

/-- What `levelChecks` checks of a level. -/
structure LevelFacts (κprev : ℕ) (c : Cert) (cfg : Whir.Level) : Prop where
  ok : c.OK
  hκ : c.κ + cfg.fold = κprev
  hrate : cfg.logInvRate = c.R
  h64 : c.κ + c.R ≤ 64
  hfold : 1 ≤ cfg.fold
  hgap : c.n * c.D < c.thrHi * c.thrHi
  hF : (2 * listOf c + 2 ^ (cfg.fold - 1) * c.excHi) * 2 ^ securityBits ≤ 2 ^ 192
  hq : (c.thrHi - 1) ^ cfg.queries * 2 ^ (securityBits - Whir.queryGrindingBits) ≤
    c.n ^ cfg.queries

theorem levelFacts_of {κprev : ℕ} {c : Cert} {cfg : Whir.Level}
    (h : levelChecks κprev c cfg = true) : LevelFacts κprev c cfg := by
  simp only [levelChecks, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩

theorem LevelFacts.hR {κprev : ℕ} {c : Cert} {cfg : Whir.Level} (F : LevelFacts κprev c cfg) :
    c.κ + c.R ≤ 64 ∧ 1 ≤ c.R := ⟨F.h64, F.ok.hR⟩

/-- The fold rounds of a checked level. -/
noncomputable def roundBoundsMk {κprev : ℕ} {c : Cert} {cfg : Whir.Level}
    (F : LevelFacts κprev c cfg) : RoundBounds (mkCode c cfg.fold) εmsg := by
  rw [mkCode_eq F.hR]
  exact
    { mca := c.excHi
      hline := fun _ ↦ c.lineExact F.ok _
      gap := fun _ ↦ F.hgap
      eF := fun _ ↦ div_card_le F.hF
      eF1 := fun _ ↦ div_card_lt_one F.hF }

/-- A level with no fold round has no fold round to bound. -/
noncomputable def roundBoundsZero (P : LevelCode) (h : P.ℓ = 0) (εmax : ENNReal) :
    RoundBounds P εmax where
  mca := 0
  hline h1 := absurd h1 (by omega)
  gap h1 := absurd h1 (by omega)
  eF h1 := absurd h1 (by omega)
  eF1 h1 := absurd h1 (by omega)

theorem finalOK_of {κprev : ℕ} {c : Cert} {cfg : Whir.Level} (F : LevelFacts κprev c cfg) :
    FinalOK (mkCode c cfg.fold) cfg.queries εmsg := by
  rw [mkCode_eq F.hR]
  exact { hA := Nat.one_le_of_lt (Cert.D_lt_thrHi F.ok), eQ := eQ_le F.hq,
          eQ1 := eQuery_lt_one F.hq, eT := eTail_le }

theorem midOK_of {κprev : ℕ} {c c' : Cert} {cfg cfg' : Whir.Level} (F : LevelFacts κprev c cfg)
    (F' : LevelFacts c.κ c' cfg')
    (hl : ((c.thrHi - 1) ^ cfg.queries * 2 ^ 192 + (cfg.queries + 1) * listOf c' *
        c.n ^ cfg.queries) * 2 ^ (securityBits - Whir.queryGrindingBits) ≤
      c.n ^ cfg.queries * 2 ^ 192)
    (ho : (listOf c').choose 2 * c.κ * 2 ^ securityBits ≤ 2 ^ 192) (h1 : 1 ≤ c.κ) :
    MidOK (mkCode c cfg.fold) (mkCode c' cfg'.fold) cfg.queries εmsg := by
  have ho' : (2 : ENNReal)⁻¹ ^ 0 * eOod (mkCode c cfg.fold) (mkCode c' cfg'.fold) ≤ εmsg := by
    rw [pow_zero, one_mul, eOod_eq (by rw [mkCode_eq F.hR]; exact h1),
      (code_facts F.hR).1, (code_facts F'.hR).2.2.2.2.2]
    exact div_card_le ho
  rw [mkCode_eq F.hR, mkCode_eq F'.hR] at *
  refine { hκ := ?_, hℓ := F.hfold, hA := Nat.one_le_of_lt (Cert.D_lt_thrHi F.ok),
           gap := F'.hgap, eO := by simpa using ho', eO1 := lt_of_le_of_lt (by simpa using ho') ?_,
           eQ := eQL_le hl, eQ1 := eQuery_lt_one F.hq }
  · have := F'.hκ; dsimp only; omega
  · rw [εmsg]
    exact pow_lt_one₀ (by positivity) (ENNReal.inv_lt_one.mpr (by norm_num)) (by decide)

theorem levelChecks_of_chain {κp : ℕ} {c : Cert} {rest : List Cert} {cfg : Whir.Level}
    {crest : List Whir.Level} (h : chainChecks κp (c :: rest) (cfg :: crest) = true) :
    levelChecks κp c cfg = true := by
  match rest, crest, h with
  | [], [], h => exact h
  | [], _ :: _, h => simp [chainChecks] at h
  | _ :: _, [], h => simp [chainChecks] at h
  | _ :: _, _ :: _, h =>
    simp only [chainChecks, Bool.and_eq_true] at h
    exact h.1.1.1.1

/-- **The ladder's groups** from the chain's checks. -/
theorem ladderOK_of_chain (codes : ℕ → LevelCode) :
    ∀ (cs : List Cert) (cfg : List Whir.Level) (κp i : ℕ), chainChecks κp cs cfg = true →
      (∀ j (hj : j < cs.length) (hj' : j < cfg.length),
        codes (i + j) = mkCode cs[j] cfg[j].fold) → LadderOK codes εmsg i cfg
  | [], _, _, _, h, _ => by simp [chainChecks] at h
  | [_], [], _, _, h, _ => by simp [chainChecks] at h
  | [_], _ :: _ :: _, _, _, h, _ => by simp [chainChecks] at h
  | _ :: _ :: _, [], _, _, h, _ => by simp [chainChecks] at h
  | _ :: _ :: _, [_], _, _, h, _ => by simp [chainChecks] at h
  | [c], [cfg], κp, i, h, hc => by
    have F := levelFacts_of (κprev := κp) (c := c) (cfg := cfg) h
    have h0 : codes i = mkCode c cfg.fold := hc 0 (by simp) (by simp)
    rw [LadderOK, h0]
    refine ⟨codesOf_fold', ?_, finalOK_of F⟩
    rw [(code_facts F.hR).2.1]
    exact F.hrate
  | c :: c' :: rest, cfg :: cfg' :: crest, κp, i, h, hc => by
    have h' := h
    simp only [chainChecks, Bool.and_eq_true, decide_eq_true_eq] at h'
    obtain ⟨⟨⟨⟨h1, hl⟩, ho⟩, hκ1⟩, hrest⟩ := h'
    have F := levelFacts_of h1
    have F' := levelFacts_of (levelChecks_of_chain hrest)
    have h0 : codes i = mkCode c cfg.fold := hc 0 (by simp) (by simp)
    have h1' : codes (i + 1) = mkCode c' cfg'.fold := hc 1 (by simp) (by simp)
    rw [LadderOK, h0, h1']
    refine ⟨codesOf_fold', by rw [(code_facts F.hR).2.1]; exact F.hrate,
      midOK_of F F' hl ho hκ1, ?_⟩
    exact ladderOK_of_chain codes (c' :: rest) (cfg' :: crest) c.κ (i + 1) hrest fun j hj hj' ↦ by
      rw [show i + 1 + j = i + (j + 1) by omega]
      exact hc (j + 1) (by simp only [List.length_cons] at hj ⊢; omega)
        (by simp only [List.length_cons] at hj' ⊢; omega)
where
  codesOf_fold' {c : Cert} {ℓ : ℕ} : ℓ = (mkCode c ℓ).ℓ := by
    unfold mkCode
    split_ifs <;> rfl

/-- Every level of a passing chain passes its own checks. -/
theorem chain_levelFacts : ∀ (cs : List Cert) (cfg : List Whir.Level) (κp : ℕ),
    chainChecks κp cs cfg = true → cs.length = cfg.length ∧
      ∀ j (hj : j < cs.length) (hj' : j < cfg.length), ∃ κprev, LevelFacts κprev cs[j] cfg[j]
  | [], _, _, h => by simp [chainChecks] at h
  | [_], [], _, h => by simp [chainChecks] at h
  | [_], _ :: _ :: _, _, h => by simp [chainChecks] at h
  | _ :: _ :: _, [], _, h => by simp [chainChecks] at h
  | _ :: _ :: _, [_], _, h => by simp [chainChecks] at h
  | [c], [cfg], κp, h => ⟨rfl, fun j hj _ ↦ by
      obtain rfl : j = 0 := by simpa using hj
      exact ⟨κp, levelFacts_of h⟩⟩
  | c :: c' :: rest, cfg :: cfg' :: crest, κp, h => by
    have h' := h
    simp only [chainChecks, Bool.and_eq_true, decide_eq_true_eq] at h'
    obtain ⟨⟨⟨⟨h1, -⟩, -⟩, -⟩, hrest⟩ := h'
    obtain ⟨hlen, ih⟩ := chain_levelFacts (c' :: rest) (cfg' :: crest) c.κ hrest
    refine ⟨by simp only [List.length_cons] at hlen ⊢; omega, fun j hj hj' ↦ ?_⟩
    rcases j with _ | j
    · exact ⟨κp, levelFacts_of h1⟩
    · exact ih j (by simp only [List.length_cons] at hj ⊢; omega)
        (by simp only [List.length_cons] at hj' ⊢; omega)

/-! ### The shapes -/

/-- What `shapeOK` checks. -/
theorem shapeOK_facts {μ R : ℕ} (hok : shapeOK μ R = true) :
    ∃ cfg c rest, Whir.ladder μ R = some cfg ∧ certsOf μ R = c :: rest ∧
      chainChecks μ (c :: rest) cfg = true ∧ c.R = R ∧
      cfg.head?.map (·.fold) = some laneBits ∧ listOf c ≤ 2 ^ 12 ∧
      (maxStackedClaims + 1) * listOf c ≤ 2 ^ 64 := by
  unfold shapeOK at hok
  rcases hc : Whir.ladder μ R with _ | cfg <;> rcases hl : certsOf μ R with _ | ⟨c, rest⟩ <;>
    rw [hc, hl] at hok <;> simp only [Bool.false_eq_true] at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hok
  exact ⟨cfg, c, rest, rfl, rfl, h1, h2, h3, h4, h5⟩

theorem shapeOK_of_admissible {μ R : ℕ} (h : Whir.Admissible μ R) : shapeOK μ R = true :=
  shapeOK_all μ (Nat.lt_succ_of_le h.2.1) R (Nat.lt_succ_of_le h.2.2.2) h

/-- A level of the ladder reads its certificate and its ladder level. -/
theorem codesOf_eq {μ R : ℕ} {cfg : List Whir.Level} (hc : Whir.ladder μ R = some cfg) (i : ℕ)
    (hi : i < (certsOf μ R).length) (hi' : i < cfg.length) :
    codesOf μ R i = mkCode (certsOf μ R)[i] cfg[i].fold := by
  simp [codesOf, certOf, foldOf, hc, List.getElem?_eq_getElem hi, List.getElem?_map,
    List.getElem?_eq_getElem hi']

/-- Off the ladder, a level has no fold. -/
theorem foldOf_eq_zero {μ R : ℕ} {cfg : List Whir.Level} (hc : Whir.ladder μ R = some cfg) {i : ℕ}
    (hi : cfg.length ≤ i) : foldOf μ R i = 0 := by
  simp [foldOf, hc, List.getElem?_eq_none hi]

/-- The chain of a passing shape, on its certificates. -/
theorem shape_chain {μ R : ℕ} (hok : shapeOK μ R = true) :
    ∃ cfg, Whir.ladder μ R = some cfg ∧ chainChecks μ (certsOf μ R) cfg = true := by
  obtain ⟨cfg, c, rest, hc, hl, hch, -⟩ := shapeOK_facts hok
  exact ⟨cfg, hc, by rw [hl]; exact hch⟩

/-- Each code's fold rounds. -/
noncomputable def deployedBounds {μ R : ℕ} (hok : shapeOK μ R = true) (j : ℕ) :
    RoundBounds (codesOf μ R j) εmsg :=
  if hj : j < (certsOf μ R).length ∧ j < ((Whir.ladder μ R).getD []).length then
    have F := facts hj
    (codesOf_at hj) ▸ roundBoundsMk F.choose_spec
  else roundBoundsZero _ (by
    rw [codesOf_fold]
    obtain ⟨cfg, hc, hch⟩ := shape_chain hok
    have hlen := (chain_levelFacts _ cfg μ hch).1
    simp only [hc, Option.getD_some, not_and_or, not_lt] at hj
    exact foldOf_eq_zero hc (by rcases hj with hj | hj <;> omega)) εmsg
where
  facts {j : ℕ} (hj : j < (certsOf μ R).length ∧ j < ((Whir.ladder μ R).getD []).length) :
      ∃ κprev, LevelFacts κprev (certsOf μ R)[j] ((Whir.ladder μ R).getD [])[j] := by
    obtain ⟨cfg, hc, hch⟩ := shape_chain hok
    have hj2 : j < cfg.length := by simpa [hc] using hj.2
    have := (chain_levelFacts _ cfg μ hch).2 j hj.1 hj2
    simpa [hc] using this
  codesOf_at {j : ℕ} (hj : j < (certsOf μ R).length ∧ j < ((Whir.ladder μ R).getD []).length) :
      mkCode (certsOf μ R)[j] ((Whir.ladder μ R).getD [])[j].fold = codesOf μ R j := by
    obtain ⟨cfg, -, -, hc, -⟩ := shapeOK_facts hok
    have hj2 := hj.2
    simp only [hc, Option.getD_some] at hj2 ⊢
    exact (codesOf_eq hc j hj.1 hj2).symm

/-- **Every level that folds has its threshold above its degree**, at every admissible shape: a
round's pre-image tuple is unique on its agreement set. -/
theorem codesOf_deg_lt {μ R : ℕ} (h : Whir.Admissible μ R) (i : ℕ) (h1 : 1 ≤ (codesOf μ R i).ℓ) :
    (codesOf μ R i).deg < (codesOf μ R i).A := by
  obtain ⟨cfg, hc, hch⟩ := shape_chain (shapeOK_of_admissible h)
  obtain ⟨hlen, hF⟩ := chain_levelFacts _ cfg μ hch
  rw [codesOf_fold] at h1
  have hi' : i < cfg.length := by
    by_contra hi
    rw [foldOf_eq_zero hc (by omega)] at h1
    omega
  have hi : i < (certsOf μ R).length := by omega
  obtain ⟨_, F⟩ := hF i hi hi'
  rw [codesOf_eq hc i hi hi', (code_facts F.hR).2.2.2.2.1, (code_facts F.hR).2.2.1]
  exact Cert.D_lt_thrHi F.ok

/-- Level 0 of an admissible shape. -/
structure Level0Facts (μ R : ℕ) (level : Whir.Level) (rest : List Whir.Level) : Prop where
  hc : Whir.ladder μ R = some (level :: rest)
  hℓ : level.fold = laneBits
  hμ : laneBits ≤ μ
  hκ₀ : (codesOf μ R 0).κ = μ - laneBits
  hR₀ : (codesOf μ R 0).R = R
  hthr : (codesOf μ R 0).deg < (codesOf μ R 0).A
  h64 : μ - laneBits + R ≤ 64
  hgap : 2 ^ (μ - laneBits + R) * (2 ^ (μ - laneBits) - 1) < thr0Of μ R * thr0Of μ R
  hL : listMax₀ μ R = jl (2 ^ (μ - laneBits + R)) (thr0Of μ R) (2 ^ (μ - laneBits) - 1)
  hL12 : listMax₀ μ R ≤ 2 ^ 12
  hlam : (maxStackedClaims + 1) * listMax₀ μ R ≤ 2 ^ 64
  hA : LadderOK (codesOf μ R) εmsg 0 (level :: rest)

theorem level0Facts {μ R : ℕ} (hok : shapeOK μ R = true) :
    ∃ level rest, Level0Facts μ R level rest := by
  obtain ⟨cfg, c, rest, hc, hl, hch, hR, hf, hL, hlam⟩ := shapeOK_facts hok
  obtain ⟨level, crest, rfl⟩ : ∃ level crest, cfg = level :: crest := by
    rcases cfg with _ | ⟨level, crest⟩
    · rcases rest <;> simp [chainChecks] at hch
    · exact ⟨level, crest, rfl⟩
  have F := levelFacts_of (levelChecks_of_chain hch)
  have hℓ : level.fold = laneBits := by simpa using hf
  have h0 : codesOf μ R 0 = mkCode c level.fold := by
    rw [codesOf_eq hc 0 (by simp [hl]) (by simp)]
    simp [hl]
  have hκ : c.κ = μ - laneBits := by have := F.hκ; omega
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := code_facts (ℓ := level.fold) F.hR
  have hthr0 : thr0Of μ R = c.thrHi := by rw [thr0Of, h0, e3]
  have hL0 : listMax₀ μ R = listOf c := by rw [listMax₀, h0, e6]
  refine ⟨level, crest, ⟨hc, hℓ, by have := F.hκ; omega, by rw [h0, e1, hκ], by rw [h0, e2, hR],
    by rw [h0, e5, e3]; exact Cert.D_lt_thrHi F.ok, by have := F.h64; omega, ?_, ?_,
    hL0 ▸ hL, hL0 ▸ hlam, ladderOK_of_chain _ (c :: rest) _ μ 0 hch fun j hj hj' ↦ by
      rw [Nat.zero_add, codesOf_eq hc j (by rw [hl]; exact hj) hj']
      simp [hl]⟩⟩
  · rw [hthr0, ← hκ, ← hR]
    exact F.hgap
  · rw [hL0, hthr0, ← hκ, ← hR]
    rfl

/-! ### Level 0's list -/

/-- The stacked opening's batching row with the ring's map: `(maxStackedClaims + 1)·L₀ ≤ 2^64`. -/
theorem lambda_row {μ R : ℕ} (h : Whir.Admissible μ R) :
    (maxStackedClaims + 1) * listMax₀ μ R ≤ 2 ^ 64 := by
  obtain ⟨_, _, F⟩ := level0Facts (shapeOK_of_admissible h)
  exact F.hlam

/-- Level 0's list is at most `2^12`. -/
theorem listMax₀_le {μ R : ℕ} (h : Whir.Admissible μ R) : listMax₀ μ R ≤ 2 ^ 12 := by
  obtain ⟨_, _, F⟩ := level0Facts (shapeOK_of_admissible h)
  exact F.hL12

/-- **The candidates at level 0's threshold** are finite, at most `listMax₀`. -/
theorem candidates_facts {μ R : ℕ} (h : Whir.Admissible μ R) (W : Word) :
    (Candidates μ R (thr0Of μ R) W).Finite ∧
      (Candidates μ R (thr0Of μ R) W).ncard ≤ listMax₀ μ R := by
  obtain ⟨_, _, F⟩ := level0Facts (shapeOK_of_admissible h)
  have hc := candidates_ncard_le (A := thr0Of μ R) F.hμ F.h64 [(0, 0, W)]
  refine ⟨hc.1, hc.2.trans ?_⟩
  rw [F.hL]
  exact card_tlist_le_jl _ _ _ _ F.hgap

/-- **A good trace ends on a good candidate** at the deployed parameters. -/
theorem traceGood_cands {μ R : ℕ} (h : Whir.Admissible μ R) (Bad : Column μ → Prop)
    (tr : WhirTrace) (cs : List (ℕ × ℕ × Word))
    (hg : traceGood (codesOf μ R) 0 (lvl0Pred μ Bad) tr cs) :
    ∃ q ∈ Candidates μ R (thr0Of μ R) (wordOf cs 0), ¬ Bad q := by
  obtain ⟨level, rest, F⟩ := level0Facts (shapeOK_of_admissible h)
  exact exists_good_candidate (codesOf μ R) F.hμ F.hκ₀ F.hR₀ (by rw [← F.hA.head.1, F.hℓ])
    F.hthr Bad tr cs hg

/-! ### The stacked opening -/

/-- **The deployed stacked opening's specification**: from `StackedPre` at level 0's threshold,
every group within `εmsg = 2^-securityBits`, the batching challenge with lead
`(J − 1)·L₀/|E|`. -/
noncomputable def deployedStackedSpec {μ R : ℕ} (h : Whir.Admissible μ R)
    (claims : List StackClaim) (hcl : ∀ c ∈ claims, IsMultiaffine μ c.1) (Bad : Column μ → Prop) :
    Spec (verifyStackedOpeningG μ R claims)
      (fun h ↦ StackedPre μ R (thr0Of μ R) claims Bad (commits h))
      (fun tr h ↦ traceGood (codesOf μ R) 0 (lvl0Pred μ Bad) tr (commits h)) εmsg
      (eBatch claims.length (listMax₀ μ R)) 0 :=
  match hc : Whir.ladder μ R with
  | some (level :: rest) =>
    have F : Level0Facts μ R level rest := by
      obtain ⟨level', rest', F⟩ := level0Facts (shapeOK_of_admissible h)
      have heq := F.hc
      rw [hc, Option.some.injEq, List.cons.injEq] at heq
      obtain ⟨rfl, rfl⟩ := heq
      exact F
    stackedSpec claims hcl F.hc F.hℓ F.hμ F.hκ₀ F.hR₀ F.hthr
      (deployedBounds (shapeOK_of_admissible h)) F.hA (listMax₀ μ R)
      (fun W ↦ (candidates_facts h W).1) (fun W ↦ (candidates_facts h W).2) Bad
  | some [] => False.elim (by
      obtain ⟨level', rest', F⟩ := level0Facts (shapeOK_of_admissible h)
      have h' := F.hc
      rw [hc] at h'
      simp at h')
  | none => False.elim (by
      obtain ⟨level', rest', F⟩ := level0Facts (shapeOK_of_admissible h)
      have h' := F.hc
      rw [hc] at h'
      simp at h')

end

end

end LeanVM.Protocol.Whir.Params
