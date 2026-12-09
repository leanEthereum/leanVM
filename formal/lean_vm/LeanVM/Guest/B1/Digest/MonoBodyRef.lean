/-
  LeanVM.Guest.B1.Digest.MonoBodyRef

  `child_claim_list_mono`'s reference function and its meaning.
-/

module

public import LeanVM.Guest.B1.Digest.MonoLoop
public import LeanVM.Guest.B1.Digest.MonoLast
import Mathlib.Data.List.GetD

/-!
# `child_claim_list_mono(entries, region, base, limit_g, bigs, groups, rest)`, from its source

`mbRef` is `child_claim_list_mono` of `guests/lean_ethereum.py` read line by line
(`LeanVM.Guest.Ref.Lang`). Its record chain `chain` is a heap buffer (a hint); `mid = chain · bigs^5`
and `last = mid · groups^5` (`MONO_REC = 5`). With `bigs ≠ 1`, the first big frame walks
`CLAIM_BIG` claims from the slot `region` and the entry `entries` into the record `chain` and hashes
them fresh (`mbFrame`, `WalkFrameM`), then the big frames' loop from `g`, the groups' loop from `1`
on `mid`, and the last claims (`child_claim_list_mono_last__L{k}_L0`) from `last`'s slot and entry.
With `bigs = 1` and `groups ≠ 1` the first group frame, the groups' loop from `g` on `chain`, and the
last claims from `last`. With both `1`, the last claims fresh from `region` and `entries`
(`__L{k}_L1`). Last, `bigs` and `groups` are read through (`assert_gpow`). `mbRef_sem` is its meaning
`MonoBodyM`.
-/

namespace LeanVM.Guest.B1.Digest

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref
open LeanVM.Protocol.Verifier (gen)

@[expose] public section

/-- The names of `child_claim_list_mono`. Branch `br` of a first frame: `0` the group, `1` the big;
of a dispatch's results: `0` fresh, `1` after the first group, `2` after the big frames. -/
inductive MbName where
  | e | reg | base | lim | b | g | r | chain | tb | tg | d0 | d1
  /-- `last`'s slot and entry read in dispatch branch `br`. -/
  | lc (br : ℕ) | le (br : ℕ)
  | res (br j : ℕ)
  | gap (br j : ℕ) | gt (br j : ℕ) | cell (br i : ℕ) | run (br j : ℕ) | out (br j : ℕ)
  deriving DecidableEq

instance : Coded MbName where
  code
    | .e => 0
    | .reg => 1
    | .base => 2
    | .lim => 3
    | .b => 4
    | .g => 5
    | .r => 6
    | .chain => 7
    | .lc br => 8 + 64 * br
    | .le br => 9 + 64 * br
    | .tb => 10
    | .tg => 11
    | .d0 => 12
    | .d1 => 13
    | .res br j => 64 * j + 16 + br
    | .gap br j => 64 * j + 20 + br
    | .gt br j => 64 * j + 24 + br
    | .cell br i => 64 * i + 28 + br
    | .run br j => 64 * j + 32 + br
    | .out br j => 64 * j + 36 + br

/-- `mid = chain · bigs^MONO_REC`. -/
def mbMid : Tm MbName := .mul (.v .chain) ((Tm.v .b).powC monoRec)

/-- `last = mid · groups^MONO_REC`. -/
def mbLast : Tm MbName := .mul mbMid ((Tm.v .g).powC monoRec)

/-- The first frame's coverage slot after `j` claims. -/
def mbCov (br : ℕ) : ℕ → Tm MbName
  | 0 => .v .reg
  | j + 1 => .mul (mbCov br j) (.v (.gap br j))

/-- The first frame's table entry after `j` claims. -/
def mbEnt (br : ℕ) : ℕ → Tm MbName
  | 0 => .v .e
  | j + 1 => .mul (mbEnt br j) (.mul (.v (.gap br j)) (.v (.gap br j)))

/-- Claim `j` of the first frame. -/
def mbClaim (br j : ℕ) : List (Cmd MbName) :=
  [.load (.v (.gt br j)) (.v (.gap br j)) 0, .load (.v .base) (mbCov br (j + 1)) j] ++
    (List.range claimCells).map fun c =>
      .load (.v (.cell br (claimCells * j + c))) (mbEnt br (j + 1)) (claimCells * j + c)

/-- The first frame's `n` claim cells. -/
def mbMsg (br n : ℕ) : List (Tm MbName) := (List.range n).map fun i => .v (.cell br i)

/-- **The first frame** (`mono_frame(region, entries, base, blk, G, chain · g^5, chain, 1)`): the
walk from `region` and `entries`, the next record's slot and entry, the fresh hash and its token. -/
def mbFrame (br G nb : ℕ) (cG cE : E) : List (Cmd MbName) :=
  unroll 0 G (mbClaim br) ++
    [.load (.mul (mbCov br G) (.const cG)) (.v .chain) (monoRec + keccakState),
      .load (.mul (mbEnt br G) (.const cE)) (.v .chain) (monoRec + keccakState + 1)] ++
    chainC none (fun j => .v (.run br j)) (mbMsg br (claimCells * G)) nb false
      [.v (.out br 0), .v (.out br 1), .v (.out br 2)] ++
    [.load (.v (.out br 2)) (.v .chain) (monoRec + fsToken)]

/-- The last claims' arguments in dispatch `br`: fresh from `region` and `entries`, else from `last`'s
slot and entry. -/
def mbArgs (br f : ℕ) : List (Tm MbName) :=
  if f = 1 then [mbLast, .v .reg, .v .e, .v .reg, .v .base, .v .lim]
  else [mbLast, .v (.lc br), .v (.le br), .v .reg, .v .base, .v .lim]

/-- Arm `k` of dispatch `br`: the call of `child_claim_list_mono_last__L{k}_L{f}`. -/
def mbArm (br f k : ℕ) : List (Cmd MbName) :=
  [.call (mlNames.getD (17 * f + k) 0) (MonoLastM k f) (mbArgs br f) [.v (.res br 0), .v (.res br 1)]]

/-- Dispatch `br` on `rest`, its digest returned. -/
def mbDisp (br f : ℕ) : List (Cmd MbName) :=
  [.match_ (.v .r) ((List.range claimGroup).map (mbArm br f)), .eq (.v .d0) (.v (.res br 0)),
    .eq (.v .d1) (.v (.res br 1))]

/-- `last`'s slot and entry, in dispatch branch `br`. -/
def mbLasts (br : ℕ) : List (Cmd MbName) :=
  [.load (.v (.lc br)) mbLast keccakState, .load (.v (.le br)) mbLast (keccakState + 1)]

/-- `1`, `g`. -/
def mbOne : Tm MbName := .const (word 1 0)
/-- See `mbOne`. -/
def mbGen : Tm MbName := .const (word 2 0)

/-- **`child_claim_list_mono(entries, region, base, limit_g, bigs, groups, rest)`.** -/
def mbRef : Func MbName where
  params := [.e, .reg, .base, .lim, .b, .g, .r]
  body := [.ifNz (.add (.v .b) mbOne)
      [.ifNz (.add (.v .g) mbOne) (mbDisp 0 1)
        (mbFrame 0 claimGroup 4 cGroup eGroup ++
          [.ifNz (.add mbGen (.v .g)) [] [.call fn_idx% «child_claim_list_mono_loop0»
            (fun rd => coreProgram.Rel rd fn_idx% «child_claim_list_mono_loop0») [mbGen, .v .g, .v .chain, .v .base] []]] ++
          mbLasts 1 ++ mbDisp 1 0)]
      (mbFrame 1 claimBig 32 cBig eBig ++
        [.ifNz (.add mbGen (.v .b)) [] [.call fn_idx% «child_claim_list_mono_loop1»
          (fun rd => coreProgram.Rel rd fn_idx% «child_claim_list_mono_loop1») [mbGen, .v .b, .v .chain, .v .base] []],
        .ifNz (.add mbOne (.v .g)) [] [.call fn_idx% «child_claim_list_mono_loop2»
          (fun rd => coreProgram.Rel rd fn_idx% «child_claim_list_mono_loop2») [mbOne, .v .g, mbMid, .v .base] []]] ++
        mbLasts 2 ++ mbDisp 2 0),
    .load (.v .tb) (.v .b) 0, .load (.v .tg) (.v .g) 0]
  rets := [.v .d0, .v .d1]

/-- **A first frame of the walk**: `G` claims from the slot `cov0` and the entry `ent0`
(`MonoClaimAt`, each marked `mark`), the walk's end `covW G · cG`, `entW G · cE` in the record
after `rec`, and the token of the `nb` whole blocks of their cells, from `t0`, there too. -/
def WalkFrameM (G nb : ℕ) (cG cE : E) (rd : Reader) (rec cov0 ent0 mark : E) (t0 : Option E) : Prop :=
  ∃ gaps cells : List E, gaps.length = G ∧ cells.length = claimCells * G ∧
    (∀ j < G, MonoClaimAt rd cov0 ent0 mark gaps j cells) ∧
    LoadHolds rd rec (monoRec + keccakState) (covW cov0 gaps G * cG) ∧
    LoadHolds rd rec (monoRec + keccakState + 1) (entW ent0 gaps G * cE) ∧
    ∃ o0 o1 t, ChainR rd t0 cells nb false [o0, o1, t] ∧ LoadHolds rd rec (monoRec + fsToken) t

/-- **`WalkFrameM` at the gaps `gaps`.** -/
def WalkFrameAt (G nb : ℕ) (cG cE : E) (rd : Reader) (rec cov0 ent0 mark : E) (t0 : Option E) (gaps : List E) :
    Prop :=
  ∃ cells : List E, gaps.length = G ∧ cells.length = claimCells * G ∧
    (∀ j < G, MonoClaimAt rd cov0 ent0 mark gaps j cells) ∧
    LoadHolds rd rec (monoRec + keccakState) (covW cov0 gaps G * cG) ∧
    LoadHolds rd rec (monoRec + keccakState + 1) (entW ent0 gaps G * cE) ∧
    ∃ o0 o1 t, ChainR rd t0 cells nb false [o0, o1, t] ∧ LoadHolds rd rec (monoRec + fsToken) t

theorem WalkFrameAt.frameM {G nb : ℕ} {cG cE : E} {rd : Reader} {rec cov0 ent0 mark : E} {t0 : Option E}
    {gaps : List E} (h : WalkFrameAt G nb cG cE rd rec cov0 ent0 mark t0 gaps) :
    WalkFrameM G nb cG cE rd rec cov0 ent0 mark t0 :=
  let ⟨cells, hr⟩ := h
  ⟨gaps, cells, hr⟩

/-- The last claims from `last`'s slot and entry, continuing its token, their calls read as `C`. -/
def LastFromM (C : CallRel) (rd : Reader) (last reg base lim r d0 d1 : E) : Prop :=
  ∃ lc le, LoadHolds rd last keccakState lc ∧ LoadHolds rd last (keccakState + 1) le ∧
    ∃ k < claimGroup, r = ofK (addressOfIndex k) ∧
      C (mlNames.getD (17 * 0 + k) 0) [last, lc, le, reg, base, lim] [d0, d1]

/-- **`child_claim_list_mono(entries, region, base, limit_g, bigs, groups, rest)`'s meaning**, its
calls read as `C`: a record chain `chain`, `mid = chain · bigs^MONO_REC`, `last = mid ·
groups^MONO_REC`; at `bigs ≠ 1` the first big frame fresh into `chain`, the big frames' loop from
`g` and the groups' loop from `1` on `mid` (unless `groups = 1`), the last claims from `last`; at
`bigs = 1`, `groups ≠ 1`, the first group frame and the groups' loop from `g`, the last claims from
`last`; at both `1`, the last claims fresh from `region` and `entries`; `bigs` and `groups`
addresses of the memory. `MonoBodyAt` names the record chain. -/
def MonoBodyAt (C : CallRel) (rd : Reader) (chain : E) : List E → List E → Prop
  | [e, reg, base, lim, b, g, r], [d0, d1] => IsInK (b + 1) ∧
      (b + 1 = 0 → IsInK (g + 1) ∧
        (g + 1 = 0 → ∃ k < claimGroup, r = ofK (addressOfIndex k) ∧
          C (mlNames.getD (17 * 1 + k) 0) [chain * b ^ monoRec * g ^ monoRec, reg, e, reg, base, lim]
            [d0, d1]) ∧
        (g + 1 ≠ 0 → WalkFrameM claimGroup 4 cGroup eGroup rd chain reg e base none ∧ IsInK (gen + g) ∧
          (gen + g ≠ 0 → C fn_idx% «child_claim_list_mono_loop0» [gen, g, chain, base] []) ∧
          LastFromM C rd (chain * b ^ monoRec * g ^ monoRec) reg base lim r d0 d1)) ∧
      (b + 1 ≠ 0 → WalkFrameM claimBig 32 cBig eBig rd chain reg e base none ∧ IsInK (gen + b) ∧
        (gen + b ≠ 0 → C fn_idx% «child_claim_list_mono_loop1» [gen, b, chain, base] []) ∧
        IsInK (1 + g) ∧
        (1 + g ≠ 0 → C fn_idx% «child_claim_list_mono_loop2» [1, g, chain * b ^ monoRec, base] []) ∧
        LastFromM C rd (chain * b ^ monoRec * g ^ monoRec) reg base lim r d0 d1) ∧
      (∃ t, LoadHolds rd b 0 t) ∧ ∃ t, LoadHolds rd g 0 t
  | _, _ => False

/-- See `MonoBodyAt`. -/
def MonoBodyM (C : CallRel) (rd : Reader) (args rets : List E) : Prop :=
  ∃ chain, MonoBodyAt C rd chain args rets

variable {rd : Reader} {C : CallRel}

private theorem mbMsg_eval (ρ : MbName → E) (br n : ℕ) :
    (mbMsg br n).map (Tm.eval ρ) = (List.range n).map fun i => ρ (.cell br i) := by
  simp [mbMsg, Tm.eval]

private theorem satList_map {α : Type} {ρ : MbName → E} (f : α → Cmd MbName) :
    ∀ l : List α, Cmd.SatList rd ρ (l.map f) ↔ ∀ x ∈ l, (f x).Sat rd ρ
  | [] => by simp [Cmd.SatList]
  | x :: l => by simp [Cmd.SatList, satList_map f l]

/-- A first frame calls no function. -/
theorem mbFrame_callsOk (br G nb : ℕ) (cG cE : E) : Cmd.CallsOk C rd (mbFrame br G nb cG cE) := by
  simp only [mbFrame, chainC, Cmd.callsOk_append, Cmd.callsOk_unroll]
  refine ⟨⟨⟨fun j _ _ => ?_, trivial, trivial, trivial⟩, fun _ _ _ => ⟨trivial, trivial⟩⟩, trivial, trivial⟩
  simp only [mbClaim, Cmd.callsOk_append]
  refine ⟨⟨trivial, trivial, trivial⟩, ?_⟩
  induction (List.range claimCells) with
  | nil => trivial
  | cons a l ih => exact ⟨trivial, ih⟩

/-- **A first frame's commands are its meaning.** -/
theorem mbFrame_fwd {br G nb : ℕ} {cG cE : E} {ρ : MbName → E}
    (h : Cmd.SatList rd ρ (mbFrame br G nb cG cE)) :
    WalkFrameM G nb cG cE rd (ρ .chain) (ρ .reg) (ρ .e) (ρ .base) none := by
  rw [mbFrame, Cmd.satList_append, Cmd.satList_append, Cmd.satList_append, Cmd.satList_unroll] at h
  obtain ⟨⟨⟨hcl, hB⟩, hch⟩, hC⟩ := h
  simp only [Cmd.satList_cons, Cmd.satList_nil, and_true, Cmd.Sat, Tm.eval] at hB hC
  obtain ⟨hcG, heE⟩ := hB
  let G' : List E := (List.range G).map fun j => ρ (.gap br j)
  have hG : ∀ j, j < G → ρ (.gap br j) = G'.getD j 0 := fun j hj => by
    simp [G', List.getD_eq_getElem?_getD, hj]
  have hcov : ∀ j, j ≤ G → (mbCov br j).eval ρ = covW (ρ .reg) G' j := fun j hj => by
    induction j with
    | zero => rfl
    | succ j ih => simp only [mbCov, Tm.eval, covW, ih (by omega), hG j (by omega)]
  have hent : ∀ j, j ≤ G → (mbEnt br j).eval ρ = entW (ρ .e) G' j := fun j hj => by
    induction j with
    | zero => rfl
    | succ j ih => simp only [mbEnt, Tm.eval, entW, ih (by omega), hG j (by omega)]
  refine ⟨G', (List.range (claimCells * G)).map fun i => ρ (.cell br i), by simp [G'], by simp,
    fun j hj => ?_, by rw [← hcov G le_rfl]; exact hcG, by rw [← hent G le_rfl]; exact heE,
    ρ (.out br 0), ρ (.out br 1), ρ (.out br 2), ?_, hC⟩
  · have h := hcl j (Nat.zero_le j) hj
    rw [mbClaim, List.cons_append, List.cons_append, List.nil_append, Cmd.satList_cons,
      Cmd.satList_cons, satList_map] at h
    simp only [Cmd.Sat, Tm.eval, List.mem_range] at h
    obtain ⟨h1, h2, h3⟩ := h
    refine ⟨⟨ρ (.gt br j), by rw [← hG j hj]; exact h1⟩, ?_, fun c hc => ?_⟩
    · rw [← hcov (j + 1) hj]; exact h2
    · have := h3 c hc
      rw [hent (j + 1) hj] at this
      have hlt : claimCells * j + c < claimCells * G := by
        have : claimCells * (j + 1) ≤ claimCells * G := Nat.mul_le_mul_left _ hj
        rw [Nat.mul_succ] at this; omega
      simpa [List.getD_eq_getElem?_getD, hlt] using this
  · have := chainC_chainR hch
    rwa [mbMsg_eval] at this

theorem mbLast_eval (ρ : MbName → E) :
    mbLast.eval ρ = ρ .chain * ρ .b ^ monoRec * ρ .g ^ monoRec := by
  rw [mbLast, Tm.eval, mbMid, Tm.eval, Tm.powC_eval ρ _ (by decide), Tm.powC_eval ρ _ (by decide)]; rfl

theorem mbMid_eval (ρ : MbName → E) : mbMid.eval ρ = ρ .chain * ρ .b ^ monoRec := by
  rw [mbMid, Tm.eval, Tm.powC_eval ρ _ (by decide)]; rfl

/-- **A dispatch's commands**: `rest = g^k`, `k < 17`, the call of arm `k`, its digest returned. -/
theorem mbDisp_fwd {br f : ℕ} {ρ : MbName → E} (h : Cmd.SatListC C rd ρ (mbDisp br f)) :
    ∃ k < claimGroup, ρ .r = ofK (addressOfIndex k) ∧
      C (mlNames.getD (17 * f + k) 0) ((mbArgs br f).map (Tm.eval ρ)) [ρ .d0, ρ .d1] := by
  simp only [mbDisp, Cmd.satListC_cons, Cmd.satListC_nil, and_true, Cmd.SatC, Tm.eval,
    Cmd.satArmsC_iff_exists] at h
  obtain ⟨⟨i, hi, hw, ha⟩, h0, h1⟩ := h
  simp only [List.length_map, List.length_range] at hi
  simp only [List.getElem_map, List.getElem_range, mbArm, Cmd.satListC_cons, Cmd.satListC_nil,
    and_true, Cmd.SatC, List.map_cons, List.map_nil, Tm.eval] at ha
  refine ⟨i, hi, by simpa using hw, ?_⟩
  rw [h0, h1]; exact ha

/-- `last`'s reads and a dispatch from them. -/
private theorem lastFrom_fwd {br : ℕ} {ρ : MbName → E} (hl : Cmd.SatListC C rd ρ (mbLasts br))
    (hd : Cmd.SatListC C rd ρ (mbDisp br 0)) :
    LastFromM C rd (ρ .chain * ρ .b ^ monoRec * ρ .g ^ monoRec) (ρ .reg) (ρ .base) (ρ .lim) (ρ .r)
      (ρ .d0) (ρ .d1) := by
  simp only [mbLasts, Cmd.satListC_cons, Cmd.satListC_nil, and_true, Cmd.SatC, Tm.eval,
    mbLast_eval] at hl
  obtain ⟨k, hk, hr, hc⟩ := mbDisp_fwd hd
  refine ⟨ρ (.lc br), ρ (.le br), hl.1, hl.2, k, hk, hr, ?_⟩
  simpa [mbArgs, Tm.eval, mbLast_eval] using hc

private theorem one_eval (ρ : MbName → E) : mbOne.eval ρ = 1 := by
  rw [mbOne, Tm.eval, word_one]

private theorem gen_eval (ρ : MbName → E) : mbGen.eval ρ = gen := by
  rw [mbGen, Tm.eval, word_gen]

/-- **`child_claim_list_mono`'s commands, its calls read as `C`, give its meaning** at its record
chain. -/
theorem mbRef_fwdAt {ρ : MbName → E} (h : Cmd.SatListC C rd ρ mbRef.body) :
    MonoBodyAt C rd (ρ .chain) (mbRef.params.map ρ) (mbRef.rets.map (Tm.eval ρ)) := by
  simp only [mbRef, Cmd.satListC_cons, Cmd.satListC_nil, and_true, Cmd.SatC, Tm.eval,
    one_eval] at h
  obtain ⟨⟨hKb, hb1, hbn⟩, htb, htg⟩ := h
  refine ⟨hKb, fun h1 => ?_, fun h1 => ?_, ⟨_, htb⟩, _, htg⟩
  · obtain ⟨hKg, hg1, hgn⟩ := hb1 h1
    refine ⟨hKg, fun h2 => ?_, fun h2 => ?_⟩
    · obtain ⟨k, hk, hr, hc⟩ := mbDisp_fwd (hg1 h2)
      exact ⟨k, hk, hr, by simpa [mbArgs, Tm.eval, mbLast_eval] using hc⟩
    · have hn := hgn h2
      rw [Cmd.satListC_append, Cmd.satListC_append, Cmd.satListC_append,
        Cmd.satListC_iff _ (mbFrame_callsOk ..)] at hn
      obtain ⟨⟨⟨hf, hcall⟩, hl⟩, hd⟩ := hn
      simp only [Cmd.satListC_cons, Cmd.satListC_nil, and_true, Cmd.SatC, Tm.eval, gen_eval,
        List.map_cons, List.map_nil] at hcall
      exact ⟨mbFrame_fwd hf, hcall.1, fun hne => hcall.2.2 hne, lastFrom_fwd hl hd⟩
  · have hn := hbn h1
    rw [Cmd.satListC_append, Cmd.satListC_append, Cmd.satListC_append,
      Cmd.satListC_iff _ (mbFrame_callsOk ..)] at hn
    obtain ⟨⟨⟨hf, hcall⟩, hl⟩, hd⟩ := hn
    simp only [Cmd.satListC_cons, Cmd.satListC_nil, and_true, Cmd.SatC, Tm.eval, gen_eval, one_eval,
      mbMid_eval, List.map_cons, List.map_nil] at hcall
    obtain ⟨⟨hK1, -, hc1⟩, hK2, -, hc2⟩ := hcall
    exact ⟨mbFrame_fwd hf, hK1, hc1, hK2, hc2, lastFrom_fwd hl hd⟩

/-- **`child_claim_list_mono`'s commands, its calls read as `C`, give its meaning.** -/
theorem mbRef_fwd {ρ : MbName → E} (h : Cmd.SatListC C rd ρ mbRef.body) :
    MonoBodyM C rd (mbRef.params.map ρ) (mbRef.rets.map (Tm.eval ρ)) :=
  ⟨ρ .chain, mbRef_fwdAt h⟩


/-! ## Backward -/

/-- **A first frame's commands from its meaning**, for words of its gaps, their reads, cells, token run
and outputs. -/
theorem mbFrame_bwd {G nb : ℕ} {cG cE chain reg e base : E} {gaps : List E}
    (h : WalkFrameAt G nb cG cE rd chain reg e base none gaps) (br : ℕ) :
    ∃ (cells : List E) (gt run : ℕ → E) (out : List E), ∀ ρ : MbName → E, ρ .chain = chain →
      ρ .reg = reg → ρ .e = e → ρ .base = base → (∀ j, ρ (.gap br j) = gaps.getD j 0) →
      (∀ j, ρ (.gt br j) = gt j) → (∀ i, ρ (.cell br i) = cells.getD i 0) → (∀ j, ρ (.run br j) = run j) →
      (∀ j, ρ (.out br j) = out.getD j 0) → Cmd.SatList rd ρ (mbFrame br G nb cG cE) := by
  obtain ⟨cells, hlg, hl, hcl, hcG, heE, o0, o1, t, hch, hst⟩ := h
  choose gt hgt using fun j (hj : j < G) => (hcl j hj).1
  obtain ⟨f, hf⟩ := chainC_of_chainR (t0 := (none : Option (Tm MbName))) (tk := fun j => .v (.run br j))
    (P := mbMsg br (claimCells * G)) (out := [.v (.out br 0), .v (.out br 1), .v (.out br 2)]) hch (by simp)
  refine ⟨cells, fun j => if hj : j < G then gt j hj else 0, f, [o0, o1, t],
    fun ρ hc hr he hb hgap hgt' hcell hrun hout => ?_⟩
  have hcov : ∀ j, (mbCov br j).eval ρ = covW reg gaps j := fun j => by
    induction j with
    | zero => exact hr
    | succ j ih => simp only [mbCov, Tm.eval, covW, ih, hgap]
  have hent : ∀ j, (mbEnt br j).eval ρ = entW e gaps j := fun j => by
    induction j with
    | zero => exact he
    | succ j ih => simp only [mbEnt, Tm.eval, entW, ih, hgap]
  rw [mbFrame, Cmd.satList_append, Cmd.satList_append, Cmd.satList_append, Cmd.satList_unroll]
  refine ⟨⟨⟨fun j _ hj => ?_, ?_⟩, hf ρ rfl ?_ ?_ fun j => hrun j⟩, ?_⟩
  · obtain ⟨-, h2, h3⟩ := hcl j hj
    rw [mbClaim, List.cons_append, List.cons_append, List.nil_append, Cmd.satList_cons, Cmd.satList_cons,
      satList_map]
    simp only [Cmd.Sat, Tm.eval, List.mem_range, hcov, hent, hgap, hgt', hb, hj, ↓reduceDIte]
    refine ⟨hgt j hj, h2, fun c hc => ?_⟩
    rw [hcell]; exact h3 c hc
  · simp only [Cmd.satList_cons, Cmd.satList_nil, and_true, Cmd.Sat, Tm.eval, hcov, hent, hc]
    exact ⟨hcG, heE⟩
  · rw [mbMsg_eval]
    refine List.ext_getElem (by simp [hl]) fun i h1 h2 => ?_
    simp [hcell, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]
  · simp [Tm.eval, hout]
  · simp only [Cmd.satList_cons, Cmd.satList_nil, and_true, Cmd.Sat, Tm.eval, hc, hout]
    simpa using hst

/-- A dispatch's commands from its call. -/
private theorem mbDisp_bwd {br f : ℕ} {ρ : MbName → E} {k : ℕ} (hk : k < claimGroup)
    (hr : ρ .r = ofK (addressOfIndex k))
    (hc : C (mlNames.getD (17 * f + k) 0) ((mbArgs br f).map (Tm.eval ρ)) [ρ (.res br 0), ρ (.res br 1)])
    (h0 : ρ .d0 = ρ (.res br 0)) (h1 : ρ .d1 = ρ (.res br 1)) : Cmd.SatListC C rd ρ (mbDisp br f) := by
  simp only [mbDisp, Cmd.satListC_cons, Cmd.satListC_nil, and_true, Cmd.SatC, Tm.eval,
    Cmd.satArmsC_iff_exists]
  refine ⟨⟨k, by simpa using hk, by simpa using hr, ?_⟩, h0, h1⟩
  simp only [List.getElem_map, List.getElem_range, mbArm, Cmd.satListC_cons, Cmd.satListC_nil, and_true,
    Cmd.SatC, List.map_cons, List.map_nil, Tm.eval]
  exact hc

/-- `last`'s reads and a dispatch from them, from `LastFromM`. -/
private theorem lastFrom_bwd {br : ℕ} {ρ : MbName → E}
    (h : LastFromM C rd (ρ .chain * ρ .b ^ monoRec * ρ .g ^ monoRec) (ρ .reg) (ρ .base) (ρ .lim) (ρ .r)
      (ρ (.res br 0)) (ρ (.res br 1)))
    (hlc : ∀ lc le, LoadHolds rd (ρ .chain * ρ .b ^ monoRec * ρ .g ^ monoRec) keccakState lc →
      LoadHolds rd (ρ .chain * ρ .b ^ monoRec * ρ .g ^ monoRec) (keccakState + 1) le →
        ρ (.lc br) = lc ∧ ρ (.le br) = le)
    (h0 : ρ .d0 = ρ (.res br 0)) (h1 : ρ .d1 = ρ (.res br 1)) :
    Cmd.SatListC C rd ρ (mbLasts br) ∧ Cmd.SatListC C rd ρ (mbDisp br 0) := by
  obtain ⟨lc, le, hl1, hl2, k, hk, hr, hc⟩ := h
  obtain ⟨e1, e2⟩ := hlc lc le hl1 hl2
  refine ⟨?_, mbDisp_bwd hk hr ?_ h0 h1⟩
  · simp only [mbLasts, Cmd.satListC_cons, Cmd.satListC_nil, and_true, Cmd.SatC, Tm.eval, mbLast_eval, e1, e2]
    exact ⟨hl1, hl2⟩
  · simpa [mbArgs, Tm.eval, mbLast_eval, e1, e2] using hc

/-- A valuation of `mbRef`'s names: the arguments, the record chain, the read words, `last`'s slot and
entry, the digest, one first frame's gaps, their reads, cells, token run and outputs (every branch's
names reading them). -/
def mbRho (e reg base lim b g r chain tb tg lc le d0 d1 : E) (gaps cells : List E) (gt run : ℕ → E)
    (out : List E) : MbName → E
  | .e => e | .reg => reg | .base => base | .lim => lim | .b => b | .g => g | .r => r
  | .chain => chain | .tb => tb | .tg => tg | .d0 => d0 | .d1 => d1 | .lc _ => lc | .le _ => le
  | .res _ j => [d0, d1].getD j 0
  | .gap _ j => gaps.getD j 0 | .gt _ j => gt j | .cell _ i => cells.getD i 0 | .run _ j => run j
  | .out _ j => out.getD j 0

/-- **`MonoBodyAt` gives `mbRef`'s commands** at `mbRho`, its record chain `chain`, its first frame's gaps
`gaps`. -/
theorem mbRef_bwdAt {chain e reg base lim b g r d0 d1 : E} {gaps : List E}
    (h : MonoBodyAt C rd chain [e, reg, base, lim, b, g, r] [d0, d1])
    (hW : (b + 1 = 0 → g + 1 ≠ 0 → WalkFrameAt claimGroup 4 cGroup eGroup rd chain reg e base none gaps) ∧
      (b + 1 ≠ 0 → WalkFrameAt claimBig 32 cBig eBig rd chain reg e base none gaps)) :
    ∃ tb tg lc le cells gt run out,
      Cmd.SatListC C rd (mbRho e reg base lim b g r chain tb tg lc le d0 d1 gaps cells gt run out) mbRef.body ∧
      (¬(b + 1 = 0 ∧ g + 1 = 0) → LoadHolds rd (chain * b ^ monoRec * g ^ monoRec) keccakState lc ∧
        LoadHolds rd (chain * b ^ monoRec * g ^ monoRec) (keccakState + 1) le) := by
  obtain ⟨hKb, hb1, hbn, ⟨tb, htb⟩, ⟨tg, htg⟩⟩ := h
  have hlast : ∀ (lc le : E) (gaps cells : List E) (gt run : ℕ → E) (out : List E),
      (mbRho e reg base lim b g r chain tb tg lc le d0 d1 gaps cells gt run out .chain *
        mbRho e reg base lim b g r chain tb tg lc le d0 d1 gaps cells gt run out .b ^ monoRec *
        mbRho e reg base lim b g r chain tb tg lc le d0 d1 gaps cells gt run out .g ^ monoRec) =
        chain * b ^ monoRec * g ^ monoRec := fun _ _ _ _ _ _ _ => rfl
  have key : ∀ lc le cells gt run out, (b + 1 = 0 → Cmd.SatListC C rd
      (mbRho e reg base lim b g r chain tb tg lc le d0 d1 gaps cells gt run out)
      [.ifNz (.add (.v .g) mbOne) (mbDisp 0 1)
        (mbFrame 0 claimGroup 4 cGroup eGroup ++
          [.ifNz (.add mbGen (.v .g)) [] [.call fn_idx% «child_claim_list_mono_loop0»
            (fun rd => coreProgram.Rel rd fn_idx% «child_claim_list_mono_loop0») [mbGen, .v .g, .v .chain, .v .base] []]] ++
          mbLasts 1 ++ mbDisp 1 0)]) →
      (b + 1 ≠ 0 → Cmd.SatListC C rd (mbRho e reg base lim b g r chain tb tg lc le d0 d1 gaps cells gt run out)
        (mbFrame 1 claimBig 32 cBig eBig ++
          [.ifNz (.add mbGen (.v .b)) [] [.call fn_idx% «child_claim_list_mono_loop1»
            (fun rd => coreProgram.Rel rd fn_idx% «child_claim_list_mono_loop1») [mbGen, .v .b, .v .chain, .v .base] []],
          .ifNz (.add mbOne (.v .g)) [] [.call fn_idx% «child_claim_list_mono_loop2»
            (fun rd => coreProgram.Rel rd fn_idx% «child_claim_list_mono_loop2») [mbOne, .v .g, mbMid, .v .base] []]] ++
          mbLasts 2 ++ mbDisp 2 0)) →
      Cmd.SatListC C rd (mbRho e reg base lim b g r chain tb tg lc le d0 d1 gaps cells gt run out) mbRef.body := by
    intro lc le cells gt run out hz hn
    refine ⟨⟨?_, fun h0 => hz ?_, fun h0 => hn ?_⟩, htb, htg, trivial⟩
    · show IsInK (b + Tm.eval _ mbOne); rw [one_eval]; exact hKb
    · change b + Tm.eval _ mbOne = 0 at h0; rwa [one_eval] at h0
    · change b + Tm.eval _ mbOne ≠ 0 at h0; rwa [one_eval] at h0
  by_cases hb : b + 1 = 0
  · obtain ⟨hKg, hg1, hgn⟩ := hb1 hb
    by_cases hg : g + 1 = 0
    · obtain ⟨k, hk, hr, hc⟩ := hg1 hg
      refine ⟨tb, tg, 0, 0, [], fun _ => 0, fun _ => 0, [],
        key 0 0 [] (fun _ => 0) (fun _ => 0) [] (fun _ => ?_) (fun h => absurd hb h), fun h => absurd ⟨hb, hg⟩ h⟩
      simp only [Cmd.satListC_cons, Cmd.satListC_nil, and_true, Cmd.SatC, Tm.eval, one_eval]
      refine ⟨hKg, fun _ => mbDisp_bwd hk hr ?_ rfl rfl, fun h => absurd hg h⟩
      simpa [mbArgs, Tm.eval, mbLast_eval, mbRho] using hc
    · obtain ⟨-, hKl, hcl, hlf⟩ := hgn hg
      obtain ⟨cells, gt, run, out, hF⟩ := mbFrame_bwd (hW.1 hb hg) 0
      obtain ⟨lc, le, hl1, hl2, -⟩ := id hlf
      refine ⟨tb, tg, lc, le, cells, gt, run, out, key lc le cells gt run out (fun _ => ?_) (fun h => absurd hb h),
        fun _ => ⟨hl1, hl2⟩⟩
      simp only [Cmd.satListC_cons, Cmd.satListC_nil, and_true, Cmd.SatC, Tm.eval, one_eval]
      refine ⟨hKg, fun h => absurd h hg, fun _ => ?_⟩
      rw [Cmd.satListC_append, Cmd.satListC_append, Cmd.satListC_append,
        Cmd.satListC_iff _ (mbFrame_callsOk ..)]
      obtain ⟨hL, hD⟩ := lastFrom_bwd (br := 1)
        (ρ := mbRho e reg base lim b g r chain tb tg lc le d0 d1 gaps cells gt run out) hlf
        (fun lc' le' h1 h2 => ⟨Option.some.inj (hl1.2.symm.trans h1.2), Option.some.inj (hl2.2.symm.trans h2.2)⟩) rfl rfl
      refine ⟨⟨⟨hF _ rfl rfl rfl rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
        (fun _ => rfl), ?_⟩, hL⟩, hD⟩
      simp only [Cmd.satListC_cons, Cmd.satListC_nil, and_true, Cmd.SatC, Tm.eval, gen_eval, List.map_cons,
        List.map_nil]
      exact ⟨hKl, fun _ => trivial, hcl⟩
  · obtain ⟨-, hK1, hc1, hK2, hc2, hlf⟩ := hbn hb
    obtain ⟨cells, gt, run, out, hF⟩ := mbFrame_bwd (hW.2 hb) 1
    obtain ⟨lc, le, hl1, hl2, -⟩ := id hlf
    refine ⟨tb, tg, lc, le, cells, gt, run, out, key lc le cells gt run out (fun h => absurd h hb) (fun _ => ?_),
      fun _ => ⟨hl1, hl2⟩⟩
    rw [Cmd.satListC_append, Cmd.satListC_append, Cmd.satListC_append,
      Cmd.satListC_iff _ (mbFrame_callsOk ..)]
    obtain ⟨hL, hD⟩ := lastFrom_bwd (br := 2)
      (ρ := mbRho e reg base lim b g r chain tb tg lc le d0 d1 gaps cells gt run out) hlf
      (fun lc' le' h1 h2 => ⟨Option.some.inj (hl1.2.symm.trans h1.2), Option.some.inj (hl2.2.symm.trans h2.2)⟩) rfl rfl
    refine ⟨⟨⟨hF _ rfl rfl rfl rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl), ?_⟩, hL⟩, hD⟩
    simp only [Cmd.satListC_cons, Cmd.satListC_nil, and_true, Cmd.SatC, Tm.eval, gen_eval, one_eval,
      mbMid_eval, List.map_cons, List.map_nil]
    exact ⟨⟨hK1, fun _ => trivial, hc1⟩, hK2, fun _ => trivial, hc2⟩

end
end LeanVM.Guest.B1.Digest
