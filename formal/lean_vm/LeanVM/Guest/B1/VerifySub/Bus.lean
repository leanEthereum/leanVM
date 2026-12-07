/-
  LeanVM.Guest.B1.VerifySub.Bus

  `verify_sub`'s bus challenges: the bus grind, the sixteen slot weights and `β`.
-/

module

public import LeanVM.Guest.B1.VerifySub.Split
public import LeanVM.Guest.B1.Bits.BusGrind
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.verify_sub
public import LeanVM.Guest.B1.VerifySub.Front
public import LeanVM.Guest.B1.VerifySub.Template
public import LeanVM.Guest.B1.Fs.SqueezePoint
import LeanVM.Guest.B1.Fs.MessageComplete
import LeanVM.Guest.B1.KeccakGkr.Lib
import LeanVM.Guest.B1.VerifySub.Mid
import LeanVM.Protocol.Compile.Prog
import Mathlib.Tactic.IntervalCases

/-!
# The bus challenges

`vsBusFpw_holds`: the bus depth `g^μ` is at least `g^20` (`g^(μ - 20)` range-checked below
`g^14`), `bus_grind_check__L{μ - 20}` checks the proof of work of the nonce's permutation, whose
challenge is the first slot weight; fifteen squeezes give the others, one more `β`:
`busChallenges μ` runs on the nonce.
-/

/-!
# The out-of-domain sample

`vsOodT_holds`: the nonce at stream offset `10` absorbed after the root's two words and permuted
(`Fs.nonceState`), its proof of work checked by the inlined `grind_check` (`gcInlineO_sound`), the point `z` of the stack's
`m` variables (the ground challenge, then `squeeze_point_from__L{m}`), the value `v` read by
`opening_message__L1_L1` with the bus grind's nonce `nn`: `readOod m` runs on `[nonce, v]`, and
the message's returns are the cells and capacity of the value's nonce permutation.
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

variable {C : CallRel} {rd : Reader} {σ : Val} {next : Prop} {kret : List E → Prop}

/-! ## Squeezes and samples -/

theorem vs_squeezeN_length : ∀ (k : ℕ) (s : Fs), (s.squeezeN k).1.length = k
  | 0, _ => rfl
  | k + 1, s => by simp [Fs.squeezeN, vs_squeezeN_length k]

theorem vs_squeezeN_pend : ∀ (k : ℕ) (s : Fs), s.pend = [] → (s.squeezeN k).2.pend = []
  | 0, _, h => h
  | k + 1, s, _ => vs_squeezeN_pend k s.squeeze.2 rfl

/-- **`k + 1` samples from a ground challenge** `c` at the capacity `cap`: `c`, then `k` squeezed
from `cap`. -/
theorem runsFromG_sampleN_succ (k : ℕ) (cap : List E) (c : E) :
    RunsFromG (VerifierProgram.sampleChallenges (k + 1)) cap c []
      (c :: ((⟨cap, []⟩ : Fs).squeezeN k).1) ((⟨cap, []⟩ : Fs).squeezeN k).2 := by
  have h := (runsFromG_sample cap c).bind
    (f := fun x ↦ do let xs ← VerifierProgram.sampleChallenges k; return x :: xs)
    ((runsTo_sampleN k ⟨cap, []⟩).bind
      (f := fun xs ↦ (pure (c :: xs) : VerifierProgram (List E))) (runsTo_ret _ _))
  simpa [VerifierProgram.sampleChallenges] using h

/-! ## The nonce's permutation -/

/-- The nonce's permutation after the root's two words. -/
abbrev vsAtom288 : Atom :=
  .keccak [.n (val% «verify_sub» "rate[0]@3"), .n (val% «verify_sub» "rate[1]@3"), .n (val% «verify_sub» "rate[2]@3"), .n (val% «verify_sub» "rate[3]@3"), .n (val% «verify_sub» "rate[4]@3"), .n (val% «verify_sub» "rate[5]@3"), .n (val% «verify_sub» "rate[6]@3"), .n (val% «verify_sub» "rate[7]@3"), .n (val% «verify_sub» "nxt[8]@2"), .n (val% «verify_sub» "nxt[9]@2"),
    .n (val% «verify_sub» "nxt[10]@2"), .n (val% «verify_sub» "nxt[11]@2"), .n (val% «verify_sub» "nxt[12]@2")] (vsRun 288 13) false false

theorem vs_oodPerm (w268 : WordAt rd σ 8 268) (w271 : WordAt rd σ 9 271)
    (hn : FsPackOk σ (.n (val% «verify_sub» "s38.i0:fs_grind_squeeze.s0.e.s0.e.s0#0")) 284 dsPowNonce) (h286 : σ (.n (val% «verify_sub» "rate[6]@3")) = 0) (h287 : σ (.n (val% «verify_sub» "rate[7]@3")) = 0)
    (hk : vsAtom288.Holds rd σ) :
    cells13 ((vsRun 288 13).map σ) =
      cellsOfState ((⟨[σ (.n (val% «verify_sub» "nxt[8]@2")), σ (.n (val% «verify_sub» "nxt[9]@2")), σ (.n (val% «verify_sub» "nxt[10]@2")), σ (.n (val% «verify_sub» "nxt[11]@2")), σ (.n (val% «verify_sub» "nxt[12]@2"))],
        [(σ (.n (val% «verify_sub» "x@9")), dsObserve), (σ (.n (val% «verify_sub» "x@10")), dsObserve)]⟩ : Fs).nonceState (σ (.n (val% «verify_sub» "s38.i0:fs_grind_squeeze.s0.e.s0.e.s0#0")))) false := by
  obtain ⟨-, -, hc⟩ := keccakA_perm hk
  have c0 := wordAt_cells w268
  have c1 := wordAt_cells w271
  have c2 := fsPackT_cells hn
  have e : (⟨[σ (.n (val% «verify_sub» "nxt[8]@2")), σ (.n (val% «verify_sub» "nxt[9]@2")), σ (.n (val% «verify_sub» "nxt[10]@2")), σ (.n (val% «verify_sub» "nxt[11]@2")), σ (.n (val% «verify_sub» "nxt[12]@2"))],
      [(σ (.n (val% «verify_sub» "x@9")), dsObserve), (σ (.n (val% «verify_sub» "x@10")), dsObserve)]⟩ : Fs).nonceState (σ (.n (val% «verify_sub» "s38.i0:fs_grind_squeeze.s0.e.s0.e.s0#0"))) =
      permOf (rateOf [(σ (.n (val% «verify_sub» "x@9")), dsObserve), (σ (.n (val% «verify_sub» "x@10")), dsObserve), (σ (.n (val% «verify_sub» "s38.i0:fs_grind_squeeze.s0.e.s0.e.s0#0")), dsPowNonce)] ++
        [σ (.n (val% «verify_sub» "nxt[8]@2")), σ (.n (val% «verify_sub» "nxt[9]@2")), σ (.n (val% «verify_sub» "nxt[10]@2")), σ (.n (val% «verify_sub» "nxt[11]@2")), σ (.n (val% «verify_sub» "nxt[12]@2"))]) := by
    simp [Fs.nonceState, Fs.absorb, Fs.perm, rateScalars]
  have hl : rateOf [(σ (.n (val% «verify_sub» "x@9")), dsObserve), (σ (.n (val% «verify_sub» "x@10")), dsObserve), (σ (.n (val% «verify_sub» "s38.i0:fs_grind_squeeze.s0.e.s0.e.s0#0")), dsPowNonce)] ++
      [σ (.n (val% «verify_sub» "nxt[8]@2")), σ (.n (val% «verify_sub» "nxt[9]@2")), σ (.n (val% «verify_sub» "nxt[10]@2")), σ (.n (val% «verify_sub» "nxt[11]@2")), σ (.n (val% «verify_sub» "nxt[12]@2"))] =
      List.map σ [.n (val% «verify_sub» "rate[0]@3"), .n (val% «verify_sub» "rate[1]@3"), .n (val% «verify_sub» "rate[2]@3"), .n (val% «verify_sub» "rate[3]@3"), .n (val% «verify_sub» "rate[4]@3"), .n (val% «verify_sub» "rate[5]@3"), .n (val% «verify_sub» "rate[6]@3"), .n (val% «verify_sub» "rate[7]@3"), .n (val% «verify_sub» "nxt[8]@2"), .n (val% «verify_sub» "nxt[9]@2"),
        .n (val% «verify_sub» "nxt[10]@2"), .n (val% «verify_sub» "nxt[11]@2"), .n (val% «verify_sub» "nxt[12]@2")] := by
    rw [rateOf_three, ← c0, ← c1, ← c2]
    simp only [List.map_cons, List.map_nil, h286, h287]
    rfl
  rw [hc, e, hl]

/-! ## The section -/

/-- The sponge with the root's two words waiting. -/
abbrev vsRootFs (σ : Val) : Fs :=
  ⟨[σ (.n (val% «verify_sub» "nxt[8]@2")), σ (.n (val% «verify_sub» "nxt[9]@2")), σ (.n (val% «verify_sub» "nxt[10]@2")), σ (.n (val% «verify_sub» "nxt[11]@2")), σ (.n (val% «verify_sub» "nxt[12]@2"))],
    [(σ (.n (val% «verify_sub» "x@9")), dsObserve), (σ (.n (val% «verify_sub» "x@10")), dsObserve)]⟩

theorem vsRun356 : (vsRun 356 5).map σ =
    [σ (.n (val% «verify_sub» "fs0@1")), σ (.n (val% «verify_sub» "fs1@1")), σ (.n (val% «verify_sub» "fs2@1")), σ (.n (val% «verify_sub» "fs3@1")), σ (.n (val% «verify_sub» "fs4@1"))] := rfl

theorem spfName_eq {m : ℕ} (h1 : 20 ≤ m) (h2 : m ≤ 30) (h : m - 20 < vsSqpNames.length) :
    vsSqpNames[m - 20] = spfName m := by
  interval_cases m <;> rfl

theorem spf_mem {m : ℕ} (h1 : 20 ≤ m) (h2 : m ≤ 30) : m ∈ spfDeployed :=
  List.mem_map.2 ⟨m - 6, List.mem_range.2 (by omega), by omega⟩

theorem word_g11 : word 2048 0 = gen ^ 11 := by
  rw [show (2048 : ℕ) = 2 ^ 11 from rfl]; exact word_two_pow (by norm_num)

/-- **The out-of-domain sample**. -/
theorem vsOodT_holds {κ : ℕ} (hκ : κ ≤ 32) (hκw : winTabBits ≤ κ) (L : MemoryImage κ)
    (hC : CallRel.Le C (coreProgram.Rel L.read)) (hwin : ExpWinTab L.read (σ (.n (val% «verify_sub» "g_squares"))))
    {m : ℕ} (hm20 : 20 ≤ m) (hm30 : m ≤ 30) (h278 : σ (.n (val% «verify_sub» "size_sel")) = gen ^ (m - 20))
    (w268 : WordAt L.read σ 8 268) (w271 : WordAt L.read σ 9 271)
    (h : Stmt.HoldsList C L.read σ vsOodT next kret) :
    ∃ (z : List E) (v nn : E),
      RunsTo (readOod m) ⟨[σ (.n (val% «verify_sub» "nxt[8]@2")), σ (.n (val% «verify_sub» "nxt[9]@2")), σ (.n (val% «verify_sub» "nxt[10]@2")), σ (.n (val% «verify_sub» "nxt[11]@2")), σ (.n (val% «verify_sub» "nxt[12]@2"))],
          [(σ (.n (val% «verify_sub» "x@9")), dsObserve), (σ (.n (val% «verify_sub» "x@10")), dsObserve)]⟩
        [σ (.n (val% «verify_sub» "s38.i0:fs_grind_squeeze.s0.e.s0.e.s0#0")), v] (fun x ↦ eqEval z x, v)
        ⟨[σ (.n (val% «verify_sub» "fs0@1")), σ (.n (val% «verify_sub» "fs1@1")), σ (.n (val% «verify_sub» "fs2@1")), σ (.n (val% «verify_sub» "fs3@1")), σ (.n (val% «verify_sub» "fs4@1"))], [(v, dsObserve)]⟩ ∧
      z.length = m ∧ ReadsAt L.read (σ (.n (val% «verify_sub» "ood_z"))) z ∧ ReadsAt L.read (σ (.n (val% «verify_sub» "ood_value"))) [v] ∧
      LoadHolds L.read (σ (.n (val% «verify_sub» "stream"))) 10 (σ (.n (val% «verify_sub» "s38.i0:fs_grind_squeeze.s0.e.s0.e.s0#0"))) ∧ σ (.n (val% «verify_sub» "word0~9")) = σ (.n (val% «verify_sub» "stream")) * gen ^ 11 ∧
      LoadHolds L.read (σ (.n (val% «verify_sub» "word0~9"))) 0 v ∧ LoadHolds L.read (σ (.n (val% «verify_sub» "word0~9"))) 1 nn ∧
      [σ (.n (val% «verify_sub» "word0")), σ (.n (val% «verify_sub» "pow_word")), σ (.n (val% «verify_sub» "fs0@2")), σ (.n (val% «verify_sub» "fs1@2")), σ (.n (val% «verify_sub» "fs2@2")), σ (.n (val% «verify_sub» "fs3@2")), σ (.n (val% «verify_sub» "fs4@2")),
          σ (.n (val% «verify_sub» "cursor@1"))] =
        [cellsOfState ((⟨[σ (.n (val% «verify_sub» "fs0@1")), σ (.n (val% «verify_sub» "fs1@1")), σ (.n (val% «verify_sub» "fs2@1")), σ (.n (val% «verify_sub» "fs3@1")), σ (.n (val% «verify_sub» "fs4@1"))],
            [(v, dsObserve)]⟩ : Fs).nonceState nn) false 0,
          cellsOfState ((⟨[σ (.n (val% «verify_sub» "fs0@1")), σ (.n (val% «verify_sub» "fs1@1")), σ (.n (val% «verify_sub» "fs2@1")), σ (.n (val% «verify_sub» "fs3@1")), σ (.n (val% «verify_sub» "fs4@1"))],
            [(v, dsObserve)]⟩ : Fs).nonceState nn) false 1] ++
          capOf ((⟨[σ (.n (val% «verify_sub» "fs0@1")), σ (.n (val% «verify_sub» "fs1@1")), σ (.n (val% «verify_sub» "fs2@1")), σ (.n (val% «verify_sub» "fs3@1")), σ (.n (val% «verify_sub» "fs4@1"))],
            [(v, dsObserve)]⟩ : Fs).nonceState nn) ++ [σ (.n (val% «verify_sub» "word0~9")) * gen ^ 2] ∧ next := by
  rw [vsOodT] at h
  simp only [holdsList_append] at h
  obtain ⟨⟨l283, hn⟩, h⟩ := (holds_fsNonceT _ _ _ _ _).1 h
  obtain ⟨⟨h286, h287⟩, h⟩ := (holds_zero2T _ _ _).1 h
  obtain ⟨hk, h⟩ := holds_atom1.1 h
  obtain ⟨hpow, h⟩ := gcInlineO_sound hκ hκw L (by decide) (winTabs_of_expWinTab hwin) h
  simp only [Stmt.HoldsList, Stmt.Holds, vsAlloc, vsConst, vsMul, vsCall,
    Atom.Holds, List.map_cons, List.map_nil, range8] at h
  obtain ⟨-, ⟨j, hj, hj278, hsp⟩, -, e311, m312, hom, hn'⟩ := h
  -- the nonce's permutation
  have hc := vs_oodPerm w268 w271 hn h286 h287 hk
  obtain ⟨S, hS⟩ : ∃ S, (vsRootFs σ).nonceState (σ (.n (val% «verify_sub» "s38.i0:fs_grind_squeeze.s0.e.s0.e.s0#0"))) = S := ⟨_, rfl⟩
  rw [hS] at hc
  have e288 : σ (.n (val% «verify_sub» "nxt[0]@3")) = cellsOfState S false 0 := congrFun hc 0
  have e289 : σ (.n (val% «verify_sub» "nxt[1]@3")) = cellsOfState S false 1 := congrFun hc 1
  have e296 : σ (.n (val% «verify_sub» "nxt[8]@3")) = cellsOfState S false 8 := congrFun hc 8
  have e297 : σ (.n (val% «verify_sub» "nxt[9]@3")) = cellsOfState S false 9 := congrFun hc 9
  have e298 : σ (.n (val% «verify_sub» "nxt[10]@3")) = cellsOfState S false 10 := congrFun hc 10
  have e299 : σ (.n (val% «verify_sub» "nxt[11]@3")) = cellsOfState S false 11 := congrFun hc 11
  have e300 : σ (.n (val% «verify_sub» "nxt[12]@3")) = cellsOfState S false 12 := congrFun hc 12
  have hcapS : [σ (.n (val% «verify_sub» "nxt[8]@3")), σ (.n (val% «verify_sub» "nxt[9]@3")), σ (.n (val% «verify_sub» "nxt[10]@3")), σ (.n (val% «verify_sub» "nxt[11]@3")), σ (.n (val% «verify_sub» "nxt[12]@3"))] = capOf S := by
    rw [capOf, e296, e297, e298, e299, e300]
  -- the grind
  have hok : powOk 15 (Keccak.lane ((vsRootFs σ).nonceState (σ (.n (val% «verify_sub» "s38.i0:fs_grind_squeeze.s0.e.s0.e.s0#0")))) 2) = true := by
    refine ((grindOk_iff (s := vsRootFs σ) (bits := 15) (by decide) (σ (.n (val% «verify_sub» "s38.i0:fs_grind_squeeze.s0.e.s0.e.s0#0")))).2 ?_).resolve_left
      (by decide)
    rw [hS, ← e289]
    exact hpow
  have hG := runsToG_grind (bits := Whir.oodGrindingBits) (by decide) (vsRootFs σ) (σ (.n (val% «verify_sub» "s38.i0:fs_grind_squeeze.s0.e.s0.e.s0#0"))) hok
  rw [hS] at hG
  have h303 : σ (.n (val% «verify_sub» "nxt[0]@3")) = challengeOf S := by rw [e288, Keccak.challengeOf_cells]
  -- the point
  have hj7 : j < 11 := by simpa [vsSqpNames] using hj
  have hjm : j = m - 20 := by
    rw [h278, gen_pow_eq_ofK] at hj278
    exact (gen_pow_inj (by omega) (by omega)
      (by rw [gen_pow_eq_ofK, gen_pow_eq_ofK]; exact hj278)).symm
  subst hjm
  rw [spfName_eq hm20 hm30 hj, vsRun356] at hsp
  obtain ⟨hz, hret⟩ := (squeeze_point_from_holds m (spf_mem hm20 hm30) L.read _ _).1 (hC _ _ _ hsp)
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hz hret
  rw [h303, hcapS] at hz
  rw [hcapS] at hret
  have hT : ((⟨capOf S, []⟩ : Fs).squeezeN k).2 =
      ⟨[σ (.n (val% «verify_sub» "fs0@1")), σ (.n (val% «verify_sub» "fs1@1")), σ (.n (val% «verify_sub» "fs2@1")), σ (.n (val% «verify_sub» "fs3@1")), σ (.n (val% «verify_sub» "fs4@1"))], []⟩ := by
    have hp := vs_squeezeN_pend k ⟨capOf S, []⟩ rfl
    revert hp hret
    generalize ((⟨capOf S, []⟩ : Fs).squeezeN k).2 = T
    obtain ⟨c, p⟩ := T
    rintro hp hret
    simp only at hp hret
    rw [hp, hret]
  -- the value and the bus grind's nonce
  obtain ⟨xs, hxl, hxc, hxo, nn, hnn, hrets⟩ :=
    (opening_message_holds (1, 1) (by decide) L.read _ _).1 (hC _ _ _ hom)
  dsimp only at hxl hnn hrets
  obtain ⟨v, rfl⟩ : ∃ v, xs = [v] := by
    match xs, hxl with
    | [v], _ => exact ⟨v, rfl⟩
  have e312 : σ (.n (val% «verify_sub» "word0~9")) = σ (.n (val% «verify_sub» "stream")) * gen ^ 11 := by rw [m312, e311, word_g11]
  refine ⟨challengeOf S :: ((⟨capOf S, []⟩ : Fs).squeezeN k).1, v, nn, ?_,
    by simp [vs_squeezeN_length], hz, hxo, l283, e312, hxc 0 (by simp), hnn rfl, ?_, hn'⟩
  · -- the run
    have h3 := (runsTo_readE ((⟨capOf S, []⟩ : Fs).squeezeN k).2 v).bind
      (f := fun value ↦ (pure (fun x ↦ eqEval (challengeOf S :: ((⟨capOf S, []⟩ : Fs).squeezeN k).1)
        x, value) : VerifierProgram StackClaim)) (runsTo_ret _ _)
    have h2 := (runsFromG_sampleN_succ k (capOf S) (challengeOf S)).bind
      (f := fun z ↦ do
        let value ← VerifierProgram.readScalar
        return ((fun x ↦ eqEval z x, value) : StackClaim)) h3
    have h1 := hG.bindFrom
      (f := fun _ ↦ do
        let z ← VerifierProgram.sampleChallenges (k + 1)
        let value ← VerifierProgram.readScalar
        return ((fun x ↦ eqEval z x, value) : StackClaim)) h2
    refine h1.of_eq rfl (by simp) rfl ?_
    rw [hT]
    simp [Fs.absorb, rateScalars]
  · rw [hrets]
    rfl

end
end LeanVM.Guest.B1.VerifySub

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

variable {C : CallRel} {rd : Reader} {σ : Val} {next : Prop} {kret : List E → Prop}

theorem vsGinvBus_mul : vsGinvBus * gen ^ 20 = 1 := by
  rw [show vsGinvBus = ofK (K.ofBits 14347465658197868555) by rw [vsGinvBus, word_eOfNat]; rfl,
    gen_pow_eq_ofK, ← ofK_mul,
    show K.ofBits 14347465658197868555 * Parameters.addressOfIndex 20 = 1 by decide +kernel]
  exact map_one (algebraMap K E)

theorem word_g13 : word 8192 0 = gen ^ 13 := by
  rw [show (8192 : ℕ) = 2 ^ 13 from rfl]; exact word_two_pow (by norm_num)

theorem vsBgName_eq {d : ℕ} (hd : d < 14) (h : d < vsBgNames.length) :
    vsBgNames[d] = busGrindName d := by
  interval_cases d <;> rfl

/-- Five words from `b`. -/
theorem vsRun5 (b : ℕ) : (vsRun b 5).map σ =
    [σ (.n b), σ (.n (b + 1)), σ (.n (b + 2)), σ (.n (b + 3)), σ (.n (b + 4))] := rfl

/-- One slot weight's squeeze and store. -/
def vsFpwBlk (i : ℕ) : List Stmt :=
  [vsPermT (vsFpwCap i) (387 + 13 * i), vsLd (387 + 13 * i) 386 (i + 1)]

/-- **The slot weights' squeezes**: after `n` of them the sponge's capacity is at `vsFpwCap n`,
and squeeze `i` is at `387 + 13 i`, stored at `fp_w[i + 1]`. -/
theorem fpw_loop (h8 : σ (.n (val% «verify_sub» "s3#0[1]")) = 0) (h9 : σ (.n (val% «verify_sub» "s3#0[2]")) = 0) (h10 : σ (.n (val% «verify_sub» "s3#0[3]")) = 0)
    (h11 : σ (.n (val% «verify_sub» "s3#0[4]")) = 0) : ∀ (n : ℕ) {nx : Prop},
    Stmt.HoldsList C rd σ ((List.range n).flatMap vsFpwBlk) nx kret →
      sqSt ⟨(vsRun 381 5).map σ, []⟩ n = ⟨(vsRun (vsFpwCap n) 5).map σ, []⟩ ∧
        (∀ i < n, (sqSt ⟨(vsRun 381 5).map σ, []⟩ i).squeeze.1 = σ (.n (387 + 13 * i)) ∧
          LoadHolds rd (σ (.n (val% «verify_sub» "fp_w"))) (i + 1) (σ (.n (387 + 13 * i)))) ∧ nx := by
  intro n
  induction n with
  | zero => exact fun h ↦ ⟨rfl, fun i hi ↦ absurd hi (by omega), h⟩
  | succ n ih =>
    intro nx h
    rw [List.range_succ, List.flatMap_append, holdsList_append] at h
    obtain ⟨hs, hi, h'⟩ := ih h
    rw [List.flatMap_singleton, vsFpwBlk, holds_cons1] at h'
    obtain ⟨hsq, h''⟩ := vsPermT_holds h8 h9 h10 h11 h'
    obtain ⟨hl, hn⟩ := holds_ld1.1 h''
    have hc : vsFpwCap (n + 1) = 387 + 13 * n + 8 := by
      simp only [vsFpwCap, Nat.add_one_ne_zero, ↓reduceIte]; omega
    refine ⟨?_, fun i hi' ↦ ?_, hn⟩
    · rw [sqSt, hs, hsq, hc, vsRun5]
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hi' with hi' | rfl
      · exact hi i hi'
      · refine ⟨?_, hl⟩
        rw [hs, hsq]

/-- **The bus challenges**. -/
theorem vsBusFpw_holds {κ : ℕ} (hκ : κ ≤ 32) (hκw : winTabBits ≤ κ) (L : MemoryImage κ)
    (hC : CallRel.Le C (coreProgram.Rel L.read)) (hwin : ExpWinTab L.read (σ (.n (val% «verify_sub» "g_squares"))))
    (h8 : σ (.n (val% «verify_sub» "s3#0[1]")) = 0) (h9 : σ (.n (val% «verify_sub» "s3#0[2]")) = 0) (h10 : σ (.n (val% «verify_sub» "s3#0[3]")) = 0) (h11 : σ (.n (val% «verify_sub» "s3#0[4]")) = 0)
    {μ : ℕ} (hμ : μ < 34) (h253 : σ (.n (val% «verify_sub» "g_bus_mu")) = gen ^ μ)
    {s : Fs} {nn : E}
    (hS : [σ (.n (val% «verify_sub» "word0")), σ (.n (val% «verify_sub» "pow_word")), σ (.n (val% «verify_sub» "fs0@2")), σ (.n (val% «verify_sub» "fs1@2")), σ (.n (val% «verify_sub» "fs2@2")), σ (.n (val% «verify_sub» "fs3@2")), σ (.n (val% «verify_sub» "fs4@2"))] =
      [cellsOfState (s.nonceState nn) false 0, cellsOfState (s.nonceState nn) false 1] ++
        capOf (s.nonceState nn))
    (h : Stmt.HoldsList C L.read σ (vsBusGrindT ++ vsFpwT) next kret) :
    20 ≤ μ ∧ ∃ weights : List E, weights.length = 16 ∧ ReadsAt L.read (σ (.n (val% «verify_sub» "fp_w"))) weights ∧
      RunsTo (busChallenges μ) s [nn] (weights, σ (.n (val% «verify_sub» "nxt[0]@19")))
        ⟨[σ (.n (val% «verify_sub» "nxt[8]@19")), σ (.n (val% «verify_sub» "nxt[9]@19")), σ (.n (val% «verify_sub» "nxt[10]@19")), σ (.n (val% «verify_sub» "nxt[11]@19")), σ (.n (val% «verify_sub» "nxt[12]@19"))], []⟩ ∧ next := by
  have hκ6 : 6 ≤ κ := by simp only [winTabBits] at hκw; omega
  rw [holdsList_append, vsBusGrindT, holdsList_append, holdsList_append] at h
  simp only [Stmt.HoldsList, Stmt.Holds, vsConst, vsMul, vsRange, Atom.Holds] at h
  obtain ⟨e321, m322, e323, r322, h⟩ := h
  obtain ⟨h328, h⟩ := vsTabsT_holds h
  simp only [List.map_cons, List.map_nil] at h
  obtain ⟨⟨j, hj, hj322, hbg⟩, h⟩ := h
  -- the depth
  obtain ⟨e, he, h322⟩ := rc_pow hκ L (a := 13) (by norm_num) (by rw [e323, word_g13]) r322
  have hμe : μ = e + 20 := by
    have h1 : gen ^ (e + 20) = gen ^ μ := by
      rw [pow_add, ← h322, m322, h253, e321, mul_assoc, vsGinvBus_mul, mul_one]
    exact (gen_pow_inj (by omega) (by omega) h1).symm
  have hje : j = e := by
    rw [h322, gen_pow_eq_ofK] at hj322
    exact (gen_pow_inj (by simp [vsBgNames] at hj; omega) (by omega)
      (by rw [gen_pow_eq_ofK, gen_pow_eq_ofK]; exact hj322.symm))
  subst hje
  -- the grind
  rw [vsBgName_eq (by omega) hj] at hbg
  have hwt : WinTabs L.read (σ (.n (val% «verify_sub» "done~2"))) := by rw [h328]; exact winTabs_of_expWinTab hwin
  obtain ⟨-, hpow⟩ := (bus_grind_check_holds j (List.mem_range.2 (by omega)) hκ hκw L _ _ hwt _).1
    (hC _ _ _ hbg)
  have hbits : busGrindBits j = busGrindingBits μ := by
    rw [busGrindBits, show busMinMu + j = μ by simp only [busMinMu]; omega]
  have hb0 : busGrindingBits μ ≠ 0 := by rw [← hbits, busGrindBits_eq]; omega
  simp only [List.cons_append, List.nil_append, List.cons.injEq] at hS
  obtain ⟨e313, e314, ecap⟩ := hS
  have hok : powOk (busGrindingBits μ) (Keccak.lane (s.nonceState nn) 2) = true :=
    ((grindOk_iff (s := s) hb0 nn).2 (by rw [← e314, ← hbits]; exact hpow)).resolve_left hb0
  obtain ⟨S, hSd⟩ : ∃ S, s.nonceState nn = S := ⟨_, rfl⟩
  have hG := runsToG_grind hb0 s nn hok
  rw [hSd] at hG e313 ecap
  -- the slot weights
  rw [vsFpwT, holdsList_append, holdsList_append, holdsList_append,
    show (List.range 5) = [0, 1, 2, 3, 4] from rfl] at h
  simp only [List.map_cons, List.map_nil, Stmt.HoldsList, Stmt.Holds, vsCopy, vsAlloc, vsLd,
    Atom.Holds] at h
  obtain ⟨c0, c1, c2, c3, c4, -, l312, hL⟩ := h
  obtain ⟨hs15, hsq, hL'⟩ := fpw_loop h8 h9 h10 h11 15 hL
  obtain ⟨hβ, hn⟩ := vsPermT_holds h8 h9 h10 h11 hL'
  have hcap : capOf S = (vsRun 381 5).map σ := by
    rw [← ecap]
    show _ = [σ (.n (val% «verify_sub» "sp[0]@2")), σ (.n (val% «verify_sub» "sp[1]@2")), σ (.n (val% «verify_sub» "sp[2]@2")), σ (.n (val% «verify_sub» "sp[3]@2")), σ (.n (val% «verify_sub» "sp[4]@2"))]
    rw [c0, c1, c2, c3, c4]
  have hT : ((⟨capOf S, []⟩ : Fs).squeezeN 15).2 = ⟨(vsRun 577 5).map σ, []⟩ := by
    rw [hcap, squeezeN_eq]
    exact hs15
  have hβ' : ((⟨capOf S, []⟩ : Fs).squeezeN 15).2.squeeze =
      (σ (.n (val% «verify_sub» "nxt[0]@19")), ⟨[σ (.n (val% «verify_sub» "nxt[8]@19")), σ (.n (val% «verify_sub» "nxt[9]@19")), σ (.n (val% «verify_sub» "nxt[10]@19")), σ (.n (val% «verify_sub» "nxt[11]@19")), σ (.n (val% «verify_sub» "nxt[12]@19"))], []⟩) := by
    rw [hT]; exact hβ
  have hW : ((⟨capOf S, []⟩ : Fs).squeezeN 15).1 =
      (List.range 15).map fun x ↦ (sqSt ⟨(vsRun 381 5).map σ, []⟩ x).squeeze.1 := by
    rw [hcap, squeezeN_eq]
  refine ⟨by omega, challengeOf S :: ((⟨capOf S, []⟩ : Fs).squeezeN 15).1,
    by simp [vs_squeezeN_length], ?_, ?_, hn⟩
  · rw [hW]
    intro k hk
    rcases k with _ | i
    · simp only [List.getElem_cons_zero]
      rw [Keccak.challengeOf_cells, ← e313]
      exact l312
    · simp only [List.length_cons, List.length_map, List.length_range] at hk
      simp only [List.getElem_cons_succ, List.getElem_map, List.getElem_range]
      rw [(hsq i (by omega)).1]
      exact (hsq i (by omega)).2
  · have hR := ((runsTo_sampleE ((⟨capOf S, []⟩ : Fs).squeezeN 15).2).bind
      (f := fun beta ↦ (pure (challengeOf S :: ((⟨capOf S, []⟩ : Fs).squeezeN 15).1, beta) :
        VerifierProgram (List E × E))) (runsTo_ret _ _))
    rw [hβ'] at hR
    have h2 := (runsFromG_sampleN_succ 15 (capOf S) (challengeOf S)).bind
      (f := fun weights ↦ VerifierProgram.sampleChallenge.bind fun beta ↦
        VerifierProgram.ret (weights, beta)) hR
    have h1 := hG.bindFrom (f := fun _ ↦ (VerifierProgram.sampleChallenges (2 ^ busBits)).bind
      fun weights ↦ VerifierProgram.sampleChallenge.bind fun beta ↦
        VerifierProgram.ret (weights, beta)) h2
    exact h1.of_eq rfl (by simp) rfl rfl

end
end LeanVM.Guest.B1.VerifySub
