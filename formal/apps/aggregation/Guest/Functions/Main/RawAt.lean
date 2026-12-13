/-
  Guest.Functions.Main.RawAt

  `main`'s raw-signature loop `main_loop2` (leanXMSS) in the uniform placed form, over the raw
  signatures' honest data; the leanSPHINCS raw signatures' data (`main_loop3`).
-/

module

public import Guest.Functions.Main.RawCChk
public import Guest.Functions.Main.Loops2
public import Guest.Lift.XmssLeaf
public import Guest.Memory.LiftPure
public import Guest.Functions.Da.AtBase
import Guest.Functions.Digest.CoverComplete
public import Guest.Data.NameStrings
import Guest.ValRef
import Guest.Data.ValNames.main_loop2
public import Guest.Functions.Sig.InterfaceP
public import Guest.Functions.Sig.XmssComplete
import Guest.Functions.Sig.ClaimRaw
import Guest.Functions.Sig.XmssVerify
import Guest.Functions.Common.Find
import Guest.Functions.Digest.LoopComplete
import Guest.Functions.Digest.Range
import Guest.Memory.GuestWf
import Guest.Value.Bits
import Guest.Value.FieldBits
import Common.KernelRfl
import Guest.StmtsAppend
import Mathlib.Tactic.Ring

/-!
# The raw-signature loops, placed

`RawXData nrx X cv tb bb Lin`: per raw leanXMSS signature `i < nrx`, its slot below `X` (the
leanXMSS region's size), the public key, message and signature (verifying), and on every memory
defined below `2^23` holding the caller's words `Lin`: the coverage word at `cv + slot i` is
`g^i`, the claim's cells at `tb + CLAIM_CELLS · slot i`, the window table at `bb`; those
words are among `Lin`'s.
`RawSData nrs Y X nrx cv tb bb Lin`: per raw leanSPHINCS signature `j < nrs`, its slot below `Y`,
the coverage word at `cv + X + slot j` is `g^(nrx + j)`, the claim at `tb + CLAIM_CELLS · slot j`,
the window table at `bb`.

`main_loop2` places nothing (`raw3_pure`: its prelude and epilogue by evaluation, its inline
leanXMSS check `Sig.xSeg` a leaf); on such a memory it runs by a tree loading from `Lin` only
(`rawX_relIn`, by induction from the last iteration and `relIn_of_walk`), from every counter below
the count, with the arguments `main` passes (`l2ArgsAt`).

An iteration (`rawX_step`) starts from `l2σ`, every value outside the check (parameters, prelude
`l2PreT`, epilogue `l2PostT`: `lean_ethereum.py`); the check's completeness
(`Sig.verify_lean_xmss_complete`) changes only its own values, `xLo ..< xHi`, so the prelude and
the epilogue still hold (`offSeg`); its loads are the cover word, the claim's words and the window table's
(`l2_loads`, by `Lift.loop2Seg_leafOk` for the check, `Sig.xHonest_tab` for the table's pointers),
its one call the next iteration (`l2_relIn_of_body`).
-/

namespace LeanVM.Guest.Functions.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
  Common.Parameters
open Common.Parameters
open Common.Parameters (gen)
open LeanVM.Guest.Functions.Digest
open LeanVM.Guest.Functions (LowDef)
open LeanVM.Guest.Functions.Da (limb0_gen_pow_mul)
open Common

@[expose] public section

/-! ## The data -/

/-- **The raw leanXMSS signatures' honest data.** -/
structure RawXData (nrx X cv tb bb : ℕ) (Lin : Layout) where
  slot : ℕ → ℕ
  pk : ℕ → LeanXmss.PublicKeyFields
  msg : ℕ → HashSig.Message
  sig : ℕ → LeanXmss.SignatureFields
  slot_lt : ∀ i < nrx, slot i < X
  verify : ∀ i < nrx,
    LeanXmss.verifyWithKeccak (pk i).toPublicKey (msg i) (sig i).toSignature = true
  cover : ∀ rd, LowDef 23 rd → MemL rd Lin → ∀ i < nrx, LoadHolds rd (gen ^ cv) (slot i) (gen ^ i)
  claim : ∀ rd, LowDef 23 rd → MemL rd Lin → ∀ i < nrx,
    Sig.ClaimAt rd (gen ^ (tb + claimCells * slot i))
      (Node.LeanXmssClaim.toClaim ((pk i).toPublicKey, msg i))
  bytes : ∀ rd, LowDef 23 rd → MemL rd Lin → Sig.ByteBits rd (gen ^ bb)
  regCover : ∀ i < nrx, RegionL Lin (cv + slot i)
  regClaim : ∀ i < nrx, ∀ k < claimCells, RegionL Lin (tb + claimCells * slot i + k)
  regBytes : ∀ v < 256, RegionL Lin (bb + v)

/-- **The raw leanSPHINCS signatures' honest data.** -/
structure RawSData (nrs Y X nrx cv tb bb : ℕ) (Lin : Layout) where
  slot : ℕ → ℕ
  pk : ℕ → Sphincs.PublicKey
  msg : ℕ → HashSig.Message
  sig : ℕ → Sphincs.Signature
  slot_lt : ∀ j < nrs, slot j < Y
  verify : ∀ j < nrs, Sphincs.verifyWithKeccak (pk j) (msg j) (sig j) = true
  cover : ∀ rd, LowDef 23 rd → MemL rd Lin → ∀ j < nrs,
    LoadHolds rd (gen ^ cv) (X + slot j) (gen ^ (nrx + j))
  claim : ∀ rd, LowDef 23 rd → MemL rd Lin → ∀ j < nrs,
    Sig.ClaimAt rd (gen ^ (tb + claimCells * slot j))
      (Node.LeanSphincsClaim.toClaim (pk j, msg j))
  bytes : ∀ rd, LowDef 23 rd → MemL rd Lin → Sig.ByteBits rd (gen ^ bb)
  regCover : ∀ j < nrs, RegionL Lin (cv + (X + slot j))
  regClaim : ∀ j < nrs, ∀ k < claimCells, RegionL Lin (tb + claimCells * slot j + k)
  regBytes : ∀ v < 256, RegionL Lin (bb + v)

/-! ## Shared -/

theorem low_read {rd : Reader} (hl : LowDef 23 rd) {e : ℕ} (he : e < 2 ^ 23) :
    LoadHolds rd (gen ^ e) 0 ((rd (addressOfIndex e)).getD 0) := by
  rw [gen_pow_eq_ofK]; exact Functions.loadHolds_low hl he

theorem guard_taken {i n : ℕ} (hn : n < 2 ^ 34) (hi : i + 1 ≤ n) :
    decide (gen ^ i * word 2 0 + gen ^ n ≠ 0) = decide (i + 1 ≠ n) := by
  rw [word_gen, gen_pow_mul_gen]
  refine decide_eq_decide.mpr ⟨fun h he => h (by rw [he]; exact e_add_eq_zero_iff.mpr rfl),
    fun h he => h ?_⟩
  exact gen_pow_inj' (by omega) (by omega) (e_add_eq_zero_iff.mp he)

theorem out_seq_assoc' : ∀ (o k l : Out), (o.seq k).seq l = o.seq (k.seq l)
  | .fall es, .fall es', l => by cases l <;> simp [Out.seq, Out.pre, List.append_assoc]
  | .fall es, .ret es' vs, l => by simp [Out.seq, Out.pre]
  | .fall es, .stuck, l => by simp [Out.seq, Out.pre]
  | .ret es vs, k, l => by simp [Out.seq]
  | .stuck, k, l => by simp [Out.seq]

theorem walk_append' (σ : Val) : ∀ (l l' : List Stmt), walk σ (l ++ l') = (walk σ l).seq (walk σ l')
  | [], l' => by
      rw [List.nil_append, walk]
      cases walk σ l' <;> simp [Out.seq, Out.pre]
  | s :: l, l' => by rw [List.cons_append, walk, walk, walk_append' σ l l', out_seq_assoc']

/-! ## `main_loop2` -/

theorem find_loop2' : coreProgram.find? fn_idx% «main_loop2» = some fn% «main_loop2» :=
  coreProgram_find?_at (j := idx% «main_loop2») rfl

theorem l2_params : (fn% «main_loop2»).params = (List.range 6).map V.n := by decide +kernel

/-- `main_loop2`'s prelude (`l2Pre`): the slot hinted, range-checked below the region,
`cover[g^s] = x`, the signer `lx_table · g^(5s)`. -/
def l2PreT : List Stmt := [
  .atom (.hint (.witness "raw_index" (.stack [.n (val% «main_loop2» "idx")]))),
  .atom (.const (.n (val% «main_loop2» "s1#0")) (word 9223372036854775821 0)),
  .atom (.mul (.n (val% «main_loop2» "s1#1")) (.n (val% «main_loop2» "lx_slots_g")) (.n (val% «main_loop2» "s1#0"))),
  .atom (.rangeCheck (.n (val% «main_loop2» "idx")) (.n (val% «main_loop2» "s1#2")) (.n (val% «main_loop2» "s1#3"))
    (.n (val% «main_loop2» "s1#4")) (.n (val% «main_loop2» "s1#1"))),
  .atom (.mul (.n (val% «main_loop2» "s2#0")) (.n (val% «main_loop2» "cover")) (.n (val% «main_loop2» "idx"))),
  .atom (.load (.n (val% «main_loop2» "xi")) (.n (val% «main_loop2» "s2#0")) 0),
  .atom (.mul (.n (val% «main_loop2» "s3#0")) (.n (val% «main_loop2» "idx")) (.n (val% «main_loop2» "idx"))),
  .atom (.mul (.n (val% «main_loop2» "s3#1")) (.n (val% «main_loop2» "s3#0")) (.n (val% «main_loop2» "s3#0"))),
  .atom (.mul (.n (val% «main_loop2» "s3#2")) (.n (val% «main_loop2» "s3#1")) (.n (val% «main_loop2» "idx"))),
  .atom (.mul (.n (val% «main_loop2» "s3#3")) (.n (val% «main_loop2» "lx_table")) (.n (val% «main_loop2» "s3#2")))]

/-- `main_loop2`'s epilogue (`l2Post`): the next counter and the self-call. -/
def l2PostT : List Stmt := [
  .atom (.const (.n (val% «main_loop2» "s5#0")) (word 2 0)),
  .atom (.mul (.n (val% «main_loop2» "s5#1")) (.n (val% «main_loop2» "xi")) (.n (val% «main_loop2» "s5#0"))),
  .atom (.add (.n (val% «main_loop2» "s5#2")) (.n (val% «main_loop2» "s5#1")) (.n (val% «main_loop2» "bound"))),
  .atom (.const (.n (val% «main_loop2» "s5#3")) (word 2 0)),
  .atom (.mul (.n (val% «main_loop2» "s5#4")) (.n (val% «main_loop2» "xi")) (.n (val% «main_loop2» "s5#3"))),
  .callIf (.n (val% «main_loop2» "s5#2")) fn_idx% «main_loop2»
    [.n (val% «main_loop2» "s5#4"), .n (val% «main_loop2» "bound"), .n (val% «main_loop2» "lx_slots_g"),
      .n (val% «main_loop2» "cover"), .n (val% «main_loop2» "lx_table"), .n (val% «main_loop2» "tabs")],
  .ret []]

theorem l2Pre_eq : l2Pre = l2PreT := by kernel_rfl

theorem l2Post_eq : l2Post = l2PostT := by kernel_rfl

theorem l2Seg_eq : l2Seg = Sig.xSeg := rfl

/-- The arguments `main` passes `main_loop2` at the counter `g^i`. -/
def l2ArgsAt (i nrx X cv tb bb : ℕ) : List E :=
  [gen ^ i, gen ^ nrx, gen ^ X, gen ^ cv, gen ^ tb, gen ^ bb]

/-- `main_loop2`'s valuation at the counter `g^i`, outside the check (`xLo ..< xHi`): its
parameters, its prelude's values (slot `s`, its range check, the cover word's pointer, the
signer `lx_table · (g^s)^2`), its epilogue's (the next counter and the self-call's guard). -/
noncomputable def l2σ (rd : Reader) (i nrx X cv tb bb s : ℕ) : Val := fun v =>
  if v.idx < 6 then [gen ^ i, gen ^ nrx, gen ^ X, gen ^ cv, gen ^ tb, gen ^ bb].getD v.idx 0
  else if v.idx < Sig.xLo then
    [gen ^ s, ginvW, gen ^ X * ginvW, gen ^ (X - 1 - s), (rd (addressOfIndex s)).getD 0,
      (rd (addressOfIndex (X - 1 - s))).getD 0, gen ^ cv * gen ^ s, gen ^ s * gen ^ s,
      gen ^ s * gen ^ s * (gen ^ s * gen ^ s), gen ^ s * gen ^ s * (gen ^ s * gen ^ s) * gen ^ s,
      gen ^ tb * (gen ^ s * gen ^ s * (gen ^ s * gen ^ s) * gen ^ s)].getD (v.idx - 6) 0
  else if Sig.xHi ≤ v.idx then
    [word 2 0, gen ^ i * word 2 0, gen ^ i * word 2 0 + gen ^ nrx, word 2 0,
      gen ^ i * word 2 0].getD (v.idx - Sig.xHi) 0
  else 0

theorem l2σ_params (rd : Reader) (i nrx X cv tb bb s : ℕ) :
    (fn% «main_loop2»).params.map (l2σ rd i nrx X cv tb bb s) = l2ArgsAt i nrx X cv tb bb := by
  rw [l2_params]; rfl

/-- The values of a block lie off the check's, `xLo ..< xHi`. -/
def offSeg (ss : List Stmt) : Bool :=
  (Stmt.valsList ss).all fun v => decide (v.idx < Sig.xLo) || decide (Sig.xHi ≤ v.idx)

/-- `main_loop2`'s epilogue holds at `l2σ`, the self-call's next iteration in `C`. -/
theorem l2Post_holds {C : CallRel} {rd : Reader} {i nrx X cv tb bb s : ℕ} (hnrx : nrx < 2 ^ 34)
    (hi : i < nrx) (hnext : i + 1 < nrx → C fn_idx% «main_loop2» (l2ArgsAt (i + 1) nrx X cv tb bb) []) :
    Stmt.HoldsList C rd (l2σ rd i nrx X cv tb bb s) l2PostT False (fun rs => rs = []) := by
  simp only [l2PostT, Stmt.HoldsList, Stmt.Holds, Atom.Holds, List.map_cons, List.map_nil, l2σ,
    Sig.xLo, Sig.xHi]
  simp only [Nat.reduceLT, Nat.reduceLeDiff, Nat.reduceSub, ite_false, ite_true,
    List.getD_cons_zero, List.getD_cons_succ, le_refl, true_and, and_true]
  refine ⟨by rw [word_gen, gen_pow_mul_gen]; exact gen_pow_add_isInK _ _, fun hne => ?_⟩
  have hne' := of_decide_eq_true ((guard_taken hnrx (by omega)).symm.trans (decide_eq_true hne))
  have := hnext (by omega)
  rw [l2ArgsAt] at this
  rw [word_gen, gen_pow_mul_gen]
  exact this

/-- `main_loop2`'s prelude holds at `l2σ`: the slot's range check, the cover word. -/
theorem l2Pre_holds {C : CallRel} {nrx X cv tb bb : ℕ} {Lin : Layout} (D : RawXData nrx X cv tb bb Lin)
    (hX : X ≤ 2 ^ 23) {rd : Reader} (hl : LowDef 23 rd) (hL : MemL rd Lin) {i : ℕ} (hi : i < nrx)
    {next : Prop} (hn : next) :
    Stmt.HoldsList C rd (l2σ rd i nrx X cv tb bb (D.slot i)) l2PreT next (fun rs => rs = []) := by
  have hs := D.slot_lt i hi
  simp only [l2PreT, Stmt.HoldsList, Stmt.Holds, Atom.Holds, l2σ, Sig.xLo]
  simp only [Nat.reduceLT, Nat.reduceSub, ite_false, ite_true,
    List.getD_cons_zero, List.getD_cons_succ, true_and]
  refine ⟨⟨low_read hl (by omega), ?_, low_read hl (by omega)⟩, ?_, hn⟩
  · rw [gen_pow_mul_ginv (by omega), ← pow_add]; congr 1; omega
  · rw [loadHolds_mul_gen_pow, Nat.add_zero]; exact D.cover rd hl hL i hi

/-- The loads of `main_loop2`'s body (`fn`, its check `S` kept abstract, so that no step evaluates
the walk): the cover word, the claim and the window table. -/
theorem l2_loads {Lin : Layout} {σ : Val} {c p bb : ℕ} {fn : Fn} {S : List Stmt}
    (hb : fn.body = l2PreT ++ (S ++ l2PostT)) (hleaf : Lift.Stmt.leafOkList Lift.segLoad S = true)
    (hcv : σ (.n (val% «main_loop2» "s2#0")) = gen ^ c)
    (hsg : σ Sig.xSigner = gen ^ p) (hc : RegionL Lin c) (hp : ∀ k < claimCells, RegionL Lin (p + k))
    (ht : ∀ k ∈ Lift.l2TabPtrs, ∃ v < 256, σ (.n k) = gen ^ (bb + v)) (hr : ∀ v < 256, RegionL Lin (bb + v)) :
    (walk σ fn.body).All fun e => ∀ A, e.loadAddr? σ = some A →
      ∃ k, A = addressOfIndex k ∧ RegionL Lin k := by
  rw [hb, walk_append', walk_append']
  refine Out.all_seq (Out.all_seq ?_ ?_) ?_
  · simp only [l2PostT, walk, walk1, Out.seq, Out.pre]
    split_ifs <;> simp [Out.All, Ev.loadAddr?]
  · have hw := Lift.walk_leafOk (σ := σ) S hleaf
    have hP : ∀ e, Lift.EvLeafOk Lift.segLoad e → ∀ A, e.loadAddr? σ = some A →
        ∃ k, A = addressOfIndex k ∧ RegionL Lin k := by
      intro e hok A hA
      rcases Lift.loads_seg (σ := σ) (es := [e])
        (fun e' he' => by rw [List.mem_singleton.mp he']; exact hok) A
        (by simp [loadAddrs, hA]) with ⟨off, hoff, rfl⟩ | ⟨k, hk, rfl⟩
      · exact ⟨p + off, by rw [show σ (.n (val% «main_loop2» "s3#3")) = gen ^ p from hsg,
          limb0_gen_pow_mul], hp off hoff⟩
      · obtain ⟨v, hv, e⟩ := ht k hk
        exact ⟨bb + v, by rw [e, ← Nat.add_zero (bb + v), ← limb0_gen_pow_mul, Nat.add_zero], hr v hv⟩
    cases hwx : walk σ S with
    | fall es => rw [hwx] at hw; exact fun e he => hP e (hw e he)
    | ret es vs => rw [hwx] at hw; exact fun e he => hP e (hw e he)
    | stuck => trivial
  · simp only [l2PreT, walk, walk1, Out.seq, Out.pre, Out.All, List.append_nil, List.singleton_append]
    intro e he
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [Ev.loadAddr?, Option.some.injEq, reduceCtorEq, false_imp_iff, forall_const]
    intro A hA
    refine ⟨c, ?_, hc⟩
    rw [← hA, hcv, limb0_gen_pow_mul]; rfl

/-- `main_loop2`'s relation in the region from a run of its body there, loading from the region. -/
theorem l2_relIn_of_body {rd : Reader} {R : ℕ → Prop} {σ : Val} {args : List E} {fn : Fn}
    (hf : coreProgram.find? fn_idx% «main_loop2» = some fn) (hpar : fn.params.map σ = args)
    (hbody : Stmt.HoldsList (coreProgram.RelIn rd R) rd σ fn.body False (fun rs => rs = []))
    (hall : (walk σ fn.body).All fun e => ∀ A, e.loadAddr? σ = some A →
      ∃ k, A = addressOfIndex k ∧ R k) :
    coreProgram.RelIn rd R fn_idx% «main_loop2» args [] := by
  have hsat := walk_sat (P := coreProgram) fn.body
    (coreProgram_wf fn (List.mem_of_find?_eq_some hf)) hbody
  cases hw : walk σ fn.body with
  | fall es => rw [hw] at hsat; exact hsat.2.elim
  | stuck => rw [hw] at hsat; exact hsat.elim
  | ret es vs =>
    rw [hw] at hsat hall
    obtain ⟨hok, hr⟩ := hsat
    refine relIn_of_walk coreProgram_wf hf hpar hw hr (fun e he => (hok e he).1)
      (fun A hA => ?_) (fun c hc ht => ?_)
    · obtain ⟨e, he, hea⟩ := List.mem_filterMap.mp hA
      exact hall e he A hea
    · obtain ⟨e, he, hec⟩ := List.mem_filterMap.mp hc
      cases e with
      | call f args rets =>
        simp only [Ev.call?, Option.some.injEq] at hec
        subst hec
        exact (hok _ he).2 f args rets rfl
      | skip f args =>
        simp only [Ev.call?, Option.some.injEq] at hec
        subst hec
        cases ht
      | _ => simp [Ev.call?] at hec

theorem l2TabPtrs_eq : Lift.l2TabPtrs = Sig.xTabPtrs := rfl

/-- **The window table's pointers at the check's honest names** are its words below `256`. -/
theorem l2_tabs {rd : Reader} {i nrx X cv tb bb s : ℕ} {σ' : Val} {pk : LeanXmss.PublicKeyFields}
    {m : HashSig.Message} {sig : LeanXmss.SignatureFields}
    (hv : Id.run (LeanXmss.Verification.verifyFields (m := Id) keccakF1600 pk m sig) = true)
    (hσ' : σ' = Sig.xPatch (l2σ rd i nrx X cv tb bb s) (Sig.xHonest rd (l2σ rd i nrx X cv tb bb s Sig.xBb)
      (l2σ rd i nrx X cv tb bb s Sig.xSigner) pk m sig)) :
    ∀ k ∈ Lift.l2TabPtrs, ∃ v < 256, σ' (.n k) = gen ^ (bb + v) := by
  intro k hk
  obtain ⟨v, hv', e⟩ := Sig.xHonest_tab (rd := rd) (bb := l2σ rd i nrx X cv tb bb s Sig.xBb)
    (p := l2σ rd i nrx X cv tb bb s Sig.xSigner) hv k (by rwa [← l2TabPtrs_eq])
  refine ⟨v, hv', ?_⟩
  have hk' : Sig.xLo ≤ k ∧ k < Sig.xHi := by
    simp only [Lift.l2TabPtrs, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl <;> decide
  rw [hσ', Sig.xPatch, ite_eq_left ⟨rfl, rfl, hk'.1, hk'.2⟩, e, pow_add]
  rfl

/-- **One iteration of `main_loop2` loads from the caller's words**, given the next one's. -/
theorem rawX_step {nrx X cv tb bb : ℕ} {Lin : Layout}
    (D : RawXData nrx X cv tb bb Lin) (hX : X ≤ 2 ^ 23) (hnrx : nrx < 2 ^ 34) {rd : Reader}
    (hl : LowDef 23 rd) (hL : MemL rd Lin) {i : ℕ} (hi : i < nrx)
    (hnext : i + 1 < nrx →
      coreProgram.RelIn rd (RegionL Lin) fn_idx% «main_loop2» (l2ArgsAt (i + 1) nrx X cv tb bb) []) :
    coreProgram.RelIn rd (RegionL Lin) fn_idx% «main_loop2» (l2ArgsAt i nrx X cv tb bb) [] := by
  have hs := D.slot_lt i hi
  have hsg : l2σ rd i nrx X cv tb bb (D.slot i) Sig.xSigner = gen ^ (tb + claimCells * D.slot i) := by
    show gen ^ tb * (gen ^ D.slot i * gen ^ D.slot i * (gen ^ D.slot i * gen ^ D.slot i) * gen ^ D.slot i) = _
    simp only [← pow_add]
    congr 1; simp only [claimCells]; ring
  have hv := (Sig.xmss_verifyFields_iff _ _ _).mpr ((Sig.xmss_verify_iff _ _ _).mp (D.verify i hi))
  have hc : Sig.ClaimAt rd (l2σ rd i nrx X cv tb bb (D.slot i) Sig.xSigner)
      (Sig.lxRaw (Node.LeanXmssClaim.cells ((D.pk i).toPublicKey, D.msg i))) := by
    rw [hsg, Sig.lxRaw_cells]; exact D.claim rd hl hL i hi
  have hbb : Sig.ByteBits rd (l2σ rd i nrx X cv tb bb (D.slot i) Sig.xBb) := D.bytes rd hl hL
  obtain ⟨σ', hext, ⟨hσ', -⟩, hseg⟩ := Sig.verify_lean_xmss_complete (C := coreProgram.RelIn rd (RegionL Lin))
    (fun j hj => hl j (by omega)) hbb hc hv
  have hoff : ∀ ss, offSeg ss = true →
      ∀ v ∈ Stmt.valsList ss, l2σ rd i nrx X cv tb bb (D.slot i) v = σ' v := by
    intro ss h v hv
    have := List.all_eq_true.mp h v hv
    refine (hext v fun k h1 h2 e => ?_).symm
    subst e
    simp only [Bool.or_eq_true, decide_eq_true_eq] at this
    simp only [Sig.xLo, Sig.xHi] at h1 h2 this
    omega
  have hpar : (fn% «main_loop2»).params.map σ' = l2ArgsAt i nrx X cv tb bb := by
    rw [← l2σ_params rd i nrx X cv tb bb (D.slot i), l2_params, List.map_map, List.map_map]
    refine List.map_congr_left fun k hk => ?_
    simp only [Function.comp_apply]
    exact hext.apply (Or.inl (by simp only [List.mem_range] at hk; simp only [Sig.xLo]; omega))
  have hpost := (Sig.holdsList_congr _ (hoff _ (by decide +kernel)) _ _).mp
    (l2Post_holds (C := coreProgram.RelIn rd (RegionL Lin)) (rd := rd) (X := X) (cv := cv)
      (tb := tb) (s := D.slot i) hnrx hi hnext)
  have hpre := (Sig.holdsList_congr _ (hoff _ (by decide +kernel)) _ _).mp
    (l2Pre_holds (C := coreProgram.RelIn rd (RegionL Lin)) D hX hl hL hi
      (next := Stmt.HoldsList (coreProgram.RelIn rd (RegionL Lin)) rd σ' (Sig.xSeg ++ l2PostT)
        False (fun rs => rs = [])) (by rw [holdsList_append]; exact hseg _ _ hpost))
  have hbody : Stmt.HoldsList (coreProgram.RelIn rd (RegionL Lin)) rd σ' (fn% «main_loop2»).body
      False (fun rs => rs = []) := by
    rw [loop2_split, l2Pre_eq, l2Post_eq, l2Seg_eq]
    generalize Sig.xSeg = S at hpre
    rw [holdsList_append]
    exact hpre
  have h1 : σ' (.n (val% «main_loop2» "s2#0")) = gen ^ (cv + D.slot i) := by
    rw [hext.apply (k := val% «main_loop2» "s2#0") (by simp only [Sig.xLo]; omega)]
    show gen ^ cv * gen ^ D.slot i = _; rw [← pow_add]
  have h2 : σ' Sig.xSigner = gen ^ (tb + claimCells * D.slot i) := by
    rw [show Sig.xSigner = .n (val% «main_loop2» "s3#3") from rfl,
      hext.apply (k := val% «main_loop2» "s3#3") (by simp only [Sig.xLo]; omega)]
    exact hsg
  have hfb : (fn% «main_loop2»).body = l2PreT ++ (l2Seg ++ l2PostT) := by
    rw [loop2_split, l2Pre_eq, l2Post_eq]
  have hS : Lift.Stmt.leafOkList Lift.segLoad l2Seg = true := Lift.loop2Seg_leafOk
  have hf := find_loop2'
  generalize fn% «main_loop2» = fn at hf hfb hpar hbody
  generalize l2Seg = S at hfb hS
  exact l2_relIn_of_body hf hpar hbody
    (l2_loads hfb hS h1 h2 (D.regCover i hi) (D.regClaim i hi) (l2_tabs hv hσ') D.regBytes)

/-- **`main_loop2` loads from the caller's words**, from every counter below the count. -/
theorem rawX_relIn {nrx X cv tb bb : ℕ} {Lin : Layout}
    (D : RawXData nrx X cv tb bb Lin) (hX : X ≤ 2 ^ 23) (hnrx : nrx < 2 ^ 34) {rd : Reader}
    (hl : LowDef 23 rd) (hL : MemL rd Lin) :
    ∀ i < nrx, coreProgram.RelIn rd (RegionL Lin) fn_idx% «main_loop2»
      [gen ^ i, gen ^ nrx, gen ^ X, gen ^ cv, gen ^ tb, gen ^ bb] [] := by
  have key : ∀ t i, i + 1 + t = nrx →
      coreProgram.RelIn rd (RegionL Lin) fn_idx% «main_loop2» (l2ArgsAt i nrx X cv tb bb) [] := by
    intro t
    induction t with
    | zero => intro i hi; exact rawX_step D hX hnrx hl hL (by omega) fun h => absurd h (by omega)
    | succ t ih =>
      intro i hi; exact rawX_step D hX hnrx hl hL (by omega) fun _ => ih (i + 1) (by omega)
  intro i hi
  exact key (nrx - i - 1) i (by omega)

/-- **`main_loop2` places nothing**: its prelude and epilogue by evaluation, the check a leaf. -/
theorem raw3_pure : coreProgram.PureIn [fn_idx% «main_loop2»] := by
  intro g hg fn hf
  rw [List.mem_singleton] at hg
  subst hg
  have hfn : fn% «main_loop2» = fn := Option.some.inj (find_loop2'.symm.trans hf)
  have hb : fn.body = l2PreT ++ (l2Seg ++ l2PostT) := by
    rw [← hfn, loop2_split, l2Pre_eq, l2Post_eq]
  rw [hb]
  have hp : ∀ xs ys : List Stmt, Stmt.pureList [fn_idx% «main_loop2»] (xs ++ ys) =
      (Stmt.pureList [fn_idx% «main_loop2»] xs && Stmt.pureList [fn_idx% «main_loop2»] ys) := by
    intro xs ys
    induction xs with
    | nil => simp [Stmt.pureList]
    | cons x xs ih => simp only [List.cons_append, Stmt.pureList, ih, Bool.and_assoc]
  rw [hp, hp, show Stmt.pureList [fn_idx% «main_loop2»] l2Seg = true from
    Lift.leafOkList_pure _ _ Lift.loop2Seg_leafOk]
  decide +kernel

end
end LeanVM.Guest.Functions.Main
