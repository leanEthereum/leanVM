/-
  LeanVM.Guest.B1.Main.L5Plain

  `main`'s children loop reads in a region or off its token cells (`Tree.PlainIn`), when its claim lists' and
  `verify_sub` calls' trees do and the region holds each child's words in `main`'s buffers.
-/

module

public import LeanVM.Guest.B1.Main.L5KO
public import LeanVM.Guest.B1.Common.PlainFlat
public import LeanVM.Guest.Memory.RetokPlainWin
import LeanVM.Guest.B1.Digest.ClaimPlain
public import LeanVM.Guest.B1.Digest.ValidPops
import LeanVM.Guest.B1.Common.Find
import LeanVM.Guest.B1.Main.MainHonestT
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.main_loop4

/-!
# The children loop's plain reads

* `sd_plainAt`: a valid `statement_digest` tree reads, but its token loads, only the `24` words its last argument
  points to.
* `l5_ptrs`: `main_loop4`'s own reads go through `written·x` (twice), the child's deferred claim's `24` words, its DA
  digest's two cells and its statement digest's two cells (`readsVia`, decided on its block), with their pointers.
* `l5FromD_plain`: a valid placed tree of `L5FromD` from child `c`, its region in a window shorter than the order of
  `g`, has `PlainIn R` when its claim lists' and `verify_sub` calls' trees have it and are `KO`, its statement
  digests' trees are `KO`, and `R` holds child `c'`'s words for every `c' < nk`.
* `l5_region`: `main`'s words hold each child's words the children loop reads.
* `mainGoalsRR_l5EKP`: `mainGoalsRR_l5EK` with the loop's tree reading in `main`'s words or off its token cells,
  when its claim lists' and `verify_sub` calls' trees do.
-/

namespace LeanVM.Guest.B1.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
open LeanVM.Guest.EndExec
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier LeanVM.Node
open LeanVM.Guest.B1 (readsVia plain_flat plainAt_phantom sFlat)
open LeanVM.Guest.B1.Digest (valid_holds monoIs monoIs_sound genMulOk genMul_sound isAddAt add_sound
  atomsIn atoms_of_flat holdsList_flat atomsRet atoms_plainAt)

@[expose] public section

/-! ## `statement_digest` -/

theorem sd_find : coreProgram.find? fn_idx% «statement_digest» = some fn% «statement_digest» :=
  coreProgram_find?_nth (j := idx% «statement_digest») (f := fn% «statement_digest») (by kernel_rfl)

/-- A run reading through `ptrs` at all its loads reads through them but at its token loads. -/
theorem readsVia_any {tkf : V → Bool} {ptrs : List (V × ℕ)} :
    ∀ {l : List Stmt}, l.all (readsVia (fun _ => false) ptrs) = true → l.all (readsVia tkf ptrs) = true
  | [], _ => rfl
  | s :: l, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h ⊢
    refine ⟨?_, readsVia_any h.2⟩
    have h1 := h.1
    match s with
    | .atom (.load d p off) =>
      simp only [readsVia, Bool.false_or] at h1 ⊢
      rw [h1, Bool.or_true]
    | .atom (.hint _) => exact h1
    | .atom (.frameAddr _ _) => exact h1
    | .atom (.const ..) | .atom (.add ..) | .atom (.mul ..) | .atom (.copy ..) | .atom (.assertEq ..)
    | .atom (.assertNe ..) | .atom (.rangeCheck ..) | .atom (.assertInK ..) | .atom (.keccak ..)
    | .atom (.touch ..) | .ite .. | .match_ .. | .call .. | .callIf .. | .dispatch .. | .ret .. => rfl

theorem sd_plainOk : (fn% «statement_digest»).params = (List.range 9).map V.n ∧
    (atomsRet (fn% «statement_digest»).body).map (fun p => (p.1.map Stmt.atom).all
      (readsVia (fun _ => false) [(.n 8, 24)])) = some true := by
  decide +kernel

/-- **A valid `statement_digest` tree whose last argument is `g^a`** reads, but its token loads, only the words
`a … a + 23`. -/
theorem sd_plainAt {rd : Reader} {t : Tree} {args rets : List E} (hn : t.name = fn_idx% «statement_digest»)
    (hv : t.Valid coreProgram rd args rets) {a : ℕ} (ha : args.getD 8 0 = gen ^ a) :
    t.PlainAt coreProgram guestTk (fun i => a ≤ i ∧ i < a + 24) := by
  obtain ⟨hpar, ql⟩ := sd_plainOk
  cases t with
  | phantom => exact plainAt_phantom
  | node g σ b ks =>
    obtain rfl : g = fn_idx% «statement_digest» := hn
    have hv0 := hv
    obtain ⟨fn', hf', hp, -⟩ := hv
    rw [sd_find, Option.some.injEq] at hf'
    subst hf'
    have h8 : σ (.n 8) = gen ^ a := by
      rw [← ha, ← hp, hpar]
      rfl
    cases has : atomsRet (fn% «statement_digest»).body with
    | none => rw [has] at ql; cases ql
    | some p =>
      obtain ⟨as, vs⟩ := p
      rw [has, Option.map_some, Option.some.injEq] at ql
      exact atoms_plainAt sd_find has (readsVia_any ql) hv0 fun q hq => by
        rw [List.mem_singleton] at hq
        subst hq
        exact ⟨a, h8, fun k hk => ⟨by omega, by omega⟩⟩

/-! ## `main_loop4`'s own reads -/

/-- `main_loop4`'s pointers and their bounds. -/
def l5Ptrs : List (V × ℕ) :=
  [(.n (val% «main_loop4» "base~0"), 1), (.n (val% «main_loop4» "carried"), 24),
    (.n (val% «main_loop4» "child_da"), 2), (.n (val% «main_loop4» "s16#0"), 1),
    (.n (val% «main_loop4» "s17#0"), 2), (.n (val% «main_loop4» "s19#1"), 2)]

theorem l5_ptrs : (l5Pre ++ [l5Tail]).all sFlat = true ∧
    (l5Pre ++ [l5Tail]).all (readsVia (fun _ => false) l5Ptrs) = true ∧
    monoIs (atomsIn l5Pre) (.n (val% «main_loop4» "base~0")) (.n (val% «main_loop4» "written"))
      (.n (val% «main_loop4» "xc")) 1 = true ∧
    monoIs (atomsIn l5Pre) (.n (val% «main_loop4» "s16#0")) (.n (val% «main_loop4» "child_pi"))
      (.n (val% «main_loop4» "xc")) 2 = true ∧
    monoIs (atomsIn l5Pre) (.n (val% «main_loop4» "s17#0")) (.n (val% «main_loop4» "child_pi"))
      (.n (val% «main_loop4» "xc")) 2 = true ∧
    monoIs (atomsIn l5Pre) (.n (val% «main_loop4» "s19#1")) (.n (val% «main_loop4» "written"))
      (.n (val% «main_loop4» "xc")) 1 = true ∧
    (val% «main_loop4» "xc" = 0 ∧ val% «main_loop4» "bound" = 1 ∧ val% «main_loop4» "written" = 2 ∧
      val% «main_loop4» "child_carried" = 9 ∧ val% «main_loop4» "da_digests" = 10 ∧
      val% «main_loop4» "child_pi" = 13) := by
  decide +kernel

/-! ## The loop -/

/-- **A valid placed tree of `L5FromD` from child `c`**, its region in a window shorter than the order of `g`, its
words past its block at most that order, reads in `R` or off its token cells, when its claim lists' and
`verify_sub` calls' trees are `KO` reading so, its statement digests' trees are `KO`, and `R` holds each child's
running count, deferred claim, DA digest and statement digest cells. -/
theorem l5FromD_plain {fs : FnId → ℕ} {cert : FnId → V → ℕ}
    (hfit : ∀ t : Memory.Tree, t.Every (RunsFitAt coreProgram fs cert)) {rd : Reader} {ex es : ℕ → ℕ}
    {Pxs Pss Pds Pvs : ℕ → Memory.Tree → Prop} {R : ℕ → Prop}
    (hx : ∀ c t, Pxs c t → KO t ∧ t.PlainIn coreProgram guestTk R)
    (hs : ∀ c t, Pss c t → KO t ∧ t.PlainIn coreProgram guestTk R) (hd : ∀ c t, Pds c t → KO t)
    (hvs : ∀ c t, Pvs c t → KO t ∧ t.PlainIn coreProgram guestTk R)
    {nk W Cr D Pi : ℕ} {rest : List E} (hnk : rest.getD 0 0 = gen ^ nk)
    (hW : rest.getD 1 0 = gen ^ W) (hCr : rest.getD 8 0 = gen ^ Cr) (hD : rest.getD 9 0 = gen ^ D)
    (hPi : rest.getD 12 0 = gen ^ Pi)
    (hR : ∀ c < nk, (∀ k < 2, R (W + c + k)) ∧ (∀ k < 24, R (Cr + 24 * c + k)) ∧
      (∀ k < 2, R (D + 2 * c + k)) ∧ (∀ k < 2, R (Pi + 2 * c + k))) :
    ∀ m c (t : Memory.Tree) (p : ℕ × ℕ) (a : ℕ) (rets : List E), c + m = nk →
      t.Valid coreProgram rd (gen ^ c :: rest) rets → t.BufsOk coreProgram → t.Placed coreProgram fs cert p →
      p.1 + t.block fs coreProgram.loop ≤ p.2 → t.total fs ≤ 2 ^ 64 - 1 + t.block fs coreProgram.loop →
      (∀ i, InReg (t.sz fs coreProgram.loop) p i → a ≤ i ∧ i < a + (2 ^ 64 - 1)) →
      L5FromD ex es Pxs Pss Pds Pvs m c t → t.PlainIn coreProgram guestTk R := by
  have hko : ∀ m c (t : Memory.Tree) (q : ℕ × ℕ) {args rets : List E}, t.Valid coreProgram rd args rets →
      t.BufsOk coreProgram → t.Placed coreProgram fs cert q → q.1 + t.block fs coreProgram.loop ≤ q.2 →
      t.total fs ≤ 2 ^ 64 - 1 + t.block fs coreProgram.loop → L5FromD ex es Pxs Pss Pds Pvs m c t → KO t :=
    l5FromD_ko (fun c t h => (hx c t h).1) (fun c t h => (hs c t h).1) hd (fun c t h => (hvs c t h).1)
  intro m
  induction m with
  | zero => intro _ _ _ _ _ _ _ _ _ _ _ _ h; exact h.elim
  | succ m ih =>
  intro c t p a rets hcm hv hb hp hpb htot hwin hL
  obtain ⟨σ, bufs, ks, rfl, -, -, hcl, hK⟩ := hL
  have hv0 := hv
  obtain ⟨fn0, hf0, hp0, hbh⟩ := valid_holds hv
  rw [find_l5] at hf0
  obtain rfl := Option.some.inj hf0
  obtain ⟨fn', hf', -, es', vs, hw, -, -, hkv⟩ := hv
  rw [find_l5] at hf'
  obtain rfl := Option.some.inj hf'
  have hw' : walk σ (coreProgram.getD idx% «main_loop4» default).body = .ret (l5Evs σ) [] := by
    rw [l5_body, ← l5Body, l5Body_split]
    exact Main.walk_straight σ [] (l5Pre ++ [l5Tail]) l5Pre_straight
  rw [hw'] at hw
  cases hw
  rw [hcl] at hkv
  -- the valuation
  have hpar : ((List.range 16).map V.n).map σ = gen ^ c :: rest := by rw [← l5_params]; exact hp0
  have pr : ∀ i (hi : i < 16), σ (.n i) = (gen ^ c :: rest).getD i 0 := by
    intro i hi
    rw [← hpar, List.getD_eq_getElem _ _ (by simpa using hi)]
    simp
  have hrest : ((List.range 16).map V.n).tail.map σ = rest := by
    have := congrArg List.tail hpar
    rwa [← List.map_tail] at this
  obtain ⟨hfl, hrv, m0, m16, m17, m19, ⟨e0, e1, e2, e9, e10, e13⟩⟩ := l5_ptrs
  have h0 : σ (.n (val% «main_loop4» "xc")) = gen ^ c := by rw [e0]; exact pr 0 (by omega)
  have h1 : σ (.n (val% «main_loop4» "bound")) = gen ^ nk := by rw [e1]; exact (pr 1 (by omega)).trans hnk
  have h2 : σ (.n (val% «main_loop4» "written")) = gen ^ W := by rw [e2]; exact (pr 2 (by omega)).trans hW
  have h9 : σ (.n (val% «main_loop4» "child_carried")) = gen ^ Cr := by rw [e9]; exact (pr 9 (by omega)).trans hCr
  have h10 : σ (.n (val% «main_loop4» "da_digests")) = gen ^ D := by rw [e10]; exact (pr 10 (by omega)).trans hD
  have h13 : σ (.n (val% «main_loop4» "child_pi")) = gen ^ Pi := by rw [e13]; exact (pr 13 (by omega)).trans hPi
  rw [l5_body, holdsList_append] at hbh
  obtain ⟨hflat, hm33, hm35, hg55, hg52, ha53⟩ := l5_chk
  obtain ⟨hall, -⟩ := holdsList_flat _ hflat _ _ hbh
  have hat := atoms_of_flat hall
  have hcn : c < nk := by omega
  obtain ⟨rW, rCr, rD, rPi⟩ := hR c hcn
  have vptr : ∀ q ∈ l5Ptrs, ∃ b, σ q.1 = gen ^ b ∧ ∀ k < q.2, R (b + k) := by
    intro q hq
    simp only [l5Ptrs, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨W + c, by rw [monoIs_sound m0 hat, h2, h0, pow_one, ← pow_add], fun k hk => rW k (by omega)⟩
    · refine ⟨Cr + 24 * c, by rw [monoIs_sound hm33 hat, h9, h0, ← pow_mul, ← pow_add, Nat.mul_comm c],
        fun k hk => rCr k hk⟩
    · refine ⟨D + 2 * c, by rw [monoIs_sound hm35 hat, h10, h0, ← pow_mul, ← pow_add, Nat.mul_comm c],
        fun k hk => rD k hk⟩
    · refine ⟨Pi + 2 * c, by rw [monoIs_sound m16 hat, h13, h0, ← pow_mul, ← pow_add, Nat.mul_comm c],
        fun k hk => rPi k (by omega)⟩
    · exact ⟨Pi + 2 * c, by rw [monoIs_sound m17 hat, h13, h0, ← pow_mul, ← pow_add, Nat.mul_comm c],
        fun k hk => rPi k hk⟩
    · exact ⟨W + c, by rw [monoIs_sound m19 hat, h2, h0, pow_one, ← pow_add], fun k hk => rW k hk⟩
  have h55 : σ (.n (val% «main_loop4» "s21#4")) = gen ^ (c + 1) := by rw [genMul_sound hg55 hat, h0, pow_succ]
  have h53 : σ (.n (val% «main_loop4» "s21#2")) = gen ^ (c + 1) + gen ^ nk := by
    rw [add_sound ha53 hat, genMul_sound hg52 hat, h0, h1, pow_succ]
  have hcarried : σ (.n (val% «main_loop4» "carried")) = gen ^ (Cr + 24 * c) := by
    rw [monoIs_sound hm33 hat, h9, h0, ← pow_mul, ← pow_add, Nat.mul_comm c]
  -- the callees
  obtain ⟨kx, ks', kst, kv, kt, rfl⟩ : ∃ kx ks' kst kv kt, ks = [kx, ks', kst, kv, kt] := by
    have := kidsValid_len hkv
    simp only [l5CallList, List.length_cons, List.length_nil] at this
    match ks, this with
    | [a, b, c, d, e], _ => exact ⟨a, b, c, d, e, rfl⟩
  obtain ⟨-, hv1, -, hv2, hn3, hv3, -, hv4, -, hvt, -⟩ := hkv
  obtain ⟨hTx, hTs, hTd, hTv, hTt, -⟩ := hK
  simp only [ite_true] at hv3
  -- the tail call
  have htail : ∀ (q : ℕ × ℕ) (a' : ℕ), kt.BufsOk coreProgram → kt.Placed coreProgram fs cert q →
      q.1 + kt.block fs coreProgram.loop ≤ q.2 → kt.total fs ≤ 2 ^ 64 - 1 + kt.block fs coreProgram.loop →
      (∀ i, InReg (kt.sz fs coreProgram.loop) q i → a' ≤ i ∧ i < a' + (2 ^ 64 - 1)) →
      KO kt ∧ kt.PlainIn coreProgram guestTk R := by
    intro q a' hkb hkp hkpb hktot hkw
    by_cases h0' : σ (.n (val% «main_loop4» "s21#2")) = 0
    · have : (decide (σ (.n (val% «main_loop4» "s21#2")) ≠ 0)) = false := by simpa using h0'
      simp only [this, Bool.false_eq_true, ↓reduceIte] at hvt
      obtain ⟨⟨g, σ', rfl⟩, -⟩ := hvt
      exact ⟨ko_phantom g σ', (plainAt_phantom (X := R)).plainIn⟩
    · have ht : (decide (σ (.n (val% «main_loop4» "s21#2")) ≠ 0)) = true := by simpa using h0'
      simp only [ht, ↓reduceIte] at hvt
      rw [l5_tail_args, h55, hrest] at hvt
      exact ⟨hko m (c + 1) kt q hvt hkb hkp hkpb hktot (hTt ht),
        ih (c + 1) kt q a' [] (by omega) hvt hkb hkp hkpb hktot hkw (hTt ht)⟩
  -- each callee `KO`
  have hkko : ∀ k ∈ [kx, ks', kst, kv, kt], KO k := by
    intro k hk
    obtain ⟨q, -, hkp, hkb, hkpb, hktot, hkr⟩ := kid_place_win hp hb hpb htot hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl
    · exact (hx c _ (hTx rfl)).1
    · exact (hs c _ (hTs rfl)).1
    · exact hd c _ (hTd rfl)
    · exact (hvs c _ (hTv rfl)).1
    · exact (htail q a hkb hkp hkpb hktot fun i hi => hwin i (hkr i hi)).1
  refine plainIn_node_win (C := fun _ => False) hv0 hb hp hpb htot hwin (hfit _)
    (fun e _ => Digest.noTokLoad_of l5_noTok e) (fun k hk => (hkko k hk).2)
    (fun i h => h.elim) (fun e he A hA => ?_) (fun k q hx' hkp hkb hkpb hktot hkw => ?_)
  · rw [Memory.events_node find_l5 hw', l5Evs, Digest.flEvs_straight σ _ l5Pre_straight] at he
    rw [show guestTk fn_idx% «main_loop4» = fun _ => false from funext l5_noTok] at hA
    obtain ⟨i, hi, hRi⟩ := plain_flat hfl hrv vptr e he A hA
    exact ⟨i, hi, Or.inl hRi⟩
  · have hk := (List.of_mem_zip hx').1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    refine ⟨R, ?_, fun i h => Or.inl h⟩
    rcases hk with rfl | rfl | rfl | rfl | rfl
    · exact (hx c _ (hTx rfl)).2
    · exact (hs c _ (hTs rfl)).2
    · have hsd := sd_plainAt hn3 hv3 (a := Cr + 24 * c) (by simpa using hcarried)
      refine (hsd.mono fun i hi => ?_).plainIn
      have := rCr (i - (Cr + 24 * c)) (by omega)
      rwa [show Cr + 24 * c + (i - (Cr + 24 * c)) = i by omega] at this
    · exact (hvs c _ (hTv rfl)).2
    · exact (htail q a hkb hkp hkpb hktot hkw).2

/-! ## At `main` -/

section

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ} {fp : ℕ} {iv : Digest256} {s : NodeStatement} {w : NodeWitness}
  {bytecode : List K}

/-- **`main`'s words hold each child's words the children loop reads**: its running counts, deferred claim, DA
digest and statement digest cells. -/
theorem l5_region (hbl : bytecode.length = 2 ^ bytecodeVars) (hrel : NodeRelation bytecode iv s w) :
    ∀ c < w.children.length,
      (∀ k < 2, RegionL (hLmain fs fp iv s w) (hP fs fp iv s w 8 + c + k)) ∧
      (∀ k < 24, RegionL (hLmain fs fp iv s w) (hP fs fp iv s w 7 + 24 * c + k)) ∧
      (∀ k < 2, RegionL (hLmain fs fp iv s w) (hP fs fp iv s w 4 + 2 * c + k)) ∧
      (∀ k < 2, RegionL (hLmain fs fp iv s w) (hP fs fp iv s w 5 + 2 * c + k)) := by
  intro c hc
  have hsh := kid_shapes hbl hrel
  have hlenW : ((hOwn iv s w).getD 8 []).length = w.children.length + 1 := by simp [hOwn]
  have hlenD : ((hOwn iv s w).getD 4 []).length = 2 * (w.children.length + 1) := length_daDigests
  have hlenPi : ((hOwn iv s w).getD 5 []).length = 2 * w.children.length := length_piCells
  have hlenCr : ((hOwn iv s w).getD 7 []).length = 24 * w.children.length :=
    kid_length_flatMap_const _ fun a ha => by simp [BytecodeClaim.toWords, (hsh a ha).2, bytecodeVars]
  refine ⟨fun k hk => ?_, fun k hk => ?_, fun k hk => ?_, fun k hk => ?_⟩ <;> rw [Nat.add_assoc]
  · exact region_buf fs fp iv s w (by omega) (by rw [hlenW]; omega)
  · exact region_buf fs fp iv s w (by omega) (by rw [hlenCr]; omega)
  · exact region_buf fs fp iv s w (by omega) (by rw [hlenD]; omega)
  · exact region_buf fs fp iv s w (by omega) (by rw [hlenPi]; omega)

/-- **`mainGoalsRR_l5EK`, the loop's tree reading in `main`'s words or off its token cells**, its claim lists' and
`verify_sub` calls' trees so. -/
theorem mainGoalsRR_l5EKP (hfit : ∀ t : Memory.Tree, t.Every (RunsFitAt coreProgram fs cert))
    (hbl : bytecode.length = 2 ^ 23) (hn : NodeRelation bytecode iv s w)
    (hl : GuestLimits s w) {SB SK : FnId → ℕ} {Bv : ℕ → ℕ} {Pvs : ℕ → Memory.Tree → Prop} {q : MainPops}
    (hS : MainStatics fs SB SK) {px ps pv : ℕ → List Pop}
    (hSd : ∀ rd t args rets, t.name = fn_idx% «statement_digest» → t.Valid coreProgram rd args rets →
      Digest.StatementDigestOut rd args rets → KO t)
    (hV : VerifySubGoalsTBR fs cert fp iv s w
      (fun rd c t => (((Pvs c t ∧ SameStreams (t.pops coreProgram rd) (pv c)) ∧ t.Every (ExactAt coreProgram rd)) ∧
        KO t) ∧ t.PlainIn coreProgram guestTk (RegionL (hLmain fs fp iv s w))) Bv)
    (hX : ChildListGoalsTBR fs cert fp iv s w
      (fun rd c t => ((ccHonest (hKid s w c).ex (hMonoX s w c) t ∧ t.pops coreProgram rd = px c) ∧ KO t) ∧
        t.PlainIn coreProgram guestTk (RegionL (hLmain fs fp iv s w)))
      (fun rd c t => ((ccHonest (hKid s w c).es (hMonoS s w c) t ∧ t.pops coreProgram rd = ps c) ∧ KO t) ∧
        t.PlainIn coreProgram guestTk (RegionL (hLmain fs fp iv s w)))
      (fun c => B1.Digest.ccBM fs SB (hMonoX s w c) (hKid s w c).ex)
      (fun c => B1.Digest.ccBM fs SB (hMonoS s w c) (hKid s w c).es))
    (hq : ∀ rd, q.p5 rd = l5PopsH px ps pv s w)
    (hB : (hm fs fp iv s w).nc ≠ 0 → (mainBsH fs SB SK Bv s w).B5 ≤ 2 ^ 64 - 1) :
    (hm fs fp iv s w).nc ≠ 0 →
    CompleteAtDTBR fs cert 23 fn_idx% «main_loop4» (hLmain fs fp iv s w)
      ((hm fs fp iv s w).l5Args 1) (Returns [])
      (fun rd t => (mainPredsHP fs SB SK Bv Pvs iv s w q).withExact.withKO.P5 rd t ∧
        t.PlainIn coreProgram guestTk (RegionL (hLmain fs fp iv s w))) (mainBsH fs SB SK Bv s w).B5 := by
  intro h0
  have hnc16 := hl.children_le_sixteen
  have hV0 : VerifySubGoalsTBR fs cert fp iv s w
      (fun rd c t => Pvs c t ∧ SameStreams (t.pops coreProgram rd) (pv c)) Bv :=
    fun c hc => (hV c hc).mono le_rfl fun _ _ h => h.1.1.1
  have hk := fun c (hc : c < w.children.length) => kidOk cert hbl hn hl hV0.goals
    (((hX c hc).1.toDTB (T' := fun _ => True) fun _ _ _ => trivial).toDT.toD)
    (((hX c hc).2.toDTB (T' := fun _ => True) fun _ _ _ => trivial).toDT.toD) hc
  refine (mainGoalL5TBRD fs cert SB hS.main.st (Pds := fun _ _ t => KO t)
    (fun _ _ t _ _ hn' hv hO => hSd _ t _ _ hn' hv hO) hbl hn hl hV hX h0).monoPl
    fun rd fp' t rets _ hM hv hb hp htot hT => ?_
  have hT' := L5FromD.toL5From _ _ t hT
  have htot' : t.total fs ≤ (mainBsH fs SB SK Bv s w).B5 := htot
  have hB' := hB h0
  have hw64 : t.total fs ≤ 2 ^ 64 - 1 := htot'.trans hB'
  have hwin : t.total fs ≤ 2 ^ 64 - 1 + t.block fs coreProgram.loop := by omega
  have hv' : t.Valid coreProgram rd ((hm fs fp iv s w).l5Args (gen ^ 0)) rets := by
    rw [pow_zero]; exact hv
  refine ⟨⟨⟨⟨⟨L5From.mono (fun _ _ h => h.1.1.1) (fun _ _ h => h.1.1.1) (fun _ _ h => h.1.1.1.1) _ _ t hT', htot⟩,
    ?_⟩, l5From_every (fun _ _ h => h.1.1.2) _ _ t _ _ hv hT'⟩, ?_⟩, ?_⟩
  · rw [hq rd, l5PopsH]
    exact l5From_popsS (Cr := hP fs fp iv s w 7) (D := hP fs fp iv s w 4) (nk := w.children.length)
      (defer := fun c => (hKid s w c).defer) (da := fun c => (hKid s w c).da)
      (fun _ _ h => h.1.1.2) (fun _ _ h => h.1.1.2) (fun _ _ h => h.1.1.1.2) (by omega) rfl rfl rfl
      (fun c hc => ⟨(hk c hc).defer_len, ((hk c hc).mem rd hM).2.2.2.2.2.2, ((hk c hc).mem rd hM).2.2.1,
        ((hk c hc).mem rd hM).2.2.2.1⟩) _ 0 t rets (by omega) hv' hT'
  · exact l5FromD_ko (fun _ _ h => h.1.2) (fun _ _ h => h.1.2) (fun _ _ h => h) (fun _ _ h => h.1.2) _ _ t
      (fp', fp' + t.block fs coreProgram.loop) hv hb hp le_rfl hwin hT
  · exact l5FromD_plain hfit (fun _ _ h => ⟨h.1.2, h.2⟩) (fun _ _ h => ⟨h.1.2, h.2⟩) (fun _ _ h => h)
      (fun _ _ h => ⟨h.1.2, h.2⟩) (W := hP fs fp iv s w 8) (Cr := hP fs fp iv s w 7) (D := hP fs fp iv s w 4)
      (Pi := hP fs fp iv s w 5) (nk := w.children.length) rfl rfl rfl rfl rfl
      (l5_region (fs := fs) (fp := fp) hbl hn) _ 0 t (fp', fp' + t.block fs coreProgram.loop) fp' rets (by omega)
      hv' hb hp le_rfl hwin (fun i hi => inReg_win hw64 hi) hT

end

end
end LeanVM.Guest.B1.Main
