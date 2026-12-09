/-
  LeanVM.Guest.B1.Tables.VtPlain

  `verify_tables`' honest tree, re-chosen, reads but by its token loads only in its caller's buffers or in its own
  data off its round records' token cells (`Tree.PlainIn`).
-/

module

public import LeanVM.Guest.B1.Tables.VtPlainCells
public import LeanVM.Guest.B1.Tables.VtPlainLoop
public import LeanVM.Guest.B1.Common.PlainKid
public import LeanVM.Guest.Memory.RetokPlainOwner
public import LeanVM.Guest.B1.Tables.VtC.AWeight
public import LeanVM.Guest.B1.Tables.VtC.AMain
import LeanVM.Guest.B1.Tables.VtC.ARelIn
public import LeanVM.Guest.B1.Tables.VtC.Lift
import LeanVM.Guest.B1.Tables.VtWordsC
import LeanVM.Guest.Memory.GuestHints
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.verify_tables
import LeanVM.Parameters.Generator
import LeanVM.Guest.Value.FieldBits

/-!
# `verify_tables`' plain reads

`vt_tree_plainIn`: on the node of `VtPlacedK` (its callees placed loading from `vtRk`), the re-chosen tree reads, but by
its token loads, only in the caller's buffers or in its own data off the round records' first words (`vtTok`), the
cells its token stores take (`vt_accs`). By `plainIn_owner`:
* its own loads: through a pointer into a buffer but the records' (`VtLoadsX`), or through `zc_rounds`/`zc_last` at
  offsets `1`, `2` (those at `0` are its token loads, `vt_tokLoads`); its heap hints write the group, bit and digit
  buffers (`vt_hintDests`); it has no `frameAddr` run;
* each callee but the loop: placed loading from `regX` (`VtPlacedK`), a tree of functions placing nothing, it reads
  only there (`Tree.PlacedIn.readsIn`);
* the loop: `vt_loop_readsIn` (`VtPlainLoop`).
-/

namespace LeanVM.Guest.B1.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.Value
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.EndExec
open LeanVM.Guest.B1.Main (Layout MemL RegionL)

@[expose] public section

/-! ## The body, by the kernel -/

/-- `verify_tables`' loads through the round records' pointers at offset `0` are its token loads. -/
theorem vt_tokLoads : vtPre.all (fun s => match s with
    | .atom (.load d p off) => !((p == .n (val% «verify_tables» "zc_rounds") ||
        p == .n (val% «verify_tables» "zc_last")) && off == 0) || guestTk fn_idx% «verify_tables» d
    | _ => true) = true := by decide +kernel

/-- **`verify_tables`' heap hints' buffers**: the group tables (`< 4`, `24` words), the bit buffers (`18 ..< 21`,
`34`) and the digit buffers (`21 ..< 91`, `9`). -/
def vtHintCap (j : ℕ) : ℕ :=
  if j < 4 then 24 else if 18 ≤ j ∧ j < 21 then 34 else if 21 ≤ j ∧ j < 91 then 9 else 0

/-- A heap hint of `verify_tables` writes inside one of those buffers. -/
def vtHintOk : Stmt → Bool
  | .atom (.hint h) => match (hintDest? h).bind destHeap? with
    | some (p, off, len) =>
      (List.range 91).any fun j => p == .n (vtAllocVars.getD j 0) && Nat.ble (off + len) (vtHintCap j)
    | none => true
  | .atom (.frameAddr ..) => false
  | .ite _ z n => (z ++ n).all fun s => match s with
    | .atom (.load ..) | .atom (.frameAddr ..) => false
    | .atom (.hint h) => ((hintDest? h).bind destHeap?).isNone
    | _ => true
  | _ => true

theorem vt_hintOk : vtPre.all vtHintOk = true := by decide +kernel

theorem vtHintCap_le (H : VtHonest) {j : ℕ} (hj : j < 91) : vtHintCap j ≤ H.sizes.getD j 0 := by
  unfold vtHintCap
  split_ifs with h1 h2 h3
  · interval_cases j <;> simp [VtHonest.sizes]
  · rw [show j = 18 + (j - 18) by omega, sizes_bits H (by omega)]
  · rw [sizes_digits H h3.1 h3.2]
  · omega

/-! ## Events of a flat body -/

/-- An atom event of a flat body is a statement of it, or an atom of a branch's arm. -/
theorem atom_mem_flEvs {σ : Val} {l : List Stmt} {a : Atom} (h : Ev.atom a ∈ l.flatMap (flEvs σ)) :
    Stmt.atom a ∈ l ∨ ∃ c z n, Stmt.ite c z n ∈ l ∧ Stmt.atom a ∈ z ++ n := by
  obtain ⟨s, hs, he⟩ := List.mem_flatMap.mp h
  cases s with
  | atom b =>
    have : Ev.atom a ∈ [Ev.atom b] := he
    simp only [List.mem_singleton, Ev.atom.injEq] at this
    exact Or.inl (this ▸ hs)
  | ite c z n =>
    simp only [flEvs, List.mem_cons, reduceCtorEq, false_or] at he
    refine Or.inr ⟨c, z, n, hs, ?_⟩
    have hm : ∀ m : List Stmt, Ev.atom a ∈ atomsOf m → Stmt.atom a ∈ m := fun m hm => by
      obtain ⟨t, ht, e⟩ := List.mem_filterMap.mp hm
      cases t <;> simp_all
    split at he
    · exact List.mem_append_left _ (hm z he)
    · exact List.mem_append_right _ (hm n he)
  | callIf c g args =>
    simp only [flEvs, Main.slEvs, List.mem_cons, reduceCtorEq, false_or, List.not_mem_nil, or_false] at he
    split at he <;> cases he
  | dispatch => simp [flEvs] at he
  | call => simp [flEvs, Main.slEvs] at he
  | match_ => simp [flEvs, Main.slEvs] at he
  | ret => simp [flEvs, Main.slEvs] at he

/-! ## The node -/

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ} {H : VtHonest} {B : VtBases}

/-- The cells of the caller's buffers and of the own buffers but the records': a word of `regX` is the caller's, or
an own data cell off the token cells. -/
theorem regX_loc (hμ : H.μ < 32) (hn : H.n < 31) {o : ℕ} {σ : Val} {ks : List Memory.Tree}
    (hown : ∀ j k, j < 95 → k < H.sizes.getD j 0 →
      (Memory.Tree.node fn_idx% «verify_tables» σ H.sizes ks).DataAddrs coreProgram
        (addressOfIndex ((H.ownB (B.at o)).getD j 0 + k)))
    {i : ℕ} (hi : H.regX (B.at o) i) :
    (∃ j, addressOfIndex i = addressOfIndex j ∧ RegionL (H.linL B) j) ∨
      ((Memory.Tree.node fn_idx% «verify_tables» σ H.sizes ks).DataAddrs coreProgram (addressOfIndex i) ∧
        ¬ vtTok H (B.at o) (addressOfIndex i)) := by
  rcases hi with hi | ⟨j, hj, h91, k, hk, rfl⟩
  · exact Or.inl ⟨i, rfl, hi⟩
  · have hk' : k < H.sizes.getD j 0 := by rw [← ownW_lengths H (B.at o), ← getD_length_map]; exact hk
    exact Or.inr ⟨hown j k hj hk', own_not_tok hμ hn hj hk' fun h => absurd h h91⟩

/-- The callees of `verify_tables` are not `main` nor the loops writing into its buffers. -/
theorem vt_kids_hintsS : vtKidS.all (fun g => !hintsX.contains g && g != fn_idx% «main») = true := by decide +kernel

/-- Callees' trees each satisfying its predicate when entered, the callees at most as many as the predicates. -/
theorem kidsT_mem : ∀ {cs : List Call} {Ts : List (Memory.Tree → Prop)} {ks : List Memory.Tree},
    KidsT cs Ts ks → cs.length ≤ Ts.length →
      ∀ c k, (c, k) ∈ cs.zip ks → c.taken = true → ∃ T ∈ Ts, T k
  | [], _, _, _, _, _, _, h, _ => by simp at h
  | _ :: _, _, [], _, _, _, _, h, _ => by simp at h
  | _ :: _, [], _ :: _, _, hl, _, _, _, _ => by simp at hl
  | _ :: _, T :: _, _ :: _, ⟨h1, h2⟩, hl, c, k, h, ht => by
    rcases List.mem_cons.mp h with e | h
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      exact ⟨T, List.mem_cons_self, h1 ht⟩
    · obtain ⟨T', hT', hk⟩ := kidsT_mem h2 (by simp at hl; omega) c k h ht
      exact ⟨T', List.mem_cons_of_mem _ hT', hk⟩

/-- As many callees as calls. -/
theorem kidsValid_length' {rd : Reader} {σ : Val} : ∀ {cs : List Call} {ks : List Memory.Tree},
    Memory.Tree.KidsValid coreProgram rd σ cs ks → cs.length = ks.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, ⟨_, _, h⟩ => by simp [kidsValid_length' h]
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

/-- A callee and its call: its function, entered and valid at the call's values or a phantom. -/
theorem kidsValid_zip' {rd : Reader} {σ : Val} : ∀ {cs : List Call} {ks : List Memory.Tree},
    Tree.KidsValid coreProgram rd σ cs ks → ∀ {c : Call} {k : Memory.Tree}, (c, k) ∈ cs.zip ks →
      k.name = c.f ∧ (c.taken = true → k.Valid coreProgram rd (c.args.map σ) (c.rets.map σ)) ∧
        (c.taken = false → ∃ g σ', k = .phantom g σ')
  | [], [], _, _, _, h => by simp at h
  | c :: cs, k :: ks, ⟨hn, hc, hks⟩, c', k', h => by
    rcases List.mem_cons.mp h with e | h
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      refine ⟨hn, fun ht => by rw [ite_eq_left ht] at hc; exact hc, fun ht => ?_⟩
      rw [ite_eq_right (by simp [ht])] at hc
      exact hc.1
    · exact kidsValid_zip' hks h
  | [], _ :: _, h, _, _, _ => h.elim
  | _ :: _, [], h, _, _, _ => h.elim

/-- **`verify_tables`' callees are of `vtKidS`.** -/
theorem vt_call_kid {σ : Val} (hdo : ∀ s ∈ vtPre, DispOk σ s) {c : Call} (hc : c ∈ flatCalls vtPre σ) :
    c.f ∈ vtFlat.kids := by
  obtain ⟨tup, ht', rfl⟩ := List.mem_map.mp hc
  obtain ⟨s, hs, hst⟩ := List.mem_filterMap.mp ht'
  have hok := List.all_eq_true.mp vtFlat.hcall s hs
  cases s with
  | call f a r =>
    simp only [Stmt.callSF, Main.Stmt.callS, Option.some.injEq] at hst
    subst hst
    simpa [callOk, mkCall] using hok
  | callIf cnd f a =>
    simp only [Stmt.callSF, Main.Stmt.callS, Option.some.injEq] at hst
    subst hst
    simpa [callOk, mkCall] using hok
  | dispatch x fs' a r =>
    simp only [Stmt.callSF, Option.some.injEq] at hst
    subst hst
    simp only [callOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.contains_iff_mem] at hok
    obtain ⟨j, hj, hjb, hxj⟩ := hdo _ hs
    have hlog : logG (σ x) = j := by rw [hxj]; exact logG_spec hjb
    simp only [mkCall, hlog, List.getD_eq_getElem _ _ hj]
    exact hok.1 _ (List.getElem_mem hj)
  | _ => simp [Stmt.callSF, Main.Stmt.callS] at hst

-- The linter puts each named binder's type in weak head normal form: here `verify_tables`' body.
set_option linter.constructorNameAsVariable false in
/-- **`verify_tables`' honest tree, re-chosen, reads but by its token loads only in its caller's buffers or in its own
data off its round records' token cells.** -/
theorem vt_tree_plainIn (h : H.Ok) (hs : VtShape H) (hμ : H.μ < 32) (hn : H.n < 31)
    {rd : Reader} (hlow : LowDef 14 rd) (hL : MemL rd (H.linL B)) {t : Memory.Tree} {args rets : List E}
    (hv : t.Valid coreProgram rd args rets) (hK : VtPlacedK fs cert H B rd t) (ν : FnId → Val → V → E) :
    (t.reout vtU ν).PlainIn coreProgram guestTk (RegionL (H.linL B)) := by
  obtain ⟨fp, σh, ks, rfl, ⟨⟨hdo, -⟩, eσ, hB, hLX⟩, hcs, hlen, hkT⟩ := hK
  set o := fp + fs fn_idx% «verify_tables» with ho
  clear_value o
  obtain ⟨-, zR, zL, oR, -⟩ := vt_kvals h hs hB hL
  have hfree := hlow.free_eq
  obtain ⟨v17, v20, v21⟩ := vt_loopVals H B (B.at o) rd
  obtain ⟨z0, z1, z2, -⟩ := vtAllocVars_Z
  have hσa : ∀ j < 95, vtσ rd (vtW H (B.at o)) (H.args B) (.n (vtAllocVars.getD j 0)) =
      ofK (addressOfIndex ((H.ownB (B.at o)).getD j 0)) :=
    fun j hj => by rw [vt_alloc_var rfl (allocVars_mem hj), vtW_alloc H (B.at o) hj]
  have hacc := vt_accs (ν := ν) h hs hfree hlow hB hL (eσ ▸ hv)
  rw [← eσ] at zR zL v17 v20 v21 hσa hacc
  -- the node: its root kept, its walk flat
  have hroot : reoutVal vtU ν fn_idx% «verify_tables» σh = σh := funext fun v => reoutVal_eq (by simp [vtU, vtL0U])
  have hfn : vtFlat.fn = fn% «verify_tables» := by
    have := vtFlat.hf; rw [show vtFlat.name = fn_idx% «verify_tables» from rfl, find_vtT] at this
    exact (Option.some.inj this).symm
  have hb : (fn% «verify_tables»).body = vtPre ++ [.ret vtRets] := hfn ▸ vtFlat.hb
  have hw : walk σh (fn% «verify_tables»).body = .ret (vtPre.flatMap (flEvs σh)) vtRets := by
    rw [hb]; exact walk_flat σh vtRets vtPre vtFlat.hflat hdo
  have hev : ∀ (bs : List ℕ) (ks' : List Memory.Tree),
      (Memory.Tree.node fn_idx% «verify_tables» σh bs ks').events coreProgram = vtPre.flatMap (flEvs σh) :=
    fun _ _ => Memory.events_node find_vtT hw
  -- the own cells: data cells of the node
  have hown : ∀ ks' j k, j < 95 → k < H.sizes.getD j 0 →
      (Memory.Tree.node fn_idx% «verify_tables» σh H.sizes ks').DataAddrs coreProgram
        (addressOfIndex ((H.ownB (B.at o)).getD j 0 + k)) := by
    intro ks' j k hj hk
    refine Or.inl (bufAddrs_node.mpr (Or.inl ⟨(.n (vtAllocVars.getD j 0), H.sizes.getD j 0), ?_, k, hk, ?_⟩))
    · rw [hev, allocDsts_flatQ vt_sFlatQ, vt_sAllocs]
      have hj1 : j < vtAllocVars.length := by rw [vtAllocVars_length]; exact hj
      have hj2 : j < H.sizes.length := by rw [sizes_length]; exact hj
      rw [List.getD_eq_getElem _ _ hj1, List.getD_eq_getElem _ _ hj2]
      exact List.mem_iff_getElem.mpr ⟨j, by simp [hj1, hj2], by simp⟩
    · rw [hσa j hj, Main.addr_ofK]
  -- the token cells
  have hR : vtW H (B.at o) (val% «verify_tables» "zc_rounds") =
      ofK (addressOfIndex ((H.ownB (B.at o)).getD 91 0)) := by
    rw [← z0]; exact vtW_alloc H (B.at o) (by norm_num)
  have htok : ∀ A, (true, A) ∈
      ((Memory.Tree.node fn_idx% «verify_tables» σh H.sizes ks).reout vtU ν).accs coreProgram guestTk →
      vtTok H (B.at o) A := fun A hA => by
    rw [hacc] at hA
    obtain ⟨i, hi, e⟩ := chainAccs_addr hA
    simp only at e
    exact ⟨i, hi, by rw [e, recCell, hR, Main.addr_ofK]⟩
  have hv' := valid_reout (ν := ν) vtU_outOnly hfree _ hv
  rw [reout_node', hroot] at htok hv' ⊢
  refine plainIn_owner (vtTok H (B.at o)) htok ?_ ?_
  · -- its own reads
    intro e he A hA
    have hsh0 := (Memory.Tree.every_node.mp (plainShapedAll guestTk rd _ args rets hv')).1 e
      (by rw [hev]; rw [hev] at he; exact he)
    rw [hev] at he
    rcases hsh0 A hA with hl | hh | ⟨p, r, rs, hr, -⟩
    · cases e with
      | atom a =>
        cases a with
        | load d p off =>
          have hd : guestTk fn_idx% «verify_tables» d = false := by
            cases hd' : guestTk fn_idx% «verify_tables» d
            · rfl
            · simp [Ev.plainAddrs, hd'] at hA
          simp only [Ev.loadAddr?, Option.toList_some, List.mem_singleton] at hl
          subst hl
          have hm : Stmt.atom (.load d p off) ∈ vtPre := by
            rcases atom_mem_flEvs he with hm | ⟨c, z, n, hm, hz⟩
            · exact hm
            · have := List.all_eq_true.mp vt_hintOk _ hm
              simp only [vtHintOk, List.all_eq_true] at this
              exact absurd (this _ hz) (by simp)
          rcases hLX.2.2 d p off hm with ⟨q, hq, j, hj, hjq⟩ | ⟨hp, hoff⟩
          · obtain ⟨q0, hq0, rfl⟩ := List.mem_map.mp hq
            simp only at hj hjq
            rw [hj, ofK_addr_mul_gen_pow, Main.addr_ofK]
            rcases List.mem_append.mp hq0 with hq0 | hq0
            · exact Or.inl ⟨_, rfl, q0, hq0, by omega, by omega⟩
            · obtain ⟨i, hi, hi91, e1, e2⟩ := mem_ownL_eraseIdx hq0
              rw [e1, Nat.add_assoc]
              exact Or.inr ⟨hown _ i (j + off) hi (by omega),
                own_not_tok hμ hn hi (by omega) fun h => absurd h hi91⟩
          · have hz := List.all_eq_true.mp vt_tokLoads _ hm
            simp only [hd, Bool.or_false, Bool.not_eq_true', Bool.and_eq_false_imp, Bool.or_eq_true,
              beq_iff_eq] at hz
            have h0 : off ≠ 0 := fun h0 => by have := hz (hp.imp id id); simp_all
            rcases hp with rfl | rfl
            · rw [zR, hR, Main.addr_ofK]
              exact Or.inr ⟨hown _ 91 off (by norm_num) (by rw [sizes_91]; omega),
                own_not_tok hμ hn (by norm_num) (by rw [sizes_91]; omega) fun _ => by omega⟩
            · rw [zL, hR, ofK_addr_mul_gen_pow, Main.addr_ofK, Nat.add_assoc]
              exact Or.inr ⟨hown _ 91 (3 * H.n + off) (by norm_num) (by rw [sizes_91]; omega),
                own_not_tok hμ hn (by norm_num) (by rw [sizes_91]; omega) fun _ => by omega⟩
        | _ => simp [Ev.loadAddr?] at hl
      | _ => simp [Ev.loadAddr?] at hl
    · cases e with
      | atom a =>
        cases a with
        | hint hh' =>
          simp only [Ev.hintAddrs] at hh
          split at hh
          · rename_i p off len heq
            obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hh
            rw [List.mem_range] at hk
            have hm : Stmt.atom (.hint hh') ∈ vtPre := by
              rcases atom_mem_flEvs he with hm | ⟨c, z, n, hm, hz⟩
              · exact hm
              · have := List.all_eq_true.mp vt_hintOk _ hm
                simp only [vtHintOk, List.all_eq_true] at this
                have := this _ hz
                simp [heq] at this
            have := List.all_eq_true.mp vt_hintOk _ hm
            simp only [vtHintOk, heq, List.any_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq,
              Nat.ble_eq] at this
            obtain ⟨j, hj, rfl, hcap⟩ := this
            have hc := vtHintCap_le H hj
            rw [hσa j (by omega), Main.addr_ofK]
            exact Or.inr ⟨hown _ j (off + k) (by omega) (by omega),
              own_not_tok hμ hn (by omega) (by omega) fun h => by omega⟩
          · simp at hh
        | _ => simp [Ev.hintAddrs] at hh
      | _ => simp [Ev.hintAddrs] at hh
    · simp only [List.mem_singleton] at hr
      subst hr
      rcases atom_mem_flEvs he with hm | ⟨c, z, n, hm, hz⟩
      · exact absurd (List.all_eq_true.mp vt_hintOk _ hm) (by simp [vtHintOk])
      · have := List.all_eq_true.mp vt_hintOk _ hm
        simp only [vtHintOk, List.all_eq_true] at this
        exact absurd (this _ hz) (by simp)
  · -- its callees
    intro k' hk'
    rw [reoutKids_eq_map] at hk'
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hk'
    obtain ⟨fn0, hf0, -, es0, vs0, hw0, -, -, hkv0⟩ := hv
    rw [find_vtT, Option.some.injEq] at hf0
    subst hf0
    have hcs' : calls es0 = flatCalls vtPre σh :=
      calls_of_walk_flat vtFlat.hf vtFlat.hb vtFlat.hflat hdo _ _ _ vtFlat.hf (hfn ▸ hw0)
    have hck0 : ∃ c, (c, k) ∈ (calls es0).zip ks := by
      have hl : (calls es0).length = ks.length := kidsValid_length' hkv0
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hk
      exact ⟨(calls es0)[i]'(by omega), List.mem_iff_getElem.mpr ⟨i, by simp; omega, by simp⟩⟩
    obtain ⟨c, hck0⟩ := hck0
    obtain ⟨hkn, hkt, hkp⟩ := kidsValid_zip' hkv0 hck0
    have hck : (c, k) ∈ (flatCalls vtPre σh).zip ks := hcs' ▸ hck0
    have hcm : c ∈ flatCalls vtPre σh := (List.of_mem_zip hck).1
    cases htk : c.taken
    · -- not entered: a phantom
      obtain ⟨g, σ', rfl⟩ := hkp htk
      refine ⟨fun _ => False, fun A hA => ?_, fun _ h => h.elim⟩
      rw [reout_phantom, plainAddrs_phantom] at hA
      exact (List.not_mem_nil hA).elim
    · have hkv := hkt htk
      by_cases hl0 : c.f = fn_idx% «verify_tables_loop0»
      · -- the table sumcheck's loop
        obtain ⟨ha, htk'⟩ := vt_flatCalls_l0 hcm hl0
        have aK : σh (.n (val% «verify_tables» "zc_rk")) = ofK (addressOfIndex ((H.ownB (B.at o)).getD 93 0)) := by
          rw [← z2]; exact hσa 93 (by norm_num)
        have aP : σh (.n (val% «verify_tables» "zc_cprod")) =
            ofK (addressOfIndex ((H.ownB (B.at o)).getD 92 0)) := by
          rw [← z1]; exact hσa 92 (by norm_num)
        have hpos : 0 < H.n := by
          rcases Nat.eq_zero_or_pos H.n with h0 | h0
          · rw [htk', decide_eq_true_eq, v20, h0, pow_zero] at htk
            exact absurd (e_add_eq_zero_iff.mpr rfl) htk
          · exact h0
        rw [ha] at hkv
        simp only [List.map_cons, List.map_nil] at hkv
        rw [v21, v17, zR, hR, aK, aP, ← pow_zero gen] at hkv
        rw [hR] at oR
        have hread := vt_loop_readsIn (ν := ν) hfree (c := B.cur)
          (by rw [vtCurZ, mul_assoc, ← pow_add]) oR hpos (hkn.trans hl0) hkv
        refine ⟨vtLoopReg H.n ((H.ownB (B.at o)).getD 91 0) ((H.ownB (B.at o)).getD 93 0)
          ((H.ownB (B.at o)).getD 92 0) B.cur, fun A hA => Or.inl (hread A hA), fun i hi => ?_⟩
        obtain ⟨j, hj, h | h | h | h | ⟨off, hoff, rfl⟩⟩ := hi
        · obtain ⟨off, hoff, rfl⟩ := h
          rw [Nat.add_assoc]
          exact Or.inr ⟨hown _ 91 (3 * j + off) (by norm_num) (by rw [sizes_91]; omega),
            own_not_tok hμ hn (by norm_num) (by rw [sizes_91]; omega) fun _ => by omega⟩
        · subst h
          obtain ⟨-, -, sK, -⟩ := sizes_Z H
          exact Or.inr ⟨hown _ 93 j (by norm_num) (by rw [sK]; omega),
            own_not_tok hμ hn (by norm_num) (by rw [sK]; omega) fun h => by omega⟩
        · subst h
          obtain ⟨-, sP, -, -⟩ := sizes_Z H
          exact Or.inr ⟨hown _ 92 j (by norm_num) (by rw [sP]; omega),
            own_not_tok hμ hn (by norm_num) (by rw [sP]; omega) fun h => by omega⟩
        · subst h
          obtain ⟨-, sP, -, -⟩ := sizes_Z H
          rw [Nat.add_assoc]
          exact Or.inr ⟨hown _ 92 (j + 1) (by norm_num) (by rw [sP]; omega),
            own_not_tok hμ hn (by norm_num) (by rw [sP]; omega) fun h => by omega⟩
        · have hcl : 15 + 3 * H.n ≤ H.curW.length := by
            simp only [VtHonest.curW, VtHonest.words, List.length_append, List.length_cons, List.length_nil,
              h.hx4, h.hbcW, h.hxR]
            omega
          exact Or.inl ⟨_, rfl, (B.cur, H.curW), by simp [VtHonest.linL], by simp only; omega,
            by simp only; omega⟩
      · -- every other callee: placed loading from `regX`
        obtain ⟨T, hT, hTk⟩ : ∃ T ∈ List.replicate 94 (fun k ↦ k.PlacedIn coreProgram fs cert
            (vtRk H B o k.name)), T k := by
          generalize flatCalls vtPre σh = cs at hkT hlen hck
          exact kidsT_mem hkT hlen c k hck htk
        rw [List.eq_of_mem_replicate hT] at hTk
        have hne : ¬ k.name = fn_idx% «verify_tables_loop0» := by rw [hkn]; exact hl0
        have hP : k.PlacedIn coreProgram fs cert (H.regX (B.at o)) := by
          simpa only [vtRk, hne, ↓reduceIte] using hTk
        have hkid : c.f ∈ vtKidS := vt_call_kid hdo hcm
        have hS := List.all_eq_true.mp vt_kids_hintsS _ hkid
        simp only [Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq] at hS
        refine ⟨H.regX (B.at o), fun A hA => Or.inl ((hP.reout vtU_outOnly).readsIn vtFlat.hpure
          (by rw [name_reout, hkn]; exact hkid)
          ⟨by rw [name_reout, hkn]; exact not_mem_hintsX (by rw [hS.1]; rfl),
            by rw [name_reout, hkn]; exact hS.2⟩ A hA),
          fun i hi => regX_loc hμ hn (hown _) hi⟩

end

end LeanVM.Guest.B1.Tables
