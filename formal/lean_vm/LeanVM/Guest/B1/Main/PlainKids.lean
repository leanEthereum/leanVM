/-
  LeanVM.Guest.B1.Main.PlainKids

  The plain reads of `main`'s callees without token loads: in their input region (`Tree.PlainIn`), by their
  completeness (`CompleteAtDTBR.andPlain`, `CompleteAtDTBR.andPlainLoop`) or, for `exponent_tables`, in its own
  table; a token-free callee's data cells off the token cells of its caller.
-/

module

public import LeanVM.Guest.B1.Main.MainKO
public import LeanVM.Guest.B1.Main.HintsX
public import LeanVM.Guest.B1.Main.ExpTablesAt
public import LeanVM.Guest.Memory.RetokShape
public import LeanVM.Guest.Memory.GuestHints
public import LeanVM.Guest.B1.Common.TokCoverPlain
public import LeanVM.Guest.B1.Tables.KeccakT
import LeanVM.Guest.CoreIds
import LeanVM.Parameters.Generator
import LeanVM.Guest.ValRef
import LeanVM.Guest.LitRef
import LeanVM.Guest.Data.ValNames.exponent_tables
public import LeanVM.Guest.Data.NameStrings

/-!
# Plain reads of `main`'s token-free callees

* `accs_nil_of_every`: a valid tree no node of which loads a token accesses no token cell.
* `plainIn_of_relAt`: a placed tree of a function passing the heap hint check (`HintsS`), accessing no token cell,
  its loads in `R`, has `PlainIn R`. `CompleteAtDTBR.andPlain`: a callee's completeness with `PlainIn` on its input
  region; `CompleteAtDTBR.andPlainLoop` for a loop helper writing its heap hints into that region (`LoopStep`);
  `CompleteAtDTBR.andPlainOn` from its placed trees' `PlainIn` (`PlainOn`).
* `plReach`: the functions `main_loop2`, `main_loop3`, `da_verify` and `statement_digest` reach, none loading a token.
* `et_plainIn`: a valid `exponent_tables` tree reads only its table; `et_bufAddrs`: its table's cells are its own.
* `dataAddrs_kid_off`: at a placed node loading no token, its callees covered, a data cell of a callee accessing no
  token cell is a data cell of the node off its token cells.
* `kidsT_all`: callees' trees satisfying their predicates satisfy what each of those implies.
-/

namespace LeanVM.Guest.B1.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
open LeanVM.Guest.EndExec (guestTk)
open LeanVM.Protocol.Verifier (gen)
open LeanVM.Guest.B1 (OwnNoLoad noLoadIn coverIn subIn InL reachIdx CompleteAtDTBR)

@[expose] public section

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ}

/-! ## Token-free trees -/

/-- **A valid tree no node of which loads a token accesses no token cell.** -/
theorem accs_nil_of_every {rd : Reader} : ∀ (t : Tree) (args rets : List E), t.Valid coreProgram rd args rets →
    t.Every (OwnNoLoad guestTk) → t.accs coreProgram guestTk = [] := by
  refine Tree.rec_mem (fun f σ bufs kids ih => ?_) (fun f σ => ?_)
  · intro args rets hv he
    rw [Tree.every_node] at he
    rw [accs_noLoad hv he.1]
    have hv' := hv
    obtain ⟨fn, hf, -, es, vs, hw, -, -, hk⟩ := hv'
    refine List.flatten_eq_nil_iff.mpr fun l hl => ?_
    obtain ⟨k, hk', rfl⟩ := List.mem_map.mp hl
    rcases kidsValid_mem hk hk' with ⟨a, r, hkv⟩ | ⟨g, σ', rfl⟩
    · exact ih k hk' a r hkv (B1.everyKids_mem he.2 k hk')
    · exact accs_phantom
  · intro _ _ _ _
    exact accs_phantom

/-- **A valid tree of a load-free set of functions accesses no token cell.** -/
theorem accs_nil_of_noLoad {L M : List ℕ} (hM : coverIn M = true) (hLM : subIn L M = true)
    (hL : noLoadIn L = true) {t : Tree} {rd : Reader} {args rets : List E}
    (hv : t.Valid coreProgram rd args rets) (hn : InL L t.name) : t.accs coreProgram guestTk = [] :=
  accs_nil_of_every t args rets hv (every_of_everyIn (B1.coreProgram_noLoadIn hM hLM hL rd) t hv hn)

/-- **A placed tree of a function passing the heap hint check, accessing no token cell, its loads in `R`, reads in
`R` or off its token cells.** -/
theorem plainIn_of_relAt {rd : Reader} {t : Tree} {R : ℕ → Prop} {p : ℕ × ℕ} {args rets : List E}
    (hv : t.Valid coreProgram rd args rets) (hb : t.BufsOk coreProgram) (hp : t.Placed coreProgram fs cert p)
    (hl : t.LoadsIn coreProgram fs cert R p) (hS : HintsS t.name) (hacc : t.accs coreProgram guestTk = []) :
    t.PlainIn coreProgram guestTk R :=
  plainIn_of_nil hp hacc (plainLoc_of t R p hp hl
    (hintsIn_of_hintsQ t R R p hl (fun _ h => Or.inr h) (hintsQ_of_closed coreProgram_hintsClosed R t p hv hb hp hS))
    (every_plainShaped (every_noRead (fun _ _ hf => ⟨_, chkH_calleesR (chkH_find hf).2⟩) hv)))

/-- **A callee's completeness with its plain reads in its input region**, the callee passing the heap hint check and
accessing no token cell. -/
theorem _root_.LeanVM.Guest.B1.CompleteAtDTBR.andPlain {k : ℕ} {f : FnId} {Lin : Layout} {args : List E}
    {Out : List E → Layout → Prop} {T : Reader → Tree → Prop} {B : ℕ}
    (h : CompleteAtDTBR fs cert k f Lin args Out T B) (hS : HintsS f)
    (hacc : ∀ (rd : Reader) (t : Tree) (rets : List E), t.name = f → t.Valid coreProgram rd args rets →
      t.accs coreProgram guestTk = []) :
    CompleteAtDTBR fs cert k f Lin args Out
      (fun rd t => T rd t ∧ t.PlainIn coreProgram guestTk (RegionL Lin)) B := fun fp =>
  let ⟨n, Lown, rets, Lout, hn, ho, hw, hd, hr⟩ := h fp
  ⟨n, Lown, rets, Lout, hn, ho, hw, hd, fun rd hl hm =>
    let ⟨t, ht, hT⟩ := hr rd hl hm
    ⟨t, ht, hT, plainIn_of_relAt ht.2.1 ht.2.2.1 ht.2.2.2.1 ht.2.2.2.2.2.1 (ht.1 ▸ hS)
      (hacc rd t rets ht.1 ht.2.1)⟩⟩

/-- **A callee's placed trees satisfying `T` read in its input region or off their token cells.** -/
def PlainOn (fs : FnId → ℕ) (cert : FnId → V → ℕ) (f : FnId) (Lin : Layout) (args : List E)
    (T : Reader → Tree → Prop) : Prop :=
  ∀ (rd : Reader) (t : Tree) (rets : List E) (fp : ℕ), t.name = f → t.Valid coreProgram rd args rets →
    t.BufsOk coreProgram → t.Placed coreProgram fs cert (fp, fp + t.block fs coreProgram.loop) →
    t.LoadsIn coreProgram fs cert (RegionL Lin) (fp, fp + t.block fs coreProgram.loop) → T rd t →
      t.PlainIn coreProgram guestTk (RegionL Lin)

/-- **A callee's completeness with its plain reads in its input region**, its placed trees so (`PlainOn`). -/
theorem _root_.LeanVM.Guest.B1.CompleteAtDTBR.andPlainOn {k : ℕ} {f : FnId} {Lin : Layout} {args : List E}
    {Out : List E → Layout → Prop} {T : Reader → Tree → Prop} {B : ℕ}
    (h : CompleteAtDTBR fs cert k f Lin args Out T B) (hP : PlainOn fs cert f Lin args T) :
    CompleteAtDTBR fs cert k f Lin args Out
      (fun rd t => T rd t ∧ t.PlainIn coreProgram guestTk (RegionL Lin)) B := fun fp =>
  let ⟨n, Lown, rets, Lout, hn, ho, hw, hd, hr⟩ := h fp
  ⟨n, Lown, rets, Lout, hn, ho, hw, hd, fun rd hl hm =>
    let ⟨t, ⟨htn, hv, hb, hp, htot, hli, hD⟩, hT⟩ := hr rd hl hm
    ⟨t, ⟨htn, hv, hb, hp, htot, hli, hD⟩, hT, hP rd t rets fp htn hv hb hp hli hT⟩⟩

/-- **A loop helper's completeness with its plain reads in its input region**: its iterations write their heap
hints into that region or words they load (`LoopStep`) from arguments meeting `Inv`, its other callees pass the
heap hint check, and it accesses no token cell. -/
theorem _root_.LeanVM.Guest.B1.CompleteAtDTBR.andPlainLoop {k : ℕ} {f : FnId} {fn : Fn} {Lin : Layout}
    {args : List E} {Out : List E → Layout → Prop} {T : Reader → Tree → Prop} {B : ℕ} {Inv : List E → Prop}
    (h : CompleteAtDTBR fs cert k f Lin args Out T B) (hf : coreProgram.find? f = some fn)
    (hcl : ∀ c ∈ Stmt.blockCallees fn.body, c = f ∨ HintsS c) (hst : ∀ rd, LoopStep rd (RegionL Lin) f fn Inv)
    (hI : Inv args)
    (hacc : ∀ (rd : Reader) (t : Tree) (rets : List E), t.name = f → t.Valid coreProgram rd args rets →
      t.accs coreProgram guestTk = []) :
    CompleteAtDTBR fs cert k f Lin args Out
      (fun rd t => T rd t ∧ t.PlainIn coreProgram guestTk (RegionL Lin)) B := fun fp =>
  let ⟨n, Lown, rets, Lout, hn, ho, hw, hd, hr⟩ := h fp
  ⟨n, Lown, rets, Lout, hn, ho, hw, hd, fun rd hl hm =>
    let ⟨t, ⟨htn, hv, hb, hp, htot, hli, hD⟩, hT⟩ := hr rd hl hm
    ⟨t, ⟨htn, hv, hb, hp, htot, hli, hD⟩, hT, plainIn_of_nil hp (hacc rd t rets htn hv)
      (plainLoc_of t _ _ hp hli
        (hintsIn_of_hintsQ t _ _ _ hli (fun _ h => Or.inr h)
          (hintsQ_loop hf coreProgram_hintsClosed hcl (hst rd) t _ hv hb hp htn hI))
        (every_plainShaped (every_noRead (fun _ _ hf => ⟨_, chkH_calleesR (chkH_find hf).2⟩) hv)))⟩⟩

/-! ## The signature loops, `da_verify` and `statement_digest` -/

/-- `main`'s callees without token loads but its static ones. -/
noncomputable def plStart : List ℕ :=
  [idx% «main_loop2», idx% «main_loop3», idx% «da_verify», idx% «statement_digest»]

/-- The functions `plStart` reaches, those included. -/
noncomputable def plReach : List ℕ := reachIdx 24 plStart (Count.idxMask plStart) plStart

theorem pl_cover : coverIn plReach = true := by decide +kernel

theorem pl_sub : subIn plReach plReach = true := by decide +kernel

theorem pl_noLoad : noLoadIn plReach = true := by decide +kernel

theorem pl_start : subIn plStart plReach = true := by decide +kernel

theorem pl_inL {i : ℕ} (hi : i ∈ plStart) : InL plReach (i + 1) := by
  obtain ⟨h1, h2⟩ := B1.inMask_sound (List.all_eq_true.mp pl_start i hi)
  exact ⟨i, h1, h2, rfl⟩

/-- **A valid tree of `main_loop2`, `main_loop3`, `da_verify` or `statement_digest` accesses no token cell.** -/
theorem pl_accs {i : ℕ} (hi : i ∈ plStart) {t : Tree} {rd : Reader} {args rets : List E}
    (hv : t.Valid coreProgram rd args rets) (hn : t.name = i + 1) : t.accs coreProgram guestTk = [] :=
  accs_nil_of_noLoad pl_cover pl_sub pl_noLoad hv (by rw [hn]; exact pl_inL hi)

/-- **A valid tree of `exponent_tables` or a duplicate-claim loop accesses no token cell.** -/
theorem static_accs {t : Tree} {rd : Reader} {args rets : List E} (hv : t.Valid coreProgram rd args rets)
    (hn : t.name = fn_idx% «exponent_tables» ∨ t.name = fn_idx% «main_loop0» ∨ t.name = fn_idx% «main_loop1») :
    t.accs coreProgram guestTk = [] := by
  refine accs_nil_of_noLoad static_cover static_sub static_noLoad hv ?_
  rcases hn with h | h | h <;> rw [h]
  · exact ⟨idx% «exponent_tables», by simp [staticReach], by rw [coreProgram_length]; decide, rfl⟩
  · exact ⟨idx% «main_loop0», by simp [staticReach], by rw [coreProgram_length]; decide, rfl⟩
  · exact ⟨idx% «main_loop1», by simp [staticReach], by rw [coreProgram_length]; decide, rfl⟩

/-! ## `exponent_tables` -/

private theorem et_lists' :
    (etAs.map Stmt.atom).filterMap Main.Stmt.allocSz =
      [(.n (val% «exponent_tables» "g_squares"), .inl lit% B1.expTabN)] ∧
    (etAs.map Stmt.atom).filterMap Main.Stmt.callS = [] := by
  decide +kernel

/-- **A valid `exponent_tables` tree**: its path the table's atoms, no callee, one `HeapBuf` the table's size. -/
theorem et_tree {rd : Reader} {σ : Val} {bufs : List ℕ} {kids : List Tree} {args rets : List E}
    (hv : (Memory.Tree.node fn_idx% «exponent_tables» σ bufs kids).Valid coreProgram rd args rets)
    (hb : (Memory.Tree.node fn_idx% «exponent_tables» σ bufs kids).BufsOk coreProgram) :
    (Memory.Tree.node fn_idx% «exponent_tables» σ bufs kids).events coreProgram =
      (etAs.map Stmt.atom).flatMap (Main.slEvs σ) ∧ kids = [] ∧ bufs = [lit% B1.expTabN] ∧
      allocDsts ((etAs.map Stmt.atom).flatMap (Main.slEvs σ)) = [.n (val% «exponent_tables» "g_squares")] := by
  obtain ⟨fn, hf, -, es, vs, hw, -, -, hk⟩ := hv
  rw [find_exponent_tables, Option.some.injEq] at hf
  subst hf
  have hw' := Main.walk_straight σ [.n (val% «exponent_tables» "s9#0")] (etAs.map Stmt.atom) et_straight
  rw [← et_split, hw] at hw'
  cases hw'
  have he := Memory.events_node (bufs := bufs) (kids := kids) find_exponent_tables hw
  obtain ⟨hpd, hpa, -, hpc⟩ := Main.straight_parts σ _ et_straight
  rw [hpc, et_lists'.2] at hk
  rw [Tree.BufsOk, he, hpa, et_lists'.1] at hb
  refine ⟨he, ?_, hb.1, by rw [hpd, et_lists'.1]; rfl⟩
  cases kids with
  | nil => rfl
  | cons _ _ => exact hk.elim

/-- **A valid `exponent_tables` tree reads only its table**, its own `HeapBuf`, accessing no token cell. -/
theorem et_plainIn {rd : Reader} {t : Tree} {args rets : List E} (hn : t.name = fn_idx% «exponent_tables»)
    (hv : t.Valid coreProgram rd args rets) (hb : t.BufsOk coreProgram) :
    t.PlainIn coreProgram guestTk (fun _ => False) := by
  have hacc := static_accs hv (Or.inl hn)
  cases t with
  | phantom => exact hv.elim
  | node f σ bufs kids =>
  have hf : f = fn_idx% «exponent_tables» := hn
  subst hf
  obtain ⟨he, rfl, rfl, hd⟩ := et_tree hv hb
  intro A hA
  refine Or.inr ⟨Or.inl (bufAddrs_node.mpr (Or.inl ?_)), by rw [hacc]; exact List.not_mem_nil⟩
  rcases mem_plainAddrs_node.mp hA with ⟨e, he', hAe⟩ | ⟨k, hk, -⟩
  · rw [he] at he'
    obtain ⟨s, hs, hes⟩ := List.mem_flatMap.mp he'
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hs
    simp only [Main.slEvs, List.mem_singleton] at hes
    subst hes
    simp only [etAs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap,
      List.mem_range] at ha
    rcases ha with (rfl | ⟨j, hj, rfl | rfl⟩) | rfl
    · simp [Ev.plainAddrs, Core.Hint.heapAddrs] at hAe
    · simp [Ev.plainAddrs, atomEqns] at hAe
    · simp only [Ev.plainAddrs] at hAe
      split at hAe
      · exact (List.not_mem_nil hAe).elim
      · rw [List.mem_singleton] at hAe
        refine ⟨(.n (val% «exponent_tables» "g_squares"), lit% B1.expTabN), ?_, etOff j, etOff_lt hj, hAe⟩
        rw [he, hd]
        exact List.mem_singleton_self _
    · simp [Ev.plainAddrs, atomEqns] at hAe
  · exact (List.not_mem_nil hk).elim

/-- **An `exponent_tables` tree's table cells are its own**, from its `HeapBuf`'s first word. -/
theorem et_bufAddrs {rd : Reader} {σ : Val} {bufs : List ℕ} {kids : List Tree} {args rets : List E} {q : ℕ × ℕ}
    (hv : (Memory.Tree.node fn_idx% «exponent_tables» σ bufs kids).Valid coreProgram rd args rets)
    (hb : (Memory.Tree.node fn_idx% «exponent_tables» σ bufs kids).BufsOk coreProgram)
    (hp : (Memory.Tree.node fn_idx% «exponent_tables» σ bufs kids).Placed coreProgram fs cert q)
    {j : ℕ} (hj : j < lit% B1.expTabN) :
    (Memory.Tree.node fn_idx% «exponent_tables» σ bufs kids).BufAddrs coreProgram (addressOfIndex (q.2 + j)) := by
  obtain ⟨he, rfl, rfl, hd⟩ := et_tree hv hb
  rw [placed_node, he] at hp
  have h0 : σ (.n (val% «exponent_tables» "g_squares")) = ofK (addressOfIndex q.2) := by
    have := hp.1.1
    rw [hd] at this
    simpa [bases] using this
  refine bufAddrs_node.mpr (Or.inl ⟨(.n (val% «exponent_tables» "g_squares"), lit% B1.expTabN), ?_, j, hj, ?_⟩)
  · rw [he, hd]; exact List.mem_singleton_self _
  · rw [h0, addr_gpow]

/-! ## A token-free callee's data -/

/-- **A placed node's first callee** sits right after its `HeapBuf`s, the node no loop helper. -/
theorem placed_kid0 {P : Core.Program} {f : FnId} {σ : Val} {bufs : List ℕ} {k : Tree} {ks : List Tree}
    {p : ℕ × ℕ} (hl : P.loop f = false) (hp : (Memory.Tree.node f σ bufs (k :: ks)).Placed P fs cert p) :
    k.Placed P fs cert (p.2 + bufs.sum, p.2 + bufs.sum + k.block fs P.loop) := by
  rw [placed_node] at hp
  have h := hp.2
  rw [kidPos, hl] at h
  simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons, basesC, Tree.sz] at h
  exact (placedKids_cons.mp h).1

/-- **A data cell of a callee accessing no token cell**, at a placed node loading no token whose callees are
covered, is a data cell of the node off its token cells. -/
theorem dataAddrs_kid_off {P : Core.Program} {tk : FnId → V → Bool} {rd : Reader} {f : FnId} {σ : Val}
    {bufs : List ℕ} {kids : List Tree} {p : ℕ × ℕ} {args rets : List E}
    (hv : (Memory.Tree.node f σ bufs kids).Valid P rd args rets) (hb : (Memory.Tree.node f σ bufs kids).BufsOk P)
    (hp : (Memory.Tree.node f σ bufs kids).Placed P fs cert p)
    (hpb : p.1 + (Memory.Tree.node f σ bufs kids).block fs P.loop ≤ p.2)
    (hbd : p.2 + (Memory.Tree.node f σ bufs kids).total fs ≤
      2 ^ 64 - 1 + (Memory.Tree.node f σ bufs kids).block fs P.loop)
    (hfit : (Memory.Tree.node f σ bufs kids).Every (RunsFitAt P fs cert))
    (hn : ∀ e ∈ (Memory.Tree.node f σ bufs kids).events P, NoTokLoad (tk f) e)
    (hkc : ∀ k ∈ kids, k.TokCover P tk) {k : Tree} (hk : k ∈ kids) (hk0 : k.accs P tk = []) {A : K}
    (hA : k.DataAddrs P A) :
    (Memory.Tree.node f σ bufs kids).DataAddrs P A ∧ (true, A) ∉ (Memory.Tree.node f σ bufs kids).accs P tk := by
  refine ⟨dataAddrs_kid hk hA, fun hT => ?_⟩
  have hacc := accs_noLoad hv hn
  have hkv : Tree.KidsValid P rd σ (calls ((Memory.Tree.node f σ bufs kids).events P)) kids := by
    obtain ⟨fn, hf, -, es, vs, hw, -, -, hk⟩ := hv
    rw [Memory.events_node hf hw]; exact hk
  have hfit' := hfit
  rw [Tree.every_node] at hfit'
  set ps := kidPos fs P.loop p f bufs (kids.map (Tree.sz fs P.loop)) with hps
  have hlen : ps.length = kids.length := by rw [hps, length_kidPos, List.length_map]
  have hplace := kids_place hp hb hpb hbd
  let S : Tree × (ℕ × ℕ) → K → Prop := fun x A =>
    ∃ i, A = addressOfIndex i ∧ InReg (x.1.sz fs P.loop) x.2 i ∧ i < 2 ^ 64 - 1
  have hapart : (kids.zip ps).Pairwise fun x y => ∀ A, S x A → S y A → False := by
    have hpw := kidPos_pairwise (bufs := bufs) (p := p) (sz_le (fs := fs) (lp := P.loop) kids)
      (by rw [← block_node]; exact hpb)
    rw [← hps, List.zip_map_left, List.pairwise_map] at hpw
    refine hpw.imp_of_mem fun {x y} _ _ hd A ⟨i, hi, hix, hib⟩ ⟨j, hj, hjy, hjb⟩ => ?_
    have : i = j := gpow_injOn (by simpa using hib) (by simpa using hjb) (hi.symm.trans hj)
    subst this
    exact hd i hix hjy
  rw [hacc] at hT
  obtain ⟨l, hl, hAl⟩ := List.mem_flatten.mp hT
  obtain ⟨k', hk', rfl⟩ := List.mem_map.mp hl
  obtain ⟨q', hx'⟩ := exists_zip_of_mem (l2 := ps) (by omega) hk'
  obtain ⟨hkp', hkb', hkpb', hkbd', -⟩ := hplace _ hx'
  rcases kidsValid_mem hkv hk' with ⟨a, r, hkv'⟩ | ⟨g, σ', rfl⟩
  · obtain ⟨i, hi, h1, h2⟩ := accs_reg hkv' hkb' hkp' hkpb' hkbd' (hkc _ hk') hAl
    have hin : InReg (k'.sz fs P.loop) q' i := Or.inr ⟨h1, by simpa only [Tree.sz] using h2⟩
    obtain ⟨q, hx⟩ := exists_zip_of_mem (l2 := ps) (by omega) hk
    obtain ⟨hkp, hkb, hkpb, hkbd, -⟩ := hplace _ hx
    obtain ⟨j, hj, hjn⟩ := dataAddrs_reg hkp hkb hkpb (Tree.everyKids_mem hfit'.2 k hk) hA
    have hxy := eq_of_pairwise_apart hapart hx hx' _ ⟨j, hj, hjn, inReg_lt hkpb hkbd hjn⟩
      ⟨i, hi, hin, inReg_lt hkpb' hkbd' hin⟩
    simp only [Prod.mk.injEq] at hxy
    rw [← hxy.1, hk0] at hAl
    exact List.not_mem_nil hAl
  · rw [accs_phantom] at hAl; exact List.not_mem_nil hAl

/-! ## Callees' predicates -/

/-- **Callees' trees satisfying their predicates satisfy what each of those implies**, phantoms too. -/
theorem kidsT_all {rd : Reader} {σ : Val} {X : Tree → Prop} (hph : ∀ g σ', X (.phantom g σ')) :
    ∀ {cs : List Call} {Ts : List (Tree → Prop)} {ks : List Tree}, Tree.KidsValid coreProgram rd σ cs ks →
      cs.length ≤ Ts.length → KidsT cs Ts ks → (∀ T ∈ Ts, ∀ t, T t → X t) → ∀ k ∈ ks, X k
  | [], _, [], _, _, _, _, k, hk => (List.not_mem_nil hk).elim
  | c :: cs, T :: Ts, k :: ks, ⟨_, hc, hv⟩, hl, ⟨h1, h2⟩, hX, k', hk' => by
      rcases List.mem_cons.mp hk' with rfl | hk'
      · by_cases ht : c.taken = true
        · exact hX T List.mem_cons_self _ (h1 ht)
        · rw [ite_eq_right ht] at hc
          obtain ⟨⟨g, σ', rfl⟩, -⟩ := hc
          exact hph g σ'
      · exact kidsT_all hph hv (by simpa using hl) h2 (fun T' hT' => hX T' (List.mem_cons_of_mem _ hT')) k' hk'
  | _ :: _, [], _, _, hl, _, _, _, _ => absurd hl (by simp)
  | [], _, _ :: _, h, _, _, _, _, _ | _ :: _, _, [], h, _, _, _, _, _ => h.elim

end
end LeanVM.Guest.B1.Main
