/-
  LeanVM.Guest.B1.Main.L5KO

  `main`'s children loop decorated on its token-access cells and covered by owners (`KO`), its callees so: a node
  without token values or `KECCAK` atoms whose callees are `KO` is `KO`, at any frame pointer, its words past its
  block at most the order of `g`.
-/

module

public import LeanVM.Guest.B1.Main.MainKO
public import LeanVM.Guest.B1.Main.MainGoalsL5TBR
public import LeanVM.Guest.B1.Main.L5RPops
public import LeanVM.Guest.B1.Main.L5E
public import LeanVM.Guest.Memory.RetokWin
public import LeanVM.Guest.CoreMode.Fam.RefKeccakFns
import LeanVM.Guest.B1.Digest.ClaimOwn
import LeanVM.Guest.B1.Main.MainHonestT
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.main_loop4

/-!
# The children loop, `KO`

* `kid_win`: a callee's words past its block are at most the order of `g` when its caller's are.
* `ko_node_win`: a valid placed node without token values, `KNode` with no states, its words past its block at most
  the order of `g`, is `KO` when each callee, so placed, is.
* `l5_noTok`, `l5_knode`: `main_loop4` has no token value and no `KECCAK` atom.
* `kidsT_forall`: a fact of every callee from the predicates on the entered calls' trees.
* `L5FromD.toL5From`; `l5FromD_ko`: a valid placed tree of `L5FromD`, its words past its block at most the order
  of `g`, is `KO` when its claim lists',
  statement digests' and `verify_sub` calls' trees are.
* `l5_completeAtTBRD`, `mainGoalL5TBRD`: `l5_completeAtTBR`, `mainGoalL5TBR` with a predicate on each statement
  digest's tree implied by its digest (`StatementDigestOut`).
* `CompleteAtDTBR.monoPl`: a tree predicate from the tree's placement at its frame pointer and its words.
* `b5_le_mainBH`: the children loop's bound is at most `main`'s words when there are children.
* `mainGoalsRR_l5EK`: `mainGoalsRR_l5E` with the loop's tree `KO`, its claim lists' and `verify_sub` calls' trees
  `KO`, statement digests' trees `KO` given their digests, the loop's words at most `2^64 - 1`.
-/

namespace LeanVM.Guest.B1.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.EndExec
open LeanVM.Guest.Value LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier LeanVM.Node
open LeanVM.Guest.B1.Digest (StatementDigestOut tokCover_noTok noTokLoad_of)
open LeanVM.Guest.B1 (CompleteAtDTB CompleteAtDTBR CompleteAtLR Returns LowDef)

@[expose] public section

/-- **A callee's words past its block are at most the order of `g`** when its caller's are. -/
theorem kid_win {fs : FnId → ℕ} {f : FnId} {σ : Val} {bufs : List ℕ}
    {kids : List Memory.Tree} {p : ℕ × ℕ}
    (hpb : p.1 + (Memory.Tree.node f σ bufs kids).block fs coreProgram.loop ≤ p.2)
    (htot : (Memory.Tree.node f σ bufs kids).total fs ≤
      2 ^ 64 - 1 + (Memory.Tree.node f σ bufs kids).block fs coreProgram.loop)
    {k : Memory.Tree} {q : ℕ × ℕ}
    (hx : (k, q) ∈ kids.zip (kidPos fs coreProgram.loop p f bufs (kids.map (Memory.Tree.sz fs coreProgram.loop)))) :
    q.1 + k.block fs coreProgram.loop ≤ q.2 ∧ k.total fs ≤ 2 ^ 64 - 1 + k.block fs coreProgram.loop := by
  rw [block_node] at hpb
  have hxz : (k.sz fs coreProgram.loop, q) ∈ (kids.map (Memory.Tree.sz fs coreProgram.loop)).zip
      (kidPos fs coreProgram.loop p f bufs (kids.map (Memory.Tree.sz fs coreProgram.loop))) := by
    rw [List.zip_map_left]; exact List.mem_map.mpr ⟨_, hx, rfl⟩
  have h1 : q.1 + k.block fs coreProgram.loop ≤ q.2 :=
    (kidPos_regions (bufs := bufs) (p := p) (sz_le (fs := fs) (lp := coreProgram.loop) kids) hpb _ hxz).1
  obtain ⟨c1, c2⟩ := kidPos_cursor (sz_le (fs := fs) (lp := coreProgram.loop) kids) _ hxz
  have c2' : q.2 + k.total fs + (if coreProgram.loop f = true then
      lastBlock (kids.map (Memory.Tree.sz fs coreProgram.loop)) else 0) ≤
      p.2 + bufs.sum + Memory.Tree.totalKids fs kids + k.block fs coreProgram.loop := by
    have := c2; rw [sum_map_sz] at this; exact this
  have htot' : fs f + Memory.Tree.totalKids fs kids + bufs.sum ≤ 2 ^ 64 - 1 +
      (fs f + if coreProgram.loop f = true then lastBlock (kids.map (Memory.Tree.sz fs coreProgram.loop)) else 0) := by
    rw [total_node, block_node, nodeBlock] at htot; exact htot
  have c1' : p.2 + bufs.sum ≤ q.2 := c1
  refine ⟨h1, ?_⟩
  clear htot c1 c2
  generalize (2 : ℕ) ^ 64 - 1 = B at htot' ⊢
  omega

/-- **A placed node without token values, `KNode` with no states, its words past its block at most the order of
`g`, is `KO`** when each callee, so placed, is. -/
theorem ko_node_win {fs : FnId → ℕ} {cert : FnId → V → ℕ} {rd : Reader} {f : FnId} {σ : Val} {bufs : List ℕ}
    {kids : List Memory.Tree} {p : ℕ × ℕ} {args rets : List E}
    (hv : (Memory.Tree.node f σ bufs kids).Valid coreProgram rd args rets)
    (hb : (Memory.Tree.node f σ bufs kids).BufsOk coreProgram)
    (hp : (Memory.Tree.node f σ bufs kids).Placed coreProgram fs cert p)
    (hpb : p.1 + (Memory.Tree.node f σ bufs kids).block fs coreProgram.loop ≤ p.2)
    (htot : (Memory.Tree.node f σ bufs kids).total fs ≤
      2 ^ 64 - 1 + (Memory.Tree.node f σ bufs kids).block fs coreProgram.loop)
    (htk : ∀ v, guestTk f v = false) (hn : KNode coreProgram guestTk f σ (fun _ => zeroState) [])
    (hk : ∀ k ∈ kids, ∀ (q : ℕ × ℕ) (a r : List E), k.Valid coreProgram rd a r → k.BufsOk coreProgram →
      k.Placed coreProgram fs cert q → q.1 + k.block fs coreProgram.loop ≤ q.2 →
      k.total fs ≤ 2 ^ 64 - 1 + k.block fs coreProgram.loop → KO k) :
    KO (Memory.Tree.node f σ bufs kids) := by
  have hv' := hv
  obtain ⟨fn, hf, -, es, vs, hw, -, -, hkv⟩ := hv'
  have hp' := placed_node.mp hp
  have hb' := hb
  rw [Memory.Tree.BufsOk] at hb'
  have hl : (kidPos fs coreProgram.loop p f bufs (kids.map (Memory.Tree.sz fs coreProgram.loop))).length =
      kids.length := by
    rw [length_kidPos, List.length_map]
  have hkk : ∀ k ∈ kids, KO k ∧ k.TokOwn coreProgram guestTk := by
    intro k hk'
    obtain ⟨q, hx⟩ := exists_zip_of_mem
      (l2 := kidPos fs coreProgram.loop p f bufs (kids.map (Memory.Tree.sz fs coreProgram.loop))) (by omega) hk'
    rcases kidsValid_mem hkv hk' with ⟨a, r, hkv'⟩ | ⟨g, σ', rfl⟩
    · obtain ⟨h1, h2⟩ := kid_win hpb htot hx
      have hkb := bufsOkKids_mem hb'.2 _ hk'
      have hkp := placedKids_zip hp'.2 _ hx
      have hko := hk k hk' q a r hkv' hkb hkp h1 h2
      exact ⟨hko, tokOwn_of_cover_win k q hkv' hkb hkp h1 h2 hko.2⟩
    · exact ⟨ko_phantom g σ', tokOwn_phantom⟩
  have hnl : ∀ e ∈ (Memory.Tree.node f σ bufs kids).events coreProgram, NoTokLoad (guestTk f) e :=
    fun e _ => noTokLoad_of htk e
  have hacc := accs_noLoad hv hnl
  have hdis := accs_kids_pairwise_win hp hb hpb htot fun k hk' => (hkk k hk').2.1
  refine ⟨Tree.KSpecOn.node hv htk hn (kids.map (accOwn guestTk)) ?_ hdis ?_,
    tokCover_noTok htk fun k hk' => (hkk k hk').1.2⟩
  · refine List.forall₂_iff_get.mpr ⟨by simp, fun i h1 _ => ?_⟩
    simp only [List.get_eq_getElem, List.getElem_map]
    exact (hkk _ (List.getElem_mem h1)).1.1
  · intro o ho A hA
    obtain ⟨k, hk', rfl⟩ := List.mem_map.mp ho
    obtain ⟨b, hbA⟩ := hA
    refine ⟨b, ?_⟩
    rw [hacc]
    exact List.mem_flatten.mpr ⟨_, List.mem_map.mpr ⟨k, hk', rfl⟩, hbA⟩

/-! ## `main_loop4` -/

theorem l5_tokBits : tokBits fn_idx% «main_loop4» = 0 := by decide +kernel

/-- `main_loop4` has no token value. -/
theorem l5_noTok : ∀ v, guestTk fn_idx% «main_loop4» v = false := fun v => by
  simp only [guestTk, tkOf, tb, l5_tokBits, Nat.zero_testBit]

theorem l5_not_keccak : fn_idx% «main_loop4» ∉ keccakFns := by decide +kernel

/-- **`main_loop4` is `KNode`**: it has no `KECCAK` atom. -/
theorem l5_knode {σ : Val} : KNode coreProgram guestTk fn_idx% «main_loop4» σ (fun _ => zeroState) [] :=
  KNode.of_free l5_not_keccak

/-- **A fact of every callee** from the predicates on the entered calls' trees, phantoms satisfying it. -/
theorem kidsT_forall {rd : Reader} {σ : Val} {X : Memory.Tree → Prop} :
    ∀ {cs : List Call} {Ts : List (Memory.Tree → Prop)} {ks : List Memory.Tree},
      Memory.Tree.KidsValid coreProgram rd σ cs ks → cs.length ≤ Ts.length → KidsT cs Ts ks →
      (∀ T ∈ Ts, ∀ k a r, T k → k.Valid coreProgram rd a r → X k) → (∀ g σ', X (.phantom g σ')) →
      ∀ k ∈ ks, X k
  | [], _, [], _, _, _, _, _ => by simp
  | c :: cs, T :: Ts, k :: ks, ⟨_, hc, hv⟩, hl, ⟨hT, hTs⟩, hX, hph => by
    intro k' hk'
    rcases List.mem_cons.mp hk' with rfl | hk'
    · by_cases ht : c.taken = true
      · simp only [ht, ↓reduceIte] at hc
        exact hX T List.mem_cons_self _ _ _ (hT ht) hc
      · simp only [ht] at hc
        obtain ⟨⟨_, _, rfl⟩, -⟩ := hc
        exact hph _ _
    · exact kidsT_forall hv (by simpa using hl) hTs (fun T' h => hX T' (List.mem_cons_of_mem _ h)) hph k' hk'
  | _ :: _, [], _, _, hl, _, _, _ => absurd hl (by simp)
  | [], _, _ :: _, h, _, _, _, _ => h.elim
  | _ :: _, _ :: _, [], h, _, _, _, _ => h.elim

theorem L5FromD.toL5From {ex es : ℕ → ℕ} {Pxs Pss Pds Pvs : ℕ → Memory.Tree → Prop} :
    ∀ m c (t : Memory.Tree), L5FromD ex es Pxs Pss Pds Pvs m c t → L5From ex es Pxs Pss Pvs m c t
  | 0, _, _, h => h.elim
  | m + 1, c, _, ⟨σ, bufs, ks, e, h18, h19, hcl, hK⟩ =>
    ⟨σ, bufs, ks, e, h18, h19, hcl, kidsT_imp hK (.cons (fun _ h => h) (.cons (fun _ h => h)
      (.cons (fun _ _ => trivial) (.cons (fun _ h => h) (.cons (L5FromD.toL5From m (c + 1)) .nil)))))⟩

/-- **A valid placed tree of `L5FromD`, its words past its block at most the order of `g`, is `KO`** when its claim
lists', statement digests' and `verify_sub` calls' trees are. -/
theorem l5FromD_ko {fs : FnId → ℕ} {cert : FnId → V → ℕ} {rd : Reader} {ex es : ℕ → ℕ}
    {Pxs Pss Pds Pvs : ℕ → Memory.Tree → Prop} (hx : ∀ c t, Pxs c t → KO t) (hs : ∀ c t, Pss c t → KO t)
    (hd : ∀ c t, Pds c t → KO t) (hvs : ∀ c t, Pvs c t → KO t) :
    ∀ m c (t : Memory.Tree) (p : ℕ × ℕ) {args rets : List E}, t.Valid coreProgram rd args rets →
      t.BufsOk coreProgram → t.Placed coreProgram fs cert p → p.1 + t.block fs coreProgram.loop ≤ p.2 →
      t.total fs ≤ 2 ^ 64 - 1 + t.block fs coreProgram.loop →
      L5FromD ex es Pxs Pss Pds Pvs m c t → KO t := by
  intro m
  induction m with
  | zero => intro _ _ _ _ _ _ _ _ _ _ h; exact h.elim
  | succ m ih =>
    intro c t p args rets hv hb hp hpb hbd hL
    obtain ⟨σ, bufs, ks, rfl, -, -, hcl, hK⟩ := hL
    have hv' := hv
    obtain ⟨fn', hf', -, es', vs, hw, -, -, hkv⟩ := hv'
    rw [find_l5] at hf'
    obtain rfl := Option.some.inj hf'
    have hw' : walk σ (coreProgram.getD idx% «main_loop4» default).body = .ret (l5Evs σ) [] := by
      rw [l5_body, ← l5Body, l5Body_split]
      exact Main.walk_straight σ [] (l5Pre ++ [l5Tail]) l5Pre_straight
    rw [hw'] at hw
    cases hw
    rw [hcl] at hkv
    refine ko_node_win hv hb hp hpb hbd l5_noTok l5_knode (kidsT_forall hkv
      (by simp [l5CallList, l5TsD, l5Ts4D]) hK (fun T hT k _ _ hTk _ => ?_)
      fun g σ' _ _ _ _ _ _ _ _ => ko_phantom g σ')
    simp only [l5TsD, l5Ts4D, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
      or_false] at hT
    rcases hT with rfl | rfl | rfl | rfl | rfl
    · exact fun _ _ _ _ _ _ _ _ => hx c k hTk
    · exact fun _ _ _ _ _ _ _ _ => hs c k hTk
    · exact fun _ _ _ _ _ _ _ _ => hd c k hTk
    · exact fun _ _ _ _ _ _ _ _ => hvs c k hTk
    · exact fun q _ _ hkv' hkb hkp h1 h2 => ih (c + 1) k q hkv' hkb hkp h1 h2 hTk

/-! ## The loop with a predicate on its statement digests' trees -/

variable (fs : FnId → ℕ) (cert : FnId → V → ℕ)

/-- **`l5_completeAtTBR`, each statement digest's tree satisfying `Pds rd c`**, implied by its digest. -/
theorem l5_completeAtTBRD (SB : FnId → ℕ)
    (hSD : TotalLe coreProgram fs fn_idx% «statement_digest» (fun _ => SB fn_idx% «statement_digest»))
    {Bv Bxs Bss : ℕ → ℕ} {Lin : Layout} {W D Pi Cr nk : ℕ}
    {lxt cover lxs lst spc lss s0 s1 gsq cfresh : E} {kid : ℕ → KidH}
    {Pxs Pss Pds Pvs : Reader → ℕ → Memory.Tree → Prop}
    (hPd : ∀ c rd t args rets, t.name = fn_idx% «statement_digest» → t.Valid coreProgram rd args rets →
      StatementDigestOut rd args rets → Pds rd c t)
    (hnk : nk < 2 ^ 34)
    (hk : ∀ c < nk, KidOkC fs cert Lin W D Pi Cr lxt cover lxs lst spc lss s0 s1 gsq cfresh c
      (kid c))
    (hVT : ∀ c < nk, CompleteAtDTBR fs cert 20 fn_idx% «verify_sub» Lin
      [((kid c).pi s0 s1).1, ((kid c).pi s0 s1).2, s0, s1, gsq, cfresh * gen ^ (24 * c)]
      (Returns []) (fun rd => Pvs rd c) (Bv c))
    (hXT : ∀ c < nk, CompleteAtDTBR fs cert 23 fn_idx% «child_claim_list_digest» Lin
      [lxt, cover, (kid c).base, lxs, gen ^ (kid c).ex] (Returns [(kid c).cx.1, (kid c).cx.2])
      (fun rd => Pxs rd c) (Bxs c))
    (hST : ∀ c < nk, CompleteAtDTBR fs cert 23 fn_idx% «child_claim_list_digest» Lin
      [lst, spc, (kid c).base * gen ^ (kid c).ex, lss, gen ^ (kid c).es]
      (Returns [(kid c).cs.1, (kid c).cs.2]) (fun rd => Pss rd c) (Bss c)) :
    ∀ c < nk, CompleteAtDTBR fs cert 23 fn_idx% «main_loop4» Lin
      [gen ^ c, gen ^ nk, gen ^ W, lxt, cover, lxs, lst, spc, lss, gen ^ Cr,
        gen ^ D, s0, s1, gen ^ Pi, gsq, cfresh] (Returns [])
      (fun rd => L5FromD (fun c => (kid c).ex) (fun c => (kid c).es) (Pxs rd) (Pss rd) (Pds rd) (Pvs rd)
        (nk - c) c)
      (l5ChainB fs (fun c => l5K SB (Bxs c) (Bss c) (Bv c)) (nk - c - 1) c) := by
  have key : ∀ t c, c + 1 + t = nk → CompleteAtLR fs cert 23 fn_idx% «main_loop4» Lin
      [gen ^ c, gen ^ nk, gen ^ W, lxt, cover, lxs, lst, spc, lss, gen ^ Cr,
        gen ^ D, s0, s1, gen ^ Pi, gsq, cfresh] (Returns [])
      (fun rd => L5FromD (fun c => (kid c).ex) (fun c => (kid c).es) (Pxs rd) (Pss rd) (Pds rd) (Pvs rd)
        (t + 1) c)
      (· ≤ l5ChainB fs (fun c => l5K SB (Bxs c) (Bss c) (Bv c)) t c) := by
    intro t
    induction t with
    | zero =>
      intro c hc
      refine (l5_stepAtTBRD fs cert SB hSD (Pd := fun rd => Pds rd c) (hPd c) (Bt := 0)
        (Tt := fun _ _ => False) hnk (by omega) (hk c (by omega)) (fun h => absurd h (by omega))
        (hVT c (by omega)) (hXT c (by omega)) (hST c (by omega))).mono
        (fun x hx => le_of_le_of_eq hx ?_) fun _ _ ht => ht
      simp only [l5ChainB, show ¬ c + 1 < nk by omega, ↓reduceIte]
    | succ t ih =>
      intro c hc
      refine (l5_stepAtTBRD fs cert SB hSD (Pd := fun rd => Pds rd c) (hPd c) hnk (by omega) (hk c (by omega))
        (fun _ => ih (c + 1) (by omega)) (hVT c (by omega)) (hXT c (by omega)) (hST c (by omega))).mono
        (fun x hx => le_of_le_of_eq hx ?_) fun _ _ ht => ht
      simp only [l5ChainB, show c + 1 < nk by omega, ↓reduceIte]
  intro c hc
  rw [show nk - c = nk - c - 1 + 1 by omega]
  exact (key (nk - c - 1) c (by omega)).toDTBR

/-- **`mainGoalL5TBR`, each statement digest's tree satisfying `Pds rd c`**, implied by its digest. -/
theorem mainGoalL5TBRD (SB : FnId → ℕ)
    (hSD : TotalLe coreProgram fs fn_idx% «statement_digest» (fun _ => SB fn_idx% «statement_digest»))
    {Bv Bxs Bss : ℕ → ℕ} {fp : ℕ} {iv : Digest256} {s : NodeStatement} {w : NodeWitness}
    {bytecode : List K} {Pxs Pss Pds Pvs : Reader → ℕ → Memory.Tree → Prop}
    (hPd : ∀ c rd t args rets, t.name = fn_idx% «statement_digest» → t.Valid coreProgram rd args rets →
      StatementDigestOut rd args rets → Pds rd c t)
    (hbl : bytecode.length = 2 ^ bytecodeVars)
    (hrel : NodeRelation bytecode iv s w) (hl : GuestLimits s w)
    (hV : VerifySubGoalsTBR fs cert fp iv s w Pvs Bv)
    (hX : ChildListGoalsTBR fs cert fp iv s w Pxs Pss Bxs Bss) : (hm fs fp iv s w).nc ≠ 0 →
    CompleteAtDTBR fs cert 23 fn_idx% «main_loop4» (hLmain fs fp iv s w)
      ((hm fs fp iv s w).l5Args 1) (Returns [])
      (fun rd => L5FromD (hEx w) (hEs w) (Pxs rd) (Pss rd) (Pds rd) (Pvs rd) w.children.length 0)
      (l5B fs SB Bxs Bss Bv w) := by
  intro hnc
  have hnc16 := hl.children_le_sixteen
  have h := l5_completeAtTBRD fs cert SB hSD (Bv := Bv) (Bxs := Bxs) (Bss := Bss)
    (Lin := hLmain fs fp iv s w) (W := hP fs fp iv s w 8) (D := hP fs fp iv s w 4)
    (Pi := hP fs fp iv s w 5) (Cr := hP fs fp iv s w 7) (nk := w.children.length)
    (kid := hKid s w) (Pxs := Pxs) (Pss := Pss) (Pds := Pds) (Pvs := Pvs) hPd (by omega)
    (fun c hc => kidOk cert hbl hrel hl hV.goals
      (((hX c hc).1.toDTB (T' := fun _ => True) fun _ _ _ => trivial).toDT.toD)
      (((hX c hc).2.toDTB (T' := fun _ => True) fun _ _ _ => trivial).toDT.toD) hc)
    (fun c hc => by rw [hKid_pi iv (s := s) hc]; exact hV c hc) (fun c hc => (hX c hc).1)
    (fun c hc => (hX c hc).2) 0 (by have : w.children.length ≠ 0 := hnc; omega)
  rw [pow_zero, Nat.sub_zero] at h
  exact h

variable {fs cert} {fp : ℕ} {iv : Digest256} {s : NodeStatement} {w : NodeWitness} {bytecode : List K}

/-- **The children loop's bound is at most `main`'s words** when there are children. -/
theorem b5_le_mainBH {SB SK : FnId → ℕ} {d : MainData} {m : MainIn} {Lin : Layout} {b : MainBs}
    (h0 : m.nc ≠ 0) : b.B5 ≤ mainBH fs SB SK d m Lin b := by
  unfold mainBH mainB
  have : b.B5 ≤ kidsBoundL fs (mKids m Lin) (mBs fs SB SK m b) := by
    by_cases hd : m.nd = 1 <;> simp [mKids, mBs, kidsBoundL, hd, h0] <;> omega
  omega

/-- **A tree predicate from the tree's placement at its frame pointer**, its words within the bound, on the memories
the callee serves. -/
theorem _root_.LeanVM.Guest.B1.CompleteAtDTBR.monoPl {k : ℕ} {f : FnId} {Lin : Layout} {args : List E}
    {Out : List E → Layout → Prop} {T T' : Reader → Memory.Tree → Prop} {B : ℕ}
    (h : CompleteAtDTBR fs cert k f Lin args Out T B)
    (hT : ∀ rd fp t rets, LowDef k rd → MemL rd Lin → t.Valid coreProgram rd args rets → t.BufsOk coreProgram →
      t.Placed coreProgram fs cert (fp, fp + t.block fs coreProgram.loop) → t.total fs ≤ B → T rd t → T' rd t) :
    CompleteAtDTBR fs cert k f Lin args Out T' B := fun fp =>
  let ⟨n, Lown, rets, Lout, hn, ho, hw, hd, hr⟩ := h fp
  ⟨n, Lown, rets, Lout, hn, ho, hw, hd, fun rd hl hm =>
    let ⟨t, ⟨hnm, hv, hb, hp, htot, hrest⟩, hTt⟩ := hr rd hl hm
    ⟨t, ⟨hnm, hv, hb, hp, htot, hrest⟩, hT rd fp t rets hl (memL_append.mp hm).2 hv hb hp (htot ▸ hn) hTt⟩⟩

/-- **`MainGoalsRR.l5`, every node exact, the loop's tree `KO`**, `q` popping `l5PopsH`: each child's claim lists'
and `verify_sub` calls' trees `KO`, its statement digest's tree `KO` given its digest, the loop's words at most
`2^64 - 1`. -/
theorem mainGoalsRR_l5EK (hbl : bytecode.length = 2 ^ 23) (hn : NodeRelation bytecode iv s w)
    (hl : GuestLimits s w) {SB SK : FnId → ℕ} {Bv : ℕ → ℕ} {Pvs : ℕ → Memory.Tree → Prop} {q : MainPops}
    (hS : MainStatics fs SB SK) {px ps pv : ℕ → List Pop}
    (hSd : ∀ rd t args rets, t.name = fn_idx% «statement_digest» → t.Valid coreProgram rd args rets →
      StatementDigestOut rd args rets → KO t)
    (hV : VerifySubGoalsTBR fs cert fp iv s w
      (fun rd c t => ((Pvs c t ∧ SameStreams (t.pops coreProgram rd) (pv c)) ∧ t.Every (ExactAt coreProgram rd)) ∧
        KO t) Bv)
    (hX : ChildListGoalsTBR fs cert fp iv s w
      (fun rd c t => (ccHonest (hKid s w c).ex (hMonoX s w c) t ∧ t.pops coreProgram rd = px c) ∧ KO t)
      (fun rd c t => (ccHonest (hKid s w c).es (hMonoS s w c) t ∧ t.pops coreProgram rd = ps c) ∧ KO t)
      (fun c => B1.Digest.ccBM fs SB (hMonoX s w c) (hKid s w c).ex)
      (fun c => B1.Digest.ccBM fs SB (hMonoS s w c) (hKid s w c).es))
    (hq : ∀ rd, q.p5 rd = l5PopsH px ps pv s w)
    (hB : (hm fs fp iv s w).nc ≠ 0 → (mainBsH fs SB SK Bv s w).B5 ≤ 2 ^ 64 - 1) :
    (hm fs fp iv s w).nc ≠ 0 →
    CompleteAtDTBR fs cert 23 fn_idx% «main_loop4» (hLmain fs fp iv s w)
      ((hm fs fp iv s w).l5Args 1) (Returns [])
      (mainPredsHP fs SB SK Bv Pvs iv s w q).withExact.withKO.P5 (mainBsH fs SB SK Bv s w).B5 := by
  intro h0
  have hnc16 := hl.children_le_sixteen
  have hV0 : VerifySubGoalsTBR fs cert fp iv s w
      (fun rd c t => Pvs c t ∧ SameStreams (t.pops coreProgram rd) (pv c)) Bv :=
    fun c hc => (hV c hc).mono le_rfl fun _ _ h => h.1.1
  have hk := fun c (hc : c < w.children.length) => kidOk cert hbl hn hl hV0.goals
    (((hX c hc).1.toDTB (T' := fun _ => True) fun _ _ _ => trivial).toDT.toD)
    (((hX c hc).2.toDTB (T' := fun _ => True) fun _ _ _ => trivial).toDT.toD) hc
  refine (mainGoalL5TBRD fs cert SB hS.main.st (Pds := fun _ _ t => KO t)
    (fun _ _ t _ _ hn' hv hO => hSd _ t _ _ hn' hv hO) hbl hn hl hV hX h0).monoPl
    fun rd fp' t rets _ hM hv hb hp htot hT => ?_
  have hT' := L5FromD.toL5From _ _ t hT
  refine ⟨⟨⟨⟨L5From.mono (fun _ _ h => h.1.1) (fun _ _ h => h.1.1) (fun _ _ h => h.1.1.1) _ _ t hT', htot⟩, ?_⟩,
    l5From_every (fun _ _ h => h.1.2) _ _ t _ _ hv hT'⟩, ?_⟩
  · rw [hq rd, l5PopsH]
    have hv' : t.Valid coreProgram rd ((hm fs fp iv s w).l5Args (gen ^ 0)) rets := by
      rw [pow_zero]; exact hv
    exact l5From_popsS (Cr := hP fs fp iv s w 7) (D := hP fs fp iv s w 4) (nk := w.children.length)
      (defer := fun c => (hKid s w c).defer) (da := fun c => (hKid s w c).da)
      (fun _ _ h => h.1.2) (fun _ _ h => h.1.2) (fun _ _ h => h.1.1.2) (by omega) rfl rfl rfl
      (fun c hc => ⟨(hk c hc).defer_len, ((hk c hc).mem rd hM).2.2.2.2.2.2, ((hk c hc).mem rd hM).2.2.1,
        ((hk c hc).mem rd hM).2.2.2.1⟩) _ 0 t rets (by omega) hv' hT'
  · refine l5FromD_ko (fun _ _ h => h.2) (fun _ _ h => h.2) (fun _ _ h => h) (fun _ _ h => h.2) _ _ t
      (fp', fp' + t.block fs coreProgram.loop) hv hb hp le_rfl ?_ hT
    have htot' : t.total fs ≤ (mainBsH fs SB SK Bv s w).B5 := htot
    have hB := hB h0
    clear htot
    generalize (2 : ℕ) ^ 64 - 1 = N at hB ⊢
    omega

end
end LeanVM.Guest.B1.Main
