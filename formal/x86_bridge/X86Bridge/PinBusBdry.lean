module

public import X86Bridge.PinBusSlots

/-!
# P8c, `claim_boundary`: the boundary blocks' sums are the framework values

`bdry_pin`: given the boundary blocks `cpu::layout::boundary_blocks` builds (`BdryShape`: the push side's state,
memory and bytecode blocks read columns `[]`, `[MEMORY_0, MEMORY_1]`, `[]`; the pull side's `[]`,
`[MEMORY_FINAL_COUNTERS, MEMORY_0, MEMORY_1]`, `[BYTECODE_FINAL_COUNTERS]`; every other block a table's, the count
side's all) and the four framework columns' words (`ColsAt`), `claim_boundary` over the three trees sends the memory
limbs' sums, the memory's and the bytecode's final counters' (`bdryS`), claiming `claimsOf`.
-/

@[expose] public section

namespace X86Bridge.Pin

open Finset
open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Prover
open LeanVM.Protocol.KeccakGkr (eqAt)
open X86.Model (V)
open X86Bridge.BatchAD (vE)
open X86.Pilot.LeafBalanceModel (In Blk Claim colOf blockM treeM treesM newClaims)
open X86.Pilot.StackOpenModel (Mv)

/-- A boundary block: no owner, the committed columns its coordinates name, its height. -/
def BdryBlk (b : Blk) (cs : List Nat) (k : Nat) : Prop :=
  b.owner = none ∧ b.coords.filterMap colOf = cs ∧ b.kappa = k

/-- Blocks of tables. -/
def Owned (bs : List Blk) : Prop := ∀ b ∈ bs, b.owner.isSome

/-- **The trees' boundary blocks** (`boundary_blocks(false/true, ..)` first, then the tables'). -/
def BdryShape (L : LeanVM.Protocol.Verifier.Layout) (I : In) : Prop :=
  (∃ s m c r, I.tr 0 = [s, m, c] ++ r ∧ BdryBlk s [] 0 ∧ BdryBlk m [memory0, memory1] L.logMemory ∧
    BdryBlk c [] L.logBytecode ∧ Owned r) ∧
  (∃ s m c r, I.tr 1 = [s, m, c] ++ r ∧ BdryBlk s [] 0 ∧
    BdryBlk m [memoryFinalCounters, memory0, memory1] L.logMemory ∧
    BdryBlk c [bytecodeFinalCounters] L.logBytecode ∧ Owned r) ∧
  Owned (I.tr 2) ∧ (X86.Pilot.LeafBalanceModel.layoutOf (I.tr 0)).mu = busD L ∧ L.logMemory ≤ busD L ∧
  L.logBytecode ≤ busD L

/-- A column's size in variables: the bytecode's final counters at `log_bytecode`, the memory's at `log_memory`. -/
def colVars (L : LeanVM.Protocol.Verifier.Layout) (c : Nat) : Nat :=
  if c = bytecodeFinalCounters then L.logBytecode else L.logMemory

/-- **The four framework columns' words** are `formal/`'s columns. -/
def ColsAt (L : LeanVM.Protocol.Verifier.Layout) (cols : Array (Array K)) (I : In) : Prop :=
  4 ≤ I.cms.length ∧ ∀ c < 4, (I.cms.getD c []).length = 2 ^ colVars L c ∧
    (cols.getD c #[]).size = 2 ^ colVars L c ∧
    ∀ x < 2 ^ colVars L c, BF64.ofBitVec ((I.cms.getD c []).getD x 0) = (cols.getD c #[]).getD x 0

/-! ## Claims -/

theorem newClaims_eq (b : Blk) (cl : List Claim) :
    newClaims b cl = (b.coords.filterMap colOf).foldl (fun acc i =>
      if acc.1.contains (i, b.kappa) then acc else (acc.1 ++ [(i, b.kappa)], acc.2 ++ [i])) (cl, []) := by
  unfold newClaims
  generalize (cl, ([] : List Nat)) = acc
  induction b.coords generalizing acc with
  | nil => rfl
  | cons c cs ih =>
    rw [List.foldl_cons, List.filterMap_cons]
    cases h : colOf c with
    | none => exact ih _
    | some i => rw [List.foldl_cons]; exact ih _

theorem foldlM_owned (cms : List (List (BitVec 64))) (zeta : List V) :
    ∀ (bs : List Blk) (cl : List Claim), Owned bs → bs.foldlM (blockM cms zeta) cl = .ret cl
  | [], _, _ => rfl
  | b :: bs, cl, h => by
    obtain ⟨o, ho⟩ := Option.isSome_iff_exists.1 (h b List.mem_cons_self)
    rw [List.foldlM_cons]
    show (blockM cms zeta cl b).bind _ = _
    unfold blockM
    rw [ho]
    exact foldlM_owned cms zeta bs cl fun b' hb' => h b' (List.mem_cons_of_mem _ hb')

/-! ## One block -/

theorem assertM_bind_true {α : Type} {b : Bool} (h : b = true) (f : Unit → Mv α) :
    (X86.Pilot.LeafBalanceModel.assertM b).bind f = f () := assertM_true h f

/-- A boundary block's moves: its new columns' sums, then the claims. -/
theorem blockM_bdry {cms : List (List (BitVec 64))} {zeta : List V} {cl : List Claim} {b : Blk} {cs : List Nat}
    {k : Nat} (hb : BdryBlk b cs k) (hk : k ≤ zeta.length) (hc : (newClaims b cl).2.all (· < cms.length) = true) :
    blockM cms zeta cl b = (Mv.sendAll (X86.Pilot.LeafBalanceModel.eqSumsV (zeta.take k)
      ((newClaims b cl).2.map (cms.getD · [])))).bind fun _ => .ret (newClaims b cl).1 := by
  obtain ⟨ho, -, hk'⟩ := hb
  unfold blockM
  rw [ho]
  simp only
  rw [assertM_bind_true (by rw [hc, hk', Bool.and_true]; exact decide_eq_true hk), hk']

/-! ## The claims each block makes -/

theorem nc_empty {b : Blk} {k : Nat} (hb : BdryBlk b [] k) (cl : List Claim) : newClaims b cl = (cl, []) := by
  rw [newClaims_eq, hb.2.1]
  rfl

theorem nc_m0 {L : LeanVM.Protocol.Verifier.Layout} {b : Blk} (hb : BdryBlk b [memory0, memory1] L.logMemory) :
    newClaims b [] = ([(memory0, L.logMemory), (memory1, L.logMemory)], [memory0, memory1]) := by
  rw [newClaims_eq, hb.2.1, hb.2.2]
  simp [memory0, memory1]

theorem nc_m1 {L : LeanVM.Protocol.Verifier.Layout} {b : Blk}
    (hb : BdryBlk b [memoryFinalCounters, memory0, memory1] L.logMemory) :
    newClaims b [(memory0, L.logMemory), (memory1, L.logMemory)] =
      ([(memory0, L.logMemory), (memory1, L.logMemory), (memoryFinalCounters, L.logMemory)],
        [memoryFinalCounters]) := by
  rw [newClaims_eq, hb.2.1, hb.2.2]
  simp [memory0, memory1, memoryFinalCounters]

theorem nc_c1 {L : LeanVM.Protocol.Verifier.Layout} {b : Blk} (hb : BdryBlk b [bytecodeFinalCounters] L.logBytecode) :
    newClaims b [(memory0, L.logMemory), (memory1, L.logMemory), (memoryFinalCounters, L.logMemory)] =
      (claimsOf L, [bytecodeFinalCounters]) := by
  rw [newClaims_eq, hb.2.1, hb.2.2]
  simp [claimsOf, memory0, memory1, memoryFinalCounters, bytecodeFinalCounters]

/-! ## Simulations -/

/-- A program beside a script that only returns, then a continuation. -/
theorem Sim.bind_ret_left {α α' β : Type} {R : α → Unit → Prop} {R2 : α' → β → Prop} {M : Mv α}
    {f : α → Mv α'} {S : Script β} (h : Sim R M (.ret ())) (hk : ∀ a, R a () → Sim R2 (f a) S) :
    Sim R2 (M.bind f) S := by
  generalize hs : (Script.ret () : Script Unit) = S0 at h
  induction h with
  | ret hr => exact hk _ hr
  | send _ _ _ => cases hs
  | sample _ _ => cases hs
  | grind0 _ ih => exact .grind0 (ih hs)
  | hint _ ih => exact .hint (ih hs)

theorem sim_block_empty {cms : List (List (BitVec 64))} {zeta : List V} {cl : List Claim} {b : Blk} {k : Nat}
    (hb : BdryBlk b [] k) (hk : k ≤ zeta.length) :
    Sim (fun cl' _ => cl' = cl) (blockM cms zeta cl b) (.ret ()) := by
  rw [blockM_bdry hb hk (by rw [nc_empty hb]; rfl), nc_empty hb]
  exact .ret rfl

theorem sim_block_vals {cms : List (List (BitVec 64))} {zeta : List V} {cl cl' : List Claim} {b : Blk} {cs : List Nat}
    {cs' : List Nat} {k : Nat} {vs : List E} (hb : BdryBlk b cs k) (hk : k ≤ zeta.length)
    (hn : newClaims b cl = (cl', cs')) (hc : cs'.all (· < cms.length) = true)
    (hv : (X86.Pilot.LeafBalanceModel.eqSumsV (zeta.take k) (cs'.map (cms.getD · []))).map vE = vs) :
    Sim (fun x _ => x = cl') (blockM cms zeta cl b) (Script.sendList vs) := by
  rw [blockM_bdry hb hk (by rw [hn]; exact hc), hn, ← Script.bind_ret (Script.sendList vs)]
  exact (sim_sendAll _ _ hv).bind' fun _ _ _ => .ret rfl

/-! ## The values -/

/-- A framework column's sum at the point's first `colVars` coordinates is `formal/`'s `mleK`. -/
theorem col_val {L : LeanVM.Protocol.Verifier.Layout} {cols : Array (Array K)} {I : In} (hC : ColsAt L cols I)
    {zeta : List V} {c : Nat} (hc4 : c < 4) (hk : colVars L c ≤ zeta.length) :
    ∑ x ∈ range (2 ^ (zeta.take (colVars L c)).length), eqAt ((zeta.take (colVars L c)).map vE) x *
        ofK (BF64.ofBitVec ((I.cms.getD c []).getD x 0)) =
      mleK (cols.getD c #[]) ((zeta.map vE).take (colVars L c)) := by
  obtain ⟨-, hs, hw⟩ := hC.2 c hc4
  have hzl : (zeta.take (colVars L c)).length = colVars L c := by rw [List.length_take]; omega
  rw [mleK_sum _ _ hs (by rw [List.length_take, List.length_map]; omega), ← List.map_take, hzl]
  exact Finset.sum_congr rfl fun x hx => by rw [hw x (Finset.mem_range.mp hx)]

theorem cols_len {L : LeanVM.Protocol.Verifier.Layout} {cols : Array (Array K)} {I : In} (hC : ColsAt L cols I)
    {zeta : List V} {c : Nat} (hc4 : c < 4) (hk : colVars L c ≤ zeta.length) :
    (I.cms.getD c []).length = 2 ^ (zeta.take (colVars L c)).length := by
  rw [(hC.2 c hc4).1, List.length_take]
  congr 1
  omega

theorem col_vals {L : LeanVM.Protocol.Verifier.Layout} {cols : Array (Array K)} {I : In} (hC : ColsAt L cols I)
    {zeta : List V} {cs : List Nat} {k : Nat} (hcs : ∀ c ∈ cs, c < 4 ∧ colVars L c = k) (hk : k ≤ zeta.length) :
    (X86.Pilot.LeafBalanceModel.eqSumsV (zeta.take k) (cs.map (I.cms.getD · []))).map vE =
      cs.map fun c => mleK (cols.getD c #[]) ((zeta.map vE).take k) := by
  rw [eqSumsV_map _ _ fun col hcol => ?_, List.map_map]
  · refine List.map_congr_left fun c hc => ?_
    obtain ⟨hc4, hck⟩ := hcs c hc
    have e := col_val hC hc4 (hck ▸ hk)
    rw [hck] at e
    exact e
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hcol
    obtain ⟨hc4, hck⟩ := hcs c hc
    have e := cols_len hC hc4 (hck ▸ hk)
    rw [hck] at e
    exact e

theorem treesM_succ (I : In) (zeta : List V) (n t : Nat) (cl : List Claim) :
    treesM I zeta (n + 1) t cl =
      (treeM I.cms zeta (X86.Pilot.LeafBalanceModel.layoutOf (I.tr 0)).mu (I.tr t) cl).bind
        (treesM I zeta n (t + 1)) := rfl

theorem treeM_eq {cms : List (List (BitVec 64))} {zeta : List V} {mu : Nat} (h : zeta.length = mu) (bs : List Blk)
    (cl : List Claim) : treeM cms zeta mu bs cl = bs.foldlM (blockM cms zeta) cl := by
  unfold treeM
  rw [assertM_true (decide_eq_true h)]

/-- **P8c, `claim_boundary`**, from the boundary blocks' shape and the framework columns' words. -/
theorem bdry_pin {L : LeanVM.Protocol.Verifier.Layout} {cols : Array (Array K)} {I : In} (hS : BdryShape L I)
    (hC : ColsAt L cols I) : BdryPin L cols I := by
  intro zeta hz
  obtain ⟨⟨s0, m0, c0, r0, h0, hs0, hm0, hc0, hr0⟩, ⟨s1, m1, c1, r1, h1, hs1, hm1, hc1, hr1⟩, hr2, hmu, hlm,
    hlb⟩ := hS
  have hlm' : L.logMemory ≤ zeta.length := by omega
  have hlb' : L.logBytecode ≤ zeta.length := by omega
  have hmz : zeta.length = (X86.Pilot.LeafBalanceModel.layoutOf (I.tr 0)).mu := by omega
  have h4 := hC.1
  have vm : ∀ c ∈ [memory0, memory1], c < 4 ∧ colVars L c = L.logMemory := by
    simp [colVars, memory0, memory1, bytecodeFinalCounters]
  have vf : ∀ c ∈ [memoryFinalCounters], c < 4 ∧ colVars L c = L.logMemory := by
    simp [colVars, memoryFinalCounters, bytecodeFinalCounters]
  have vb : ∀ c ∈ [bytecodeFinalCounters], c < 4 ∧ colVars L c = L.logBytecode := by
    simp [colVars, bytecodeFinalCounters]
  unfold bdryS
  rw [treesM_succ]
  refine Sim.bind (fun cl1 _ hcl1 => ?_) (R := fun cl _ => cl = [(memory0, L.logMemory), (memory1, L.logMemory)]) ?_
  · subst hcl1
    rw [treesM_succ, ← Script.bind_ret ((Script.sendE _).bind fun _ => Script.sendE _)]
    refine Sim.bind (fun cl2 _ hcl2 => ?_) (R := fun cl _ => cl = claimsOf L) ?_
    · subst hcl2
      rw [treesM_succ, treeM_eq hmz, foldlM_owned _ _ _ _ hr2]
      exact .ret rfl
    · rw [treeM_eq hmz, h1]
      simp only [List.cons_append, List.nil_append, List.foldlM_cons,
        foldlM_owned I.cms zeta r1 _ hr1]
      refine Sim.bind_ret_left (sim_block_empty hs1 (by omega)) fun a ha => ?_
      subst ha
      refine Sim.bind (fun a _ ha => ?_) (sim_block_vals hm1 hlm' (nc_m1 hm1)
        (by simp [memoryFinalCounters]; omega) (col_vals hC vf hlm'))
      subst ha
      rw [← Script.bind_ret (Script.sendE _)]
      refine Sim.bind (fun a _ ha => ?_) (sim_block_vals hc1 hlb' (nc_c1 hc1)
        (by simp [bytecodeFinalCounters]; omega) (col_vals hC vb hlb'))
      exact .ret ha
  · rw [treeM_eq hmz, h0]
    simp only [List.cons_append, List.nil_append, List.foldlM_cons,
      foldlM_owned I.cms zeta r0 _ hr0]
    refine Sim.bind_ret_left (sim_block_empty hs0 (by omega)) fun a ha => ?_
    subst ha
    rw [← Script.bind_ret (Script.sendList _)]
    refine Sim.bind (fun a _ ha => ?_) (sim_block_vals hm0 hlm' (nc_m0 hm0)
      (by simp [memory0, memory1]; omega) (col_vals hC vm hlm'))
    subst ha
    refine Sim.bind_ret_left (sim_block_empty hc0 (by omega)) fun a ha => ?_
    exact .ret ha

end X86Bridge.Pin

end
