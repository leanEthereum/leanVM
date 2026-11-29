/-
  LeanVM.Compiler.Complete.Reserve

  Piece C of the executor's completeness (`ReserveStmt`): on a memory covering the honest writes, every reservation
  an instance makes finds its base cell holding the bump pointer the allocator gives it and
  reserves the words the allocator gives it.
-/

module

public import LeanVM.Compiler.Complete.ReserveAlloc
public import LeanVM.Compiler.Complete.ProgPlace

/-!
# The reservations

`reserve_stmt : ReserveStmt`. A `HeapBuf` hint's base is its instance's `bases I.cur bufs` entry
(`HonestAt.nodeAt`, the path's `HeapBuf` pointers being its `HeapBuf` hints', `allocDsts_bufHints`)
and its size the tree's (`Tree.BufsOk`, `allocs_bufHints`). A callee's frame is its position
`kidPos` (`honest_kid`, `honest_kidFps`) and its reservation the callee's block: a callee that is
no loop helper its frame, the layout's (`World.fsB_of_find`), a loop's run its iterations' frames
and its phantom's (`block_chain`, `fsB_tailKey`: the phantom's frame is the call's tail). The
bounds: an instance ends by the allocation's end (`honest_end`), within `2^logMem ≤ maxCells`
words; a base cell holding a power of `g` is in the memory, the reference memory being zero past
it (`lt_of_refMem`).
-/

namespace LeanVM.Compiler.Complete

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Memory

@[expose] public section

/-! ## Words and cells -/

theorem ofK_gpow_ne (n : ℕ) : ofK (g ^ n) ≠ 0 := fun h ↦
  pow_ne_zero n g_ne_zero (ofK_injective (h.trans (map_zero (algebraMap K E)).symm))

/-- A cell of the reference memory holding a power of `g` is in the memory. -/
theorem lt_of_refMem {κ : ℕ} {img : MemoryImage κ} {c n : ℕ}
    (h : LeanVM.Prover.Exec.refMem img c = ofK (g ^ n)) : c < 2 ^ κ := by
  unfold LeanVM.Prover.Exec.refMem at h
  split_ifs at h with hc
  · exact hc
  · exact absurd h.symm (ofK_gpow_ne n)

/-- **An allocation at the bump pointer `n`** whose base cell holds `g^n`, ending within the
memory. -/
theorem allocV_of {κ : ℕ} {img : MemoryImage κ} {p n sz : ℕ}
    (hp : LeanVM.Prover.Exec.refMem img p = ofK (g ^ n)) (hn : n + sz ≤ 2 ^ κ)
    (hκ : 2 ^ κ ≤ LeanVM.Prover.Exec.maxCells) :
    AllocV (LeanVM.Prover.Exec.refMem img) (2 ^ κ) n p sz := by
  have := lt_of_refMem hp
  exact ⟨by omega, this, hn, hκ, hp⟩

theorem cellP_of_cellIs {locs : VMap Loc} {v : V} {n : Cell} (h : cellIs locs v n = true) :
    cellP locs v = some n := by
  unfold cellIs at h
  unfold cellP
  split at h
  · rename_i m hm
    rw [hm]
    simpa using h
  · cases h

theorem isHeapBufB_of_mem {es : List Ev} {h : Core.Hint} (hm : h ∈ bufHints es) :
    isHeapBufB h = true := by
  rw [bufHints_eq, List.mem_filterMap] at hm
  obtain ⟨e, -, he⟩ := hm
  unfold bufHint? at he
  split at he
  · split_ifs at he with hb
    cases he
    exact hb
  · cases he

/-- The frame of a node that is no loop helper is its block. -/
theorem block_not_loop {fs : String → ℕ} {lp : String → Bool} {f : String} {σ : Val}
    {bufs : List ℕ} {kids : List Memory.Tree} (hl : lp f = false) :
    (Memory.Tree.node f σ bufs kids).block fs lp = fs f := by
  rw [Memory.Tree.block, hl]
  simp

/-- The `HeapBuf`s of a node are within its words but its block. -/
theorem bufs_le_total {fs : String → ℕ} {lp : String → Bool} {f : String} {σ : Val}
    {bufs : List ℕ} {kids : List Memory.Tree} :
    bufs.sum ≤ (Memory.Tree.node f σ bufs kids).total fs -
      (Memory.Tree.node f σ bufs kids).block fs lp := by
  rw [total_node, Memory.Tree.block]
  have : Memory.Tree.blockLast fs lp kids ≤ Memory.Tree.totalKids fs kids := by
    rw [blockLast_eq, ← sum_map_sz]
    exact lastBlock_le_sum _ (sz_le kids)
  split <;> omega

/-! ## The reservations -/

section

variable {κ₀ : ℕ} {W : World κ₀}

theorem nodup_of_checked (hc : compileChecked W.p = .ok (W.fns, W.slots)) :
    (W.p.map (·.core.name)).Nodup := by
  obtain ⟨placed, tables, hpp, -⟩ := lowerProgram_ok (compileChecked_ok hc).1
  exact (placeProgram_ok hpp).2.2.1

/-- **The frame of a callee that is no loop helper**: the layout's. -/
theorem block_callee {f : String} {k : Memory.Tree} (hl : W.core.loop f = false)
    {args rets : List E}
    {rd : Reader} (hk : k.Valid W.core rd args rets) (hn : k.name = f) :
    k.block W.fsB W.core.loop = W.layout.frame.getD f 0 := by
  cases k with
  | phantom => exact hk.elim
  | node f' σ' bufs' kids' =>
      simp only [Memory.Tree.name] at hn
      subst hn
      obtain ⟨fn, hf, -⟩ := hk
      obtain ⟨tf, htf, rfl, hname⟩ := core_find hf
      rw [block_not_loop hl, World.fsB_of_find ⟨tf, htf, hname⟩]

/-- **The block of a loop's run** from a call of `n` arguments: `L` frames of the loop helper in
the layout, and the call's tail. -/
theorem block_callee_loop (hc : compileChecked W.p = .ok (W.fns, W.slots)) {f : String}
    {k : Memory.Tree}
    (hl : W.core.loop f = true) {args : List E} {rets : List E} {rd : Reader}
    (hk : k.Valid W.core rd args rets) (hn : k.name = f) {L : ℕ} (hL : chainLen f k = some L) :
    k.block W.fsB W.core.loop =
      W.layout.frame.getD f 0 * L + (argBase + args.length + 1) := by
  cases k with
  | phantom => exact hk.elim
  | node f' σ' bufs' kids' =>
      simp only [Memory.Tree.name] at hn
      subst hn
      obtain ⟨fn, hf, hp, -⟩ := hk
      obtain ⟨tf, htf, rfl, hname⟩ := core_find hf
      rw [block_chain hl _ L hL, World.fsB_of_find ⟨tf, htf, hname⟩, ← hname,
        fsB_tailKey (nodup_of_checked hc)
          (fun tf' htf' => ((compileChecked_ok hc).2 W rfl tf' htf').short) htf,
        World.tailB, ← hp, List.length_map, argBase]

/-- `K.ofBits` of `g^(2^64 - 1 - st)`'s bits times `g^(st + L)` is `g^L`. -/
theorem gpow_shift {st L : ℕ} (h : st + L < LeanVM.Prover.Exec.maxCells) :
    g ^ (st + L) * K.ofBits (gpowK (2 ^ 64 - 1 - st)).toBitVec.toNat = g ^ L := by
  unfold LeanVM.Prover.Exec.maxCells at h
  rw [K.ofBits_toNat, gpowK_eq (by unfold u128Bound; omega), addressOfIndex, ← pow_add,
    show st + L + (2 ^ 64 - 1 - st) = L + (2 ^ 64 - 1) by omega, pow_add, g_pow_card_sub_one,
    mul_one]

/-- **The block of an untaken loop call's phantom**: no frame of the loop helper, the call's tail. -/
theorem block_phantom (hc : compileChecked W.p = .ok (W.fns, W.slots)) {f : String} {σ' : Val}
    {args : List E} (hph : Phantom W.core (.phantom f σ') args) :
    (Memory.Tree.phantom f σ').block W.fsB W.core.loop =
      W.layout.frame.getD f 0 * 0 + (argBase + args.length + 1) := by
  obtain ⟨fn, hf, hp⟩ := hph
  obtain ⟨tf, htf, rfl, hname⟩ := core_find hf
  simp only [Memory.Tree.name] at hname
  rw [Memory.Tree.block]
  rw [← hname, fsB_tailKey (nodup_of_checked hc)
      (fun tf' htf' => ((compileChecked_ok hc).2 W rfl tf' htf').short) htf,
    World.tailB, ← hp, List.length_map, argBase]
  simp

/-- The callee of an untaken call is a phantom of its function on the call's arguments. -/
theorem kidsValid_getP {P : Core.Program} {rd : Reader} {σ : Val} :
    ∀ {cs : List Call} {ks : List Tree}, Memory.Tree.KidsValid P rd σ cs ks → ∀ (i : ℕ) (c : Call) (k : Memory.Tree),
      cs[i]? = some c → ks[i]? = some k → c.taken = false →
      (∃ f σ', k = .phantom f σ') ∧ Phantom P k (c.args.map σ)
  | [], [], _, i, c, k, h, _, _ => by simp at h
  | [], _ :: _, h, _, _, _, _, _, _ => h.elim
  | _ :: _, [], h, _, _, _, _, _, _ => h.elim
  | c0 :: cs, k0 :: ks, ⟨_, hk, h⟩, i, c, k, hc, hkk, ht => by
      cases i with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hc hkk
          subst hc hkk
          simpa [ht] using hk
      | succ i => exact kidsValid_getP h i c k (by simpa using hc) (by simpa using hkk) ht

/-- The values a `HeapBuf` hint of a path names are an event's of the path. -/
theorem uses_of_bufHints {es : List Ev} {ch : Core.Hint} (h : ch ∈ bufHints es) :
    ∃ e ∈ es, ∀ v ∈ hintUses ch, v ∈ e.uses := by
  obtain ⟨e, he, hf⟩ := List.mem_filterMap.mp h
  refine ⟨e, he, fun v hv => ?_⟩
  rcases e with a | c | ⟨f, args, rets⟩ | ⟨f, args⟩
  · cases a with
    | hint h' =>
        simp only at hf
        split at hf
        · cases hf
          simpa [Ev.uses, atomUses] using hv
        · cases hf
    | _ => simp at hf
  all_goals simp at hf

/-- **C. The reservations.** -/
theorem reserve_stmt : ReserveStmt := by
  intro κ₀ W hc hdr rd T _ h L hL h28 I hI f σ bufs kids ht tf htf hname pf _ es vs hw
  have hU : 2 ^ logMem (T.total W.fsB) ≤ LeanVM.Prover.Exec.maxCells :=
    (Nat.pow_le_pow_right (by norm_num) h28).trans (by unfold LeanVM.Prover.Exec.maxCells; rfl)
  have hTU := le_two_pow_logMem (T.total W.fsB)
  -- the instance runs `tf`'s body on the path `es`
  obtain ⟨args, rets, hv⟩ : ∃ args rets, I.t.Valid W.core L.read args rets := by
    rcases hL.inst_good h.toHonest hI with hg | ⟨f', σ', hp⟩
    · exact hg
    · rw [ht] at hp; cases hp
  rw [ht] at hv
  obtain ⟨fn, hf, -, es', vs', hw', -, hhold, hkv⟩ := hv
  obtain ⟨tf', htf', rfl, hname'⟩ := core_find hf
  obtain rfl : tf' = tf := eq_of_name (nodup_of_checked hc) htf' htf (hname'.trans hname.symm)
  rw [hw] at hw'
  obtain ⟨rfl, rfl⟩ : es = es' ∧ vs = vs' := by simpa using hw'
  have hev : (Memory.Tree.node f σ bufs kids).events W.core = es := Memory.events_node hf hw
  have hpl := insts_placed T _ hdr (Nat.zero_add _).le I hI
  have hpl2 := hpl.2.2
  have hend := honest_end hI
  have h2 := h.cells.two_le I hI
  rw [ht] at hend h2 hpl2
  refine ⟨fun k ch rh n sz hk hfor huse hdyn hn hsz => ?_,
    fun j c k kp hcj hk hkp => ?_⟩
  · -- a `HeapBuf`: its base and size
    have hb := honest_bufsOk h.bufsOk hI
    rw [ht, Memory.Tree.BufsOk, hev] at hb
    have hsz' : sz = bufSize σ ch := by
      rw [hb.1, allocs_bufHints, List.getElem?_map, hk] at hsz
      simpa using hsz.symm
    have hdst : σ (bufDst ch) = ofK (g ^ n) := by
      have hna := (h.nodeAt hI ht).1
      rw [hpl.2.1, ht, hev, allocDsts_bufHints, List.map_map] at hna
      have := congrArg (·[k]?) hna
      simp only [Memory.Tree.bufs, List.getElem?_map, hk, hn, Option.map_some,
        Option.some.injEq, Function.comp_apply] at this
      exact this
    have hmem : (sz, n) ∈ bufs.zip (bases I.cur bufs) :=
      List.mem_of_getElem? (List.getElem?_zip_eq_some.mpr ⟨hsz, hn⟩)
    have hz := bases_zip hmem
    have hbt := bufs_le_total (fs := W.fsB) (lp := W.core.loop) (f := f) (σ := σ) (bufs := bufs)
      (kids := kids)
    have hfsz : 2 ≤ (Memory.Tree.node f σ bufs kids).block W.fsB W.core.loop :=
      h2.trans (le_block _)
    simp only at hz
    have hnU : n + sz ≤ 2 ^ logMem (T.total W.fsB) := by omega
    have hbuf := isHeapBufB_of_mem (List.mem_of_getElem? hk)
    rcases bufForB_cases hfor with hfor' | ⟨d, s, c, e, rfl, rfl, hc, he, hpw⟩
    · clear hfor
      have hfor := hfor'
      clear hfor'
      cases ch with
      | alloc d m =>
          cases rh <;> simp only [hintForB, Bool.false_eq_true] at hfor
          rename_i c m'
          simp only [Bool.and_eq_true, beq_iff_eq] at hfor
          obtain ⟨rfl, hcell⟩ := hfor
          have hm := (huse d (by simp [hintUses]) c (cellP_of_cellIs hcell)).trans hdst
          exact ⟨by simpa [bufSize] using hsz'.symm, allocV_of hm hnU hU⟩
      | allocDyn d s =>
          cases rh <;> simp only [hintForB, Bool.false_eq_true] at hfor
          rename_i c cs
          simp only [Bool.and_eq_true] at hfor
          have hm := (huse d (by simp [hintUses]) c (cellP_of_cellIs hfor.1)).trans hdst
          have hs := huse s (by simp [hintUses]) cs (cellP_of_cellIs hfor.2)
          rw [hdyn d s rfl] at hs
          exact ⟨⟨hs, by omega⟩, allocV_of hm hnU hU⟩
      | _ => simp [isHeapBufB] at hbuf
    · -- a dynamic size the hoisting pass folded into the constant `e`: the body makes it `g^e`
      have hm := (huse d (by simp [hintUses]) c (cellP_of_cellIs hc)).trans hdst
      obtain ⟨ev, hev', hvu⟩ := uses_of_bufHints (List.mem_of_getElem? hk)
      have hs := (constPow_holds hpw hw hhold ⟨ev, hev', hvu s (by simp [hintUses])⟩).symm.trans
        (hdyn d s rfl)
      rw [gpowE, gpowK_eq (lt_of_lt_of_le he (by unfold u32Bound u128Bound; norm_num))] at hs
      have he' : e < 2 ^ 64 - 1 := lt_of_lt_of_le he (by unfold u32Bound; norm_num)
      have hsz64 : sz < 2 ^ 64 - 1 := lt_of_le_of_lt
        (le_trans (by omega : sz ≤ 2 ^ logMem (T.total W.fsB)) (Nat.pow_le_pow_right (by norm_num) h28))
        (by norm_num)
      have hes : e = sz := gpow_injOn (by simpa using he') (by simpa using hsz64) (ofK_injective hs)
      exact ⟨hes, allocV_of hm hnU hU⟩
  · -- a callee's frame: its position and block
    obtain ⟨-, hkw⟩ := kidsValid_getW hkv
    obtain ⟨k', hk', hkn, hkv'⟩ := hkw j c hcj
    rw [hk] at hk'
    obtain rfl := Option.some.inj hk'
    obtain ⟨J, hJ, hJt, hJfp, -⟩ := honest_kid hI (by rw [ht]; exact hk)
    have hfps := honest_kidFps hI
    rw [ht] at hfps
    rw [hfps, List.getElem?_map] at hJfp
    simp only [Memory.Tree.name, Memory.Tree.bufs, Memory.Tree.kids, hkp, Option.map_some,
      Option.some.injEq] at hJfp
    have hJend := (honest_end hJ).1
    rw [hJt, ← hJfp] at hJend
    have hkU : kp.1 + k.block W.fsB W.core.loop ≤ 2 ^ logMem (T.total W.fsB) := by omega
    have hlen : c.args.length = (c.args.map σ).length := (List.length_map _).symm
    cases htk : c.taken with
    | true =>
    have hkval := hkv' htk
    refine ⟨fun cs _ hcf hcl _ hnfp _ hloop => ?_, fun _ d _ i hi hnl himax hnfp hsel => ?_⟩
    · unfold LoopRes at hloop
      unfold callRes
      rcases hcs : cs.loop with _ | count
      · rw [hcs] at hloop
        simp only [resolveHint, execHint, ResVal]
        rw [hcf] at hloop ⊢
        exact ⟨(block_callee hloop hkval hkn).symm, allocV_of hnfp hkU hU⟩
      · rw [hcs] at hloop
        cases count with
        | constant n =>
            obtain ⟨hl, L, hL, rfl⟩ := hloop
            rw [hcf] at hl hL
            simp only [resolveHint, execHint, ResVal]
            rw [hcf, Nat.add_sub_cancel, hcl.trans hlen,
              ← block_callee_loop hc hl hkval hkn hL]
            exact ⟨rfl, allocV_of hnfp hkU hU⟩
        | bound cell st =>
            obtain ⟨hl, L, hL, hcell, hlt⟩ := hloop
            rw [hcf] at hl hL
            simp only [resolveHint, execHint, ResVal]
            rw [hcf]
            refine ⟨g ^ (st + L), L, hcell, gpow_shift hlt, by omega, ?_, allocV_of hnfp hkU hU⟩
            rw [hcl.trans hlen, ← block_callee_loop hc hl hkval hkn hL]
    · simp only [resolveHint, execHint, ResVal]
      refine ⟨i, ⟨hsel, himax⟩, ?_, allocV_of hnfp hkU hU⟩
      rw [List.getElem?_map, hi, Option.map_some, block_callee hnl hkval hkn]
    | false =>
    obtain ⟨⟨f', σ', rfl⟩, hph⟩ := kidsValid_getP hkv j c _ hcj hk htk
    simp only [Memory.Tree.name] at hkn
    subst hkn
    refine ⟨fun cs _ hcf hcl hor hnfp _ hloop => ?_, fun h => absurd h (by simp)⟩
    have hsome : cs.loop.isSome = true := by simpa [htk] using hor
    unfold LoopRes at hloop
    unfold callRes
    rcases hcs : cs.loop with _ | count
    · rw [hcs] at hsome; cases hsome
    · rw [hcs] at hloop
      cases count with
      | constant n =>
          obtain ⟨hl, L, hL, rfl⟩ := hloop
          rw [hcf] at hl hL
          have hL0 : L = 0 := by simp [chainLen] at hL; omega
          subst hL0
          simp only [resolveHint, execHint, ResVal]
          rw [hcf, Nat.add_sub_cancel, hcl.trans hlen, ← block_phantom hc hph]
          exact ⟨rfl, allocV_of hnfp hkU hU⟩
      | bound cell st =>
          obtain ⟨hl, L, hL, hcell, hlt⟩ := hloop
          rw [hcf] at hl hL
          have hL0 : L = 0 := by simp [chainLen] at hL; omega
          subst hL0
          simp only [resolveHint, execHint, ResVal]
          rw [hcf]
          refine ⟨g ^ (st + 0), 0, hcell, gpow_shift hlt, by omega, ?_, allocV_of hnfp hkU hU⟩
          rw [hcl.trans hlen, ← block_phantom hc hph]

end

end
end LeanVM.Compiler.Complete

/-- info: 'LeanVM.Compiler.Complete.reserve_stmt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Compiler.Complete.reserve_stmt
