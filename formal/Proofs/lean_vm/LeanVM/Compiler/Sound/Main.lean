/-
  LeanVM.Compiler.Sound.Main

  The code of a compiled program (`World.Compiled`) is sound: per function and for the whole program.
-/

module

public import LeanVM.Compiler.Sound.Program
import LeanVM.Semantics.Lemmas

/-!
# The soundness of a compiled program
-/

namespace LeanVM.Compiler

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core

@[expose] public section

variable {κ : ℕ} {W : World κ}

/-! ## A compiled program's layout -/

theorem World.names (hW : W.Compiled) :
    W.fns.map (·.id) = W.p.map (·.core.id) ∧ (W.p.map (·.core.id)).Nodup ∧
      0 ∉ W.p.map (·.core.id) ∧ (W.p.map (·.core.id)).head? = some 1 := by
  refine ⟨?_, hW.nodup, hW.noTables, hW.main⟩
  rw [World.fns, ← hW.names, List.map_map]
  rfl

theorem World.nodup (hW : W.Compiled) : ((withTables W.fns W.slots).1.map (·.id)).Nodup := by
  obtain ⟨hn, hnd, hjt, -⟩ := World.names hW
  exact withTables_nodup W.slots (hn ▸ hnd) (hn ▸ hjt)

/-- A function's entry is the code before it, and its code ends before the halting slot. -/
theorem FnAt.entry (hW : W.Compiled) {tf : TracedFn} {pf : Placed} {pre post : List Lowered}
    {f : Lowered} (hat : FnAt W tf pf pre post f) :
    W.ent tf.core.id = totalSize pre ∧ totalSize pre + f.code.size ≤ 2 ^ W.logSize - 1 ∧
      f.code.size = blockSize pf.fn.body := by
  have hnd := World.nodup hW
  refine ⟨?_, (assemble_fetch hnd hat.split W.hl hW.size).2, ?_⟩
  · have := layout_entry (withTables W.fns W.slots).2 hnd hat.split
    rw [World.ent, World.layout, layoutOf, KMap.getD_eq_getD_getElem?, ← hat.name, this]
    rfl
  · have := congrArg List.length hat.code
    simpa only [opsOf_length, blockOps_length] using this

theorem World.logSize_le (W : World κ) : 2 ^ W.logSize ≤ 2 ^ 30 :=
  Nat.pow_le_pow_right (by decide) W.hl

/-- Two functions of one name are one. -/
theorem eq_of_name {p : List TracedFn} (hnd : (p.map (·.core.id)).Nodup) {tf tf' : TracedFn}
    (h : tf ∈ p) (h' : tf' ∈ p) (he : tf.core.id = tf'.core.id) : tf = tf' :=
  List.inj_on_of_nodup_map hnd h h' he

/-- **Every entry of the layout is inside the code.** -/
theorem World.ent_lt (hW : W.Compiled) (g : FnId) : W.ent g < 2 ^ 128 := by
  have hnd := World.nodup hW
  have h30 := W.logSize_le
  have hsz := assemble_size_gt W.fns W.slots
  rw [hW.size] at hsz
  have hfold := layout_fold (withTables W.fns W.slots).1 {} {} 0
  unfold World.ent World.layout layoutOf
  rw [layout_eq, KMap.getD_eq_getD_getElem?]
  by_cases hg : g ∈ (withTables W.fns W.slots).1.map (·.id)
  · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hg
    obtain ⟨pre, post, hsplit⟩ := List.append_of_mem hf
    have hnp : f.id ∉ post.map (·.id) := by
      have := hnd
      rw [hsplit, List.map_append, List.map_cons] at this
      exact (List.nodup_cons.mp (List.nodup_append.mp this).2.1).1
    have he := (hfold.2.2 pre f post hsplit hnp).1
    simp only at he ⊢
    rw [he, Option.getD_some]
    have : totalSize pre ≤ totalSize (withTables W.fns W.slots).1 := by
      rw [hsplit, totalSize_append]; omega
    omega
  · have he := (hfold.2.1 g hg).1
    simp only at he ⊢
    rw [he]
    simp

/-- **The layout's frame of a function but `main`** is its placed frame: `main` comes first, and
its frame alone takes the jump tables. -/
theorem World.layout_frame_fn (hW : W.Compiled) {tf : TracedFn} {pf : Placed}
    (hpa : W.PlacedAs tf pf) (hm : tf.core.id ≠ 1) :
    W.layout.frame.getD tf.core.id 0 = pf.fn.frameSize := by
  obtain ⟨hmem, hname⟩ := hpa
  obtain ⟨l, r, hlr⟩ := List.append_of_mem hmem
  have hsplit : W.fns = l.map (fun pf => (emitFn pf.fn).1) ++
      (emitFn pf.fn).1 :: r.map (fun pf => (emitFn pf.fn).1) := by
    rw [World.fns, hlr, List.map_append, List.map_cons]
  have hl : l ≠ [] := by
    rintro rfl
    have h1 := hW.main
    rw [← hW.names, hlr] at h1
    simp only [List.nil_append, List.map_cons, List.head?_cons, Option.some.injEq] at h1
    exact hm (hname ▸ h1)
  obtain ⟨pre', hs'⟩ := withTables_keep W.slots hsplit (by simpa using hl)
  have hfr := layout_frame (withTables W.fns W.slots).2 (World.nodup hW) hs'
  have hn : (emitFn pf.fn).1.id = tf.core.id := hname
  rw [World.layout, layoutOf, KMap.getD_eq_getD_getElem?, ← hn, hfr]
  rfl

/-- **A function's precondition but for the jump tables**: what a caller itself shows of the callee's frame. -/
def World.PreArgs (W : World κ) (g : FnId) (fp : K) : Prop :=
  g ≠ 1 ∧ ∃ tf ∈ W.p, tf.core.id = g ∧ (W.registered g → wd W.L fp (2 + (sigOf tf).1) = ofK fp) ∧
    W.U g (frameWords W.L fp 2 (sigOf tf).1)

/-- **What a function's code is given of the program around it** (`PlaceEnv`), the jump tables it
reads written and its constant parameters holding their words. -/
theorem placeEnv_of (hW : W.Compiled) {tf : TracedFn} {pf : Placed} {pre post : List Lowered}
    {f : Lowered} (hat : FnAt W tf pf pre post f) (hjt : JTHolds W.L W.layout (W.slots.forFn tf.core.id))
    {fp : K} (hfp : tf.core.id = 1 → fp = 1)
    (hc : ∀ x ∈ constsOf (loopTable W.p) tf.core.id, wd W.L fp (2 + x.1) = x.2) :
    PlaceEnv (siteOf W.L W.fns W.slots pre f W.PreArgs W.Post) fp
      (ctxOf (loopTable W.p) (sigTable W.p) tf) W.C W.U (W.slots.forFn tf.core.id) (blockSize pf.fn.body) := by
  obtain ⟨hn, hnd, -, -⟩ := World.names hW
  obtain ⟨hent, hfit, hsize⟩ := hat.entry hW
  have h30 := W.logSize_le
  refine ⟨layout_gpow _ _, hjt, hent, ?_, ?_, fun hm => hfp (eq_of_beq hm), ?_, ?_, ?_, .inl hc⟩
  · show totalSize pre + blockSize pf.fn.body < 2 ^ 128
    omega
  · show f.frameSize < 2 ^ 128
    have := hat.frame
    have := hW.slotsLt
    omega
  · intro g a r hcal
    obtain ⟨-, tf', htf', hname, -⟩ := isCallee_get hcal
    obtain ⟨pf', pre', post', f', hat'⟩ := fnAt_of_mem hW htf'
    have := hat'.entry hW
    show W.ent g < 2 ^ 128
    rw [← hname, this.1]
    omega
  · intro g a r fp' hcal hself hU
    obtain ⟨hgm, tf', htf', hname, hsig⟩ := isCallee_get hcal
    refine ⟨hgm, tf', htf', hname, ?_, ?_⟩
    · rw [hsig]
      exact hself
    · rw [hsig]
      exact hU
  · intro g a r fp' hcal hpost
    obtain ⟨-, tf', htf', hname', hsig⟩ := isCallee_get hcal
    obtain ⟨tf'', htf'', hname'', hbody, hent'⟩ := hpost
    obtain rfl := eq_of_name hnd htf' htf'' (hname'.trans hname''.symm)
    rw [hsig] at hent'
    subst hname'
    refine (relL_iff W.core tf'.core.id _ _).mpr ⟨tf'.core, fp', ?_, hent', ?_, ?_⟩
    · have := find?_of_nodup (fun c : Core.Fn => c.id) (W.p.map (·.core)) tf'.core
        (by rw [List.map_map]; exact hnd) (List.mem_map_of_mem htf')
      exact this
    · have := hbody.1
      rw [hsig] at this
      exact this
    · have := hbody.2
      rw [hsig] at this
      exact this

/-! ## The jump tables a function finds -/

/-- The jump tables' base is the end of `main`'s own cells. -/
theorem World.tablesBase (hW : W.Compiled) {tf : TracedFn} {pf : Placed} (h : W.PlacedAs tf pf)
    (hm : tf.core.id = 1) : W.layout.tablesBase = pf.fn.frameSize := by
  obtain ⟨rest, hpl⟩ := h.head hW hm
  rw [World.layout, layoutOf, layout_tablesBase, World.fns, hpl, List.map_cons, withTables]
  split <;> rfl

/-- A slot's `SET` in `main`'s frame at `1` writes its word. -/
theorem slot_of_set {Γ : Site κ} {pc b s : ℕ} {v : KVal} {w : E} (h : Holds Γ.L pc 1 (Γ.R (.set (b + s) v)))
    (hw : SlotWord Γ.l v = some w) : Γ.L.read (addressOfIndex (b + s)) = some w := by
  cases v with
  | «at» f i | entry f =>
      cases hw
      simpa [Site.R, resolveOp, resolveK, Holds] using h
  | _ => cases hw

/-- **The groups' slots are written**, where their guards are not zero. -/
theorem filled_of_main (hW : W.Compiled) {tf : TracedFn} {pf : Placed} {pre post : List Lowered}
    {f : Lowered} (hat : FnAt W tf pf pre post f) (hm : tf.core.id = 1) {Pre Post : FnId → K → Prop} {N : Prop}
    {kj : E → E → Prop} {kret : Prop} {khalt : E → E → Prop}
    (hsem : PStmt.SemList (siteOf W.L W.fns W.slots pre f Pre Post) 1 pf.fn.body 0 N kj kret khalt) {k : ℕ}
    {c a b : ℕ} (hg : W.slots.keys.group k = some (c, a, b)) (hc : wd W.L 1 c ≠ 0) {s : ℕ} {v : KVal} {w : E}
    (h1 : a ≤ s) (h2 : s < b) (hv : W.slots.vals[s]? = some v) (hw : SlotWord W.layout v = some w) :
    W.L.read (addressOfIndex (W.layout.tablesBase + s)) = some w := by
  obtain ⟨-, hfit, hsize⟩ := hat.entry hW
  have h30 := W.logSize_le
  have hmem : (c, a, b) ∈ W.slots.keys.groups := by
    cases k with
    | zero => cases hg
    | succ k => exact List.mem_of_getElem? hg
  rw [World.tablesBase hW hat.placed hm]
  exact slot_of_set (guards_filled (layout_gpow _ _) (hat.placed.guards hW hm) (fun _ h => by cases h) rfl
    (by show totalSize pre + (0 + blockSize pf.fn.body) < 2 ^ 128; omega) hsem _ hmem hc s v h1 h2 hv) hw

/-- The slots a function of no group finds, every function does. -/
theorem JTHolds.zero {L : MemoryImage κ} {l : Layout} {S : Slots} {k : ℕ} (h : JTHolds L l (S.forGroup k)) :
    JTHolds L l (S.forGroup 0) := fun s v w hv hw => by
  rcases Slots.forGroup_some hv with rfl | ⟨hs, hv⟩
  · cases hw
  · have hs : S.sees k s = true := Slots.sees_iff.mpr (.inl (Slots.sees_zero.mp hs))
    exact h s v w ((Slots.forGroup_of_sees hs).trans hv) hw

/-- **A callee finds the jump tables it reads written** at each call the check allows (`Keys.callB`). -/
theorem jt_callee (hW : W.Compiled) {tf : TracedFn} {pf : Placed} {pre post : List Lowered}
    {f : Lowered} (hat : FnAt W tf pf pre post f) (hjt : JTHolds W.L W.layout (W.slots.forFn tf.core.id)) {fp : K}
    (hfp : tf.core.id = 1 → fp = 1) {Pre Post : FnId → K → Prop} {N : Prop}
    {kj : E → E → Prop} {kret : Prop} {khalt : E → E → Prop}
    (hsem : PStmt.SemList (siteOf W.L W.fns W.slots pre f Pre Post) fp pf.fn.body 0 N kj kret khalt)
    (oc : Option Cell) (g : FnId) (hok : W.slots.keys.callB tf.core.id oc g = true)
    (hoc : ∀ c, oc = some c → wd W.L fp c ≠ 0) : JTHolds W.L W.layout (W.slots.forFn g) := by
  simp only [Keys.callB, Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq] at hok
  unfold Slots.forFn at hjt ⊢
  rcases hok with h0 | hs | ⟨hm, hg⟩
  · rw [h0]
    exact hjt.zero
  · rw [hs]
    exact hjt
  · obtain rfl := hfp hm
    split at hg
    · next c c' a b hgr =>
      obtain rfl := Nat.eq_of_beq_eq_true hg
      intro s v w hv hw
      rcases Slots.forGroup_some hv with rfl | ⟨hs, hv⟩
      · cases hw
      · rcases Slots.sees_iff.mp hs with hs | ⟨c'', a', b', hgr', h1, h2⟩
        · exact hjt.zero s v w ((Slots.forGroup_of_sees (Slots.sees_zero.mpr hs)).trans hv) hw
        · rw [hgr] at hgr'
          cases hgr'
          exact filled_of_main hW hat hm hsem hgr (hoc _ rfl) h1 h2 hv hw
    · cases hg

/-- What a function's body checks, its callees' preconditions asked for but for the jump tables. -/
theorem semList_preArgs (hW : W.Compiled) {tf : TracedFn} {pf : Placed} {pre post : List Lowered}
    {f : Lowered} (hat : FnAt W tf pf pre post f) (hjt : JTHolds W.L W.layout (W.slots.forFn tf.core.id)) {fp : K}
    (hfp : tf.core.id = 1 → fp = 1) {N : Prop} {kj : E → E → Prop} {kret : Prop} {khalt : E → E → Prop}
    (hsem : PStmt.SemList (siteOf W.L W.fns W.slots pre f W.Pre W.Post) fp pf.fn.body 0 N kj kret khalt) :
    PStmt.SemList (siteOf W.L W.fns W.slots pre f W.PreArgs W.Post) fp pf.fn.body 0 N kj kret khalt := by
  exact PStmt.semList_pre (Γ := siteOf W.L W.fns W.slots pre f W.Pre W.Post) (Pre := W.PreArgs)
    (fun oc g hok hoc fp' ⟨hne, hrest⟩ => ⟨hne, jt_callee hW hat hjt hfp hsem oc g hok hoc, hrest⟩) _ (hat.placed.calls hW)
    id (fun _ _ => id) hsem

/-- **Parameter `k` of a function is the word of its frame's cell `2 + k`**, at every frame. -/
theorem World.params_vf (hW : W.Compiled) {tf : TracedFn} (htf : tf ∈ W.p) (fp : K) :
    tf.core.params.map (W.vf tf.core.id fp) = frameWords W.L fp 2 (sigOf tf).1 := by
  obtain ⟨pf, pre, post, f, hat⟩ := fnAt_of_mem hW htf
  rw [World.vf, hat.locs]
  apply List.ext_getElem (by simp [frameWords, sigOf])
  intro k h1 _
  have hk : k < tf.core.params.length := by simpa using h1
  simp only [List.getElem_map, frameWords, List.getElem_range]
  simp only [valP, hat.ok.params k hk, locVal]

/-- A word the frame's arguments hold at position `k` is the word of its cell `2 + k`. -/
theorem frameWords_cell {L : MemoryImage κ} {fp : K} {n : ℕ} {x : ℕ × E}
    (h : (frameWords L fp 2 n)[x.1]? = some x.2) : wd L fp (2 + x.1) = x.2 := by
  simp only [frameWords, List.getElem?_map] at h
  cases hr : (List.range n)[x.1]? with
  | none => rw [hr] at h; cases h
  | some i =>
      rw [hr] at h
      obtain ⟨_, hi⟩ := List.getElem?_eq_some_iff.mp hr
      rw [List.getElem_range] at hi
      subst hi
      exact Option.some.inj h

/-! ## A function's body from a run -/

/-- **A run entering a function makes its core body hold**: with every contract for runs no
longer than it, the jump tables written and the function's obligations, a halting run from the
function's entry at a frame satisfies the core body under the valuation by places; where the
body returns, the frame's return cells hold the returned words and (but in `main`) the run went
on from the frame's return registers. -/
theorem body_of_run (hW : W.Compiled) (hUc : W.ConstsIn) {tf : TracedFn} (htf : tf ∈ W.p)
    (hobl : W.Obligations tf) (hjt : JTHolds W.L W.layout (W.slots.forFn tf.core.id)) {fp : K}
    (hfp : tf.core.id = 1 → fp = 1)
    (hself : W.registered tf.core.id → wd W.L fp (2 + (sigOf tf).1) = ofK fp)
    (hU : W.U tf.core.id (frameWords W.L fp 2 (sigOf tf).1)) {n : ℕ}
    (hC : ∀ g, FunSpecLtReached W.prog W.L n (W.ent g) (W.Pre g) (W.Post g)) {k : ℕ} (hk : k ≤ n)
    (hs : SafeReached W.prog W.L k ⟨addressOfIndex (W.ent tf.core.id), fp⟩) :
    tf.core.params.map (W.vf tf.core.id fp) = frameWords W.L fp 2 (sigOf tf).1 ∧
      Stmt.HoldsList W.C W.L.read (W.vf tf.core.id fp) tf.core.body False
        (fun rs => rs = frameWords W.L fp (2 + (sigOf tf).1) (sigOf tf).2 ∧
          (tf.core.id = 1 ∨ ∃ k' < k, ∃ rg, retRegs W.L fp = some rg ∧
            SafeReached W.prog W.L k' rg)) := by
  obtain ⟨pf, pre, post, f, hat⟩ := fnAt_of_mem hW htf
  obtain ⟨hent, -, -⟩ := hat.entry hW
  rw [hent] at hs
  have env := placeEnv_of hW hat hjt hfp fun x hx => frameWords_cell (hUc _ _ hU x hx)
  have hsem := lowered_sound W.L (World.nodup hW) hat.split hat.code W.hl hW.size W.Pre W.Post hC hk hs
    (next := True) (kj := fun _ _ => True)
    (kret := ∃ k' < k, ∃ rg, retRegs W.L fp = some rg ∧ SafeReached W.prog W.L k' rg)
    (khalt := fun _ _ => True) (fun _ _ _ => trivial) (fun _ _ _ _ _ => trivial)
    (fun k' hk' rg hr hs' => ⟨k', hk', rg, hr, hs'⟩) (fun _ _ _ _ _ => trivial)
  have hvf : W.vf tf.core.id fp = valP W.L fp pf.locs := by rw [World.vf, hat.locs]
  rw [hvf]
  obtain ⟨hparams, hbody⟩ := hat.ok.sound _ fp W.C W.U True
    (fun _ _ => True) _ (fun _ _ => True)
    (fun rs => rs = frameWords W.L fp (2 + (sigOf tf).1) (sigOf tf).2 ∧
      (tf.core.id = 1 ∨ ∃ k' < k, ∃ rg, retRegs W.L fp = some rg ∧
        SafeReached W.prog W.L k' rg)) env hat.fills hself (semList_preArgs hW hat hjt hfp hsem)
    (hvf ▸ hobl fp hfp hU) (fun h => ⟨rfl, h⟩)
  obtain ⟨vs, hvs⟩ := hat.ok.ret
  exact ⟨hparams, holdsList_ret_any hvs hbody⟩

/-- A frame whose return registers are read is in the memory. -/
theorem inMem_of_retRegs (hκ : κ < 64) {L : MemoryImage κ} {fp : K} {r : Registers K}
    (h : retRegs L fp = some r) : InMem κ fp := by
  obtain ⟨d, _, hd, -, -⟩ := retRegs_eq_some_iff.mp h
  obtain ⟨i, hi, -⟩ := (MemoryImage.read_eq_some_iff hκ L).mp hd
  exact ⟨i, i.isLt, by simpa [addressOfIndex] using hi⟩

/-- **(b) A function is compiled correctly**: for every function other than `main` of a compiled
program, its obligations holding. -/
theorem fn_sound (hW : W.Compiled) (hκ : κ < 64) (hUc : W.ConstsIn) {tf : TracedFn}
    (htf : tf ∈ W.p) (hne : tf.core.id ≠ 1) (hobl : W.Obligations tf) : W.FnSound tf := by
  intro n hC fp k hk hpre hs
  have hpre' := hpre
  obtain ⟨-, hjt, tf', htf', hname, hself, hU⟩ := hpre
  obtain rfl := eq_of_name (World.names hW).2.1 htf' htf hname
  obtain ⟨hparams, hbody⟩ := body_of_run hW hUc htf hobl hjt (fun h => absurd h hne) hself hU hC
    (Nat.le_of_lt_succ hk) hs
  obtain ⟨rs, -, hback⟩ := (holdsList_reach _ hbody).resolve_left id
  obtain ⟨k', hk', rg, hr, hs'⟩ := hback.resolve_left hne
  exact ⟨k', hk', rg, hr, ⟨tf', htf, rfl, ⟨hparams, holdsList_mono (fun _ _ _ h => h) _ id
    (fun _ h => h.1) hbody⟩, inMem_of_retRegs hκ hr, hpre', hs.2, tf', htf, rfl, rfl, rfl⟩, hs'⟩

/-! ## The whole program -/

/-- `main` is no loop helper. -/
theorem main_not_registered (hW : W.Compiled) : ¬W.registered 1 := by
  rw [World.registered, hW.mainNoLoop]
  exact Bool.false_ne_true

/-- **`__jump_tables` writes the jump tables**: a run from `(g^0, 1)` reaches `main`'s entry at
frame `1` with the slots `main` finds written. -/
theorem jt_of_run (hW : W.Compiled) {k : ℕ}
    (hs : SafeReached W.prog W.L k ⟨addressOfIndex 0, 1⟩) :
    ∃ k' ≤ k, JTHolds W.L W.layout (W.slots.forFn 1) ∧
      SafeReached W.prog W.L k' ⟨addressOfIndex (W.ent 1), 1⟩ := by
  obtain ⟨hn, hnd, -, hmain⟩ := World.names hW
  obtain ⟨m, rest, hfns⟩ : ∃ m rest, W.fns = m :: rest := by
    cases hf : W.fns with
    | nil =>
        rw [← hn, hf] at hmain
        cases hmain
    | cons m rest => exact ⟨m, rest, rfl⟩
  have hmname : m.id = 1 := by
    rw [← hn, hfns] at hmain
    simpa using hmain
  have hndw := World.nodup hW
  rw [Slots.forFn, hW.main_key]
  by_cases he : W.slots.isEmpty = true
  · have hsplit : (withTables W.fns W.slots).1 = [] ++ m :: rest := by
      rw [hfns]
      simp [withTables, he]
    have hentry := layout_entry (withTables W.fns W.slots).2 hndw hsplit
    have hent : W.ent 1 = 0 := by
      rw [World.ent, World.layout, layoutOf, KMap.getD_eq_getD_getElem?, ← hmname, hentry]
      rfl
    refine ⟨k, Nat.le_refl _, fun s kv w hsk hw => ?_, by rw [hent]; exact hs⟩
    have hsz : W.slots.vals.size = 0 := by simpa [Slots.isEmpty] using he
    rcases Slots.forGroup_some hsk with rfl | ⟨-, hsk⟩
    · cases hw
    · have := (Array.getElem?_eq_some_iff.mp hsk).1
      omega
  · have hsplit0 : (withTables W.fns W.slots).1 = [] ++ jtOf m.frameSize W.slots ::
          ({ m with frameSize := m.frameSize + W.slots.size } :: rest) := by
      rw [hfns]
      simp [withTables, he]
    have hbase : W.layout.tablesBase = m.frameSize := by
      rw [World.layout, layoutOf, layout_tablesBase, hfns]
      simp [withTables, he]
    have hentry := layout_entry (withTables W.fns W.slots).2 hndw
      (pre := [_]) (f := { m with frameSize := m.frameSize + W.slots.size }) (post := rest) hsplit0
    have hent : W.ent 1 = (opsOf (jtOf m.frameSize W.slots).code).length := by
      rw [World.ent, World.layout, layoutOf, KMap.getD_eq_getD_getElem?, ← hmname]
      rw [show m.id = ({ m with frameSize := m.frameSize + W.slots.size }  : Lowered).id from rfl,
        hentry]
      simp [totalSize, opsOf_length]
    have hL := loaded_of_assemble W.L hndw hsplit0 W.hl hW.size W.Pre W.Post
    have hops : opsOf (jtOf m.frameSize W.slots).code =
        (W.slots.vals.toList.take W.slots.early).zipIdx.map fun x => .set (m.frameSize + x.2) x.1 := by
      simp [opsOf, jtOf, Function.comp_def]
    obtain ⟨k', hk', hseg, hs'⟩ := seg_run hL _ 0 k (fun o ho => by
      rw [hops, List.mem_map] at ho
      obtain ⟨_, _, rfl⟩ := ho
      rfl) (codeAt_self _) (by simpa [SafeAt, siteOf, World.prog] using hs)
    refine ⟨k', by omega, fun s kv w hsk hw => ?_, ?_⟩
    · rcases Slots.forGroup_some hsk with rfl | ⟨hsee, hv⟩
      · cases hw
      have hlt := Slots.sees_zero.mp hsee
      have hv' : (W.slots.vals.toList.take W.slots.early)[s]? = some kv := by
        rw [List.getElem?_take, ite_eq_left hlt, Array.getElem?_toList]
        exact hv
      have hop : (opsOf (jtOf m.frameSize W.slots).code)[s]? = some (.set (m.frameSize + s) kv) := by
        rw [hops, List.getElem?_map, List.getElem?_zipIdx, hv']
        simp
      obtain ⟨hlen, hop⟩ := List.getElem?_eq_some_iff.mp hop
      have := hseg s hlen
      rw [hop] at this
      rw [hbase]
      exact slot_of_set this hw
    · rw [hent]
      simpa [SafeAt, siteOf, World.prog] using hs'

/-- **Every function's contract**, by induction on the steps left, every function's obligations
holding. -/
theorem contracts (hW : W.Compiled) (hκ : κ < 64) (hUc : W.ConstsIn)
    (hobl : ∀ tf ∈ W.p, W.Obligations tf) (g : FnId) :
    FunSpecReached W.prog W.L (W.ent g) (W.Pre g) (W.Post g) :=
  funSpecReached_induction (ι := FnId) (entry := W.ent) (P := W.Pre) (Q := W.Post)
    (fun n hn g fp k hk hpre hs => by
      have hpre' := hpre
      obtain ⟨hne, -, tf, htf, rfl, -⟩ := hpre
      exact fn_sound hW hκ hUc htf hne (hobl tf htf) n hn fp k hk hpre' hs) g

/-- **(c) The program is compiled correctly**, where the callers' preconditions carry the
constant parameters: on a memory where a run of the compiled program from `(g^0, 1)` halts,
every function's obligations holding, `main`'s core body holds at frame `1` under the valuation
by places, its calls located. `program_sound` (`Consts.lean`) asks no such precondition. -/
theorem program_sound_of (hW : W.Compiled) (hκ : κ < 64) (hUc : W.ConstsIn)
    (hobl : ∀ tf ∈ W.p, W.Obligations tf)
    (hU : ∀ tf ∈ W.p, tf.core.id = 1 → W.U 1 (frameWords W.L 1 2 (sigOf tf).1))
    {k : ℕ} (hs : Safe W.prog W.L k ⟨addressOfIndex 0, 1⟩) : W.MainHolds := by
  obtain ⟨-, -, -, hmain⟩ := World.names hW
  obtain ⟨tf, htf, hname⟩ : ∃ tf ∈ W.p, tf.core.id = 1 := by
    cases hp : W.p with
    | nil =>
        rw [hp] at hmain
        cases hmain
    | cons tf rest =>
        rw [hp] at hmain
        exact ⟨tf, List.mem_cons_self, by simpa using hmain⟩
  obtain ⟨k', -, hjt, hs'⟩ := jt_of_run hW ⟨hs, Reach.refl _⟩
  rw [← hname] at hs'
  obtain ⟨hparams, hbody⟩ := body_of_run hW hUc htf (hobl tf htf) (hname ▸ hjt) (fun _ => rfl)
    (fun hreg => absurd (hname ▸ hreg) (main_not_registered hW)) (hname ▸ hU tf htf hname)
    (fun g => (contracts hW hκ hUc hobl g).lt k') (Nat.le_refl _) hs'
  exact ⟨tf, htf, hname, hparams,
    holdsList_mono (fun _ _ _ h => h) _ id (fun _ h => h.1) hbody⟩

/-- **The whole program's relation**: a halting run makes `main`'s core relation hold of the
argument and return words of its frame, in the core IR's own semantics (`Core.Program.Rel`). -/
theorem program_rel (hW : W.Compiled) (h : W.MainHolds) :
    ∃ tf ∈ W.p, tf.core.id = 1 ∧ W.core.Rel W.L.read 1
      (frameWords W.L 1 2 (sigOf tf).1) (frameWords W.L 1 (2 + (sigOf tf).1) (sigOf tf).2) := by
  obtain ⟨tf, htf, hname, hparams, hbody⟩ := h
  refine ⟨tf, htf, hname, ?_⟩
  have hfind : W.core.find? 1 = some tf.core := by
    have := find?_of_nodup (fun c : Core.Fn => c.id) (W.p.map (·.core)) tf.core
      (by rw [List.map_map]; exact (World.names hW).2.1) (List.mem_map_of_mem htf)
    rw [hname] at this
    exact this
  exact (rel_iff W.core 1 _ _).mpr ⟨tf.core, hfind, W.vf tf.core.id 1, hparams,
    holdsList_mono (relL_le_rel W.core) _ id (fun _ h => h) hbody⟩

end
end LeanVM.Compiler
