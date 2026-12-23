/-
  LeanVM.Guest.CoreMode.Fn.pcs_shape.CursorQ

  The stream cursor at every honest instance of the levels of a leanPCS opening (`cursorQ_all`): the
  row its parameters are at, its record's cursor in the enclosing `pcs_open`'s stream, and the
  header hops from its frame to that stream's cell.
-/

module

public import LeanVM.Guest.CoreMode.Fn.pcs_shape.CursorChain
public import LeanVM.Guest.B2C.Defs
import LeanVM.Guest.CoreMode.Fn.pcs_shape.CursorBody
import LeanVM.Guest.CoreMode.Fn.verify_bus_gkr.GlCaller
import LeanVM.Guest.CoreMode.Fam.LoopCtr
import LeanVM.Guest.CoreMode.Fam.LoopTree
import LeanVM.Guest.CoreMode.Fam.ResA
import LeanVM.Guest.CoreMode.Fam.ResF
import LeanVM.Guest.CoreMode.Fam.ResT
import LeanVM.Guest.Memory.LoopPath
import LeanVM.Guest.B2C.FrameAll
import LeanVM.Guest.EndExecW
import LeanVM.Guest.B1.Common.Find
import LeanVM.Guest.B1.Common.Basic
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.pcs_open
import LeanVM.Guest.Data.Source
import LeanVM.Guest.Value.Bits
import Mathlib.Tactic.Ring

/-!
# The stream cursor, carried down

`CursorQ` says, of an instance of the levels' loop of `pcs_open`, of a level and of the final level:
which row its parameters are at (as `ShapeQ`), that its record holds the cursor of that row in a
stream `M`, and that `M` is the enclosing `pcs_open`'s: the word at the cell `openD` of `pcs_open`'s
frame, which the instance's header names (`Link1`), or names through the frame of the loop's
iteration that called it (`Link2`, a level between the first and the final).

`cursorQ_all`: `CursorQ` at every honest instance, by `Res.insts_down` (`insts_all`). `pcs_open`
holds its chain's cursors (`open_chain`) and passes the chain to level `0`, to its loop and to the
final level; its frame holds its stream (`open_stream`), and each of those calls sets up a frame
whose header names it (`kid_hdr`). The loop keeps its header from one iteration to the next
(`loop_tail_hdr`) and its chain, and calls its level on the record at its counter.
-/

namespace LeanVM.Guest.EndExec

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory
open LeanVM.Guest.B1.Pcs LeanPcs
open LeanVM.Guest.B1 (loadHolds_unique)
open LeanVM.Guest.B2C (idxOf FrameHolds fsN fn_of_idx cellJ kidHdr siteOf)
open LeanVM.Guest.Value (gen_pow_inj gen_pow_eq_ofK)
open LeanVM.Protocol.Verifier (gen)
open LeanVM.Prover.Exec (maxCells)

@[expose] public section

/-- The cell of `pcs_open`'s frame that holds its stream. -/
noncomputable def openD : ℕ := B2C.cert fn_idx% «pcs_open» openStream

/-- **The stream one header hop away**: the header word `h` names a frame whose cell `openD` holds
`M`. -/
def Link1 (r : Ref) (h M : E) : Prop :=
  ∃ a, h = ofK (addressOfIndex a) ∧ a < maxCells ∧ r.img.read (addressOfIndex (a + openD)) = some M

/-- **The stream two header hops away**: the header word `h` names a frame whose own header names
the stream's. -/
def Link2 (r : Ref) (h M : E) : Prop :=
  ∃ b h', h = ofK (addressOfIndex b) ∧ b < maxCells ∧ r.img.read (addressOfIndex (b + 1)) =
      some h' ∧ Link1 r h' M

/-- **The stream cursor at an instance**, on the reference memory: by function, the row its
parameters are at, its record's cursor, the stream `M` moved on to its level, and the header hops to
`M`. -/
def CursorQ (r : Ref) (J : Inst) : Prop :=
  (∀ σ bufs kids, J.t = .node fn_idx% «pcs_open_loop0» σ bufs kids →
    ∃ n l M, 1 ≤ l ∧ LoopAt r.img.read σ n l ∧ ChainAt r.img.read (σ (.n 2)) M n ∧
        Link1 r J.hdr.2 M) ∧
  (∀ σ bufs kids, J.t = .node fn_idx% «pcs_level__L1_L6» σ bufs kids →
    ∃ n M, LevelAt r.img.read (σ (.n (param% pcs_level "ls"))) n 0 ∧
      LoadHolds r.img.read (σ (.n (param% pcs_level "lv"))) lvCursor
          (M * gen ^ streamCursorAt n 0) ∧
      Link1 r J.hdr.2 M) ∧
  (∀ σ bufs kids, J.t = .node fn_idx% «pcs_level__L0_L5» σ bufs kids →
    ∃ n l M, 0 < l ∧ l + 1 < levelCount n ∧
        LevelAt r.img.read (σ (.n (param% pcs_level "ls"))) n l ∧
      LoadHolds r.img.read (σ (.n (param% pcs_level "lv"))) lvCursor
          (M * gen ^ streamCursorAt n l) ∧
      Link2 r J.hdr.2 M) ∧
  (∀ σ bufs kids, J.t = .node fn_idx% «pcs_final» σ bufs kids →
    ∃ n M, LevelAt r.img.read (σ (.n (param% pcs_final "ls"))) n (levelCount n - 1) ∧
      σ (.n (param% pcs_final "yrsel")) = gen ^ (residualVars n - 1) ∧
      LoadHolds r.img.read (σ (.n (param% pcs_final "lv"))) lvCursor
        (M * gen ^ streamCursorAt n (levelCount n - 1)) ∧
      Link1 r J.hdr.2 M)

end

public section

/-! ## The frames -/

theorem open_idx : idxOf fn_idx% «pcs_open» = some fn_idx% «pcs_open» ∧
    idxOf fn_idx% «pcs_open_loop0» = some fn_idx% «pcs_open_loop0» := by decide +kernel

/-- `pcs_open`'s stream has a cell of its frame, and each of its calls a site; so has the levels'
loop's call of its level. -/
theorem open_frame : (2 ≤ cellJ fn_idx% «pcs_open» openStream ∧
      cellJ fn_idx% «pcs_open» openStream < fsN fn_idx% «pcs_open» ∧
      (coreOf fn_idx% «pcs_open»).loop = false) ∧
    Res.sitesB (fun f args rets ↦ (siteOf fn_idx% «pcs_open» ⟨f, args, rets, true⟩).isSome)
      (coreOf fn_idx% «pcs_open»).body = true ∧
    Res.sitesB (fun f args rets ↦ f != fn_idx% «pcs_level__L0_L5» ||
      (siteOf fn_idx% «pcs_open_loop0» ⟨f, args, rets, true⟩).isSome)
      (coreOf fn_idx% «pcs_open_loop0»).body = true := by
  decide +kernel

theorem openD_eq : openD = cellJ fn_idx% «pcs_open» openStream := by
  obtain ⟨i1, hj1, hi1, -, -, -, -, hc, -⟩ := fn_of_idx open_idx.1
  exact hc openStream

variable {r : Ref}

/-- **`pcs_open`'s frame holds its stream**, at an honest instance of it. -/
theorem open_stream (hr : r.Ok) {I : Inst} (hI : I ∈ honestInsts coreProgram B2C.fs B2C.H r.hdr r.T)
    {σ : Val} {bufs : List ℕ} {kids : List Tree} (ht : I.t = .node fn_idx% «pcs_open» σ bufs kids) :
    I.fp < maxCells ∧ r.img.read (addressOfIndex (I.fp + openD)) = some (σ openStream) := by
  obtain ⟨args, rets, fn, hf, -, es, vs, hw, -, hh, -⟩ := inst_valid' hr hI ht
  obtain ⟨i', hji, hi', -, hfi, hci, -⟩ := fn_of_idx open_idx.1
  obtain rfl : fn = coreOf fn_idx% «pcs_open» := by
    rw [hci]; exact Option.some.inj (hf.symm.trans hfi)
  obtain ⟨⟨h2, hlt, -⟩, -⟩ := open_frame
  have hfb := inst_fb hr hI ht open_idx.1
  have hF := inst_frame hr hI ht open_idx.1 hw
  have hat : ∀ a ∈ openAtoms, Ev.atom a ∈ es := by
    intro a ha
    have hfn : coreOf fn_idx% «pcs_open» = fn% «pcs_open» :=
      Option.some.inj ((hci ▸ hfi).symm.trans (find% «pcs_open»))
    rw [hfn] at hw
    exact topAtoms_on_path hw ha
  have hstore : Atom.load openStream openChain lvCursor ∈ openAtoms := by
    have h := open_cur.1
    obtain ⟨a, ha, hp⟩ := List.any_eq_true.mp h
    cases a with
    | load d p off =>
      simp only [Bool.and_eq_true] at hp
      obtain ⟨⟨h1, h2'⟩, ho⟩ := hp
      rw [Memory.vBeq_iff.mp h1, Memory.vBeq_iff.mp h2', Nat.eq_of_beq_eq_true ho] at ha
      exact ha
    | _ => cases hp
  have hnamed : openStream ∈ B2C.namedOf (coreOf fn_idx% «pcs_open»).params es vs := by
    refine List.mem_append_left _
        (List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, hat _ hstore, ?_⟩))
    simp [Ev.uses, atomUses]
  have hrd := hF.val _ hnamed h2 hlt
  obtain ⟨hmax, -⟩ := ref_read hr (by omega) hrd
  exact ⟨by omega, by rw [openD_eq]; exact hrd⟩

/-- **A callee's header names its caller's frame**, at a call with a site that is no loop's tail. -/
theorem kid_hdr {I J : Inst} {f : FnId} {σ : Val} {bufs : List ℕ} {kids : List Tree} {j : ℕ}
    (ht : I.t = .node f σ bufs kids) (hj : idxOf f = some j) {es : List Ev} {vs : List V}
    (hw : walk σ (coreOf j).body = .ret es vs) {i : ℕ} {c : Call} (hci : (calls es)[i]? = some c)
    (hhdr : J.hdr = B2C.H I i) (hlast : ¬ ((coreOf j).loop = true ∧ i + 1 = (calls es).length))
    (hsite : (siteOf j ⟨c.f, c.args, c.rets, true⟩).isSome = true) :
    J.hdr.2 = ofK (addressOfIndex I.fp) := by
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hsite
  have hs' : siteOf j c = some s := hs
  have hH := B2C.H_eq_kidHdr ht hj hw i
  unfold kidHdr at hH
  rw [hci] at hH
  dsimp only at hH
  rw [ite_eq_right hlast, hs'] at hH
  rw [hhdr, hH]

theorem open_core : coreOf fn_idx% «pcs_open» = fn% «pcs_open» ∧
    coreOf fn_idx% «pcs_open_loop0» = fn% «pcs_open_loop0» := by
  obtain ⟨i1, hj1, hi1, -, hf1, hc1, -⟩ := fn_of_idx open_idx.1
  obtain ⟨i2, hj2, hi2, -, hf2, hc2, -⟩ := fn_of_idx open_idx.2
  exact ⟨Option.some.inj ((hc1 ▸ hf1).symm.trans (find% «pcs_open»)),
    Option.some.inj ((hc2 ▸ hf2).symm.trans (find% «pcs_open_loop0»))⟩

/-- **A callee of `pcs_open` is one header hop from its stream.** -/
theorem open_link (hr : r.Ok) {I J : Inst} (hI : I ∈ honestInsts coreProgram B2C.fs B2C.H r.hdr r.T)
    {σ : Val} {bufs : List ℕ} {kids : List Tree} (ht : I.t = .node fn_idx% «pcs_open» σ bufs kids)
    {es : List Ev} {vs : List V} (hw : walk σ (fn% «pcs_open»).body = .ret es vs) {i : ℕ} {c : Call}
    (hci : (calls es)[i]? = some c) (hhdr : J.hdr = B2C.H I i) :
    Link1 r J.hdr.2 (σ openStream) := by
  obtain ⟨hfp, hrd⟩ := open_stream hr hI ht
  rw [← open_core.1] at hw
  obtain ⟨⟨-, -, hloop⟩, hsites, -⟩ := open_frame
  have hsite := Res.calls_sites hsites hw c (List.mem_of_getElem? hci)
  exact ⟨I.fp, kid_hdr ht open_idx.1 hw hci hhdr (by rw [hloop]; simp) hsite, hfp, hrd⟩

/-- **A level the loop calls is two header hops from the stream**, the loop one hop from it. -/
theorem loop_link (hr : r.Ok) {I J : Inst} (hI : I ∈ honestInsts coreProgram B2C.fs B2C.H r.hdr r.T)
    {σ : Val} {bufs : List ℕ} {kids : List Tree}
    (ht : I.t = .node fn_idx% «pcs_open_loop0» σ bufs kids) {es : List Ev} {vs : List V}
    (hw : walk σ (fn% «pcs_open_loop0»).body = .ret es vs) (hh : ∀ e ∈ es, e.Holds r.img.read σ)
    {i : ℕ} {c : Call} (hci : (calls es)[i]? = some c) (hhdr : J.hdr = B2C.H I i)
    (hcf : c.f = fn_idx% «pcs_level__L0_L5») {M : E} (hlk : Link1 r I.hdr.2 M) :
    Link2 r J.hdr.2 M := by
  obtain ⟨⟨hl0, -, -, -⟩, -⟩ := open_loops
  have hlast : ¬ ((coreOf fn_idx% «pcs_open_loop0»).loop = true ∧ i + 1 = (calls es).length) := by
    rintro ⟨-, hl⟩
    obtain ⟨-, e, -, hs, -⟩ := progOk_guest.loop _ _ (find% «pcs_open_loop0») hl0
    obtain ⟨p0, prest, cc, i', es1, -, -, hes, -, -⟩ := Res.loop_path hs hw hh
    rw [hes, Res.loop_calls] at hci hl
    rw [List.length_append, List.length_singleton] at hl
    obtain rfl : i = (calls es1).length := by omega
    rw [List.getElem?_append_right le_rfl, Nat.sub_self] at hci
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hci
    subst hci
    rw [Program.id_of_find? (find% «pcs_open_loop0»)] at hcf
    exact absurd (show fn_idx% «pcs_open_loop0» = fn_idx% «pcs_level__L0_L5» from hcf) (by decide)
  rw [← open_core.2] at hw
  have hfb := inst_fb hr hI ht open_idx.2
  have hF := inst_frame hr hI ht open_idx.2 hw
  obtain ⟨hmax, -⟩ := ref_read hr (by omega) hF.hdr1
  have hsite := Res.calls_sites open_frame.2.2 hw c (List.mem_of_getElem? hci)
  rw [hcf, bne_self_eq_false, Bool.false_or] at hsite
  rw [← hcf] at hsite
  exact ⟨I.fp, I.hdr.2, kid_hdr ht open_idx.2 hw hci hhdr hlast hsite, by omega, hF.hdr1, hlk⟩

/-- A loop of `pcs_open` on a record at `shape · g^PCS_HEAD` is at that record's size. -/
theorem loopAt_size {rd : Reader} {σ : Val} {n n' l : ℕ} {shape : E} (hq : LoopAt rd σ n' l)
    (hsz : SizeAt rd shape n) (h3 : σ (.n 3) = shape * gen ^ pcsHead) : n' = n := by
  obtain ⟨shape', hsz', -, -, -, h3'⟩ := hq
  obtain rfl : shape' = shape :=
      mul_right_cancel₀ (Value.gen_pow_ne_zero pcsHead) (h3'.symm.trans h3)
  obtain ⟨h16, h32, ⟨-, -, hr1⟩, -⟩ := hsz
  obtain ⟨h16', h32', ⟨-, -, hr2⟩, -⟩ := hsz'
  have h16a : 16 ≤ n := h16
  have h16b : 16 ≤ n' := h16'
  have h32a : n ≤ 32 := h32
  have h32b : n' ≤ 32 := h32'
  have e : n' - 6 = n - 6 := gen_pow_inj (by omega) (by omega) (loadHolds_unique hr2 hr1)
  omega

/-! ## The steps -/

/-- **The stream cursor passes down a call.** -/
theorem cursorQ_step (hS : ShapeSound) (hr : r.Ok) :
    Res.KidStep coreProgram r.img.read B2C.H (honestInsts coreProgram B2C.fs B2C.H r.hdr r.T)
    (CursorQ r) := by
  intro I hI fI σI bufsI kidsI hIt fnI hfI es vs hw hh i c J hci hJS hk _ hhdr hname hval hph hQ
  have K : KidCtx r I J fI σI fnI es vs c :=
      ⟨hI, hJS, ⟨bufsI, kidsI, hIt⟩, hfI, hw, hh, ⟨i, hci⟩, hname, hval, hph⟩
  obtain ⟨⟨hl0, he0, hp0, hn0⟩, -⟩ := open_loops
  obtain ⟨⟨hno, hnl1, hnl0, hnf, -⟩, ⟨hpl1, hpl0, -, hpf, hpy⟩, -⟩ := shape_params
  obtain ⟨c0, -, cl1, cl0, -, cf, -⟩ := shape_callers
  obtain ⟨q0, ql1, ql0, qf⟩ := hQ
  obtain ⟨-, -, hsites, -, -⟩ := open_cur
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- the levels' loop: entered by `pcs_open` at level `1`, or by itself
    intro σ bufs kids hJt
    have hcf := K.callee hJt
    rcases gl_caller hfI hw K.hc c0 hcf with h | ⟨rfl, -⟩
    · obtain rfl := List.mem_singleton.mp h
      obtain rfl : fnI = fn% «pcs_open» := Option.some.inj (hfI.symm.trans (find% «pcs_open»))
      obtain ⟨n, hsz, -⟩ := open_size hS hr hI hIt
      have hch := open_chain hr hI hIt hsz
      have hb := (open_site K).1.2
      rw [hcf, bne_self_eq_false, Bool.false_or] at hb
      obtain ⟨n', hq⟩ := open_loop hS hr K hb (find% «pcs_open_loop0») hp0 hl0 he0 hJt
      have hs := Res.calls_sites hsites hw c K.hc
      simp only [openChainB, Bool.and_eq_true] at hs
      obtain ⟨⟨-, hs2⟩, -⟩ := hs
      rw [hcf, bne_self_eq_false, Bool.false_or] at hs2
      unfold openLoopB at hb
      split at hs2
      · rename_i a2 ha2
        split at hb
        · rename_i a0 a1 a3 ha0 ha1 ha3
          simp only [Bool.and_eq_true] at hb
          have h3 : σ (.n 3) = σI openShape * gen ^ pcsHead := by
            rw [K.words hJt (find% «pcs_open_loop0») (k := 3) (by rw [hp0]; rfl) ha3,
              prodIs_sound hb.2 (open_atoms K), pow_zero, mul_one]
          have h2 : σ (.n 2) = σI openChain := by
            rw [K.words hJt (find% «pcs_open_loop0») (k := 2) (by rw [hp0]; rfl) ha2,
                Memory.vBeq_iff.mp hs2]
          obtain rfl : n' = n := loopAt_size hq hsz h3
          exact ⟨n', 1, σI openStream, le_rfl, hq, by rw [h2]; exact hch,
              open_link hr hI hIt hw hci hhdr⟩
        · cases hb
      · cases hs2
    · obtain rfl : fnI = fn% «pcs_open_loop0» :=
        Option.some.inj (hfI.symm.trans (find% «pcs_open_loop0»))
      obtain ⟨n, l, M, h1, hq, hch, hlk⟩ := q0 σI bufsI kidsI hIt
      obtain ⟨i0, p0, prest, hps, hargs, hi0, hH⟩ := loop_tail_hdr hfI hl0 hn0 hIt hw hh hci hcf
      rw [hp0] at hps
      obtain ⟨rfl, rfl⟩ := List.cons.inj hps
      have w2 : σ (.n 2) = σI (.n 2) :=
          K.words hJt hfI (k := 2) (by rw [hp0]; rfl) (by rw [hargs]; rfl)
      exact ⟨n, l + 1, M, by omega,
          loop_again hr K hfI hp0 hl0 he0 hn0 hq hJt, by rw [w2]; exact hch, by
        rw [hhdr, hH]; exact hlk⟩
  · -- level `0`, from `pcs_open`
    intro σ bufs kids hJt
    have hcf := K.callee hJt
    obtain rfl := K.caller hcf cl1 (find% «pcs_level__L1_L6») hnl1
    obtain rfl : fnI = fn% «pcs_open» := Option.some.inj (hfI.symm.trans (find% «pcs_open»))
    obtain ⟨n, hsz, -⟩ := open_size hS hr hI hIt
    have hch := open_chain hr hI hIt hsz
    have hlv := (SizeAt.levels hsz).1
    have hb := (open_site K).1.1
    rw [hcf, bne_self_eq_false, Bool.false_or] at hb
    have hs := Res.calls_sites hsites hw c K.hc
    simp only [openChainB, Bool.and_eq_true] at hs
    obtain ⟨⟨hs1, -⟩, -⟩ := hs
    rw [hcf, bne_self_eq_false, Bool.false_or] at hs1
    unfold openLevelB at hb
    split at hs1
    · rename_i a ha
      split at hb
      · rename_i a' ha'
        refine ⟨n, σI openStream, ⟨σI openShape, hsz, by omega, ?_⟩, ?_,
            open_link hr hI hIt hw hci hhdr⟩
        · rw [K.words hJt (find% «pcs_level__L1_L6») hpl1 ha', prodIs_sound hb (open_atoms K),
            levelShapePtr]
          ring
        · rw [K.words hJt (find% «pcs_level__L1_L6») level1_cur.2 ha, Memory.vBeq_iff.mp hs1]
          have := hch 0 (by omega)
          rwa [Nat.mul_zero, pow_zero, mul_one] at this
      · cases hb
    · cases hs1
  · -- a level between, from the levels' loop
    intro σ bufs kids hJt
    have hcf := K.callee hJt
    obtain rfl := K.caller hcf cl0 (find% «pcs_level__L0_L5») hnl0
    obtain rfl : fnI = fn% «pcs_open_loop0» :=
        Option.some.inj (hfI.symm.trans (find% «pcs_open_loop0»))
    obtain ⟨n, l, M, h1, hq, hch, hlk⟩ := q0 σI bufsI kidsI hIt
    have hb := Res.calls_sites loop0_sites hw c K.hc
    have hb2 := Res.calls_sites loop0_cur.1 hw c K.hc
    rw [hcf, bne_self_eq_false, Bool.false_or] at hb hb2
    have hlt : l + 1 < levelCount n := by
      obtain ⟨-, -, h, -⟩ := hq
      exact h
    have h0 : σI (.n 0) = gen ^ l := by
      obtain ⟨-, -, -, h, -⟩ := hq
      exact h
    unfold loopChainB at hb2
    split at hb2
    · rename_i a ha
      refine ⟨n, l, M, by omega, hlt, loop_level K hb hq (find% «pcs_level__L0_L5») hpl0 hJt, ?_,
        loop_link hr hI hIt hw hh hci hhdr hcf hlk⟩
      rw [K.words hJt (find% «pcs_level__L0_L5») level0_cur.2 ha, prodIs_sound hb2 K.atoms, h0,
          pow_zero, mul_one,
        ← pow_mul, Nat.mul_comm]
      exact hch l (by omega)
    · cases hb2
  · -- the final level, from `pcs_open`
    intro σ bufs kids hJt
    have hcf := K.callee hJt
    obtain rfl := K.caller hcf cf (find% «pcs_final») hnf
    obtain rfl : fnI = fn% «pcs_open» := Option.some.inj (hfI.symm.trans (find% «pcs_open»))
    obtain ⟨n, hsz, -⟩ := open_size hS hr hI hIt
    have hch := open_chain hr hI hIt hsz
    have hlv := SizeAt.levels hsz
    have hat := open_atoms K
    have hb := (open_site K).2.2
    rw [hcf, bne_self_eq_false, Bool.false_or] at hb
    have hs := Res.calls_sites hsites hw c K.hc
    simp only [openChainB, Bool.and_eq_true] at hs
    obtain ⟨-, hs3⟩ := hs
    rw [hcf, bne_self_eq_false, Bool.false_or] at hs3
    unfold openFinalB at hb
    split at hs3
    · rename_i a0 ha0
      split at hb
      · rename_i a y ha hy
        simp only [Bool.and_eq_true] at hb
        obtain ⟨hb1, hb2⟩ := hb
        obtain ⟨w, hw1, hw2⟩ := prodLoadIs_sound hb1 hat
        have hmid := loadHolds_unique hw1 (SizeAt.head hsz).1
        obtain ⟨w', hw1', hw2'⟩ := prodLoadIs_sound hs3 hat
        have hmid' := loadHolds_unique hw1' (SizeAt.head hsz).1
        obtain ⟨m, hm⟩ : ∃ m, levelCount n = m + 2 := ⟨levelCount n - 2, by omega⟩
        have hlast := hch (levelCount n - 1) (by omega)
        refine ⟨n, σI openStream, ⟨σI openShape, hsz, by omega, ?_⟩, ?_, ?_,
            open_link hr hI hIt hw hci hhdr⟩
        · rw [K.words hJt (find% «pcs_final») hpf ha, hw2, hmid, levelShapePtr, hm]
          simp only [Nat.add_sub_cancel, show m + 2 - 1 = m + 1 from rfl]
          ring
        · rw [K.words hJt (find% «pcs_final») hpy hy]
          exact loadHolds_unique (loadIs_sound hb2 hat) (SizeAt.head hsz).2
        · have e : σI openChain * (gen ^ (levelCount n - 2)) ^ pcsLv * gen ^ pcsLv =
              σI openChain * gen ^ (pcsLv * (levelCount n - 1)) := by
            have hk : (levelCount n - 2) * pcsLv + pcsLv = pcsLv * (levelCount n - 1) := by
              rw [show levelCount n - 1 = levelCount n - 2 + 1 by omega]
              ring
            rw [← pow_mul, mul_assoc, ← pow_add, hk]
          rw [K.words hJt (find% «pcs_final») final_cur.2 ha0, hw2', hmid', e]
          exact hlast
      · cases hb
    · cases hs3

/-- **The stream cursor at every honest instance**, given `pcs_shape`'s meaning. -/
theorem cursorQ_all (hS : ShapeSound) (hr : r.Ok) :
    ∀ J ∈ honestInsts coreProgram B2C.fs B2C.H r.hdr r.T, CursorQ r J := by
  refine insts_all hr (cursorQ_step hS hr) fun J hm ↦ ?_
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro σ bufs kids hJt <;> exact absurd (hm _ _ _ _ hJt) (by decide)

end

end LeanVM.Guest.EndExec
