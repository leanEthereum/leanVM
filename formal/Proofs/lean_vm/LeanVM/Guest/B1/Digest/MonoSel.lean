/-
  LeanVM.Guest.B1.Digest.MonoSel

  `child_claim_list_mono`'s body as one straight run, what it places, calls, loads and pops, and the core values'
  words at a valuation of `mbRef`'s names.
-/

module

public import LeanVM.Guest.B1.Digest.MonoBody
public import LeanVM.Guest.B1.Digest.AnyBody
public import LeanVM.Guest.B1.Digest.MonoLast
import LeanVM.Guest.B1.Common.Find
import LeanVM.Core.Value.Bits
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«child_claim_list_mono__L»
import LeanVM.KernelRfl

/-!
# `child_claim_list_mono`'s body

As `child_claim_list_any`'s: one straight run (`mb_body`, `mb_walk`), the zero record and the walk's first slot and
entry, the big frames' loop, the groups' loop and the dispatch on `rest` calling the last claims (`dStmt mbPre`).
`mbσ`: the words of the values the run computes, at a valuation of `mbRef W`'s names.
-/

namespace LeanVM.Guest.B1.Digest

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Core.Memory LeanVM.Guest.Memory
open LeanVM.Guest.Ref
open LeanVM.Protocol.Verifier (gen)
open LeanVM.Guest.B1 (flEvs DispOk)

@[expose] public section

variable {nc : ℕ} {W : ListFns}

private theorem callsOkArms_map {C : CallRel} {rd : Reader} (f : ℕ → List (Cmd MbName)) :
    ∀ l : List ℕ, (∀ x ∈ l, Cmd.CallsOk C rd (f x)) → Cmd.CallsOkArms C rd (l.map f)
  | [], _ => trivial
  | x :: l, h => ⟨h x (by simp), callsOkArms_map f l fun y hy => h y (by simp [hy])⟩

/-- `mbRef`'s calls name their callees' relations. -/
theorem mb_callsOk (hW : W ∈ listFnsAll) (rd : Reader) : Cmd.CallsOk (coreProgram.Rel rd) rd (mbRef W).body := by
  show Cmd.CallsOk _ rd (zeroLoads (.v MbName.chain) ++ _)
  rw [Cmd.callsOk_append]
  exact ⟨Cmd.callsOk_of_noCalls _ (by decide +kernel), trivial, trivial, ⟨trivial, fun _ _ => Iff.rfl, trivial⟩,
    ⟨trivial, fun _ _ => Iff.rfl, trivial⟩,
    callsOkArms_map _ _ fun k hk => ⟨ml_iff hW rd k (List.mem_range.mp hk), trivial⟩, trivial, trivial, trivial⟩

/-- `child_claim_list_mono`'s core function at a compiled size. -/
noncomputable def mbFn (W : ListFns) : Fn := W.pick (fn% «child_claim_list_mono__L5») (fn% «child_claim_list_mono__L3»)

/-- Its link map at a compiled size. -/
noncomputable def mbMap (W : ListFns) : Map MbName := W.pick mbMap5 mbMap3

/-- **The core function is linked to `mbRef`**, at a compiled size. -/
theorem mb_linked (hW : W ∈ listFnsAll) : (mbMap W).checkC (mbFn W) (mbRef W) = true := by
  rcases W.eq_of_mem hW with rfl | rfl
  · exact mb_linked5
  · exact mb_linked3

/-- `child_claim_list_mono`'s statements before its `ret`. -/
noncomputable def mbPre (W : ListFns) : List Stmt := (mbFn W).body.dropLast

theorem mb_find (hW : W ∈ listFnsAll) : coreProgram.find? W.mono = some (mbFn W) := by
  rcases W.eq_of_mem hW with rfl | rfl
  · exact find% «child_claim_list_mono__L5»
  · exact find% «child_claim_list_mono__L3»

theorem mb_body (hW : W ∈ listFnsAll) : (mbFn W).body =
    (mbPre W) ++ [.ret [.n (valf% «child_claim_list_mono» "s11#0"), .n (valf% «child_claim_list_mono» "s11#0[1]")]] := by
  rcases W.eq_of_mem hW with rfl | rfl <;> kernel_rfl

theorem mb_not_loop (hW : W ∈ listFnsAll) : coreProgram.loop W.mono = false := by
  rcases W.eq_of_mem hW with rfl | rfl <;> decide +kernel

private theorem mb_shape (hW : W ∈ listFnsAll) : brFlatL (mbPre W) = true ∧ (mbPre W).all notIte = true ∧
    (mbPre W).all (dispOn (.n (valf% «child_claim_list_mono» "rest"))) = true := by
  rcases W.eq_of_mem hW with rfl | rfl <;> decide +kernel

/-- **The walk under `σ`**, `rest` a power of `g` below `17`. -/
theorem mb_walk (hW : W ∈ listFnsAll) (σ : Val) {r : ℕ} (hr : σ (.n (valf% «child_claim_list_mono» "rest")) = gen ^ r)
    (hr17 : r < 17) : walk σ (mbFn W).body =
    .ret ((mbPre W).flatMap (flEvs σ))
      [.n (valf% «child_claim_list_mono» "s11#0"), .n (valf% «child_claim_list_mono» "s11#0[1]")] := by
  obtain ⟨hb, h1, h2⟩ := mb_shape hW
  rw [mb_body hW, walk_selL_ret σ _ _ hb (by rw [selL_of_notIte σ _ h1]; exact dispOk_on hr hr17 h2),
    selL_of_notIte σ _ h1]

/-! ## What the run places, calls, loads and pops -/

theorem mbPre_parts (hW : W ∈ listFnsAll) : (mbPre W).all Core.Stmt.flat = true ∧ (mbPre W).filterMap Main.Stmt.addrS = [] ∧
    (mbPre W).filterMap Main.Stmt.allocSz =
      [(.n (valf% «child_claim_list_mono» "chain"), .inr (.n (valf% «child_claim_list_mono» "chain~8")))] ∧
    (mbPre W).all B1.noLoadIte = true ∧ (mbPre W).all flatND = true := by
  rcases W.eq_of_mem hW with rfl | rfl <;> decide +kernel

/-- **The run's loads**: the zero record's, then the walk's first slot and entry. -/
theorem mbPre_loads (hW : W ∈ listFnsAll) : (mbPre W).filterMap B1.Stmt.loadS =
    (List.range monoRec).map fun i => ((.n (valf% «child_claim_list_mono» "chain") : V), i) := by
  rcases W.eq_of_mem hW with rfl | rfl <;> decide +kernel

/-- **The run's skeleton**: the frames of the loops and the last claims. -/
theorem mbPre_pops (hW : W ∈ listFnsAll) : (mbPre W).filterMap popSD = [none, none, none] := by
  rcases W.eq_of_mem hW with rfl | rfl <;> decide +kernel

theorem mbPre_split (hW : W ∈ listFnsAll) : (mbPre W) = dPre (mbPre W) ++ dStmt (mbPre W) :: dPost (mbPre W) := by
  rcases W.eq_of_mem hW with rfl | rfl <;> kernel_rfl

theorem mbPre_noDisp (hW : W ∈ listFnsAll) : (dPre (mbPre W)).all notDisp = true ∧ (dPost (mbPre W)).all notDisp = true := by
  rcases W.eq_of_mem hW with rfl | rfl <;> decide +kernel

/-- The last claims' callees: `child_claim_list_mono_last__L{k}` at `k` in `W.monoLast`. -/
theorem mbPre_disp (hW : W ∈ listFnsAll) :
    dStmt (mbPre W) = .dispatch (.n (valf% «child_claim_list_mono» "rest")) W.monoLast
      [.n (valf% «child_claim_list_mono» "last"), .n (valf% «child_claim_list_mono» "region"),
        .n (valf% «child_claim_list_mono» "base"), .n (valf% «child_claim_list_mono» "limit_g")]
      [.n (valf% «child_claim_list_mono» "d0"), .n (valf% «child_claim_list_mono» "d1")] := by
  rcases W.eq_of_mem hW with rfl | rfl <;> kernel_rfl

theorem mbPre_calls (hW : W ∈ listFnsAll) : (dPre (mbPre W)).filterMap Main.Stmt.callS =
    [(some (.n (valf% «child_claim_list_mono» "s4#1")), W.monoLoop0,
        [.n (valf% «child_claim_list_mono» "s4#2"), .n (valf% «child_claim_list_mono» "bigs"),
          .n (valf% «child_claim_list_mono» "chain"), .n (valf% «child_claim_list_mono» "base")], []),
      (some (.n (valf% «child_claim_list_mono» "s6#1")), W.monoLoop1,
        [.n (valf% «child_claim_list_mono» "s6#2"), .n (valf% «child_claim_list_mono» "groups"),
          .n (valf% «child_claim_list_mono» "mid"), .n (valf% «child_claim_list_mono» "base")], [])] ∧
    (dPost (mbPre W)).filterMap Main.Stmt.callS = [] := by
  rcases W.eq_of_mem hW with rfl | rfl <;> decide +kernel

/-! ## The valuation of the names -/

/-- The chain buffer's size, `(bigs · groups · g)^MONO_REC` as the core IR computes it. -/
def monoSize (b g : E) : E :=
  let x := b * g * word 2 0
  x * x * x * (x * x * x) * x * (x * x * x * (x * x * x) * x) * x

/-- **The core values at a valuation of `mbRef`'s names**: their terms' words. -/
theorem mbσ (hW : W ∈ listFnsAll) (ρ : MbName → E) :
    (mbMap W).sig ρ (.n (valf% «child_claim_list_mono» "entries_ptr")) = ρ .e ∧
    (mbMap W).sig ρ (.n (valf% «child_claim_list_mono» "region")) = ρ .reg ∧
    (mbMap W).sig ρ (.n (valf% «child_claim_list_mono» "base")) = ρ .base ∧
    (mbMap W).sig ρ (.n (valf% «child_claim_list_mono» "limit_g")) = ρ .lim ∧
    (mbMap W).sig ρ (.n (valf% «child_claim_list_mono» "bigs")) = ρ .b ∧
    (mbMap W).sig ρ (.n (valf% «child_claim_list_mono» "groups")) = ρ .g ∧
    (mbMap W).sig ρ (.n (valf% «child_claim_list_mono» "rest")) = ρ .r ∧
    (mbMap W).sig ρ (.n (valf% «child_claim_list_mono» "chain")) = ρ .chain ∧
    (mbMap W).sig ρ (.n (valf% «child_claim_list_mono» "chain~8")) = monoSize (ρ .b) (ρ .g) ∧
    (mbMap W).sig ρ (.n (valf% «child_claim_list_mono» "mid")) = mbMid.eval ρ ∧
    (mbMap W).sig ρ (.n (valf% «child_claim_list_mono» "last")) = mbLast.eval ρ ∧
    (mbMap W).sig ρ (.n (valf% «child_claim_list_mono» "s4#1")) = word 1 0 + ρ .b ∧
    (mbMap W).sig ρ (.n (valf% «child_claim_list_mono» "s4#2")) = word 1 0 ∧
    (mbMap W).sig ρ (.n (valf% «child_claim_list_mono» "s6#1")) = word 1 0 + ρ .g ∧
    (mbMap W).sig ρ (.n (valf% «child_claim_list_mono» "s6#2")) = word 1 0 ∧
    (mbMap W).sig ρ (.n (valf% «child_claim_list_mono» "d0")) = ρ .d0 ∧
    (mbMap W).sig ρ (.n (valf% «child_claim_list_mono» "d1")) = ρ .d1 := by
  rcases W.eq_of_mem hW with rfl | rfl <;>
  exact ⟨by kernel_rfl, by kernel_rfl, by kernel_rfl, by kernel_rfl, by kernel_rfl, by kernel_rfl, by kernel_rfl,
    by kernel_rfl, by kernel_rfl, by kernel_rfl, by kernel_rfl, by kernel_rfl, by kernel_rfl, by kernel_rfl,
    by kernel_rfl, by kernel_rfl, by kernel_rfl⟩

end
end LeanVM.Guest.B1.Digest
