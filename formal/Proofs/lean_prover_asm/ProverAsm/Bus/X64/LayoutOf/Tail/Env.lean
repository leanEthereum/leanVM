module

public import ProverAsm.Bus.X64.LayoutOf.Tail.Borders
public import ProverAsm.Bus.X64.LayoutOf.Tail.Rebase
public import ProverAsm.Bus.X64.LayoutOf.Body.SegBEnd
import ProverAsm.Heavy

/-!
# `layout_of` from directive 305 on: its entry facts, and a change of the constants

- `Ctx.obj`: the result and the row counts are objects of the call;
- `TailEnv.toCs`: the state at a cut is the state at the same directive with other constants of the image. A part that
  reads constants starts and ends with it;
- `join305`: the state that the front leaves at 305 is the one that the cuts of `Tail` start from.
-/

namespace ProverAsm.Bus.X64.LayoutOf.Tail

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Contract.Bus.Callees ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutOf.Body (Blk blks Ctx AtB d305 bxF hbP hbQ Fw BlksAt inRegions_one inRegions_nil
  inRegions_append)
open ProverAsm.Bus.X64.LayoutOf.Fn

set_option linter.unusedSectionVars false

@[expose] public section

/-- **The framework's facts** from 305 on: those of the ghosts `g0` that the front left. -/
def FwK (rows : Vector Nat 6) (lb lm : Nat) (g0 g : Nat → BitVec 64) (d : DataMem) : Prop :=
  KG 40 g0 g ∧ Fw rows lb lm (hbP g0) (hbQ g0) g0 d

end

public section

variable [Host] {Stp : MachineState → Prop} {rt : Runtime} {S Sc k lb lm : Nat} {σ0 : RtState}
  {rows : Vector Nat 6} {m0 : MachineData} {bl : List Blk} {P : (Nat → BitVec 64) → DataMem → Prop}
  {g : Nat → BitVec 64} {st : MachineState}

/-- The two objects of the call. -/
theorem ctx_obj (C : Ctx rt S σ0 lb lm rows m0) : ObjOk (lz rt S σ0 m0) obT [1] := by
  obtain ⟨-, -, -, -, -, ⟨hr, hap⟩, -⟩ := C.pre.1
  obtain ⟨⟨hnw0, hoff⟩, ho, hg0⟩ := hr _ List.mem_cons_self
  obtain ⟨-, -, hg1⟩ := hr _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))
  obtain ⟨r1, r2, r3⟩ := C.ro_rows
  have src : ∀ {a}, (m0.dmem.get? a).isSome → ¬ ProverAsm.Bus.X64.LayoutOf.Body.Src σ0 m0 a →
      ¬ (lz rt S σ0 m0).Src a := fun h1 h2 ↦ by
    rintro (h | h | h)
    · exact h2 (.inl h)
    · exact h2 (.inr h)
    · exact inRegions_nil h
  refine ⟨fun b hb ↦ ?_, hap, fun r hr ↦ ?_⟩
  · rcases List.mem_cons.mp hb with rfl | hb
    · refine ⟨Nat.succ_pos 207, hnw0, fun a ha ↦ ?_⟩
      obtain ⟨h1, h2, h3⟩ := C.res_byte ha
      refine ⟨h1, src h1 h2, fun h ↦ ?_, h3⟩
      obtain ⟨s1, s2, s3, s4⟩ := C.stack
      have h1 := (ProverX64V3Clmul.Runtime.inRange_iff hnw0).mp ha
      rw [ProverX64V3Clmul.KeccakGkr.scratchRet_iff s1 s2] at h
      unfold Apart at hoff
      rw [ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le s1] at hoff
      simp only at h1 hoff
      omega
    · obtain rfl := List.mem_singleton.mp hb
      refine ⟨r1, r2, fun a ha ↦ ?_⟩
      obtain ⟨h1, h2, h3, -⟩ := r3 a ha
      exact ⟨h1, src h1 h2, h3, fun l hl j hj he ↦ hg1 l hl j hj (he ▸ ha)⟩
  · obtain rfl := List.mem_singleton.mp hr
    exact ⟨0, _, rfl, rfl, List.mem_singleton_self _⟩

/-- The two aligned slots, for all constants. -/
theorem bdA_ok (e : TailEnv Stp rt S Sc σ0 m0 k) {cs : List (Label × Nat)} {g : Nat → BitVec 64} {d : MachineData}
    (h : ((eT cs bdA).envAt 0 g d).base 0 = (lz rt S σ0 m0).base) :
    ∀ q ∈ bdA, (q.1.eval ((eT cs bdA).envAt 0 g d)).toNat < q.2 := by
  obtain ⟨h1, h2, h3⟩ := e.base_al
  have h4 := (rspOf m0).isLt
  intro q hq
  simp only [bdA, List.mem_cons, List.not_mem_nil, or_false] at hq
  have key : ∀ o, o % 16 = 8 → o ≤ 912 → (off (lz rt S σ0 m0).base o).toNat % 2 ^ 4 = 0 := fun o ho ho' ↦ by
    rw [show off (lz rt S σ0 m0).base o = (lz rt S σ0 m0).base + BitVec.ofNat 64 o from rfl,
      NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega)]
    omega
  rcases hq with rfl | rfl
  · exact align_ok (e := 4) h (by decide) (key 248 (by decide) (by decide))
  · exact align_ok (e := 4) h (by decide) (key 488 (by decide) (by decide))

theorem rebG_high {cs : List (Label × Nat)} (h : nlT cs ≤ 22) {z : Pm} {j : Nat} (hj : 40 ≤ j) : rebG z cs g j = g j :=
  ite_eq_right (by omega)

theorem weak {z : Pm} {nb : Nat} {wr : List Nat} {A : Cut2} {bA : (Nat → BitVec 64) → List Blk}
    {P' : (Nat → BitVec 64) → DataMem → Prop} (hA : AtO z k nb wr A bA P g st) (h : ∀ d, P g d → P' g d) :
    AtO z k nb wr A bA P' g st := by
  obtain ⟨hw, σ, H⟩ := hA.p
  exact ⟨hA.pc, hA.fixed, hA.wf, hA.m, hA.kept, hA.frame, hA.outer, hA.born, hw, σ, H.move .rfl H.opn
    fun d hd ↦ h d (H.box d hd)⟩

/-- **The same state with the constants `cs`** of the image: from a cut `A` with no open range to the cut at the same
directive that keeps the registers `regs` and the words `ws`. The ghosts from 40 on stay. -/
theorem TailEnv.toCs (e : TailEnv Stp rt S Sc σ0 m0 k) {nb : Nat} {cs : List (Label × Nat)} {A : Cut2} {ret : Nat}
    {bA : (Nat → BitVec 64) → List Blk} {regs : List (Reg64 × Sym)} {ws : List Write}
    (hA : AtO (lz rt S σ0 m0) k nb [1] A bA P g st) (h0 : blks nb A g = [])
    (hcs : ∀ q ∈ cs, 0 < q.2 ∧ (addrOf q.1, q.2) ∈ layoutImage.fixed) (hn : nlT cs ≤ 22)
    (hck : rebOk A cs bdA regs ws = true) :
    ∃ g', KG 40 g g' ∧ (∀ j, 90 ≤ j → g' j = g j) ∧ AtO (lz rt S σ0 m0) k (nbT cs) [1] (mkT cs bdA A.i ret [] regs
        [] ws)
      (fun _ ↦ bA g) (fun _ d ↦ P g d) g' st := by
  obtain ⟨-, σ, H⟩ := hA.p
  rw [h0] at H
  have hcst : CstOk (lz rt S σ0 m0) obT cs :=
    cstOk_image (I := layoutImage) (areas := [(reg m0 .rdi, 208), (reg m0 .rcx, 48)]) e.img hcs (fun _ h ↦ h)
      fun _ h ↦ (inRegions_nil h).elim
  exact ⟨rebG (lz rt S σ0 m0) cs g, fun j h1 _ ↦ rebG_high hn h1, fun j h1 ↦ rebG_high hn (by omega),
    rebase e.ok rfl e.obj rfl hcst (bdA_ok e (Env.base_eq (n := 920) rfl)) H hA.fixed hA.m hA.pc hck⟩

theorem fwK_keeps {g0 : Nat → BitVec 64} : Keeps 40 (bxF g0) (FwK rows lb lm g0) := fun g g' d d' hg hd ⟨h1, h2⟩ ↦ by
  have hs : ∀ {p : BitVec 64} {n : Nat} {bs : List ProverAsm.Model.Layout.Block} {hb : List Blk}, (p, n) ∈ bxF g0 →
      40 * bs.length ≤ n → (∀ b ∈ hb, b ∈ bxF g0) → BlksAt d p bs hb → BlksAt d' p bs hb := fun hm hn hb h ↦
    h.move (fun i hi ↦ hd _ ⟨_, hm, inRange_base (Nat.lt_of_lt_of_le hi hn)⟩) fun x ⟨b, hb', hx⟩ ↦ hd x ⟨b, hb b hb',
        hx⟩
  exact ⟨h1.trans hg, h2.taus, h2.cp, h2.cq, h2.ap, h2.aq,
    hs (n := 160) (by simp [bxF]) (by simp [ProverAsm.Model.Layout.frameworkPush]) (fun b hb ↦ by
      simp only [bxF, List.mem_append, hb, true_or]) h2.push,
    hs (n := 160) (by simp [bxF]) (by simp [ProverAsm.Model.Layout.frameworkPull]) (fun b hb ↦ by
      simp only [bxF, List.mem_append, hb, true_or, or_true]) h2.pull⟩

theorem rb305 : rebOk d305 [] bdA [] (kW ++ ppW (.var 43) (.var 44) (.lit 3) (.var 46) (.var 47) (.lit 3)) = true := by
  decide +kernel

/-- **From the front to `Tail`.** -/
theorem join305 (e : TailEnv Stp rt S Sc σ0 m0 k)
    (hA : AtB k 13 rt S σ0 m0 d305 bxF (fun g d ↦ Fw rows lb lm (hbP g) (hbQ g) g d) g st) :
    ∃ g', AtO (lz rt S σ0 m0) k (nbT []) [1] c305 (fun _ ↦ bxF g) (FwK rows lb lm g) g' st := by
  obtain ⟨σ, H⟩ := hA.p
  have hR := rebase (ret := 331) e.ok rfl e.obj rfl (cs := []) (fun _ h ↦ nomatch h)
    (bdA_ok e (Env.base_eq (n := 920) rfl)) (ProverAsm.Bus.X64.LayoutOf.Body.Held.toO H) hA.fixed hA.m hA.pc rb305
  exact ⟨_, weak hR fun d hd ↦ ⟨fun j h1 _ ↦ rebG_high (by decide) h1, hd⟩⟩

end

#guard_axioms join305
#guard_axioms fwK_keeps
#guard_axioms TailEnv.toCs

end ProverAsm.Bus.X64.LayoutOf.Tail
