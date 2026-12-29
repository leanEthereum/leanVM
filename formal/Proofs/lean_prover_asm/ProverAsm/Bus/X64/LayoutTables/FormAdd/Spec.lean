module

public import ProverAsm.Bus.X64.LayoutTables.FormAdd.Key
public import ProverAsm.Heavy
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.LayoutTables.FormAdd.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Verifier.AddAdd

/-!
# `<Form as Add>::add` meets its contract

From `key` the key's buffer freed, or none (`key_step`), then back to `lp` (`fa_step`). A round of the loop
(`lp_round`: `dying_next`, then the return or the key) hands out an entry, so the entries left (`flen`) decrease
(`lp_loop`). `formAdd_spec`: the entry, `add_scaled`, the iterator, the loop.
-/

namespace ProverAsm.Bus.X64.LayoutTables.FormAdd

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier ProverAsm.Bus.X64.LayoutTables.Term
open ProverAsm.Bus.X64.LayoutOf.DyingNext (Front DyingNextSpec)
open ProverX64V3Clmul.Verifier.AddAdd

set_option Elab.async false

@[expose] public section

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {f g : FormRs} {tf tg : Option Node}
  {m0 : MachineData} {gh : Nat → BitVec 64} {st : MachineState}

/-- **The edge from `fa` to `lp`**, given `lp`'s facts. -/
theorem fa_next {P : (Nat → BitVec 64) → MachineData → Prop}
    (hA : At2 k m0 128 (OutA σ0 S tf tg m0) (HpA σ0 tf tg m0) fa P gh st (rtRel (σX σ0 (gone tf tg)).own)) {Sy : SState}
        {st1 : MachineState}
    (hm : Match (fa.envAt k gh st.data) Sy st1.data) (hpc : st1.pc = Host.addrOf (k + lp.i))
    (hok : edgeOk2 [] fa lp 1 Sy [] = true) (hcov : (fa.dirty ++ []).all (covered [] [] fa lp) = true)
    {fr : Front} {j : Nat} (hP : PLp rt S σ0 f g tf tg m0 fr j (gOf [] (fa.envAt k gh st.data)) st1.data) :
    At2 k m0 128 (OutA σ0 S tf tg m0) (HpA σ0 tf tg m0) lp (PLp rt S σ0 f g tf tg m0 fr j)
      (gOf [] (fa.envAt k gh st.data)) st1 (rtRel (σX σ0 (gone tf tg)).own) :=
  hA.next hm hpc hok (fresh2_none (by decide)) (fun q hq => by cases hq) (fun q hq => by cases hq)
    (fun a h => h.elim (fun h => .inl (covered_all (σ := []) (ex := []) (fun _ _ => rfl) hcov h)) .inr) hP

sym_walk wFa := run code (jumpTable code) cuts fa.i fa.S

/-- **From `fa`**: back to `lp`, the entry's key freed. -/
theorem fa_step (hp : Placed code k) (hS : 128 ≤ S) (hpre : FormAddPre rt S σ0 f g tf tg m0) {n : Node}
    {hh j : Nat} (hA : At2 k m0 128 (OutA σ0 S tf tg m0) (HpA σ0 tf tg m0) fa (PFa rt S σ0 f g tf tg m0 n hh j) gh st
        (rtRel (σX σ0 (gone tf tg)).own)) :
    Eventually (step1 Host.exe) (fun st' => ∃ gh', At2 k m0 128 (OutA σ0 S tf tg m0) (HpA σ0 tf tg m0) lp
      (PLp rt S σ0 f g tf tg m0 (.edge n hh (j + 1)) (j + 1)) gh' st' (rtRel (σX σ0 (gone tf tg)).own)) st := by
  obtain ⟨hdf, σ, L, hM, htg, hn, hj, hF1, hit, hL⟩ := hA.p
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wFa ⟨trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, _, hpc⟩ => ?_, trivial⟩
  obtain ⟨hs0, hM'⟩ := MemAt.leaf0 hpre hS hA hM hm (by decide +kernel)
  have hs' : Sit m0.dmem tg (.edge n hh (j + 1)) (j + 1) := .inr ⟨n, hh, htg, hn, .inr ⟨rfl, hF1, hj⟩⟩
  exact .done _ ⟨_, fa_next hA hm hpc (by decide +kernel) (by decide +kernel)
    ⟨(df_leaf hm).trans hdf, σ, L, hM', iter_congr hpre hs' hit (fun i _ => hs0 _) (fun p _ => hs0 p), hs',
      by rw [htg]; exact hL⟩⟩

sym_walk wKey := run code (jumpTable code) cuts key.i key.S

/-- **From `key`**: the key's buffer freed when it has one, then back to `lp`. -/
theorem key_step (hp : Placed code k) (hfree : FreeSpec rt Sr) (hS : formAddStack Sr ≤ S)
    (hpre : FormAddPre rt S σ0 f g tf tg m0) {n : Node} {hh j : Nat}
    (hA : At2 k m0 128 (OutA σ0 S tf tg m0) (HpA σ0 tf tg m0) key (PKey rt S σ0 f g tf tg m0 n hh j) gh st
        (rtRel (σX σ0 (gone tf tg)).own)) :
    Eventually (step1 Host.exe) (fun st' => ∃ gh', At2 k m0 128 (OutA σ0 S tf tg m0) (HpA σ0 tf tg m0) lp
      (PLp rt S σ0 f g tf tg m0 (.edge n hh (j + 1)) (j + 1)) gh' st' (rtRel (σX σ0 (gone tf tg)).own)) st := by
  have hS128 : 128 ≤ S := by unfold formAddStack at hS; omega
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wKey ⟨trivial, rfl, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hcd, hpc⟩ => ?_, fun st1 ⟨hm, hcd, hpc⟩ => ?_, trivial⟩
  · exact .done _ ⟨_, key_lp hpre hS128 hA hm hpc (by decide +kernel) (by decide +kernel) (by decide +kernel)
      hcd.1⟩
  · exact Eventually.bind (key_free hfree hS hpre hA hm hpc (by decide +kernel) (by decide +kernel) rfl rfl hcd.1)
      fun st2 hA2 => fa_step hp hS128 hpre hA2

/-- **A round of the loop**: the return, or back to `lp` with fewer entries left. -/
theorem lp_round (hp : Placed code k) (hdn : DyingNextSpec rt (Sr + 64)) (hfree : FreeSpec rt Sr)
    (hS : formAddStack Sr ≤ S) (hpre : FormAddPre rt S σ0 f g tf tg m0) {fr : Front} {j : Nat}
    (hA : At2 k m0 128 (OutA σ0 S tf tg m0) (HpA σ0 tf tg m0) lp (PLp rt S σ0 f g tf tg m0 fr j) gh st
        (rtRel (σX σ0 (gone tf tg)).own))
    (hk : ∀ n hh gh' st', flen (.edge n hh (j + 1)) < flen fr →
      At2 k m0 128 (OutA σ0 S tf tg m0) (HpA σ0 tf tg m0) lp
        (PLp rt S σ0 f g tf tg m0 (.edge n hh (j + 1)) (j + 1)) gh' st' (rtRel (σX σ0 (gone tf tg)).own) →
      Eventually (step1 Host.exe) (Done rt S σ0 f g tf tg m0) st') :
    Eventually (step1 Host.exe) (Done rt S σ0 f g tf tg m0) st := by
  have hS128 : 128 ≤ S := by unfold formAddStack at hS; omega
  refine Eventually.bind (lp_step hp hdn hS hpre hA) fun st ⟨gh, hA⟩ => ?_
  refine Eventually.bind (nx_step hp hS128 hpre hA) fun st h => ?_
  rcases h with h | ⟨n, hh, gh, hlt, hA⟩
  · exact .done _ h
  · exact Eventually.bind (key_step hp hfree hS hpre hA) fun st ⟨gh, hA⟩ => hk n hh gh st hlt hA

/-- **The loop** ends: by induction on the entries left. -/
theorem lp_loop (hp : Placed code k) (hdn : DyingNextSpec rt (Sr + 64)) (hfree : FreeSpec rt Sr)
    (hS : formAddStack Sr ≤ S) (hpre : FormAddPre rt S σ0 f g tf tg m0) (N : Nat) :
    ∀ (fr : Front) (j : Nat) (gh : Nat → BitVec 64) (st : MachineState), flen fr ≤ N →
      At2 k m0 128 (OutA σ0 S tf tg m0) (HpA σ0 tf tg m0) lp (PLp rt S σ0 f g tf tg m0 fr j) gh st
          (rtRel (σX σ0 (gone tf tg)).own) →
      Eventually (step1 Host.exe) (Done rt S σ0 f g tf tg m0) st := by
  induction N with
  | zero => exact fun fr j gh st hN hA => lp_round hp hdn hfree hS hpre hA fun _ _ _ _ hlt _ => by omega
  | succ N ih =>
    exact fun fr j gh st hN hA => lp_round hp hdn hfree hS hpre hA fun _ _ gh' st' hlt hA' =>
      ih _ _ gh' st' (by omega) hA'

end

section
variable [Host] {k : Nat} {rt : Runtime} {Sr : Nat}

/-- **`<Form as Add>::add` meets its contract**, with `add_scaled`'s, `dying_next`'s and `free`'s. -/
theorem formAdd_spec (hp : Placed code k) (has : AddScaledSpec rt Sr) (hdn : DyingNextSpec rt (Sr + 64))
    (hfree : FreeSpec rt Sr) : FormAddSpec rt Sr := by
  intro S σ0 f g tf tg hS m0 hpre
  have hS128 : 128 ≤ S := by unfold formAddStack at hS; omega
  have hl : Kraken.label! formAddLabel = Host.addrOf (k + 0) := hp.label (j := 0) rfl
  rw [hl, Nat.add_zero]
  refine Eventually.bind (entry_step hp has hS hpre) fun st h => ?_
  rcases h with ⟨gh, hA⟩ | h
  · exact Eventually.bind (post_step hp hS128 hpre hA) fun st ⟨fr, gh, hA⟩ =>
      lp_loop hp hdn hfree hS hpre _ fr 0 gh st le_rfl hA
  · exact .done _ (.inr h)

end

end

#guard_axioms formAdd_spec

end ProverAsm.Bus.X64.LayoutTables.FormAdd
