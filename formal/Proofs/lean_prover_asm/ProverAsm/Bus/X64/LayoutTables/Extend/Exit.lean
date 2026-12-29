module

public import ProverAsm.Bus.X64.LayoutTables.Extend.Loop
public import ProverAsm.Heavy
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.LayoutTables.Extend.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Verifier.LayoutFormSpecExtend

/-!
# `spec_extend`: the return

At `done` (`done_step`): the length `l + n` written to the `Vec`, then `ret`: `SpecExtendPost`. The buffer and the
clones' blocks were handed out of the runtime's memory, unmapped memory or the old buffer (`handed_x`); memory
changed only in the `Vec`, the old buffer, the runtime's memory, the stack and what was unmapped (`exit_frame`).
Then the theorem, `spec_extend_spec`, with `do_reserve_and_handle`'s and `clone_subtree`'s contracts.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Extend

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier ProverAsm.Bus.X64.LayoutTables.Term
open ProverX64V3Clmul.Verifier.LayoutFormSpecExtend

set_option Elab.async false

@[expose] public section

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr H : Nat} {σ0 : RtState} {b : Buf} {l : Nat} {fs : List FormRs}
  {ts : List (Option Node)} {hs : List Nat} {m0 : MachineData} {g : Nat → BitVec 64} {st : MachineState}

/-- **A block handed out during the call**, as `SpecExtendPost` has it: out of the runtime's memory, unmapped
memory or the old buffer. -/
theorem handed_x (hC : Ctx 96 S [] (σX σ0 b) m0) {σ : RtState} {d m' : MachineData} {p : BitVec 64} {n : Nat}
    (h : NewBlk (σX σ0 b) m0 σ d p n) (hk : Kept d.dmem m'.dmem) :
    Handed S σ0 σ (InRegions (b.block 24)) m0 m' p n :=
  ⟨fun i hi => hk _ (h.1 i hi), h.2.1, fun i hi => ⟨by
    rcases (h.2.2 i hi).1 with (ho | ho) | hu
    · exact .inl ho
    · exact .inr (.inr ho)
    · exact .inr (.inl hu), (h.2.2 i hi).2, newBlk_not_stack hC h hi⟩⟩

omit [Host] in
/-- **The clones' height words**: a nonempty form's clone has its source's word at offset 8. -/
theorem hts_post {d : DataMem} {p : BitVec 64} {ts' : List (Option Node)} (hsl : FormSliceAt d p fs ts')
    (hth : TreeHts m0 ts') :
    ∀ i (h : i < fs.length), fs[i].terms ≠ [] → ∃ v, UsizeAt m0.dmem (off (reg m0 .rsi) (24 * i + 8)) v ∧
      UsizeAt d (off p (24 * i + 8)) v := by
  intro i hi hne
  have hi' : i < ts'.length := by rw [hsl.1]; exact hi
  have hf := hsl.2 i hi hi'
  cases ht : ts'[i] with
  | none =>
    rw [ht] at hf
    exact absurd hf.2.2 hne
  | some n =>
    rw [ht] at hf
    obtain ⟨hh, -, h8, -, hnode, -⟩ := hf
    refine ⟨hh, hth i hi' n ht _ _ _ hnode, ?_⟩
    rw [off, off, BitVec.add_assoc, ← BitVec.ofNat_add] at h8
    rw [off]
    exact h8

sym_walk wDone := run code (jumpTable code) cuts done.i done.S

/-- **The return** from `done`: `SpecExtendPost`. -/
theorem done_step (hp : Placed code k) (h : SpecExtendPre rt S H σ0 b l fs ts hs m0)
    (hC : Ctx 96 S [] (σX σ0 b) m0)
    (hA : At2 k m0 96 (Out 96 [] (σX σ0 b) S m0) (Hp (σX σ0 b) m0) done (DoneP rt σ0 b l fs m0) g st
        (rtRel (σX σ0 b).own)) :
    Eventually (step1 Host.exe) (fun st' => st'.pc = retOf m0 ∧ rspOf st'.data = rspOf m0 + 8#64 ∧
      SpecExtendPost rt S σ0 b l fs m0 st'.data) st := by
  have hc : Std done = true := by decide
  have hstd := std_cut h hA hc nofun
  obtain ⟨-, h5, -, -⟩ := base0 hA
  obtain ⟨hdf, h33, b', ts', ⟨σ, hrt, hv, hroom, hsz, hby, hsw, hnb, hpw, hno⟩, hsl, hth⟩ := hA.p
  obtain ⟨hnwV, -, -, -⟩ := pre_rs h (r := (reg m0 .rdi, 24)) (List.mem_cons_self ..)
  have hnwV' : (reg m0 .rdi).toNat + 24 ≤ 2 ^ 64 := hnwV
  have hga : GotApart (reg m0 .rdi) 24 := h.2.2.2.2.2.2.2.2.2.2.2.1
  have hb1 : (done.envAt k g st.data).regions[1]? = some (reg m0 .rdi, 24) := by
    show some (g 5, 24) = _
    rw [h5]
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wDone ⟨trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, _, hpc⟩ => ?_, trivial⟩
  have hok : exitOk 96 done.toCut wDone.S0 (.var 16) [(1, 16, 24)] = true := by decide +kernel
  obtain ⟨e1, e2, e3, e4⟩ := hA.exit hm hpc hok
  have hw := exitOk_within hok
  have hk : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
  -- the leaf writes the `Vec`'s length only
  have hlimV : ∀ a, InLim (done.envAt k g st.data) [(1, 16, 24)] a → InRange (reg m0 .rdi) 24 a := by
    rintro a ⟨q, hq, bb, sz, hb, h1, h2⟩
    simp only [List.mem_singleton] at hq
    subst hq
    rw [hb1, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    rw [inRange_iff hnwV']
    simp only at h1 h2
    omega
  have hso : SameOutside st.data.dmem st'.data.dmem (InRange (reg m0 .rdi) 24) :=
    (hm.sameOutside_within hA.wf hw).mono hlimV
  have hrt' : RtOk rt (σX σ0 b) m0 σ st'.data :=
    hrt.frame hso hk (holeKept_of_match hm hA.wf rfl) (fun a ha => hno a ⟨_, List.mem_singleton_self _, ha⟩)
      fun lb hl t ht ha => hga lb hl t ht ha
  -- a block of the heap: off the `Vec`
  have hoff : ∀ x ∈ b'.block 24 ++ ts'.flatMap formBlocks, ∀ i < x.2,
      ¬InRange (reg m0 .rdi) 24 (x.1 + BitVec.ofNat 64 i) := fun x hx i hi hin => by
    rw [inRange_iff hnwV'] at hin
    obtain ⟨j, hj, he⟩ := addr_of_range hin.1 hin.2
    rw [he] at hin
    exact not_mine_of_new ((hnb x hx).2.2 i hi).1 (by rw [he]; exact ⟨(vec_mine h hj).1, (vec_mine h hj).2.1⟩)
  have hbuf : ∀ j < 24 * b'.cap, st'.data.dmem.get? (b'.ptr + BitVec.ofNat 64 j) =
      st.data.dmem.get? (b'.ptr + BitVec.ofNat 64 j) := fun j hj =>
    hso _ (hoff _ (List.mem_append_left _ (buf_block_mem (b := b') (by omega))) j hj)
  have hl := hv.2.2.2.1
  -- the `Vec`: its capacity and pointer kept, the length `l + n`
  have hsame16 := untouched_same hm hb1 (o := 0) (n := 16) (by omega) (by decide +kernel)
  rw [BitVec.add_zero] at hsame16
  have hlen : UsizeAt st'.data.dmem (reg m0 .rdi + BitVec.ofNat 64 16) (l + fs.length) := by
    have := usize_leaf hm hb1 (off := 16) (by omega) (wrote_spec (v := .var 33) (by decide +kernel))
    rwa [show (Sym.var 33).eval (done.envAt k g st.data) = g 33 from rfl, h33, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega)] at this
  have hv' : VecHdrAt st'.data.dmem (reg m0 .rdi) b' (l + fs.length) :=
    ⟨UsizeAt.move hv.1 (hsame16.head (by omega)), UsizeAt.move hv.2.1 (hsame16.sub (k := 8) (by omega)),
      hlen, hroom, hv.2.2.2.2.1, hv.2.2.2.2.2.1, hv.2.2.2.2.2.2⟩
  -- the frame
  have hframe := exit_frame hC hA hstd (R := InRange (reg m0 .rdi) 24) (fun i hi bb n hb j hj => by
      simp only [List.mem_singleton] at hi
      subst hi
      rw [region_get hc (by decide)] at hb
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some, Option.some.injEq,
        Prod.mk.injEq, (base0 hA).2.1] at hb
      obtain ⟨rfl, rfl⟩ := hb
      exact inRange_add hj) (lim := [(1, 16, 24)]) (by decide +kernel) e4
  -- the clones, as at `done`
  have hsl' : FormSliceAt st'.data.dmem (off b'.ptr (24 * l)) fs ts' := by
    refine ⟨hsl.1, fun i hi hi' => (hsl.2 i hi hi').move (fun j hj => ?_) fun p hp => ?_⟩
    · rw [off, off, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
      exact hbuf _ (by omega)
    · obtain ⟨x, hx, u, hu, rfl⟩ := InRegions.cases hp
      exact hso _ (hoff x (List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, List.getElem_mem hi', hx⟩)) u hu)
  refine .done _ ⟨e1, e2, σ, b', ts',
      ⟨rtPostFree_saved (σ := σ0) (G := InRegions (b.block 24)) e3 fun _ h => h, hrt'.1.1, hrt'.1.2.1,
          hframe.mono fun a ha => ?_, fun a ho => ?_,
      hrt'.1.2.2, hrt'.threads⟩, hv', hsz, BytesAt.move hby fun i hi => ?_, hsl', hts_post hsl' hth, fun x hx => ?_,
          hsw,
    .inr fun x hx => handed_x hC (hnb x (List.mem_append_left _ hx)) hk,
    fun x hx => handed_x hC (hnb x (List.mem_append_right _ hx)) hk, hpw, hno, (df_leaf hm).trans hdf, hrt'.hole⟩
  · rcases ha with (ha | ha) | ha | ha | ha | ha
    · exact .inl ha
    · exact .inr (.inr (.inl (.inr ha)))
    · exact .inr (.inl ha)
    · exact .inr (.inr (.inl (.inl ha)))
    · exact absurd ha not_inRegions_nil
    · exact .inr (.inr (.inr ha))
  · rcases hrt'.2 a ho with (h1 | h1) | h1
    · exact .inl h1
    · exact .inr (.inr (.inr h1))
    · exact .inr (.inl h1)
  · have hi' : i < 24 * l := by simpa [NativeRustcX64.bytesOf] using hi
    exact hbuf i (by omega)
  · obtain ⟨rest, -, hP⟩ := hsw
    exact ⟨hP.mem_iff.mpr (List.mem_append_left _ (List.mem_append_left _ hx)),
      fun i hi => hk _ ((hnb x (List.mem_append_left _ hx)).1 i hi), (hnb x (List.mem_append_left _ hx)).2.1⟩

/-- **`spec_extend` meets its contract**, with `do_reserve_and_handle`'s (for 24-byte elements) and
`clone_subtree`'s contracts for `Sr` bytes of stack. -/
theorem spec_extend_spec (hp : Placed code k) (hres : VerifierReserveSpec rt Sr 24)
    (hcl : Clone.CloneSubtreeSpec rt Sr) : SpecExtendSpec rt Sr := by
  intro S H σ0 b l fs ts hs hS m0 h
  have hSr : Sr + 96 ≤ S := by unfold specExtendStack at hS; omega
  have hC := ctx h (by omega)
  have hl : Kraken.label! specExtendLabel = Host.addrOf (k + 0) := hp.label (j := 0) rfl
  rw [hl, Nat.add_zero]
  have hdone : ∀ g st, At2 k m0 96 (Out 96 [] (σX σ0 b) S m0) (Hp (σX σ0 b) m0) done (DoneP rt σ0 b l fs m0) g st
      (rtRel (σX σ0 b).own) →
      Eventually (step1 Host.exe) (fun st' => (st'.pc = retOf m0 ∧ rspOf st'.data = rspOf m0 + 8#64 ∧
        SpecExtendPost rt S σ0 b l fs m0 st'.data) ∨ AtStop st') st := fun g st hA =>
    Eventually.mono (done_step hp h hC hA) fun _ h => .inl h
  have hhead : ∀ g st, At2 k m0 96 (Out 96 [] (σX σ0 b) S m0) (Hp (σX σ0 b) m0) head (LoopP rt σ0 b l fs m0 0) g st
      (rtRel (σX σ0 b).own) →
      Eventually (step1 Host.exe) (fun st' => (st'.pc = retOf m0 ∧ rspOf st'.data = rspOf m0 + 8#64 ∧
        SpecExtendPost rt S σ0 b l fs m0 st'.data) ∨ AtStop st') st := fun g st hA =>
    Eventually.bind (loop hp hcl hS h hC _ 0 g st rfl hA) fun st h1 =>
      h1.elim (fun h1 => .done _ (.inr h1)) fun ⟨g, hA⟩ => hdone g st hA
  refine Eventually.bind (entry_step hp hres hSr h hC) fun st h1 => ?_
  rcases h1 with h1 | ⟨g, hA⟩ | ⟨g, hA⟩ | ⟨g, hA⟩
  · exact .done _ (.inr h1)
  · refine Eventually.bind (res_step hp h hC hA) fun st h1 => ?_
    rcases h1 with ⟨g, hA⟩ | ⟨g, hA⟩
    · exact hhead g st hA
    · exact hdone g st hA
  · exact hhead g st hA
  · exact hdone g st hA

end

#guard_axioms spec_extend_spec

end

end ProverAsm.Bus.X64.LayoutTables.Extend
