module

public import ProverAsm.Bus.X64.LayoutOf.Tail.Callees
public import ProverAsm.Bus.X64.LayoutOf.DropForms.Spec
public import ProverAsm.Bus.X64.LayoutOf.Fn.Vec
public import ProverAsm.Contract.Prove.HoldAlloc
import ProverAsm.Heavy

/-!
# The drops of `tables()`' result: `free` and `drop_glue::<[Form]>` as callees

- `freeBlkTo`: `free` of a live block, in the form `CTo`;
- `formsTo`: `drop_glue::<[Form]>` on forms that are there, in the form `CTo`. `DropFormsPost` does not say that the
  hole stays unmapped. The proof of the drop holds for each runtime, so it also holds for the one that holds the hole
  (`Runtime.hold`), and this one says it;
- `CTo.perm`: a contract with the blocks given up in another order;
- `AtO.tailFree`: a tail call of `free`, with the frame popped.
-/

namespace ProverAsm.Bus.X64.LayoutOf.Tail

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.TranscriptTier (stackRegion)
open ProverAsm.Bus.X64.LayoutTables (DropFormsPre DropFormsPost DropFormsSpec dropFormsLabel FormAt formBlocks Node)
open ProverAsm.Bus.X64.LayoutOf.Body (Blk Eff blks SpecTo frame_split live_apart inRegions_append inRegions_one
  inRegions_nil leafWord)
open ProverAsm.Bus.X64.LayoutOf.Fn
open ProverAsm.Model.Layout.Verifier (FormRs)

set_option linter.unusedSectionVars false

@[expose] public section

/-- The check of a tail call: RSP at the return address, the callee-saved registers the caller's, no open range, and the
return address still there. -/
def tailCk (F nb : Nat) (wr : List Nat) (A : Cut2) (Sy : SState) (lim : List (Nat × Nat × Nat)) : Bool :=
  decide (Sy.reg .rsp = some (.ptr 0 (F : Int))) &&
    [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15].all (fun q ↦ decide (Sy.reg q = some (.var q.idx))) &&
    writesWithin Sy lim && rsOk F nb A && (A.dirty ++ lim).all (limOk F nb wr A) && decide (A.rs.length = nb) &&
    wordOk [] [] A.toCut A.toCut Sy ⟨0, F, 8, .var 16⟩

end

public section

variable [Host] {Stp : MachineState → Prop} {rt : Runtime} {S Sr : Nat}

/-- **A contract, its blocks in another order.** -/
theorem CTo.perm {l : Label} {objs wl : MachineData → List Blk} {gv gv' : List Blk} {Pre : RtState → MachineData → Prop}
    {Post : MachineData → List Blk → MachineData → Prop} (h : CTo Stp rt S l objs wl gv Pre Post) (hp : gv.Perm gv') :
    CTo Stp rt S l objs wl gv' Pre Post := by
  have hin : ∀ {a}, InRegions gv a ↔ InRegions gv' a := ProverAsm.Bus.X64.LayoutOf.Body.inRegions_perm hp
  intro σ m ⟨hc, hpre⟩
  refine (h σ m ⟨⟨hc.pre, hc.df, ?_, hc.rgs, hc.apart, fun a ha ↦ hc.off a (hin.mp ha)⟩, hpre⟩).mono fun st hs ↦
    hs.imp_left fun ⟨a1, a2, σ2, came, E, hq⟩ ↦ ⟨a1, a2, σ2, came, ⟨?_, E.saved, E.df, E.hole, ?_, ?_⟩, hq⟩
  · obtain ⟨r0, h0⟩ := hc.live
    exact ⟨r0, h0.trans (hp.symm.append_right _)⟩
  · exact E.frame.mono (fun _ h ↦ h) fun a h ↦ hin.mp h
  · obtain ⟨r, h1, h2⟩ := E.live
    exact ⟨r, h1.trans (hp.append_right _), h2⟩
  · exact fun b hb a ha ↦ (E.new b hb a ha).imp_right (Or.imp_right hin.mp)

/-- **`free` of the live block `b`.** -/
theorem freeBlkTo (hfree : FreeSpec rt S) (b : Blk) :
    CTo Stp rt S "free" (fun _ ↦ []) (fun _ ↦ []) [b] (fun _ m ↦ reg m .rdi = b.1) fun _ came _ ↦ came = [] := by
  intro σ m ⟨hc, hrdi⟩
  obtain ⟨r0, hl⟩ := hc.live
  have hb : b ∈ σ.live := hl.mem_iff.mpr List.mem_cons_self
  obtain ⟨hmap, hnw, hne, -, -, -⟩ := hc.pre.2.2.1.2.2 b hb
  refine (hfree σ b.2 m ⟨⟨hc.pre, .inr ⟨hrdi ▸ hb, hrdi ▸ hmap, hrdi ▸ hnw, fun i hi ↦ ?_⟩⟩, hc.df⟩).mono
    fun st ⟨a1, a2, ⟨σ2, h, hhole⟩, hdf⟩ ↦ .inl ⟨a1, a2, ?_⟩
  · rw [hrdi]
    exact (hc.off _ (inRegions_one.mpr (inRange_base hi))).1
  rw [hrdi] at h
  rcases h with ⟨h0, -⟩ | ⟨-, hpost, hlive⟩
  · exact absurd h0 hne
  refine ⟨σ2, [], ⟨?_, hpost.1.1, hdf, hhole, ⟨σ.live.erase b, List.perm_cons_erase hb, by rw [hlive]; exact .rfl⟩,
    fun _ h ↦ nomatch h⟩, rfl⟩
  exact frame_split hpost (fun q h ↦ .inr (inRegions_one.mpr h)) (fun q h ↦ inRegions_one.mpr h) fun q h ↦
    (inRegions_nil h).elim

/-- What `drop_glue::<[Form]>` and the loop of `drop_glue::<Vec<Form>>` ask, from the form `CallOk`. -/
theorem formsPre {σ : RtState} {m : MachineData} {fs : List FormRs} {ns : List (Option Node)}
    (hc : CallOk rt S σ [(reg m .rdi, 24 * fs.length)] (ns.flatMap formBlocks) m)
    (h1 : (reg m .rsi).toNat = fs.length) (h2 : ns.length = fs.length)
    (h3 : ∀ i (h : i < fs.length) (h' : i < ns.length), FormAt m.dmem (off (reg m .rdi) (24 * i)) fs[i] ns[i]) :
    DropFormsPre rt S σ fs ns m := by
  obtain ⟨hrt, hdf, ⟨r0, hl⟩, hrg, -, hoff⟩ := hc
  obtain ⟨hst, -, hla, -⟩ := id hrt
  obtain ⟨g1, g2, g3⟩ := hrg _ (List.mem_singleton_self _)
  have hbl : ∀ b ∈ ns.flatMap formBlocks, b ∈ σ.live := fun b hb ↦ hl.mem_iff.mpr (List.mem_append_left _ hb)
  have hpos : ∀ b ∈ ns.flatMap formBlocks, NoWrap b.1 b.2 ∧ 0 < b.2 := fun b hb ↦
    ⟨(hla.2.2 b (hbl b hb)).2.1, (hla.2.2 b (hbl b hb)).2.2.2.2.1⟩
  have hws : NoWrap (rspOf m - BitVec.ofNat 64 S) (S + 8) := by
    unfold NoWrap
    rw [ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le hst.1]
    have := hst.1
    have := hst.2.1
    omega
  refine ⟨hrt, hdf, h1, h2, h3, fun b hb ↦ ⟨hbl b hb, (hla.2.2 b (hbl b hb)).1, (hpos b hb).1⟩, fun q hq ho ↦
    (g3 q (inRegions_one.mp hq)).2.1 ho, fun r hr ↦ ?_, List.pairwise_cons.mpr ⟨fun r hr ↦ ?_,
      List.pairwise_cons.mpr ⟨fun r hr ↦ ?_, ?_⟩⟩⟩
  · rcases List.mem_cons.mp hr with rfl | hr
    · exact g2
    rcases List.mem_cons.mp hr with rfl | hr
    · exact hws
    · exact (hpos r hr).1
  · rcases List.mem_cons.mp hr with rfl | hr
    · exact apart_of_disjoint g2 hws g1 (Nat.succ_pos _) fun q h h' ↦ (g3 q h).2.2.1 h'
    · exact apart_of_disjoint g2 (hpos r hr).1 g1 (hpos r hr).2 fun q h h' ↦
        (hoff q ⟨r, hr, h'⟩).2 (inRegions_one.mpr h)
  · exact apart_of_disjoint hws (hpos r hr).1 (Nat.succ_pos _) (hpos r hr).2 fun q h h' ↦ (hoff q ⟨r, hr, h'⟩).1 h
  · exact (List.pairwise_append.mp ((hl.pairwise_iff fun h ↦ by unfold Apart at h ⊢; omega).mp hla.2.1)).1

/-- **`drop_glue::<[Form]>`** on the forms `fs`, at least one, with their trees `ns`. -/
theorem formsTo {k : Nat} (hp : Placed ProverX64V3Clmul.Verifier.LayoutFormForm2.code k) (hfree : FreeSpec rt Sr)
    (hSr : Sr + 80 ≤ S) (fs : List FormRs) (ns : List (Option Node)) :
    CTo Stp rt S dropFormsLabel (fun m ↦ [(reg m .rdi, 24 * fs.length)]) (fun _ ↦ []) (ns.flatMap formBlocks)
      (fun _ m ↦ (reg m .rsi).toNat = fs.length ∧ ns.length = fs.length ∧
        ∀ i (h : i < fs.length) (h' : i < ns.length), FormAt m.dmem (off (reg m .rdi) (24 * i)) fs[i] ns[i])
      fun _ came _ ↦ came = [] := by
  intro σ m ⟨hc, h1, h2, h3⟩
  let H : HoldSet := ⟨fun q ↦ InHole q ∧ (m.dmem.get? q).isNone, [], m.dmem, σ.tls, σ.thr⟩
  obtain ⟨-, hdf, -, -, -, hbl, hno, hdj⟩ := formsPre hc h1 h2 h3
  obtain ⟨hst, hinv, hla, hown, hgot, hgo⟩ := id hc.pre
  have hsome : ∀ {q}, (m.dmem.get? q).isSome → ¬ H.F q := fun h hq ↦ isNone_not_some hq.2 h
  have hH : HeldAt H S σ m := {
    same := fun _ _ ↦ rfl
    mapped := fun q hq hn ↦ absurd hq.1 hn
    hole := fun q hq _ ↦ hq.2
    own := fun q hq hn ↦ absurd hq.1 hn
    vis := fun b hb _ i hi ↦ hsome ((hla.2.2 b hb).1 i hi)
    hid := fun _ h ↦ nomatch h
    disj := hla.2.1
    threads := ⟨rfl, rfl⟩
    stack := fun q hq hs ↦ hsome (ProverX64V3Clmul.KeccakGkr.stackOk_mapped hst hs) hq
    got := fun l hl i hi ↦ hsome ((hgot.1 l hl).1.1 i hi) }
  have hpre : DropFormsPre (rt.hold H) S (σ.hold H) fs ns m :=
    ⟨hc.pre.hold hH, hdf, h1, h2, h3, fun b hb ↦ ⟨mem_hold.mpr ⟨(hbl b hb).1, fun h ↦ nomatch h⟩, (hbl b hb).2⟩,
      fun q hq ho ↦ ho.elim (hno q hq) (hsome ((hc.rgs _ (List.mem_singleton_self _)).2.2 q (inRegions_one.mp hq)).1),
      hdj⟩
  refine (DropForms.dropForms_spec hp hfree.hold hSr (σ.hold H) fs ns m hpre).mono
    fun st ⟨a1, a2, σ', hpost, hlive, hd, _⟩ ↦ .inl ⟨a1, a2, ?_⟩
  obtain ⟨r, rfl, hpost, hE⟩ := RtPostRel.unhold hpost hH
  have hlv : ∀ σ : RtState, (σ.hold H).live = σ.live := fun σ ↦ by simp [RtState.hold, H]
  rw [hlv, hlv] at hlive
  refine ⟨r, [], ⟨?_, hpost.1.1, hd, fun q hh hn ↦ hE.isNone (q := q) ⟨hh, hn⟩ hh, ⟨r.live, hlive, .rfl⟩,
    fun _ h ↦ nomatch h⟩, rfl⟩
  exact frame_split hpost (fun q h ↦ .inr h) (fun q h ↦ h) fun q h ↦ (inRegions_nil h).elim

variable {z : Pm} {k nb : Nat} {wr : List Nat} {A : Cut2} {bl : (Nat → BitVec 64) → List Blk}
  {P : (Nat → BitVec 64) → DataMem → Prop} {g : Nat → BitVec 64} {st st1 : MachineState} {Sy : SState}
  {lim : List (Nat × Nat × Nat)}

/-- **A tail call of `free`** on the block `b`, from the cut `A` with no open range: it returns for the function, which
has the blocks `rest` left. -/
theorem AtO.tailFree (C : z.Ok) (hA : AtO z k nb wr A bl P g st) (hm : Match (A.envAt k g st.data) Sy st1.data)
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.out "free")) (hfree : FreeSpec z.rt Sr)
    (hck : tailCk z.F nb wr A Sy lim = true) (hSr : Sr ≤ z.S) {b : Blk} {rest : List Blk}
    (hbl : (bl g).Perm (b :: rest)) (hrdi : reg st1.data .rdi = b.1) :
    Eventually (step1 Host.exe) (fun st2 ↦ st2.pc = retOf z.m0 ∧ rspOf st2.data = rspOf z.m0 + 8#64 ∧ ∃ σ2,
      Eff z.rt z.S z.σ0 σ2 (InRegions z.wl) z.gv rest z.m0 st2.data) st1 := by
  simp only [tailCk, Bool.and_eq_true, decide_eq_true_eq] at hck
  obtain ⟨⟨⟨⟨⟨⟨hsp, hcs⟩, hw⟩, hr⟩, hl⟩, hnb⟩, hwd⟩ := hck
  obtain ⟨-, hll⟩ := ProverAsm.Bus.X64.LayoutOf.Body.all_append_iff.mp hl
  obtain ⟨-, σ, H0⟩ := hA.p
  have H := hA.leaf C hr hll hw hm H0
  have hop : blks nb A g = [] := by
    refine List.drop_eq_nil_of_le ?_
    rw [← hnb]
    exact Nat.le_of_eq (List.length_map _)
  rw [hop] at H
  have hb0 := hA.reg0 hr
  have hrsp : rspOf st1.data = rspOf z.m0 := by
    rw [show rspOf st1.data = _ from hm.regs .rsp _ hsp]
    show (A.envAt k g st.data).base 0 + BitVec.ofInt 64 (z.F : Int) = _
    rw [Env.base_eq (env := A.envAt k g st.data) hb0, BitVec.ofInt_natCast]
    exact BitVec.sub_add_cancel _ _
  have hret : retOf st1.data = retOf z.m0 := by
    have h1 := leafWord (st := st) hm hwd hb0
    have h2 : off z.base z.F = rspOf z.m0 := BitVec.sub_add_cancel _ _
    rw [h2, ← hrsp] at h1
    have h3 := ProverAsm.Bus.X64.word_of_usizeAt h1
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at h3
    show Int64.ofBitVec (word st1.data.dmem (rspOf st1.data)) = Int64.ofBitVec (word z.m0.dmem (rspOf z.m0))
    rw [h3]
    exact congrArg _ hA.fixed.ret
  have hreg : ∀ r, calleeSaved r = true → st1.data.regs.get64 r = z.m0.regs.get64 r := fun r h ↦ by
    have := List.all_eq_true.mp hcs r (calleeSaved_mem h)
    rw [hm.regs r _ (of_decide_eq_true this)]
    exact hA.fixed.regs r
  -- the same call with an empty frame
  let y : Pm := { z with F := 0 }
  have Cy : y.Ok := ⟨C.pre, Nat.zero_le _, C.df, C.live, C.wl, C.gv⟩
  have Hy : HeldO y (bl g) [] (P g) σ st1.data := ⟨H.df, H.hole, H.frame, H.live, H.new, H.opn, H.box⟩
  have hby : rspOf st1.data = y.base := hrsp.trans (BitVec.sub_zero _).symm
  have hco : CallOk z.rt Sr σ [] [b] st1.data := Hy.callOk (gv := [b]) Cy hby hSr hbl (fun _ h ↦ nomatch h) .nil
  have hcl := freeBlkTo (Stp := fun _ ↦ False) hfree b σ st1.data ⟨hco, hrdi⟩
  rw [← show st1.pc = Kraken.label! "free" from hpc] at hcl
  refine Eventually.mono hcl fun st2 h ↦ ?_
  obtain ⟨a1, a2, σ2, came, E, rfl⟩ := h.resolve_right id
  have H2 := Hy.call (bl' := rest) (P' := fun _ ↦ True) Cy hby hSr E (fun a h ↦ (inRegions_nil h).elim) hbl .rfl
    (fun a h ↦ (inRegions_nil h).elim) fun _ _ _ ↦ trivial
  exact ⟨a1.trans hret, by rw [a2, hrsp], σ2, H2.eff Cy fun r h ↦ (E.saved r h).trans (hreg r h)⟩

end

#guard_axioms CTo.perm
#guard_axioms freeBlkTo
#guard_axioms formsPre
#guard_axioms formsTo
#guard_axioms AtO.tailFree

end ProverAsm.Bus.X64.LayoutOf.Tail
