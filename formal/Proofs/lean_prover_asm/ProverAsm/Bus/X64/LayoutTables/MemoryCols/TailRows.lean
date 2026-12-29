module

public import ProverAsm.Bus.X64.LayoutTables.Memory.TailDrop
import Elf.X64.Sym.Cfg.RtPost

/-!
# The tail of a `Flushes` method that calls another one

`tail_rows`: from a cut that holds the frame alone, the callee (`RowsPost`) appends the two rows to the `Flushes` and
takes the blocks `gone` of the forms moved in; `Tail` holds at the cut that it returns to, with the blocks `Br` that
the method allocated.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Memory

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier ProverAsm.Bus.X64.LayoutTables.Term ProverAsm.Bus.X64.LayoutTables.Recs
open ProverAsm.Statement.TranscriptTier (NotOwned)

set_option Elab.async false

@[expose] public section

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr F : Nat} {σ0 σ1 : RtState} {m0 d1 : MachineData} {R : Rw}
  {Br : List (BitVec 64 × Nat)}

/-- What the callee writes besides the runtime's memory and its stack: the `Flushes`, its buffers, the forms
moved in. -/
def RowsG (R : Rw) (p : BitVec 64) : Prop := InRange R.a 48 p ∨ InRegions (R.old ++ R.gone) p

theorem rowsG_mine (hO : R.Ok σ0 S m0) (hC : Ctx F S [] σ0 m0) {p : BitVec 64} (h : RowsG R p) : Mine [] σ0 S m0 p :=
  h.elim (fun h => (hO.self_byte hC h).1) fun h => (hO.blk_byte hC h).1

/-- **What the callee keeps**: the blocks that the function allocated, the frame. -/
theorem rows_keep (hO : R.Ok σ0 S m0) (hC : Ctx F S [] σ0 m0) (hSr : Sr + F ≤ S) (hrsp : rspOf d1 = frB F m0)
    (hk : KeptRel (rtRel σ0.own) m0.dmem d1.dmem) (hrt : RtOk rt σ0 m0 σ1 d1)
    (hnb : ∀ x ∈ Br, NewBlk σ0 m0 σ1 d1 x.1 x.2) {σ2 : RtState} {d2 : MachineData} {Gr : BitVec 64 → Prop}
    (hpost : RtPostGive rt Sr σ1 σ2 (RowsG R) Gr d1 d2) :
    Agree d1.dmem d2.dmem Br ∧ Same d1.dmem d2.dmem (frB F m0) (frB F m0) (F + 8) := by
  have keep : ∀ p, ¬σ1.own p → ¬scratch d1 Sr p → ¬RowsG R p → (d1.dmem.get? p).isSome →
      d2.dmem.get? p = d1.dmem.get? p := fun p h1 h2 h3 h4 => hpost.frame p fun h => by
    rcases h with h | h | h | h
    exacts [h1 h, h2 h, h3 h, by rw [Option.isNone_iff_eq_none.mp h] at h4; cases h4]
  refine ⟨fun p hp => ?_, fun j hj => ?_⟩
  · obtain ⟨hn, h1, h2, h3⟩ := newBlk_byte hC hnb hp
    exact keep p h1 (fun h => h2 (callee_out hC hSr hrsp h).2.2)
      (fun h => hn.elim (rowsG_mine hO hC h).2.1 (rowsG_mine hO hC h).not_unm) h3
  · have hfb := frame_byte hC hj
    exact keep _ (frame_not_own hC hrt (frame_in hC hj).1 (frame_in hC hj).2) (frame_scratch hC hSr hrsp hj)
      (fun h => (rowsG_mine hO hC h).2.2.1 (frame_stack hC (frame_in hC hj).1 (frame_in hC hj).2))
      (hk.getRt hfb.2.1 hfb.1)

/-- **The runtime after the callee**, for the state `Rw.X`. -/
theorem rows_rt (hk : KeptRel (rtRel σ0.own) m0.dmem d1.dmem) (hrt : RtOk rt σ0 m0 σ1 d1) {σ2 : RtState}
    {d2 : MachineData} (hpost : RtPostGive rt Sr σ1 σ2 (RowsG R) (InRegions (R.old ++ R.gone)) d1 d2)
    (hno : NotOwned σ2 [(R.a, 48)]) (hhk : HoleKept d1 d2) : RtOk rt (R.X σ0) m0 σ2 d2 := by
  refine ⟨hpost.rtAt, fun a h => ?_, hrt.hole.trans hhk, hpost.threads.1.trans hrt.threads.1,
    hpost.threads.2.trans hrt.threads.2⟩
  rcases hpost.owns a h with h' | h' | h' | h'
  · exact (hrt.own a h').imp_left .inl
  · exact (hk.isNoneRt h').imp_left .inl
  · exact absurd h (hno a ⟨_, List.mem_singleton_self _, h'⟩)
  · exact .inl (.inr h')

/-- **Where a block that the callee hands out comes from.** -/
theorem rows_src (hk : KeptRel (rtRel σ0.own) m0.dmem d1.dmem) (hrt : RtOk rt σ0 m0 σ1 d1) {σ2 : RtState}
    {d2 : MachineData} {Gd : BitVec 64 → Prop} {b : BitVec 64 × Nat} (hH : Handed Sr σ1 σ2 Gd d1 d2 b.1 b.2) :
    ∀ i < b.2, σ0.own (b.1 + BitVec.ofNat 64 i) ∨ Unm m0 (b.1 + BitVec.ofNat 64 i) ∨
      Gd (b.1 + BitVec.ofNat 64 i) := fun i hi => by
  rcases (hH.2.2 i hi).1 with h | h | h
  · exact (hrt.own _ h).imp_right .inl
  · exact (hk.isNoneRt h).imp_right .inl
  · exact .inr (.inr h)

/-- An old buffer's rows are as at the entry. -/
theorem rows_old (hO : R.Ok σ0 S m0) (hC : Ctx F S [] σ0 m0) (hkm : KeptMine σ0 S m0 d1) {b : Buf} {l : Nat}
    (hb : ∀ x ∈ b.block 24, x ∈ R.old) (hl : l ≤ b.cap) :
    NativeRustcX64.bytesOf d1.dmem b.ptr (24 * l) = NativeRustcX64.bytesOf m0.dmem b.ptr (24 * l) :=
  bytesOf_old hl fun i hi hl0 => hkm _ (hO.blk_byte hC ⟨(b.ptr, 24 * b.cap), List.mem_append_left _ (hb _ (by
    simp [Buf.block, show b.cap ≠ 0 by omega])), inRange_add hi⟩).1

/-- **The tail's facts after the callee.** -/
theorem rows_tail (hO : R.Ok σ0 S m0) (hC : Ctx F S [] σ0 m0) (hSr : Sr + F ≤ S) (hrsp : rspOf d1 = frB F m0)
    (hk : KeptRel (rtRel σ0.own) m0.dmem d1.dmem) (hrt : RtOk rt σ0 m0 σ1 d1)
    (hperm : σ1.live.Perm (Br ++ σ0.live)) (hnb : ∀ x ∈ Br, NewBlk σ0 m0 σ1 d1 x.1 x.2) (hkm : KeptMine σ0 S m0 d1)
    {X' : MachineData → Prop} (hX' : ∀ d2 : MachineData, Agree d1.dmem d2.dmem Br →
      Same d1.dmem d2.dmem (frB F m0) (frB F m0) (F + 8) → X' d2) {d2 : MachineData}
    (hq : RowsPost rt Sr σ1 R.a R.bP R.bL R.lP R.lL R.push R.pull R.gone d1 d2) :
    ∃ bP' bL' sP sL σ2, Tail rt σ0 m0 R bP' bL' sP sL Br X' σ2 d2 := by
  obtain ⟨σ2, bP', bL', sP, sL, hpost, hvP, hvL, hcP, hcL, hbP, hbL, hfP, hfL, -, hswap, hhP, hhL, hhF, -, hno, hdf,
    hhk⟩ := hq
  obtain ⟨hag, hfrm⟩ := rows_keep hO hC hSr hrsp hk hrt hnb hpost
  rw [rows_old hO hC hkm (fun x hx => List.mem_append_left _ hx) hO.hdrP.2.2.2.1] at hbP
  rw [rows_old hO hC hkm (fun x hx => List.mem_append_right _ hx) hO.hdrL.2.2.2.1] at hbL
  exact ⟨bP', bL', sP, sL, σ2,
    { rt := rows_rt hk hrt hpost hno hhk
      df := hdf
      hdrP := hvP
      hdrL := hvL
      capP := hcP
      capL := hcL
      oldP := hbP
      oldL := hbL
      rowP := hfP
      rowL := hfL
      live := by
        refine List.perm_iff_count.mpr fun a => ?_
        have h1 := (hswap.count a).1
        have h2 := hperm.count_eq a
        have h3 := hO.perm.count_eq a
        generalize (R.X σ0).live = L at h3 ⊢
        simp only [List.count_append] at h1 h2 h3 ⊢
        omega
      srcP := hhP.imp_right fun h x hx => rows_src hk hrt (h x hx)
      srcL := hhL.imp_right fun h x hx => rows_src hk hrt (h x hx)
      srcF := fun x hx => rows_src hk hrt (hhF x hx)
      srcB := fun x hx i hi => ((hnb x hx).2.2 i hi).1.imp_left .inl
      p := hX' _ hag hfrm }⟩

/-- **A method's call that appends the two rows**, from a cut `A` that holds the frame alone to `B`. -/
theorem tail_rows {l : Label} {Pc : MachineData → Prop} {Qc : MachineData → MachineData → Prop}
    (hspec : SpecOrStop (Kraken.label! l) Pc Qc) (hO : R.Ok σ0 S m0) (hC : Ctx F S [] σ0 m0) (hSr : Sr + F ≤ S)
    {A B : Cut2} (hAc : FrameCut F A) (hBc : FrameCut F B) {p : Nat} (hBp : B.rs.length ≤ p)
    {P0 : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 F (Out F [] σ0 S m0) (Hp σ0 m0) A P0 g st (rtRel σ0.own)) {Sy : SState} {st1 : MachineState}
    (hm : Match (A.envAt k g st.data) Sy st1.data) (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call l B.i))
    (hok : callOk2 [] [] [] A B p Sy [(0, 0, F)] [] [] = true)
    (hcv : (A.dirty ++ [(0, 0, F)] ++ []).all (covered [] (exOf [] []) A B) = true)
    (hrsp : rspOf st1.data = frB F m0) (hrt : RtOk rt σ0 m0 σ1 st1.data) (hperm : σ1.live.Perm (Br ++ σ0.live))
    (hnb : ∀ x ∈ Br, NewBlk σ0 m0 σ1 st1.data x.1 x.2) (hkm : KeptMine σ0 S m0 st1.data) (hpre : Pc st1.data)
    (hpost : ∀ d2, Qc st1.data d2 → RowsPost rt Sr σ1 R.a R.bP R.bL R.lP R.lL R.push R.pull R.gone st1.data d2)
    {X' : MachineData → Prop} (hX' : ∀ d2 : MachineData, Agree st1.data.dmem d2.dmem Br →
      Same st1.data.dmem d2.dmem (frB F m0) (frB F m0) (F + 8) → X' d2) :
    Eventually (step1 Host.exe) (fun st2 => AtStop st2 ∨
      ∃ g', AtTail k F S σ0 m0 R B (TailP rt σ0 m0 R Br X') g' st2) st1 := by
  have hP := hO.pre0 hC
  have hAx := at_tail hP hO hC hAc hA
  have hCx := hO.ctx hC
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hk : KeptRel (rtRel σ0.own) m0.dmem st1.data.dmem := hA.kept.trans hk1
  refine Eventually.mono (At2.callS (Stp := AtStop) hAx hm hpc hspec hpre rfl (σ := [])
    (res := []) (resM := []) (p := p) (lim := [(0, 0, F)]) (clim := []) (cp := []) (H' := Hp (R.X σ0) m0)
    (P' := TailP rt σ0 m0 R Br X') hok
    (Rc := fun a => σ1.own a ∨ scratch st1.data Sr a ∨ RowsG R a ∨ (st1.data.dmem.get? a).isNone) ?_)
    fun st2 h => h.elim (fun h => .inr ⟨_, h⟩) .inl
  intro st2 hq
  have hq := hpost _ hq
  obtain ⟨bP', bL', sP, sL, σ2, hT⟩ := rows_tail hO hC hSr hrsp hk hrt hperm hnb hkm hX' hq
  obtain ⟨σ', -, -, -, -, hrp, -⟩ := hq
  refine ⟨CallEff.of_rt_give hrp (hAx.kept.trans hk1) (fun a h => (hrt.own a h).imp_left .inl)
      (fun _ h => .inl (.inl h)) (fun a h => .inl (callee_out hCx hSr hrsp h).1) (fun a h => .inr h) (fun a h => ?_)
      (fun a h => ⟨.inr h, .inl (.inr h)⟩)
      (fun r b n hr i hi => hk1 _ (hA.wf.mapped r b n hr i hi)) (fun r b n hr i hi h => ?_),
    nofun, fresh2_none hBp, (by rw [hBc.al]; nofun), (by rw [hBc.bd]; nofun),
    (fun a h => h.elim (fun h => .inl (covered_all (ex := exOf [] []) (gC_gok _ _ _ _ _) hcv h))
      (fun h => .inr (.inl h))), bP', bL', sP, sL, σ2, hT⟩
  · rcases h with h | h
    · exact .inl (.inr (.inr ⟨_, List.mem_singleton_self _, h⟩))
    · exact .inl (.inl (.inr h))
  · rcases hAc.region hAx hO.slot hr with ⟨-, rfl, rfl⟩ | ⟨-, -, hmn⟩
    · rcases h with h | h | h
      exacts [frame_not_own hC hrt (frame_in hC hi).1 (frame_in hC hi).2 h, frame_scratch hC hSr hrsp hi h,
        (rowsG_mine hO hC h).2.2.1 (frame_stack hC (frame_in hC hi).1 (frame_in hC hi).2)]
    · obtain ⟨h1, h2, h3, h4⟩ := hmn i hi
      rcases h with h | h | h | h
      · exact (hrt.own _ h).elim (fun h => h2 (.inl h)) fun h => by
          unfold Unm at h; rw [Option.isNone_iff_eq_none.mp h] at h1; cases h1
      · exact h3 (callee_out hCx hSr hrsp h).2.2
      · exact h4 ⟨_, List.mem_singleton_self _, h⟩
      · exact h2 (.inr h)

end

end

end ProverAsm.Bus.X64.LayoutTables.Memory
