module

public import ProverAsm.Bus.X64.LayoutTables.Recs.Basic

/-!
# A frame's records: a call outside the runtime

A call whose contract writes only the frame's bytes `[o, o + len)` and the callee's scratch stack, keeps the
callee-saved registers and the direction flag (`cols`, `value_column`): the facts `Held` carry over, the records apart
from those bytes (`held_pure`); its results are ghosts of the cut it returns to (`res`, `resM`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.Recs

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier ProverAsm.Bus.X64.LayoutTables.Term
open ProverAsm.Bus.X64.LayoutTables.Tables (GRecs GAt GShape PadOk coveredP live_pairwise apart_ne safe_live Safe)

set_option Elab.async false

@[expose] public section

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr F N : Nat} {σ0 : RtState} {m0 : MachineData}

/-- **A call outside the runtime from a cut `A` to `B`**, the callee entered at the frame's base: its contract
(`Pc`, `Qc`) writes only the frame's `len` bytes at `o` and its scratch stack, keeps the callee-saved registers and
the direction flag. `B` keeps `A`'s first `p` regions; the records lie apart from the bytes written. -/
theorem held_pure {l : Label} {Pc : MachineData → Prop} {Qc : MachineData → MachineData → Prop}
    (hspec : Spec (Kraken.label! l) Pc Qc) (hC : Ctx F S [] σ0 m0) (hSr : Sr + F ≤ S) {A B : Cut2} {p : Nat}
    (hBl : B.rs.length ≤ p) (hBal : B.aliases = [])
    {P0 : (Nat → BitVec 64) → MachineData → Prop} {P : (Nat → BitVec 64) → Prop} {r : GRecs}
    {pad : List (BitVec 64 × Nat)} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 F (Out F [] σ0 S m0) (Hp σ0 m0) A P0 g st (rtRel σ0.own)) (hstd : RegsOk F N σ0 S m0 A g)
    {Sy : SState} {st1 : MachineState} (hm : Match (A.envAt k g st.data) Sy st1.data)
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call l B.i)) (hF : Held rt σ0 m0 F P r pad g st1.data)
    (hbl : ∀ s, GAt r st1.data.dmem (rspOf m0 - BitVec.ofNat 64 F) s → BlkIn N A g (pad ++ s.blocks r))
    {σs : List (Nat × Sym)} {res : List (Reg64 × Nat)} {resM : List (Nat × Nat × Nat)} {o len : Nat}
    (hol : o + len ≤ F + 8) {lim : List (Nat × Nat × Nat)}
    (hok : callOk2 σs res resM A B p Sy lim [(0, o, o + len)] [] = true)
    (hcv : (A.dirty ++ lim ++ [(0, o, o + len)]).all (coveredP σs (exOf res resM) A B N) = true)
    (hrsp : Sy.reg .rsp = some (.ptr 0 0))
    (hrec : ∀ q ∈ r.recs, q.1 + q.2 ≤ o ∨ o + len ≤ q.1) (hrec2 : RecsIn F r)
    (hbd : ∀ d2, ∀ q ∈ B.bounds,
      (q.1.eval (B.envAt k (gC σs res resM (A.envAt k g st.data) d2) d2)).toNat < q.2)
    (hPc : Pc st1.data)
    (hQc : ∀ d2, Qc st1.data d2 → Saved st1.data d2 ∧
      SameOutside st1.data.dmem d2.dmem
        (fun a => scratch st1.data Sr a ∨ InRange (rspOf m0 - BitVec.ofNat 64 F + BitVec.ofNat 64 o) len a) ∧
      d2.df = st1.data.df)
    {Q : (Nat → BitVec 64) → Prop} (hQ : ∀ d2, Qc st1.data d2 → Q (gC σs res resM (A.envAt k g st.data) d2)) :
    Eventually (step1 Host.exe)
      (fun st2 => ∃ g', At2 k m0 F (Out F [] σ0 S m0) (Hp σ0 m0) B (Held rt σ0 m0 F Q r pad) g' st2
          (rtRel σ0.own)) st1 := by
  obtain ⟨hdf, -, hpk, σ, s, hrt, hperm, hnb, hat⟩ := hF
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hk0 : KeptRel (rtRel σ0.own) m0.dmem st1.data.dmem := hA.kept.trans hk1
  have hrsp1 : rspOf st1.data = rspOf m0 - BitVec.ofNat 64 F := by
    rw [show rspOf st1.data = _ from hm.regs .rsp _ hrsp]
    exact (hstd.ptr 0).trans (BitVec.add_zero _)
  have hb0 := hstd.frame' (k := k) (d := st.data)
  obtain ⟨hS0, hS1⟩ := hC.stack
  have hfb0 : (rspOf m0 - BitVec.ofNat 64 F).toNat = (rspOf m0).toNat - F := rsp_sub (by have := hC.hS; omega)
  -- the written result's bytes: the frame's from `o`
  have hres : ∀ {a}, InRange (rspOf m0 - BitVec.ofNat 64 F + BitVec.ofNat 64 o) len a →
      ∃ j, o ≤ j ∧ j < o + len ∧ a = rspOf m0 - BitVec.ofNat 64 F + BitVec.ofNat 64 j := fun h =>
    frame_index hC hol h
  refine Eventually.mono (At2.call hA hm hpc hspec hPc rfl
    (σ := σs) (res := res) (resM := resM) (p := p) (lim := lim) (clim := [(0, o, o + len)])
    (cp := []) (Rc := fun a => scratch st1.data Sr a)
    (H' := Hp σ0 m0) (P' := Held rt σ0 m0 F Q r pad) hok ?_) fun st2 h => ⟨_, h⟩
  intro st2 hq
  obtain ⟨hsv, hso, hdf2⟩ := hQc st2.data hq
  set E0 := A.envAt k g st.data
  have hhk : HoleKept st1.data st2.data := holeKept_of_entry_rt hso hk0 fun a h => by
    rcases h with h | h
    · exact stack_ok hC (callee_out hC hSr hrsp1 h).2.2
    · obtain ⟨j, -, hj, rfl⟩ := hres h
      exact ⟨(frame_byte hC (by omega)).1, (frame_byte hC (by omega)).2.1⟩
  have hrt2 : RtOk rt σ0 m0 σ st2.data := Tables.RtOk.write hrt hso hsv.2 hhk fun a h => by
    rcases h with h | h
    · have hs := (callee_out hC hSr hrsp1 h).2.2
      refine ⟨fun ho => (hrt.2 a ho).elim (stack_ok hC hs).2 fun hu => ?_, fun l hl t ht he => ?_⟩
      · have := (stack_ok hC hs).1
        unfold Unm at hu
        rw [Option.isNone_iff_eq_none.mp hu] at this
        cases this
      · rw [he] at hs
        exact hC.got l hl t ht hs
    · obtain ⟨j, -, hj, rfl⟩ := hres h
      exact ⟨frame_not_own hC hrt (frame_in hC (by omega)).1 (frame_in hC (by omega)).2,
        (frame_byte hC (by omega)).2.2.2.2⟩
  have hag : Agree st1.data.dmem st2.data.dmem (pad ++ s.blocks r) := fun a ha => hso a fun h => by
    have hb := newBlk_byte hC hnb ha
    rcases h with h | h
    · exact hb.2.2.1 (callee_out hC hSr hrsp1 h).2.2
    · obtain ⟨j, -, hj, rfl⟩ := hres h
      exact frame_not_new hC hnb (by omega) ha
  have hat2 : GAt r st2.data.dmem (rspOf m0 - BitVec.ofNat 64 F) s :=
    hat.move (hag.mono fun x hx => List.mem_append_right _ hx) fun q hq i hi => hso _ fun h => by
      have hj' : q.1 + i < F + 8 := by have := hrec2 q hq; omega
      have ha : off (rspOf m0 - BitVec.ofNat 64 F) q.1 + BitVec.ofNat 64 i =
          rspOf m0 - BitVec.ofNat 64 F + BitVec.ofNat 64 (q.1 + i) := by
        rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
      rw [ha] at h
      rcases h with h | h
      · exact frame_scratch hC hSr hrsp1 hj' h
      · obtain ⟨j, h1, h2, he⟩ := hres h
        have := congrArg BitVec.toNat he
        rw [frame_toNat hC hj', frame_toNat hC (by omega)] at this
        rcases hrec q hq with h' | h' <;> omega
  have hcl : ∀ a, InRange (rspOf m0 - BitVec.ofNat 64 F + BitVec.ofNat 64 o) len a →
      InLim E0 [(0, o, o + len)] a := fun a h => by
    obtain ⟨j, h1, h2, rfl⟩ := hres h
    have ht := frame_toNat hC (j := j) (by omega)
    exact ⟨_, List.mem_singleton_self _, _, _, hb0, by simp only; rw [ht, hfb0]; omega,
      by simp only; rw [ht, hfb0]; omega⟩
  have hap : ∀ (r' : Nat) (b : BitVec 64) (n' : Nat), E0.regions[r']? = some (b, n') →
      ∀ i < n', ¬scratch st1.data Sr (b + BitVec.ofNat 64 i) := fun r' b n' hr i hi h => by
    have hs := (callee_out hC hSr hrsp1 h)
    rcases region_cases hstd (hbl s hat) hr hi with ⟨-, rfl, hj⟩ | hmn | hL
    · exact frame_scratch hC hSr hrsp1 hj h
    · exact hmn.2.2.1 hs.2.2
    · exact (newBlk_byte hC hnb hL).2.2.1 hs.2.2
  refine ⟨⟨hso.mono fun a h => h.elim (fun h => .inr (.inl h)) fun h => .inl (hcl a h),
      fun a h => .inl (callee_out hC hSr hrsp1 h).1, hap, Kept.toRel hsv.2, hsv.1⟩,
    (fun c hc => by cases hc), fresh2_none hBl, (by rw [hBal]; exact fun q hq => by cases hq), hbd st2.data,
    fun a h => h.elim (fun h => ?_) (fun h => .inr (.inl h)), hdf2.trans hdf, hQ st2.data hq, hpk, σ, s, hrt2, hperm,
    fun x hx => (hnb x hx).kept hsv.2, hat2⟩
  -- the frame grows: a range `B` keeps, or one of a dropped region (a block's byte)
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  have hcq := List.all_eq_true.mp hcv q hq
  simp only [coveredP, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hcq
  rcases hcq with ⟨hpq, hsz⟩ | hcq
  · have hb' : (A.regions g)[q.1]? = some (b, sz) := hb
    have hsz' : sz = (A.rs.getD q.1 (0, 0)).2 := by
      rw [Cut.regions_get] at hb'
      obtain ⟨x, hx, hxe⟩ := Option.map_eq_some_iff.mp hb'
      cases hxe
      simp [List.getD_eq_getElem?_getD, hx]
    obtain ⟨i, hi, rfl⟩ := addr_of_range (b := b) (a := a) (n := sz) (by omega) (by omega)
    exact .inr (.inl (newBlk_byte hC hnb ((hbl s hat q.1 (.inl hpq.1) b sz hb').2 i hi)).1)
  · exact .inl (covered_spec (gC_gok _ _ _ _ _) hcq ⟨q, List.mem_singleton_self _, b, sz, hb, h1, h2⟩)

end

end

end ProverAsm.Bus.X64.LayoutTables.Recs
