module

public import ProverAsm.Bus.X64.LayoutOf.Tail.Rebase
public import ProverAsm.Bus.X64.LayoutOf.Tail.Callees
public import ProverAsm.Bus.X64.LayoutOf.Body.Calls
public import ProverAsm.Contract.Prove.TablesImage
import ProverAsm.Heavy

/-!
# `layout_of` from directive 305 on: its calls

- `freeTo`, `tabTo`: `free` and `tables()` in the form `CTo`;
- `AtO.callK`: a call whose callee writes only the frame or the result; the blocks that stay have the same bytes;
- `AtO.reword`: other known words at a cut;
- `slot_lim`, `slot_mine`: a slot of the frame.
-/

namespace ProverAsm.Bus.X64.LayoutOf.Tail

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutOf.Body (Blk Eff blks SpecTo Spec.to frame_split inRegions_one inRegions_nil
  inRegions_append inRegions_perm live_apart)
open ProverAsm.Bus.X64.LayoutOf.Fn
open ProverAsm.Bus.X64.LayoutTables (SwapLive TablesAt TablesShape tablesLabel)
open ProverAsm.Model.Layout.Verifier (tablesRs)
open ProverX64V3Clmul.KeccakGkr (not_isNone_of_isSome)

set_option linter.unusedSectionVars false

public section

variable [Host] {Stp : MachineState → Prop} {rt : Runtime} {S Sc k nb : Nat} {σ : RtState}

/-- **`free`.** -/
theorem freeTo (h : FreeSpec rt S) (p : BitVec 64) (n : Nat) :
    CTo Stp rt S "free" (fun _ ↦ []) (fun _ ↦ []) [(p, n)] (fun _ m ↦ reg m .rdi = p) fun _ came _ ↦ came = [] := by
  intro σ m ⟨hc, hp⟩
  obtain ⟨r0, hl⟩ := hc.live
  have hm : (p, n) ∈ σ.live := hl.mem_iff.mpr (List.mem_append_left _ (List.mem_singleton_self _))
  obtain ⟨h1, h2, h3, -⟩ := hc.pre.2.2.1.2.2 _ hm
  refine (h σ n m ⟨⟨hc.pre, .inr ?_⟩, hc.df⟩).mono fun st ⟨e1, e2, ⟨σ2, hp2, hh⟩, hdf⟩ ↦ .inl ⟨e1, e2, σ2, [], ?_, rfl⟩
  · simp only [hp]
    exact ⟨hm, h1, h2, fun i hi hs ↦ (hc.off _ (inRegions_one.mpr (inRange_base hi))).1 hs⟩
  · simp only [hp] at hp2
    rcases hp2 with ⟨h0, -⟩ | ⟨-, hr, hlv⟩
    · exact absurd h0 h3
    · refine ⟨frame_split hr (fun q hq ↦ .inr (inRegions_one.mpr hq)) (fun q hq ↦ inRegions_one.mpr hq)
        fun q hq ↦ (inRegions_nil hq).elim, hr.1.1, hdf, hh, ⟨σ.live.erase (p, n), List.perm_cons_erase hm, ?_⟩,
        fun _ hb ↦ nomatch hb⟩
      rw [hlv]
      exact .rfl

/-- **`tables()`**, its result in new blocks. -/
theorem tabTo (h : TablesImageSpec rt S) (hst : ∀ st, AtStop st → Stp st) :
    CTo Stp rt S tablesLabel (fun m ↦ objAt m [(.rdi, 24)]) (fun m ↦ [(reg m .rdi, 24)]) []
      (fun σ m ↦ (rspOf m).toNat % 16 = 8 ∧ ImageRead layoutImage σ S [(reg m .rdi, 24)] m ∧
        ImageRead formatImage σ S [(reg m .rdi, 24)] m)
      fun m came m' ↦ ∃ s, came = s.blocks ∧ TablesAt m'.dmem (reg m .rdi) tablesRs s := by
  intro σ m ⟨hc, hal, hI, hF⟩
  obtain ⟨-, hw, hr⟩ := hc.rgs (reg m .rdi, 24) (List.mem_singleton_self _)
  simp only at hw hr
  have hreg : Regions σ m S [(reg m .rdi, 24)] := by
    refine ⟨fun a ha ↦ ?_, List.pairwise_singleton _ _⟩
    rw [List.mem_singleton] at ha
    subst ha
    obtain ⟨s1, s2, -⟩ := hc.pre.1
    refine ⟨⟨hw, ?_⟩, fun i hi ↦ (hr _ (inRange_base hi)).2.1, fun l hl i hi hx ↦ (hr _ hx).2.2.2 l hl i hi rfl⟩
    refine apart_of_disjoint hw ?_ (Nat.succ_pos 23) (Nat.succ_pos _) fun q hq ↦ (hr q hq).2.2.1
    unfold NoWrap
    rw [ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le s1]
    omega
  refine (h σ m ⟨tablesPre_of_image hc.pre hal (fun i hi ↦ (hr _ (inRange_base hi)).1) hreg hc.df hI, hI, hF⟩).mono
    fun st hs ↦ hs.imp ?_ (hst st)
  rintro ⟨e1, e2, σ2, s, hp, hng, ht, ⟨hn, -, hl⟩, hdf, hh⟩
  refine ⟨e1, e2, σ2, s.blocks, ⟨frame_split hp (fun q hq ↦ .inl (inRegions_one.mpr hq)) (fun _ h ↦ h.elim)
    fun q _ ho ↦ hng q ho, hp.1.1, hdf, hh, ⟨σ.live, .rfl, hl⟩, fun b hb a ha ↦ ?_⟩, s, rfl, ht⟩
  obtain ⟨i, hi, rfl⟩ := range_offset ha
  exact ((hn b hb).2.2 i hi).1.imp_right fun h ↦ .inl (h.resolve_right id)

variable {z : Pm} {wr : List Nat} {A B : Cut2} {bl : (Nat → BitVec 64) → List Blk}
  {P : (Nat → BitVec 64) → DataMem → Prop} {g : Nat → BitVec 64} {st st1 : MachineState} {Sy : SState}
  {σs : List (Nat × Sym)} {lim clim : List (Nat × Nat × Nat)}

theorem _root_.ProverAsm.Bus.X64.LayoutOf.Fn.AtO.b0 (hA : AtO z k nb wr A bl P g st) (hr : rsOk z.F nb A = true) :
    (A.envAt k g st.data).base 0 = z.base := Env.base_eq (env := A.envAt k g st.data) (hA.reg0 hr)

/-- A slot of the frame. -/
theorem slot_num (C : z.Ok) {o n : Nat} (hn : o + n ≤ z.F) (h0 : 0 < n) : NoWrap (off z.base o) n ∧
    ∀ a, InRange (off z.base o) n a ↔ z.base.toNat + o ≤ a.toNat ∧ a.toNat < z.base.toNat + o + n := by
  obtain ⟨s1, s2, s3, s4⟩ := C.stack
  have he : (off z.base o).toNat = z.base.toNat + o := NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega)
  exact ⟨by unfold NoWrap; omega, fun a ↦ by rw [NativeRustcX64.Sym.inRange_iff (by omega), he]⟩

theorem slot_mine (C : z.Ok) {o n : Nat} (hn : o + n ≤ z.F) (h0 : 0 < n) {a : BitVec 64}
    (ha : InRange (off z.base o) n a) : z.Mine a := by
  obtain ⟨s1, s2, s3, s4⟩ := C.stack
  have := ((slot_num C hn h0).2 a).mp ha
  exact .inl ((NativeRustcX64.Sym.inRange_iff (by omega)).mpr (by omega))

/-- The slot as a range of writes. -/
theorem slot_lim (C : z.Ok) (hA : AtO z k nb wr A bl P g st) (hr : rsOk z.F nb A = true) {o n : Nat} (hn : o + n ≤ z.F)
    (h0 : 0 < n) {a : BitVec 64} :
    InLim (A.envAt k g st.data) [(0, o, o + n)] a ↔ InRange (off z.base o) n a := by
  have hb : (A.envAt k g st.data).regions[0]? = some (z.base, z.F + 8) := hA.reg0 hr
  rw [(slot_num C hn h0).2]
  constructor
  · rintro ⟨x, hx, b, sz, hb', h1, h2⟩
    rw [List.mem_singleton] at hx
    subst hx
    rw [hb] at hb'
    cases hb'
    simp only at h1 h2
    omega
  · intro h'
    exact ⟨_, List.mem_singleton_self _, _, _, hb, by simp only; omega, by simp only; omega⟩

/-- **The blocks keep their bytes across a write of the function's own memory.** -/
theorem _root_.ProverAsm.Bus.X64.LayoutOf.Fn.HeldO.mine_off {bl0 op : List Blk} {Q : DataMem → Prop} {d : MachineData}
    (H : HeldO z bl0 op Q σ d) (C : z.Ok)
    {a : BitVec 64} (ha : InRegions bl0 a) : ¬ z.Mine a := fun h ↦ (C.mine h).2.1 (H.block_byte ha).2.2.2

/-- **A call by contract**, the caller's side with the state at the call,
    its writes in the function's own memory `z.Mine`. The blocks that stay keep their bytes, and
the new ones share no byte with them. -/
theorem _root_.ProverAsm.Bus.X64.LayoutOf.Fn.AtO.callH (C : z.Ok) {bl0 : List Blk} (hA : AtO z k nb wr A
    (fun _ ↦ bl0) P g st)
    (hm : Match (A.envAt k g st.data) Sy st1.data) {l : Label}
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call l B.i)) {ob wo : MachineData → List Blk} {gv rest : List Blk}
    {Pre : RtState → MachineData → Prop} {Post : MachineData → List Blk → MachineData → Prop}
    (hspec : CTo Stp z.rt Sc l ob wo gv Pre Post) {res : List (Reg64 × Nat)} {resM : List (Nat × Nat × Nat)}
    (hok : callOk2 σs res resM A B B.rs.length Sy lim clim [] = true)
    (hck : callCk z.F nb wr A B σs res resM Sy lim clim = true) (hSc : Sc + z.F ≤ z.S) (hbl : bl0.Perm (gv ++ rest))
    (hrest : ∀ a, InRegions (blks nb A g) a → InRegions rest a)
    (hob : ∀ σ, HeldO z bl0 (blks nb A g) (P g) σ st1.data → rspOf st1.data = z.base → ∀ b ∈ ob st1.data,
        0 < b.2 ∧ NoWrap b.1 b.2 ∧ ∀ a, InRange b.1 b.2 a →
      (z.Mine a ∨ InRegions rest a) ∧ ¬ scratchRet st1.data Sc a)
    (hap : (ob st1.data).Pairwise fun b b' ↦ Apart b.1 b.2 b'.1 b'.2)
    (hwo : ∀ a, InRegions (wo st1.data) a → InLim (A.envAt k g st.data) clim a)
    (hcl : ∀ a, InLim (A.envAt k g st.data) clim a → z.Mine a)
    (hPre : ∀ σ, HeldO z bl0 (blks nb A g) (P g) σ st1.data → rspOf st1.data = z.base → Pre σ st1.data)
    {P' : List Blk → (Nat → BitVec 64) → DataMem → Prop}
    (hPost : ∀ σ came d2, HeldO z bl0 (blks nb A g) (P g) σ st1.data → Post st1.data came d2 →
      (∀ a, InRegions rest a → d2.dmem.get? a = st1.data.dmem.get? a) → (∀ a, InRegions came a → ¬ InRegions rest a) →
        ∀ d' : DataMem, (∀ a, InRegions (came ++ rest) a → ¬ InRegions (blks nb A g) a → d'.get? a = d2.dmem.get? a) →
          P' came (gC σs res resM (A.envAt k g st.data) d2) d') :
    Eventually (step1 Host.exe) (fun st2 ↦ (∃ came g', AtO z k nb wr B (fun _ ↦ came ++ rest) (P' came) g' st2) ∨
      Stp st2) st1 := by
  refine AtO.callT C hA hm hpc hspec hok hck hSc hrest (bl' := fun came _ ↦ came ++ rest) (P' := P') (fun σ H _ hsp ↦
    ⟨H.callOk C hsp hSc hbl (hob σ H hsp) hap, hPre σ H hsp⟩) fun σ d2 H hsp ⟨σ2, came, E, hq⟩ ↦ ?_
  have hin : ∀ {a}, InRegions rest a → InRegions bl0 a := fun h ↦
    (inRegions_perm hbl).mpr (inRegions_append.mpr (.inr h))
  refine ⟨came, σ2, gv, came, ⟨E.frame.mono (fun a h ↦ h.imp_right (hwo a)) fun _ h ↦ h, E.saved, E.df, E.hole, E.live,
    E.new⟩, hbl, .rfl, fun hs d' hd' ↦ hPost σ came d2 H hq (fun a ha ↦ hs a ha fun h ↦
      H.mine_off C (hin ha) (hcl a h)) (fun a ⟨b, hb, ha⟩ hr ↦ ?_) d' hd'⟩
  obtain ⟨h1, h2, -⟩ := H.block_byte (hin hr)
  rcases E.new b hb a ha with h | h | h
  · exact h2 h
  · exact not_isNone_of_isSome h1 h
  · exact live_apart H.apart (H.live.trans (hbl.append_right _)) h hr

/-- **A call by contract**, its writes in the function's own memory `z.Mine`. The blocks that stay keep their bytes, and
the new ones share no byte with them. -/
theorem _root_.ProverAsm.Bus.X64.LayoutOf.Fn.AtO.callK (C : z.Ok) {bl0 : List Blk} (hA : AtO z k nb wr A
    (fun _ ↦ bl0) P g st)
    (hm : Match (A.envAt k g st.data) Sy st1.data) {l : Label}
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call l B.i)) {ob wo : MachineData → List Blk} {gv rest : List Blk}
    {Pre : RtState → MachineData → Prop} {Post : MachineData → List Blk → MachineData → Prop}
    (hspec : CTo Stp z.rt Sc l ob wo gv Pre Post) {res : List (Reg64 × Nat)} {resM : List (Nat × Nat × Nat)}
    (hok : callOk2 σs res resM A B B.rs.length Sy lim clim [] = true)
    (hck : callCk z.F nb wr A B σs res resM Sy lim clim = true) (hSc : Sc + z.F ≤ z.S) (hbl : bl0.Perm (gv ++ rest))
    (hrest : ∀ a, InRegions (blks nb A g) a → InRegions rest a)
    (hob : rspOf st1.data = z.base → ∀ b ∈ ob st1.data, 0 < b.2 ∧ NoWrap b.1 b.2 ∧ ∀ a, InRange b.1 b.2 a →
      (z.Mine a ∨ InRegions rest a) ∧ ¬ scratchRet st1.data Sc a)
    (hap : (ob st1.data).Pairwise fun b b' ↦ Apart b.1 b.2 b'.1 b'.2)
    (hwo : ∀ a, InRegions (wo st1.data) a → InLim (A.envAt k g st.data) clim a)
    (hcl : ∀ a, InLim (A.envAt k g st.data) clim a → z.Mine a)
    (hPre : ∀ σ, HeldO z bl0 (blks nb A g) (P g) σ st1.data → rspOf st1.data = z.base → Pre σ st1.data)
    {P' : List Blk → (Nat → BitVec 64) → DataMem → Prop}
    (hPost : ∀ σ came d2, HeldO z bl0 (blks nb A g) (P g) σ st1.data → Post st1.data came d2 →
      (∀ a, InRegions rest a → d2.dmem.get? a = st1.data.dmem.get? a) → (∀ a, InRegions came a → ¬ InRegions rest a) →
        ∀ d' : DataMem, (∀ a, InRegions (came ++ rest) a → ¬ InRegions (blks nb A g) a → d'.get? a = d2.dmem.get? a) →
          P' came (gC σs res resM (A.envAt k g st.data) d2) d') :
    Eventually (step1 Host.exe) (fun st2 ↦ (∃ came g', AtO z k nb wr B (fun _ ↦ came ++ rest) (P' came) g' st2) ∨
      Stp st2) st1 :=
  AtO.callH C hA hm hpc hspec hok hck hSc hbl hrest (fun _ _ ↦ hob) hap hwo hcl hPre hPost

/-- **Other known words at a cut**, each one known before or in the memory. -/
theorem _root_.ProverAsm.Bus.X64.LayoutOf.Fn.AtO.reword (hA : AtO z k nb wr A bl P g st) (ws : List Write)
    (hws : ∀ w ∈ ws, w ∈ A.words ∨ w.n = 8 ∧
    UsizeAt st.data.dmem (off ((A.envAt k g st.data).base w.r) w.off) (w.v.eval (A.envAt k g st.data)).toNat) :
    AtO z k nb wr { A with words := ws } bl P g st :=
  ⟨hA.pc, hA.fixed, hA.wf, { hA.m with
    known := fun w hw i hi ↦ by
      rcases hws w hw with hw | ⟨h1, h2⟩
      · exact hA.m.known w hw i hi
      · rw [h1] at hi
        have := ProverAsm.Bus.X64.bytes_of_usizeAt h2 i hi
        rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq, off, BitVec.add_assoc, ← BitVec.ofNat_add] at this },
    hA.kept, hA.frame, hA.outer, hA.born, hA.p⟩

end

#guard_axioms freeTo
#guard_axioms tabTo
#guard_axioms AtO.callK
#guard_axioms AtO.reword

end ProverAsm.Bus.X64.LayoutOf.Tail
