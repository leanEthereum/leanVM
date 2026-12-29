module

public import ProverAsm.Bus.X64.LayoutTables.Recs.Basic
import Elf.X64.Sym.Cfg.RtPost

/-!
# A frame's records: `malloc`

A call of `malloc(n)` from a cut with the facts `Held` (`held_malloc`): at the cut it returns to, its result (ghost
`j`) is null with the facts as they were, or a new block of `n` bytes, 8-aligned, among the blocks the code is filling
(`HMal`). Past its null test, the block is a region of the next cut (`held_blk`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.Recs

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier ProverAsm.Bus.X64.LayoutTables.Term
open ProverAsm.Bus.X64.LayoutTables.Tables (GRecs GAt GShape PadOk coveredP live_pairwise apart_ne safe_live Safe)

set_option Elab.async false

@[expose] public section

/-- **After a `malloc` of `n` bytes**, its result the ghost `j`: null, or a new block of `n` bytes among the blocks the
code is filling. -/
def HMal [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (F : Nat) (P : (Nat → BitVec 64) → Prop)
    (r : GRecs) (pad : List (BitVec 64 × Nat)) (j n : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  (g j = 0 ∧ Held rt σ0 m0 F P r pad g d) ∨ (g j ≠ 0 ∧ Held rt σ0 m0 F P r (pad ++ [(g j, n)]) g d)

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr F N : Nat} {σ0 : RtState} {m0 : MachineData}

/-- **`malloc(sz)` from a cut `A` to `B`**, its result the ghost `j` at `B`: `HMal`. The size is RDI's value at the
call; `B` keeps `A`'s first `p` regions, those of `A` from `N` on blocks the code is filling or the records'. The
blocks the code is filling are named by ghosts the call keeps (`padF`, `hpad`). -/
theorem held_malloc (hmal : MallocSpec rt Sr) (hC : Ctx F S [] σ0 m0) (hSr : Sr + F ≤ S) {A B : Cut2} {p : Nat}
    (hBl : B.rs.length ≤ p) (hBal : B.aliases = [])
    {P0 : (Nat → BitVec 64) → MachineData → Prop} {P : (Nat → BitVec 64) → Prop} {r : GRecs}
    {pad : List (BitVec 64 × Nat)} {padF : (Nat → BitVec 64) → List (BitVec 64 × Nat)} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k m0 F (Out F [] σ0 S m0) (Hp σ0 m0) A P0 g st (rtRel σ0.own))
        (hstd : RegsOk F N σ0 S m0 A g)
    {Sy : SState} {st1 : MachineState} (hm : Match (A.envAt k g st.data) Sy st1.data)
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call "malloc" B.i)) (hF : Held rt σ0 m0 F P r pad g st1.data)
    (hbl : ∀ s, GAt r st1.data.dmem (rspOf m0 - BitVec.ofNat 64 F) s → BlkIn N A g (pad ++ s.blocks r))
    {σs : List (Nat × Sym)} {j : Nat} {lim : List (Nat × Nat × Nat)}
    (hok : callOk2 σs [(.rax, j)] [] A B p Sy lim [] [] = true)
    (hcv : (A.dirty ++ lim ++ []).all (coveredP σs (exOf [(.rax, j)] []) A B N) = true)
    (hrsp : Sy.reg .rsp = some (.ptr 0 0)) {sz : Nat} (hrdi : (reg st1.data .rdi).toNat = sz) (h8 : 8 ≤ sz)
    (hrec2 : RecsIn F r)
    (hbd : ∀ d2, ∀ q ∈ B.bounds,
      (q.1.eval (B.envAt k (gC σs [(.rax, j)] [] (A.envAt k g st.data) d2) d2)).toNat < q.2)
    (hj : ∀ d2, gC σs [(.rax, j)] [] (A.envAt k g st.data) d2 j = reg d2 .rax)
    (hpad : ∀ d2, padF (gC σs [(.rax, j)] [] (A.envAt k g st.data) d2) = pad)
    {Q : (Nat → BitVec 64) → Prop} (hQ : ∀ d2, Q (gC σs [(.rax, j)] [] (A.envAt k g st.data) d2)) :
    Eventually (step1 Host.exe)
      (fun st2 => ∃ g', At2 k m0 F (Out F [] σ0 S m0) (Hp σ0 m0) B
        (fun g' d => HMal rt σ0 m0 F Q r (padF g') j sz g' d) g' st2 (rtRel σ0.own)) st1 := by
  obtain ⟨hdf, -, hpk, σ, s, hrt, hperm, hnb, hat⟩ := hF
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hk0 : KeptRel (rtRel σ0.own) m0.dmem st1.data.dmem := hA.kept.trans hk1
  have hrsp1 : rspOf st1.data = (rspOf m0 - BitVec.ofNat 64 F) := by
    rw [show rspOf st1.data = _ from hm.regs .rsp _ hrsp]
    exact (hstd.ptr 0).trans (BitVec.add_zero _)
  refine Eventually.mono (At2.call hA hm hpc (hmal σ)
    ⟨callee_rtPre_rt hC hSr hrsp1 hk0 hrt, by rw [hrdi]; omega, hdf⟩ rfl
    (σ := σs) (res := [(.rax, j)]) (resM := []) (p := p) (lim := lim) (clim := [])
    (cp := []) (Rc := fun a => σ.own a ∨ scratch st1.data Sr a ∨ False ∨ (st1.data.dmem.get? a).isNone)
    (H' := Hp σ0 m0) (P' := fun g' d => HMal rt σ0 m0 F Q r (padF g') j sz g' d) hok ?_) fun st2 h => ⟨_, h⟩
  intro st2 ⟨⟨σ', hal⟩, hdf2⟩
  rw [hrdi] at hal
  have hpost := hal.1
  have hown2 : ∀ a, σ'.own a → σ.own a ∨ (st1.data.dmem.get? a).isNone := fun a h => by
    rcases hpost.2.2.2.2.1 a h with h | h | h
    · exact .inl h
    · exact .inr h
    · exact h.elim
  have hrt2 : RtOk rt σ0 m0 σ' st2.data := ⟨hpost.rtAt, fun a h =>
    (hown2 a h).elim (hrt.2 a) (fun h => hk0.isNoneRt h), hrt.hole.trans hal.2.2,
    hpost.threads.1.trans hrt.threads.1, hpost.threads.2.trans hrt.threads.2⟩
  have hnb2 : ∀ x ∈ pad ++ s.blocks r, NewBlk σ0 m0 σ' st2.data x.1 x.2 := fun x hx =>
    (hnb x hx).step_rt hpost.keep hown2 fun i hi => ((hnb x hx).2.2 i hi).2
  have hag : Agree st1.data.dmem st2.data.dmem (pad ++ s.blocks r) := fun p hp => hpost.2.2.2.1 p fun h => by
    have hb := newBlk_byte hC hnb hp
    rcases h with h | h | h | h
    · exact hb.2.1 h
    · exact hb.2.2.1 (callee_out hC hSr hrsp1 h).2.2
    · exact h
    · rw [Option.isNone_iff_eq_none.mp h] at hb
      exact absurd hb.2.2.2 (by simp)
  have hat2 : GAt r st2.data.dmem ((rspOf m0 - BitVec.ofNat 64 F)) s :=
    hat.move (hag.mono fun x hx => List.mem_append_right _ hx) fun q hq i hi => hpost.2.2.2.1 _ fun h => by
      have hj' : q.1 + i < F + 8 := by have := hrec2 q hq; omega
      have ha : off ((rspOf m0 - BitVec.ofNat 64 F)) q.1 + BitVec.ofNat 64 i =
          (rspOf m0 - BitVec.ofNat 64 F) + BitVec.ofNat 64 (q.1 + i) := by
        rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
      rw [ha] at h
      have hfb := frame_byte hC hj'
      rcases h with h | h | h | h
      · exact frame_not_own hC hrt (frame_in hC hj').1 (frame_in hC hj').2 h
      · exact frame_scratch hC hSr hrsp1 hj' h
      · exact h
      · have := hk0.getRt hfb.2.1 hfb.1
        rw [Option.isNone_iff_eq_none.mp h] at this
        cases this
  obtain ⟨hce, hfr, hal', hbd', hcov⟩ := held_after hC hSr hBl hBal hA hstd hk1 hrsp1 hrt hpost
    (L := pad ++ s.blocks r) hnb (hbl s hat)
    (X := fun _ => False) (fun _ h => h.elim) (fun _ _ _ _ _ _ h => h) (clim := []) (fun a h => h.elim) hcv
    (hbd st2.data)
  refine ⟨hce, (fun c hc => by cases hc), hfr, hal', hbd', hcov, ?_⟩
  show HMal rt σ0 m0 F Q r (padF _) j sz _ st2.data
  unfold HMal
  rw [hj st2.data, hpad st2.data]
  rcases hal.2 with ⟨h0, hl2⟩ | ⟨h0, hH, hal8, hl2⟩
  · exact .inl ⟨h0, hdf2, hQ st2.data, hpk, σ', s, hrt2, by rw [hl2]; exact hperm, hnb2, hat2⟩
  · have h8' : (reg st2.data .rax).toNat % 8 = 0 := hal8 3 (by decide) h8
    refine .inr ⟨h0, hdf2, hQ st2.data, fun x hx => ?_, σ', s, hrt2, ?_, fun x hx => ?_, hat2⟩
    · rcases List.mem_append.mp hx with hx | hx
      · exact hpk x hx
      · rw [List.mem_singleton] at hx
        subst hx
        exact ⟨h0, h8'⟩
    · rw [hl2]
      simp only [List.append_assoc, List.cons_append] at hperm ⊢
      exact (hperm.cons _).trans List.perm_middle.symm
    · simp only [List.append_assoc, List.singleton_append, List.mem_append, List.mem_cons] at hx
      rcases hx with hx | rfl | hx
      · exact hnb2 x (List.mem_append_left _ hx)
      · exact newBlk_of_handed_rt hk0 hrt.2 hH
      · exact hnb2 x (List.mem_append_right _ hx)

/-- **The block `malloc` handed out, region `p` of `B`**: from a cut `A` whose `malloc` result (ghost `j`) is
nonzero, a step that writes nothing to `B`, `A`'s regions and the block: the facts with the block among the blocks
the code is filling. A region of `A` with no bytes is apart from the block (`hpos`); `A`'s born regions lie in the
blocks the code is filling or the records' (`hbl`). -/
theorem held_blkG (hC : Ctx F S [] σ0 m0) {A B : Cut2} {j sz : Nat} (hBr : B.rs = A.rs ++ [(j, sz)])
    (hBborn : A.rs.length ∈ B.born) (hBal : B.aliases = []) {g : Nat → BitVec 64}
    (hpos : ∀ q ∈ A.rs, 0 < q.2 ∨ Apart (g j) sz (g q.1) q.2) (hsz : 0 < sz)
    {P0 : (Nat → BitVec 64) → MachineData → Prop} {P : (Nat → BitVec 64) → Prop} {r : GRecs}
    {pad : List (BitVec 64 × Nat)} {st : MachineState}
    (hA : At2 k m0 F (Out F [] σ0 S m0) (Hp σ0 m0) A P0 g st (rtRel σ0.own)) (hstd : RegsOk F N σ0 S m0 A g)
    (hF : HMal rt σ0 m0 F P r pad j sz g st.data) (hnz : g j ≠ 0)
    (hbl : ∀ s, GAt r st.data.dmem (rspOf m0 - BitVec.ofNat 64 F) s → BlkIn N A g (pad ++ s.blocks r))
    {Sy : SState} {st' : MachineState} (hm : Match (A.envAt k g st.data) Sy st'.data)
    (hpc : st'.pc = Host.addrOf (k + B.i)) (hok : edgeOk2 [] A B A.rs.length Sy [] = true)
    (hw : writesWithin Sy [] = true)
    (hcv : ∀ a, InLim (A.envAt k g st.data) (A.dirty ++ []) a → InLim (B.envAt k g st'.data) B.dirty a)
    (hbd : ∀ q ∈ B.bounds, (q.1.eval (B.envAt k (gOf [] (A.envAt k g st.data)) st'.data)).toNat < q.2) :
    At2 k m0 F (Out F [] σ0 S m0) (Hp σ0 m0) B (Held rt σ0 m0 F P r (pad ++ [(g j, sz)]))
      (gOf [] (A.envAt k g st.data)) st' (rtRel σ0.own) := by
  have hF' := (hF.resolve_left fun h => hnz h.1).2
  have hk : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
  have hs := hm.sameOutside_within hA.wf hw
  have hs' : SameOutside st.data.dmem st'.data.dmem fun _ => False := fun a _ => hs a fun ⟨q, hq, _⟩ => by cases hq
  obtain ⟨hdf, hP, hpk, σ, s, hrt, hperm, hnb, hat⟩ := hF'
  have hpw := live_pairwise hrt hperm
  have hnew := hnb (g j, sz) (by simp)
  have hg : gOf [] (A.envAt k g st.data) = g := rfl
  have hreg : ∀ r', r' < A.rs.length → (B.regions g)[r']? = (A.regions g)[r']? := fun r' hr' => by
    rw [Cut.regions_get, Cut.regions_get, hBr, List.getElem?_append_left hr']
  have hbp : (B.regions g)[A.rs.length]? = some (g j, sz) := by
    rw [Cut.regions_get, hBr, List.getElem?_append_right (le_refl _)]
    simp
  -- the block's bytes are in none of `A`'s regions
  have hout : ∀ r2 b2 n2, (A.regions g)[r2]? = some (b2, n2) → ∀ i < sz, ∀ i2 < n2,
      g j + BitVec.ofNat 64 i ≠ b2 + BitVec.ofNat 64 i2 := fun r2 b2 n2 hb2 i hi i2 hi2 he => by
    have hnb' : ∀ x ∈ [(g j, sz)], NewBlk σ0 m0 σ st.data x.1 x.2 := fun x hx => by
      rw [List.mem_singleton] at hx
      subst hx
      exact hnew
    have hin : InRegions [(g j, sz)] (g j + BitVec.ofNat 64 i) :=
      ⟨_, List.mem_singleton_self _, (inRange_iff hnew.2.1).mpr (range_of_addr hnew.2.1 hi)⟩
    rcases region_cases (k := k) (d := st.data) hstd (hbl s hat) hb2 hi2 with ⟨-, rfl, hj⟩ | hmn | ⟨x, hx, hxa⟩
    · exact frame_not_new hC hnb' hj (he ▸ hin)
    · exact mine_not_new hnb' hmn (he ▸ hin)
    · have hp := List.pairwise_append.mp hpw
      have hx' : x ∈ pad ++ [(g j, sz)] ++ s.blocks r := by
        rcases List.mem_append.mp hx with hx | hx
        · exact List.mem_append_left _ (List.mem_append_left _ hx)
        · exact List.mem_append_right _ hx
      have hap : Apart (g j) sz x.1 x.2 := by
        rcases List.mem_append.mp hx with hx | hx
        · have := (List.pairwise_append.mp hp.1).2.2 x hx (g j, sz) (List.mem_singleton_self _)
          dsimp only at this
          unfold Apart at this ⊢
          omega
        · exact hp.2.2 (g j, sz) (List.mem_append_right _ (List.mem_singleton_self _)) x hx
      exact apart_ne (x := (g j, sz)) hap hnew.2.1 (hnb x hx').2.1
        ((inRange_iff hnew.2.1).mpr (range_of_addr hnew.2.1 hi)) (he ▸ hxa)
  refine hA.next hm hpc hok (fresh2_new (by rw [hBr]; simp) hBborn (by rw [hg]; exact hbp)
      (fun i hi => hk _ (hnew.1 i hi)) hnew.2.1 (fun r2 b2 n2 hne hb2 _ => ?_) fun i hi => ?_)
    (by rw [hBal]; exact fun q hq => by cases hq) hbd (fun a h => ?_)
    ⟨hm.df.trans hdf, hP, hpk, σ, s,
      Tables.RtOk.write hrt hs' hk (HoleKept.of_sameOutside hs' fun _ h => h.elim) fun a h => h.elim, hperm,
      fun x hx => (hnb x hx).kept hk, hat.move (fun p _ => hs' p id) fun q _ i _ => hs' _ id⟩
  · rw [hg] at hb2
    have hr2 : r2 < A.rs.length := by
      have := regions_lt (B := B.toCut) hb2
      rw [hBr, List.length_append] at this
      simp at this
      omega
    rw [hreg r2 hr2] at hb2
    have hb2' := hb2
    rw [Cut.regions_get] at hb2'
    obtain ⟨q, hq, hqe⟩ := Option.map_eq_some_iff.mp hb2'
    cases hqe
    rcases hpos q (List.mem_of_getElem? hq) with hn2 | hap
    · exact apart_of_pt hsz hn2 (hout r2 _ _ hb2)
    · exact hap
  · rcases (hnew.2.2 i hi).1 with h | h
    · exact .inl (.inl h)
    · exact .inr (Option.isNone_iff_eq_none.mp h)
  · rcases h with h | h
    · exact .inl (hcv a h)
    · exact .inr h

/-- **The block `malloc` handed out**, every region of `A` with some bytes and `A`'s born regions in the blocks the
code is filling: `held_blkG`. -/
theorem held_blk (hC : Ctx F S [] σ0 m0) {A B : Cut2} {j sz : Nat} (hBr : B.rs = A.rs ++ [(j, sz)])
    (hBborn : A.rs.length ∈ B.born) (hBal : B.aliases = []) (hpos : ∀ q ∈ A.rs, 0 < q.2) (hsz : 0 < sz)
    {P0 : (Nat → BitVec 64) → MachineData → Prop} {P : (Nat → BitVec 64) → Prop} {r : GRecs}
    {pad : List (BitVec 64 × Nat)} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 F (Out F [] σ0 S m0) (Hp σ0 m0) A P0 g st (rtRel σ0.own)) (hstd : RegsOk F N σ0 S m0 A g)
    (hF : HMal rt σ0 m0 F P r pad j sz g st.data) (hnz : g j ≠ 0) (hbl : BlkIn N A g pad)
    {Sy : SState} {st' : MachineState} (hm : Match (A.envAt k g st.data) Sy st'.data)
    (hpc : st'.pc = Host.addrOf (k + B.i)) (hok : edgeOk2 [] A B A.rs.length Sy [] = true)
    (hw : writesWithin Sy [] = true)
    (hcv : (A.dirty ++ []).all (covered [] [] A B) = true)
    (hbd : ∀ q ∈ B.bounds, (q.1.eval (B.envAt k (gOf [] (A.envAt k g st.data)) st'.data)).toNat < q.2) :
    At2 k m0 F (Out F [] σ0 S m0) (Hp σ0 m0) B (Held rt σ0 m0 F P r (pad ++ [(g j, sz)]))
      (gOf [] (A.envAt k g st.data)) st' (rtRel σ0.own) :=
  held_blkG hC hBr hBborn hBal (fun q hq => .inl (hpos q hq)) hsz hA hstd hF hnz
    (fun _ _ j hj b sz hb => (hbl j hj b sz hb).imp_right fun h i hi => by
      obtain ⟨x, hx, hxa⟩ := h i hi
      exact ⟨x, List.mem_append_left _ hx, hxa⟩)
    hm hpc hok hw (fun _ h => covered_all (ex := []) (fun _ _ => rfl) hcv h) hbd

end

end

end ProverAsm.Bus.X64.LayoutTables.Recs
