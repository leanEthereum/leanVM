module

public import ProverAsm.Bus.X64.LayoutTables.Placed.RecsX
public import ProverAsm.Bus.X64.LayoutTables.Recs.Pure
import Elf.X64.Sym.Cfg.RtPost

/-!
# A frame's records, the callee entered `d` bytes up the frame

`Recs`' and `Placed`'s call steps (`held_after`, `held_callX`, `held_mallocX`, `held_pure`) take the callee entered at
the frame's base. A function that pushes stack arguments for one callee (`limb` for `layout_limb`) has a frame that
reaches below the RSP its other callees are entered at: those are entered `d` bytes up the frame. The steps here take
any `d ≤ F`; with `d = 0` they are the shared ones. The callee's scratch stack then covers the frame's first `d`
bytes: the call writes them (a range `(0, 0, d)` of the call's writes, `clim`), and the records lie past them.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Limb

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier ProverAsm.Bus.X64.LayoutTables.Term ProverAsm.Bus.X64.LayoutTables.Recs
open ProverAsm.Bus.X64.LayoutTables.Tables (GRecs GAt GShape PadOk coveredP live_pairwise apart_ne safe_live Safe)

set_option Elab.async false

@[expose] public section

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr F N d : Nat} {xs : List (BitVec 64 × Nat)} {σ0 : RtState}
  {m0 : MachineData}

/-- A frame's context for a smaller frame. -/
theorem ctx_sub (hC : Ctx F S xs σ0 m0) (hd : d ≤ F) : Ctx (F - d) S xs σ0 m0 :=
  ⟨hC.stk, hC.own, hC.got, by have := hC.hS; omega, hC.xs⟩

/-- The frame's base plus `d`: the base of the frame `d` bytes smaller. -/
theorem frB_add (hC : Ctx F S xs σ0 m0) (hd : d ≤ F) :
    frB F m0 + BitVec.ofNat 64 d = rspOf m0 - BitVec.ofNat 64 (F - d) := by
  obtain ⟨hS0, hS1⟩ := hC.stack
  have := hC.hS
  show rspOf m0 - BitVec.ofNat 64 F + BitVec.ofNat 64 d = _
  apply BitVec.eq_of_toNat_eq
  rw [frame_toNat hC (j := d) (by omega), rsp_sub (by omega)]
  omega

/-- **A callee's scratch stack**, the callee entered `d` bytes up the frame: the entry's stack, below the frame's
`d`, the frame's bytes or the function's outer memory. -/
theorem scratchD (hC : Ctx F S [] σ0 m0) (hd : d ≤ F) (hSr : Sr + (F - d) ≤ S) {d1 : MachineData}
    (hrsp : rspOf d1 = frB F m0 + BitVec.ofNat 64 d) {a : BitVec 64} (ha : scratch d1 Sr a) :
    scratchRet m0 S a ∧ a.toNat < (rspOf m0).toNat - F + d ∧
      ((rspOf m0).toNat - F ≤ a.toNat ∨ Out F [] σ0 S m0 a) := by
  have h := callee_out (ctx_sub hC hd) hSr (hrsp.trans (frB_add hC hd)) ha
  obtain ⟨hS0, hS1⟩ := hC.stack
  have := hC.hS
  refine ⟨h.2.2, by omega, ?_⟩
  by_cases hlt : (rspOf m0).toNat - F ≤ a.toNat
  · exact .inl hlt
  · refine .inr ?_
    rcases h.1 with h1 | h1 | h1
    · exact .inl h1
    · refine .inr (.inl ?_)
      rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0] at h1 ⊢
      omega
    · exact .inr (.inr h1)

/-- A frame byte from `d` on is off a callee's scratch stack, the callee entered `d` bytes up the frame. -/
theorem frame_scratchD (hC : Ctx F S [] σ0 m0) (hd : d ≤ F) (hSr : Sr + (F - d) ≤ S) {d1 : MachineData}
    (hrsp : rspOf d1 = frB F m0 + BitVec.ofNat 64 d) {j : Nat} (hj : j < F + 8) (hdj : d ≤ j) :
    ¬scratch d1 Sr (frB F m0 + BitVec.ofNat 64 j) := fun hs => by
  have h := (scratchD hC hd hSr hrsp hs).2.1
  rw [frame_toNat hC hj] at h
  omega

/-- A byte of a callee's scratch stack past the frame's first `d` bytes is the function's outer memory. -/
theorem scratch_outD (hC : Ctx F S [] σ0 m0) (hd : d ≤ F) (hSr : Sr + (F - d) ≤ S) {d1 : MachineData}
    (hrsp : rspOf d1 = frB F m0 + BitVec.ofNat 64 d) {a : BitVec 64} (ha : scratch d1 Sr a)
    (hn : ¬InRange (frB F m0) d a) : Out F [] σ0 S m0 a := by
  obtain ⟨-, h2, h3⟩ := scratchD hC hd hSr hrsp ha
  obtain ⟨hS0, hS1⟩ := hC.stack
  have := hC.hS
  refine h3.resolve_left fun h => hn ?_
  rw [inRange_iff (by rw [rsp_sub (by omega)]; omega), rsp_sub (by omega)]
  omega

/-- **A runtime call's footprint misses a cut's regions**, the callee entered `d` bytes up the frame (`rc_miss`): the
callee's scratch stack only past the frame's first `d` bytes. -/
theorem rc_missD (hC : Ctx F S [] σ0 m0) (hd : d ≤ F) (hSr : Sr + (F - d) ≤ S) {c : Cut2}
    {P0 : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 F (Out F [] σ0 S m0) (Hp σ0 m0) c P0 g st (rtRel σ0.own)) (hstd : RegsOk F N σ0 S m0 c g)
        {σ : RtState}
    {d1 : MachineData} (hrt : RtOk rt σ0 m0 σ d1) (hrsp : rspOf d1 = frB F m0 + BitVec.ofNat 64 d)
    (hk : Kept st.data.dmem d1.dmem) {L : List (BitVec 64 × Nat)} (hnb : ∀ x ∈ L, NewBlk σ0 m0 σ d1 x.1 x.2)
    (hbl : BlkIn N c g L) (r : Nat) (b : BitVec 64) (n : Nat)
    (hb : (c.envAt k g st.data).regions[r]? = some (b, n)) (i : Nat) (hi : i < n) :
    ¬(σ.own (b + BitVec.ofNat 64 i) ∨ (scratch d1 Sr (b + BitVec.ofNat 64 i) ∧
      ¬InRange (frB F m0) d (b + BitVec.ofNat 64 i)) ∨ (d1.dmem.get? (b + BitVec.ofNat 64 i)).isNone) := by
  have hmap : (d1.dmem.get? (b + BitVec.ofNat 64 i)).isSome := hk _ (hA.wf.mapped r b n hb i hi)
  rintro (h | ⟨h, hn⟩ | h)
  · rcases region_cases hstd hbl hb hi with ⟨-, rfl, hj⟩ | hm | hL
    · exact frame_not_own hC hrt (frame_in hC hj).1 (frame_in hC hj).2 h
    · exact mine_not_own hrt hm h
    · exact (newBlk_byte hC hnb hL).2.1 h
  · rcases region_cases hstd hbl hb hi with ⟨-, rfl, hj⟩ | hm | hL
    · by_cases hdi : d ≤ i
      · exact frame_scratchD hC hd hSr hrsp hj hdi h
      · obtain ⟨hS0, hS1⟩ := hC.stack
        have := hC.hS
        refine hn ?_
        rw [inRange_iff (by rw [rsp_sub (by omega)]; omega), frame_toNat hC hj, rsp_sub (by omega)]
        omega
    · exact hm.2.2.1 (scratchD hC hd hSr hrsp h).1
    · exact (newBlk_byte hC hnb hL).2.2.1 (scratchD hC hd hSr hrsp h).1
  · rw [Option.isNone_iff_eq_none.mp h] at hmap
    cases hmap

/-- **After a runtime call from a cut `A` to `B`**, the callee entered `d` bytes up the frame (`held_after`): the
call's writes `clim` hold the frame's first `d` bytes. -/
theorem held_afterD (hC : Ctx F S [] σ0 m0) (hd : d ≤ F) (hSr : Sr + (F - d) ≤ S) {A B : Cut2} {p : Nat}
    (hBl : B.rs.length ≤ p) (hBal : B.aliases = [])
    {P0 : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 F (Out F [] σ0 S m0) (Hp σ0 m0) A P0 g st (rtRel σ0.own)) (hstd : RegsOk F N σ0 S m0 A g)
    {d1 d2 : MachineData} (hk1 : Kept st.data.dmem d1.dmem) (hrsp1 : rspOf d1 = frB F m0 + BitVec.ofNat 64 d)
    {σ σ' : RtState} {G X : BitVec 64 → Prop} (hrt : RtOk rt σ0 m0 σ d1) (hpost : RtPostGive rt Sr σ σ' G X d1 d2)
    {L : List (BitVec 64 × Nat)} (hnb : ∀ x ∈ L, NewBlk σ0 m0 σ d1 x.1 x.2) (hbl : BlkIn N A g L)
    (hX0 : ∀ a, X a → σ0.own a ∨ Unm m0 a)
    (hXr : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (A.envAt k g st.data).regions[r]? = some (b, n) →
      ∀ i < n, ¬X (b + BitVec.ofNat 64 i))
    {clim : List (Nat × Nat × Nat)} (hGc : ∀ a, G a → InLim (A.envAt k g st.data) clim a ∨ X a)
    (hDc : ∀ a, InRange (frB F m0) d a → InLim (A.envAt k g st.data) clim a)
    {σs : List (Nat × Sym)} {res : List (Reg64 × Nat)} {resM : List (Nat × Nat × Nat)} {lim : List (Nat × Nat × Nat)}
    (hcv : (A.dirty ++ lim ++ clim).all (coveredP σs (exOf res resM) A B N) = true)
    (hbd : ∀ q ∈ B.bounds,
      (q.1.eval (B.envAt k (gC σs res resM (A.envAt k g st.data) d2) d2)).toNat < q.2) :
    CallEff (A.envAt k g st.data) (Out F [] σ0 S m0) m0 B (gC σs res resM (A.envAt k g st.data) d2) p clim
        (fun a => σ.own a ∨ (scratch d1 Sr a ∧ ¬InRange (frB F m0) d a) ∨ (d1.dmem.get? a).isNone ∨ X a) d1 d2
            (rtRel σ0.own) ∧
      Fresh2 m0 d2 (Out F [] σ0 S m0) B (gC σs res resM (A.envAt k g st.data) d2) p ∧
      (∀ q ∈ B.aliases, q.1.eval (B.envAt k (gC σs res resM (A.envAt k g st.data) d2) d2) =
        (B.envAt k (gC σs res resM (A.envAt k g st.data) d2) d2).base q.2.1 + BitVec.ofInt 64 q.2.2) ∧
      (∀ q ∈ B.bounds, (q.1.eval (B.envAt k (gC σs res resM (A.envAt k g st.data) d2) d2)).toNat < q.2) ∧
      (∀ a, InLim (A.envAt k g st.data) (A.dirty ++ lim ++ clim) a ∨ Hp σ0 m0 g a →
        InLim (B.envAt k (gC σs res resM (A.envAt k g st.data) d2) d2) B.dirty a ∨
          Hp σ0 m0 (gC σs res resM (A.envAt k g st.data) d2) a ∨ Out F [] σ0 S m0 a ∨ Unm m0 a) := by
  have hk0 : KeptRel (rtRel σ0.own) m0.dmem d1.dmem := hA.kept.trans hk1
  refine ⟨⟨hpost.2.2.2.1.mono fun a h => ?_, fun a h => ?_,
      fun r b n hb i hi h => by
        have hmiss := rc_missD hC hd hSr hA hstd hrt hrsp1 hk1 hnb hbl r b n hb i hi
        rcases h with h | h | h | h
        exacts [hmiss (.inl h), hmiss (.inr (.inl h)), hmiss (.inr (.inr h)), hXr r b n hb i hi h],
      hpost.keepGive.map_rt fun p h => h.elim (fun h => ⟨.inl h, hrt.2 p h⟩) fun h =>
        ⟨.inr (.inr (.inr h)), hX0 p h⟩, hpost.1.1⟩,
    fresh2_none hBl, (by rw [hBal]; exact fun q hq => by cases hq), hbd,
    fun a h => h.elim (fun h => ?_) (fun h => .inr (.inl h))⟩
  rotate_left 2
  · -- a range `B` keeps, or one of a dropped region: a byte of a block the function allocated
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
      exact .inr (.inl (newBlk_byte hC hnb ((hbl q.1 (.inl hpq.1) b sz hb').2 i hi)).1)
    · exact .inl (covered_spec (gC_gok _ _ _ _ _) hcq ⟨q, List.mem_singleton_self _, b, sz, hb, h1, h2⟩)
  · rcases h with h | h | h | h
    · exact .inr (.inl (.inl h))
    · by_cases hn : InRange (frB F m0) d a
      · exact .inl (hDc a hn)
      · exact .inr (.inl (.inr (.inl ⟨h, hn⟩)))
    · exact (hGc a h).elim .inl fun h => .inr (.inl (.inr (.inr (.inr h))))
    · exact .inr (.inl (.inr (.inr (.inl h))))
  · rcases h with h | ⟨h, hn⟩ | h | h
    · exact (hrt.2 a h).imp_left .inl
    · exact .inl (scratch_outD hC hd hSr hrsp1 h hn)
    · exact (hk0.isNoneRt h).imp_left .inl
    · exact (hX0 a h).imp_left .inl


/-- The frame's first `d` bytes are in a call's writes `clim` holding `(0, 0, d)`. -/
theorem inLimD (hC : Ctx F S xs σ0 m0) {E : Env} (hb0 : E.regions[0]? = some (frB F m0, F + 8))
    {clim : List (Nat × Nat × Nat)} (hq : (0, 0, d) ∈ clim) (hdF : d ≤ F + 8) :
    ∀ a, InRange (frB F m0) d a → InLim E clim a := fun a h => by
  obtain ⟨hS0, hS1⟩ := hC.stack
  have := hC.hS
  have hfb : (frB F m0).toNat = (rspOf m0).toNat - F := rsp_sub (by omega)
  rw [inRange_iff (by rw [hfb]; omega)] at h
  exact ⟨(0, 0, d), hq, _, _, hb0, by simp only; omega, by simp only; omega⟩

/-- **A call into the runtime from a cut `A` to `B`**, the callee entered `d` bytes up the frame (`held_callX`): the
call's writes are also the frame's first `d` bytes, the kept records lie past them. -/
theorem held_callXD {l : Label} {Pc : RtState → GShape → MachineData → Prop}
    {Qc : RtState → GShape → MachineData → MachineData → Prop}
    (hspec : ∀ σ s, SpecOrStop (Kraken.label! l) (Pc σ s) (Qc σ s)) (hC : Ctx F S [] σ0 m0) (hd : d ≤ F)
        (hSr : Sr + (F - d) ≤ S)
    {A B : Cut2} {p : Nat} (hBl : B.rs.length ≤ p) (hBal : B.aliases = [])
    {P0 : (Nat → BitVec 64) → MachineData → Prop} {P : (Nat → BitVec 64) → Prop} {r rk r' : GRecs}
    {pad : List (BitVec 64 × Nat)} {padF : (Nat → BitVec 64) → List (BitVec 64 × Nat)} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k m0 F (Out F [] σ0 S m0) (Hp σ0 m0) A P0 g st (rtRel σ0.own))
    (hstd : RegsOk F N σ0 S m0 A g) {Sy : SState} {st1 : MachineState}
    (hm : Match (A.envAt k g st.data) Sy st1.data) (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call l B.i))
    (hF : Held rt σ0 m0 F P r pad g st1.data)
    {σs : List (Nat × Sym)} {res : List (Reg64 × Nat)} {resM : List (Nat × Nat × Nat)} {ws : List (Nat × Nat)}
    (hws : ∀ w ∈ ws, w.1 + w.2 ≤ F + 8) {lim : List (Nat × Nat × Nat)}
    (hok : callOk2 σs res resM A B p Sy lim ((0, 0, d) :: ws.map fun w : Nat × Nat => (0, w.1, w.1 + w.2)) [] = true)
    (hcv : (A.dirty ++ lim ++ (0, 0, d) :: ws.map fun w : Nat × Nat => (0, w.1, w.1 + w.2)).all
      (coveredP σs (exOf res resM) A B N) = true)
    (hrsp : Sy.reg .rsp = some (.ptr 0 (d : Int)))
    (hrec : ∀ q ∈ rk.recs, ∀ w ∈ ws, q.1 + q.2 ≤ w.1 ∨ w.1 + w.2 ≤ q.1) (hrec2 : RecsIn F rk)
        (hrecD : ∀ q ∈ rk.recs, d ≤ q.1)
    (hbd : ∀ d2, ∀ q ∈ B.bounds,
      (q.1.eval (B.envAt k (gC σs res resM (A.envAt k g st.data) d2) d2)).toNat < q.2)
    (hpad : ∀ d2, padF (gC σs res resM (A.envAt k g st.data) d2) = pad)
    (hPc : ∀ σ s, RtOk rt σ0 m0 σ st1.data → σ.live.Perm (pad ++ s.blocks r ++ σ0.live) →
      (∀ x ∈ pad ++ s.blocks r, NewBlk σ0 m0 σ st1.data x.1 x.2) →
      GAt r st1.data.dmem ((rspOf m0 - BitVec.ofNat 64 F)) s → rspOf st1.data = frB F m0 + BitVec.ofNat 64 d →
      KeptRel (rtRel σ0.own) m0.dmem st1.data.dmem →
      st1.data.df = false → Pc σ s st1.data)
    (hQ : ∀ s, GAt r st1.data.dmem ((rspOf m0 - BitVec.ofNat 64 F)) s → ∃ sk gone Y,
      GAt rk st1.data.dmem ((rspOf m0 - BitVec.ofNat 64 F)) sk ∧
      (s.blocks r).Perm (gone ++ (Y ++ sk.blocks rk)) ∧ BlkIn N A g (pad ++ (Y ++ sk.blocks rk)) ∧
      ∀ σ d2, Qc σ s st1.data d2 → ∃ σ' bs G,
        RtPostGive rt Sr σ σ' G (InRegions gone) st1.data d2 ∧
        (∀ a, G a → (∃ w ∈ ws, InRange ((rspOf m0 - BitVec.ofNat 64 F) + BitVec.ofNat 64 w.1) w.2 a) ∨
          InRegions gone a) ∧
        (∀ a, G a → ¬InRegions gone a → ¬σ'.own a) ∧
        (∃ old new X, SwapLive σ σ' old new ∧ gone.Perm (old ++ X) ∧ bs.Perm (new ++ X)) ∧
        (∀ b ∈ bs, ∀ i < b.2, σ.own (b.1 + BitVec.ofNat 64 i) ∨
          (st1.data.dmem.get? (b.1 + BitVec.ofNat 64 i)).isNone ∨ InRegions gone (b.1 + BitVec.ofNat 64 i)) ∧
        d2.df = false ∧ HoleKept st1.data d2 ∧
        (Agree st1.data.dmem d2.dmem Y → GAt rk d2.dmem ((rspOf m0 - BitVec.ofNat 64 F)) sk →
          ∃ s', GAt r' d2.dmem ((rspOf m0 - BitVec.ofNat 64 F)) s' ∧ (s'.blocks r').Perm (bs ++ (Y ++ sk.blocks rk))))
    {Q : (Nat → BitVec 64) → Prop} (hQg : ∀ d2, Q (gC σs res resM (A.envAt k g st.data) d2))
    {X : MachineData → Prop} (hX : ∀ σ s sk (d2 : MachineData), GAt r st1.data.dmem (rspOf m0 - BitVec.ofNat 64 F) s →
      GAt rk st1.data.dmem (rspOf m0 - BitVec.ofNat 64 F) sk →
      Qc σ s st1.data d2 → GAt rk d2.dmem (rspOf m0 - BitVec.ofNat 64 F) sk → X d2) :
    Eventually (step1 Host.exe)
      (fun st2 => AtStop st2 ∨ ∃ g', At2 k m0 F (Out F [] σ0 S m0) (Hp σ0 m0) B
        (fun g' d => Held rt σ0 m0 F Q r' (padF g') g' d ∧ X d) g' st2 (rtRel σ0.own)) st1 := by
  obtain ⟨hdf, -, hpk, σ, s, hrt, hperm, hnb, hat⟩ := hF
  obtain ⟨sk, gone, Y, hsk, hsplit, hbK, hQ'⟩ := hQ s hat
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hk0 : KeptRel (rtRel σ0.own) m0.dmem st1.data.dmem := hA.kept.trans hk1
  have hrsp1 : rspOf st1.data = frB F m0 + BitVec.ofNat 64 d := by
    rw [show rspOf st1.data = _ from hm.regs .rsp _ hrsp]
    exact hstd.ptr d
  -- the blocks: `gone`, and the others `K`
  let K := pad ++ (Y ++ sk.blocks rk)
  have hLK : (pad ++ s.blocks r).Perm (gone ++ K) := List.perm_iff_count.mpr fun a => by
    have := hsplit.count_eq a
    simp only [K, List.count_append] at this ⊢
    omega
  have hpermK : σ.live.Perm ((gone ++ K) ++ σ0.live) := hperm.trans (hLK.append_right _)
  have hnbK : ∀ x ∈ gone ++ K, NewBlk σ0 m0 σ st1.data x.1 x.2 := fun x hx => hnb x (hLK.mem_iff.mpr hx)
  have hliveK : ∀ x ∈ gone ++ K, x ∈ σ.live := fun x hx => hpermK.mem_iff.mpr (List.mem_append_left _ hx)
  have hpw : (gone ++ K).Pairwise fun b b' => Apart b.1 b.2 b'.1 b'.2 := live_pairwise hrt hpermK
  have hnw : ∀ x ∈ gone ++ K, NoWrap x.1 x.2 := fun x hx => (hnbK x hx).2.1
  have hnbK' : ∀ x ∈ K, NewBlk σ0 m0 σ st1.data x.1 x.2 := fun x hx => hnbK x (List.mem_append_right _ hx)
  have hnbG : ∀ x ∈ gone, NewBlk σ0 m0 σ st1.data x.1 x.2 := fun x hx => hnbK x (List.mem_append_left _ hx)
  -- a byte of `gone`: in no block of `K`, the runtime's at the entry or not data memory then
  have hgoneK : ∀ {a}, InRegions gone a → ¬InRegions K a := fun ⟨x, hx, hxa⟩ ⟨y, hy, hya⟩ =>
    apart_ne ((List.pairwise_append.mp hpw).2.2 x hx y hy) (hnw x (List.mem_append_left _ hx))
      (hnw y (List.mem_append_right _ hy)) hxa hya
  -- the frame's ranges `ws`
  have hWr : ∀ {a} {w : Nat × Nat}, w ∈ ws → InRange ((rspOf m0 - BitVec.ofNat 64 F) + BitVec.ofNat 64 w.1) w.2 a →
      ∃ j, w.1 ≤ j ∧ j < w.1 + w.2 ∧ a = (rspOf m0 - BitVec.ofNat 64 F) + BitVec.ofNat 64 j := fun hw h =>
    frame_index hC (hws _ hw) h
  have hb0 := hstd.frame' (k := k) (d := st.data)
  have hfb0 : (rspOf m0 - BitVec.ofNat 64 F).toNat = (rspOf m0).toNat - F :=
    rsp_sub (by have := hC.stack.1; have := hC.hS; omega)
  have hcl : ∀ a, (∃ w ∈ ws, InRange ((rspOf m0 - BitVec.ofNat 64 F) + BitVec.ofNat 64 w.1) w.2 a) →
      InLim (A.envAt k g st.data) ((0, 0, d) :: ws.map fun w => (0, w.1, w.1 + w.2)) a := fun a ⟨w, hw, h⟩ => by
    obtain ⟨j, h1, h2, rfl⟩ := hWr hw h
    have := hws _ hw
    have ht := frame_toNat hC (j := j) (by omega)
    exact ⟨(0, w.1, w.1 + w.2), List.mem_cons_of_mem _ (List.mem_map.mpr ⟨w, hw, rfl⟩), (rspOf m0 - BitVec.ofNat 64 F),
        F + 8, hb0,
      by simp only; rw [ht, hfb0]; omega, by simp only; rw [ht, hfb0]; omega⟩
  refine Eventually.mono (At2.callS hA hm hpc (hspec σ s) (hPc σ s hrt hperm hnb hat hrsp1 hk0 hdf) rfl
    (σ := σs) (res := res) (resM := resM)
    (cp := []) (Rc := fun a => σ.own a ∨ (scratch st1.data Sr a ∧ ¬InRange (frB F m0) d a) ∨
      (st1.data.dmem.get? a).isNone ∨ InRegions gone a)
    (H' := Hp σ0 m0) (P' := fun g' d => Held rt σ0 m0 F Q r' (padF g') g' d ∧ X d) hok ?_)
    fun st2 h => h.elim (fun h => .inr ⟨_, h⟩) .inl
  intro st2 hq
  obtain ⟨σ', bs, G, hpost, hGw, hGo, hsw, hH, hdf2, hhk, hext⟩ := hQ' σ st2.data hq
  -- what the runtime owns after: what it owned, what was not data memory, or `gone`
  have hrt2 : RtOk rt σ0 m0 σ' st2.data := by
    refine ⟨hpost.rtAt, fun a h => ?_, hrt.hole.trans hhk,
    hpost.threads.1.trans hrt.threads.1, hpost.threads.2.trans hrt.threads.2⟩
    rcases hpost.2.2.2.2.1 a h with h' | h' | h'
    · exact hrt.2 a h'
    · exact (hk0.isNoneRt h')
    · by_cases hg : InRegions gone a
      · exact (newBlk_byte hC hnbG hg).1
      · exact absurd h (hGo a h' hg)
  -- the kept records' blocks and frame bytes are not written
  have hKG : ∀ {a}, InRegions K a → ¬G a := fun hK hG => by
    rcases hGw _ hG with ⟨w, hw, h⟩ | h
    · obtain ⟨j, -, hj, rfl⟩ := hWr hw h
      exact frame_not_new hC hnbK' (by have := hws _ hw; omega) hK
    · exact hgoneK h hK
  have hagK : Agree st1.data.dmem st2.data.dmem (Y ++ sk.blocks rk) := fun a ha => hpost.2.2.2.1 a fun h => by
      obtain ⟨y, hy, hya⟩ := ha
      have hyK : y ∈ K := List.mem_append_right _ hy
      have hyl := hliveK y (List.mem_append_right _ hyK)
      have hyb := newBlk_byte hC hnbK' ⟨y, hyK, hya⟩
      rcases h with h | h | h | h
      · exact hyb.2.1 h
      · exact hyb.2.2.1 (scratchD hC hd hSr hrsp1 h).1
      · exact hKG ⟨y, hyK, hya⟩ h
      · rw [Option.isNone_iff_eq_none.mp h] at hyb
        exact absurd hyb.2.2.2 (by simp)
  have hat2 : GAt rk st2.data.dmem ((rspOf m0 - BitVec.ofNat 64 F)) sk := by
    refine hsk.move (hagK.mono fun _ h => List.mem_append_right _ h) fun q hq i hi => hpost.2.2.2.1 _ fun h => ?_
    have hq2 := hrec2 q hq
    have hj : q.1 + i < F + 8 := by omega
    have ha : off ((rspOf m0 - BitVec.ofNat 64 F)) q.1 + BitVec.ofNat 64 i =
          (rspOf m0 - BitVec.ofNat 64 F) + BitVec.ofNat 64 (q.1 + i) := by
      rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [ha] at h
    have hfb := frame_byte hC hj
    rcases h with h | h | h | h
    · exact frame_not_own hC hrt (frame_in hC hj).1 (frame_in hC hj).2 h
    · exact frame_scratchD hC hd hSr hrsp1 hj (by have := hrecD q hq; omega) h
    · rcases hGw _ h with ⟨w, hw, h⟩ | h
      · obtain ⟨j, h1, h2, he⟩ := hWr hw h
        have hj' : j < F + 8 := by have := hws _ hw; omega
        have := congrArg BitVec.toNat he
        rw [frame_toNat hC hj, frame_toNat hC hj'] at this
        rcases hrec q hq w hw with h' | h' <;> omega
      · exact frame_not_new hC hnbG hj h
    · have := hk0.getRt hfb.2.1 hfb.1
      rw [Option.isNone_iff_eq_none.mp h] at this
      cases this
  obtain ⟨s', hat', hs'⟩ := hext (hagK.mono fun _ h => List.mem_append_left _ h) hat2
  -- the live blocks after: `bs` in `gone`'s place
  obtain ⟨old, new, X, hs0, hgo, hbs⟩ := hsw
  have hsw : SwapLive σ σ' gone bs := SwapLive.of_count (fun b => by
      have := (hs0.count b).1
      rw [hgo.count_eq, hbs.count_eq, List.count_append, List.count_append]
      omega) fun b => by
    rw [hpermK.count_eq, List.count_append, List.count_append]
    omega
  obtain ⟨rest, hr1, hr2⟩ := hsw
  have hrest : rest.Perm (K ++ σ0.live) :=
    (List.perm_append_left_iff gone).mp (hr1.symm.trans (hpermK.trans (List.Perm.of_eq (List.append_assoc _ _ _))))
  have hperm2 : σ'.live.Perm (pad ++ s'.blocks r' ++ σ0.live) := by
    refine (hr2.trans ((List.Perm.refl bs).append hrest)).trans (List.perm_iff_count.mpr fun a => ?_)
    have := hs'.count_eq a
    simp only [K, List.count_append] at this ⊢
    omega
  -- a region's byte is not `gone`'s: one from `N` on by `hQ`, another the frame or the caller's
  have hXr : ∀ (r0 : Nat) (b : BitVec 64) (sz : Nat), (A.envAt k g st.data).regions[r0]? = some (b, sz) →
      ∀ i < sz, ¬InRegions gone (b + BitVec.ofNat 64 i) := fun r0 b sz hb i hi hX => by
    rcases region_cases hstd hbK hb hi with ⟨-, rfl, hj⟩ | hmn | hL
    · exact frame_not_new hC hnbG hj hX
    · exact mine_not_new hnbG hmn hX
    · exact hgoneK hX hL
  obtain ⟨hce, hfr2, hal, hbd', hcov⟩ := held_afterD hC hd hSr hBl hBal hA hstd hk1 hrsp1 hrt hpost
    (L := gone ++ K) hnbK (fun j hj b sz hb => ⟨(hbK j hj b sz hb).1, fun i hi => by
      obtain ⟨x, hx, hxa⟩ := (hbK j hj b sz hb).2 i hi
      exact ⟨x, List.mem_append_right _ hx, hxa⟩⟩)
    (X := InRegions gone) (fun a h => (newBlk_byte hC hnbG h).1) hXr
    (fun a h => (hGw a h).imp (hcl a) id) (inLimD hC hb0 List.mem_cons_self (by omega)) hcv (hbd st2.data)
  refine ⟨hce, (fun c hc => by cases hc), hfr2, hal, hbd', hcov, ?_⟩
  refine ⟨?_, hX σ s sk _ hat hsk hq hat2⟩
  show Held rt σ0 m0 F Q r' (padF _) _ st2.data
  rw [hpad st2.data]
  refine ⟨hdf2, hQg st2.data, hpk, σ', s', hrt2, hperm2, fun x hx => ?_, hat'⟩
  have hxl := hperm2.mem_iff.mpr (List.mem_append_left _ hx)
  refine ⟨(hrt2.1.2.1.2.2 x hxl).1, (hrt2.1.2.1.2.2 x hxl).2.1, fun i hi => ⟨?_, hrt2.1.2.1.1 x hxl i hi⟩⟩
  -- each block: one of `K`, or handed out of the runtime's memory, unmapped memory or `gone`
  have hx' : x ∈ K ∨ x ∈ bs := by
    rcases List.mem_append.mp hx with hx | hx
    · exact .inl (List.mem_append_left _ hx)
    have := hs'.mem_iff.mp hx
    simp only [List.mem_append] at this
    rcases this with h | h | h
    · exact .inr h
    · exact .inl (List.mem_append_right _ (List.mem_append_left _ h))
    · exact .inl (List.mem_append_right _ (List.mem_append_right _ h))
  rcases hx' with hx' | hx'
  · exact ((hnbK' x hx').2.2 i hi).1
  · rcases hH x hx' i hi with h | h | h
    · exact hrt.2 _ h
    · exact hk0.isNoneRt h
    · exact (newBlk_byte hC hnbG h).1

/-- **`malloc(sz)` from a cut `A` to `B`**, the callee entered `d` bytes up the frame (`held_mallocX`). -/
theorem held_mallocXD (hmal : MallocSpec rt Sr) (hC : Ctx F S [] σ0 m0) (hd : d ≤ F) (hSr : Sr + (F - d) ≤ S)
    {A B : Cut2} {p : Nat}
    (hBl : B.rs.length ≤ p) (hBal : B.aliases = [])
    {P0 : (Nat → BitVec 64) → MachineData → Prop} {P : (Nat → BitVec 64) → Prop} {r : GRecs}
    {pad : List (BitVec 64 × Nat)} {padF : (Nat → BitVec 64) → List (BitVec 64 × Nat)} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k m0 F (Out F [] σ0 S m0) (Hp σ0 m0) A P0 g st (rtRel σ0.own))
        (hstd : RegsOk F N σ0 S m0 A g)
    {Sy : SState} {st1 : MachineState} (hm : Match (A.envAt k g st.data) Sy st1.data)
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call "malloc" B.i)) (hF : Held rt σ0 m0 F P r pad g st1.data)
    (hbl : ∀ s, GAt r st1.data.dmem (rspOf m0 - BitVec.ofNat 64 F) s → BlkIn N A g (pad ++ s.blocks r))
    {σs : List (Nat × Sym)} {j : Nat} {lim : List (Nat × Nat × Nat)}
    (hok : callOk2 σs [(.rax, j)] [] A B p Sy lim [(0, 0, d)] [] = true)
    (hcv : (A.dirty ++ lim ++ [(0, 0, d)]).all (coveredP σs (exOf [(.rax, j)] []) A B N) = true)
    (hrsp : Sy.reg .rsp = some (.ptr 0 (d : Int))) {sz : Nat} (hrdi : (reg st1.data .rdi).toNat = sz) (h8 : 8 ≤ sz)
    (hrec2 : RecsIn F r) (hrecD : ∀ q ∈ r.recs, d ≤ q.1)
    (hbd : ∀ d2, ∀ q ∈ B.bounds,
      (q.1.eval (B.envAt k (gC σs [(.rax, j)] [] (A.envAt k g st.data) d2) d2)).toNat < q.2)
    (hj : ∀ d2, gC σs [(.rax, j)] [] (A.envAt k g st.data) d2 j = reg d2 .rax)
    (hpad : ∀ d2, padF (gC σs [(.rax, j)] [] (A.envAt k g st.data) d2) = pad)
    {Q : (Nat → BitVec 64) → Prop} (hQ : ∀ d2, Q (gC σs [(.rax, j)] [] (A.envAt k g st.data) d2))
    {X : MachineData → Prop}
    (hX : ∀ s (d2 : MachineData), GAt r st1.data.dmem (rspOf m0 - BitVec.ofNat 64 F) s →
      (∀ q ∈ r.recs, Same st1.data.dmem d2.dmem (off (rspOf m0 - BitVec.ofNat 64 F) q.1)
        (off (rspOf m0 - BitVec.ofNat 64 F) q.1) q.2) → Agree st1.data.dmem d2.dmem (s.blocks r) → X d2) :
    Eventually (step1 Host.exe)
      (fun st2 => ∃ g', At2 k m0 F (Out F [] σ0 S m0) (Hp σ0 m0) B
        (fun g' d => (HMal rt σ0 m0 F Q r (padF g') j sz g' d ∧ X d)) g' st2 (rtRel σ0.own)) st1 := by
  obtain ⟨hdf, -, hpk, σ, s, hrt, hperm, hnb, hat⟩ := hF
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hk0 : KeptRel (rtRel σ0.own) m0.dmem st1.data.dmem := hA.kept.trans hk1
  have hrsp1 : rspOf st1.data = frB F m0 + BitVec.ofNat 64 d := by
    rw [show rspOf st1.data = _ from hm.regs .rsp _ hrsp]
    exact hstd.ptr d
  have hb0 := hstd.frame' (k := k) (d := st.data)
  refine Eventually.mono (At2.call hA hm hpc (hmal σ)
    ⟨callee_rtPre_rt (ctx_sub hC hd) hSr (hrsp1.trans (frB_add hC hd)) hk0 hrt, by rw [hrdi]; omega, hdf⟩ rfl
    (σ := σs) (res := [(.rax, j)]) (resM := []) (p := p) (lim := lim) (clim := [(0, 0, d)])
    (cp := []) (Rc := fun a => σ.own a ∨ (scratch st1.data Sr a ∧ ¬InRange (frB F m0) d a) ∨
      (st1.data.dmem.get? a).isNone ∨ False)
    (H' := Hp σ0 m0) (P' := fun g' d => (HMal rt σ0 m0 F Q r (padF g') j sz g' d ∧ X d)) hok ?_) fun st2 h => ⟨_, h⟩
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
    · exact hb.2.2.1 (scratchD hC hd hSr hrsp1 h).1
    · exact h
    · rw [Option.isNone_iff_eq_none.mp h] at hb
      exact absurd hb.2.2.2 (by simp)
  have hrs : ∀ q ∈ r.recs, Same st1.data.dmem st2.data.dmem (off (rspOf m0 - BitVec.ofNat 64 F) q.1)
      (off (rspOf m0 - BitVec.ofNat 64 F) q.1) q.2 := fun q hq i hi => hpost.2.2.2.1 _ fun h => by
      have hj' : q.1 + i < F + 8 := by have := hrec2 q hq; omega
      have ha : off ((rspOf m0 - BitVec.ofNat 64 F)) q.1 + BitVec.ofNat 64 i =
          (rspOf m0 - BitVec.ofNat 64 F) + BitVec.ofNat 64 (q.1 + i) := by
        rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
      rw [ha] at h
      have hfb := frame_byte hC hj'
      rcases h with h | h | h | h
      · exact frame_not_own hC hrt (frame_in hC hj').1 (frame_in hC hj').2 h
      · exact frame_scratchD hC hd hSr hrsp1 hj' (by have := hrecD q hq; omega) h
      · exact h
      · have := hk0.getRt hfb.2.1 hfb.1
        rw [Option.isNone_iff_eq_none.mp h] at this
        cases this
  have hat2 : GAt r st2.data.dmem ((rspOf m0 - BitVec.ofNat 64 F)) s :=
    hat.move (hag.mono fun x hx => List.mem_append_right _ hx) hrs
  obtain ⟨hce, hfr, hal', hbd', hcov⟩ := held_afterD hC hd hSr hBl hBal hA hstd hk1 hrsp1 hrt hpost
    (L := pad ++ s.blocks r) hnb (hbl s hat)
    (X := fun _ => False) (fun _ h => h.elim) (fun _ _ _ _ _ _ h => h) (clim := [(0, 0, d)]) (fun a h => h.elim)
    (inLimD hC hb0 List.mem_cons_self (by omega)) hcv
    (hbd st2.data)
  refine ⟨hce, (fun c hc => by cases hc), hfr, hal', hbd', hcov, ?_⟩
  refine ⟨?_, hX s _ hat hrs (hag.mono fun x hx => List.mem_append_right _ hx)⟩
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

/-- **A call outside the runtime from a cut `A` to `B`**, the callee entered `d` bytes up the frame (`held_pure`
writing no frame range): its contract writes only its scratch stack, keeps the callee-saved registers and the
direction flag. `B` keeps `A`'s first `p` regions; the records lie past the frame's first `d` bytes. -/
theorem held_pureD {l : Label} {Pc : MachineData → Prop} {Qc : MachineData → MachineData → Prop}
    (hspec : Spec (Kraken.label! l) Pc Qc) (hC : Ctx F S [] σ0 m0) (hd : d ≤ F) (hSr : Sr + (F - d) ≤ S)
    {A B : Cut2} {p : Nat} (hBl : B.rs.length ≤ p) (hBal : B.aliases = [])
    {P0 : (Nat → BitVec 64) → MachineData → Prop} {P : (Nat → BitVec 64) → Prop} {r : GRecs}
    {pad : List (BitVec 64 × Nat)} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 F (Out F [] σ0 S m0) (Hp σ0 m0) A P0 g st (rtRel σ0.own)) (hstd : RegsOk F N σ0 S m0 A g)
    {Sy : SState} {st1 : MachineState} (hm : Match (A.envAt k g st.data) Sy st1.data)
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call l B.i)) (hF : Held rt σ0 m0 F P r pad g st1.data)
    (hbl : ∀ s, GAt r st1.data.dmem (rspOf m0 - BitVec.ofNat 64 F) s → BlkIn N A g (pad ++ s.blocks r))
    {σs : List (Nat × Sym)} {res : List (Reg64 × Nat)} {resM : List (Nat × Nat × Nat)}
    {lim : List (Nat × Nat × Nat)}
    (hok : callOk2 σs res resM A B p Sy lim [(0, 0, d)] [] = true)
    (hcv : (A.dirty ++ lim ++ [(0, 0, d)]).all (coveredP σs (exOf res resM) A B N) = true)
    (hrsp : Sy.reg .rsp = some (.ptr 0 (d : Int)))
    (hrec2 : RecsIn F r) (hrecD : ∀ q ∈ r.recs, d ≤ q.1)
    (hbd : ∀ d2, ∀ q ∈ B.bounds,
      (q.1.eval (B.envAt k (gC σs res resM (A.envAt k g st.data) d2) d2)).toNat < q.2)
    (hPc : Pc st1.data)
    (hQc : ∀ d2, Qc st1.data d2 → Saved st1.data d2 ∧
      SameOutside st1.data.dmem d2.dmem (fun a => scratch st1.data Sr a) ∧ d2.df = st1.data.df)
    {Q : (Nat → BitVec 64) → Prop} (hQ : ∀ d2, Qc st1.data d2 → Q (gC σs res resM (A.envAt k g st.data) d2)) :
    Eventually (step1 Host.exe)
      (fun st2 => ∃ g', At2 k m0 F (Out F [] σ0 S m0) (Hp σ0 m0) B (Held rt σ0 m0 F Q r pad) g' st2
          (rtRel σ0.own)) st1 := by
  obtain ⟨hdf, -, hpk, σ, s, hrt, hperm, hnb, hat⟩ := hF
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hk0 : KeptRel (rtRel σ0.own) m0.dmem st1.data.dmem := hA.kept.trans hk1
  have hrsp1 : rspOf st1.data = frB F m0 + BitVec.ofNat 64 d := by
    rw [show rspOf st1.data = _ from hm.regs .rsp _ hrsp]
    exact hstd.ptr d
  have hb0 := hstd.frame' (k := k) (d := st.data)
  obtain ⟨hS0, hS1⟩ := hC.stack
  have hFS := hC.hS
  refine Eventually.mono (At2.call hA hm hpc hspec hPc rfl
    (σ := σs) (res := res) (resM := resM) (p := p) (lim := lim) (clim := [(0, 0, d)])
    (cp := []) (Rc := fun a => scratch st1.data Sr a ∧ ¬InRange (frB F m0) d a)
    (H' := Hp σ0 m0) (P' := Held rt σ0 m0 F Q r pad) hok ?_) fun st2 h => ⟨_, h⟩
  intro st2 hq
  obtain ⟨hsv, hso, hdf2⟩ := hQc st2.data hq
  set E0 := A.envAt k g st.data
  have hhk : HoleKept st1.data st2.data :=
    holeKept_of_entry_rt hso hk0 fun a h => stack_ok hC (scratchD hC hd hSr hrsp1 h).1
  have hrt2 : RtOk rt σ0 m0 σ st2.data := Tables.RtOk.write hrt hso hsv.2 hhk fun a h => by
    have hs := (scratchD hC hd hSr hrsp1 h).1
    refine ⟨fun ho => (hrt.2 a ho).elim (stack_ok hC hs).2 fun hu => ?_, fun l hl t ht he => ?_⟩
    · have := (stack_ok hC hs).1
      unfold Unm at hu
      rw [Option.isNone_iff_eq_none.mp hu] at this
      cases this
    · rw [he] at hs
      exact hC.got l hl t ht hs
  have hag : Agree st1.data.dmem st2.data.dmem (pad ++ s.blocks r) := fun a ha => hso a fun h =>
    (newBlk_byte hC hnb ha).2.2.1 (scratchD hC hd hSr hrsp1 h).1
  have hat2 : GAt r st2.data.dmem (rspOf m0 - BitVec.ofNat 64 F) s :=
    hat.move (hag.mono fun x hx => List.mem_append_right _ hx) fun q hq i hi => hso _ fun h => by
      have hj' : q.1 + i < F + 8 := by have := hrec2 q hq; omega
      have ha : off (rspOf m0 - BitVec.ofNat 64 F) q.1 + BitVec.ofNat 64 i =
          rspOf m0 - BitVec.ofNat 64 F + BitVec.ofNat 64 (q.1 + i) := by
        rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
      rw [ha] at h
      exact frame_scratchD hC hd hSr hrsp1 hj' (by have := hrecD q hq; omega) h
  have hcl := inLimD (E := E0) hC hb0 (List.mem_singleton_self (0, 0, d)) (by omega)
  have hap : ∀ (r' : Nat) (b : BitVec 64) (n' : Nat), E0.regions[r']? = some (b, n') →
      ∀ i < n', ¬(scratch st1.data Sr (b + BitVec.ofNat 64 i) ∧ ¬InRange (frB F m0) d (b + BitVec.ofNat 64 i)) :=
    fun r' b n' hr i hi h => rc_missD hC hd hSr hA hstd hrt hrsp1 hk1 hnb (hbl s hat) r' b n' hr i hi (.inr (.inl h))
  refine ⟨⟨hso.mono fun a h => ?_, fun a h => .inl (scratch_outD hC hd hSr hrsp1 h.1 h.2), hap, Kept.toRel hsv.2,
      hsv.1⟩,
    (fun c hc => by cases hc), fresh2_none hBl, (by rw [hBal]; exact fun q hq => by cases hq), hbd st2.data,
    fun a h => h.elim (fun h => ?_) (fun h => .inr (.inl h)), hdf2.trans hdf, hQ st2.data hq, hpk, σ, s, hrt2, hperm,
    fun x hx => (hnb x hx).kept hsv.2, hat2⟩
  · by_cases hn : InRange (frB F m0) d a
    · exact .inl (hcl a hn)
    · exact .inr (.inl ⟨h, hn⟩)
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

end ProverAsm.Bus.X64.LayoutTables.Limb
