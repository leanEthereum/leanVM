module

public import ProverAsm.Bus.X64.LayoutTables.Recs.Basic
public import ProverAsm.Bus.X64.LayoutTables.Tables.G.Inline
public import ProverAsm.Bus.X64.LayoutTables.Tables.G.Form

/-!
# A frame's records: a new record

A call that hands out new blocks and writes a record of 24 bytes on the frame, RDI pointing to it
(`held_new`: `held_call` taking no record), and the records the code itself makes: `Flushes::default()` written on
the frame (`Held.addFl`), a form whose tree's blocks the code filled (`Held.addForm`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.Recs

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier ProverAsm.Bus.X64.LayoutTables.Term
open ProverAsm.Bus.X64.LayoutTables.Tables (GRecs GAt GShape PadOk coveredP flE)
open ProverAsm.Statement.TranscriptTier (NotOwned)

set_option Elab.async false

@[expose] public section

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr F N : Nat} {σ0 : RtState} {m0 : MachineData}

/-- **A call that hands out blocks and writes a record of 24 bytes on the frame at `o`**, RDI pointing to it, which
the runtime does not take: `held_call` taking no record; the contract's new blocks `bs` (`NewBlocks`) the new
records `r'`'s besides `r`'s. -/
theorem held_new {l : Label} {Pc : RtState → MachineData → Prop} {Qc : RtState → MachineData → MachineData → Prop}
    (hspec : ∀ σ, SpecOrStop (Kraken.label! l) (Pc σ) (Qc σ)) (hC : Ctx F S [] σ0 m0) (hSr : Sr + F ≤ S)
    {A B : Cut2} {p : Nat} (hBl : B.rs.length ≤ p) (hBal : B.aliases = [])
    {P0 : (Nat → BitVec 64) → MachineData → Prop} {P : (Nat → BitVec 64) → Prop} {r r' : GRecs}
    {pad : List (BitVec 64 × Nat)} {padF : (Nat → BitVec 64) → List (BitVec 64 × Nat)} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k m0 F (Out F [] σ0 S m0) (Hp σ0 m0) A P0 g st (rtRel σ0.own))
    (hstd : RegsOk F N σ0 S m0 A g) {Sy : SState} {st1 : MachineState}
    (hm : Match (A.envAt k g st.data) Sy st1.data) (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call l B.i))
    (hF : Held rt σ0 m0 F P r pad g st1.data)
    (hbl : ∀ s, GAt r st1.data.dmem (frB F m0) s → BlkIn N A g (pad ++ s.blocks r))
    {σs : List (Nat × Sym)} {res : List (Reg64 × Nat)} {o : Nat} (ho : o + 24 ≤ F + 8) {lim : List (Nat × Nat × Nat)}
    (hok : callOk2 σs res [] A B p Sy lim [(0, o, o + 24)] [] = true)
    (hcv : (A.dirty ++ lim ++ [(0, o, o + 24)]).all (coveredP σs (exOf res []) A B N) = true)
    (hrsp : Sy.reg .rsp = some (.ptr 0 0)) (hrdi : Sy.reg .rdi = some (.ptr 0 o))
    (hrec : ∀ q ∈ r.recs, q.1 + q.2 ≤ o ∨ o + 24 ≤ q.1) (hrec2 : RecsIn F r)
    (hbd : ∀ d2, ∀ q ∈ B.bounds,
      (q.1.eval (B.envAt k (gC σs res [] (A.envAt k g st.data) d2) d2)).toNat < q.2)
    (hpad : ∀ d2, padF (gC σs res [] (A.envAt k g st.data) d2) = pad)
    (hPc : ∀ σ s, RtOk rt σ0 m0 σ st1.data → σ.live.Perm (pad ++ s.blocks r ++ σ0.live) →
      (∀ x ∈ pad ++ s.blocks r, NewBlk σ0 m0 σ st1.data x.1 x.2) → GAt r st1.data.dmem (frB F m0) s →
      rspOf st1.data = frB F m0 → KeptRel (rtRel σ0.own) m0.dmem st1.data.dmem → st1.data.df = false →
      reg st1.data .rdi = frB F m0 + BitVec.ofNat 64 o → Pc σ st1.data)
    (hQ : ∀ σ s d2, Qc σ st1.data d2 → ∃ σ' bs,
      RtPost rt Sr σ σ' (InRange (reg st1.data .rdi) 24) st1.data d2 ∧ NotOwned σ' [(reg st1.data .rdi, 24)] ∧
      NewBlocks Sr σ σ' st1.data d2 bs ∧ d2.df = false ∧ HoleKept st1.data d2 ∧
      (GAt r d2.dmem (frB F m0) s → ∃ s', GAt r' d2.dmem (frB F m0) s' ∧ (s'.blocks r').Perm (bs ++ s.blocks r)))
    {Q : (Nat → BitVec 64) → Prop} (hQg : ∀ d2, Q (gC σs res [] (A.envAt k g st.data) d2)) :
    Eventually (step1 Host.exe)
      (fun st2 => AtStop st2 ∨ ∃ g', At2 k m0 F (Out F [] σ0 S m0) (Hp σ0 m0) B
        (fun g' d => Held rt σ0 m0 F Q r' (padF g') g' d) g' st2 (rtRel σ0.own)) st1 := by
  have hrdi1 : reg st1.data .rdi = frB F m0 + BitVec.ofNat 64 o := (hm.regs .rdi _ hrdi).trans (hstd.ptr o)
  refine held_call (rk := r) (r' := r') (ws := [(o, 24)]) (Pc := fun σ _ => Pc σ) (Qc := fun σ _ => Qc σ)
    (fun σ _ => hspec σ) hC hSr hBl hBal hA hstd hm hpc hF (by simpa using ho) hok hcv hrsp
    (fun q hq w hw => by rw [List.mem_singleton.mp hw]; exact hrec q hq) hrec2 hbd hpad
    (fun σ s h1 h2 h3 h4 h5 h6 h7 => hPc σ s h1 h2 h3 h4 h5 h6 h7 hrdi1)
    (fun s hat => ⟨s, [], [], hat, .refl _, hbl s hat, fun σ d2 hq => ?_⟩) hQg
  obtain ⟨σ', bs, hpost, hno, hNB, hdf2, hhk, hext⟩ := hQ σ s d2 hq
  exact ⟨σ', bs, _, hpost.give _, fun a h => .inl ⟨(o, 24), List.mem_singleton_self _, by rw [← hrdi1]; exact h⟩,
    fun a h _ => hno a ⟨_, List.mem_singleton_self _, h⟩,
    ⟨[], bs, [], ⟨σ.live, .refl _, hNB.2.2⟩, .refl _, by rw [List.append_nil]⟩,
    fun b hb i hi => ((hNB.1 b hb).2.2 i hi).1.imp_right (Or.imp_right False.elim), hdf2, hhk, fun _ => hext⟩

/-- **The facts with the `Flushes`**, `Flushes::default()` written at the frame's `r.fo`. -/
theorem Held.addFl {P : (Nat → BitVec 64) → Prop} {r : GRecs} {pad : List (BitVec 64 × Nat)} {g : Nat → BitVec 64}
    {d : MachineData} (h : Held rt σ0 m0 F P r pad g d) (hr : r.fl = none)
    (hfl : FlushesAt d.dmem (off (frB F m0) r.fo) {} flE) : Held rt σ0 m0 F P { r with fl := some {} } pad g d := by
  obtain ⟨hdf, hP, hpad, σ, s, hrt, hperm, hnb, ⟨ht, hc, -, hl, hfs⟩⟩ := h
  have hb : GShape.blocks { r with fl := some {} } { s with fl := flE } = GShape.blocks r s := by
    simp [GShape.blocks, hr, flE, FlushesShape.blocks, FormssShape.blocks, Buf.block]
  refine ⟨hdf, hP, hpad, σ, { s with fl := flE }, hrt, ?_, ?_, ht, hc, fun f hf => ?_, hl, hfs⟩
  · rw [hb]
    exact hperm
  · rw [hb]
    exact hnb
  · obtain rfl := Option.some.inj hf
    exact ⟨hfl, show 24 * 0 < 2 ^ 63 by decide, show 24 * 0 < 2 ^ 63 by decide⟩

/-- **A form on the frame becomes a record**: its tree's blocks move from the blocks the code is filling to the
record's. -/
theorem Held.addForm {P : (Nat → BitVec 64) → Prop} {r : GRecs} {pad pad' : List (BitVec 64 × Nat)}
    {g : Nat → BitVec 64} {d : MachineData} (h : Held rt σ0 m0 F P r pad g d) {o : Nat} {f : FormRs}
    {t : Option Node} (hp : pad.Perm (formBlocks t ++ pad')) (hf : FormAt d.dmem (off (frB F m0) o) f t)
    (hz : o ∈ r.hz → HeightsAt d.dmem (off (frB F m0) o) 1 0 := by intro h; exact absurd h (by decide)) :
    Held rt σ0 m0 F P { r with fs := r.fs ++ [(o, f)] } pad' g d := by
  obtain ⟨hdf, hP, hpad, σ, s, hrt, hperm, hnb, hat⟩ := h
  obtain ⟨hat', he⟩ := hat.push hf hz
  have hall : (pad' ++ GShape.blocks { r with fs := r.fs ++ [(o, f)] }
      { s with forms := s.forms ++ [t] }).Perm (pad ++ s.blocks r) := by
    rw [he]
    refine List.perm_iff_count.mpr fun a => ?_
    have := hp.count_eq a
    simp only [List.count_append] at this ⊢
    omega
  exact ⟨hdf, hP, fun x hx => hpad x (hp.mem_iff.mpr (List.mem_append_right _ hx)), σ,
    { s with forms := s.forms ++ [t] }, hrt, hperm.trans (hall.append_right σ0.live).symm,
    fun x hx => hnb x (hall.mem_iff.mp hx), hat'⟩

end

end

end ProverAsm.Bus.X64.LayoutTables.Recs
