module

public import ProverAsm.Bus.X64.LayoutTables.Tables.A.Lab
public import ProverAsm.Bus.X64.LayoutTables.Tables.A.Kit
public import ProverAsm.Bus.X64.LayoutTables.ContractCallees
public import ProverAsm.Bus.X64.LayoutTables.Tables.G.Form

/-!
# `tables`' phase A: `size_hint` of the names' chain

`a_hint`: a call of the chain's `size_hint` (`ColumnsHintSpec`) from a cut of A, the chain at the frame's 456
(`iterW`, `ColumnsIterAt`), the result at the frame's 1416: A's records with the result's three words besides
(`hintWs`, `(136, Some(136))`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier
open ProverX64V3Clmul.Verifier.LayoutTables

set_option Elab.async false

@[expose] public section

/-- `size_hint`'s result as frame words: `(136, Some(136))` at the frame's 1416. -/
def hintWs : List (Nat × Nat) := [(1416, 136), (1424, 1), (1432, 136)]

theorem hint_n : keccakColumnsRs.length - 1 = 136 := by rw [keccakColumnsRs_length]

/-- The chain's words, `iterW`'s: offset `456 + 8 i`, 8 bytes. -/
theorem iterW_get : ∀ i (h : i < 16), iterW[i]'(by simp [iterW]; omega) =
    ⟨0, 456 + 8 * i, 8, [Sym.lit 1, .lit 0, .lit 30, .lit 1, .lit 0, .lit 27, .lit 1, .label inL, .lit 2, .lit 0,
        .lit 25,
      .label keccakHeadLabel, .bin .add .W64 (.label keccakHeadLabel) (.lit 288), .lit 1, .lit 0, .lit 36][i]'(by
        simp; omega)⟩ := by
  decide +kernel

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {m0 : MachineData}

/-- **A call of the chain's `size_hint`** from a cut `A` of A to `B`: `a_call` with the result's words a record. -/
theorem a_hint (hhint : ColumnsHintSpec) (hSh : columnsHintStack + 2064 ≤ S) (hpre : TablesPreI rt S σ0 m0)
    {A B : Cut2} (hA0 : Std0 A = true) (hB0 : Std0 B = true) (hAr : A.rs.take 10 = rsGb false) {p : Nat}
    (hp10 : 10 ≤ p) (hBr : B.rs = A.rs.take p) (hAl : LabsOk A = true) (hBal : B.aliases = [])
    (hBb : B.bounds = alignedG) (hbn : BornG A = true)
    {P0 : (Nat → BitVec 64) → MachineData → Prop} {r : ARecs} {pad : List (BitVec 64 × Nat)} {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtT k S σ0 m0 A P0 g st) {Sy : SState} {st1 : MachineState}
    (hm : Match (A.envAt k g st.data) Sy st1.data)
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call columnsHintLabel B.i))
    (hF : AFacts rt σ0 m0 r pad g st1.data)
    {σs : List (Nat × Sym)} {lim : List (Nat × Nat × Nat)}
    (hok : callOk2 σs [] [] A B p Sy lim [(0, 1416, 1440)] [] = true)
    (hcv : (A.dirty ++ lim ++ [(0, 1416, 1440)]).all (coveredP σs (exOf [] []) A B p) = true)
    (hrsp : Sy.reg .rsp = some (.ptr 0 0)) (hrdi : Sy.reg .rdi = some (.ptr 0 1416))
    (hrsi : Sy.reg .rsi = some (.ptr 0 456)) (hit : iterW.all (hasWord A Sy) = true)
    (hrec : ∀ q ∈ r.recs, q.1 + q.2 ≤ 1416 ∨ 1440 ≤ q.1) (hrec2 : ∀ q ∈ r.recs, q.1 + q.2 ≤ 2072)
    (hbl : ∀ s, AAt r st1.data.dmem (fr0 m0) s → ∀ j ∈ A.born, ∀ b sz, (A.regions g)[j]? = some (b, sz) →
      ∀ i < sz, InRegions (pad ++ s.blocks r) (b + BitVec.ofNat 64 i))
    {Q : (Nat → BitVec 64) → Prop} (hQ : ∀ d2, Q (gC σs [] [] (A.envAt k g st.data) d2))
    (hg : ∀ d2 j, (j = 17 ∨ j = 22 ∨ j = 46) → gC σs [] [] (A.envAt k g st.data) d2 j = g j :=
      by exact fun _ _ _ => rfl) :
    Eventually (step1 Host.exe)
      (fun st2 => AtStop st2 ∨ ∃ g', AtT k S σ0 m0 B
        (fun g' d => AFacts rt σ0 m0 { r with ws := r.ws ++ hintWs } pad g' d ∧ Q g') g' st2) st1 := by
  have hS : 2064 ≤ S := by unfold columnsHintStack at hSh; omega
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  set E0 := A.envAt k g st.data with hE0
  have hb0 : E0.regions[0]? = some (fr0 m0, 2072) := frame_region hA hA0
  have hbase : E0.base 0 = fr0 m0 := Env.base_eq hb0
  have hptr : ∀ o : Nat, (Sym.ptr 0 o).eval E0 = fr0 m0 + BitVec.ofNat 64 o := fun o => by
    show E0.base 0 + BitVec.ofInt 64 (o : Int) = _
    rw [BitVec.ofInt_natCast, hbase]
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hk0 : KeptRel (rtRel σ0.own) m0.dmem st1.data.dmem := hA.kept.trans hk1
  have hrsp1 : rspOf st1.data = fr0 m0 := by
    rw [show rspOf st1.data = _ from hm.regs .rsp _ hrsp]
    show E0.base 0 + BitVec.ofInt 64 0 = _
    rw [hbase]
    exact BitVec.add_zero _
  have hrdi1 : reg st1.data .rdi = fr0 m0 + BitVec.ofNat 64 1416 := (hm.regs .rdi _ hrdi).trans (hptr 1416)
  have hrsi1 : reg st1.data .rsi = fr0 m0 + BitVec.ofNat 64 456 := (hm.regs .rsi _ hrsi).trans (hptr 456)
  have hfr : (fr0 m0).toNat = (rspOf m0).toNat - 2064 := rsp_sub (by omega)
  -- the chain's words
  have hq288 : (Kraken.label! keccakHeadLabel).toBitVec.toNat + 288 < 2 ^ 64 :=
    hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.1
  have hiter : ColumnsIterAt st1.data.dmem (reg st1.data .rsi) (Kraken.label! inL).toBitVec
      (Kraken.label! keccakHeadLabel).toBitVec := by
    intro i hi
    have hw := List.all_eq_true.mp hit _ (List.getElem_mem (l := iterW) (n := i) (by simp [iterW]; omega))
    rw [iterW_get i hi] at hw
    have := usize_has (w := ⟨0, 456 + 8 * i, 8, _⟩) hA hm hw hb0 (by simp only; omega)
    rw [hrsi1, off, BitVec.add_assoc, ← BitVec.ofNat_add]
    convert this using 2
    interval_cases i <;> first
      | rfl
      | (show _ = ((Kraken.label! keccakHeadLabel).toBitVec + BitVec.ofNat 64 288).toNat
         rw [BitVec.toNat_add, BitVec.toNat_ofNat, show 288 % 2 ^ 64 = 288 from rfl, Nat.mod_eq_of_lt hq288]; rfl)
  -- a frame byte of the result's: the caller's, apart from the GOT slots
  have hres : ∀ {a}, InRange (reg st1.data .rdi) 24 a → Mine σ0 S m0 a ∧
      ∀ l ∈ runtimeSyms, ∀ t < 8, a ≠ gotAddr l + BitVec.ofNat 64 t := fun {a} h => by
    rw [hrdi1, inRange_iff (by rw [frame_off hpre hS (by omega)]; omega), frame_off hpre hS (by omega)] at h
    obtain ⟨h1, -, h3⟩ := frame_byte hpre hS (a := a) (by omega) (by omega)
    exact ⟨h1, h3⟩
  have hws : ∀ w ∈ [(1416, 24)], w.1 + w.2 ≤ 2064 := fun w hw => by
    rw [List.mem_singleton.mp hw]; decide
  have hrecw : ∀ q ∈ r.recs, ∀ w ∈ [(1416, 24)], q.1 + q.2 ≤ w.1 ∨ w.1 + w.2 ≤ q.1 := fun q hq w hw => by
    simp only [List.mem_singleton] at hw; subst hw; exact hrec q hq
  have hPc : ∀ σ (s : AShape), RtOk rt σ0 m0 σ st1.data →
      σ.live.Perm ((pad ++ s.blocks r) ++ σ0.live) → (∀ x ∈ pad ++ s.blocks r, NewBlk σ0 m0 σ st1.data x.1 x.2) →
      AAt r st1.data.dmem (fr0 m0) s → rspOf st1.data = fr0 m0 → KeptRel (rtRel σ0.own) m0.dmem st1.data.dmem →
      st1.data.df = false →
      ColumnsHintPre (Kraken.label! inL).toBitVec (Kraken.label! keccakHeadLabel).toBitVec st1.data ∧
        RtOk rt σ0 m0 σ st1.data ∧ st1.data.df = false := fun σ s hrt _ _ _ _ _ hdf => by
    refine ⟨⟨rtPre_callee_stackOk_rt (pre_rt hpre) hSh hrsp1 hk0, hiter,
      hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1, hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.1, hq288,
          fun i hi => ?_, ?_, ?_, ?_⟩, hrt, hdf⟩
    · rw [hrdi1, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hk0.getRt (frame_mine hpre hS (j := 1416 + i) (by omega)).not_own0
          (frame_mine hpre hS (j := 1416 + i) (by omega)).1
    · rw [hrdi1]; exact frame_offStack_callee hpre hSh hrsp1 (by omega) (by omega) (by omega)
    · rw [hrdi1, hrsi1]; unfold Apart; rw [frame_off hpre hS (by omega), frame_off hpre hS (by omega)]; omega
    · rw [hrsi1]; exact frame_offStack_callee hpre hSh hrsp1 (by omega) (by omega) (by omega)
  refine a_call (l := columnsHintLabel) (padF := fun _ => pad) (rk := r) (r' := { r with ws := r.ws ++ hintWs })
    (ws := [(1416, 24)]) (σs := σs) (res := [])
    (Pc := fun σ _ m => ColumnsHintPre (Kraken.label! inL).toBitVec (Kraken.label! keccakHeadLabel).toBitVec m ∧
      RtOk rt σ0 m0 σ m ∧ m.df = false)
    (Qc := fun σ _ m m' => ColumnsHintPost m m' ∧ RtOk rt σ0 m0 σ m ∧ m.df = false)
    (fun σ _ m hP => (hhint _ _ m hP.1).mono fun _ h => .inl ⟨h.1, h.2.1, h.2.2, hP.2⟩)
    hSh hpre hA0 hB0 hAr hp10 hBr hAl hBal hBb hbn hA hm hpc hF hws hok hcv hrsp hrecw hrec2 hg (fun _ => rfl)
    hPc (fun s hat => ⟨s, [], [], hat, ?_, ?_, fun σ d2 hq => ?_⟩) (Q := Q) hQ
  · rw [List.nil_append, List.nil_append]
  · intro j hj b sz hb i hi
    have := hbl s hat j hj b sz hb i hi
    rwa [List.nil_append]
  obtain ⟨⟨hsav, h0, h8, h16, hso, hdf2⟩, hrt, hdf⟩ := hq
  have hsafe : ∀ a, (scratch st1.data columnsHintStack a ∨ InRange (reg st1.data .rdi) 24 a) → Safe σ a :=
    fun a h => h.elim (fun h => safe_stack hpre hrt (rtPre_callee_scratch (pre_rt hpre) hSh hrsp1 h).2.1)
      fun h => ⟨(hres h).1.not_own hrt, (hres h).2⟩
  have hhk : HoleKept st1.data d2 := holeKept_of_entry_rt hso hk0 fun a h =>
    h.elim (fun h => rtPre_stack_ok (pre_rt hpre) (rtPre_callee_scratch (pre_rt hpre) hSh hrsp1 h).2.1)
      fun h => ⟨(hres h).1.1, (hres h).1.not_own0⟩
  have hrt2 := RtOk.write hrt hso hsav.2 hhk hsafe
  refine ⟨σ, [], InRange (reg st1.data .rdi) 24, RtPost.give _
      ⟨saved_rt _ (R := σ.own) hsav.toRel fun _ h => .inl h, hrt2.1.1, hrt2.1.2.1,
      hso.mono fun a h => h.elim (fun h => .inr (.inl h)) (fun h => .inr (.inr (.inl h))),
      fun a h => .inl h, hrt2.1.2.2, ⟨rfl, rfl⟩⟩,
    fun a h => .inl ⟨_, List.mem_singleton_self _, by rw [← hrdi1]; exact h⟩,
    fun a h _ => (hres h).1.not_own hrt, ⟨[], [], [], ⟨σ.live, by simp, by simp⟩, by simp, by simp⟩,
    fun b hb => by simp at hb, by rw [hdf2, hdf], hhk, fun _ hat2 => ⟨_, ⟨hat2.1, hat2.2.1, hat2.2.2.1, fun q hq => ?_⟩,
      by simp [AShape.blocks]⟩⟩
  rcases List.mem_append.mp hq with hq | hq
  · exact hat2.2.2.2 q hq
  · simp only [hintWs, List.mem_cons, List.not_mem_nil, or_false] at hq
    rw [hint_n] at h0 h16
    have e : ∀ o, off (fr0 m0) (1416 + o) = off (reg st1.data .rdi) o := fun o => by
      rw [hrdi1, off, off, BitVec.add_assoc, ← BitVec.ofNat_add]
    rcases hq with rfl | rfl | rfl
    · show UsizeAt _ (fr0 m0 + BitVec.ofNat 64 1416) 136
      rw [← hrdi1]; exact h0
    · rw [show (1424, 1).1 = 1416 + 8 from rfl, e 8]; exact h8
    · rw [show (1432, 136).1 = 1416 + 16 from rfl, e 16]; exact h16

/-- **`size_hint`'s result words hold** at a cut whose records have them: a walk after the call starts with them. -/
theorem hint_known {c : Cut2} {r : ARecs} {pad : List (BitVec 64 × Nat)} {g : Nat → BitVec 64} {st : MachineState}
    {Q : (Nat → BitVec 64) → Prop}
    (hA : AtT k S σ0 m0 c (fun g d => AFacts rt σ0 m0 r pad g d ∧ Q g) g st) (hc : Std0 c = true)
    (hws : ∀ q ∈ hintWs, q ∈ r.ws) : ∀ w ∈ hintW, ∀ i < w.n,
      st.data.dmem.get? ((c.envAt k g st.data).base w.r + BitVec.ofNat 64 (w.off + i)) =
        some (byteOf (w.v.eval (c.envAt k g st.data)) i) := by
  obtain ⟨⟨-, -, σ, s, -, -, -, hat⟩, -⟩ := hA.p
  have hbase : (c.envAt k g st.data).base 0 = fr0 m0 := Env.base_eq (frame_region hA hc)
  have key : ∀ o v, (o, v) ∈ hintWs → ∀ i < 8, st.data.dmem.get? ((c.envAt k g st.data).base 0 +
      BitVec.ofNat 64 (o + i)) = some (byteOf (BitVec.ofNat 64 v) i) := fun o v hq i hi => by
    have hu := hat.2.2.2 _ (hws _ hq)
    have := bytes_of_usizeAt hu i hi
    rw [off, BitVec.add_assoc, ← BitVec.ofNat_add] at this
    rw [hbase]
    exact this
  intro w hw i hi
  simp only [hintW, List.mem_cons, List.mem_nil_iff, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact key 1416 136 (by simp [hintWs]) i hi
  · exact key 1424 1 (by simp [hintWs]) i hi
  · exact key 1432 136 (by simp [hintWs]) i hi

end

end

end ProverAsm.Bus.X64.LayoutTables.Tables
