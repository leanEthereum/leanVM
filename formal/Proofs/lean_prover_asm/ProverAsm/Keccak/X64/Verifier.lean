module

public import Elf.X64.Sym.Cfg.Acc
public import Elf.X64.Sym.WalkIn
public import ProverAsm.Keccak.X64.Scalar
public import ProverAsm.Keccak.X64.Verifier.WalksA
public import ProverAsm.Keccak.X64.Verifier.WalksB

/-!
# The verifier's `keccak_f` meets its contract

`keccakF_specIn`: `verifier::hash::keccak_f`, placed anywhere in the program, from its entry, with
its stack of `fsz` bytes, the round constants and the 200 bytes at RDI as `Scalar.PreAt fsz` asks,
returns with those bytes Keccak-f[1600] of their lanes, having written only them and its stack, the
callee-saved registers and the direction flag kept; each step reads only its frame, the state and
the round constants (`keccakFRdAt fsz`) and writes only its frame and the state (`keccakFWrAt fsz`).
`keccakF_run'`s statement is `Scalar`'s with this stack; the model is `Scalar`'s.

The run, by its cuts (`Verifier.Cut`): the pushes' walk to `pro` (`pro_edge`, the round constants
becoming region 2), the prologue's to the loop's head (`head0_edge`), then from each head the walk to
the next, a round further (`turn_edge`), until the last turn returns (`exit_post`); `Cfg.specAcc`
chains the heads by the rounds left. Up to the loop the walks write only the frame (`Xp`), so that the
loop's head reads the entry's state.
-/

namespace ProverAsm.Keccak.X64.Verifier

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Model.Keccak
open ProverAsm.Statement ProverAsm.Statement.Keccak
open LeanVM.Parameters LeanVM.Semantics LeanVM.Fast.Keccak
open ProverX64V3Clmul.Verifier.HashKeccakF
open Scalar (lanesNF lanesG afterRounds afterRounds_succ afterRounds_24 inputOf rcAt modelRound exitV Xf
  PreAt PostAt DoneAt keccakFRdAt keccakFWrAt)

public section

theorem entry_label :
    ProverX64V3Clmul.Verifier.HashKeccakF.code[0]? = some (.label verifierKeccakFSym) :=
  rfl

section
variable [Host] {k : Nat} {m0 : MachineData}

/-- The state's bytes at RDI are the entry's while the walks write only the frame. -/
theorem state_kept (hpre : PreAt fsz m0) {g : Nat → BitVec 64} (hf : Fixed m0 fsz g) {d : DataMem}
    (hfr : SameOutside m0.dmem d (Xp g)) : bytesOf d (reg m0 .rdi) 200 = bytesOf m0.dmem (reg m0 .rdi) 200 := by
  obtain ⟨-, hsnw, -⟩ := Scalar.pre_stack hpre
  obtain ⟨-, hrnw, hap⟩ := Scalar.pre_state hpre
  refine List.map_congr_left fun i hi => ?_
  rw [List.mem_range] at hi
  have hp : (reg m0 .rdi + BitVec.ofNat 64 i).toNat = (reg m0 .rdi).toNat + i :=
    toNat_add_ofNat _ _ (by unfold NoWrap at hrnw; omega)
  rw [hfr _ fun h => ?_]
  unfold Xp at h
  rw [Scalar.frame_eq hf] at h
  exact Scalar.not_inRange_of_apart (a := reg m0 .rdi) (n := 200) (n' := fsz)
    (by unfold NoWrap at hsnw ⊢; omega) (by unfold Apart at hap ⊢; omega) (by omega) (by omega) h

/-- **The pushes**: the entry's leaf, by `ProChk`, is at `pro`, the round constants region 2. -/
theorem pro_edge {st' : MachineState} {S : SState} (hpre : PreAt fsz m0)
    (hA : At k m0 fsz entry Xp (fun _ _ => True) (fixedG m0 fsz) ⟨m0, Host.addrOf k⟩)
    (hm : Match (entry.envAt k (fixedG m0 fsz) m0) S st'.data)
    (hpc : st'.pc = Host.addrOf (k + pro.i)) (hc : ProChk S) :
    At k m0 fsz pro Xp (ProFact m0) (gOf σP (entry.envAt k (fixedG m0 fsz) m0)) st' := by
  set E := entry.envAt k (fixedG m0 fsz) m0
  have hfx : σP.all (fun q => decide (18 ≤ q.1)) = true := rfl
  have hg : ∀ i < 18, gOf σP E i = fixedG m0 fsz i := fun i hi => by
    simp only [gOf, fixed_sv hfx hi]
    rfl
  have hg18 : gOf σP E 18 = rcAt := rfl
  refine hA.next hm hpc hc (Scalar.fresh_table hpre (B := pro) rfl (hg 17 (by decide))
      ((hg 5 (by decide)).trans (fixedG_reg m0 fsz .rdi)) hg18) (Scalar.alias_ok rfl rfl hg18)
    (fun q hq => by cases hq) (fun a ha => ?_) ⟨hg18, hm.df⟩
  unfold Xp
  rw [hg 17 (by decide)]
  rcases ha with ha | ha
  · exact ha
  · have hr : E.regions[0]? = some (fixedG m0 fsz 17, fsz + 8) := rfl
    have := hA.wf.noWrap 0 _ _ hr
    exact inLim_single hr (by unfold NoWrap; omega) ha

/-- **The loop's entry**: the prologue's leaf, by `EntryChk`, is at the head before the first round,
the lanes the entry's state, the copied round constants the table's. -/
theorem head0_edge {g : Nat → BitVec 64} {st st' : MachineState} {S : SState} {σ : List (Nat × Sym)}
    (hpre : PreAt fsz m0) (hA : At k m0 fsz pro Xp (ProFact m0) g st)
    (hm : Match (pro.envAt k g st.data) S st'.data)
    (hpc : st'.pc = Host.addrOf (k + (head 0).i)) (hc : EntryChk σ S) :
    At k m0 fsz (head 0) (Xf fsz) (Fact m0 0) (gOf σ (pro.envAt k g st.data)) st' := by
  obtain ⟨hok, h18, hld, hrc⟩ := hc
  obtain ⟨hg18, hdf⟩ := hA.p
  set E := pro.envAt k g st.data
  have hfx : σ.all (fun q => decide (18 ≤ q.1)) = true := by
    simp only [edgeOk, Bool.and_eq_true] at hok
    exact hok.1.1.1.1.1.1
  have hg : ∀ i < 18, gOf σ E i = g i := fun i hi => by
    simp only [gOf, fixed_sv hfx hi]
    rfl
  have hg18' : gOf σ E 18 = g 18 := by
    simp only [gOf, sv, h18, Option.getD_none]
    rfl
  have hE1 : E.base 1 = reg m0 .rdi := by
    simp only [Env.base]
    exact Scalar.rdi_eq hA.fixed
  have hb2 : E.base 2 = rcAt := (Scalar.cut_base2 (c := pro) rfl _ _ _).trans hg18
  have hl : lanesG (gOf σ E) = inputOf m0 := by
    apply Vector.ext
    intro i h
    have hv := NativeRustcX64.KeccakF.load_lane (env := E) (r := 1) h
    rw [hE1, show E.mem0 = st.data.dmem from rfl, state_kept hpre hA.fixed hA.frame, lane_eq _ _ h] at hv
    simp only [lanesG, Vector.getElem_ofFn, gOf, hld i h, Sym.eval]
    rw [hv, UInt64.ofBitVec_toBitVec]
    rfl
  have htab : BytesAt E.mem0 (E.base 2) Statement.Keccak.rcBytes := by
    rw [hb2]
    exact Scalar.table_kept hpre hA.fixed (hA.frame.mono fun _ h => .inl h)
  have hrc' : ∀ i < 24, gOf σ E (rcG i) = (keccakRC.getD i 0).toBitVec := fun i hi => by
    simp only [gOf, hrc i hi, Sym.eval]
    exact NativeRustcX64.KeccakF.load_rc htab hi
  exact hA.next hm hpc hok (fresh_none (le_of_eq rfl)) (Scalar.alias_ok (c := head 0) rfl rfl (hg18'.trans hg18))
    (fun q hq => by cases hq)
    (fun a ha => Scalar.xf_of_lim rfl hA.wf (hg 17 (by decide)) (hg 5 (by decide)) (ha.imp_left .inl))
    ⟨by decide, hg18'.trans hg18, hrc', hl, hm.df.trans hdf⟩

/-- The model's round `j` from a head, its round constant the ghost's, its parities the lanes'. -/
theorem rel_vModel {E : Env} {j : Nat} (hrc : E.vars (rcG j) = (keccakRC.getD j 0).toBitVec) :
    Rel E (.atom (.var (rcG j))) (keccakRC.getD j 0) ∧
      ∀ x (h : x < 5), Rel E (parities (nfOps .zero) lanesNF)[x] (parities u64Ops (lanesG E.vars))[x] :=
  ⟨hrc, rel_parities E Scalar.rel_lanesNF .zero⟩

/-- **A turn**: from the head before round `j`, a leaf `RoundChk` passes is at the head before
round `j + 1`. -/
theorem turn_edge {j : Nat} {g : Nat → BitVec 64} {st st' : MachineState} {S : SState}
    {σ : List (Nat × Sym)} (hA : At k m0 fsz (head j) (Xf fsz) (Fact m0 j) g st)
    (hm : Match ((head j).envAt k g st.data) S st'.data) (hpc : st'.pc = Host.addrOf (k + (head (j + 1)).i))
    (hc : RoundChk σ j S) (hj : j + 1 < 24) :
    At k m0 fsz (head (j + 1)) (Xf fsz) (Fact m0 (j + 1)) (gOf σ ((head j).envAt k g st.data)) st' := by
  obtain ⟨hok, h18, hrcl, hnf⟩ := hc
  obtain ⟨-, hg18, hrc, hlanes, hdf⟩ := hA.p
  set E := (head j).envAt k g st.data
  have hfx : σ.all (fun q => decide (18 ≤ q.1)) = true := by
    simp only [edgeOk, Bool.and_eq_true] at hok
    exact hok.1.1.1.1.1.1
  have hg : ∀ i < 18, gOf σ E i = g i := fun i hi => by
    simp only [gOf, fixed_sv hfx hi]
    rfl
  have hg18' : gOf σ E 18 = g 18 := by
    simp only [gOf, sv, h18, Option.getD_none]
    rfl
  have hrc' : ∀ i < 24, gOf σ E (rcG i) = g (rcG i) := fun i hi => by
    simp only [gOf, sv, hrcl i hi, Option.getD_none]
    rfl
  obtain ⟨hR, hP⟩ := rel_vModel (E := E) (hrc j (by omega))
  have hl : lanesG (gOf σ E) = roundLanes (lanesG g) (keccakRC.getD j 0) :=
    Scalar.lanes_of_nfRound hR hP hnf
  exact hA.next hm hpc hok (fresh_none (le_of_eq rfl)) (Scalar.alias_ok (c := head (j + 1)) rfl rfl (hg18'.trans hg18))
    (fun q hq => by cases hq) (fun a ha => Scalar.xf_of_lim rfl hA.wf (hg 17 (by decide)) (hg 5 (by decide)) ha)
    ⟨hj, hg18'.trans hg18, fun i hi => (hrc' i hi).trans (hrc i hi),
      by rw [hl, hlanes, afterRounds_succ _ (by omega)], hm.df.trans hdf⟩

/-- **The return**: from the head before the last round, a `ret` leaf `ExitChk` passes returns with
the state's 200 bytes Keccak-f[1600] of the entry's, having written only them and the frame. -/
theorem exit_post {g : Nat → BitVec 64} {st st' : MachineState} {S : SState}
    (hA : At k m0 fsz (head 23) (Xf fsz) (Fact m0 23) g st)
    (hm : Match ((head 23).envAt k g st.data) S st'.data)
    (hpc : st'.pc = Int64.ofBitVec ((Sym.var 16).eval ((head 23).envAt k g st.data))) (hc : ExitChk S) :
    DoneAt fsz m0 st' := by
  obtain ⟨hx, hlanes⟩ := hc
  obtain ⟨h1, h2, h3, h4⟩ := hA.exit hm hpc hx
  obtain ⟨-, -, hrc, hl, hdf⟩ := hA.p
  set E := (head 23).envAt k g st.data
  have hreg : E.regions = [(g 17, fsz + 8), (g 5, 200), (g 18, 192)] := Scalar.cut_regions rfl _ _ _
  obtain ⟨hR, hP⟩ := rel_vModel (E := E) (j := 23) (hrc 23 (by decide))
  have hout : roundLanes (lanesG E.vars) (keccakRC.getD 23 0) = keccakF1600 (inputOf m0) := by
    rw [show E.vars = g from rfl, hl, ← afterRounds_succ _ (by decide), afterRounds_24]
  have hnw0 : NoWrap (g 17) fsz := by
    have := hA.wf.noWrap 0 _ _ (show E.regions[0]? = _ by rw [hreg]; rfl)
    unfold NoWrap
    omega
  have hnw1 : NoWrap (g 5) 200 := hA.wf.noWrap 1 _ _ (show E.regions[1]? = _ by rw [hreg]; rfl)
  refine ⟨h1, h2, ⟨?_, ?_, h3⟩, hm.df.trans hdf⟩
  · rw [← Scalar.rdi_eq hA.fixed]
    exact Scalar.exit_bytes hm (by rw [hreg]; rfl) (fun j hj => (hlanes j hj).1) fun j hj => by
      rw [Scalar.lane_of_nfRound hR hP hj (hlanes j hj).2, hout]
  · refine h4.mono fun q hq => ?_
    rw [← Scalar.frame_eq hA.fixed, ← Scalar.rdi_eq hA.fixed]
    exact Scalar.exit_frame (show E.regions[0]? = _ by rw [hreg]; rfl)
      (show E.regions[1]? = _ by rw [hreg]; rfl) hnw0 hnw1 hq

/-- **From a head**: the machine returns, or reaches the next head, a round further, each step
within `keccakFRdAt fsz` and `keccakFWrAt fsz`. -/
theorem head_step (hp : Placed code k) {j : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At k m0 fsz (head j) (Xf fsz) (Fact m0 j) g st) :
    Eventually (step1Acc (keccakFRdAt fsz m0) (keccakFWrAt fsz m0) Host.exe) (fun st' => DoneAt fsz m0 st' ∨
      ∃ j' g', At k m0 fsz (head j') (Xf fsz) (Fact m0 j') g' st' ∧ 24 - j' < 24 - j) st := by
  have hj := hA.p.1
  obtain ⟨hRd, hWr⟩ := Scalar.cut_in (c := head j) rfl rfl hA.fixed hA.p.2.1 st.data _
  by_cases h23 : j < 23
  · have hw : run code (jumpTable code) cuts 62 (head j).S = some [⟨[], if j ≤ 11 then outA j else outB j, .at 62⟩] := by
      split
      · exact runA j (Nat.zero_le _) (by omega)
      · exact runB j (by omega) h23
    have hc : RoundChk (if j ≤ 11 then σA j else σB j) j (if j ≤ 11 then outA j else outB j) := by
      split
      · exact chkA j (Nat.zero_le _) (by omega)
      · exact chkB j (by omega) h23
    refine At.walkAcc hp hA hw (by simp [AllOf, Stop.RetOk]) hRd hWr ⟨fun st' ⟨hm, _, hpc⟩ => ?_, trivial⟩
    exact .done _ (.inr ⟨_, _, turn_edge hA hm hpc hc (by omega), by omega⟩)
  · obtain rfl : j = 23 := by omega
    exact At.walkAcc hp hA runBX (by simp [AllOf, Stop.RetOk]) hRd hWr
      ⟨fun st' ⟨hm, _, hpc⟩ => .done _ (.inl (exit_post hA hm hpc chkX)), trivial⟩

/-- **The verifier's `keccak_f`'s run**: from its entry, in a state `PreAt fsz` describes, the machine
returns as `DoneAt fsz` says, each step within `keccakFRdAt fsz` and `keccakFWrAt fsz`. -/
theorem keccakF_run (hp : Placed code k) (hpre : PreAt fsz m0) :
    Eventually (step1Acc (keccakFRdAt fsz m0) (keccakFWrAt fsz m0) Host.exe) (DoneAt fsz m0)
      ⟨m0, Kraken.label! verifierKeccakFSym⟩ := by
  rw [hp.label entry_label, Nat.add_zero]
  have hA : At k m0 fsz entry Xp (fun _ _ => True) (fixedG m0 fsz) ⟨m0, Host.addrOf k⟩ :=
    At.entry (Scalar.wf_entry hpre).toWFRo trivial
  obtain ⟨hRd, hWr⟩ := Scalar.entry_in (m0 := m0) hA.fixed m0 _
  refine At.walkAcc hp hA runE (by simp [AllOf, Stop.RetOk]) hRd hWr ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  have hP := pro_edge hpre hA hm hpc chkP
  obtain ⟨hRd, hWr⟩ := Scalar.cut_in (c := pro) rfl rfl hP.fixed hP.p.1 st1.data _
  refine At.walkAcc hp hP runP (by simp [AllOf, Stop.RetOk]) hRd hWr ⟨fun st2 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  have h0 := head0_edge hpre hP hm hpc chkE
  exact Cfg.specAcc (node := head) (X := fun _ => Xf fsz) (fact := Fact m0) (μ := fun j _ _ => 24 - j)
    (fun _ _ _ h => head_step hp h) h0

/-- **The verifier's `keccak_f` meets its contract, its accesses confined**, placed anywhere in the
program: `PreAt fsz` and `Statement.Keccak.KeccakFPost`'s return with this stack, each step reading
only `keccakFRdAt fsz` and writing only `keccakFWrAt fsz` of the entry state. -/
theorem keccakF_specIn (hp : Placed code k) (hpre : PreAt fsz m0) :
    Eventually (Runtime.step1In Host.exe (keccakFRdAt fsz m0) (keccakFWrAt fsz m0))
      (Runtime.RetOf (fun m m' => BytesAt m'.dmem (reg m .rdi)
          (Transcript.lanesBytes (keccakF1600 (lanesOf (bytesOf m.dmem (reg m .rdi) 200)))) ∧
        FrameDf fsz (InRange (reg m .rdi) 200) m m') m0)
      ⟨m0, Kraken.label! verifierKeccakFSym⟩ :=
  ((keccakF_run hp hpre).monoR fun _ ⟨h1, h2, ⟨h3, h4⟩, hdf⟩ => ⟨h1, h2, h3, h4, hdf.trans hpre.1⟩).toIn

end

end

end ProverAsm.Keccak.X64.Verifier
