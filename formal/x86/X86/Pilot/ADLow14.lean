module

public import X86.Pilot.ADLow13
import all X86.Pilot.ADWalks
public meta import X86.Code.F.Deferred_aggregate_deferred_claims
public meta import X86.Sym

/-!
# `aggregate_deferred_claims`'s low weights: to the low rounds (319 to 326) and the step (`lowOk`)
-/

namespace X86.Pilot.ADLow

open X86 X86.Model X86.Model.Keccak X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit
open X86.Pilot.MallocKit X86.Pilot.ADModel X86.Pilot.ADCallees X86.Pilot.ADDefs X86.Pilot.ADCuts X86.Pilot.ADKit
open X86.Pilot.ADKit2 X86.Pilot.ADCallPre X86.Pilot.ADEntry X86.Pilot.ADChild X86.Pilot.ADGrind
open X86.Pilot.SampleVecModel X86.Pilot.ADWalks X86.Code.F.Deferred_aggregate_deferred_claims

@[expose] public section

section
variable [XHost] [AllocModel] {K Kc D : Nat} {m : MachineData}

omit [XHost] [AllocModel] in
theorem inOf_nc' (m : MachineData) [XHost] : (inOf m).nc = nc m := by simp only [inOf]

/-- **To the low rounds** (319 to 326). -/
theorem step319 {k : Nat} (hp : Placed code k) (hpre : Pre K Kc m) {n : Nat}
    (hn : IsNonce (f1 (inOf m)) lamBits n) {st : MachineState} (hA : L319 k K m n st) :
    Eventually stepX (C4 k K m n 0) st := by
  obtain ⟨hr0, h4, hal, hw4⟩ := r0_nat hpre
  have hR := r0_map hpre hA.bd.ko
  let E := Env.ofMachine st.data [(R0 m, 1032)] (fun _ => 0) (Host.addrOf (k + 326)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨hR, trivial⟩ (List.pairwise_singleton _ _)
  have hrsp : rspOf st.data = R0 m + BitVec.ofNat 64 8 := hA.bd.rsp.trans (r0_8 m).symm
  have hm : Match E S319 st.data := by match_with using [S319] [hrsp] []
  ok_split w319_ok with k0 bx0 bp0 sp0 r120 r130 r140 r150 mm0 rg0
  walk_open hp w319 hwf hA.pc hm [] [] as st1 hm1 hc1 hpc1
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have ww : writesWithin w319.S0 [] = true := by simp [writesWithin, mm0]
  have hf1 : SameOutside st.data.dmem st1.data.dmem (InLim m []) := frR hm1 hwf ww (r := 0) rfl (by decide)
  have hno : ∀ q, ¬InLim m [] q := fun q ⟨p, hp, _⟩ => by simp at hp
  have hsp1 : rspOf st1.data = G m := (reg_of hm1 sp0).trans ((eval_ptr rfl 8).trans (r0_8 m))
  have hvk : ∀ v, vecV st1.data.dmem v = vecV st.data.dmem v := fun v =>
    vecV_keep hf1 (fun j _ hx => hno _ hx) fun j _ hx => hno _ hx
  refine .done _ ⟨hpc1, body_lo hpre hA.bd hf1 (fun q hx => (hno q hx).elim) hk1 hm1.df hsp1, hn, by decide,
    ?_, ?_, ?_, ?_, ?_, ?_, hA.ws.keep hf1 fun _ _ j _ hx => hno _ hx,
    fsAt_keep hA.fs hf1 fun j _ hx => hno _ hx, heap_lo hpre hA.hp hf1 (fun q hx => (hno q hx).elim)
      (fun _ _ j _ hx => hno _ hx) hk1, (hvk _).trans hA.ms, (hvk _).trans hA.cs, ?_, ?_⟩
  · rw [reg_of hm1 r150]; rfl
  · exact (reg_of hm1 bx0).trans ((eval_ptr rfl 496).trans (r0_fa m rfl))
  · exact (reg_of hm1 r140).trans ((eval_ptr rfl 240).trans (r0_fa m rfl))
  · exact (reg_of hm1 r120).trans ((eval_ptr rfl 64).trans (r0_fa m rfl))
  · exact (reg_of hm1 r130).trans ((eval_ptr rfl 112).trans (r0_fa m rfl))
  · rw [reg_of hm1 bp0]
    show E.load 0 1024 8 = _
    rw [load_eq (r := 0) rfl hR.1 (by decide), r0_1024 hpre]
    exact hA.bd.args.2
  · show vecV _ (sv m) = (inOf m).sums
    rw [hvk, inOf_sums]; exact sums_vec hpre hA.sm
  · show vecV _ (fa m 104) = lowW gS (inOf m) (gl (inOf m) n).2
    rw [hvk, lowW_eq, inOf_nc']; exact hA.lw

end

/-- **A low weight** (274 to 274 or 326): `eq_table_serial`, `axpy`, `free`; past the last claim, `powers`' block
freed. -/
theorem lowOk [XHost] [AllocModel] {k K Kc D : Nat} : LowOk k K Kc D := fun hp hc m hpre n i P st hC => by
  refine Eventually.bind (step274 hp hc hpre hC) fun st1 h1 => ?_
  refine Eventually.bind (step286 hp hc hpre h1) fun st2 h2 => ?_
  refine Eventually.bind (step302 hp hc hpre h2) fun st3 h3 => ?_
  refine Eventually.bind (step306 hp hpre hC.nonce h3) fun st4 h4 => ?_
  rcases h4 with h4 | h4
  · exact .done _ (.inl h4)
  · refine Eventually.bind (step314 hp hc hpre h4) fun st5 h5 => ?_
    exact Eventually.mono (step319 hp hpre hC.nonce h5) fun _ h => .inr h

end

end X86.Pilot.ADLow
