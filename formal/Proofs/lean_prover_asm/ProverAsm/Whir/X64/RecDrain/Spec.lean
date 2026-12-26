module

public import ProverAsm.Whir.X64.RecDrain.Exit

/-!
# The trampoline meets its contract

The claim's run: the entry (`entry_step`), `__tls_get_addr` (`pre_step`), the slot taken
(`post_step`), the loops (`loops_end`), the slot written back (`ex_step`). The runtime ends at the
`σ1` that `__tls_get_addr` leaves, with the entry's live blocks, and the scratches' lines as they were
(`σ' = σ1`, `lines' = lines`); the scratches are kept (`tls_keep`), memory being kept but on the
stack, the runtime's memory, where the entry had none and the worker's slot.
-/

namespace ProverAsm.Whir.X64.RecDrain

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Whir
open ProverAsm.Bus.X64 (RtAt)
open ProverX64V3Clmul.Whir.RecursiveProverWithPreparedBasisClosure2Closure1

set_option Elab.async false

@[expose] public section

/-- A byte of a range, from its offset. -/
theorem eq_base_add (b a : BitVec 64) : a = b + BitVec.ofNat 64 (a - b).toNat := by
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; bv_omega

/-- **The scratches kept**: memory kept but on `R`, which misses every cell. -/
theorem tls_keep [Kraken.Labels] {σ σ' : RtState} {T : Nat} {tbs : Nat → BitVec 64} {off : Nat}
    {lines : Nat → BitVec 64 × Nat} {d d' : DataMem} {R : BitVec 64 → Prop}
    (h : TlsScratch σ T tbs off lines d) (hla : LiveApart σ d) (hth : SameThreads σ σ')
    (hs : SameOutside d d' R)
    (hk : KeptRel (rtRel σ.own) d d')
    (hR : ∀ i < T, ∀ a, InRange (scratchCell (tbs i) off) scratchCellBytes a → ¬R a)
    (hlive : σ'.live = σ.live) (hown : ∀ p, σ'.own p → σ.own p ∨ (d.get? p).isNone) :
    TlsScratch σ' T tbs off lines d' := by
  intro i hi
  obtain ⟨⟨w0, w8, w16, ⟨len, w24, hle⟩, ⟨s, w32, hs01⟩, hal, hnw, hml, hmc⟩, hl, hdis, hno, htl, hTW, hLv⟩ :=
    h i hi
  set cell := scratchCell (tbs i) off
  have hcb : ∀ j < scratchCellBytes, d'.get? (cell + BitVec.ofNat 64 j) = d.get? (cell + BitVec.ofNat 64 j) :=
    fun j hj => hs _ (hR i hi _ (inRange_self (by unfold scratchCellBytes; omega) hj))
  have hw : ∀ {o n v : Nat}, o + n ≤ scratchCellBytes → WordAt d (cell + BitVec.ofNat 64 o) n v →
      WordAt d' (cell + BitVec.ofNat 64 o) n v := fun ho hw =>
    WordAt.of_agree hw fun j hj => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hcb _ (by omega)
  have w0' : WordAt d' cell 8 0 := by
    have := hw (o := 0) (n := 8) (v := 0) (by unfold scratchCellBytes; omega) (by rw [BitVec.add_zero]; exact w0)
    rwa [BitVec.add_zero] at this
  refine ⟨⟨w0', hw (by unfold scratchCellBytes; omega) w8, hw (by unfold scratchCellBytes; omega) w16,
      ⟨len, hw (by unfold scratchCellBytes; omega) w24, hle⟩,
      ⟨s, hw (by unfold scratchCellBytes; omega) w32, hs01⟩, hal, hnw, fun j hj => hk.getRt (hla.1 _ (hl (by
        rcases Nat.eq_zero_or_pos (lines i).2 with h0 | h0
        · rw [h0] at hj; simp at hj
        · exact h0)) j hj) (hml j hj),
      ⟨fun j hj => by rw [hcb j hj]; exact hmc.1 j hj, hmc.2⟩⟩, fun h => hlive ▸ hl h, hdis,
    ?cellown, ?tlsEq, ?tw, ?lv⟩
  case cellown =>
    intro p hp
    refine ⟨fun ho => ?_, (hno p hp).2⟩
    rcases hown p ho with h | h
    · exact (hno p hp).1 h
    · have hm := hmc.1 _ hp
      rw [← eq_base_add cell p, Option.isNone_iff_eq_none.mp h] at hm
      cases hm
  case tlsEq => rw [hth.1]; exact htl
  case tw =>
    intro p hp
    obtain ⟨hs0, hn0, hj⟩ := hTW p hp
    refine ⟨hk.getRt hn0 hs0, fun ho => ?_, hj⟩
    rcases hown p ho with h | h
    · exact hn0 h
    · rw [Option.isNone_iff_eq_none.mp h] at hs0
      cases hs0
  case lv =>
    intro p hp b hb
    exact hLv p hp b (hlive ▸ hb)

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr T : Nat} {tbs : Nat → BitVec 64} {off : Nat}
  {cell data vt v rc mc pv ev base pp ep tb : BitVec 64} {p eq : List E}

/-- **The trampoline `recDrainLabel` meets its contract**, with `__tls_get_addr`'s for `Sr` bytes of
stack, reached through its procedure linkage table entry (`PltJmp`), and `Sr + 112` bytes for the trampoline, `WORKER_ID` at `tb` plus its `@DTPOFF`. -/
theorem recDrainSpec (hp : Placed code k)
    (hplt : PltJmp "__tls_get_addr")
    (htls : TlsGetAddrSpec rt Sr tb) (hcell : cell = tb + dtpA) (hSr : Sr + 112 ≤ S) :
    RecDrainSpec rt S T tbs off cell data vt v rc mc pv ev base pp ep p eq := by
  intro _ c hcl σ lines m hm
  obtain ⟨hcp, -, hrta, hts, hoffr⟩ := hm
  let P : Prm := ⟨T, data, v, rc, mc, pv, ev, cell, base, pp, ep, p, eq⟩
  have hpre : Pre rt S P c σ m :=
    ⟨hcp.1, hcp.2.1, hcp.2.2.1, hcp.2.2.2.1, hcp.2.2.2.2.2.1, hcp.2.2.2.2.2.2.1, hcp.2.2.2.2.2.2.2.1,
      hcp.2.2.2.2.2.2.2.2.2, hrta.1, hrta.2, fun q hq => (hoffr q hq).1, hcl.1, hcl.2.1, hcl.2.2,
      fun q hq => (hoffr q hq).2.1⟩
  have hS : 112 ≤ S := by omega
  have hl : Kraken.label! recDrainLabel = Host.addrOf (k + 0) := hp.label (j := 0) rfl
  show Eventually (step1 Host.exe) _ ({ data := m, pc := Kraken.label! recDrainLabel } : MachineState)
  rw [hl, Nat.add_zero]
  refine Eventually.bind (entry_step hp hpre hS) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (pre_step hp hplt htls hcell hSr hpre hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (post_step hp hpre hS hA) fun st h => ?_
  rcases h with h | ⟨g, hA⟩
  · exact .done _ (.inr h)
  refine Eventually.bind (loops_end hp hpre hS hA) fun st h => ?_
  rcases h with h | ⟨g, hA⟩
  · exact .done _ (.inr h)
  refine Eventually.mono (ex_step hp hpre hS hA)
    fun st' ⟨hpc, hrsp, hsv, hdf, hk, ⟨σ1, hrt, hlive⟩, hso⟩ =>
      .inl ⟨hpc, hrsp, σ1, lines, ?_, ?_, fun _ hb => nomatch hb⟩
  · have hNL : ∀ a, ¬NewLive σ σ1 T lines lines a := fun a ⟨b, hb, h1, h2, _⟩ =>
      h1.elim (fun h => h (hlive ▸ hb)) fun ⟨i, hi, he⟩ => h2 i hi he
    refine ⟨⟨_, rfl, hso.mono fun a ha => ?_⟩, saved_rt (RtMem σ T lines m.dmem) hsv fun _ h => .inl h, hdf, hrt.2⟩
    rcases ha with h | h | h
    · exact .inl h
    · exact .inr ⟨.inl h, hNL a⟩
    · exact .inr ⟨.inr (.inl h), hNL a⟩
  · -- memory from the entry: kept but on the slot, the stack, the runtime's and where none
    have hse : SameOutside m.dmem (recDrainEff base p eq c m.dmem)
        (fun a => ∃ i < 32, a = P.slot c.worker + BitVec.ofNat 64 i) := fun a ha => by
      simp only [recDrainEff, hpre.2.2.2.2.2.2.2.2.2.2.2.1, ↓reduceIte]
      exact put_out fun i hi he => ha ⟨i, by rw [optBytes_length] at hi; exact hi, he.symm⟩
    refine ⟨⟨hrt.1.1, hrt.1.2.1.1, hrt.1.2.1.2.1⟩, tls_keep hts hrta.2.1 hrt.1.2.1.2.2 (hse.trans hso) hk (fun i hi a ha hR => ?_) hlive
        fun q hq => hrt.1.2.2 q hq,
      fun i hi q hq => .inr (.inr ⟨i, hi, hq⟩), fun b hb _ => hlive ▸ hb,
      fun q hq => (hrt.1.2.2 q hq).elim .inl fun h => .inr (.inl h),
      fun b hb hn => absurd (hlive ▸ hb) hn, hrt.1.2.1.2.2⟩
    have hin : InScratch (scratchCell (tbs i) off) (lines i) a := .inl ha
    rcases hR with ⟨j, hj, rfl⟩ | h | h | h
    · exact (hoffr _ (.inl (.inr (.inr (.inr (.inl (slot_inRange hcl.2.2 hj))))))).2.2 i hi hin
    · exact (hoffr _ (.inr (Nat.lt_of_lt_of_le h (by omega)))).2.2 i hi hin
    · exact ((hts i hi).2.2.2.1 a ha).1 h
    · have hm := (hts i hi).1.2.2.2.2.2.2.2.2.1 _ ha
      unfold Unm at h
      rw [← eq_base_add _ a, Option.isNone_iff_eq_none.mp h] at hm
      cases hm

end

end

end ProverAsm.Whir.X64.RecDrain
